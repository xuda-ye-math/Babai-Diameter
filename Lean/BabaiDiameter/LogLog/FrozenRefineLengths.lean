import BabaiDiameter.LogLog.FrozenRefineWords

/-! Transport of length estimates from the original group to the right action. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}

structure Geometry (V : BallSystem G) (l : G → ℝ) : Prop where
  zero : l 1 = 0
  mem : ∀ g r, 0 ≤ r → (g ∈ V.sets r ↔ l g ≤ r)
  nn : ∀ g, 0 ≤ l g

variable [Fintype J] {π : H → Equiv.Perm J} {μ : J → ℝ}
  {norm : H ≤ Subgroup.normalizer (B : Set G)} {τ : FreeGroup (Fin n) →* H}
variable (geom : Geometry V l) (d : WordData V Z norm π μ τ)

include geom in
theorem Geometry.subadd (x y : G) : l (x*y) ≤ l x + l y := by
  rw [← geom.mem _ _ (add_nonneg (geom.nn x) (geom.nn y))]
  exact V.mul (geom.nn x) (geom.nn y) ((geom.mem _ _ (geom.nn x)).mpr le_rfl)
    ((geom.mem _ _ (geom.nn y)).mpr le_rfl)

include d in
theorem WordData.cost_le {k : ℕ} {u : FreeGroup (Fin n)} (h : u.toWord.length ≤ Z^k) :
    (τ u).val ∈ V.sets (2*(Z:ℝ)^(16+k)) := by
  rw [pow_add,← mul_assoc]
  apply V.mono _ (d.cost u)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

include d geom in
theorem WordData.transport (u : FreeGroup (Fin n)) (h : u.toWord.length ≤ Z^5)
    (x : Additive B) :
    l (induced norm τ u x).toMul.val ≤ l x.toMul.val + 4*(Z:ℝ)^21 := by
  have cost : (τ u).val ∈ V.sets (2*(Z:ℝ)^21) := d.cost_le h
  have low := geom.nn x.toMul.val
  have mem := V.conjugate (by positivity) low (V.inv cost)
    ((geom.mem _ _ low).mpr le_rfl)
  rw [inv_inv] at mem
  rw [induced_value,← geom.mem _ _ (by positivity)]
  exact V.mono (by linarith only) mem

def SmallTests (P : Set (Additive B →+ AddCircle (1:ℝ))) (X₀ : Set (Additive B))
    (H : Subgroup G) (l : G → ℝ) (Z : ℕ) : Prop :=
  ∀ x ∈ X₀, ∀ χ ∈ P, ∀ h ∈ H, l h ≤ 2*(Z:ℝ)^96 →
    ∀ y : Additive B, y.toMul.val = h⁻¹*x.toMul.val*h → ‖χ y‖ ≤ (Z:ℝ)⁻¹^40

include d geom in
theorem WordData.small {P : Set (Additive B →+ AddCircle (1:ℝ))} {X₀ : Set (Additive B)}
    (tests : SmallTests P X₀ H l Z) (x : Additive B) (hx : x ∈ X₀)
    (χ : Additive B →+ AddCircle (1:ℝ)) (hc : χ ∈ P)
    (u : FreeGroup (Fin n)) (h : u.toWord.length ≤ Z^80) :
    ‖χ (induced norm τ u x)‖ ≤ (Z:ℝ)⁻¹^40 := by
  have cost := d.cost_le h
  rw [show 16+80 = 96 by decide] at cost
  exact tests x hx χ hc (τ u).val (τ u).property ((geom.mem _ _ (by positivity)).mp cost)
    _ (induced_value _ _ _ _)

end BabaiDiameter.LogLog.Frozen
