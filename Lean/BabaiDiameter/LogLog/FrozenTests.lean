import BabaiDiameter.LogLog.ShortSums
import BabaiDiameter.Foundations.Balls
import BabaiDiameter.Layers.Halving

/-! Circle characters small on translated generators, and their common kernels. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real

variable {M G : Type} [AddCommGroup M] [Group G] {Z m n : ℕ}
  {S : Finset G} {a : G → M →+ M} {X : Set M}

def tests (Z : ℕ) (S : Finset G) (a : G → M →+ M) (X : Set M) (m : ℕ) :
    Set (M →+ AddCircle (1:ℝ)) :=
  {ψ | ∀ x ∈ X, ∀ g ∈ ball S m, ‖ψ (a g x)‖ ≤ (Z:ℝ)⁻¹^40}

def kernel (Z : ℕ) (S : Finset G) (a : G → M →+ M) (X : Set M) (m : ℕ) :
    AddSubgroup M where
  carrier := {x | ∀ ψ ∈ tests Z S a X m, ψ x = 0}
  zero_mem' := fun ψ _ => map_zero ψ
  add_mem' := by
    intro x y hx hy ψ hψ
    rw [map_add,hx ψ hψ,hy ψ hψ,zero_add]
  neg_mem' := by
    intro x hx ψ hψ
    rw [map_neg,hx ψ hψ,neg_zero]

theorem mem_tests {ψ : M →+ AddCircle (1:ℝ)} :
    ψ ∈ tests Z S a X m ↔ ∀ x ∈ X, ∀ g ∈ ball S m, ‖ψ (a g x)‖ ≤ (Z:ℝ)⁻¹^40 :=
  Iff.rfl

theorem mem_kernel {x : M} :
    x ∈ kernel Z S a X m ↔ ∀ ψ ∈ tests Z S a X m, ψ x = 0 := Iff.rfl

theorem tests_antitone (le : m ≤ n) : tests Z S a X n ⊆ tests Z S a X m := by
  intro ψ hp x hx g hg
  exact hp x hx g (ball_mono (Nat.cast_le.mpr le) hg)

theorem kernel_mono : Monotone (kernel Z S a X) := by
  intro i j le x hx ψ hp
  exact hx ψ (tests_antitone le hp)

theorem translate (act : ∀ x u v, a (u*v) x = a v (a u x))
    {s : G} (hs : s ∈ ball S 1) {x : M} (hx : x ∈ kernel Z S a X m) :
    a s x ∈ kernel Z S a X (m+1) := by
  intro ψ hψ
  apply hx (ψ.comp (a s))
  intro y hy t ht
  rw [AddMonoidHom.comp_apply,← act]
  apply hψ y hy (t*s)
  rw [Nat.cast_add,Nat.cast_one]
  exact mem_ball_mul (Nat.cast_nonneg m) zero_le_one ht hs

theorem stable_kernel (gen : Subgroup.closure (S : Set G) = ⊤)
    (act : ∀ x u v, a (u*v) x = a v (a u x)) (one : ∀ x, a 1 x = x)
    (same : kernel Z S a X m = kernel Z S a X (m+1)) (g : G) :
    ∀ x ∈ kernel Z S a X m, a g x ∈ kernel Z S a X m := by
  let P (u : G) := ∀ x ∈ kernel Z S a X m, a u x ∈ kernel Z S a X m
  have single (s : G) (hs : s ∈ ball S 1) : P s := by
    intro x hx
    rw [same]
    exact translate act hs hx
  have mul {u v : G} (hu : P u) (hv : P v) : P (u*v) := by
    intro x hx
    rw [act]
    exact hv _ (hu _ hx)
  have mem : g ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
  suffices P g ∧ P g⁻¹ from this.1
  induction mem using Subgroup.closure_induction with
  | mem s hs =>
    have h : s ∈ ball S 1 := subset_ball le_rfl hs
    exact ⟨single s h,single _ (mem_ball_inv h)⟩
  | one =>
    rw [inv_one]
    exact ⟨single _ (one_ball _ _),fun x hx => by rwa [one]⟩
  | mul x y _ _ hx hy =>
    rw [mul_inv_rev]
    exact ⟨mul hx.1 hy.1,mul hy.2 hx.2⟩
  | inv x _ hx => rw [inv_inv]; exact hx.symm

end BabaiDiameter.LogLog.Frozen
