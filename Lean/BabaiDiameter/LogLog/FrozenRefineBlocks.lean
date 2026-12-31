import BabaiDiameter.LogLog.FrozenRefineChart
import BabaiDiameter.LogLog.FrozenRefineLengths
import BabaiDiameter.LogLog.ShiftSpaceBlocks

/-! Transfer the polynomial relations and the obstruction to common
differences from the matrix model to the additive subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}
open Polynomial

abbrev additiveComm (B : Subgroup G) [IsMulCommutative B] : AddCommGroup (Additive B) :=
  { (inferInstance : AddGroup (Additive B)) with
    add_comm := fun x y => Additive.toMul.injective
      (isMulCommutative_iff.mp inferInstance x.toMul y.toMul) }

attribute [local instance] additiveComm

variable [Fintype I] [DecidableEq I] [Fintype (ambient B)]
  {M : ambient B → Matrix I I ℂ} {e : I → J} {σ : ambient B → Equiv.Perm J}
  {norm : H ≤ Subgroup.normalizer (B : Set G)} {τ : FreeGroup (Fin n) →* H}
variable [Nonempty I] [Fintype J] [DecidableEq J] [IsMulCommutative B]
  (a : BlockData V Z B M e σ)
  (geom : Geometry V l) (d : WordData V Z norm (reading norm σ) (block_mass e) τ)

include a geom d

theorem BlockData.relation (large : 10^10 ≤ Z) (lo : 100 ≤ R) (dim : Fintype.card I ≤ R)
    (slow : R^4000 ≤ Z) {X₀ : Set (Additive B)} (init : ∀ x ∈ X₀, l x.toMul.val ≤ (Z:ℝ)^277)
    (u : FreeGroup (Fin n)) (hu : u.toWord.length ≤ Z^5) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ R^4 ∧ (∀ j, |f.coeff j| ≤ 1) ∧
      ∀ x ∈ X₀, ∑ j ∈ Finset.range (f.natDegree+1), f.coeff j • induced norm τ (u^j) x = 0 := by
  let t := Subgroup.inclusion norm (τ u)
  have small : t ∈ (V.restrict (ambient B)).sets (2*(Z:ℝ)^21) :=
    V.mem_restrict.mpr (d.cost_le hu)
  have act (k : ℕ) (x : Additive B) :
      embed (induced norm τ (u^k) x) = (t^k)⁻¹ * embed x * t^k := by
    apply Subtype.ext
    change (induced norm τ (u^k) x).toMul.val = (t^k).val⁻¹ * x.toMul.val * (t^k).val
    rw [induced_value,map_pow]
    rfl
  obtain ⟨f,mon,deg,coeff,rel⟩ := short_relation large a.action R lo dim slow
    (embed (B:=B)) rfl (fun x y => Subtype.ext (show x.toMul.val * y.toMul.val = _ from rfl)) embed_inj t small
    (fun k x => induced norm τ (u^k) x) act
  exact ⟨f,mon,deg,coeff,fun x hx => rel x (embed_mem x)
    (V.mem_restrict.mpr ((geom.mem _ _ (by positivity)).mpr (init x hx)))⟩

omit [IsMulCommutative B] in
theorem BlockData.no_diff (large : 10^10 ≤ Z)
    {Q : J → Type} [∀ i, CommGroup (Q i)] (b : ∀ i, FreeGroup (Fin n) →* Q i)
    (fix : ∀ i u, u.toWord.length ≤ Z^80 → (b i u = 1 ↔ reading norm σ (τ u) i = i))
    (x : Additive B) (bad : Finset J) (mass : (∑ i ∈ bad, block_mass e i) ≤ 1/32)
    (runs : ∀ i, i ∉ bad → ∃ (u : FreeGroup (Fin n)) (y : Additive B),
      u.toWord.length ≤ Z^3 ∧ b i u = 1 ∧ l y.toMul.val ≤ (Z:ℝ)^280 ∧
        induced norm τ u y - y = x) : x = 0 := by
  apply embed_inj
  change embed x = 1
  apply orbit_differences large a.action a.gap _ bad mass
  intro i hi
  obtain ⟨u,y,len,one,short,eq⟩ := runs i hi
  have le (k : ℕ) (h : 3 ≤ k) : u.toWord.length ≤ Z^k :=
    len.trans (pow_le_pow_right₀ (by omega) h)
  refine ⟨Subgroup.inclusion norm (τ u),embed y,V.mem_restrict.mpr (d.cost_le (le 5 (by decide))),
    embed_mem y,V.mem_restrict.mpr ((geom.mem _ _ (by positivity)).mpr short),
    (fix i u (le 80 (by decide))).mp one,?_⟩
  apply Subtype.ext
  change (τ u).val⁻¹ * y.toMul.val * (τ u).val * y.toMul.val⁻¹ = x.toMul.val
  rw [← induced_value,← eq,sub_eq_add_neg]
  rfl

end BabaiDiameter.LogLog.Frozen
