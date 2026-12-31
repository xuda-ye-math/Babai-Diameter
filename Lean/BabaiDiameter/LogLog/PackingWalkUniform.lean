import BabaiDiameter.LogLog.PackingWalkTuples

/-! Exact estimates using transitivity and symmetry of the uniform conjugate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

/-- Transitivity with a lower bound on all orbits after fixing up to three points. -/
structure Rich (G Y : Type) [Group G] [Fintype Y] [MulAction G Y] : Prop where
  large : 100 ≤ Fintype.card Y
  transitive : ∀ a b : Y, ∃ g : G, g • a = b
  outside : ∀ S : Finset Y, S.card ≤ 3 → ∀ b : Y, b ∉ S →
    100 ≤ Nat.card {y : Y // ∃ g : G, (∀ z ∈ S, g • z = z) ∧ g • b = y}

def fixedRatio (Y : Type) [Finite Y] [Nonempty Y] {G : Type} [Group G]
    [MulAction G Y] (s : G) := (unif Y).pr fun a => s • a = a

variable {G Y : Type} [Group G] [Finite G] [Fintype Y] [MulAction G Y]

omit [Finite G] [Fintype Y] in
theorem twist_left (s x g : G) {a : Y} (fixed : x • a = a) :
    twist s (x*g) • a = x • twist s g • a := by
  have inv : x⁻¹ • a = a := inv_smul_eq_iff.mpr fixed.symm
  simp only [twist,mul_inv_rev,mul_smul,inv]

namespace Rich
variable (r : Rich G Y)
include r

theorem orbit [Nonempty Y] (a : Y) : law (fun g : G => g • a) = unif Y := by
  apply law_eq_unif_of_symm
  intro b c
  obtain ⟨x,hx⟩ := r.transitive c b
  refine ⟨Equiv.mulLeft x,fun g => ?_⟩
  change (x*g) • a = b ↔ _
  rw [mul_smul,← hx]
  exact (MulAction.injective x).eq_iff

theorem fixed [Nonempty Y] (s : G) (a : Y) :
    (unif G).pr (fun g => twist s g • a = a) = fixedRatio Y s := by
  have eq : (unif G).pr (fun g => twist s g • a = a) =
      (unif G).pr (fun g => s • g⁻¹ • a = g⁻¹ • a) := by
    apply Law.pr_congr
    intro g
    rw [twist,mul_smul,mul_smul,smul_eq_iff_eq_inv_smul]
  rw [eq,pr_unif_comp law_inv (fun g : G => s • g • a = g • a)]
  exact pr_unif_comp (r.orbit a) (fun b => s • b = b)

/-- A fiber of the image of `b` has at most one percent of the mass of any
event invariant under left multiplication by the pointwise stabilizer. -/
theorem fiber (s : G) {S : Finset Y} (small : S.card ≤ 3)
    {b d : Y} (hb : b ∈ S) (hd : d ∉ S) (F : G → Prop)
    (inv : ∀ x : G, (∀ z ∈ S, x • z = z) → ∀ g, F (x*g) ↔ F g) :
    (unif G).pr (fun g => twist s g • b = d ∧ F g) ≤ (unif G).pr F/100 := by
  let T := univ.filter (fun y => ∃ x : G, (∀ z ∈ S, x • z = z) ∧ x • d = y)
  have card : 100 ≤ (T.card:ℝ) := by
    have h := r.outside S small d hd
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact_mod_cast h
  let m := fun y => (unif G).pr fun g => twist s g • b = y ∧ F g
  have shift (y : Y) (hy : y ∈ T) : m y = m d := by
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hy).2
    unfold m
    rw [← pr_unif_equiv (Equiv.mulLeft x)]
    apply Law.pr_congr
    intro g
    change twist s (x*g) • b = x • d ∧ F (x*g) ↔ _
    rw [twist_left s x g (hx b hb),inv x hx g]
    exact and_congr ((MulAction.injective x).eq_iff) Iff.rfl
  have mn : 0 ≤ m d := Law.pr_nonneg _ _
  apply (le_div_iff₀' (by norm_num : (0:ℝ) < 100)).mpr
  calc
    _ ≤ T.card*m d := mul_le_mul_of_nonneg_right card mn
    _ = ∑ y ∈ T, m y := by
      rw [sum_congr rfl shift,sum_const,nsmul_eq_mul]
    _ ≤ ∑ y, m y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Law.pr_nonneg _ _)
    _ = _ := ((unif G).pr_eq_sum_fiber F (fun g => twist s g • b)).symm

theorem other (s : G) {b d : Y} (h : d ≠ b) :
    (unif G).pr (fun g => twist s g • b = d) ≤ 1/100 := by
  have e := r.fiber s (S := {b}) (by simp) (mem_singleton_self b)
    (by simpa using h : d ∉ ({b} : Finset Y)) (fun _ => True) (fun _ _ _ => Iff.rfl)
  simpa only [and_true,Law.pr_true] using e

end Rich

end BabaiDiameter.LogLog.Packing
