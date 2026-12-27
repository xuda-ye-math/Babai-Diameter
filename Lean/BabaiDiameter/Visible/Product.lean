import BabaiDiameter.Visible.Orbits

/-! Lifting every tuple supported on the selected factors by summing its isolated entries. -/
set_option autoImplicit false
namespace BabaiDiameter.Visible
open Subgroup FactorAction Coordinates Records Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G ι : Type*} [Group G] {V : BallSystem G} {s t r X L : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  (na : ∀ i, ¬ IsMulCommutative (T i))

variable [DecidableEq ι]

omit [∀ i, IsSimpleGroup (T i)] in
theorem tuple (rn : 0 ≤ r) (p : ∀ i, Pi.mulSingle i (u i) ∈ (base V q).sets r) :
    u ∈ (base V q).sets (Nat.card ι*r) := by
  let : Fintype ι := Fintype.ofFinite _
  have aux (A : Finset ι) :
      (fun i => if i ∈ A then u i else 1) ∈ (base V q).sets (A.card*r) := by
    induction A using Finset.induction_on with
    | empty => simpa using! (base V q).one (le_refl (0:ℝ))
    | @insert i A h ih =>
      have m : (fun j => if j ∈ insert i A then u j else 1) =
          Pi.mulSingle i (u i) * fun j => if j ∈ A then u j else 1 := by
        funext j
        by_cases z : j = i
        · subst j; simp [h]
        · simp [z]
      rw [m,Finset.card_insert_of_notMem h,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (base V q).mul rn (by positivity) (p i) ih
  simpa only [Finset.mem_univ,ite_true,Finset.card_univ,← Nat.card_eq_fintype_card]
    using aux Finset.univ

theorem product [Finite G] (g : Generating V S s X) (sz : (Nat.card ι:ℝ) ≤ 2*X)
    (rn : 0 ≤ r) (h : u ∈ Sections.block T (seen na V q r)) :
    u ∈ (base V q).sets (2*X*(2*(2*X*s)+r)) := by
  have xn := (Nat.cast_nonneg _).trans sz
  have t := mul_nonneg xn g.pos
  have l : 0 ≤ 2*(2*X*s)+r := by positivity
  apply (base V q).mono (mul_le_mul_of_nonneg_right sz l)
  apply tuple l
  intro i
  by_cases k : i ∈ seen na V q r
  · exact seen_full na g sz rn k _
  rw [Sections.mem_block.mp h i k,Pi.mulSingle_one]
  exact (base V q).one l

end BabaiDiameter.Visible
