import BabaiDiameter.Records.Cost

/-! The record inequality for short generators with a detecting set of coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
universe u
variable {T : ι → Type u} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
  [∀ i, IsSimpleGroup (T i)] {q : G →* MulAut (∀ i, T i)} {b : ℕ}

variable [Finite G]

theorem total (outer : Passes.OuterIndex.{u} b) (na : ∀ i, ¬ IsMulCommutative (T i))
    (big : 2 ≤ X) (sz : log (Nat.card (∀ i, T i)) ≤ X)
    (inv : Invariant na q M) (sn : 0 ≤ s) (le : s+s ≤ t)
    (sub : S ⊆ V.sets s) (sp : 0 < S.card) (low : ∀ i ∈ I, log X ≤ log ((point V q i).sets t).card)
    {a : ℝ} (an : 0 ≤ a)
    (cap : ∀ i ∈ I, log ((point V q i).sets t).card ≤ a * log (Nat.card (T i)))
    (ok : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I ∪ M, Equal q i x y) → x⁻¹*y ∈ q.ker) :
    log S.card ≤ log (fibre V q s).card + (1+3*(b:ℝ))*amount T M +
      (3+2*(b:ℝ))*(a*log (Nat.card (∀ i, T i))) := by
  have tn := (add_nonneg sn sn).trans le
  have ne (i : I) := code_nonempty V q i.val tn
  have d := log_le_log (Nat.cast_pos.mpr sp) (Nat.cast_le.mpr (cardinal na inv sn le sub ok))
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (fibre_pos V q sn).ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),← add_assoc] at d
  have u : log (Nat.card (∀ i : I, T i)) ≤ log (Nat.card (∀ i, T i)) :=
    InnerKernel.size_quotient (Sections.project_onto (T:=T) (J:=I)) le_rfl
  exact d.trans (add_le_add (add_le_add_right (table_cost outer na M) _)
    ((code_cost outer na big sz tn low cap).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u an) (by positivity))))

end BabaiDiameter.Records
