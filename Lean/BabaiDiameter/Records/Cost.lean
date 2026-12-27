import BabaiDiameter.Records.Table

/-! Charging the records on selected coordinates to the logarithmic sizes of their balls. -/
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
omit [Finite G] [Finite ι] [∀ i, IsSimpleGroup (T i)] in
theorem code_nonempty (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (i : ι)
    (tn : 0 ≤ t) : Nonempty (Code V q t i) :=
  ⟨↑(1:G),1,(point V q i).one tn⟩

theorem cost (outer : Passes.OuterIndex.{u} b) (na : ∀ i, ¬ IsMulCommutative (T i))
    (big : 2 ≤ X) (sz : log (Nat.card (∀ i, T i)) ≤ X)
    (tn : 0 ≤ t) (i : ι) (low : log X ≤ log ((point V q i).sets t).card) :
    log (Nat.card (Code V q t i)) ≤ (3+2*(b:ℝ))*log ((point V q i).sets t).card := by
  have : Nonempty ι := ⟨i⟩
  have u := Socle.number sz
  have d := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (u.trans (by nlinarith only [big] : 2*X ≤ X^2))
  rw [log_pow,Nat.cast_ofNat] at d
  have l := log_le_log (Nat.cast_pos.mpr index_pos) (Nat.cast_le.mpr (index_le na q i))
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at l
  rw [Code,Nat.card_prod,← index_eq_card,Nat.card_eq_fintype_card,Fintype.card_coe,
    Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr index_pos.ne')
    (Nat.cast_ne_zero.mpr ((point V q i).positive tn).ne')]
  linarith only [l,d,index_cost outer (na i) big (Socle.each_size sz i),low,
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) b)]

theorem code_cost (outer : Passes.OuterIndex.{u} b) (na : ∀ i, ¬ IsMulCommutative (T i))
    (big : 2 ≤ X) (sz : log (Nat.card (∀ i, T i)) ≤ X)
    (tn : 0 ≤ t) (low : ∀ i ∈ I, log X ≤ log ((point V q i).sets t).card)
    {a : ℝ} (cap : ∀ i ∈ I, log ((point V q i).sets t).card ≤ a * log (Nat.card (T i))) :
    log (Nat.card (∀ i : I, Code V q t i)) ≤
      (3+2*(b:ℝ)) * (a * log (Nat.card (∀ i : I, T i))) := by
  let : Fintype I := Fintype.ofFinite _
  have ne (i : I) := code_nonempty V q i.val tn
  rw [pi_log (fun i : I => Code V q t i),pi_log (fun i : I => T i),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (cost outer na big sz tn _ (low i i.property)).trans
    (mul_le_mul_of_nonneg_left (cap i i.property) (by positivity))

end BabaiDiameter.Records
