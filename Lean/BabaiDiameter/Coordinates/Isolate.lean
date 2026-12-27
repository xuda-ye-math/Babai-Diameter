import BabaiDiameter.Coordinates.Distinguish
import BabaiDiameter.Coordinates.Merge
import BabaiDiameter.Expenses.Cyclic

/-! Isolating a simple factor with linear dependence on the available coordinate diameters. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]
variable {F : BallSystem (∀ i, T i)} {v₁ v₂ : ∀ i, T i}
  [∀ i, IsSimpleGroup (T i)]

omit [∀ i, IsSimpleGroup (T i)] in
theorem size_one (size : log (Nat.card (∀ i, T i)) ≤ X) (i : ι) :
    log (Nat.card (T i)) ≤ X := by
  classical
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective _ (onto T i)))).trans size

variable (na : ∀ i, ¬ IsMulCommutative (T i)) (big : 1 ≤ X) (sn : 0 ≤ s) (st : s ≤ t)
    (gen : Subgroup.closure ((base V δ).sets s : Set (∀ i, T i)) = ⊤)
    (seed : w ∈ (base V δ).sets t) (active : w i ≠ 1)
    (lift : ∀ j, w j ≠ 1 → ∀ y, y ∈ (point V δ j).sets t)
include na big sn st gen seed active lift

omit [∀ i, IsSimpleGroup (T i)] in
theorem leaves (j : ι) :
    ∃ v ∈ (base V δ).sets (8*X*t), v i ≠ 1 ∧ (i ≠ j → v j = 1) := by
  have p : 0 ≤ t := sn.trans st
  have b : t ≤ 8*X*t := le_mul_of_one_le_left p (by linarith)
  by_cases h : i ≠ j ∧ w j ≠ 1
  · obtain ⟨v,m,u,e⟩ := witness gen sn p (na i) h.1 (lift j h.2)
    exact ⟨_,(base V δ).mono (by nlinarith only [le_mul_of_one_le_left p big,st] :
      4*s+4*t ≤ 8*X*t) m,u,fun _ => e⟩
  exact ⟨_,(base V δ).mono b seed,active,fun n => by_contra fun u => h ⟨n,u⟩⟩

theorem isolate [DecidableEq ι] (size : log (Nat.card (∀ i, T i)) ≤ X) :
    ∀ y : T i, Pi.mulSingle i y ∈ (base V δ).sets (20000*X^6*t) := by
  have tn := sn.trans st
  have xn := zero_le_one.trans big
  have count := (Expenses.number T).trans (mul_le_mul_of_nonneg_left size (by norm_num))
  have e : (⌈2*X⌉₊:ℝ)*s ≤ 8*X*t :=
    mul_le_mul (by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X),big])
      st sn (by positivity)
  obtain ⟨z,n,m⟩ := combine (na i) size big count gen sn (by positivity) e
    (leaves na big sn st gen seed active lift)
  intro y
  apply (base V δ).mono _ (fill na (size_one size i) big (by positivity) tn n m (lift i active) y)
  have k := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ big (by decide : 2 ≤ 6)) tn
  linarith only [k,mul_nonneg (pow_nonneg xn 6) tn]

end BabaiDiameter.Coordinates
