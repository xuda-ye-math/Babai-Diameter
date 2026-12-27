import BabaiDiameter.Expenses.Upper
import BabaiDiameter.Expenses.Combined

/-! Reduction of the second product estimate to counting short elements of soluble subgroups. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}
open Blocks Detection
attribute [local irreducible] Length.stretch
universe u
variable {T : ι → Type u} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  [Finite G] [Group.IsSolvable q.ker] [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

theorem short_log (r : Regime k X) (nn : 0 ≤ R) (le : R ≤ 4*X) :
    log (10*R+1) ≤ 10^6 * log X^2 := by
  have l := log_le_log (by positivity : 0 < 10*R+1)
    (show 10*R+1 ≤ 41*X by linarith only [le,r.xpos])
  rw [log_mul (by norm_num) (by linarith only [r.xpos])] at l
  nlinarith only [r.log_high,l,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 41)]

theorem second (bound : DegreeBound.{u} C) (cc : 1 ≤ C)
    (r : Regime k X) (small : log (Nat.card G) ≤ X)
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Chart F s (Length.stretch X) M)
    (l : Lifts.Lift F s q) (pay : SolubleBound F s U) :
    log (Nat.card (∀ i, T i)) + log (Nat.factorial (Nat.card ι)) ≤ 10^25*C*log X^2*U := by
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨a,p,u,inj⟩ := collect T
  have hi := combined inj (Detection.size (S:=F.sets s) l small)
  have lo := combined_soluble inj l pay
  have dg (i) := degree_cost bound cc r h (na i) (each r small h l i (na i))
  have cp : 1 ≤ 10^16*C := by linarith
  have c := charge p cp dg le_rfl (short_log r (by positivity) hi)
  have un : 0 ≤ U := by
    have t : 0 ≤ 4*U := le_trans (by positivity) lo
    linarith
  have cn := zero_le_one.trans cc
  linarith only [c,mul_le_mul_of_nonneg_right lo (mul_nonneg cn (sq_nonneg (log X))),
    mul_nonneg (mul_nonneg cn (sq_nonneg (log X))) un]

end BabaiDiameter.Expenses
