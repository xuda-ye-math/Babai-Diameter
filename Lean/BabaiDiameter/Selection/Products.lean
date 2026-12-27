import BabaiDiameter.Selection.Few

/-! Short products of any selected subcollection of commuting elements. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset
open Real (log log_pow log_le_log log_nonneg)
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}
open Matrix Diagonal Blocks
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {d : G → I → ℂ} {L : Subgroup G}
  {e : I → J} {π : G → Equiv.Perm J} {x y z : G} {i j : I} {k n : ℕ}

omit [DecidableEq α] in
theorem fit (h : Chart V s Y M) (bound : (Fintype.card α:ℝ) ≤ Y^k) (A : Finset α) (n : ℕ) :
    A.card * (s*Y^n) ≤ s*Y^(n+k) := by
  have e := (Nat.cast_le.mpr (card_le_univ A)).trans bound
  apply (mul_le_mul_of_nonneg_right e (h.nn n)).trans_eq
  rw [pow_add]
  ac_rfl

variable {f : α → G}
omit [DecidableEq α] [Fintype α] in
theorem pairwise (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) (sub : ∀ i, f i ∈ L) (A : Finset α) :
    (A : Set α).Pairwise (Function.onFun Commute f) :=
  fun i _ j _ _ => comm _ (sub i) _ (sub j)

omit [DecidableEq α] in
theorem products (h : Chart V s Y M)
    (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) (sub : ∀ i, f i ∈ L)
    (short : ∀ i, Within V s Y n (f i)) (bound : (Fintype.card α:ℝ) ≤ Y^k) (A : Finset α) :
    A.noncommProd f (pairwise comm sub A) ∈ L ∧
    Within V s Y (n+k) (A.noncommProd f (pairwise comm sub A)) := by
  classical
  refine ⟨noncommProd_induction _ _ _ (· ∈ L) (fun _ _ => L.mul_mem)
    L.one_mem (fun i _ => sub i),V.mono (fit h bound A n) ?_⟩
  induction A using Finset.induction_on with
  | empty => simpa using V.one (le_refl (0:ℝ))
  | @insert i A out ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ out,card_insert_of_notMem out,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm]
    exact V.mul (h.nn _) (mul_nonneg (by positivity) (h.nn _)) (short i) ih

end BabaiDiameter.Selection
