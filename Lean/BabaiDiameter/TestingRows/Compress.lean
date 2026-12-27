import BabaiDiameter.TestingRows.Pool

/-! Compressing the values of all candidate columns by the same list of products. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

variable [Fintype J] (Z : J → Finset (α → ℂˣ))

omit [DecidableEq J] [Fintype J] in
theorem witnesses [Nonempty α] :
    ∃ f : Tests Z → α, ∀ p : Tests Z, p.2.1.val = p.2.2.val ∨ p.2.1.val (f p) ≠ p.2.2.val (f p) := by
  have t (p : Tests Z) : ∃ a, p.2.1.val = p.2.2.val ∨ p.2.1.val a ≠ p.2.2.val a := by
    by_cases e : p.2.1.val = p.2.2.val
    · exact ⟨Classical.arbitrary α,.inl e⟩
    obtain ⟨a,q⟩ := not_forall.mp (mt funext e)
    exact ⟨a,.inr q⟩
  choose f q using t
  exact ⟨f,q⟩

omit [DecidableEq J] in
theorem compress [Nonempty α] (big : 10^10 ≤ Y) (le : (Fintype.card (Tests Z):ℝ) ≤ Y^9) :
    ∃ f : Tests Z → α, ∃ t : Fin (depth Y) → Finset (Tests Z),
      ∀ j, ∀ u ∈ Z j, ∀ v ∈ Z j,
        (∀ a, (∏ i ∈ t a, u (f i)) = ∏ i ∈ t a, v (f i)) → u = v := by
  classical
  obtain ⟨f,sep⟩ := witnesses Z
  let hit := fun (p : Tests Z) (A : Finset (Tests Z)) => p.2.1.val = p.2.2.val ∨
    (∏ i ∈ A, p.2.1.val (f i)) ≠ ∏ i ∈ A, p.2.2.val (f i)
  have step : Covers hit := by
    intro p A out
    by_contra m
    have b := not_or.mp (not_or.mp m).1
    have c := not_not.mp (not_or.mp (not_or.mp m).2).2
    rw [prod_insert out,prod_insert out,not_not.mp b.2] at c
    exact (sep p).resolve_left b.1 (mul_right_cancel c)
  obtain ⟨t,h⟩ := step.few big le
  refine ⟨f,t,fun j u hu v hv eq => ?_⟩
  obtain ⟨a,b⟩ := h ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩
  exact b.resolve_right (fun r => r (eq a))

end BabaiDiameter.TestingRows
