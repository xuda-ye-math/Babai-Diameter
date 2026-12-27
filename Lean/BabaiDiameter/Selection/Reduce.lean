import BabaiDiameter.Selection.Flip

/-! A sequence of products meeting every condition by repeated averaging. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset Real
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}

variable {hit : α → Finset α → Prop}

open scoped Classical in
theorem Covers.half (h : Covers hit) (B : Finset α) :
    ∃ A, 2*#{i ∈ B | ¬hit i A} ≤ B.card := by
  have b : (∑ A : Finset α, 2*#{i ∈ B | ¬hit i A}) ≤ ∑ _ : Finset α, B.card := by
    simp_rw [card_filter]
    rw [← mul_sum,sum_comm,mul_sum]
    apply (sum_le_sum (s:=B) (fun i _ => h.average i)).trans
    simp only [sum_const,smul_eq_mul,mul_one]
    exact (Nat.mul_comm _ _).le
  obtain ⟨A,_,e⟩ := exists_le_of_sum_le univ_nonempty b
  exact ⟨A,e⟩

theorem Covers.repeated (h : Covers hit) (B : Finset α) (n : ℕ) (bound : B.card < 2^n) :
    ∃ t : Fin n → Finset α, ∀ i ∈ B, ∃ j, hit i (t j) := by
  induction n generalizing B with
  | zero =>
    refine ⟨Fin.elim0,fun i a => ?_⟩
    exact False.elim (bound.not_ge (card_pos.mpr ⟨i,a⟩))
  | succ n ih =>
    classical
    obtain ⟨A,p⟩ := h.half B
    rw [pow_succ'] at bound
    obtain ⟨t,b⟩ := ih _ (lt_of_mul_lt_mul_left (p.trans_lt bound) (Nat.zero_le 2))
    refine ⟨Fin.cons A t,fun i a => ?_⟩
    by_cases m : hit i A
    · exact ⟨0,by simpa using m⟩
    obtain ⟨j,c⟩ := b i (mem_filter.mpr ⟨a,m⟩)
    exact ⟨j.succ,by simpa using c⟩

end BabaiDiameter.Selection
