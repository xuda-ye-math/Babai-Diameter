import BabaiDiameter.ShortClass.Geometric

/-! A slow-growth step between the ninth and tenth powers of the size parameter. -/
set_option autoImplicit false
namespace BabaiDiameter.ShortClass
open Module Real Finset
open scoped commutatorElement

variable {G : Type*} [Group G]

noncomputable def volume (B : BallSystem G) (r : ℝ) : ℝ := log (B.sets r).card

theorem mono (B : BallSystem G) {s r : ℝ} (p : 0 ≤ s) (le : s ≤ r) : volume B s ≤ volume B r :=
  log_le_log (Nat.cast_pos.mpr (B.positive p)) (Nat.cast_le.mpr (card_le_card (B.mono le)))

theorem slow {X : ℝ} (one : 1 ≤ X) (high : 10^10 ≤ log X) (B : BallSystem G)
    (big : 0 < volume B 1) (cap : volume B (X^10) ≤ volume B 1 * log X) :
    ∃ r, X^9 ≤ r ∧ 20*r ≤ X^10 ∧ volume B (20*r) ≤ 11/10 * volume B r := by
  have pos : 0 < X := zero_lt_one.trans_le one
  obtain ⟨n,fit,grow⟩ := grid_size pos high
  let r := fun j : ℕ => 20^j * X^9
  have lo (j : ℕ) : X^9 ≤ r j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hi (j : ℕ) (h : j ≤ n) : r j ≤ X^10 := by
    rw [pow_succ' X 9]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 20)
      h).trans fit) (by positivity)
  by_contra! no
  have induction_step (j : ℕ) (h : j ≤ n) : volume B 1 * (11/10:ℝ)^j ≤ volume B (r j) := by
    induction j with
    | zero =>
      rw [pow_zero,mul_one]
      exact mono B zero_le_one ((one_le_pow₀ one).trans (lo 0))
    | succ j ih =>
      have eq : r (j+1) = 20 * r j := by unfold r; rw [pow_succ',mul_assoc]
      rw [eq,pow_succ' _ j,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
        (no (r j) (lo j) (eq ▸ hi _ h)).le
  exact (mul_lt_mul_of_pos_left grow big).not_ge ((induction_step n le_rfl).trans
    ((mono B (by unfold r; positivity) (hi n le_rfl)).trans cap))


end BabaiDiameter.ShortClass
