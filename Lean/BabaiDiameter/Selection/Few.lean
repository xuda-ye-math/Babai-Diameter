import BabaiDiameter.Selection.Reduce

/-! Logarithmically many separating products for polynomially many conditions. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset Real
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}

variable {hit : α → Finset α → Prop}

theorem log_large (big : 10^10 ≤ Y) : 1 ≤ log Y := by
  have t := log_le_log (show (0:ℝ) < 2^2 by norm_num) (by linarith only [big] : 2^2 ≤ Y)
  rw [log_pow] at t
  norm_num at t
  linarith only [t,Vtlean.NonVN.half_le_log_two]

noncomputable def depth (Y : ℝ) := ⌈20*log Y⌉₊

theorem depth_le (big : 10^10 ≤ Y) : (depth Y:ℝ) ≤ 21*log Y := by
  unfold depth
  linarith only [log_large big,Nat.ceil_lt_add_one
    (by linarith only [log_large big] : 0 ≤ 20*log Y)]

theorem depth_lt (big : 10^10 ≤ Y) : Y^9 < (2:ℝ)^depth Y := by
  have y : 0 < Y := by linarith
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  have z : (20:ℝ)*log Y ≤ depth Y := Nat.le_ceil _
  have c := mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two
    (Nat.cast_nonneg (α:=ℝ) (depth Y))
  norm_num
  linarith only [z,c,log_large big]

theorem Covers.few (h : Covers hit) (big : 10^10 ≤ Y) (size : (Fintype.card α : ℝ) ≤ Y^9) :
    ∃ t : Fin (depth Y) → Finset α, ∀ i, ∃ j, hit i (t j) := by
  have p : univ.card (α:=α) < 2^depth Y := by
    rw [card_univ]
    exact_mod_cast size.trans_lt (depth_lt big)
  obtain ⟨t,w⟩ := h.repeated _ _ p
  exact ⟨t,fun i => w i (mem_univ i)⟩

end BabaiDiameter.Selection
