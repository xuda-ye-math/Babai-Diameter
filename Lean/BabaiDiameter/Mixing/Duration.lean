import BabaiDiameter.Mixing.Descent

/-! A finite lazy walk suffices for all pairs of subspaces. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open Finset

noncomputable def run (ν : Law H) : ℕ → Law H
  | 0 => Law.pure 1
  | j+1 => convolve ν (run ν j)

variable [Finite V] [FiniteDimensional K V]
  {ρ : H →* (V ≃ₗ[K] V)} {ν : Law H} {m : ℝ}
  (move : Moving ρ ν m)
include move

theorem duration (U : Submodule K V) (j : ℕ)
    (pos : 0 < peak ρ U (run ν j) (finrank K V)) :
    (j : ℝ) + energy ρ U (run ν j) m ≤ energy ρ U (run ν 0) m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [run] at pos ⊢
    have a := ih (pos.trans_le (peak_step _ _ _ _ _))
    rw [Nat.cast_succ]
    linarith only [a,descent move pos]

theorem sufficient (U : Submodule K V) (j : ℕ)
    (large : 8*m*((finrank K V:ℝ)+1)*(finrank K V:ℝ)^4 < j) :
    peak ρ U (run ν j) (finrank K V) ≤ 0 := by
  by_contra! pos
  have h := duration move U j pos
  have b : 0 ≤ energy ρ U (run ν j) m :=
    mul_nonneg (mul_nonneg (by norm_num) move.pos.le) (sum_nonneg fun _ _ => peak_nn _ _ _ _)
  have upper := sum_le_sum (s:=range (finrank K V+1)) fun i _ =>
    (show peak ρ U (run ν 0) i ≤ _ from score_upper ρ U (run ν 0) i (best ρ U (run ν 0) i))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at upper
  have le := mul_le_mul_of_nonneg_left upper (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) move.pos.le)
  unfold energy at b h
  linarith only [b,h,le,large]


end BabaiDiameter.Mixing
