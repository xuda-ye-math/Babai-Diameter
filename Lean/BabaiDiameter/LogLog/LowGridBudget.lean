import BabaiDiameter.LogLog.LowChart

/-! A geometric grid fitting within both horizons has enough intervals
to control the growth of two increasing quantities simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Low
open Vtlean.NonVN Finset Real Screen
open scoped Classical
namespace Grid
variable {s : Scales} {x : Stage s} {w b : ℝ}

theorem logarithm (wp : 0 < w) : log w ≤ 2*√w := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr wp)
  rw [log_sqrt wp.le] at h
  linarith only [h]

def steps (w : ℝ) := ⌈100*√w⌉₊

theorem horizon (u : Span s s.J) (wp : 1 ≤ w) (hi : w ≤ 2*s.q*s.ℓ) :
    (w^600)^steps w ≤ (L s.J:ℝ) ∧ (L s.J:ℝ) ≤ (s.R:ℝ) := by
  have p : 0 < w := zero_lt_one.trans_le wp
  have n : (steps w:ℝ) ≤ 101*√w := by
    unfold steps
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 100*√w),
      one_le_sqrt.mpr wp]
  have room : 121200*w ≤ s.J/10^220 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ s.Jlo
    have q : 2*121200*10^220 ≤ s.q := (by norm_num : (2:ℝ)*121200*10^220 ≤ 10^230).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide)).trans u.large)
    linarith only [hi,mul_le_mul_of_nonneg_right q (mul_nonneg s.qp.le s.ℓp.le)]
  constructor
  · rw [← log_le_log_iff (by positivity) (lp _),log_pow,log_pow,Nat.cast_ofNat]
    apply le_trans _ (room.trans (ll s.J))
    calc
      _ ≤ (101*√w)*(600*(2*√w)) :=
        mul_le_mul n (mul_le_mul_of_nonneg_left (logarithm p) (by norm_num))
          (mul_nonneg (by norm_num) (log_nonneg wp)) (by positivity)
      _ = 121200*w := by linarith only [sq_sqrt p.le]
  · rw [← log_le_log_iff (lp _) s.Rp]
    change log (L s.J:ℝ) ≤ s.J
    linarith only [u.lh,s.Jp]

theorem log_range (bp : 0 < b) (wp : 1 ≤ w) {l r : ℝ}
    (lo : b/w^2 ≤ l) (hi : r ≤ 2*b) (rp : 0 < r) : log r-log l ≤ 5*√w := by
  have p := zero_lt_one.trans_le wp
  have h := sub_le_sub (log_le_log rp hi) (log_le_log (by positivity) lo)
  rw [log_div bp.ne' (by positivity),log_mul (by norm_num) bp.ne',log_pow,Nat.cast_ofNat] at h
  linarith only [h,log_two_lt_d9,logarithm p,one_le_sqrt.mpr wp]

theorem interval (bp : 0 < b) (wp : 1 ≤ w) (g c : ℕ → ℝ)
    (gm : Monotone g) (cm : Monotone c)
    (lo : 0 ≤ g 0) (clo : b/w^2 ≤ c 0)
    (hi : g (steps w) ≤ 2*b) (chi : c (steps w) ≤ 2*b) :
    ∃ i < steps w, g (i+1) ≤ g i+b/√w ∧ c (i+1) ≤ 2*c i := by
  have p := zero_lt_one.trans_le wp
  have sp := sqrt_pos.mpr p
  have cp (i : ℕ) : 0 < c i := (show 0 < b/w^2 by positivity).trans_le
    (clo.trans (cm (Nat.zero_le i)))
  let v (i : ℕ) := g i*√w + b*log (c i)
  by_contra! no
  have step (i : ℕ) (h : i < steps w) : v i + b/2 ≤ v (i+1) := by
    unfold v
    rcases le_or_gt (g (i+1)) (g i+b/√w) with small|big
    · have jump := log_le_log (mul_pos (by norm_num) (cp i)) (no i h small).le
      rw [log_mul (by norm_num) (cp i).ne'] at jump
      have gain : log (c i)+1/2 ≤ log (c (i+1)) := by linarith only [jump,log_two_gt_d9]
      linarith only [mul_le_mul_of_nonneg_right (gm (Nat.le_succ i)) sp.le,
        mul_le_mul_of_nonneg_left gain bp.le]
    · have gain := mul_le_mul_of_nonneg_right big.le sp.le
      rw [add_mul,div_mul_cancel₀ _ sp.ne'] at gain
      linarith only [gain,bp,mul_le_mul_of_nonneg_left
        (log_le_log (cp i) (cm (Nat.le_succ i))) bp.le]
  have sum (n : ℕ) (le : n ≤ steps w) : v 0+n*(b/2) ≤ v n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add (ih (Nat.le_of_succ_le le)) le_rfl).trans (step n le)
  have slack := log_range bp wp clo chi (cp _)
  have total := sum (steps w) le_rfl
  unfold v at total
  have n : 100*√w ≤ (steps w:ℝ) := Nat.le_ceil _
  linarith only [total,mul_le_mul_of_nonneg_left slack bp.le,
    mul_le_mul_of_nonneg_right n bp.le,mul_le_mul_of_nonneg_right hi sp.le,
    mul_nonneg lo sp.le,mul_pos bp sp]

end Grid
end BabaiDiameter.LogLog.Low
