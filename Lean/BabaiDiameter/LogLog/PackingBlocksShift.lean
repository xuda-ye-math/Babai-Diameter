import BabaiDiameter.LogLog.PackingBlocksGrowth

/-! Consecutive scales with room for metric distortion and loss of mass. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

def slack (d M : ℝ) := 1/M^20/d

structure Shift (a b : Scale) (k d M : ℝ) : Prop extends Relax a b where
  old : Regular a k d
  new : Regular b k d
  gap : b.q + slack d M ≤ a.q
  grow : a.r + 1/M^1000 ≤ b.r
  widen : a.ξ + 2*a.r + 1/M^1000 ≤ b.ξ

def stages (k d M : ℝ) (i : ℕ) : Scale where
  r := 1/M^10+i*(2/M^1000)
  q := (2/k^50-i*(1/M^20))/d
  ξ := 1/k^200+i*(10/M^10)

variable {I : Type} [Fintype I] {s : Space I} {k d M : ℝ} {a b : Scale} {i j : I}

private theorem tiny {c : ℝ} {m n l : ℕ} (h : 1 ≤ M) (u : c ≤ M)
    (le : m+1+n ≤ l) : M^m*(c/M^l) ≤ 1/M^n := by
  have mp := zero_lt_one.trans_le h
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ M^m*M*M^n := by gcongr
    _ = M^(m+1+n) := by rw [pow_add, pow_succ]
    _ ≤ _ := pow_le_pow_right₀ h le

theorem Bounds.slack_pos (h : Bounds s k d M) : 0 < slack d M := by
  have mp := h.Mpos
  have dp := h.dpos
  unfold slack
  positivity

private theorem control {i : ℕ} (h : Bounds s k d M) (le : i ≤ ⌈M^5⌉₊) :
    (i:ℝ) ≤ M^6 := by
  have mp := h.Mpos
  have m : 2 ≤ M := le_trans (by norm_num) h.Mbig
  refine (Nat.cast_le.mpr le).trans ((Nat.ceil_lt_add_one (by positivity : 0 ≤ M^5)).le.trans ?_)
  have z := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ M^5)
  rw [pow_succ M 5]
  linarith only [z,one_le_pow₀ (n := 5) h.Mone]

set_option maxRecDepth 4096 in
private theorem radius {i : ℕ} (h : Bounds s k d M) (le : i ≤ ⌈M^5⌉₊) :
    (stages k d M i).r ≤ 2/M^10 := by
  have mp := h.Mpos
  have u : 2 ≤ M := le_trans (by norm_num) h.Mbig
  have v := tiny h.Mone u (by decide : (6:ℕ)+1+10 ≤ 1000)
  have w := (mul_le_mul_of_nonneg_right (control h le)
    (by positivity : 0 ≤ 2/M^1000)).trans v
  change 1/M^10+i*(2/M^1000) ≤ 2/M^10
  rw [show 2/M^10 = 1/M^10+1/M^10 by ring]
  exact add_le_add le_rfl w

private theorem less {j : ℕ} (h : Bounds s k d M) (le : j ≤ 1000) :
    1/M ≤ 1/k^j :=
  one_div_le_one_div_of_le (pow_pos h.kpos j) ((pow_le_pow_right₀ h.kone le).trans h.mb)

set_option maxRecDepth 4096 in
private theorem regular {i : ℕ} (h : Bounds s k d M) (le : i ≤ ⌈M^5⌉₊) :
    Regular (stages k d M i) k d := by
  have kp := h.kpos
  have dp := h.dpos
  have mp := h.Mpos
  have t := tiny h.Mone (show 2 ≤ M by linarith only [h.Mbig]) (by decide : (0:ℕ)+1+1 ≤ 10)
  rw [pow_zero,one_mul,pow_one] at t
  have u := tiny h.Mone (show 10 ≤ M by linarith only [h.Mbig]) (by decide : (6:ℕ)+1+1 ≤ 10)
  rw [pow_one] at u
  have v := tiny h.Mone h.Mone (by decide : (6:ℕ)+1+1 ≤ 20)
  rw [pow_one] at v
  have e := less h (by decide : 200 ≤ 1000)
  have q := (mul_le_mul_of_nonneg_right (control h le) (by positivity : 0 ≤ 1/M^20)).trans
    (v.trans (less h (by decide : 50 ≤ 1000)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [stages]
    positivity
  · exact (radius h le).trans (t.trans (e.trans (le_add_of_nonneg_right (by positivity))))
  · have w := (mul_le_mul_of_nonneg_right (control h le)
      (by positivity : 0 ≤ 10/M^10)).trans (u.trans e)
    exact (add_le_add le_rfl w).trans_eq (by ring)
  · simp only [stages]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ dp.le
    have z : 0 < 1/k^50 := by positivity
    rw [show 1/(2*k^50) = (1/k^50)/2 by ring, show 2/k^50 = 2*(1/k^50) by ring]
    linarith only [z,q]
  · exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) dp.le

set_option maxRecDepth 4096 in
theorem Bounds.shift {i : ℕ} (h : Bounds s k d M) (hi : i < ⌈M^5⌉₊) :
    Shift (stages k d M i) (stages k d M (i+1)) k d M := by
  have mp := h.Mpos
  have old := regular h hi.le
  have new := regular h hi
  have e₁ : (stages k d M (i+1)).r = (stages k d M i).r + 2/M^1000 := by
    simp only [stages,Nat.cast_succ]
    ring
  have e₂ : (stages k d M (i+1)).q + slack d M = (stages k d M i).q := by
    simp only [stages,Nat.cast_succ,slack]
    ring
  have e₃ : (stages k d M (i+1)).ξ = (stages k d M i).ξ + 10/M^10 := by
    simp only [stages,Nat.cast_succ]
    ring
  have r : (stages k d M i).r + 1/M^1000 ≤ (stages k d M (i+1)).r := by
    rw [e₁]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have w : (stages k d M i).ξ ≤ (stages k d M (i+1)).ξ := by
    rw [e₃]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨⟨(le_add_of_nonneg_right (by positivity)).trans r,
    (le_add_of_nonneg_right h.slack_pos.le).trans_eq e₂,w⟩,old,new,e₂.le,r,?_⟩
  rw [e₃,add_assoc]
  apply add_le_add le_rfl
  have u := inv_powers h.Mone (by decide : (10:ℕ) ≤ 1000)
  have v : 0 ≤ 1/M^10 := by positivity
  calc
    _ ≤ 2*(2/M^10) + 1/M^10 := add_le_add (by gcongr; exact radius h hi.le) u
    _ ≤ 10/M^10 := by
      rw [show 2/M^10 = 2*(1/M^10) by ring,show 10/M^10 = 10*(1/M^10) by ring]
      linarith only [v]

theorem Bounds.count (h : Bounds s k d M) : 1/M^80 ≤ d/M^5*slack d M := by
  have dp := h.dpos
  refine (inv_powers h.Mone (by decide : (25:ℕ) ≤ 80)).trans_eq ?_
  unfold slack
  field_simp

theorem Bounds.cost (h : Bounds s k d M) :
    (2*d/M^5+d/M^5)*(8*k^4/d) ≤ 1/M^4 := by
  have kp := h.kpos
  have dp := h.dpos
  have mp := h.Mpos
  have kM : 24*k^4 ≤ M := by
    calc
      _ ≤ k*k^4 := mul_le_mul_of_nonneg_right (by linarith only [h.kbig]) (by positivity)
      _ = k^5 := by ring
      _ ≤ _ := (pow_le_pow_right₀ h.kone (by decide : (5:ℕ) ≤ 1000)).trans h.mb
  rw [← add_div]
  field_simp
  linarith only [kM]

theorem Bounds.total (h : Bounds s k d M) :
    1/M^80 + (1/M^4 + 1/M^4) ≤ 1/M^3 := by
  have mp := h.Mpos
  have u := inv_powers h.Mone (by decide : (4:ℕ) ≤ 80)
  have b : 1/M^4 + (1/M^4 + 1/M^4) ≤ 1/M^3 := by
    rw [show 1/M^4 + (1/M^4 + 1/M^4) = 3/M^4 by ring]
    field_simp
    linarith only [h.Mbig]
  exact (add_le_add u le_rfl).trans b

end BabaiDiameter.LogLog.Packing.Light
