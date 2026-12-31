import BabaiDiameter.LogLog.SparseBound

/-! Parameters for the two nested commutator constructions, their word
lengths, and the total number of conjugates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse

variable (s : Scales)

def depth := Length.total s.a.Y
def radius := s.a.W^3
def rounds := ⌈4*s.ℓ^10*s.W^2⌉₊
def length (i : ℕ) := radius s + i * (2*radius s)
def cost (j i : ℕ) := 8^i * (s.P:ℝ)^j

theorem radius_eq : (radius s : ℝ) = s.W^3 := by rw [radius,Nat.cast_pow]; rfl

theorem length_succ (i : ℕ) : length s (i+1) = length s i + 2*radius s := by
  rw [length,length,Nat.succ_mul,Nat.add_assoc]

theorem depth_le : (depth s : ℝ) ≤ 10^8*s.W := by
  have le := log_le_log (by positivity : 0 < 1 + (s.a.Y:ℝ))
    (by linarith only [s.Y2] : 1 + (s.a.Y:ℝ) ≤ 2 * (s.a.Y:ℝ))
  rw [log_mul (by norm_num) s.Yp.ne',s.logY] at le
  rw [depth,Length.total]
  have nn : 0 ≤ log (1+(s.a.Y:ℝ)) := log_nonneg (by linarith only [s.Y2])
  exact (Nat.floor_le (by positivity)).trans (by
    linarith only [le,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_lt_d9.le s.Wp.le,s.W1])

theorem length_fit {i : ℕ} (hi : i ≤ depth s) : (length s i:ℝ) ≤ s.W^5/10 := by
  have a : (i:ℝ) ≤ 10^8*s.W := (Nat.cast_le.mpr hi).trans (depth_le s)
  have b : 10*(1+2*(i:ℝ)) ≤ s.W^2 := by nlinarith only [a,s.W_large]
  unfold length
  push_cast
  rw [radius_eq]
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg s.Wp.le 3)]

theorem radius_fit : (radius s:ℝ) ≤ s.W^5/10 := by
  simpa only [length,zero_mul,add_zero] using length_fit s (Nat.zero_le _)

theorem rounds_le : (rounds s:ℝ) ≤ s.ℓ^11*s.W^2 := by
  have p := s.ℓp
  have a := mul_le_mul_of_nonneg_right s.ℓ_large
    (show 0 ≤ s.ℓ^10*s.W^2 by positivity)
  have b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=10) s.ℓ1)
    (one_le_pow₀ (n:=2) s.W1)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*s.ℓ^10*s.W^2)).le.trans
    (by linarith only [a,b])

theorem rounds_fit : rounds s ≤ radius s := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [radius_eq,pow_succ']
  exact (rounds_le s).trans (mul_le_mul_of_nonneg_right (s.ℓpow (by decide)) (sq_nonneg _))

theorem rounds_gt {n : ℕ} (small : log n ≤ s.ℓ^10*s.W^2) :
    n < 2^rounds s := by
  by_contra! h
  have a : (2:ℝ)^rounds s ≤ n := by exact_mod_cast h
  have b := (log_le_log (by positivity) a).trans small
  rw [log_pow] at b
  have lo : 4*s.ℓ^10*s.W^2 ≤ (rounds s:ℝ) := Nat.le_ceil _
  have lp := s.ℓp
  have wp := s.Wp
  linarith only [b,lo,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (rounds s)),show 0 < s.ℓ^10*s.W^2 by positivity]

theorem W_room : s.W^6 ≤ (s.P:ℝ) := by
  rw [← log_le_log_iff (pow_pos s.Wp _) s.Pp,log_pow,s.logW]
  have a : 6*s.ℓ ≤ s.W := by
    nlinarith only [s.ℓ_large,s.ℓpow (n:=2) (by decide)]
  push_cast
  exact a.trans s.W_le_logP

theorem letters : 2*(s.W^5/10 * (s.P:ℝ)^10) + (s.P:ℝ)^10 ≤ (s.P:ℝ)^11 := by
  have le : 2*(s.W^5/10) + 1 ≤ (s.P:ℝ) := by
    apply le_trans _ (W_room s)
    linarith only [mul_le_mul_of_nonneg_right s.W_large (pow_nonneg s.Wp.le 5),
      one_le_pow₀ (n:=5) s.W1]
  linarith only [mul_le_mul_of_nonneg_right le (pow_nonneg s.Pp.le 10)]

theorem initial_cost :
    (rounds s:ℝ)*(s.P:ℝ)^11+(rounds s:ℝ)*(s.P:ℝ)^11 ≤ (s.P:ℝ)^12 := by
  have hi := (Nat.cast_le (α:=ℝ) |>.mpr (rounds_fit s)).trans (radius_fit s)
  have le : 2*(rounds s:ℝ) ≤ (s.P:ℝ) := by
    linarith only [hi,(pow_le_pow_right₀ s.W1 (by decide : 5 ≤ 6)).trans (W_room s),
      pow_nonneg s.Wp.le 5]
  linarith only [mul_le_mul_of_nonneg_right le (pow_nonneg s.Pp.le 11)]

theorem closure_cost : overhead ((s.P:ℝ)^10) s.a.Y + (s.P:ℝ)^20 ≤ (s.P:ℝ)^30 := by
  have a : (⌈2*(s.a.Y:ℝ)⌉₊:ℝ) ≤ 3*s.P := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(s.a.Y:ℝ)),
      s.Y_bound,s.P_large]
  unfold overhead
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 21 ≤ 30))
  linarith only [mul_le_mul_of_nonneg_right a (pow_nonneg s.Pp.le 10),
    pow_le_pow_right₀ s.P1 (by decide : 11 ≤ 20),pow_nonneg s.Pp.le 20,
    mul_le_mul_of_nonneg_right s.P_large (pow_nonneg s.Pp.le 20)]

theorem cost_fit {i j k : ℕ} (hi : i ≤ depth s) (hj : j+2 ≤ k) :
    cost s j i ≤ (s.P:ℝ)^k := by
  have le : (8:ℝ)^i ≤ (s.P:ℝ)^2 := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hi).trans
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (Exclude.cap s) 2)
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_of_nonneg_right le (pow_nonneg s.Pp.le j)).trans
  rw [← pow_add,Nat.add_comm]
  exact pow_le_pow_right₀ s.P1 hj

theorem cost_step {j i : ℕ} (hj : 12 ≤ j) :
    2*cost s j i + 2*(2*(s.P:ℝ)^12 + cost s j i) ≤ cost s j (i+1) := by
  have le := (pow_le_pow_right₀ s.P1 hj).trans
    (le_mul_of_one_le_left (pow_nonneg s.Pp.le j)
      (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 8)))
  unfold cost
  rw [pow_succ (8:ℝ)]
  linarith only [le]

variable {s} {m : ℕ} (large : 10^600 ≤ s.q) (ml : (m:ℝ) ≤ 10^501*s.W)
include large in
theorem charge : 10^8*10^501 ≤ s.ℓ := by
  rw [← pow_add]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 8+501 ≤ 600)).trans
    (large.trans s.q_le)

theorem packet_aux {c : ℝ} (le : 10^8*c ≤ s.ℓ) (h : (m:ℝ) ≤ c*s.W) :
    ((depth s*m:ℕ):ℝ) ≤ s.ℓ*s.W^2 := by
  rw [Nat.cast_mul]
  have a := mul_le_mul (depth_le s) h (Nat.cast_nonneg _) (by have := s.Wp; positivity)
  linarith only [a,mul_le_mul_of_nonneg_right le (sq_nonneg s.W)]

include large ml

theorem word_cost : (m:ℝ)*(s.P:ℝ)^11 ≤ (s.P:ℝ)^12 := by
  have a : (m:ℝ) ≤ (s.P:ℝ) :=
    ml.trans ((mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 501 ≤ 600)).trans
        (large.trans (s.q_le.trans s.ℓ_le))) s.Wp.le).trans
      (by rw [← sq]; exact (pow_le_pow_right₀ s.W1 (by decide)).trans (W_room s)))
  rw [pow_succ' (s.P:ℝ) 11]
  exact mul_le_mul_of_nonneg_right a (pow_nonneg s.Pp.le _)

theorem packet : ((depth s*m:ℕ):ℝ) ≤ s.ℓ*s.W^2 :=
  packet_aux (charge large) ml

theorem packet_fit : depth s*m ≤ radius s := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [radius_eq,pow_succ']
  exact (packet large ml).trans (mul_le_mul_of_nonneg_right s.ℓ_le (sq_nonneg _))

theorem count_fit {i : ℕ} (hi : i ≤ rounds s) :
    ((rounds s + i*(depth s*m):ℕ):ℝ) ≤ s.W^5 := by
  have h := mul_le_mul ((Nat.cast_le (α:=ℝ) |>.mpr hi).trans (rounds_le s))
    (packet large ml) (Nat.cast_nonneg _) (by have := s.ℓp; positivity)
  have le : s.ℓ^12 + 1 ≤ s.W := by
    apply le_trans _ (s.ℓpow (n:=13) (by decide))
    linarith only [mul_le_mul_of_nonneg_right s.ℓ_large (pow_nonneg s.ℓp.le 12),
      one_le_pow₀ (n:=12) s.ℓ1]
  have a := (Nat.cast_le (α:=ℝ) |>.mpr (rounds_fit s)).trans_eq (radius_eq s)
  rw [Nat.cast_add,Nat.cast_mul i]
  linarith only [h,a,pow_le_pow_right₀ s.W1 (by decide : 3 ≤ 4),
    mul_le_mul_of_nonneg_right le (pow_nonneg s.Wp.le 4)]

end Sparse
end BabaiDiameter.LogLog
