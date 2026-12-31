import BabaiDiameter.LogLog.FrameGeneration
import BabaiDiameter.LogLog.Transition

/-! Integer parameters for the commutator trees. The outer height is
a small linear fraction of the depth. The inner height and the radius
of each Hamming ball are much smaller. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Budget
open Real
variable {s : Scales} {k r i : ℕ} {f β : ℝ}

private theorem length_bound (s : Scales) :
    (Length.total (10*(1+log s.P)^2) : ℝ) ≤ 10^8*s.ℓ := by
  have one : 1 ≤ log s.P := s.W1.trans s.W_le_logP
  have pos : 0 < log s.P := zero_lt_one.trans_le one
  have le : 1+10*(1+log s.P)^2 ≤ 50*(log s.P)^2 := by
    nlinarith only [one,mul_le_mul_of_nonneg_left one pos.le]
  have h := log_le_log (by positivity) le
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at h
  unfold Length.total
  have nn : 0 ≤ log (1+10*(1+log s.P)^2) :=
    log_nonneg (le_add_of_nonneg_right (by positivity))
  apply (Nat.floor_le (by positivity)).trans
  linarith only [h,log_le_sub_one_of_pos (show (0:ℝ) < 50 by norm_num),
    s.loglogP_upper,s.ℓ1]

private theorem radius_bound (wide : 10^40*s.ℓ ≤ r) (fit : (k:ℝ)/10^20 ≤ r) :
    (⌈√(k:ℝ)⌉₊:ℝ) ≤ (r:ℝ)/10^8 := by
  have big : (10:ℝ)^40 ≤ r := by linarith only [wide,s.ℓ1]
  have root : √(k:ℝ) ≤ (r:ℝ)/10^9 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [fit,mul_le_mul_of_nonneg_left big (Nat.cast_nonneg r)]
  linarith only [root,Nat.ceil_lt_add_one (sqrt_nonneg (k:ℝ)),big]

theorem lengths (hi : (k:ℝ) ≤ 10^13*log f) (lo : 10^60*s.ℓ ≤ k) :
    ∃ a i r : ℕ, 1 ≤ a ∧ 3*a+Length.total (10*(1+log s.P)^2) ≤ i ∧
      k ≤ a*a ∧ 10^5*(i+a) ≤ r ∧ r+i+⌈10^7*s.ℓ⌉₊ < k ∧
      10^40*s.ℓ ≤ r ∧ 10^6*(r:ℝ) ≤ log f := by
  let r := ⌈(k:ℝ)/10^20⌉₊
  let a := ⌈√(k:ℝ)⌉₊
  let i := 3*a+Length.total (10*(1+log s.P)^2)
  have fit : (k:ℝ)/10^20 ≤ r := Nat.le_ceil _
  have upper : (r:ℝ) < (k:ℝ)/10^20 + 1 := Nat.ceil_lt_add_one (by positivity)
  have wide : 10^40*s.ℓ ≤ r := by linarith only [fit,lo]
  have small : (a:ℝ) ≤ (r:ℝ)/10^8 := radius_bound wide fit
  have ap : 1 ≤ a := Nat.ceil_pos.mpr (sqrt_pos.mpr (by linarith only [lo,s.ℓ1]))
  have cover : k ≤ a*a := by
    have hr : √(k:ℝ) ≤ (a:ℝ) := Nat.le_ceil _
    have e := pow_le_pow_left₀ (sqrt_nonneg _) hr 2
    rw [sq_sqrt (Nat.cast_nonneg k),sq] at e
    exact_mod_cast e
  have ip : (i:ℝ) ≤ (r:ℝ)/10^6 := by
    unfold i
    push_cast
    linarith only [small,wide,length_bound s,s.ℓp]
  refine ⟨a,i,r,ap,le_rfl,cover,?_,?_,wide,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [ip,small,Nat.cast_nonneg (α := ℝ) r]
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    have ep := s.ℓp
    linarith only [ip,upper,lo,s.ℓ1,
      Nat.ceil_lt_add_one (show 0 ≤ 10^7*s.ℓ by positivity)]
  · linarith only [upper,hi,lo,s.ℓ1]

structure Room (s : Scales) (f β : ℝ) (r i : ℕ) : Prop where
  fp : 0 < f
  bp : 0 < β
  wide : 10^40*s.ℓ ≤ r
  small : 10^6*(r:ℝ) ≤ log f
  size : log f ≤ s.W
  mass : log f - 6*s.ℓ ≤ log β
  height : ((r+i:ℕ):ℝ) ≤ 2*(r:ℝ)

theorem room (fp : 1 ≤ f) (size : log f ≤ s.W)
    (mass : f/(2*s.W^5) ≤ β) (wide : 10^40*s.ℓ ≤ r)
    (small : 10^6*(r:ℝ) ≤ log f) (le : i ≤ r) : Room s f β r i := by
  have p : 0 < f := zero_lt_one.trans_le fp
  have wp := s.Wp
  have h := log_le_log (by positivity) mass
  rw [log_div p.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,s.logW,Nat.cast_ofNat] at h
  refine ⟨p,lt_of_lt_of_le (by positivity) mass,wide,small,size,?_,?_⟩
  · linarith only [h,log_two_lt_d9,s.ℓ1]
  · rw [Nat.cast_add]
    linarith only [Nat.cast_le (α := ℝ) |>.mpr le]

end BabaiDiameter.LogLog.Depth.Budget
