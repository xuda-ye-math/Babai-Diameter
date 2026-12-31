import BabaiDiameter.LogLog.PackingTableScale

/-! A common choice of radii for the three record bounds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

variable {s : Scales}

theorem assemble (w : World s) {B M T : ℝ}
    (b : s.W^4 ≤ B) (ml : s.W^5 ≤ M) (bm : B ≤ M)
    (derived : (4:ℝ)^(depth s) ≤ B) (huge : B^10000000 ≤ M)
    (room : M^100000000 ≤ T) (spectral : (s.W^2)^1000000 ≤ T)
    (high : T^100 ≤ (s.R:ℝ)^(0.009:ℝ)) : Nonempty (Rates s) := by
  have wl : 10^30 ≤ s.W := width w (by decide)
  have wp := s.Wp
  have k : 10^30 ≤ s.W^2 := wl.trans (le_self_pow₀ s.W1 (by decide))
  have size : 10*s.W ≤ (s.W^2)^2/10 := by
    have h : 100 ≤ s.W := by linarith only [wl]
    linarith only [mul_le_mul_of_nonneg_right h wp.le,
      pow_le_pow_right₀ s.W1 (show 2 ≤ 4 by decide)]
  have mp : 20 ≤ M := ((by linarith only [wl] : 20 ≤ s.W).trans
    (le_self_pow₀ s.W1 (by decide))).trans ml
  have m1 : 1 ≤ M := by linarith only [mp]
  have pos : 0 < M := zero_lt_one.trans_le m1
  have highM {i : ℕ} (hp : 0 < i) : 20 ≤ M^i :=
    mp.trans (le_self_pow₀ m1 hp.ne')
  refine ⟨⟨s.W^2,B,M,T,M^5000001,M^5000002,M^5000003,k,count_upper w,size,
    le_self_pow₀ (one_le_pow₀ s.W1) (by decide),?_,?_,huge,room,spectral,high,
    (by norm_num : (10:ℝ) ≤ 20) |>.trans (highM (by decide)),?_,?_,?_,
    (by norm_num : (2:ℝ) ≤ 20) |>.trans (highM (by decide)),?_,?_⟩⟩
  · rw [←pow_mul]
    exact b
  · exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num) _).trans derived
  · refine (mul_le_mul_of_nonneg_right ((test_upper w).trans ml)
      (by positivity : 0 ≤ M^5000001)).trans_eq ?_
    exact (pow_succ' M 5000001).symm
  · refine (mul_le_mul_of_nonneg_right (derived.trans bm)
      (by positivity : 0 ≤ M^5000002)).trans_eq ?_
    exact (pow_succ' M 5000002).symm
  · rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (show 2 ≤ M by linarith only [mp])
      (by positivity : 0 ≤ M^5000000)).trans_eq (pow_succ M 5000000).symm
  · have a : 4*M^5000003 ≤ M^5000004 := by
      rw [pow_succ' M 5000003]
      exact mul_le_mul_of_nonneg_right (by linarith only [mp]) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) a 2).trans ?_
    rw [←pow_mul]
    exact (pow_le_pow_right₀ m1 (by decide)).trans room
  · refine (mul_le_mul_of_nonneg_right mp (by positivity : 0 ≤ M^5000003)).trans ?_
    rw [←pow_succ']
    exact (pow_le_pow_right₀ m1 (by decide)).trans room

theorem rates (w : World s) : Nonempty (Rates s) := by
  apply assemble w (B:=s.W^(10^70:ℕ)) (M:=s.W^(10^80:ℕ)) (T:=s.W^(10^90:ℕ))
    (pow_le_pow_right₀ s.W1 (by decide)) (pow_le_pow_right₀ s.W1 (by decide))
    (pow_le_pow_right₀ s.W1 (by decide)) (derived_bound s) _ _ _ (smoothing_bound w)
  all_goals rw [←pow_mul]; exact pow_le_pow_right₀ s.W1 (by decide)

end Tables
end BabaiDiameter.LogLog.Packing
