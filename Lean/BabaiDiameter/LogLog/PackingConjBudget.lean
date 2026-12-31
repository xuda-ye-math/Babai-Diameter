import BabaiDiameter.LogLog.PackingConjStages

/-! Isolating the radii and probability budgets. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

structure Budget (k M T q m r : ℝ) (n : ℕ) : Prop where
  mp : 1 ≤ M
  cover : k^2 ≤ m
  big : 10^10 ≤ m
  lower : m^100 ≤ (n:ℝ)
  upper : (n:ℝ) ≤ m^110
  outer : ((n+2:ℕ):ℝ)*(2*M) ≤ M^5000000
  reach : q+n*(q+4*M) ≤ T
  small : 2*M ≤ T
  compare : (2+q+2)+(2+q+2) ≤ T
  motion : 1/T ≤ 1/m^400
  variation : 1/T ≤ r
  rp : 0 < r
  rs : r < 1
  budget : 100/m ≤ r^3
  short : 11*r ≤ 1/M^1000
  loss : (11+k)*r ≤ 1/k^30
  close : 6*r ≤ 1/k^25

private theorem depths {q m : ℝ} {n : ℕ} (mp : 100 ≤ M) (sq' : q^2 ≤ T)
    (room : M^100000000 ≤ T) (mdef : m = M^10000) (upper : (n:ℝ) ≤ m^110) :
    ((n+2:ℕ):ℝ)*(2*M) ≤ M^5000000 ∧ q+n*(q+4*M) ≤ T ∧ 2*M ≤ T ∧
    (2+q+2)+(2+q+2) ≤ T := by
  have a : 1 ≤ M := by linarith
  have b := zero_lt_one.trans_le a
  have np : (n:ℝ)+2 ≤ M^1100001 := by
    rw [mdef,← pow_mul] at upper
    rw [show 1100001 = 10000*110+1 by decide,pow_succ]
    have ge : 1 ≤ M^(10000*110:ℕ) := one_le_pow₀ a
    linarith only [upper,ge,mul_le_mul_of_nonneg_left mp (zero_le_one.trans ge)]
  have bound : 10*M^5000000 ≤ T := by
    calc
      _ ≤ M*M^5000000 := mul_le_mul_of_nonneg_right (by linarith only [mp]) (by positivity)
      _ = M^5000001 := (pow_succ' M 5000000).symm
      _ ≤ M^100000000 := pow_le_pow_right₀ a (by decide)
      _ ≤ T := room
  have outer : ((n:ℝ)+2)*(2*M) ≤ M^5000000 := by
    calc
      _ ≤ M^1100001 * M^2 := mul_le_mul np
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [mp]) b.le)
        (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ a (by decide)
  have sn : ((n:ℝ)+1)^2 ≤ M^5000000 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ M^1100001 by
      linarith only [np]) 2) ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ a (by decide)
  have l : M ≤ M^5000000 := le_self_pow₀ a (by decide)
  refine ⟨by simpa only [Nat.cast_add,Nat.cast_ofNat] using outer,?_,?_,?_⟩
  · linarith only [sq',sn,sq_nonneg (q-((n:ℝ)+1)),outer,bound,l,b]
  · linarith only [l,bound,b]
  linarith only [sq',sq_nonneg (q-2),mp,l,bound]

private theorem tail {a : ℝ} (mp : 100 ≤ M) (km : k ≤ M) (kp : 1 ≤ k)
    (n : ℕ) (le : n ≤ 1000) (small : a ≤ M^2) :
    a*(1/M^2000) ≤ 1/k^n := by
  have b : 1 ≤ M := kp.trans km
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    a*k^n ≤ M^2*M^n := mul_le_mul small (pow_le_pow_left₀ (by linarith) km _) (by positivity)
      (sq_nonneg _)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ b (by omega)

private theorem ceiling {m : ℝ} (mge : 10^10 ≤ m) :
    ∃ n : ℕ, m^100 ≤ (n:ℝ) ∧ (n:ℝ) ≤ m^110 := by
  have ml : 1 ≤ m := by linarith
  refine ⟨⌈m^100⌉₊,Nat.le_ceil _,?_⟩
  have two : 2 ≤ m := by linarith only [mge]
  have p : 1 ≤ m^100 := one_le_pow₀ ml
  calc
    _ ≤ m^100*m := by
      generalize m^100 = x at p ⊢
      have h := Nat.ceil_lt_add_one (zero_le_one.trans p)
      linarith only [h,p,mul_le_mul_of_nonneg_left two (zero_le_one.trans p)]
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ ml (by decide)

theorem budget {q B : ℝ} (big : 10^30 ≤ k) (kb : k^2 ≤ B)
    (huge : B^10000000 ≤ M) (room : M^100000000 ≤ T) (sqfit : q^2 ≤ T) :
    ∃ m r n, Budget k M T q m r n := by
  have kp : 1 ≤ k := by linarith
  have kk : k ≤ k^2 := le_self_pow₀ kp (by decide)
  have bm : B ≤ M := (le_self_pow₀ ((kp.trans kk).trans kb) (by decide)).trans huge
  have km := (kk.trans kb).trans bm
  have mp : 100 ≤ M := by linarith only [big,km]
  have m1 : 1 ≤ M := kp.trans km
  let m := M^10000
  have mm : M ≤ m := le_self_pow₀ m1 (by decide)
  have mge : 10^10 ≤ m := by linarith only [big,km,mm]
  obtain ⟨n,l,u⟩ := ceiling mge
  obtain ⟨outer,reach,small,compare⟩ := depths mp sqfit room rfl u
  have h : M ≤ M^2000 := le_self_pow₀ m1 (by decide)
  have b : 11+k ≤ M^2 := by
    have ge : 2*M ≤ M^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [mp]) (zero_le_one.trans m1)
    linarith only [ge,mp,km]
  refine ⟨m,1/M^2000,n,⟨m1,(kb.trans bm).trans mm,mge,l,u,outer,reach,small,
    compare,?_,?_,by positivity,?_,?_,?_,?_,?_⟩⟩
  · refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ room)
    unfold m
    rw [← pow_mul]
    exact pow_le_pow_right₀ m1 (by decide)
  · exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ m1 (by decide)).trans room)
  · generalize M^2000 = x at h ⊢
    rw [div_lt_iff₀ (zero_lt_one.trans_le (m1.trans h)),one_mul]
    have mid : (1:ℝ) < M := lt_of_lt_of_le (by norm_num : (1:ℝ)<100) mp
    exact lt_of_lt_of_le mid h
  · rw [div_pow,one_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right mp (by positivity)).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ m1 (by decide))
  · exact tail mp le_rfl m1 1000 le_rfl (by linarith only [b,kp])
  · exact tail mp km kp 30 (by decide) b
  exact tail mp km kp 25 (by decide) (by linarith only [b,kp])

end Conj
end BabaiDiameter.LogLog.Packing
