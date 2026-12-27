import BabaiDiameter.Testing.Volume

/-! Two choices of a radius by averaging logarithmic increments. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Finset
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}

theorem increment (f : ℕ → ℝ) {N : ℕ} {δ : ℝ} (np : 0 < N)
    (h : f N - f 0 ≤ N*δ) : ∃ i < N, f (i+1) ≤ f i + δ := by
  by_contra! bad
  have e : ∑ _i ∈ range N, δ < ∑ i ∈ range N, (f (i+1)-f i) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr np.ne')
      (fun i hi => by linarith only [bad i (mem_range.mp hi)])
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub] at e
  exact (not_lt_of_ge h) e

namespace Volume
variable (h : Volume V s R) {N : ℕ} (np : 0 < N)
  (cost : s.h/1000 ≤ N*(s.ζ*s.n/100))
include h np cost

theorem gap {u a : ℝ} (up : 1 ≤ u) (ap : 0 ≤ a) (fit : u+N*a ≤ R) :
    ∃ b : ℝ, u ≤ b ∧ b ≤ u+N*a ∧
      ((V.sets (b+a)).card:ℝ) ≤ s.τ*(V.sets b).card := by
  let f := fun i : ℕ => log ((V.sets (u+i*a)).card:ℝ)
  have first : s.h ≤ f 0 := by simpa only [f,Nat.cast_zero,zero_mul,add_zero] using h.log_low up
  have last : f N ≤ s.h+s.h/1000 :=
    h.log_high (by linarith only [up,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ap]) fit
  obtain ⟨i,hi,good⟩ := increment f np (show f N - f 0 ≤ N*(s.ζ*s.n/100) by
    linarith only [first,last,cost])
  let b := u+i*a
  have low : u ≤ b := le_add_of_nonneg_right (by positivity)
  have top : b ≤ u+N*a :=
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) ap) _
  refine ⟨b,low,top,?_⟩
  have e : u+((i+1:ℕ):ℝ)*a = b+a := by unfold b; push_cast; ring
  unfold f at good
  rw [e,add_comm _ (s.ζ*s.n/100)] at good
  have ge := exp_le_exp.mpr good
  rw [exp_log (Nat.cast_pos.mpr (V.positive (by linarith : 0 ≤ b+a))),exp_add,
    exp_log (Nat.cast_pos.mpr (V.positive (by linarith : 0 ≤ u+i*a)))] at ge
  exact ge

theorem select {P : ℝ} (p : 100 ≤ P)
    (fit : P*((1+N)*(1+N*2)) ≤ R) :
    ∃ T : Tests V s R, P*T.r ≤ R := by
  have nn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have endpt : 1+(N:ℝ)*2 ≤ R := by
    have a : 1 ≤ P*(1+(N:ℝ)) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    rw [← mul_assoc] at fit
    exact (le_mul_of_one_le_left (by positivity) a).trans fit
  obtain ⟨b,bp,bu,first⟩ := h.gap np cost le_rfl (by norm_num : (0:ℝ) ≤ 2) endpt
  have last : P*(b+N*b) ≤ R := by
    rw [show b+(N:ℝ)*b = (1+N)*b by ring]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bu (by positivity))
      (by linarith)) fit
  have bn : 0 ≤ b := by linarith
  obtain ⟨r,br,ru,second⟩ := h.gap np cost bp bn
    ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ P)).trans last)
  have room := (mul_le_mul_of_nonneg_left ru (by linarith : 0 ≤ P)).trans last
  exact ⟨⟨h,b,r,bp,br,(mul_le_mul_of_nonneg_right p (bn.trans br)).trans room,
    first,second⟩,room⟩

end Volume
end BabaiDiameter.Testing
