import BabaiDiameter.LogLog.ScreenIterate

/-! Termination of the coefficient descent at a fixed set of tests. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

def Settings.rate (u : Settings α) := 6*u.δ/(u.c*u.ζ)
def Settings.factorBound (u : Settings α) := exp u.rate/u.c

theorem Settings.rate_pos (u : Settings α) : 0 < u.rate := by
  have := u.dp
  have := u.cp
  have := u.zp
  unfold rate
  positivity

theorem Settings.increase (u : Settings α) {r p : ℝ} (bp : 0 ≤ b)
    (bd : r ≤ b*exp (u.rate*(1-t))) (step : p ≤ (1-u.ζ/2)*t) (tp : 0 ≤ t) :
    (1+3*u.δ*t/u.c)*r ≤ b*exp (u.rate*(1-p)) := by
  have cp := u.cp
  have zp := u.zp
  have dp := u.dp
  have le : 3*u.δ*t/u.c ≤ u.rate*(t-p) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (by linarith only [step] : u.ζ/2*t ≤ t-p) u.rate_pos.le)
    exact le_of_eq (by unfold rate; field_simp; ring)
  apply le_trans (mul_le_mul_of_nonneg_left bd (by positivity))
  rw [add_comm 1]
  apply le_trans (mul_le_mul_of_nonneg_right ((add_one_le_exp _).trans (exp_le_exp.mpr le))
    (by positivity))
  rw [mul_left_comm,← exp_add,← mul_add,show t-p+(1-t) = 1-p by ring]

variable [Fintype G]

theorem Setup.finish (h : Setup u s) (ok : T.Regular)
    (m : Model (V.sets R) s.ε (b*u.factorBound) M) (bp : 0 ≤ b)
    (a : v.frobeniusNorm = 1) (cost : v.opNorm^2 ≤ b) (gap : maxCoeff M T.X (v*vᴴ) ≤ 1-α) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧ y.opNorm^2 ≤ b*exp u.rate ∧
      maxCoeff M T.X (y*yᴴ) ≤ exp (-(2*s.W)) := by
  let F := exp (-(2*s.W))
  let l := u.ζ/2*F
  have lp : 0 < l := mul_pos (half_pos u.zp) (exp_pos _)
  have le (t : ℝ) (tp : 0 ≤ t) :
      b*exp (u.rate*(1-t)) ≤ b*exp u.rate :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_of_le_one_right u.rate_pos.le (by linarith))) bp
  suffices ∀ k : ℕ, ∀ y : Matrix I I ℂ, let t := maxCoeff M T.X (y*yᴴ)
      y.frobeniusNorm = 1 → y.opNorm^2 ≤ b*exp (u.rate*(1-t)) →
      t ≤ 1-α → t ≤ k*l →
      ∃ z : Matrix I I ℂ, z.frobeniusNorm = 1 ∧ z.opNorm^2 ≤ b*exp u.rate ∧
        maxCoeff M T.X (z*zᴴ) ≤ F by
    obtain ⟨k,hk⟩ := exists_nat_gt l⁻¹
    have hi := (inv_lt_iff_one_lt_mul₀ lp).mp hk
    have t1 := gap.trans (sub_le_self _ u.ap.le)
    exact this k v a (cost.trans (le_mul_of_one_le_right bp
      (one_le_exp (mul_nonneg u.rate_pos.le (sub_nonneg.mpr t1))))) gap (t1.trans hi.le)
  intro k
  induction k with
  | zero =>
    intro y t ay oy _ hyp
    exact ⟨y,ay,oy.trans (le _ maxCoeff_nonneg),hyp.trans (by
      rw [Nat.cast_zero,zero_mul]; exact (exp_pos _).le)⟩
  | succ k ih =>
    intro y t ay oy gy hy
    have bound := oy.trans (le _ maxCoeff_nonneg)
    by_cases done : t ≤ F
    · exact ⟨y,ay,bound,done⟩
    have lo := (not_le.mp done).le
    have pos := (exp_pos _).le.trans lo
    have fit : y.opNorm^2/u.c ≤ b*u.factorBound := by
      rw [Settings.factorBound,← mul_div_assoc]
      exact div_le_div_of_nonneg_right bound u.cp.le
    obtain ⟨z,az,oz,gz⟩ := h.step ok m ay fit lo gy le_rfl
    have decrease : maxCoeff M T.X (z*zᴴ) + l ≤ t := by
      unfold l
      linarith only [gz,mul_le_mul_of_nonneg_left lo (half_pos u.zp).le]
    rw [Nat.cast_succ] at hy
    exact ih z az (oz.trans (u.increase bp oy gz pos))
      (by linarith only [decrease,lp,gy]) (by linarith only [decrease,hy])

end BabaiDiameter.LogLog.Screen
