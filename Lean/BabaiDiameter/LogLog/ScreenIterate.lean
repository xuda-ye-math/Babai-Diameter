import BabaiDiameter.LogLog.ScreenDrop

/-! Density grows by a relative amount linear in the decrease in the
coefficient threshold. The total factor is independent of the scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

variable [Fintype G]

theorem Setup.average (h : Setup u s) (ok : T.Regular) (m : Model (V.sets R) s.ε b M)
    (a : v.frobeniusNorm = 1) (cost : v.opNorm^2 ≤ b) (lo : exp (-(2*s.W)) ≤ t)
    (tests : maxCoeff M T.X (v*vᴴ) ≤ 10*t/u.c)
    (low : ∀ μ, Seed T μ → (avg μ M * v).frobeniusNorm^2 < (1-4*u.η)*t) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧ y.opNorm^2 ≤ v.opNorm^2 ∧
      maxCoeff M T.X (y*yᴴ) ≤ (1-u.ζ/2)*t := by
  have supp : T.law.support ⊆ T.D := (support_unifOn _ _).subset
  obtain ⟨y,ay,op,bound⟩ := m.average a cost T.law
    (supp.trans (V.mono (by linarith only [T.room,T.r_one])))
  refine ⟨y,ay,op,maxCoeff_le (mul_nonneg (by linarith only [h.zeta,s.zs])
    ((exp_pos _).le.trans lo)) ?_⟩
  intro x hx _
  by_contra! high
  have d := T.subset hx
  have er := bound x (T.diff_dom d) (fun g hg => T.conj_dom d (supp hg))
  have eq := norm_le_norm_sub_add (coefficient M (y*yᴴ) x)
    (cx T.law (fun g => coefficient M (v*vᴴ) (g⁻¹*x*g)))
  rw [← h.zeta] at high
  obtain ⟨μ,z,p⟩ := h.wide ok m a cost lo tests x hx (by
    linarith only [high,er,eq,s.rel (s.floor_order.trans lo),s.en])
  exact (low μ z).not_ge p

theorem Setup.step (h : Setup u s) (ok : T.Regular) (m : Model (V.sets R) s.ε b M)
    (a : v.frobeniusNorm = 1) (cost : v.opNorm^2/u.c ≤ b) (lo : exp (-(2*s.W)) ≤ t)
    (gap : t ≤ 1-α) (tests : maxCoeff M T.X (v*vᴴ) ≤ t) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧
      y.opNorm^2 ≤ (1+3*u.δ*t/u.c)*v.opNorm^2 ∧ maxCoeff M T.X (y*yᴴ) ≤ (1-u.ζ/2)*t := by
  have tp := (exp_pos _).trans_le lo
  have cv : v.opNorm^2 ≤ b := le_trans ((le_div_iff₀ u.cp).mpr
    (mul_le_of_le_one_right (sq_nonneg _) u.cs)) cost
  have e : Estimate T M v t b := ⟨ok,cv,m,a,s.floor_order.trans lo,tests⟩
  by_cases low : ∀ μ, Seed T μ → (avg μ M * v).frobeniusNorm^2 < (1-4*u.η)*t
  · obtain ⟨y,ay,op,bd⟩ := h.average ok m a cv lo (tests.trans (u.ten tp.le)) low
    have cp := u.cp
    have dp := u.dp
    exact ⟨y,ay,op.trans (le_mul_of_one_le_left (sq_nonneg _) (by
      apply le_add_of_nonneg_right; positivity)),bd⟩
  push Not at low
  obtain ⟨μ,seed,high⟩ := low
  obtain ⟨z,az,oz,sz,tz,nz⟩ := h.drop e gap seed high
  obtain ⟨y,ay,op,bd⟩ := h.average ok m az (oz.trans cost) lo tz nz
  exact ⟨y,ay,op.trans sz,bd⟩

end BabaiDiameter.LogLog.Screen
