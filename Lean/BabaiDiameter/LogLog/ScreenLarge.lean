import BabaiDiameter.LogLog.ScreenSeed

/-! If the translated state keeps a large coefficient, two even moments
provide a diffuse average with a large component on the original state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

theorem Setup.loss (h : Setup u s) : s.ζ*s.n = u.ξ*h.N := by
  rw [h.zeta,h.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← u.zdef]
  ring

theorem Setup.wide (h : Setup u s) (ok : T.Regular) (m : Model (V.sets R) s.ε b M)
    (a : v.frobeniusNorm = 1) (cost : v.opNorm^2 ≤ b) (lo : exp (-(2*s.W)) ≤ t)
    (tests : maxCoeff M T.X (v*vᴴ) ≤ 10*t/u.c) (x : G) (hx : x ∈ T.X)
    (large : (1-s.ζ)*t ≤ ‖cx T.law (fun g => coefficient M (v*vᴴ) (g⁻¹*x*g))‖) :
    ∃ μ : Law G, Seed T μ ∧ (1-4*u.η)*t ≤ (avg μ M * v).frobeniusNorm^2 := by
  have cp := u.cp
  have tp := (exp_pos _).trans_le lo
  have cs : 1 ≤ 20/u.c := (le_div_iff₀ cp).mpr (by linarith only [u.cs])
  obtain ⟨A,ne,sub,card,many⟩ := Radii.high m a cost ok lo hx large
  have le : t ≤ 10*t/u.c := (le_div_iff₀ cp).mpr (by
    linarith only [mul_le_mul_of_nonneg_left u.cs tp.le,tp])
  have e : Estimate T M v (10*t/u.c) b :=
    ⟨ok,cost,m,a,s.floor_order.trans (lo.trans le),tests⟩
  have upper : corr (unifOn A ne) (fun y => M y*v) (4*s.n) ≤ (20/u.c*t)^(4*s.n) := by
    apply le_trans (e.plain_corr (a := 3*T.r) (by linarith only [T.r_one])
      (by linarith only [T.r_one,T.room]) ((support_unifOn _ _).subset.trans sub) ?_)
    · apply pow_le_pow_left₀ (by have := s.zp; positivity)
      rw [← mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right s.zs tp.le,tp]) cp.le
    · apply (Diffuse.unif ne).mono
      rw [card,one_div,← exp_neg]
      exact s.full.trans s.diffuse
  have sz : log (A.card:ℝ) = s.h := by rw [card,log_exp]
  rw [corr_eq,Law.ex_prod] at upper
  have mono : (1-3*u.ξ)*t ≤ (1-3*s.ζ)*t :=
    mul_le_mul_of_nonneg_right (by rw [h.zeta]; linarith only [u.zs]) tp.le
  rw [h.loss] at many
  obtain ⟨B,d,inc,vol,mean⟩ := cap (C := 20/u.c) u.net ne (fun g => HS.vec (M g*v))
    (fun g hg => by rw [vec_norm,m.laws.act (T.triple_dom (sub hg)),a])
    u.hp u.hs h.big tp u.xp u.xs cs u.jc
    (many.trans (Law.pr_mono_support _ (fun p _ l => by rw [vec_ip]; exact mono.trans l)))
    (by rw [← h.eq]; simpa only [correlation,vec_ip] using upper)
    (by rw [← h.eq,sz]; exact h.space)
  refine ⟨unifOn B d,⟨(support_unifOn _ _).subset.trans (inc.trans sub),?_⟩,?_⟩
  · apply (Diffuse.unif d).mono
    rw [Scale.atom,exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (Nat.cast_pos.mpr (Finset.card_pos.mpr d))]
    linarith only [vol,sz]
  · rw [avg_mul,← vec_norm,avg_vec]
    exact mean

end BabaiDiameter.LogLog.Screen
