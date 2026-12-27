import BabaiDiameter.Cover.High

/-! A large cap in the third ball for each allowed translation distribution. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real Finset HS Moments
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ}

theorem extract (h : LocalModel (V.sets R) s.ε M) (unit : γ.frobeniusNorm = 1)
    (param : Precision s η) (tp : 0 < t) {A : Finset G} (a : A.Nonempty)
    (sub : A ⊆ V.sets (3*T.r)) (card : (A.card:ℝ) = exp s.h)
    (many : exp (-(s.ζ*s.n)) ≤ ((unifOn A a).prod (unifOn A a)).pr
      (fun w => (1-3*s.ζ)*t ≤ ‖pair (M w.1*γ) (M w.2*γ)‖))
    (upper : corr (unifOn A a) (fun y => M y*γ) (4*s.n) ≤ ((1+s.ζ)*t)^(4*s.n)) :
    ∃ E : Finset G, ∃ b : E.Nonempty, E ⊆ V.sets (3*T.r) ∧
      exp (9*s.h/10) ≤ E.card ∧
      (1-3*η)*t ≤ (avg (unifOn E b) M * γ).frobeniusNorm^2 := by
  obtain ⟨D,net,space⟩ := param.space
  have sz : log (A.card:ℝ) = s.h := by rw [card,log_exp]
  rw [corr_eq,Law.ex_prod] at upper
  obtain ⟨E,b,inc,vol,mean⟩ := net.of_fraction a (fun g => HS.vec (M g*γ))
    (fun g hg => by rw [vec_norm,h.act (T.triple_dom (sub hg)),unit])
    param.pos (by linarith only [param.small]) param.big tp s.zp param.loss
    (by simpa only [vec_ip] using many)
    (by simpa only [correlation,vec_ip] using upper)
    (by rw [sz]; exact space)
  refine ⟨E,b,inc.trans sub,?_,?_⟩
  · rw [le_log_iff_exp_le (Nat.cast_pos.mpr (card_pos.mpr b)) |>.symm]
    linarith only [vol,sz]
  · rw [avg_mul,← vec_norm,avg_vec]
    exact mean

variable [Fintype G]

theorem Estimate.large_cap (e : Estimate T M γ t)
    (param : Precision s η) (tp : exp (-(2*s.W)) ≤ t)
    (pp : 0 ≤ p) (fit : 3*T.r+p+1 ≤ R)
    (wit : Witness T M γ t p) {σ : Law G} (sub : σ.support ⊆ V.sets p) :
    ∃ E : Finset G, ∃ b : E.Nonempty, E ⊆ V.sets (3*T.r) ∧
      exp (9*s.h/10) ≤ E.card ∧
      (1-3*η)*t ≤ (avg (unifOn E b) M * translated M σ γ).frobeniusNorm^2 := by
  obtain ⟨x,hx,large⟩ := wit σ sub
  have dom : σ.support ⊆ V.sets R := sub.trans (V.mono (by linarith only [fit,T.r_one]))
  have unit := e.model.translate_unit dom e.unit
  obtain ⟨A,a,inc,card,many⟩ := Tests.high e.model unit tp hx large
  apply extract e.model unit param e.pos a inc card many
  apply e.translated_corr
  · exact fun k hk => shift_of_radius (by linarith only [T.r_one]) pp fit
      ((support_unifOn _ _).subset.trans inc) (sub hk)
  · apply (Diffuse.unif a).mono
    rw [card,one_div,← exp_neg]
    exact s.full.trans s.diffuse

end BabaiDiameter.Testing
