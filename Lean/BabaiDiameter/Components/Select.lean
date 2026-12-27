import BabaiDiameter.Components.Translate
import BabaiDiameter.Second.Witness

/-! The residual yields a second controlled part at a smaller radius. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Matrix HS Averaging
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t p η c : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ρ : Law (Law G)} {N : ℕ}

structure Split (T : Tests V s R) (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ)
    (t c η : ℝ) where
  ν : Law G
  q : ℝ
  qp : 0 ≤ q
  sub : ν.support ⊆ V.sets q
  fit : 24*T.r+q+1 ≤ R
  d : ℝ
  dp : 0 < d
  lower : c/2 ≤ d^2
  t₂ : ℝ
  size : t ≤ t₂
  B : Matrix I (G × J) ℂ
  A₂ : Matrix I (G × J) ℂ
  B₂ : Matrix I (G × J) ℂ
  first : Law (Law G)
  second : Law (Law G)
  residual : translated M ν γ - B = d • A₂
  left : Part T M (translated M ν γ) B t η first
  right : Part T M A₂ B₂ t₂ η second

theorem Stage.select (a : Stage T M γ t p η ρ)
    (lower : exp (-(2*s.W)) ≤ t) (eq : t = minCoeff M T.X)
    (cp : 0 < c) (ts : t ≤ 1-c) (small : η ≤ c/100)
    (enough : (1-s.ζ/2)^N < c/20) (room : 40*T.r+200*T.r*2^N ≤ p) :
    Nonempty (Split T M γ t c η) := by
  have pow : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have low := le_mul_of_one_le_right (by linarith only [T.r_one] : 0 ≤ 100*T.r) pow
  have p2 : 2 ≤ p := by linarith only [room,low,T.r_one]
  obtain ⟨d,dp,db,_,ξ,unit,res,coef⟩ := a.residual_bound cp ts small p2
  have last : (1-s.ζ/2)^N*(10*t/c) < minCoeff M T.X := by
    rw [← eq,← mul_div_assoc,div_lt_iff₀ cp]
    linarith only [mul_lt_mul_of_pos_right enough a.e.pos,mul_pos a.e.pos cp]
  have fit : 2*(100*T.r*2^N) ≤ R := by
    linarith only [room,low,T.r_one,a.fit]
  obtain ⟨q,ql,qu,ν,sub,t₂,ge,e,wit⟩ :=
    select_second a.e.model unit (lower.trans_eq eq) coef last fit
  have qp : 0 ≤ q := by linarith only [ql,T.r_one]
  obtain ⟨σ,b⟩ := e.stage a.param ((lower.trans_eq eq).trans ge)
    (by linarith only [T.r_one]) (by linarith only [T.room,T.r_one]) wit
  refine ⟨⟨ν,q,qp,sub,by linarith only [qu,room,a.fit,T.r_one,qp],d,dp,db,t₂,eq.trans_le ge,
    translated M ν (op ρ M*γ),translated M ν ξ,_,ρ,σ,?_,
    a.translate qp (by linarith only [qu,room,qp]) sub,b.part⟩⟩
  rw [← translated_sub,res,translated_smul]

end BabaiDiameter.Testing
