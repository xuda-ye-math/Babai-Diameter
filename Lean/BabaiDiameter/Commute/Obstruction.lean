import BabaiDiameter.Commute.Contradiction
import BabaiDiameter.Testing.Gaps

/-! Quantitative local obstruction with a prescribed moment order and radius budget. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R c η : ℝ} {M : G → Matrix I I ℂ} {N L : ℕ}

theorem Tests.obstruction (T : Tests V s R) (param : Precision s η)
    (cp : 0 < c) (cu : c ≤ 1) (hs : η ≤ c^2/10^12)
    (enough : (1-s.ζ/2)^N < c/20) (fit : (400*2^N)*T.r ≤ R)
    (tight : ((V.sets 5).card:ℝ) ≤ exp (s.h+s.W*s.n))
    (h : LocalModel (V.sets R) s.ε M) (lower : exp (1-s.W) ≤ minCoeff M (V.sets 2))
    (upper : minCoeff M (V.sets 2) ≤ 1-c) : False := by
  obtain ⟨γ,e,ge,le⟩ := T.minimum h tight lower
  have pow := le_mul_of_one_le_right T.rp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N))
  let p := 40*T.r+200*T.r*2^N
  have pp : 0 ≤ p := by unfold p; linarith only [T.r_one,pow]
  have room : 3*T.r+p+1 ≤ R := by unfold p; linarith only [fit,pow,T.r_one]
  have dom : V.sets p ⊆ V.sets R := V.mono (by linarith only [room,T.r_one])
  obtain ⟨ρ,a⟩ := e.stage param ge.le pp room (e.first_witness rfl dom)
  have small : η ≤ c/100 := by
    linarith only [hs,cp,mul_le_mul_of_nonneg_left cu cp.le]
  obtain ⟨b⟩ := a.select ge.le rfl cp (le.trans upper) small enough le_rfl
  exact b.impossible e param cp cu hs

theorem Volume.obstruction (v : Volume V s R) (param : Precision s η)
    (cp : 0 < c) (cu : c ≤ 1) (hs : η ≤ c^2/10^12)
    (enough : (1-s.ζ/2)^N < c/20) (lp : 0 < L)
    (cost : s.h/1000 ≤ L*(s.ζ*s.n/100))
    (fit : (400*2^N)*((1+L)*(1+L*2)) ≤ R)
    (tight : ((V.sets 5).card:ℝ) ≤ exp (s.h+s.W*s.n))
    (h : LocalModel (V.sets R) s.ε M) (lower : exp (1-s.W) ≤ minCoeff M (V.sets 2))
    (upper : minCoeff M (V.sets 2) ≤ 1-c) : False := by
  have pow : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  obtain ⟨T,room⟩ := v.select lp cost (by linarith : 100 ≤ 400*(2:ℝ)^N) fit
  exact T.obstruction param cp cu hs enough room tight h lower upper

end BabaiDiameter.Testing
