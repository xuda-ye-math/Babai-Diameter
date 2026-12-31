import BabaiDiameter.LogLog.ScreenDraws
import BabaiDiameter.LogLog.ScreenModel
import BabaiDiameter.Floor.Numbers

/-! A near-maximal average on conjugates produces many large inner products. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Radii
open BabaiDiameter.Testing (Scale)
open Real Finset Matrix Moments HS Conjugacy
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I I ℂ} {t b : ℝ} {x : G}

theorem triple_dom (T : Radii V s R) : V.sets (3*T.r) ⊆ V.sets R :=
  V.mono (by linarith only [T.room,T.r_one])

theorem high (h : Model (V.sets R) s.ε b M) (unit : γ.frobeniusNorm = 1)
    (cost : γ.opNorm^2 ≤ b) (ok : T.Regular) (tp : exp (-(2*s.W)) ≤ t) (hx : x ∈ T.X)
    (large : (1-s.ζ)*t ≤ ‖cx T.law (fun g => coefficient M (γ*γᴴ) (g⁻¹*x*g))‖) :
    ∃ A : Finset G, ∃ a : A.Nonempty, A ⊆ V.sets (3*T.r) ∧ (A.card:ℝ) = exp s.h ∧
      exp (-(s.ζ*s.n)) ≤ ((unifOn A a).prod (unifOn A a)).pr
        (fun p => (1-3*s.ζ)*t ≤ ‖pair (M p.1*γ) (M p.2*γ)‖) := by
  obtain ⟨E,sub,sz,point⟩ := Testing.good_fraction tp T.d (f := fun g => coefficient M (γ*γᴴ)
    (g⁻¹*x*g)) (fun _ hg => h.laws.coeff_le (density unit) (T.conj_dom (T.subset hx) hg).2) large
  obtain ⟨A,a,inc,card,prob⟩ := draws ok hx sub sz
  refine ⟨A,a,inc,card,prob.trans (Law.pr_mono_support _ ?_)⟩
  intro p hp hit
  obtain ⟨g,hg,key⟩ := hit
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hp
  rw [support_unifOn] at l r
  have dom := (T.conj_dom (T.subset hx) (sub hg)).2
  have lo := point g hg
  rw [key] at lo dom
  have err := h.act_pair (T.triple_dom (inc l)) (T.triple_dom (inc r)) dom unit cost
  have eq := norm_le_insert (pair (M p.1*γ) (M p.2*γ)) (coefficient M (γ*γᴴ) (p.1⁻¹*p.2))
  linarith only [lo,eq,err,s.rel (s.floor_order.trans tp),s.en]

end BabaiDiameter.LogLog.Screen.Radii
