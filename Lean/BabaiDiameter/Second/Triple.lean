import BabaiDiameter.Second.Expand

/-! Two local products suffice to turn a triple of translates into one group sample. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R p q : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {σ ν : Law G}
  (h : LocalModel (V.sets R) s.ε M) (unit : γ.frobeniusNorm = 1)
include h unit

theorem triple_err {g u k x : G} (hg : g ∈ V.sets R) (hu : u ∈ V.sets R)
    (hk : k ∈ V.sets R) (hx : x ∈ V.sets R) (uk : u*k ∈ V.sets R)
    (big : g*(u*k) ∈ V.sets R) :
    ‖pair (M (g*(u*k))*γ) (M x*(M (g*(u*k))*γ)) -
      pair (M g*(M u*(M k*γ))) (M x*(M g*(M u*(M k*γ))))‖ ≤ 4*s.ε := by
  have err : (M (g*(u*k))*γ - M g*(M u*(M k*γ))).frobeniusNorm ≤ 2*s.ε := by
    apply (frobeniusNorm_sub_le_add_sub _ (M g*(M (u*k)*γ)) _).trans
    rw [h.act_diff hg]
    linarith only [h.act_error hg uk big unit.le,h.act_error hu hk uk unit.le]
  apply le_trans (pair_lip (by rw [h.act hx,h.act big,unit])
    (by rw [h.act hg,h.act hu,h.act hk,unit]))
  rw [h.act_diff hx]
  linarith only [err]

theorem triple_bound [Fintype G] (T : Tests V s R)
    (pp : 0 ≤ p) (qp : 0 ≤ q) (fit : T.r+(p+q) ≤ R)
    (sp : σ.support ⊆ V.sets p) (sq : ν.support ⊆ V.sets q) {x : G} (hx : x ∈ T.X) :
    let κ := convolve T.law (convolve σ ν)
    let A := translated M κ γ
    let B := translated M T.law (translated M σ (translated M ν γ))
    ‖coefficient M (A*Aᴴ) x - coefficient M (B*Bᴴ) x‖ ≤ 4*s.ε := by
  dsimp only
  rw [translated_pair,three_form,cx_convolve]
  apply cx_delta
  intro g hg
  rw [cx_convolve]
  apply cx_delta
  intro u hu
  apply cx_delta
  intro k hk
  have m := V.mul pp qp (sp hu) (sq hk)
  exact triple_err h unit (T.law_dom hg)
    (V.mono (by linarith only [T.r_one,fit,qp] : p ≤ R) (sp hu))
    (V.mono (by linarith only [T.r_one,fit,pp] : q ≤ R) (sq hk))
    (T.diff_dom (T.subset hx))
    (V.mono (by linarith only [T.r_one,fit] : p+q ≤ R) m)
    (V.mono fit (V.mul T.rp (add_nonneg pp qp) (T.law_support.subset hg) m))

end BabaiDiameter.Testing
