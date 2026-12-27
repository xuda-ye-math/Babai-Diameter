import BabaiDiameter.Second.Triple
import BabaiDiameter.Second.Descent

/-! An approximate minimum on a doubled ball supplies the second witness. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R p q t : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ν : Law G}
  (h : LocalModel (V.sets R) s.ε M) (unit : γ.frobeniusNorm = 1)
include h unit

theorem stable_witness (pp : 0 ≤ p) (qp : 0 ≤ q) (fit : 2*q ≤ R) (room : T.r+p ≤ q)
    (sub : ν.support ⊆ V.sets q) (e : Estimate T M (translated M ν γ) t)
    (stable : ∀ κ : Law G, κ.support ⊆ V.sets (2*q) → (1-s.ζ/2)*t ≤ scoreMax T M γ κ) :
    Witness T M (translated M ν γ) t p := by
  apply e.witness (V.mono (by linarith only [T.r_one,qp,room,fit]))
  intro σ hσ
  let κ := convolve T.law (convolve σ ν)
  have inc : κ.support ⊆ V.sets (2*q) :=
    (convolve_sub T.rp (add_nonneg pp qp)
      (show T.law.support ⊆ V.sets T.r from T.law_support.subset)
      (convolve_sub pp qp hσ sub)).trans (V.mono (by linarith only [room]))
  have pos : 0 < (1-s.ζ/2)*t := mul_pos (by linarith only [s.zs]) e.pos
  obtain ⟨x,hx,ne,large⟩ := detect pos (stable κ inc)
  have delta := triple_bound h unit T pp qp (by linarith only [room,fit]) hσ sub hx
  have le := large.trans ((norm_le_norm_sub_add _ _).trans (add_le_add delta le_rfl))
  unfold scoreMax
  apply le_trans _ (le_maxCoeff hx ne)
  linarith only [le,s.rel e.floor,s.en]

theorem select_second {N : ℕ} {u : ℝ}
    (lower : exp (-(2*s.W)) ≤ minCoeff M T.X)
    (initial_bound : maxCoeff M T.X (γ*γᴴ) ≤ u)
    (last : (1-s.ζ/2)^N*u < minCoeff M T.X)
    (fit : 2*(100*T.r*2^N) ≤ R) :
    ∃ q : ℝ, 100*T.r ≤ q ∧ q ≤ 100*T.r*2^N ∧
    ∃ ν : Law G, ν.support ⊆ V.sets q ∧
    ∃ t, minCoeff M T.X ≤ t ∧ Estimate T M (translated M ν γ) t ∧
      Witness T M (translated M ν γ) t (40*T.r) := by
  let : Nonempty I := h.dimension
  have rp : 0 ≤ 100*T.r := by linarith only [T.r_one]
  have limit : 0 ≤ 100*T.r*2^N := mul_nonneg rp (by positivity)
  have dom := V.mono (by linarith : 100*T.r*2^N ≤ R)
  have ge (σ : Law G) (sub : σ.support ⊆ V.sets (100*T.r*2^N)) :
      minCoeff M T.X ≤ scoreMax T M γ σ :=
    minCoeff_le_max (density (h.translate_unit (sub.trans dom) unit))
  obtain ⟨q,ql,qu,ν,sub,stable⟩ := descent (scoreMax T M γ) rp
    (by linarith only [s.zs] : 0 ≤ 1-s.ζ/2) ((initial h.identity).trans_le initial_bound) last ge
  have inc := sub.trans (V.mono qu)
  have bound := ge ν inc
  have e : Estimate T M (translated M ν γ) (scoreMax T M γ ν) :=
    ⟨h,h.translate_unit (inc.trans dom) unit,s.floor_order.trans (lower.trans bound),le_rfl⟩
  exact ⟨q,ql,qu,ν,sub,_,bound,e,stable_witness h unit
    (by linarith only [T.r_one]) (rp.trans ql) (by linarith only [qu,fit])
    (by linarith only [ql,T.r_one]) sub e stable⟩

end BabaiDiameter.Testing
