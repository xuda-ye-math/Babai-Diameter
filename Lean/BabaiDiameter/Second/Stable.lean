import BabaiDiameter.Floor.Minimum
import BabaiDiameter.Compare.Fixed

/-! Near-minimality after an additional translation implies the witness property. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R p t : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {σ : Law G}

noncomputable def scoreMax (T : Tests V s R) (M : G → Matrix I I ℂ)
    (γ : Matrix I J ℂ) (σ : Law G) :=
  maxCoeff M T.X (translated M σ γ * (translated M σ γ)ᴴ)

omit [Fintype G] in
theorem Tests.law_support (T : Tests V s R) : T.law.support = T.D := support_unifOn _ _

omit [Fintype G] in
theorem Tests.law_dom (T : Tests V s R) : T.law.support ⊆ V.sets R :=
  T.law_support.subset.trans (V.mono (by linarith only [T.room,T.r_one] : T.r ≤ R))

theorem Estimate.witness (e : Estimate T M γ t) (dom : V.sets p ⊆ V.sets R)
    (stable : ∀ σ : Law G, σ.support ⊆ V.sets p →
      (1-s.ζ)*t + 2*s.ε ≤ scoreMax T M (translated M σ γ) T.law) :
    Witness T M γ t p := by
  intro σ sub
  have pos : 0 < (1-s.ζ)*t+2*s.ε :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith only [s.zs]) e.pos)
      (mul_nonneg (by norm_num) s.en)
  obtain ⟨x,hx,_,large⟩ := detect pos (stable σ sub)
  have err := e.model.translate_coeff (e.model.translate_unit (sub.trans dom) e.unit)
    (T.diff_dom (T.subset hx)) T.law_dom
    (fun _ hg => T.conj_dom (T.subset hx) (T.law_support.subset hg))
  refine ⟨x,hx,?_⟩
  have le := large.trans ((norm_le_norm_sub_add _ _).trans (add_le_add err le_rfl))
  linarith only [le]

theorem Estimate.first_witness (e : Estimate T M γ t) (eq : t = minCoeff M T.X)
    (dom : V.sets p ⊆ V.sets R) : Witness T M γ t p := by
  let : Nonempty I := e.model.dimension
  apply e.witness dom
  intro σ sub
  have unit := e.model.translate_unit T.law_dom
    (e.model.translate_unit (sub.trans dom) e.unit)
  exact le_trans (by linarith only [s.rel e.floor,s.en] : (1-s.ζ)*t + 2*s.ε ≤ t)
    (eq.trans_le (minCoeff_le_max (density unit)))

end BabaiDiameter.Testing
