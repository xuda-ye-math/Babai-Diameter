import BabaiDiameter.Compare.Fixed
import BabaiDiameter.Second.Residual

/-! The common estimates used for both almost invariant components. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Matrix HS Averaging
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t p η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ρ : Law (Law G)}

theorem Scale.error_le_one (s : Scale) : s.ε ≤ 1 := by
  have b := exp_le_one_iff.mpr (show -(3*s.W) ≤ 0 by linarith only [s.wp])
  linarith only [s.es,s.zs,mul_le_mul_of_nonneg_left b s.zp.le]

theorem Stage.sq_error (a : Stage T M γ t p η ρ) : s.ε^2 ≤ η*t/10000 := by
  linarith only [a.small_error,mul_le_mul_of_nonneg_left s.error_le_one s.en]

structure Part (T : Tests V s R) (M : G → Matrix I I ℂ)
    (A B : Matrix I J ℂ) (t η : ℝ) (ρ : Law (Law G)) : Prop where
  model : LocalModel (V.sets R) s.ε M
  valid : Valid ρ M
  pos : 0 < η*t
  error : s.ε^2 ≤ η*t/10000
  spread : Diffuse (differences ρ) s.atom
  range : (differences ρ).support ⊆ V.sets (6*T.r)
  lower : (1-11*η)*t ≤ B.frobeniusNorm^2
  norm : B.frobeniusNorm ≤ 1
  near : ∀ v ∈ V.sets (40*T.r),
    (op ρ M*(M v*A) - M v*B).frobeniusNorm^2 ≤ 100*η*t
  fixed : ∀ v ∈ V.sets (40*T.r), (differences ρ).ex
    (fun z => (M z*(M v*B)-M v*B).frobeniusNorm^2) ≤ 1000*η*t

theorem Stage.part (a : Stage T M γ t (40*T.r) η ρ) :
    Part T M γ (op ρ M*γ) t η ρ := by
  have pos := mul_pos a.param.pos a.e.pos
  refine ⟨a.e.model,a.valid,pos,a.sq_error,a.spread,a.range,a.component.1,
    (a.valid.norm_le γ).trans a.e.unit.le,?_,?_⟩
  · intro v hv
    linarith only [a.near hv,pos]
  · intro v hv
    linarith only [a.fixed hv,pos]

end BabaiDiameter.Testing
