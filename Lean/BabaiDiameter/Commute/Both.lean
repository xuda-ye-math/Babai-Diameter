import BabaiDiameter.Commute.Extract
import BabaiDiameter.Components.Select

/-! Simultaneous extraction from the same mean operator. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Split
open Matrix HS Real Moments Averaging
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t c η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} (b : Split T M γ t c η)

noncomputable def Z := commLaw (differences b.first) (differences b.second)
noncomputable def Y := avg b.Z M * translated M b.ν γ
noncomputable def Y₁ := op b.first M * b.Y
noncomputable def Y₂ := op b.second M * (b.Y-b.Y₁)

theorem subZ : b.Z.support ⊆ V.sets (24*T.r) :=
  Tests.comm_support b.left.range b.right.range

theorem flatZ : Diffuse b.Z s.small :=
  Tests.comm_flat b.left.range b.right.range b.left.spread b.right.spread

theorem up (e : Estimate T M γ t) : b.Y.frobeniusNorm^2 ≤ (1+s.ζ)*t :=
  e.translated_mean (fun _ hk => shift_of_radius
    (by linarith only [T.r_one] : 0 ≤ 24*T.r) b.qp b.fit b.subZ (b.sub hk)) b.flatZ

theorem split : b.Y₁.frobeniusNorm^2 + b.Y₂.frobeniusNorm^2 ≤ b.Y.frobeniusNorm^2 :=
  (add_le_add_right (pow_le_pow_left₀ (frobeniusNorm_nonneg _)
    (b.right.valid.norm_le (b.Y-b.Y₁)) 2) (b.Y₁.frobeniusNorm^2)).trans
      (b.left.valid.split_le _)

theorem recover_left : (b.Y₁-b.B).frobeniusNorm^2 ≤ 20000*η*t :=
  b.left.recover b.subZ (b.left.fixed_comm b.right.range)

theorem residual_near :
    (b.Y-b.Y₁-b.d • (avg b.Z M*b.A₂)).frobeniusNorm^2 ≤ 100*η*t := by
  rw [← Matrix.mul_smul,← b.residual,Matrix.mul_sub,Y₁,Y]
  rw [show ∀ A B C : Matrix I (G × J) ℂ, A-B-(A-C) = C-B by intros; abel,
    frobeniusNorm_sub_comm]
  exact b.left.mean_near b.subZ

theorem recover_right :
    (b.Y₂-b.d • b.B₂).frobeniusNorm^2 ≤ 200*η*t + 40000*η*(b.d^2*b.t₂) := by
  let H := op b.second M
  let D := avg b.Z M*b.A₂
  have first : (b.Y₂-H*(b.d • D)).frobeniusNorm^2 ≤ 100*η*t := by
    change (H*(b.Y-b.Y₁)-H*(b.d • D)).frobeniusNorm^2 ≤ _
    rw [← Matrix.mul_sub]
    exact (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (b.right.valid.norm_le _) 2).trans
      b.residual_near
  have second : (H*(b.d • D)-b.d • b.B₂).frobeniusNorm^2 ≤ b.d^2*(20000*η*b.t₂) := by
    rw [Matrix.mul_smul,← smul_sub,frobeniusNorm_real_smul,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (b.right.recover b.subZ
      (b.right.fixed_reverse b.left.range)) (sq_nonneg _)
  apply (twice _ (H*(b.d • D)) _).trans
  linarith only [first,second]

end BabaiDiameter.Testing.Split
