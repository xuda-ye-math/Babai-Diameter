import BabaiDiameter.Components.Transfer

/-! Translation preserves the size of a matrix component and averages its errors. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Matrix HS Averaging
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R t p q η : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {ρ : Law (Law G)} {ν : Law G}

theorem translated_norm (h : LocalModel (V.sets R) s.ε M) (sub : ν.support ⊆ V.sets R)
    (A : Matrix I J ℂ) : (translated M ν A).frobeniusNorm = A.frobeniusNorm := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [translated,mix_sq,← ν.ex_const (A.frobeniusNorm^2)]
  exact ν.ex_congr_support fun _ hk => congrArg (·^2) (h.act (sub hk) A)

theorem Stage.translate (a : Stage T M γ t p η ρ) (qp : 0 ≤ q)
    (fit : 40*T.r+q ≤ p) (sub : ν.support ⊆ V.sets q) :
    Part T M (translated M ν γ) (translated M ν (op ρ M*γ)) t η ρ := by
  have rp : 0 ≤ 40*T.r := by linarith only [T.r_one]
  have small : V.sets (40*T.r) ⊆ V.sets R :=
    (V.mono (by linarith only [fit,qp] : 40*T.r ≤ p)).trans a.dom
  have dom := sub.trans ((V.mono (by linarith only [fit,rp] : q ≤ p)).trans a.dom)
  have range {v k : G} (hv : v ∈ V.sets (40*T.r)) (hk : k ∈ ν.support) :
      v*k ∈ V.sets p := V.mono fit (V.mul rp qp hv (sub hk))
  refine ⟨a.e.model,a.valid,mul_pos a.param.pos a.e.pos,a.sq_error,a.spread,a.range,?_,?_,?_,?_⟩
  · rw [translated_norm a.e.model dom]
    exact a.component.1
  · rw [translated_norm a.e.model dom]
    exact (a.valid.norm_le _).trans a.e.unit.le
  · intro v hv
    simp only [translated,mul_mix,← mix_sub,mix_sq]
    exact ν.ex_le_const_support fun k hk => a.product_near (small hv) (dom hk) (range hv hk)
  · intro v hv
    simp only [translated,mul_mix,← mix_sub,mix_sq]
    rw [Law.ex_comm]
    exact ν.ex_le_const_support fun k hk => a.product_fixed (small hv) (dom hk) (range hv hk)

end BabaiDiameter.Testing
