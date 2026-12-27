import BabaiDiameter.Averaging.Contraction

/-! Parameters and elementary estimates for a common cap distribution. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real Finset HS Averaging Conjugacy
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ} {ρ : Law (Law G)}

structure Stage (T : Tests V s R) (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ)
    (t p η : ℝ) (ρ : Law (Law G)) : Prop where
  e : Estimate T M γ t
  param : Precision s η
  pp : 0 ≤ p
  fit : 3*T.r+p+1 ≤ R
  choice : Choice T M γ t p η ρ

theorem Estimate.stage [Fintype G] (e : Estimate T M γ t)
    (param : Precision s η) (tp : exp (-(2*s.W)) ≤ t)
    (pp : 0 ≤ p) (fit : 3*T.r+p+1 ≤ R)
    (wit : Witness T M γ t p) : ∃ ρ, Stage T M γ t p η ρ := by
  obtain ⟨ρ,b⟩ := e.choose param tp pp fit wit
  exact ⟨ρ,e,param,pp,fit,b⟩

namespace Stage
variable (a : Stage T M γ t p η ρ) {k : G}
include a

theorem dom : V.sets p ⊆ V.sets R := V.mono (by linarith only [a.fit,T.r_one])

theorem pack {μ : Law G} (h : μ ∈ ρ.support) : Pack T μ := a.choice.valid μ h

theorem valid : Valid ρ M :=
  fun _ h _ hx => a.e.model.unitary _ (T.triple_dom ((a.pack h).sub hx))

theorem shift {μ : Law G} (h : μ ∈ ρ.support) (hk : k ∈ V.sets p) : Shift T μ k :=
  (a.pack h).shift a.pp a.fit hk

theorem lower (hk : k ∈ V.sets p) :
    (1-3*η)*t ≤ dot (M k*γ) (op ρ M*(M k*γ)) := by
  rw [value]
  exact a.choice.lower k hk

theorem upper (hk : k ∈ V.sets p) :
    dot (M k*γ) (op ρ M*(M k*γ)) ≤ (1+η)*t := by
  rw [value]
  exact ρ.ex_le_const_support fun μ h =>
    (a.e.fixed_mean (a.shift h hk) ((a.pack h).atom.mono s.diffuse)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right a.param.le _) a.e.pos.le)

theorem lower_one : (1-3*η)*t ≤ dot γ (op ρ M*γ) := by
  simpa only [a.e.model.identity,Matrix.one_mul] using a.lower (V.one a.pp)

theorem upper_one : dot γ (op ρ M*γ) ≤ (1+η)*t := by
  simpa only [a.e.model.identity,Matrix.one_mul] using a.upper (V.one a.pp)

theorem small_error : s.ε ≤ η*t/10000 := by
  linarith only [s.rel a.e.floor,mul_le_mul_of_nonneg_right a.param.le a.e.pos.le]

theorem spread : Diffuse (differences ρ) s.atom :=
  Diffuse.bind (fun _ h => (a.pack h).atom.difference)

theorem range : (differences ρ).support ⊆ V.sets (6*T.r) := by
  intro z hz
  obtain ⟨μ,hμ,hz⟩ := Law.mem_support_bind.mp hz
  obtain ⟨w,hw,rfl⟩ := Law.mem_support_map.mp hz
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hw
  have rp : 0 ≤ 3*T.r := by linarith only [T.r_one]
  exact V.mono (by linarith : 3*T.r+3*T.r ≤ 6*T.r)
    (V.diff rp rp ((a.pack hμ).sub l) ((a.pack hμ).sub r))

end Stage
end BabaiDiameter.Testing
