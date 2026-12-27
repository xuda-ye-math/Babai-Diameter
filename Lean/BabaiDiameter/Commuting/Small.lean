import BabaiDiameter.Blocks.Spectra

/-! Small weighted coefficients survive restriction and unitary change of basis. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

def Small (V : BallSystem G) (s Y : ℝ) (M : G → Matrix I I ℂ) (τ : ℝ) : Prop :=
  ∃ ρ ∈ states I, ∀ x, Within V s Y 200 x → x ≠ 1 → ‖coefficient M ρ x‖ ≤ τ

omit [DecidableEq I] in
theorem Small.restrict (p : Small V s Y M τ) (L : Subgroup G) [Fintype L] :
    Small (V.restrict L) s Y (fun x => M x) τ := by
  obtain ⟨ρ,h,a⟩ := p
  exact ⟨ρ,h,fun _ m n => a _ (V.mem_restrict.mp m) (fun e => n (Subtype.ext e))⟩

theorem trace_coord (u : U ∈ unitaryGroup I ℂ) (N : Matrix I I ℂ) :
    (coord U N).trace = N.trace := by
  have e : U * Uᴴ = 1 := u.2
  rw [coord,trace_mul_comm,← Matrix.mul_assoc,e,Matrix.one_mul]

theorem Small.basis (p : Small V s Y M τ) (u : U ∈ unitaryGroup I ℂ) :
    Small V s Y (fun x => coord U (M x)) τ := by
  obtain ⟨ρ,h,a⟩ := p
  refine ⟨coord U ρ,⟨h.1.conjTranspose_mul_mul_same U,(trace_coord u ρ).trans h.2⟩,?_⟩
  intro x m n
  rw [coefficient,← coord_mul u,trace_coord u]
  exact a _ m n

end BabaiDiameter.Commuting
