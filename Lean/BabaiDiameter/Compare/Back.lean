import BabaiDiameter.Compare.Score
import BabaiDiameter.Averaging.Stage

/-! One observation and the ideal estimate obtained by undoing its two multipliers. -/
set_option autoImplicit false
namespace BabaiDiameter.Compare
open Matrix HS Averaging Testing
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {μ : Law G} {k : G}

noncomputable def part (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k : G) :=
  avg μ M * (M k*γ)

noncomputable def readout (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k z : G) :=
  (M z)ᴴ * part M γ μ k

noncomputable def back (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (μ : Law G) (k y : G) :=
  (M k)ᴴ * readout M γ μ k y

noncomputable def effect (M : G → Matrix I I ℂ) (γ : Matrix I J ℂ) (k : G) (P : Matrix I I ℂ) :=
  (M k)ᴴ * (P * (M k*γ))

omit [Group G] [DecidableEq I] [Fintype J] in
theorem back_avg : avg μ (back M γ μ k) = effect M γ k (square M μ) := by
  rw [effect,square,Matrix.mul_assoc,avg_adj,avg_mul,mul_avg]
  rfl

omit [Group G] [DecidableEq I] in
theorem effect_dot (P : Matrix I I ℂ) :
    dot γ (effect M γ k P) = dot (M k*γ) (P*(M k*γ)) := (dot_adj _ _ _).symm

omit [Group G] [DecidableEq I] [Fintype J] in
theorem effect_avg (ρ : Law (Law G)) :
    avg ρ (fun μ => effect M γ k (square M μ)) = effect M γ k (op ρ M) := by
  rw [effect,op,avg_mul,mul_avg]
  rfl

theorem adj_norm {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ) (A : Matrix I J ℂ) :
    (Uᴴ*A).frobeniusNorm = A.frobeniusNorm :=
  frobeniusNorm_isometry_mul (V := Uᴴ) (by rw [conjTranspose_conjTranspose]; exact h.2) _

omit [Fintype J] in
theorem undo {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ) (A : Matrix I J ℂ) :
    U*(Uᴴ*A) = A := by rw [← Matrix.mul_assoc,show U*Uᴴ = 1 from h.2,Matrix.one_mul]

variable (h : LocalModel (V.sets R) s.ε M) (d : Shift T μ k)
include h d

theorem back_norm {y : G} (hy : y ∈ μ.support) :
    (back M γ μ k y).frobeniusNorm = (part M γ μ k).frobeniusNorm := by
  rw [back,readout,adj_norm (h.unitary _ d.key),adj_norm (h.unitary _ (d.sub hy))]

theorem part_le (unit : γ.frobeniusNorm = 1) :
    (part M γ μ k).frobeniusNorm ≤ 1 :=
  (average_le (fun _ hy => h.unitary _ (d.sub hy)) _).trans_eq
    ((h.act d.key _).trans unit)

theorem gain_avg :
    μ.ex (fun y => gain γ (back M γ μ k y)) = 3*(part M γ μ k).frobeniusNorm^2 := by
  have e : μ.ex (fun y => (back M γ μ k y).frobeniusNorm^2) =
      (part M γ μ k).frobeniusNorm^2 := by
    rw [← μ.ex_const ((part M γ μ k).frobeniusNorm^2)]
    exact μ.ex_congr_support fun _ hy => congrArg (·^2) (back_norm h d hy)
  simp only [gain,Law.ex_sub,Law.ex_const_mul,e,← dot_avg,back_avg,effect_dot,square,
    Matrix.mul_assoc,← dot_adj,dot_self,part]
  ring

end BabaiDiameter.Compare
