import BabaiDiameter.Models.Separation

/-! Orthogonal changes of basis for families of unitary matrices. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

variable {U W : Matrix I I ℂ} {f : α → Matrix I I ℂ}

noncomputable def coord (U A : Matrix I I ℂ) := Uᴴ*A*U

omit [DecidableEq I] in
theorem coord_comp (U W A : Matrix I I ℂ) :
    coord W (coord U A) = coord (U*W) A := by
  simp only [coord,conjTranspose_mul,Matrix.mul_assoc]

theorem coord_mul (u : U ∈ unitaryGroup I ℂ) (A B : Matrix I I ℂ) :
    coord U (A*B) = coord U A * coord U B := by
  have t : U * Uᴴ = 1 := u.2
  simp only [coord,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U,t,Matrix.one_mul]

theorem coord_unit (u : U ∈ unitaryGroup I ℂ) (w : W ∈ unitaryGroup I ℂ) :
    coord U W ∈ unitaryGroup I ℂ := mul_mem (mul_mem (Unitary.star_mem u) w) u

theorem coord_dist (u : U ∈ unitaryGroup I ℂ) (A B : Matrix I I ℂ) :
    (coord U A - coord U B).opNorm = (A - B).opNorm := by
  have h : Uᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem u
  rw [coord,coord,← Matrix.sub_mul,← Matrix.mul_sub,opNorm_mul_unitary _ u,opNorm_unitary_mul h]

theorem coord_scalar (u : U ∈ unitaryGroup I ℂ) (z : ℂ) :
    coord U (z • (1 : Matrix I I ℂ)) = z • (1 : Matrix I I ℂ) := by
  have t : Uᴴ * U = 1 := u.1
  rw [coord,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,t]

structure Family (f : α → Matrix I I ℂ) (a : ℝ) : Prop where
  unit : ∀ x, f x ∈ unitaryGroup I ℂ
  error : ∀ x y, (f x*f y - f y*f x).opNorm ≤ a

theorem Family.basis (h : Family f a) (u : U ∈ unitaryGroup I ℂ) :
    Family (fun x => coord U (f x)) a where
  unit x := coord_unit u (h.unit x)
  error x y := by rw [← coord_mul u,← coord_mul u,coord_dist u]; exact h.error _ _

def Approx (f : α → Matrix I I ℂ) (ε : ℝ) : Prop :=
  ∃ U ∈ unitaryGroup I ℂ, ∃ d : α → I → ℂ,
    (∀ x i, ‖d x i‖ = 1) ∧ ∀ x, (coord U (f x) - diagonal (d x)).opNorm ≤ ε

theorem Approx.basis (u : U ∈ unitaryGroup I ℂ)
    (h : Approx (fun x => coord U (f x)) ε) : Approx f ε := by
  obtain ⟨V,v,d,r,s⟩ := h
  exact ⟨U*V,mul_mem u v,d,r,fun x => by rw [← coord_comp]; exact s x⟩

end BabaiDiameter.Diagonal
