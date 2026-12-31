import BabaiDiameter.LogLog.SegmentSquareProduct

/-! Subtracting phases does not change the additive commutator.
The multiplicative commutator has the same square after subtracting one. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I X : Type}
variable [Fintype I] [DecidableEq I] {A B C : Matrix I I ℂ} {c b : ℝ}

def delta (A : Matrix I I ℂ) (ζ : ℂ) := A - ζ • (1 : Matrix I I ℂ)

def bracket (A B : Matrix I I ℂ) := A*B*Aᴴ*Bᴴ

def turn (C A : Matrix I I ℂ) := C*A*Cᴴ

theorem unit_mul (u : A ∈ unitaryGroup I ℂ) (v : B ∈ unitaryGroup I ℂ) :
    A*B ∈ unitaryGroup I ℂ := (unitaryGroup I ℂ).mul_mem u v

theorem unit_adj (u : A ∈ unitaryGroup I ℂ) : Aᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem u

theorem unit_turn (u : C ∈ unitaryGroup I ℂ) (v : A ∈ unitaryGroup I ℂ) :
    turn C A ∈ unitaryGroup I ℂ :=
  unit_mul (unit_mul u v) (unit_adj u)

theorem op_delta (u : A ∈ unitaryGroup I ℂ) {ζ : ℂ} (hz : ‖ζ‖ = 1) :
    (delta A ζ).opNorm ≤ 2 := by
  apply (opNorm_sub_le _ _).trans
  rw [opNorm_smul,hz,one_mul]
  linarith only [opNorm_le_one_of_unitary u,
    opNorm_one_le (n:=I) (𝕜:=ℂ)]

theorem turn_delta (u : C ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) (ζ : ℂ) :
    quad (delta (turn C A) ζ) = C * quad (delta A ζ) * Cᴴ := by
  have hv : C*Cᴴ = 1 := mem_unitaryGroup_iff.mp u
  have repr : delta (turn C A) ζ = C * delta A ζ * Cᴴ := by
    rw [delta,delta,turn,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
      Matrix.smul_mul,hv]
  rw [repr,quad_unit_right _ (unit_adj u),quad_mul]

omit [DecidableEq I] in
theorem quad_sub (A B : Matrix I I ℂ) :
    quad (A-B) ≤ (2:ℝ) • (quad A + quad B) := by
  rw [← sub_nonneg]
  have eq : (2:ℝ) • (quad A + quad B) - quad (A-B) = quad (A+B) := by
    simp only [two_smul,quad,conjTranspose_sub,conjTranspose_add,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
    abel
  rw [eq]
  exact quad_nonneg _

theorem sub_phases (A B : Matrix I I ℂ) (ζ ξ : ℂ) :
    delta A ζ*delta B ξ - delta B ξ*delta A ζ = A*B-B*A := by
  simp only [delta,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,smul_sub]
  rw [smul_comm ζ ξ]
  abel

theorem bracket_le (u : A ∈ unitaryGroup I ℂ) (v : B ∈ unitaryGroup I ℂ) (ζ ξ : ℂ) :
    quad (delta (bracket A B) 1) ≤
      (2:ℝ) • (quad (delta A ζ * delta B ξ) + quad (delta B ξ * delta A ζ)) := by
  have ua : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp u
  have ub : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp v
  have repr : delta (bracket A B) 1 =
      (delta A ζ*delta B ξ - delta B ξ*delta A ζ)*(Aᴴ*Bᴴ) := by
    rw [sub_phases,delta,one_smul,bracket,Matrix.sub_mul,← Matrix.mul_assoc (A*B),
      ← Matrix.mul_assoc (B*A),Matrix.mul_assoc B A,ua,Matrix.mul_one,ub]
  rw [repr,quad_unit_right _ (unit_mul (unit_adj u) (unit_adj v))]
  exact quad_sub _ _

theorem Upper.bracket {μ : Law X} {D F : X → Matrix I I ℂ} {ζ : X → ℂ}
    (h : Upper (mean μ fun i => quad (delta (D i) (ζ i))) c b)
    (k : Upper (mean μ fun i => quad (delta (F i) (ζ i))) c b)
    (cn : 0 ≤ c)
    (u : ∀ i ∈ μ.support, D i ∈ unitaryGroup I ℂ)
    (v : ∀ i ∈ μ.support, F i ∈ unitaryGroup I ℂ)
    (phase : ∀ i ∈ μ.support, ‖ζ i‖=1) :
    Upper (mean (μ.prod μ) fun p => quad (delta (Squares.bracket (D p.1) (F p.2)) 1))
      (2*(c*c+c*c)) (2*(c*b+4*b+(c*b+4*b))) := by
  let A (i : X) := delta (D i) (ζ i)
  let B (i : X) := delta (F i) (ζ i)
  have a : Upper (mean (μ.prod μ) fun p => quad (A p.1 * B p.2)) (c*c) (c*b+4*b) := by
    rw [mean_prod]
    exact h.product k cn fun i hi => op_delta (u i hi) (phase i hi)
  have f : Upper (mean (μ.prod μ) fun p => quad (B p.2 * A p.1)) (c*c) (c*b+4*b) := by
    rw [mean_prod']
    exact k.product h cn fun i hi => op_delta (v i hi) (phase i hi)
  apply ((a.add f).mul (by norm_num : (0:ℝ) ≤ 2)).lower
  rw [← mean_add,← mean_smul]
  refine mean_mono _ fun ij hij => ?_
  obtain ⟨hi,hj⟩ := Law.mem_support_prod.mp hij
  exact bracket_le (u _ hi) (v _ hj) _ _

end Squares
end BabaiDiameter.LogLog.Bridge
