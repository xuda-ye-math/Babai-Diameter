import BabaiDiameter.LogLog.QuantumRowsGram

/-! The Gaussian of squared phase distance is a positive kernel.
The proof uses the real Gram matrix and Schur powers. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace RowGeometry

variable {G I J : Type}

def power (H : Matrix I I ℝ) (n : ℕ) : Matrix I I ℝ :=
  of fun i j => (H i j)^n

theorem positive_power {H : Matrix I I ℝ} (pos : H.PosSemidef) (n : ℕ) :
    (power H n).PosSemidef := by
  induction n with
  | zero =>
    have e : power H 0 = vecMulVec (fun _ => (1:ℝ)) (star (fun _ => (1:ℝ))) := by
      ext i j
      simp [power,vecMulVec_apply]
    rw [e]
    exact posSemidef_vecMulVec_self_star _
  | succ n ih =>
    have e : power H (n+1) = hadamard (power H n) H := by
      ext i j
      simp only [power,of_apply,hadamard_apply,pow_succ]
    rw [e]
    exact ih.hadamard pos

variable [Fintype I]

theorem quadratic {H : Matrix I I ℝ} (pos : H.PosSemidef) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i*c j*H i j := by
  have t := pos.dotProduct_mulVec_nonneg c
  rw [dotProduct] at t
  apply t.trans_eq
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,star_trivial,mulVec_apply,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [row_apply]; ring

theorem exp_quadratic {H : Matrix I I ℝ} (pos : H.PosSemidef) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i*c j*Real.exp (H i j) := by
  have h (z : ℝ) : HasSum (fun n : ℕ => z^n/n.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial z).hasSum
  have t : HasSum (fun n : ℕ => ∑ i, ∑ j, c i*c j*((H i j)^n/n.factorial))
      (∑ i, ∑ j, c i*c j*Real.exp (H i j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (h (H i j)).mul_left (c i*c j)
  apply HasSum.nonneg _ t
  intro n
  simp only [← mul_div_assoc,← sum_div]
  exact div_nonneg (quadratic (positive_power pos n) c) (Nat.cast_nonneg _)

omit [Fintype I] in
def realGram (a : I → ℂ) : Matrix I I ℝ :=
  vecMulVec (fun i => (a i).re) (star (fun i => (a i).re)) +
  vecMulVec (fun i => (a i).im) (star (fun i => (a i).im))

omit [Fintype I] in
theorem realGram_pos (a : I → ℂ) : (realGram a).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)

omit [Fintype I] in
theorem realGram_distance (a : I → ℂ) (i j : I) :
    ‖a i-a j‖^2 = realGram a i i+realGram a j j-2*realGram a i j := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    realGram,Matrix.add_apply,vecMulVec_apply,star_trivial]
  ring

variable [Fintype G]

def phaseGram (μ : Law G) (a : I → G → ℂ) : Matrix I I ℝ :=
  ∑ g, μ.mass g • realGram (fun i => a i g)

omit [Fintype I] in
theorem phaseGram_pos (μ : Law G) (a : I → G → ℂ) : (phaseGram μ a).PosSemidef :=
  posSemidef_sum _ fun g _ => (realGram_pos _).smul (μ.mass_nonneg g)

omit [Fintype I] in
theorem phaseGram_distance (μ : Law G) (a : I → G → ℂ) (i j : I) :
    (phaseDistance μ (a i) (a j))^2 =
    phaseGram μ a i i+phaseGram μ a j j-2*phaseGram μ a i j := by
  rw [phaseDistance,Real.sq_sqrt (μ.ex_nonneg (fun g => ‖a i g-a j g‖^2) (fun _ => sq_nonneg _)),Law.ex_eq_sum_mass]
  simp only [phaseGram,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [realGram_distance (fun i => a i g)]
  ring

end RowGeometry
end BabaiDiameter.LogLog.Quantum
