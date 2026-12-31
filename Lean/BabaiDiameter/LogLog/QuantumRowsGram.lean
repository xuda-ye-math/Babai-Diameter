import BabaiDiameter.LogLog.QuantumRowsContract

/-! Pairwise distances are functions of the row Gram matrix. Applying
this identity to a contracted square root avoids any choice of a
unitary extension of a partial isometry. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace RowGeometry

variable {G I J : Type}

def separation (A : Matrix I I ℂ) (i j : I) := (A i i-A i j-A j i+A j j).re

theorem separation_outer (v : I → ℂ) (i j : I) :
    separation (vecMulVec v (star v)) i j = ‖v i-v j‖^2 := by
  have e : (v i-v j)*star (v i-v j) =
      v i*star (v i)-v i*star (v j)-v j*star (v i)+v j*star (v j) := by
    rw [star_sub]
    ring
  simp only [separation,vecMulVec_apply,Pi.star_apply]
  rw [← e,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem separation_gram [Fintype J] (M : Matrix I J ℂ) (i j : I) :
    separation (M*Mᴴ) i j = l2Norm (M i-M j)^2 := by
  simp only [separation,Matrix.mul_apply,conjTranspose_apply,← sum_sub_distrib,
    ← sum_add_distrib,Complex.re_sum,l2Norm_sq,Pi.sub_apply]
  exact sum_congr rfl fun k _ => separation_outer (fun i => M i k) i j

variable [Fintype G] [Fintype I] [DecidableEq I]

def phaseState (μ : Law G) (ρ : Matrix I I ℂ) (a : I → G → ℂ) :=
  avg μ (fun x => project (diagonal (fun i => a i x)*CFC.sqrt ρ))

def coordinates (μ : Law G) (ρ : Matrix I I ℂ) (a : I → G → ℂ) :=
  pullRows ρ*CFC.sqrt (phaseState μ ρ a)

theorem phase_pos (μ : Law G) (ρ : Matrix I I ℂ) (a : I → G → ℂ) :
    (phaseState μ ρ a).PosSemidef :=
  posSemidef_sum _ fun x _ =>
    (posSemidef_vecMulVec_self_star _).smul (μ.mass_nonneg x)

theorem gram (μ : Law G) (ρ : Matrix I I ℂ) (a : I → G → ℂ) :
    coordinates μ ρ a*(coordinates μ ρ a)ᴴ =
    avg μ (fun x =>
      let v := pullRows ρ *ᵥ (diagonal (fun i => a i x)*CFC.sqrt ρ).vec
      vecMulVec v (star v)) := by
  let X := phaseState μ ρ a
  change (pullRows ρ*X.sqrt)*(pullRows ρ*X.sqrt)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_sqrt,← Matrix.mul_assoc,
    Matrix.mul_assoc (pullRows ρ) X.sqrt,(phase_pos μ ρ a).sqrt_mul_self]
  unfold phaseState
  rw [← mean_avg,← mean_conj,mean_avg]
  simp only [project,outer_conj]

omit [Fintype I] [DecidableEq I] in
theorem separation_avg (μ : Law G) (A : G → Matrix I I ℂ) (i j : I) :
    separation (avg μ A) i j = μ.ex (fun x => separation (A x) i j) := by
  simp only [avg,separation,Matrix.sum_apply,Matrix.smul_apply,← sum_sub_distrib,
    ← sum_add_distrib,← smul_sub,← smul_add,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_mass]

theorem pair_distance (μ : Law G) {ρ : Matrix I I ℂ} (st : State ρ) (a : I → G → ℂ)
    (i j : I) (pi' : 0 < (ρ i i).re) (pj : 0 < (ρ j j).re) :
    phaseDistance μ (a i) (a j) = l2Norm (coordinates μ ρ a i-coordinates μ ρ a j) := by
  have e := separation_gram (coordinates μ ρ a) i j
  rw [gram,separation_avg] at e
  simp only [separation_outer,pull_action st _ i pi',pull_action st _ j pj] at e
  rw [phaseDistance,e,Real.sqrt_sq (l2Norm_nonneg _)]

end RowGeometry
end BabaiDiameter.LogLog.Quantum
