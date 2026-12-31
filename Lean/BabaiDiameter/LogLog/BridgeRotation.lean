import BabaiDiameter.LogLog.BridgeVariance

/-! Orthogonal mixing of two independent standard Euclidean Gaussian vectors. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open ContinuousLinearMap

variable {d : ℕ}

def rotate (a b : ℝ) : E d × E d →L[ℝ] E d × E d :=
  (a • fst ℝ (E d) (E d) + b • snd ℝ (E d) (E d)).prod (b • fst ℝ (E d) (E d) - a • snd ℝ (E d) (E d))

theorem norm_pair {a b : ℝ} (h : a^2 + b^2 = 1) (x y : E d) :
    ‖a • x + b • y‖^2 + ‖b • x - a • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  linarith only [congrArg (· * ‖x‖^2) h,congrArg (· * ‖y‖^2) h]

private theorem dual_pair {a b : ℝ} (h : a^2 + b^2 = 1) (A B : StrongDual ℝ (E d)) :
    ‖a • A + b • B‖^2 + ‖b • A - a • B‖^2 = ‖A‖^2 + ‖B‖^2 := by
  let e := InnerProductSpace.toDual ℝ (E d)
  obtain ⟨x,rfl⟩ := e.surjective A
  obtain ⟨y,rfl⟩ := e.surjective B
  have sm (r : ℝ) (z : E d) : r • e z = e (r • z) := by
    ext u
    simp only [e,smul_apply,smul_eq_mul,InnerProductSpace.toDual_apply_apply,real_inner_smul_left]
  rw [sm,sm,sm,sm,← map_add,← map_sub]
  simpa only [e.norm_map] using norm_pair h x y

private theorem dual_parts (a b : ℝ) (L : StrongDual ℝ (E d × E d)) :
    let A := L.comp (inl ℝ (E d) (E d))
    let B := L.comp (inr ℝ (E d) (E d))
    (L.comp (rotate a b)).comp (inl ℝ (E d) (E d)) = a • A + b • B ∧
      (L.comp (rotate a b)).comp (inr ℝ (E d) (E d)) = b • A - a • B := by
  constructor
  · ext x
    change L (a • x+b • (0:E d),b • x - a • (0:E d)) = a • L (x,0)+b • L (0,x)
    rw [← map_smul,← map_smul,← map_add]
    simp
  · ext x
    change L (a • (0:E d)+b • x,b • (0:E d) - a • x) = b • L (x,0)-a • L (0,x)
    rw [← map_smul,← map_smul,← map_sub]
    simp

abbrev standardPair (d : ℕ) := (stdGaussian (E d)).prod (stdGaussian (E d))

theorem preserve_rotation {a b : ℝ} (h : a^2 + b^2 = 1) :
    MeasurePreserving (rotate a b) (standardPair d) (standardPair d) := by
  refine ⟨(rotate _ _).measurable,Measure.ext_of_charFunDual ?_⟩
  ext L
  obtain ⟨h₁,h₂⟩ := dual_parts a b L
  rw [charFunDual_map,charFunDual_prod,charFunDual_prod,h₁,h₂]
  simp only [charFunDual_stdGaussian,← Complex.exp_add]
  have t := dual_pair h (L.comp (inl ℝ (E d) (E d))) (L.comp (inr ℝ (E d) (E d)))
  rw [← Complex.ofReal_inj] at t
  push_cast at t
  congr 1
  linear_combination -t / 2

end BabaiDiameter.LogLog.Bridge
