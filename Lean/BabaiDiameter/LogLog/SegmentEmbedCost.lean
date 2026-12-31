import BabaiDiameter.LogLog.SegmentEmbedRoot

/-! Transfer a local error to leakage, traces, and weighted displacement. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (U : G →* Matrix J J ℂ) (W : Matrix J I ℂ) (iso : Wᴴ*W=1)
  (M : G → Matrix I I ℂ) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
  {Ω : Finset G} {ε : ℝ}

namespace Transfer

variable (X : Matrix J J ℂ) (Y : Matrix I I ℂ)

include st iso

omit [DecidableEq J] in
theorem trace_bound (le : ((X*W-W*Y)*CFC.sqrt ρ).frobeniusNorm ≤ ε) :
    ‖trace (W*ρ*Wᴴ*X) - trace (ρ*Y)‖ ≤ ε := by
  have bound := norm_trace_mul_le_frobeniusNorm ((X*W-W*Y)*ρ.sqrt) (W*ρ.sqrt)ᴴ
  rw [frobeniusNorm_conjTranspose,frobeniusNorm_isometry_mul iso,
    Quantum.Stationary.root_norm st,mul_one,conjTranspose_mul,conjTranspose_sqrt,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ ρ.sqrt ρ.sqrt,st.1.sqrt_mul_self,Matrix.sub_mul,
    Matrix.sub_mul,trace_sub] at bound
  have a : trace (X*W*ρ*Wᴴ) = trace (W*ρ*Wᴴ*X) := by
    rw [Matrix.mul_assoc X W,Matrix.mul_assoc X,trace_mul_comm]
  have b : trace (W*Y*ρ*Wᴴ) = trace (ρ*Y) := by
    rw [Matrix.mul_assoc W Y,trace_mul_cycle,iso,Matrix.one_mul,trace_mul_comm]
  rw [a,b] at bound
  exact bound.trans le

theorem motion (le : ((X*W-W*Y)*CFC.sqrt ρ).frobeniusNorm ≤ ε) :
    ((Y-1)*CFC.sqrt ρ).frobeniusNorm ≤ ((X-1)*CFC.sqrt (W*ρ*Wᴴ)).frobeniusNorm + ε := by
  rw [norm_lift W iso ρ st,Matrix.sub_mul X 1 W,Matrix.one_mul,
    ←frobeniusNorm_isometry_mul iso,←Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.sub_mul]
  apply (frobeniusNorm_sub_le_add_sub _ (X*W*CFC.sqrt ρ) _).trans
  rw [frobeniusNorm_sub_comm (W*Y*CFC.sqrt ρ),←Matrix.sub_mul (X*W) (W*Y),add_comm]
  exact add_le_add le_rfl le

theorem leakage (le : ((X*W-W*Y)*CFC.sqrt ρ).frobeniusNorm ≤ ε) :
    ((1-W*Wᴴ)*X*CFC.sqrt (W*ρ*Wᴴ)).frobeniusNorm ≤ ε := by
  have proj := (projection W iso).1
  have kill : (1-W*Wᴴ)*W = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,iso,Matrix.mul_one,sub_self]
  have h := frobeniusNorm_mul_le_opNorm_mul (1-W*Wᴴ) ((X*W-W*Y)*CFC.sqrt ρ)
  apply le_trans _ ((mul_le_of_le_one_left (frobeniusNorm_nonneg _) proj.one_sub.opNorm_le_one).trans le)
  rw [norm_lift W iso ρ st]
  rw [←Matrix.mul_assoc,Matrix.mul_sub,←Matrix.mul_assoc (1-W*Wᴴ) W,kill,Matrix.zero_mul,
    sub_zero,←Matrix.mul_assoc] at h
  exact h

end Transfer

end BabaiDiameter.LogLog.Bridge
