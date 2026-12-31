import BabaiDiameter.LogLog.QuantumState

/-! Trace norm contraction and realization of arbitrary finite measurements. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum

open Matrix Real
open scoped ComplexOrder MatrixOrder

variable {ι κ J Z : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype Z]
  (K : J → Matrix κ ι ℂ)

omit [Fintype κ] in
theorem channel_sub (A B : Matrix ι ι ℂ) :
    channel K (A-B) = channel K A - channel K B := by
  simp only [channel,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem pull_mono {X Y : Matrix κ κ ℂ} (xy : X ≤ Y) : pull K X ≤ pull K Y := by
  rw [Matrix.le_iff]
  simp only [pull,← Finset.sum_sub_distrib,← Matrix.sub_mul,← Matrix.mul_sub]
  exact posSemidef_sum _ fun j _ => (Matrix.le_iff.mp xy).conjTranspose_mul_mul_same (K j)

variable [DecidableEq ι] [DecidableEq κ] (hk : ∑ j, (K j)ᴴ * K j = 1)
include hk

theorem pull_contraction (Y : Matrix κ κ ℂ) (hY : Y.opNorm ≤ 1) : (pull K Y).opNorm ≤ 1 := by
  rw [opNorm_le_iff_conjTranspose_mul_self_le zero_le_one,one_pow,one_smul] at hY ⊢
  have le : (pull K Y)ᴴ * pull K Y ≤ pull K (Yᴴ * Y) := by
    rw [Matrix.le_iff,schwarz K hk]
    exact posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _
  refine le.trans ((pull_mono K hY).trans_eq ?_)
  simpa only [pull,Matrix.mul_one] using hk

theorem channel_traceNorm (A : Matrix ι ι ℂ) :
    (channel K A).traceNorm ≤ A.traceNorm := by
  apply traceNorm_le_iff.mpr
  intro Y hY
  rw [trace_mul_comm,← trace_pull,trace_mul_comm]
  exact re_trace_mul_le_traceNorm (pull_contraction K hk Y hY) A

theorem channel_distance (A B : Matrix ι ι ℂ) :
    (channel K A - channel K B).traceNorm ≤ (A-B).traceNorm :=
  (channel_sub K A B) ▸ channel_traceNorm K hk (A-B)

omit hk in
theorem avg_distance (μ : Law Z) (A B : Z → Matrix ι ι ℂ) :
    (avg μ A - avg μ B).traceNorm ≤ μ.ex (fun z => (A z - B z).traceNorm) := by
  simp only [avg,← Finset.sum_sub_distrib,← smul_sub,Law.ex_eq_sum_mass]
  apply (traceNorm_sum_le _ _).trans
  exact Finset.sum_le_sum fun z _ => by rw [traceNorm_real_smul,abs_of_nonneg (μ.mass_nonneg z)]

end BabaiDiameter.LogLog.Quantum
