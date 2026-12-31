import BabaiDiameter.LogLog.QuantumQuotientData

/-! The amplified conjugation action on a ball three times as large as
the quotient ball. This radius contains every change of lift used below. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical

variable {s : Scales} {f : Frame s} {I : Type} [Fintype I] [DecidableEq I]
  {M : s.a.G → Matrix I I ℂ}

theorem sharp_difference {X Y : Matrix I I ℂ} (hx : X ∈ unitaryGroup I ℂ)
    (hy : Y ∈ unitaryGroup I ℂ) :
    (sharp X - sharp Y).opNorm ≤ 2*(X-Y).opNorm := by
  have eq : Y ⊗ₖ Xᴴᵀ - Y ⊗ₖ Yᴴᵀ = Y ⊗ₖ (Xᴴᵀ - Yᴴᵀ) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [Matrix.sub_apply,kronecker_apply,mul_sub]
  unfold sharp
  apply (opNorm_sub_le_add_sub _ (Y ⊗ₖ Xᴴᵀ) _).trans
  rw [← kron_sub,eq,opNorm_kronecker,opNorm_kronecker,opNorm_transpose,
    opNorm_conjTranspose,← Matrix.transpose_sub,← conjTranspose_sub,opNorm_transpose,
    opNorm_conjTranspose,two_mul]
  exact add_le_add (mul_le_of_le_one_right (opNorm_nonneg _) (opNorm_le_one_of_unitary hx))
    (mul_le_of_le_one_left (opNorm_nonneg _) (opNorm_le_one_of_unitary hy))

namespace QuotientData

abbrev space (I : Type) [Fintype I] := (I × I) × Fin ((Fintype.card I)^6)

def action (f : Frame s) (M : s.a.G → Matrix I I ℂ) (a : f.H) : Matrix (space I) (space I) ℂ :=
  copies ((Fintype.card I)^6) (sharp (M a.val))

variable (d : QuotientData f M)
include d

theorem inside {a : f.H} (ha : a ∈ (s.original.restrict f.H).sets (3*(s.P:ℝ)^100000)) :
    a.val ∈ s.original.sets ((s.P:ℝ)^600001) :=
  d.base.base.balls (by decide) (d.base.short (s.original.mem_restrict.mp ha))

theorem unit {a : f.H} (ha : a ∈ (s.original.restrict f.H).sets (3*(s.P:ℝ)^100000)) :
    sharp (M a.val) ∈ unitaryGroup (I × I) ℂ :=
  sharp_unitary (d.base.model.unitary _ (d.inside ha))

theorem amplified [Nonempty I] :
    LocalModel ((s.original.restrict f.H).sets (3*(s.P:ℝ)^100000)) (1/(s.P:ℝ)^40000)
      (action f M) := by
  apply copies.model (n:=(Fintype.card I)^6) (by positivity)
    (M:=fun a : f.H => sharp (M a.val))
  have p := s.Pp
  refine ⟨inferInstance,by positivity,(s.original.restrict f.H).one (by positivity),
    fun _ h => (s.original.restrict f.H).inv h,fun _ h => d.unit h,?_,?_,?_⟩
  · change sharp (M 1) = 1
    rw [d.base.model.identity,sharp,conjTranspose_one,transpose_one,one_kronecker_one]
  · intro a ha
    change sharp (M a.val⁻¹) = _
    rw [d.base.model.adjoint _ (d.inside ha),sharp_adjoint]
  · intro a ha b hb hab
    change (sharp (M (a.val*b.val)) - sharp (M a.val)*sharp (M b.val)).opNorm ≤ _
    rw [← sharp_mul]
    have h := d.base.model.unitary
    apply (sharp_difference (h _ (d.inside hab))
      ((unitaryGroup I ℂ).mul_mem (h _ (d.inside ha)) (h _ (d.inside hb)))).trans
    exact (mul_le_mul_of_nonneg_left (d.base.model.approx _ (d.inside ha) _ (d.inside hb)
      (d.inside hab)) (by norm_num : (0:ℝ) ≤ 2)).trans (QuotientBounds.sharp d.base.large)

end QuotientData
end BabaiDiameter.LogLog.Quantum
