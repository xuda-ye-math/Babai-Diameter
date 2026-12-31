import BabaiDiameter.LogLog.BridgeVolumeTrace

/-! Summing the supporting line on an arbitrary orthonormal family. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume
variable {d : ℕ} {N : Scale} {ε : ℝ} {A T : E d →L[ℝ] E d}

variable {p : ℕ} {v : Fin p → E d}

theorem partial_trace (pos : T.IsPositive) (orth : Orthonormal ℝ v) :
    ∑ i, ⟪v i,T (v i)⟫ ≤ LinearMap.trace ℝ (E d) T.toLinearMap := by
  classical
  have inj := orth.linearIndependent.injective
  obtain ⟨S,b,sub,eq⟩ :=
    ((orthonormal_subtype_range inj).mpr orth).exists_orthonormalBasis_extension
  let f : Fin p → ↥S := fun i => ⟨v i,sub (mem_range_self _)⟩
  have fi : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  rw [LinearMap.trace_eq_sum_inner _ b, eq]
  change _ ≤ ∑ x : ↥S, ⟪x.val,T x.val⟫
  apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg
    (s := Finset.univ.image f) (fun x : ↥S => pos.inner_nonneg_right x.val))
  rw [Finset.sum_image fi.injOn]

theorem family_square (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x)
    (orth : Orthonormal ℝ v) {a : ℝ} (ap : 0 < a)
    (small : LinearMap.trace ℝ (E d) T.toLinearMap ≤ p*a) :
    ∑ i, ‖A (v i)‖^2 ≤ (p:ℝ) * ((1+ε)^2 * (a/(a+ε))) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    response_square he pos eq (v i) (orth.1 i) a)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have k := (partial_trace pos orth).trans small
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (add_pos ap he))
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left k he.le) _) (sq_nonneg _)).trans_eq
  have : 0 < a+ε := add_pos ap he
  field_simp
  ring

end Volume

end BabaiDiameter.LogLog.Bridge
