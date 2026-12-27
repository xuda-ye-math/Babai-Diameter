import BabaiDiameter.Motion.Bracket

/-! Errors for conjugation and group commutators on a common ball. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Balance
open scoped commutatorElement
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
    {Ω : Finset G} {ε t : ℝ} {M : G → Matrix I I ℂ}
    (V : BallSystem G) (h : LocalModel Ω ε M) {x y : G}
include h

theorem conjugation (tp : 0 ≤ t) (dom : V.sets (3*t) ⊆ Ω)
    (hx : x ∈ V.sets t) (hy : y ∈ V.sets t) :
    (M (x*y*x⁻¹) - rot (M x) (M y)).opNorm ≤ 2*ε := by
  have sub := (V.mono (by linarith : t ≤ 3*t)).trans dom
  have le := h.ball_error V tp [x,y,x⁻¹] (by simp only [List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]; exact ⟨hx,hy,V.inv hx⟩)
    (by simpa using dom)
  simpa [rot,h.adjoint _ (sub hx),mul_assoc] using le

theorem commutator (tp : 0 ≤ t) (dom : V.sets (4*t) ⊆ Ω)
    (hx : x ∈ V.sets t) (hy : y ∈ V.sets t) :
    (M ⁅x,y⁆ - bracket (M x) (M y)).opNorm ≤ 3*ε := by
  have sub := (V.mono (by linarith : t ≤ 4*t)).trans dom
  have le := h.ball_error V tp [x,y,x⁻¹,y⁻¹] (by simp only [List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]; exact ⟨hx,hy,V.inv hx,V.inv hy⟩)
    (by simpa using dom)
  simpa [bracket,rot,h.adjoint _ (sub hx),h.adjoint _ (sub hy),mul_assoc,
    commutatorElement_def] using le

omit h in
theorem frob_of_op {a : ℝ} {A D : Matrix I I ℂ} (le : (A-D).opNorm ≤ a) :
    (A-1).frobeniusNorm ≤ a*Real.sqrt (Fintype.card I) + (D-1).frobeniusNorm := by
  apply (frobeniusNorm_sub_le_add_sub _ D _).trans
  exact add_le_add_left ((frobeniusNorm_le_opNorm_mul_sqrt_card _).trans
    (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))) _

theorem comm_le (tp : 0 ≤ t) (dom : V.sets (4*t) ⊆ Ω)
    (hx : x ∈ V.sets t) (hy : y ∈ V.sets t) :
    (M ⁅x,y⁆-1).frobeniusNorm ≤
      3*ε*Real.sqrt (Fintype.card I) + 2*(M x-1).frobeniusNorm := by
  have sub := (V.mono (by linarith : t ≤ 4*t)).trans dom
  exact (frob_of_op (commutator V h tp dom hx hy)).trans
    (add_le_add_right (bracket_le (h.unitary _ (sub hx)) (h.unitary _ (sub hy))) _)

end BabaiDiameter.Motion
