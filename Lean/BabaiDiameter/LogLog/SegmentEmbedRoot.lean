import BabaiDiameter.LogLog.BridgeUnitary

/-! Isometric transport of the positive square root and its weighted norm bounds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (U : G →* Matrix J J ℂ) (W : Matrix J I ℂ) (iso : Wᴴ*W=1)
  (M : G → Matrix I I ℂ) (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
  {Ω : Finset G} {ε : ℝ}

include st in
omit [DecidableEq J] in
theorem root_op (A : Matrix J I ℂ) (le : A.opNorm ≤ ε) :
    (A*CFC.sqrt ρ).frobeniusNorm ≤ ε := by
  change (A*ρ.sqrt).frobeniusNorm ≤ ε
  apply (frobeniusNorm_mul_le_opNorm_mul _ _).trans
  rwa [Quantum.Stationary.root_norm st,mul_one]

include st in
omit [DecidableEq J] in
theorem root_frob (A : Matrix J I ℂ) (le : A.frobeniusNorm ≤ ε) :
    (A*CFC.sqrt ρ).frobeniusNorm ≤ ε*Real.sqrt ρ.opNorm := by
  change (A*ρ.sqrt).frobeniusNorm ≤ _
  apply (frobeniusNorm_mul_le_mul_opNorm _ _).trans
  refine mul_le_mul le (Real.le_sqrt_of_sq_le ?_) (opNorm_nonneg _)
    ((frobeniusNorm_nonneg _).trans le)
  rw [←opNorm_conjTranspose_mul_self,conjTranspose_sqrt,st.1.sqrt_mul_self]

namespace Transfer

include st iso

theorem sqrt_lift : (W*ρ*Wᴴ).sqrt = W*ρ.sqrt*Wᴴ := by
  apply ((posSemidef_sqrt ρ).mul_mul_conjTranspose_same W).sqrt_eq_of_mul_self_eq
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W,iso,Matrix.one_mul,← Matrix.mul_assoc ρ.sqrt ρ.sqrt,st.1.sqrt_mul_self]

theorem norm_lift (X : Matrix J J ℂ) :
    (X*CFC.sqrt (W*ρ*Wᴴ)).frobeniusNorm = (X*W*CFC.sqrt ρ).frobeniusNorm := by
  change (X*(W*ρ*Wᴴ).sqrt).frobeniusNorm = _
  have co : Wᴴ*(Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,iso]
  rw [sqrt_lift W iso ρ st,←Matrix.mul_assoc,←Matrix.mul_assoc,frobeniusNorm_mul_coisometry _ co]
  rfl

omit [DecidableEq J] in
theorem state : Quantum.State (W*ρ*Wᴴ) := by
  refine ⟨st.1.mul_mul_conjTranspose_same W,?_⟩
  rw [trace_mul_cycle,iso,Matrix.one_mul,st.2]

omit st in
theorem projection : IsStarProjection (W*Wᴴ) ∧ (W*Wᴴ).rank = Fintype.card I := by
  have p : IsStarProjection (W*Wᴴ) :=
    ⟨by unfold IsIdempotentElem; rw [← Matrix.mul_assoc,Matrix.mul_assoc W Wᴴ W,iso,Matrix.mul_one],
      (posSemidef_self_mul_conjTranspose W).isHermitian.eq⟩
  refine ⟨p,?_⟩
  have h := p.trace_eq_rank
  rw [trace_mul_comm,iso,trace_one] at h
  exact_mod_cast h.symm

end Transfer

end BabaiDiameter.LogLog.Bridge
