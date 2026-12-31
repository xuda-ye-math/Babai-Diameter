import BabaiDiameter.LogLog.QuantumLetters

/-! A high-probability test remains likely after a small rotation.
Applying domination to the complementary test transfers the lower bound. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {ρ σ E : Matrix ι ι ℂ} {C u v η : ℝ}

theorem State.test_le (h : State ρ) (M : Matrix ι ι ℂ) :
    (ρ * M).trace.re ≤ M.opNorm := by
  rw [trace_mul_comm]
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans_eq ?_)
  rw [h.traceNorm_eq,mul_one]

theorem State.test_diff (h : State ρ) {M N : Matrix ι ι ℂ} (close : (M - N).opNorm ≤ u) :
    (ρ * M).trace.re - (ρ * N).trace.re ≤ u := by
  rw [← Complex.sub_re,← trace_sub,← Matrix.mul_sub]
  exact (h.test_le _).trans close

theorem contraction_diff {M : Matrix ι ι ℂ} (contr : M.opNorm ≤ 1)
    (close : (ρ - σ).traceNorm ≤ v) :
    (ρ * M).trace.re - (σ * M).trace.re ≤ v := by
  rw [← Complex.sub_re,← trace_sub,← Matrix.sub_mul,trace_mul_comm]
  exact (re_trace_mul_le_traceNorm contr _).trans close

theorem comm_conj {M U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ)
    (close : (M * U - U * M).opNorm ≤ u) : (M - U * M * Uᴴ).opNorm ≤ u := by
  have t : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [← opNorm_mul_unitary _ (show Uᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hu),
    Matrix.sub_mul,Matrix.mul_assoc M,t,Matrix.mul_one] at close
  exact close

omit [DecidableEq ι] in
theorem dominated_test {M : Matrix ι ι ℂ} (pos : 0 ≤ M) (dom : σ ≤ C • ρ + E) :
    (σ * M).trace.re ≤ C * (ρ * M).trace.re + (E * M).trace.re := by
  have h := (nonneg_iff_posSemidef.mp pos).re_trace_mul_le_of_le dom
  rw [trace_mul_comm M,trace_mul_comm M,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    RCLike.re_to_complex,RCLike.re_to_complex,Complex.add_re,Complex.smul_re,smul_eq_mul] at h
  exact h

theorem dominated_lower {M : Matrix ι ι ℂ} (hr : State ρ) (hs : State σ) (pe : 0 ≤ E)
    (dom : σ ≤ C • ρ + E) (hc : 1 ≤ C) (pos : 0 ≤ M) (ub : M ≤ 1)
    (mass : 1 - 2*η - (u+v) ≤ (ρ * M).trace.re) :
    1 - 2*C*η - C*(u+v) - E.trace.re ≤ (σ * M).trace.re := by
  have p := dominated_test (sub_nonneg.mpr ub) dom
  have q := (nonneg_iff_posSemidef.mp pe).re_trace_mul_le_of_le (sub_le_self 1 pos)
  simp only [Matrix.mul_sub,Matrix.mul_one,trace_sub,RCLike.re_to_complex,Complex.sub_re,
    hs.re,hr.re] at p q
  linarith only [p,q,mul_le_mul_of_nonneg_left mass (zero_le_one.trans hc)]

variable [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {Q : Matrix (κ × ι) (κ × ι) ℂ} {X : κ → Matrix ι ι ℂ} {U : Matrix ι ι ℂ}
  {ρ σ E : Matrix (ι × ι) (ι × ι) ℂ}

theorem compressed_mass (unit : ∀ a, X a ∈ unitaryGroup ι ℂ) (hu : U ∈ unitaryGroup ι ℂ)
    (hr : State ρ) (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (mass : 1 - 2*η ≤ (Q * omegaState X ρ).trace.re)
    (comm : (Q * ((1:Matrix κ κ ℂ) ⊗ₖ U) - ((1:Matrix κ κ ℂ) ⊗ₖ U) * Q).opNorm ≤ u)
    (near : (sharp U * ρ * (sharp U)ᴴ - ρ).traceNorm ≤ v) :
    1 - 2*η - (u+v) ≤ (ρ * compressed (fun a => Uᴴ * X a * U) Q).trace.re := by
  let D := (1:Matrix κ κ ℂ) ⊗ₖ U
  have ud : D ∈ unitaryGroup (κ × ι) ℂ := kron_unitary (unitaryGroup κ ℂ).one_mem hu
  have n : (compressed X Q - compressed X (D*Q*Dᴴ)).opNorm ≤ u := by
    rw [← compressed_sub]
    exact (compressed_norm _ unit).trans (comm_conj ud comm)
  have c := (hr.conj (sharp_unitary hu)).test_diff n
  have op : (compressed X Q).opNorm ≤ 1 :=
    (compressed_norm _ unit).trans
      ((nonneg_iff_posSemidef.mp pos).opNorm_le_one (Matrix.le_iff.mp ub))
  rw [traceNorm_sub_comm] at near
  have t := contraction_diff op near
  rw [← compressed_trace] at mass
  rw [compressed_conj _ _ hu,← Matrix.mul_assoc,trace_mul_comm]
  change _ ≤ (sharp U * (ρ * ((sharp U)ᴴ * compressed X (D*Q*Dᴴ)))).trace.re
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  linarith only [mass,c,t]

theorem weighted_lower (unit : ∀ a, X a ∈ unitaryGroup ι ℂ) (hu : U ∈ unitaryGroup ι ℂ)
    (hr : State ρ) (hs : State σ) (pe : 0 ≤ E) (dom : σ ≤ C • ρ + E) (hc : 1 ≤ C)
    (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (mass : 1 - 2*η ≤ (Q * omegaState X ρ).trace.re)
    (comm : (Q * ((1:Matrix κ κ ℂ) ⊗ₖ U) - ((1:Matrix κ κ ℂ) ⊗ₖ U) * Q).opNorm ≤ u)
    (near : (sharp U * ρ * (sharp U)ᴴ - ρ).traceNorm ≤ v) :
    1 - 2*C*η - C*(u+v) - E.trace.re ≤
      (σ * compressed (fun a => Uᴴ * X a * U) Q).trace.re := by
  obtain ⟨p,b⟩ := compressed_effect (conjugated_unit unit hu) pos ub
  exact dominated_lower hr hs pe dom hc p b (compressed_mass unit hu hr pos ub mass comm near)

end BabaiDiameter.LogLog.Quantum
