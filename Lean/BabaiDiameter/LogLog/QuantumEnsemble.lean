import BabaiDiameter.LogLog.QuantumEnsembleWord

/-! An ensemble on the original matrix space which is almost invariant
under short conjugations and distinguishes the centralizer of D. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

private theorem expectation_gap {α : Type*} (μ : Law α) (E : α → Prop) (f : α → ℝ)
    {γ ε : ℝ} (hg : 0 ≤ γ) (he : 0 ≤ ε)
    (plain : ∀ a ∈ μ.support, f a ≤ 1)
    (strict : ∀ a ∈ μ.support, ¬ E a → f a ≤ 1 - γ + ε)
    (prob : μ.pr E ≤ 1/2) : μ.ex f ≤ 1 - γ + ε + γ * (1/2) := by
  classical
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left prob hg) (1-γ+ε))
  rw [Law.pr_eq,← Law.ex_const_mul,← μ.ex_const (1-γ+ε),← Law.ex_add]
  apply μ.ex_mono_support
  intro a ha
  by_cases t : E a
  · rw [ite_eq_left t]
    linarith only [plain a ha,he]
  · rw [ite_eq_right t,mul_zero,add_zero]
    exact strict a ha t

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace EnsembleData
variable {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P : ℝ}
  (d : EnsembleData V M P) {τ : Law G} {x : G}
  (supp : ∀ u ∈ τ.support, u ∈ V.sets (P^600000))
  (hx : x ∈ V.sets (3*P^100000))
include d supp

omit [Fintype G] in
theorem ensemble_state : State (choi (τ.map M)) := by
  apply choi_state
  intro U h
  obtain ⟨u,hu,rfl⟩ := Law.mem_support_map.mp h
  exact d.base.unit (by decide) (supp u hu)

include hx

theorem ensemble_invariant
    (dist : statDist (τ.map (fun u => x*u*x⁻¹)) τ ≤ 1/P^350000) :
    (sharp (M x) * choi (τ.map M) * (sharp (M x))ᴴ - choi (τ.map M)).traceNorm ≤
      1/P^300000 := by
  let F (u : G) := pure (extendModel V M P u)
  have s (u : G) : State (F u) := pure_state (d.base.extended_unit u)
  have base : mean τ F = mean τ (fun u => pure (M u)) := by
    apply mean_congr
    intro u hu
    unfold F
    rw [extend_eq (d.base.balls (by decide) (supp u hu))]
  have translated := mean_statDist s dist
  rw [mean_map,base] at translated
  rw [choi_eq,mean_map,← mean_conj]
  apply (traceNorm_sub_le_add_sub _ (mean τ (fun u => F (x*u*x⁻¹))) _).trans
  apply le_trans _ d.invariant_error
  apply add_le_add _ translated
  apply mean_distance
  intro u hu
  unfold F
  rw [extend_eq (d.conjugate_mem hx (supp u hu))]
  exact d.pure_shift hx (supp u hu)

omit [Fintype G] in
theorem ensemble_kernel (central : ∀ u ∈ τ.support, u*x = x*u) :
    (choi (τ.map M) * (sharp (M x) - 1)ᴴ * (sharp (M x) - 1)).trace.re ≤ 1/P^1000000 := by
  rw [choi_eq,mean_map,Matrix.mul_assoc,mean_trace]
  apply τ.ex_le_const_support
  intro u hu
  rw [← Matrix.mul_assoc]
  exact d.pure_small hx (supp u hu) (central u hu)

omit [Fintype G] in
theorem ensemble_gap
    (prob : τ.pr (fun u => u ∈ Subgroup.centralizer ({x}:Set G)) ≤ 1/2) :
    ‖(choi (τ.map M) * sharp (M x)).trace‖ ≤ 1 - 1/10^243 := by
  have p := d.base.pos
  rw [choi_eq,mean_map]
  apply (mean_coeff_norm _ _ _).trans
  apply le_trans _ d.coefficient_error
  refine expectation_gap _ _ _ (by positivity) (by positivity) ?_ ?_ prob
  · intro u hu
    have a := d.base.unit (by decide) (supp u hu)
    have b := sharp_unitary (d.base.unit (by decide) (d.short hx))
    rw [trace_mul_comm]
    exact (norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary b) _).trans_eq
      (pure_state a).traceNorm_eq
  · exact fun u hu nc => d.pure_separated hx (supp u hu) nc

end EnsembleData

theorem ensemble (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P : ℝ)
    (large : 10^400 ≤ P)
    (h : LocalModel (V.sets (P^(10^7:ℕ))) (1/P^(10^7:ℕ)) M)
    (dim : (Fintype.card ι:ℝ)^10 ≤ P) (size : log (Nat.card G) ≤ P)
    (gap : ∀ g ∈ V.sets (P^(10^7:ℕ)), g ≠ 1 →
      ‖(M g).trace‖ ≤ (1-1/10^242)*Fintype.card ι)
    (H D : Subgroup G) (_le : D ≤ H) (normal : H ≤ Subgroup.normalizer (D:Set G))
    (gen : Layers.Controlled V (P^7) D) :
    ∃ τ : Law G, (∀ g ∈ τ.support, g ∈ D ∧ g ∈ V.sets (P^600000)) ∧
      let ρ := choi (τ.map M)
      State ρ ∧ ∀ x ∈ H, x ∈ V.sets (3*P^100000) →
        let L := sharp (M x)
        (L*ρ*Lᴴ-ρ).traceNorm ≤ 1/P^300000 ∧
        (x ∈ Subgroup.centralizer (D:Set G) → (ρ*(L-1)ᴴ*(L-1)).trace.re ≤ 1/P^1000000) ∧
        (x ∉ Subgroup.centralizer (D:Set G) → ‖(ρ*L).trace‖ ≤ 1-1/10^243) := by
  have d := EnsembleData.of_model large h dim size gap
  obtain ⟨τ,s,dist,prob⟩ := ensemble_law V large size H D normal gen
  have support (u : G) (hu : u ∈ τ.support) := (s u hu).2
  refine ⟨τ,s,d.ensemble_state support,?_⟩
  intro x hx xb
  exact ⟨d.ensemble_invariant support xb (dist x hx xb),
    fun c => d.ensemble_kernel support xb (fun u hu =>
      Subgroup.mem_centralizer_iff.mp c _ (s u hu).1),
    fun nc => d.ensemble_gap support xb (prob x nc)⟩

end BabaiDiameter.LogLog.Quantum
