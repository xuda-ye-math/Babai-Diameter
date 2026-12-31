import BabaiDiameter.LogLog.QuantumVectorsMixture

/-! A simultaneous entropy plateau for matrix-space vector averages. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

theorem vectors {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (ρ : Matrix I I ℂ) (st : State ρ) {d m : ℝ}
    (rank : (ρ.rank:ℝ) ≤ 2*d) (size : log (4*d) ≤ m) (big : 10^10 ≤ m)
    {J : ℕ} (jl : m^100 ≤ (J:ℝ)) (ju : (J:ℝ) ≤ m^110)
    (C : ℕ → Finset G) (one : 1 ∈ C 0) (inc : ∀ j < J, C j ⊆ C (j+1))
    (move : ∀ x ∈ C J, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400) :
    ∃ (j : ℕ) (μ : Law G), j < J ∧ μ.support ⊆ C j ∧
      ∀ f : G → G, (∀ x ∈ C j, f x ∈ C (j+1)) →
      ((∃ a, ∀ x, f x = a*x) ∨
      (∃ g, (CFC.sqrt ρ*U g-U g*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400 ∧
        ∀ x, f x = g⁻¹*x*g)) →
      (CFC.sqrt (avg μ (fun x => project (U x*CFC.sqrt ρ))) -
        CFC.sqrt (avg μ (fun x => project (U (f x)*CFC.sqrt ρ)))).frobeniusNorm^2 ≤ 1/m^35 := by
  let X := fun x => project (U x*CFC.sqrt ρ)
  by_contra no
  have climb (j : ℕ) (le : j ≤ J) :
      ∃ μ : Law G, μ.support ⊆ C j ∧ μ.support.card ≤ 2^j ∧
        (j:ℝ)*(1/m^40) ≤ entropy (mean μ X) := by
    induction j with
    | zero =>
      refine ⟨Law.pure 1,?_,?_,?_⟩
      · rwa [Law.support_pure,singleton_subset_iff]
      · simp [Law.support_pure]
      rw [Nat.cast_zero,zero_mul]
      have h : State (mean (Law.pure 1) X) :=
        State.mean _ (fun x _ => PhaseVectors.project_unit st (uni x))
      exact h.entropy_nonneg
    | succ j ih =>
      have lt : j < J := le
      obtain ⟨μ,s,few,low⟩ := ih lt.le
      have bad : ¬_ := fun h => no ⟨j,μ,lt,s,h⟩
      push Not at bad
      obtain ⟨f,maps,act,strict⟩ := bad
      refine ⟨PhaseVectors.extend μ f,PhaseVectors.support_step s (inc j lt) maps,
        PhaseVectors.extension_size f few,?_⟩
      rw [← mean_avg,← mean_avg] at strict
      have h := PhaseVectors.rise U uni st rank size big ju μ
        (few.trans (Nat.pow_le_pow_right (by decide) lt.le)) f act strict
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left low _).trans h
  obtain ⟨μ,s,few,low⟩ := climb J le_rfl
  have high := PhaseVectors.encode_upper st rank size big ju U uni μ few
    (fun x hx => move x (s hx))
  exact not_lt_of_ge (low.trans high) (PhaseVectors.exceeds big jl)

end BabaiDiameter.LogLog.Quantum
