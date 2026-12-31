import BabaiDiameter.LogLog.QuantumVectorsEntropy

/-! Simultaneous left translations act exactly on the matrix vectors.
Conjugations are controlled by the one specified commutator. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace PhaseVectors

variable {G I : Type} {d m : ℝ} {j J : ℕ}

variable [Group G] [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}
  (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)

include uni in
theorem transformed (st : State ρ) (big : 10^10 ≤ m) (f : G → G)
    (act : ((∃ a, ∀ x, f x = a*x) ∨
      (∃ g, (CFC.sqrt ρ*U g-U g*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400 ∧
        ∀ x, f x = g⁻¹*x*g))) :
    let X := fun x => project (U x*CFC.sqrt ρ)
    ∃ T : Matrix (I × I) (I × I) ℂ, T ∈ unitaryGroup (I × I) ℂ ∧
      ∀ x, (T*X x*Tᴴ-X (f x)).traceNorm ≤ 4*(1/m^400) := by
  have mp : 0 < m := by linarith only [big]
  let R := CFC.sqrt ρ
  let X := fun x => project (U x*R)
  rcases act with ⟨a,h⟩|⟨g,comm,h⟩
  · refine ⟨(1 : Matrix I I ℂ)ᵀ ⊗ₖ U a,action_unitary (uni a) (unitaryGroup I ℂ).one_mem,?_⟩
    intro x
    dsimp only
    rw [project_action,h,map_mul,Matrix.mul_one,Matrix.mul_assoc,sub_self,traceNorm_zero]
    positivity
  let T := (U g)ᵀ ⊗ₖ U g⁻¹
  have ht : T ∈ unitaryGroup (I × I) ℂ := action_unitary (uni g⁻¹) (uni g)
  refine ⟨T,ht,?_⟩
  intro x
  have sy : State (project (U g⁻¹*(U x*R)*U g)) := by
    rw [← project_action]
    exact (project_unit st (uni x)).conj ht
  change (T*X x*Tᴴ-X (f x)).traceNorm ≤ _
  unfold T X
  rw [project_action]
  apply (project_distance sy (project_unit st (uni (f x)))).trans
  have k : (U g⁻¹*U x)ᴴ*(U g⁻¹*U x) = 1 :=
    mem_unitaryGroup_iff'.mp ((unitaryGroup _ _).mul_mem (uni _) (uni _))
  rw [h,map_mul,map_mul,← Matrix.mul_assoc,Matrix.mul_assoc (U g⁻¹*U x),
    Matrix.mul_assoc (U g⁻¹*U x) (U g),← Matrix.mul_sub,frobeniusNorm_isometry_mul k]
  change (R*U g-U g*R).frobeniusNorm ≤ _ at comm
  linarith only [comm,show 0 ≤ 1/m^400 by positivity]

include uni in
theorem image_loss (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110)
    (μ : Law G) (few : μ.support.card ≤ 2^J) (f : G → G)
    (act : ((∃ a, ∀ x, f x = a*x) ∨
      (∃ g, (CFC.sqrt ρ*U g-U g*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400 ∧
        ∀ x, f x = g⁻¹*x*g))) :
    let X := fun x => project (U x*CFC.sqrt ρ)
    entropy (mean μ X) - entropy (mean μ (fun x => X (f x))) ≤ 1/m^50 := by
  let X := fun x => project (U x*CFC.sqrt ρ)
  have s : State (mean μ X) := State.mean μ (fun x _ => project_unit st (uni x))
  have t : State (mean μ (fun x => X (f x))) := State.mean μ
    (fun x _ => project_unit st (uni (f x)))
  obtain ⟨T,ht,point⟩ := transformed U uni st big f act
  have dist := mean_distance μ (A:=fun x => T*X x*Tᴴ) (B:=fun x => X (f x))
    (fun x _ => point x)
  rw [mean_conj] at dist
  have dp := Cluster.rank_low st rank
  have r := (room_bounds dp J).2.2
  have cap (g : G → G) : ((mean μ (fun x => X (g x))).rank:ℝ) ≤ room d J := by
    apply le_trans _ r
    exact_mod_cast (average_rank μ (fun x => U (g x)*CFC.sqrt ρ)).trans few
  have low : ((T*mean μ X*Tᴴ).rank:ℝ) ≤ room d J := by
    exact (Nat.cast_le.mpr ((rank_mul_le_left _ _).trans
      (rank_mul_le_right _ _))).trans (cap id)
  have k := loss (s.conj ht) t dp size big ju low (cap f) dist
  rw [entropy_conj s ht] at k
  exact k

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
