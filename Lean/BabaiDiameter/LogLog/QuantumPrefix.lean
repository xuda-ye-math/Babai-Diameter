import BabaiDiameter.LogLog.QuantumPrefixDistance
import BabaiDiameter.LogLog.QuantumSuffix
import BabaiDiameter.LogLog.QuantumIncrements

/-! Prefix entropy bound. A square factor of the Choi matrix provides
a purification with exactly d² auxiliary coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : κ → Matrix ι ι ℂ} {τ ν : Law (Matrix ι ι ℂ)}
  (μ : Law κ) (unif : ∀ a, μ.mass a = (Fintype.card κ:ℝ)⁻¹)
  (unit : ∀ a, X a ∈ unitaryGroup ι ℂ)
  (suppτ : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ)
  (suppν : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)

include unit unif in
theorem omega_entropy [Fintype F] [DecidableEq F] (M : Matrix (ι × ι) F ℂ) :
    entropy (omegaState X (M * Mᴴ)) =
      entropy (avg μ (fun a =>
        ((1:Matrix F F ℂ) ⊗ₖ (X a)ᴴᵀ) * (reshuffle M * (reshuffle M)ᴴ) *
          ((1:Matrix F F ℂ) ⊗ₖ (X a)ᴴᵀ)ᴴ)) := by
  rw [omega_factor,reshuffle_entropy,reshuffle_coherent,avg]
  simp only [unif,fun a => reshuffle_sharp M (unit a)]

variable [Nonempty ι]

include unit unif suppτ suppν in
theorem «prefix» [Nonempty κ] {δ : ℝ}
    (close : ∀ U ∈ ν.support, ∀ V ∈ τ.support, 2 * (U * V - V * U).opNorm ≤ δ)
    (d : 0 < δ ∧ δ ≤ 1) :
    0 ≤ entropy (omegaState X (choi τ)) - log (Fintype.card ι) ∧
    entropy (omegaState X (choi τ)) - log (Fintype.card ι) ≤
      entropy (choi (push X μ ν)) - entropy (choi ν) +
        2 * (Fintype.card ι:ℝ)^3 * δ * log (exp 1 / δ) := by
  obtain ⟨M,em⟩ := factor_exists (choi_state suppτ).1
  let Θ := reshuffle M * (reshuffle M)ᴴ
  have hΘ : State Θ := reshuffle_state (by rw [← em]; exact choi_state suppτ)
  have hm : rightMarginal Θ = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) := by
    rw [show Θ = _ from rfl,reshuffle_right,← em,choi_rightMarginal suppτ]
  have marg (i j : ι) :
      ∑ a, Θ (a,i) (a,j) = ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j :=
    congrArg (fun A => A i j) hm
  have near : ∀ U ∈ (ν.map fun V => Vᴴᵀ).support,
      (((1:Matrix (ι × ι) (ι × ι) ℂ) ⊗ₖ U) * Θ *
        ((1:Matrix (ι × ι) (ι × ι) ℂ) ⊗ₖ U)ᴴ - Θ).traceNorm ≤ δ := by
    intro U hu
    obtain ⟨V,hv,rfl⟩ := Law.mem_support_map.mp hu
    exact prefix_distance (suppν V hv) suppτ (close V hv) d.1.le M em
  have xu (a : κ) : (X a)ᴴᵀ ∈ unitaryGroup ι ℂ :=
    transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem (unit a))
  have h := suffix μ xu (bar_support suppν) hΘ marg near d
  have eq : push (fun a => (X a)ᴴᵀ) μ (ν.map fun V => Vᴴᵀ) =
      (push X μ ν).map fun V => Vᴴᵀ :=
    Law.ext' fun φ => by simp only [push,Law.ex_bind,Law.ex_map,conjTranspose_mul,transpose_mul]
  have he : entropy Θ = log (Fintype.card ι) := by
    rw [show Θ = _ from rfl,← reshuffle_entropy,← em,choi_leftMarginal suppτ,flat_entropy]
  rw [eq,entropy_bar (push_unitary μ unit suppν),entropy_bar suppν,he,
    Fintype.card_prod,Nat.cast_mul] at h
  have card : 2 * ((Fintype.card ι:ℝ) * Fintype.card ι) * Fintype.card ι =
      2 * (Fintype.card ι:ℝ)^3 := by ring
  rw [card] at h
  rw [em,omega_entropy μ unif unit]
  exact h

end BabaiDiameter.LogLog.Quantum
