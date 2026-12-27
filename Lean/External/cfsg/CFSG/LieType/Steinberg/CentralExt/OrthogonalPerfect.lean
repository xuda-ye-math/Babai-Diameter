module

public import CFSG.ClassicalGroups.Orthogonal.Simple

public section

namespace CFSG.LieType.Steinberg

open CFSG.Assembly.LowTwoRank
open scoped Matrix

section Omega

variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type} [Field K] {Q₀ : (σ → K) → K}

theorem preserves_of_mem_statedOmega {A : GL σ K} (hA : A ∈ StatedOmega Q₀) (v : σ → K) :
    Q₀ ((A : Matrix σ σ K) *ᵥ v) = Q₀ v := by
  set H := Subgroup.closure {A : GL σ K | ∀ v, Q₀ ((A : Matrix σ σ K) *ᵥ v) = Q₀ v}
  have hle : StatedOmega Q₀ ≤ H := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  have key : ∀ B ∈ H, ∀ v, Q₀ ((B : Matrix σ σ K) *ᵥ v) = Q₀ v := by
    intro B hB
    induction hB using Subgroup.closure_induction with
    | mem B hB => exact hB
    | one => simp
    | mul B C _ _ hB hC =>
      intro v
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hB, hC]
    | inv B _ hB =>
      intro v
      have h := hB ((B⁻¹ : GL σ K) *ᵥ v)
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec, eq_comm] at h
  exact key A (hle hA) v

theorem sq_eq_one_of_scalar_mem_statedOmega {Q : QuadraticForm K (σ → K)} (hQ₀ : ⇑Q = Q₀)
    (hv : ∃ v, Q v ≠ 0) {c : Kˣ} (hc : Matrix.GeneralLinearGroup.scalar σ c ∈ StatedOmega Q₀) :
    (c : K) ^ 2 = 1 := by
  obtain ⟨v, hv⟩ := hv
  have h := preserves_of_mem_statedOmega hc v
  have hmul : ((Matrix.GeneralLinearGroup.scalar σ c : GL σ K) : Matrix σ σ K) *ᵥ v =
      (c : K) • v := by
    ext i
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul]
  rw [hmul, ← hQ₀, QuadraticMap.map_smul, smul_eq_mul] at h
  have h' : ((c : K) * c - 1) * Q v = 0 := by linear_combination h
  rw [pow_two]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hv)

end Omega

end CFSG.LieType.Steinberg
