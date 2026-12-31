import BabaiDiameter.LogLog.WeightedMultiplicity

/-! Peel off one commuting action at a time. The new ambient dimension is the
multiplicity of a nontrivial irreducible constituent, so the product of the
dimensions charged at all steps is bounded by the initial dimension. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Weighted
open Module Real Finset
open scoped Classical

theorem combine {a : ℝ} (an : 0 ≤ a) {d k n : ℕ}
    (dp : 0 < d) (kp : 0 < k) (le : k * d ≤ n) :
    a * log d ^ 2 + a * log k ^ 2 ≤ a * log n ^ 2 := by
  have u := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast dp)
  have v := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast kp)
  have b := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos kp dp)) (Nat.cast_le.mpr le)
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr kp.ne') (Nat.cast_ne_zero.mpr dp.ne')] at b
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ an
  linarith only [mul_nonneg u v,pow_le_pow_left₀ (add_nonneg v u) b 2]

theorem tensor {ι : Type} {H : ι → Type} [∀ i, Group (H i)] [∀ i, Finite (H i)]
    {w : ι → ℝ} {a : ℝ} (an : 0 ≤ a) (s : Finset ι)
    (cost : ∀ i ∈ s, ∀ d : ℕ, 0 < d → ∀ φ : UnitaryRep (H i) (Fin d),
      (∃ g, φ g ≠ 1) → w i ≤ a * log d ^ 2)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : ∀ i, Representation ℂ (H i) V)
    (comm : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g h v, ρ i g (ρ j h v) = ρ j h (ρ i g v))
    (free : ∀ i ∈ s, ∀ v, (∀ g, ρ i g v = v) → v = 0) :
    ∑ i ∈ s, w i ≤ a * log (finrank ℂ V) ^ 2 := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    rw [sum_empty]
    exact mul_nonneg an (sq_nonneg _)
  | @insert i s out ih =>
    have hi := mem_insert_self i s
    obtain ⟨d,φ,dp,_,kp,dim⟩ := constituent (ρ i)
    have first := cost i hi d dp φ (nontrivial_constituent (free i hi) kp)
    let W := φ.toRepresentation.IntertwiningMap (ρ i)
    have : Nontrivial W := Module.finrank_pos_iff.mp kp
    have c (j) (hj : j ∈ s) := comm j (mem_insert_of_mem hj) i hi (fun e => out (e ▸ hj))
    let τ : ∀ j, Representation ℂ (H j) W := fun j =>
      if hj : j ∈ s then post φ.toRepresentation (ρ i) (ρ j) (c j hj)
      else Representation.trivial ℂ (H j) W
    have app (j) (hj : j ∈ s) (g : H j) (f : W) (u : Fin d → ℂ) :
        τ j g f u = ρ j g (f u) := by
      unfold τ
      rw [dite_eq_left hj]
      exact post_apply (c j hj) g f u
    have commute (j) (hj : j ∈ s) (k) (hk : k ∈ s) (ne : j ≠ k) (g : H j) (h : H k) (f : W) :
        τ j g (τ k h f) = τ k h (τ j g f) := by
      apply DFunLike.ext
      intro u
      rw [app j hj,app k hk,app k hk,app j hj]
      exact comm j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) ne g h (f u)
    have fixed (j) (hj : j ∈ s) (f : W) (h : ∀ g, τ j g f = f) : f = 0 := by
      apply DFunLike.ext
      intro u
      apply free j (mem_insert_of_mem hj)
      intro g
      rw [← app j hj,h]
    have rest := ih (fun j hj => cost j (mem_insert_of_mem hj)) τ commute fixed
    rw [sum_insert out]
    exact (add_le_add first rest).trans (combine an dp kp dim)

end BabaiDiameter.LogLog.Weighted
