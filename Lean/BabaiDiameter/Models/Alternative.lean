import BabaiDiameter.Models.Separation
import BabaiDiameter.Models.Witnesses

/-! Exact alternative between a separating model of small degree and a
sequence that is simultaneously close to the identity on every tested range. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Real
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {V : BallSystem G} {S A : Finset G} {k X R Q : ℝ}

def ModelBelow (Ω : Finset G) (Q : ℝ) (r : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < r ∧ ∃ M : G → Matrix (Fin d) (Fin d) ℂ,
    LocalModel Ω (1 / Q^9) M ∧ Separated Ω (1/20000) M

namespace UnitaryAction
variable (U : UnitaryAction G I)

structure AdmissibleProjection (Ω : Finset G) (Q : ℝ) (r : ℕ) (E : Matrix I I ℂ) : Prop where
  projection : IsStarProjection E
  nonzero : E ≠ 0
  small : E.rank < r
  almost : ∀ x ∈ Ω, U.leak E x ≤ 1/Q^6

def HasWitnesses (Ω A : Finset G) (k X : ℝ) (r : ℕ) : Prop :=
  ∃ f g : ℕ → G,
    (∀ m < commutatorDepth k X, g m ∈ ball A (⌈2*X⌉₊ : ℝ) ∧ f (m+1) = ⁅f m,g m * f m * (g m)⁻¹⁆) ∧
    ∀ m ≤ commutatorDepth k X, f m ∈ ball A (radiusScale k X^2) ∧ f m ≠ 1 ∧
      ∀ E, U.AdmissibleProjection Ω (radiusScale k X) r E →
        U.motion E (f m) ≤ 2 / radiusScale k X

theorem separating_model {r : ℕ} {E : Matrix I I ℂ} (rp : 0 ≤ R)
    (qp : 100 ≤ Q) (good : U.AdmissibleProjection (V.sets R) Q r E)
    (sep : U.Separates (V.sets R) (1/10000) E) : ModelBelow (V.sets R) Q r := by
  have q : 0 < Q := by linarith
  have err : (1 / Q^6)^2 ≤ 1 / 20000 := by
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (20000:ℝ) ≤ 100^(6*2)) (pow_le_pow_left₀ (by norm_num) qp _))
  have fit : 4 * (1/Q^6)^2 ≤ 1 / Q^9 := by
    field_simp
    exact le_trans (by norm_num : (4:ℝ) ≤ 100^3) (pow_le_pow_left₀ (by norm_num) qp _)
  obtain ⟨M,model,separate⟩ := U.from_projection (V.one rp) (fun _ => V.inv)
    good.projection good.nonzero (err.trans_lt (by norm_num)) good.almost sep
  refine ⟨E.rank, Nat.pos_of_ne_zero (mt rank_eq_zero_iff.mp good.nonzero), good.small, M,
    model.restrict (Finset.Subset.refl _) model.one model.inv fit, ?_⟩
  intro x hx ne z hz
  exact le_trans (by linarith only [err]) (separate x hx ne z hz)

theorem model_or_witnesses [Finite G] [IsSimpleGroup G] (aux : Auxiliary V S R X A)
    (reg : Regime k X) (na : ¬ IsMulCommutative G) (size : log (Nat.card G) ≤ X)
    (rp : 0 ≤ R) (r : ℕ) :
    ModelBelow (V.sets R) (radiusScale k X) r ∨ U.HasWitnesses (V.sets R) A k X r := by
  classical
  let P := U.AdmissibleProjection (V.sets R) (radiusScale k X) r
  by_cases yes : ∃ E : Subtype P, U.Separates (V.sets R) (1/10000) E.val
  · obtain ⟨E,sep⟩ := yes
    exact .inl (U.separating_model rp (by linarith [reg.scale_large]) E.property sep)
  have failure (i : Subtype P) : ∃ x ∈ V.sets R, x ≠ 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖i.val * U.shift x z * i.val‖ ≤ 1/10000 := by
    have bad : ¬ U.Separates (V.sets R) (1/10000) i.val := fun a => yes ⟨i,a⟩
    unfold Separates at bad
    push Not at bad
    exact bad
  have idem (i : Subtype P) : i.val * i.val = i.val := i.property.projection.isIdempotentElem
  have contractive (i : Subtype P) : ‖i.val‖ ≤ 1 := by
    rw [← opNorm_eq_norm]
    exact i.property.projection.opNorm_le_one
  obtain ⟨f,g,recurrence,near⟩ := aux.common_witnesses reg na size idem contractive
    (fun i => i.property.almost) failure
  right
  refine ⟨f,g,recurrence,?_⟩
  intro m hm
  obtain ⟨word,nz,mv⟩ := near m hm
  exact ⟨word,nz,fun E hE => mv ⟨E,hE⟩⟩

end UnitaryAction
end BabaiDiameter
