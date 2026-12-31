import BabaiDiameter.LogLog.BridgeTable
import BabaiDiameter.LogLog.Motion
import BabaiDiameter.LogLog.QuantumInvariant

/-! Realize a permutation action as an orthogonal action with the same displacement. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open Matrix
namespace Coordinates
variable {G I : Type} [Group G] [Fintype I] {d : ℕ}

def vector (I : Type) [Fintype I] : (I → ℝ) ≃ E (Fintype.card I) :=
  ((Fintype.equivFin I).arrowCongr (Equiv.refl ℝ)).trans (WithLp.equiv 2 _).symm

theorem dist (x y : I → ℝ) : ‖vector I x-vector I y‖ = l2Norm (x-y) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (l2Norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,l2Norm_sq_real]
  simp only [Real.norm_eq_abs,sq_abs]
  exact ((Fintype.equivFin I).symm.sum_comp (fun i => ((x-y) i)^2))

def permute (p : Equiv.Perm (Fin d)) : E d ≃ₗᵢ[ℝ] E d where
  toFun x := WithLp.toLp 2 (fun i => x (p.symm i))
  invFun x := WithLp.toLp 2 (fun i => x (p i))
  left_inv x := by ext i; exact congrArg x.ofLp (p.symm_apply_apply i)
  right_inv x := by ext i; exact congrArg x.ofLp (p.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact p.symm.sum_comp fun i => ‖x i‖^2

theorem permute_apply (p : Equiv.Perm I) (x : I → ℝ) :
    permute ((Fintype.equivFin I).permCongr p) (vector I x) = vector I (x ∘ (p⁻¹ : Equiv.Perm I)) := by
  let e := Fintype.equivFin I
  ext i
  change x (e.symm (e (p.symm (e.symm i)))) = x (p.symm (e.symm i))
  rw [Equiv.symm_apply_apply]

def action (p : G →* Equiv.Perm I) :
    G →* (E (Fintype.card I) ≃ₗᵢ[ℝ] E (Fintype.card I)) where
  toFun g := permute ((Fintype.equivFin I).permCongr (p g))
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (vector I).surjective x
    rw [permute_apply,map_one,inv_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (vector I).surjective x
    change _ = permute _ (permute _ (vector I v))
    rw [permute_apply,permute_apply,permute_apply,map_mul,_root_.mul_inv_rev]
    rfl

end Coordinates

theorem real_action {G I : Type} [Group G] [Fintype I] (p : G →* Equiv.Perm I) :
    ∃ (U : G →* (E (Fintype.card I) ≃ₗᵢ[ℝ] E (Fintype.card I)))
      (v : (I → ℝ) ≃ E (Fintype.card I)),
      (∀ x y, ‖v x-v y‖ = l2Norm (x-y)) ∧
      ∀ g x, ‖U g (v x) - v x‖ = motion (p g) x := by
  refine ⟨Coordinates.action p,Coordinates.vector I,Coordinates.dist,?_⟩
  intro g x
  change ‖Coordinates.permute _ _ - _‖ = _
  rw [Coordinates.permute_apply,Coordinates.dist]
  exact motion.inv (p g) x

end BabaiDiameter.LogLog.Bridge
