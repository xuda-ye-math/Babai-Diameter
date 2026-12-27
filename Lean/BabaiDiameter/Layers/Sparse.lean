import BabaiDiameter.Layers.Controlled
import BabaiDiameter.Models.Alphabet

/-! Retaining a small symmetric generating set without increasing the radius. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

open Vtlean.NonVN

theorem Controlled.sparse [Finite G] {B : BallSystem G} {r X : ℝ} {D : Subgroup G}
    (c : Controlled B r D) (hr : 0 ≤ r) (size : log (Nat.card G) ≤ X) (one : 1 ≤ X) :
    ∃ A : Finset G, A ⊆ B.sets r ∧ (A.card:ℝ) ≤ 5*X ∧ 1 ∈ A ∧
      (∀ x ∈ A, x⁻¹ ∈ A) ∧ Subgroup.closure (A : Set G) = D := by
  classical
  obtain ⟨T,eq,sub⟩ := c
  obtain ⟨T,rfl⟩ := T.toFinite.exists_finset_coe
  obtain ⟨F,hf,card,cover⟩ := sparse_cover size T
  have i := Finset.coe_subset.mp sub
  have small : ((alphabet F).card:ℝ) ≤ 1+2*(F.card:ℝ) := by exact_mod_cast alphabet_card F
  refine ⟨alphabet F,alphabet_subset (B.one hr) (fun _ => B.inv) (hf.trans i),by linarith,
    one_alphabet _,fun _ h => inv_alphabet.mpr h,?_⟩
  rw [← eq]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases mem_alphabet.mp hx with rfl | h | h
    · exact Subgroup.one_mem _
    · exact subset_closure (hf h)
    · exact inv_inv x ▸ (Subgroup.closure (T : Set G)).inv_mem (subset_closure (hf h))
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨w,hw,_,rfl⟩ := (mem_ball_iff (by linarith : 0 ≤ 4*X)).mp (cover hx)
    apply Subgroup.list_prod_mem
    intro y hy
    exact subset_closure (mem_alphabet.mpr (Or.inr (hw _ hy)))


end BabaiDiameter.Layers
