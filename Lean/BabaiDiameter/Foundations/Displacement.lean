import BabaiDiameter.Basic
import Shared.LinearAlgebra.VectorNorm

set_option autoImplicit false

/-! Counting measure, the left regular representation and the diameter comparison. -/

namespace BabaiDiameter
open Matrix Finset Real Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G]

noncomputable def displacement (f : G → ℝ) (g : G) : ℝ :=
  l2Norm (fun x => f (g⁻¹ * x) - f x)

theorem displacement_inv (f : G → ℝ) (g : G) :
    displacement f g⁻¹ = displacement f g := by
  unfold displacement
  rw [← l2Norm_comp_equiv (fun x => f ((g⁻¹)⁻¹ * x) - f x) (Equiv.mulLeft g⁻¹)]
  simp only [Function.comp_def, show ∀ x, Equiv.mulLeft g⁻¹ x = g⁻¹ * x from fun _ => rfl, inv_inv, mul_inv_cancel_left]
  exact l2Norm_sub_comm f (fun x => f (g⁻¹ * x))

theorem displacement_mul (f : G → ℝ) (g h : G) :
    displacement f (g * h) ≤ displacement f g + displacement f h := by
  let v := fun x => f (h⁻¹ * x) - f x
  let w := fun x => f (g⁻¹ * x) - f x
  have eq : (fun x => f ((g * h)⁻¹ * x) - f x) = w + v ∘ Equiv.mulLeft g⁻¹ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, show ∀ x, Equiv.mulLeft g⁻¹ x = g⁻¹ * x from fun _ => rfl, v, w, _root_.mul_inv_rev, _root_.mul_assoc]
    ring
  unfold displacement
  rw [eq]
  exact (l2Norm_add_le _ _).trans_eq (congrArg (l2Norm w + ·) (l2Norm_comp_equiv v _))

theorem displacement_word {S : Set G} {f : G → ℝ} {r : ℝ}
    (step : ∀ s ∈ S, displacement f s ≤ r) (w : List G) (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) :
    displacement f w.prod ≤ (w.length : ℝ) * r := by
  induction w with
  | nil => simp [displacement, l2Norm_def]
  | cons s w ih =>
    rw [List.forall_mem_cons] at hw
    have hs : displacement f s ≤ r := by
      rcases hw.1 with h|h
      · exact step _ h
      simpa only [displacement_inv] using step _ h
    rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (displacement_mul f _ _).trans (add_le_add hs (ih hw.2))

open Vtlean.FiniteSimple

variable [Nontrivial G] {S : Finset G}

omit [Fintype G] [Nontrivial G] in
structure Admissible (A : Finset G) : Prop where
  unit : 1 ∈ A
  inv : ∀ a ∈ A, a⁻¹ ∈ A
  generates : Subgroup.closure (A : Set G) = ⊤

omit [Fintype G] in
theorem Admissible.positive (h : Admissible S) : 0 < log (S.card : ℝ) := by
  have some : ∃ x ∈ S, x ≠ 1 := by
    by_contra! only
    have le : Subgroup.closure (S : Set G) ≤ ⊥ :=
      (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_bot.mpr (only x hx)
    exact top_ne_bot (top_unique (h.generates ▸ le : (⊤ : Subgroup G) ≤ ⊥)).symm
  obtain ⟨x, hx, ne⟩ := some
  exact log_pos (by exact_mod_cast (Finset.one_lt_card.mpr ⟨x, hx, 1, h.unit, ne⟩))

noncomputable def dispBall (v : G → ℝ) (s : ℝ) : Finset G := by
  classical exact univ.filter fun g => displacement v g ≤ s

omit [Nontrivial G] in
theorem mem_dispBall {v : G → ℝ} {s : ℝ} {g : G} : g ∈ dispBall v s ↔ displacement v g ≤ s := by
  classical simp [dispBall]

omit [Nontrivial G] in
theorem displacement_smul (v : G → ℝ) (a : ℝ) (g : G) :
    displacement (a • v) g = |a| * displacement v g := by
  unfold displacement
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
  exact l2Norm_real_smul a (fun x => v (g⁻¹*x) - v x)

end BabaiDiameter
