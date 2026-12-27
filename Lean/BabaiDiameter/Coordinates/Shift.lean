import BabaiDiameter.Coordinates.Inner

/-! Two distinct simple factors cannot obey one common coordinate shift rule. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]

variable {C : Set (∀ i, T i)} (F : T j → (∀ i, T i) → T i)

omit [Finite ι] [∀ i, Finite (T i)] in
theorem propagate (gen : Subgroup.closure C = ⊤)
    (p : ∀ v ∈ C, ∀ z w, F (v j*z) w = v i*F z w*(v i)⁻¹)
    (v : ∀ i, T i) : ∀ z w, F (v j*z) w = v i*F z w*(v i)⁻¹ := by
  have a : v ∈ Subgroup.closure C := gen.symm ▸ Subgroup.mem_top v
  induction a using Subgroup.closure_induction with
  | mem v m => exact p v m
  | one => simp
  | mul v u _ _ h k =>
    intro z w
    rw [Pi.mul_apply,Pi.mul_apply,mul_assoc,h,k]
    group
  | inv v _ h =>
    intro z w
    have e := h ((v j)⁻¹*z) w
    rw [mul_inv_cancel_left] at e
    rw [Pi.inv_apply,Pi.inv_apply]
    conv_rhs => rw [e]
    group

omit [Finite ι] [∀ i, Finite (T i)] in
theorem obstruction (gen : Subgroup.closure C = ⊤)
    (onto : Function.Surjective (F 1)) (ne : i ≠ j) (na : ¬ IsMulCommutative (T i)) :
    ∃ v ∈ C, ∃ z w, F (v j*z) w ≠ v i*F z w*(v i)⁻¹ := by
  classical
  by_contra! p
  apply na
  apply Subgroup.center_eq_top_iff.mp
  apply top_unique
  intro x _
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨w,rfl⟩ := onto y
  have q := propagate F gen p (Pi.mulSingle i x) 1 w
  rw [Pi.mulSingle_eq_of_ne (Ne.symm ne),Pi.mulSingle_eq_same,one_mul] at q
  exact (eq_mul_inv_iff_mul_eq.mp q)

end BabaiDiameter.Coordinates
