import BabaiDiameter.Diagonal.Gap

/-! Control of the diameter of a connected component of a finite graph. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}

open Relation

variable {r : I → I → Prop} {i j : I}

omit [Fintype I] [DecidableEq I] in
theorem extend {f : I → J} (p : ∀ x y, r x y → f x = f y)
    (e : EqvGen r i j) : f i = f j := by
  induction e with
  | rel x y h => exact p x y h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

omit [DecidableEq I] in
theorem diameter {τ : ℝ} {d : I → ℂ} (nn : 0 ≤ τ)
    (p : ∀ x y, r x y → ‖d x - d y‖ ≤ τ)
    (e : EqvGen r i j) : ‖d i - d j‖ ≤ (Fintype.card I:ℝ)*τ := by
  by_contra! far
  obtain ⟨f,h,k,b⟩ := gap d nn far
  apply k
  suffices f i = f j from this ▸ h
  apply extend (r:=r) _ e
  intro x y rxy
  have t := p x y rxy
  apply propext
  constructor
  · exact fun u => by_contra fun v => (b _ _ u v).not_ge t
  · rw [norm_sub_rev] at t
    exact fun u => by_contra fun v => (b _ _ u v).not_ge t

end BabaiDiameter.Blocks
