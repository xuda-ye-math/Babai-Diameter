import BabaiDiameter.Blocks.Chain

/-! Relations with nonempty rows and columns induce permutations of connected components. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}

open Relation
variable {r T : I → I → Prop} {e : I → J}

omit [Fintype I] [DecidableEq I] in
theorem induced [Finite J] (onto : Function.Surjective e)
    (eq : ∀ i j, e i = e j ↔ EqvGen r i j) (refl : ∀ i, r i i)
    (row : ∀ i, ∃ j, T i j) (col : ∀ j, ∃ i, T i j)
    (next : ∀ i j u v, T i u → T j v → r u v → r i j) :
    ∃ σ : Equiv.Perm J, ∀ i j, T i j → e i = σ (e j) := by
  choose f h using col
  have follow (u v : I) (same : e u = e v) : e (f u) = e (f v) := by
    apply extend (f:=fun x => e (f x)) _ ((eq _ _).mp same)
    intro x y p
    exact (eq _ _).mpr (.rel _ _ (next _ _ _ _ (h x) (h y) p))
  choose s hs using onto
  let g := fun a => e (f (s a))
  have apply_g (i j : I) (p : T i j) : e i = g (e j) :=
    ((eq _ _).mpr (.rel _ _ (next _ _ _ _ p (h j) (refl _)))).trans
      (follow _ _ (hs _).symm)
  have surj : Function.Surjective g := by
    intro y
    let i := s y
    obtain ⟨j,t⟩ := row i
    exact ⟨e j,(apply_g _ _ t).symm.trans (hs _)⟩
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp surj),apply_g⟩

end BabaiDiameter.Blocks
