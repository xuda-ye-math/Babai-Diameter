import BabaiDiameter.Phases.Orthogonal

/-! The column packing bound over any common test domain. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}
variable {χ : J → G → ℂˣ}

def column (χ : J → G → ℂˣ) (j : J) (T : Set G) (x : G) : T → ℂˣ :=
  fun a => χ j ⁅x,a.val⁆

variable {T : Set G} (h : System V s Y L M e π χ)
include h

theorem column_bound {K : Type*} [Fintype K] (f : K → G)
    (test : ∀ k, ∀ a ∈ T, Pair V s Y L π (f k) a)
    (inj : Function.Injective (fun k => column χ j T (f k))) :
    Fintype.card K ≤ 2*dim e j^2 := by
  have : Nonempty (Fiber e j) := Fintype.card_pos_iff.mp (dim_pos h.onto j)
  apply packing (fun k => part e j (M (f k))) (fun _ => part_unit _ _ _)
  intro u v ne
  have t : ¬∀ a : T, χ j ⁅f u,a.val⁆ = χ j ⁅f v,a.val⁆ :=
    fun b => ne (inj (funext b))
  obtain ⟨a,c⟩ := not_forall.mp t
  exact h.orthogonal (test u _ a.2) (test v _ a.2) c

theorem count_columns (R : Finset (T → ℂˣ)) (j : J)
    (p : ∀ v ∈ R, ∃ x, (∀ a ∈ T, Pair V s Y L π x a) ∧ column χ j T x = v) :
    R.card ≤ 2*dim e j ^ 2 := by
  choose f r s using (fun a : R => p a.val a.property)
  rw [← Fintype.card_coe]
  apply column_bound h f r
  exact fun i k b => Subtype.ext ((s i).symm.trans (b.trans (s k)))

theorem column_mul (p : ∀ a ∈ T, Pair V s Y L π x a) (q : ∀ a ∈ T, Pair V s Y L π y a)
    (r : Fixed V s Y π 80 (x*y)) (j : J) :
    column χ j T (x*y) = column χ j T x * column χ j T y :=
  funext fun i => h.left (p _ i.2) (q _ i.2) r j

theorem column_one (j : J) (T : Set G) : column χ j T 1 = 1 := by
  ext a
  simp [column,h.identity]

end BabaiDiameter.Phases
