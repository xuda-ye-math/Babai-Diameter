import BabaiDiameter.TestingRows.Compress
import BabaiDiameter.TestingRows.Realize

/-! One list distinguishes all possible columns on all blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

structure Samples (V : BallSystem G) (s Y : ℝ) (D : Subgroup G)
    (π : G → Equiv.Perm J) (χ : J → G → ℂˣ) (T : Set G)
    (b : Fin (depth Y) → G) : Prop where
  short : ∀ a, b a ∈ D ∧ Within V s Y 65 (b a)
  admissible : ∀ x, Row V s Y D π T x → ∀ a, Pair V s Y (axis D) π x (b a)
  determines : ∀ x, Row V s Y D π T x → ∀ y, Row V s Y D π T y →
    ∀ j, (∀ a, χ j ⁅x,b a⁆ = χ j ⁅y,b a⁆) → column χ j T x = column χ j T y

theorem samples [Finite G] [Fintype J] (w : Common V s Y D χ T R)
    (h : Setting V s Y D M e π χ) : ∃ b, Samples V s Y D π χ T b := by
  classical
  have : Nonempty T := ⟨1,one w h⟩
  obtain ⟨Z,small,all⟩ := pool h T
  have sz := size h small
  obtain ⟨f,t,sep⟩ := compress Z h.large sz
  choose b mem short good using fun a => realize w h f sz (t a)
  refine ⟨b,fun a => ⟨mem a,V.mono (fit h.chart sz (t a) 56) (short a)⟩,
    fun x p a => (good a x p).1,fun x p y q j eq => ?_⟩
  apply sep j _ (all x p j) _ (all y q j)
  intro a
  rw [← (good a x p).2,← (good a y q).2,eq]

end BabaiDiameter.TestingRows
