import BabaiDiameter.Columns.Setting

/-! Nested test windows with uniform space for conjugating by every short stabilizer element. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def Window (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (T : Set G) : Prop :=
  ∀ a ∈ T, a ∈ D ∧ Within V s Y 56 a

def slice (V : BallSystem G) (D : Subgroup G) (r : ℝ) : Set G :=
  {a | a ∈ D ∧ a ∈ V.sets r}

def testSet (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (k : ℕ) : Set G :=
  slice V D (s*Y^40 + (k:ℝ)*(s*Y^51))

theorem slice_mono {u v : ℝ} (p : u ≤ v) : slice V D u ⊆ slice V D v :=
  fun _ a => ⟨a.1,V.mono p a.2⟩

namespace Setting
variable (h : Setting V s Y D M e π χ)
include h

theorem test_mono : Monotone (testSet V s Y D) := fun _ _ le =>
  slice_mono (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (h.chart.nn _)) _)

theorem tests (p : (n:ℝ) ≤ Y^4) : Window V s Y D (testSet V s Y D n) := by
  have hi := mul_le_mul_of_nonneg_right p (h.chart.nn 51)
  have t : s*Y^40+n*(s*Y^51) ≤ s*Y^56 := by
    linarith only [hi,h.chart.cost (by decide : 40 < 56),h.chart.cost (by decide : 55 < 56),
      h.chart.nn 56]
  exact fun _ u => ⟨u.1,V.mono t u.2⟩

theorem initial (p : x ∈ D) (q : Within V s Y 40 x) (k : ℕ) :
    x ∈ testSet V s Y D k :=
  ⟨p,V.mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.chart.nn 51))) q⟩

theorem next [D.Normal] (p : Within V s Y 50 y) (q : x ∈ testSet V s Y D k) :
    y*x*y⁻¹ ∈ testSet V s Y D (k+1) := by
  have f := h.chart
  have r := add_nonneg (f.nn 40) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (f.nn 51))
  refine ⟨Subgroup.Normal.conj_mem _ q.1 _,V.mono ?_
    (V.conjugate (f.nn 50) r p q.2)⟩
  rw [Nat.cast_succ]
  linarith only [f.cost (by decide : 50 < 51),f.nn 50]

end Setting

end BabaiDiameter.Columns
