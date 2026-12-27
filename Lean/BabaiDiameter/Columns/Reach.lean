import BabaiDiameter.Columns.Growth
import BabaiDiameter.Columns.Windows

/-! Short representatives for every element of a column group. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def colGroup (χ : J → G → ℂˣ) (j : J) (T : Set G) := Subgroup.closure (column χ j T '' T)

def reached (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (χ : J → G → ℂˣ)
    (j : J) (T : Set G) (n : ℕ) :=
  column χ j T '' slice V D (n*(s*Y^56))

omit [DecidableEq J] in
theorem reached_finite (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (χ : J → G → ℂˣ)
    (j : J) (T : Set G) (n : ℕ) : (reached V s Y D χ j T n).Finite :=
  Set.Finite.image _ (show (slice V D (n*(s*Y^56))).Finite from
    (V.sets (n*(s*Y^56))).finite_toSet.subset (fun _ h => h.2))

namespace Setting
variable (h : Setting V s Y D M e π χ)
include h

theorem count_fit (j : J) : ((2*dim e j^2:ℕ):ℝ) ≤ Y^3 := by
  push_cast
  have d := (Nat.cast_le.mpr (dim_le (e:=e) j)).trans h.chart.size
  rw [pow_succ' Y 2]
  exact mul_le_mul h.chart.two (pow_le_pow_left₀ (Nat.cast_nonneg _) d 2)
    (sq_nonneg _) h.chart.Ypos.le

theorem room (p : n ≤ 2*dim e j^2) (q : x ∈ slice V D (n*(s*Y^56))) :
    Within V s Y 60 x := by
  have k := (Nat.cast_le.mpr p).trans (h.count_fit j)
  have r : (n:ℝ)*(s*Y^56) ≤ s*Y^59 :=
    (mul_le_mul_of_nonneg_right k (h.chart.nn _)).trans_eq (by ring)
  exact h.chart.mono (V.mono r q.2) (by decide)

theorem count (w : Window V s Y D T) (j : J) :
    (reached V s Y D χ j T (2*dim e j^2)).ncard ≤ 2*dim e j^2 := by
  classical
  have fin := reached_finite V s Y D χ j T (2*dim e j^2)
  rw [Set.ncard_eq_toFinset_card _ fin]
  apply count_columns h.toSystem
  intro v hv
  obtain ⟨x,r,eq⟩ := fin.mem_toFinset.mp hv
  exact ⟨x,fun a ha => h.pair r.1 (h.room (j:=j) le_rfl r) (w a ha).1 (w a ha).2
    (by decide) (by decide),eq⟩

theorem step (w : Window V s Y D T) (j : J) (k : ℕ) (t : k < 2*dim e j^2)
    (a : T → ℂˣ) (ha : a ∈ column χ j T '' T) (b : T → ℂˣ)
    (hb : b ∈ reached V s Y D χ j T k) : a*b ∈ reached V s Y D χ j T (k+1) := by
  obtain ⟨x,p,rfl⟩ := ha
  obtain ⟨y,q,rfl⟩ := hb
  obtain ⟨m,r⟩ := w x p
  have f := h.chart
  have pos := f.nn 56
  have u := h.room t.le q
  have c : x*y ∈ slice V D ((↑(k+1:ℕ):ℝ)*(s*Y^56)) :=
    ⟨D.mul_mem m q.1,V.mono (by push_cast; exact le_of_eq (by ring))
      (V.mul pos (mul_nonneg (Nat.cast_nonneg _) pos) r q.2)⟩
  refine ⟨x*y,c,?_⟩
  exact column_mul h.toSystem (fun a ha => h.pair m r (w a ha).1 (w a ha).2 (by decide) (by decide))
    (fun a ha => h.pair q.1 u (w a ha).1 (w a ha).2 (by decide) (by decide))
    (h.fixedOn c.1 (h.room t c) (by decide)) j

end Setting

end BabaiDiameter.Columns
