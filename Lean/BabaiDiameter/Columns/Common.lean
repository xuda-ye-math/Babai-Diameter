import BabaiDiameter.Columns.Restriction

/-! One window on which restriction is an isomorphism simultaneously for all blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

open Finset

structure Common (V : BallSystem G) (s Y : ℝ) (D : Subgroup G)
    (χ : J → G → ℂˣ) (T R : Set G) : Prop where
  small : Window V s Y D T
  big : Window V s Y D R
  inc : T ⊆ R
  initial : ∀ x ∈ D, Within V s Y 40 x → x ∈ T
  next : ∀ y, Within V s Y 50 y → ∀ x ∈ T, y*x*y⁻¹ ∈ R
  bridge : ∀ j, ∃ E : colGroup χ j R ≃* colGroup χ j T, ∀ v, (E v).val = restrictTo χ j inc v

namespace Setting
variable [Fintype J] (h : Setting V s Y D M e π χ)
include h

theorem total (w : Window V s Y D T) :
    ∑ j, Nat.card (colGroup χ j T) ≤ 2*(Fintype.card I)^2 := by
  apply (sum_le_sum (s:=univ) fun j _ => h.order w j).trans
  rw [← mul_sum,← dim_sum e]
  exact Nat.mul_le_mul_left _ (sum_sq_le_sq_sum_of_nonneg (fun i _ => Nat.zero_le _))

theorem common [D.Normal] : ∃ T R : Set G, Common V s Y D χ T R := by
  let W := testSet V s Y D
  let n := 2*Fintype.card I^2
  let a := fun k j => Nat.card (colGroup χ j (W k))
  have t (k : ℕ) (p : k ≤ n) : Window V s Y D (W k) := by
    apply h.tests
    have b : (k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr p
    apply b.trans
    unfold n
    push_cast
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    exact mul_le_mul (h.chart.two.trans (le_self_pow₀ h.chart.one (by decide)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.chart.size 2) (sq_nonneg _) (sq_nonneg _)
  have low : 0 < ∑ j, a 0 j := by
    have ne : Nonempty I := h.model.dimension
    have : Nonempty J := ne.map e
    apply sum_pos _ univ_nonempty
    intro j _
    have := h.finite (t 0 (Nat.zero_le n)) j
    exact Nat.card_pos
  obtain ⟨k,p,b⟩ := stationary (fun m => ∑ j, a m j) low (h.total (t n le_rfl))
  have inc : W k ⊆ W (k+1) := h.test_mono (Nat.le_succ k)
  have ge (j : J) (_ : j ∈ univ) : a k j ≤ a (k+1) j := by
    have := h.finite (t _ p) j
    exact restrict_order χ j inc
  have eq := (sum_eq_sum_iff_of_le ge).mp (le_antisymm (sum_le_sum ge) b)
  refine ⟨W k,W (k+1),t _ p.le,t _ p,inc,fun _ a b => h.initial a b k,
    fun _ r _ q => h.next r q,fun j => ?_⟩
  have := h.finite (t _ p) j
  exact restrict_equiv inc (eq j (mem_univ _)).ge

end Setting

end BabaiDiameter.Columns
