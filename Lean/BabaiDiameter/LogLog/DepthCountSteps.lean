import BabaiDiameter.LogLog.DepthCountRecord

/-! Eliminate one assignment from the schedule. Each leaf carries a
budget for the assignments still to come. The realization property is
inherited after restricting the population to permutations fixing the
chosen point. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Finset

namespace Eliminate

variable {α J : Type} [DecidableEq J] {r i t d n : ℕ}
  {σ : α → Equiv.Perm J} {E : Finset α}

variable {P : Type}

def load (q : P → Bits r) (S : Finset P) (t : ℕ) (v : Bits r) :=
  (S.filter fun j => distance (q j) v < t).card

theorem pay [DecidableEq P] {q : P → Bits r} {S : Finset P} {j : P} (hj : j ∉ S)
    {v : Bits r} {a b m : ℕ}
    (avail : a + load q (insert j S) t v ≤ m)
    (inc : b ≤ a + if distance (q j) v < t then 1 else 0) :
    b + load q S t v ≤ m := by
  unfold load at avail ⊢
  rw [filter_insert] at avail
  split at avail
  · rename_i hit
    rw [ite_eq_left hit] at inc
    rw [card_insert_of_notMem (fun h => hj (mem_filter.mp h).1)] at avail
    omega
  rename_i skip
  rw [ite_eq_right skip] at inc
  omega

theorem steps [DecidableEq P] [Fintype J]
    (σ : α → Equiv.Perm J) (E : Finset α) (w : J → ℝ)
    (nn : ∀ y, 0 ≤ w y) (mass : ∑ y, w y = 1) (g : Leaf r i → Equiv.Perm J)
    {ζ : ℝ} (tiny : ∀ q : Bits r, ((region i t q).card:ℝ)*ζ ≤ 1/20)
    (ext : ∀ l, ∀ u v : List (J × J), u.length ≤ d → v.length ≤ d →
      (cell σ E u).Nonempty → (cell σ E v).Nonempty →
      (∑ y, if Match σ E u v ((g l)⁻¹ y) then 0 else w y) ≤ ζ)
    (q : P → Bits r) (S : Finset P) (a b : Records r i J) (Z : Finset (Equiv.Perm J))
    (avail : ∀ l, (a l).length + load q S t l.1 ≤ d ∧ (b l).length + load q S t l.1 ≤ d)
    (live : ∀ l, (cell σ E (a l)).Nonempty ∧ (cell σ E (b l)).Nonempty)
    (move : ∀ z ∈ Z, 1/10 ≤ ∑ y, if z y = y then 0 else w y)
    (realize : Realizes σ E g t a b Z) :
    (S.card:ℝ)/20 ≤ log (Z.card:ℝ) := by
  induction S using Finset.induction_on generalizing a b Z with
  | empty =>
    rw [card_empty,Nat.cast_zero,zero_div]
    exact log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr (realize.nonempty live)))
  | @insert j S hj ih =>
    have cost (l : Leaf r i) (_ : l ∈ region i t (q j)) :=
      ext l (a l) (b l) (Nat.le_of_add_right_le (avail l).1)
        (Nat.le_of_add_right_le (avail l).2) (live l).1 (live l).2
    obtain ⟨h,ok,shrink⟩ := point w nn mass (region i t (q j))
      (fun l y => Match σ E (a l) (b l) ((g l)⁻¹ y)) (tiny (q j)) cost Z
      (realize.nonempty live) move
    choose a' b' incA incB neA neB subA subB agree using fun l =>
      extend (live l).1 (live l).2 ((g l)⁻¹ h) (distance (q j) l.1 < t)
        (fun hl => ok l (mem_region.mpr hl))
    have next := realize.restrict subA subB (q j) h agree
    have left (l) := And.intro (neA l) (neB l)
    have budget := ih a' b' (retain Z h)
      (fun l => ⟨pay hj (avail l).1 (incA l),pay hj (avail l).2 (incB l)⟩)
      left (fun z hz => move _ (mem_filter.mp hz).1) next
    have one := charge (Nat.cast_pos.mpr (card_pos.mpr (next.nonempty left))) shrink
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    linarith only [budget,one]

end Eliminate
end BabaiDiameter.LogLog.Depth
