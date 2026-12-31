import BabaiDiameter.LogLog.PackingBlocksShift

/-! A scale at which few blocks change. New points and lost first vertices
witness all enlargements and mergers. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Light
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] {s : Space I} {k d M : ℝ} {a b : Scale} {i j : I}
variable [DecidableEq I]

def Space.potential (s : Space I) (a : Scale) : ℝ :=
  ((s.core a).card:ℝ) + (s.later a).card

theorem Space.gain (s : Space I) (u : Relax a b) :
    ((s.changes a b).card : ℝ) ≤ s.potential b - s.potential a := by
  have c := s.core_mono u
  have n := s.later_mono u
  unfold Space.changes Space.potential
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add,card_sdiff_of_subset c,card_sdiff_of_subset n,
    Nat.cast_sub (card_le_card c),Nat.cast_sub (card_le_card n)]
  exact le_of_eq (by ring)

private theorem average (f : ℕ → ℝ) (cost : ℝ) {N : ℕ} (hn : 0 < N)
    (lo : 0 ≤ f 0) (hi : f N ≤ N*cost) : ∃ i < N, f (i+1)-f i ≤ cost := by
  by_contra! strict
  have aux (m : ℕ) (hm : m ≤ N) : m*cost ≤ f m := by
    induction m with
    | zero => simpa using lo
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [strict m hm,ih (Nat.le_of_succ_le hm)]
  obtain _ | m := N
  · exact Nat.lt_irrefl _ hn
  rw [Nat.cast_succ,add_mul,one_mul] at hi
  linarith only [aux m (Nat.le_succ _),strict m (Nat.lt_succ_self m),hi]

structure Cut (s : Space I) (k d M : ℝ) (a b : Scale) : Prop where
  bounds : Bounds s k d M
  shift : Shift a b k d M
  count : ((s.changes a b).card:ℝ) ≤ 2*d/M^5

theorem Bounds.choose (h : Bounds s k d M) : ∃ a b : Scale, Cut s k d M a b := by
  let N := ⌈M^5⌉₊
  have mp := h.Mpos
  have dp := h.dpos
  let f := fun i => s.potential (stages k d M i)
  have f0 : 0 ≤ f 0 := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have fN : f N ≤ N*(2*d/M^5) := by
    calc
      _ ≤ d + d := add_le_add ((Nat.cast_le.mpr (card_le_univ _)).trans h.size)
        ((Nat.cast_le.mpr (card_le_univ _)).trans h.size)
      _ = M^5*(2*d/M^5) := by rw [mul_div_cancel₀ _ (pow_ne_zero 5 mp.ne'),two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have np : 0 < N := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨i,hi,sm⟩ := average f (2*d/M^5) np f0 fN
  have u := h.shift hi
  exact ⟨_,_,h,u,(s.gain u.toRelax).trans sm⟩

end BabaiDiameter.LogLog.Packing.Light
