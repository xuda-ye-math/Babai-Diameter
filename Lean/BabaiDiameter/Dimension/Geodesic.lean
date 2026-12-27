import BabaiDiameter.Models.Window

/-! A word ball grows strictly until it covers the group. -/
set_option autoImplicit false
namespace BabaiDiameter
open Vtlean.NonVN Real Finset
variable {G : Type*} [Group G] [Fintype G] [Nontrivial G] {S : Finset G} {R : ℝ}

theorem Admissible.growth_before_diameter (h : Admissible S) (rp : 0 ≤ R)
    (long : R < ((SimpleGraph.mulCayley (S : Set G)).diam:ℝ)) :
    ball S R ⊂ ball S (R+1) := by
  refine ⟨ball_mono (by linarith),?_⟩
  intro sub
  apply long.not_ge
  apply (Vtlean.FiniteSimple.diam_le_iff h.generates rp).mpr
  intro x
  have all := (diam_le_iff_words h.generates
    (Nat.cast_nonneg (α:=ℝ) (SimpleGraph.mulCayley (S : Set G)).diam)).mp le_rfl
  obtain ⟨w,mem,-,rfl⟩ := all x
  induction w with
  | nil => exact one_ball _ _
  | cons a w ih =>
    have ha : a ∈ S := by
      rcases mem a List.mem_cons_self with ha | ha
      · exact ha
      · exact inv_inv a ▸ h.inv _ ha
    rw [List.prod_cons]
    apply sub
    rw [add_comm]
    exact mem_ball_mul zero_le_one rp (subset_ball le_rfl ha)
      (ih (fun b hb => mem b (List.mem_cons_of_mem _ hb)))

theorem Admissible.card_before_diameter (h : Admissible S) (rp : 0 ≤ R)
    (long : R < ((SimpleGraph.mulCayley (S : Set G)).diam:ℝ)) :
    R < ((ball S R).card:ℝ) := by
  have step (n : ℕ) (le : (n:ℝ) ≤ R) : n < (ball S n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩
    | succ n ih =>
      rw [Nat.cast_succ] at le ⊢
      have nl : (n:ℝ) ≤ R := by linarith
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih nl))
        (card_lt_card (h.growth_before_diameter (Nat.cast_nonneg n) (nl.trans_lt long)))
  have le := Nat.floor_le rp
  apply lt_of_lt_of_le (Nat.lt_floor_add_one R)
  exact_mod_cast (Nat.succ_le_of_lt (step _ le)).trans (card_le_card (ball_mono le))

namespace Critical
variable {k X : ℝ} {v : G → ℝ} (h : Critical k X S v)
include h

theorem short_volume :
    k*log X ≤ log ((dispBall v (radiusScale k X)).card:ℝ) := by
  have qp := h.radius_exceeds
  have hd : radiusScale k X < ((SimpleGraph.mulCayley (S : Set G)).diam:ℝ) :=
    (lt_log_iff_exp_lt (Nat.cast_pos.mpr
      (Vtlean.FiniteSimple.diam_pos h.optimal.1.generates))).mp h.large
  have len := h.optimal.1.card_before_diameter (zero_lt_one.trans qp).le hd
  have sub : ball S (radiusScale k X) ⊆ dispBall v (radiusScale k X) := by
    simpa only [mul_one] using word_subset_disp zero_le_one
      (zero_lt_one.trans qp).le h.first.le
  exact ((le_log_iff_exp_le (Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨1,sub (one_ball _ _)⟩))).mpr
    (len.le.trans (Nat.cast_le.mpr (card_le_card sub))))

end Critical
end BabaiDiameter
