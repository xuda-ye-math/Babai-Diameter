import BabaiDiameter.Energy.Selection

/-! Consequences of the two nonnegative losses, uniformly over minimizers. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN

theorem log_saving {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : log a - log b ≤ ε) :
    a ≤ exp ε * b ∧ a - b ≤ ε * a := by
  constructor
  · rw [← div_le_iff₀ hb, ← log_le_iff_le_exp (by positivity), log_div ha.ne' hb.ne']
    exact hl
  · have h := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at h
    have le : 1 - ε ≤ b / a := by linarith only [hl,h]
    linarith only [(le_div_iff₀ ha).mp le]

namespace FailedWindow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  (h : FailedWindow k X S v R A r)

structure Selected (i j m : ℕ) : Prop where
  depth : i < commutatorDepth k X
  cap : j < gridSize X
  weight_index : m < halvings k X
  loss : gridLoss h.pairLog i j m ≤ selectionError k

noncomputable def cost (i j m : ℕ) (z : G → ℝ) :=
  energy v h.reference (h.witness (i+1)) (gridCap X j) z +
    weight m * energy v h.reference (h.witness i) (gridCap X j) z

variable [IsSimpleGroup G]

theorem selection : ∃ i j m, h.Selected i j m := by
  obtain ⟨i,hi,j,hj,m,hm,hl⟩ := h.select
  exact ⟨i,j,m,hi,hj,hm,hl⟩

namespace Selected
variable {h} (s : h.Selected i j m)
include s

theorem compare :
    h.pair i (j+1) m ≤ exp (selectionError k) * h.pair i j m ∧
    h.pair i (j+1) m - h.pair i (j+1) (m+1) ≤ selectionError k * h.pair i (j+1) m := by
  have hj := s.cap
  have p := h.pair_pos (m:=m) s.depth (show j ≤ gridSize X + 1 by omega)
  have q := h.pair_pos (m:=m) s.depth (show j+1 ≤ gridSize X + 1 by omega)
  have w := h.pair_pos (m:=m+1) s.depth (show j+1 ≤ gridSize X + 1 by omega)
  have le := s.loss
  unfold gridLoss pairLog at le
  exact ⟨(log_saving q p (le_trans (le_add_of_nonneg_right
    (sub_nonneg.mpr (log_le_log w (h.pair_decreasing (by omega))))) le)).1,
    (log_saving q w (le_trans (le_add_of_nonneg_left
    (sub_nonneg.mpr (log_le_log p (h.pair_increasing hj.le)))) le)).2⟩

omit [IsSimpleGroup G] in
theorem minimum :
    ∃ z ∈ centers v (gridCenter X (j+1)), h.cost i (j+1) m z = h.pair i (j+1) m := by
  obtain ⟨bl,_,cp,_⟩ := h.critical.regime.usable_grid (Nat.succ_le_succ s.cap.le)
  exact (energy_saddle _ _ _ _ ((sq_nonneg _).trans bl) cp (weight_pos m).le).1

theorem negligible {z : G → ℝ} (hz : z ∈ centers v (gridCenter X (j+1)))
    (he : h.cost i (j+1) m z = h.pair i (j+1) m) :
    weight m * energy v h.reference (h.witness i) (gridCap X (j+1)) z ≤
      2 * selectionError k * h.pair i (j+1) m := by
  obtain ⟨bl,_,cp,_⟩ := h.critical.regime.usable_grid (Nat.succ_le_succ s.cap.le)
  have gain := s.compare.2
  unfold pair at gain
  rw [weight_succ] at gain
  rw [mul_assoc]
  exact (weight_saving ((sq_nonneg _).trans bl) cp (weight_pos m).le hz he).trans
    (mul_le_mul_of_nonneg_left gain (by norm_num))

omit [IsSimpleGroup G] in
theorem uniform :
    ∃ ν ρ : Law G, Dominated ν h.reference (exp (gridCap X j)) ∧
      Dominated ρ h.reference (exp (gridCap X j)) ∧
      ∀ z ∈ centers v (gridCenter X j), h.pair i j m ≤
        ν.ex (quadratic v (h.witness (i+1)) z) + weight m * ρ.ex (quadratic v (h.witness i) z) := by
  obtain ⟨bl,_,cp,_⟩ := h.critical.regime.usable_grid (s.cap.le.trans (Nat.le_succ _))
  exact (energy_saddle _ _ _ _ ((sq_nonneg _).trans bl) cp (weight_pos m).le).2.2

end Selected
end FailedWindow
end BabaiDiameter
