import BabaiDiameter.LogLog.WindowRun

/-! Simultaneous selection on the actual witness sequence, before choosing
any minimizing center. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement

namespace Run
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
  (h : Run k X S v R A r)

noncomputable def reference : Law G := referenceLaw h.reg h.adm

noncomputable def single (i j : ℕ) : ℝ :=
  singleEnergy v h.reference (h.witness i) (Window.cap X R j) (width X j)

noncomputable def pair (i j m : ℕ) : ℝ :=
  pairEnergy v h.reference (h.witness (i+1)) (h.witness i) (Window.cap X R j) (width X j) (weight m)

noncomputable def singleLog (i j : ℕ) := log (h.single i j)
noncomputable def pairLog (i j m : ℕ) := log (h.pair i j m)

theorem pair_lower {i j m : ℕ} (hj : j ≤ rows X + 1) :
    h.single (i+1) j ≤ h.pair i j m := by
  obtain ⟨bl,_,cp,_⟩ := h.usable hj
  exact singleEnergy_le_pair ((sq_nonneg _).trans bl) cp (weight_pos m).le

theorem pair_upper {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ rows X) :
    h.pair i j m ≤ 17 * h.single i (j+1) := by
  have reg := h.reg
  have xp := reg.positive
  obtain ⟨bl,_,_,_⟩ := h.usable (hj.trans (Nat.le_succ _))
  obtain ⟨_,_,cp,_⟩ := h.usable (Nat.succ_le_succ hj)
  have gap : X^2 ≤ Window.cap X R (j+1) - Window.cap X R j := by
    rw [cap_succ,add_sub_cancel_left]
    exact reg.cubic
  obtain ⟨len,eq⟩ := h.recurrence hi
  have tr := (reference_translation reg h.adm h.small len).1
  unfold pair single
  rw [eq]
  exact pairEnergy_commutator ((sq_nonneg _).trans bl) cp (weight_pos _).le
    (by linarith [sq_nonneg X]) (by rw [width_succ]; exact sub_le_self _ (by positivity))
    (weight_le _) _ _ _ (tr.mono (exp_le_exp.mpr gap))

theorem pair_increasing {i j m : ℕ} (hj : j ≤ rows X) :
    h.pair i j m ≤ h.pair i (j+1) m := by
  have reg := h.reg
  have xp := reg.positive
  obtain ⟨bl,_,_,_⟩ := h.usable (hj.trans (Nat.le_succ _))
  have cp := (h.usable (Nat.succ_le_succ hj)).2.2.1
  exact pairEnergy_mono ((sq_nonneg _).trans bl) cp (weight_pos m).le
    (by rw [cap_succ]; exact le_add_of_nonneg_right (by positivity))
    (by rw [width_succ]; exact sub_le_self _ (by positivity)) le_rfl

theorem pair_decreasing {i j m : ℕ} (hj : j ≤ rows X + 1) :
    h.pair i j (m+1) ≤ h.pair i j m := by
  obtain ⟨bl,_,cp,_⟩ := h.usable hj
  exact pairEnergy_mono ((sq_nonneg _).trans bl) cp (weight_pos _).le le_rfl le_rfl
    (by rw [weight_succ]; exact half_le_self (weight_pos m).le)

theorem single_bounds {i j : ℕ} (hi : i ≤ commutatorDepth k X) (hj : j ≤ rows X + 1) :
    h.a ≤ h.single i j ∧ h.single i j ≤ h.b := by
  have u : h.a ≤ h.single i j ∧ 17*h.single i j ≤ h.b := h.bounds hi hj
  exact ⟨u.1, by linarith only [u.1,u.2,h.amin]⟩

theorem pair_bounds {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ rows X) :
    h.a ≤ h.pair i j m ∧ h.pair i j m ≤ h.b :=
  ⟨(h.single_bounds hi (hj.trans (Nat.le_succ _))).1.trans (h.pair_lower (hj.trans (Nat.le_succ _))),
    (h.pair_upper hi hj).trans (h.bounds hi.le (Nat.succ_le_succ hj)).2⟩

theorem single_pos {i j : ℕ} (hi : i ≤ commutatorDepth k X) (hj : j ≤ rows X + 1) :
    0 < h.single i j := h.amin.trans_le (h.single_bounds hi hj).1

theorem pair_pos {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ rows X + 1) :
    0 < h.pair i j m := (h.single_pos hi hj).trans_le (h.pair_lower hj)

theorem grid_bounds : GridBounds h.singleLog h.pairLog (commutatorDepth k X)
    (rows X) (halvings k X) (logRange k X) (log 17) := by
  constructor
  · intro i hi m _
    exact h.interval (h.pair_bounds hi (by omega)) (h.pair_bounds hi (by omega))
  · intro i hi
    exact h.interval (h.single_bounds hi.le le_rfl) (h.single_bounds hi.le (by omega))
  · intro j hj
    exact h.interval (h.single_bounds (Nat.zero_le _) (by omega)) (h.single_bounds le_rfl (by omega))
  · intro i hi j hj
    unfold pairLog singleLog
    have pos := h.single_pos hi.le (show j+2 ≤ rows X + 1 by omega)
    rw [← log_mul (by norm_num) pos.ne']
    exact sub_le_sub (log_le_log (h.pair_pos hi (by omega)) (h.pair_upper hi hj))
      (log_le_log (h.single_pos hi (by omega)) (h.pair_lower (by omega)))

theorem select :
    ∃ i < commutatorDepth k X, ∃ j < rows X, ∃ m < halvings k X,
      gridLoss h.pairLog i j m ≤ selectionError k := by
  have reg := h.reg
  obtain ⟨i,hi,j,hj,m,hm,le⟩ := h.grid_bounds.select reg.depth_pos (many reg) reg.halvings_pos
  exact ⟨i,hi,j,hj,m,hm,le.trans (selection_bound reg)⟩

end Run
end BabaiDiameter.LogLog.Window

namespace BabaiDiameter.LogLog.Window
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

namespace Run
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  (h : Run k X S v R A r)

structure Selected (i j m : ℕ) : Prop where
  depth : i < commutatorDepth k X
  cap : j < rows X
  weight_index : m < halvings k X
  loss : gridLoss h.pairLog i j m ≤ selectionError k

noncomputable def cost (i j m : ℕ) (z : G → ℝ) :=
  energy v h.reference (h.witness (i+1)) (Window.cap X R j) z +
    weight m * energy v h.reference (h.witness i) (Window.cap X R j) z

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
  have p := h.pair_pos (m:=m) s.depth (show j ≤ rows X + 1 by omega)
  have q := h.pair_pos (m:=m) s.depth (show j+1 ≤ rows X + 1 by omega)
  have w := h.pair_pos (m:=m+1) s.depth (show j+1 ≤ rows X + 1 by omega)
  have le := s.loss
  unfold gridLoss pairLog at le
  exact ⟨(log_saving q p (le_trans (le_add_of_nonneg_right
    (sub_nonneg.mpr (log_le_log w (h.pair_decreasing (by omega))))) le)).1,
    (log_saving q w (le_trans (le_add_of_nonneg_left
    (sub_nonneg.mpr (log_le_log p (h.pair_increasing hj.le)))) le)).2⟩

theorem minimum :
    ∃ z ∈ centers v (width X (j+1)), h.cost i (j+1) m z = h.pair i (j+1) m := by
  obtain ⟨bl,_,cp,_⟩ := h.usable (Nat.succ_le_succ s.cap.le)
  exact (energy_saddle _ _ _ _ ((sq_nonneg _).trans bl) cp (weight_pos m).le).1

theorem negligible {z : G → ℝ} (hz : z ∈ centers v (width X (j+1)))
    (he : h.cost i (j+1) m z = h.pair i (j+1) m) :
    weight m * energy v h.reference (h.witness i) (Window.cap X R (j+1)) z ≤
      2 * selectionError k * h.pair i (j+1) m := by
  obtain ⟨bl,_,cp,_⟩ := h.usable (Nat.succ_le_succ s.cap.le)
  have gain := s.compare.2
  unfold pair at gain
  rw [weight_succ] at gain
  rw [mul_assoc]
  exact (weight_saving ((sq_nonneg _).trans bl) cp (weight_pos m).le hz he).trans
    (mul_le_mul_of_nonneg_left gain (by norm_num))

theorem uniform :
    ∃ ν ρ : Law G, Dominated ν h.reference (exp (Window.cap X R j)) ∧
      Dominated ρ h.reference (exp (Window.cap X R j)) ∧
      ∀ z ∈ centers v (width X j), h.pair i j m ≤
        ν.ex (quadratic v (h.witness (i+1)) z) + weight m * ρ.ex (quadratic v (h.witness i) z) := by
  obtain ⟨bl,_,cp,_⟩ := h.usable (s.cap.le.trans (Nat.le_succ _))
  exact (energy_saddle _ _ _ _ ((sq_nonneg _).trans bl) cp (weight_pos m).le).2.2

end Selected
end Run
end BabaiDiameter.LogLog.Window
