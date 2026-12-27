import BabaiDiameter.Energy.Error
import BabaiDiameter.Energy.Grid

/-! Simultaneous selection on the actual witness sequence, before choosing
any minimizing center. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
open scoped commutatorElement

namespace FailedWindow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
  (h : FailedWindow k X S v R A r)

noncomputable def witness : ℕ → G := h.witnesses.choose
noncomputable def conjugator : ℕ → G := h.witnesses.choose_spec.choose
noncomputable def reference : Law G := referenceLaw h.critical.regime h.aux.admissible

theorem recurrence {i : ℕ} (hi : i < commutatorDepth k X) :
    h.conjugator i ∈ ball A (⌈2*X⌉₊:ℝ) ∧ h.witness (i+1) =
      ⁅h.witness i,h.conjugator i * h.witness i * (h.conjugator i)⁻¹⁆ :=
  h.witnesses.choose_spec.choose_spec.1 _ hi

theorem witness_spec {i : ℕ} (hi : i ≤ commutatorDepth k X) :
    h.witness i ∈ ball A (radiusScale k X^2) ∧ h.witness i ≠ 1 ∧
    ∀ E, (regularAction G).AdmissibleProjection (dispBall v R) (radiusScale k X) r E →
      (regularAction G).motion E (h.witness i) ≤ 2 / radiusScale k X :=
  h.witnesses.choose_spec.choose_spec.2 _ hi

noncomputable def single (i j : ℕ) : ℝ :=
  singleEnergy v h.reference (h.witness i) (gridCap X j) (gridCenter X j)

noncomputable def pair (i j m : ℕ) : ℝ :=
  pairEnergy v h.reference (h.witness (i+1)) (h.witness i) (gridCap X j) (gridCenter X j) (weight m)

noncomputable def singleLog (i j : ℕ) := log (h.single i j)
noncomputable def pairLog (i j m : ℕ) := log (h.pair i j m)

theorem pair_lower {i j m : ℕ} (hj : j ≤ gridSize X + 1) :
    h.single (i+1) j ≤ h.pair i j m := by
  obtain ⟨bl,_,cp,_⟩ := h.critical.regime.usable_grid hj
  exact singleEnergy_le_pair ((sq_nonneg _).trans bl) cp (weight_pos m).le

theorem pair_upper {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ gridSize X) :
    h.pair i j m ≤ 17 * h.single i (j+1) := by
  have reg := h.critical.regime
  have xp := reg.positive
  obtain ⟨bl,_,_,_⟩ := reg.usable_grid (hj.trans (Nat.le_succ _))
  obtain ⟨_,_,cp,_⟩ := reg.usable_grid (Nat.succ_le_succ hj)
  have gap : X^2 ≤ gridCap X (j+1) - gridCap X j := by
    rw [gridCap_succ,add_sub_cancel_left]
    exact reg.cubic
  obtain ⟨len,eq⟩ := h.recurrence hi
  have tr := (reference_translation reg h.aux.admissible h.aux.small len).1
  unfold pair single
  rw [eq]
  exact pairEnergy_commutator ((sq_nonneg _).trans bl) cp (weight_pos _).le
    (by linarith [sq_nonneg X]) (by rw [gridCenter_succ]; exact sub_le_self _ (by positivity))
    (weight_le _) _ _ _ (tr.mono (exp_le_exp.mpr gap))

theorem pair_increasing {i j m : ℕ} (hj : j ≤ gridSize X) :
    h.pair i j m ≤ h.pair i (j+1) m := by
  have reg := h.critical.regime
  have xp := reg.positive
  obtain ⟨bl,_,_,_⟩ := reg.usable_grid (hj.trans (Nat.le_succ _))
  have cp := (reg.usable_grid (Nat.succ_le_succ hj)).2.2.1
  exact pairEnergy_mono ((sq_nonneg _).trans bl) cp (weight_pos m).le
    (by rw [gridCap_succ]; exact le_add_of_nonneg_right (by positivity))
    (by rw [gridCenter_succ]; exact sub_le_self _ (by positivity)) le_rfl

theorem pair_decreasing {i j m : ℕ} (hj : j ≤ gridSize X + 1) :
    h.pair i j (m+1) ≤ h.pair i j m := by
  obtain ⟨bl,_,cp,_⟩ := h.critical.regime.usable_grid hj
  exact pairEnergy_mono ((sq_nonneg _).trans bl) cp (weight_pos _).le le_rfl le_rfl
    (by rw [weight_succ]; exact half_le_self (weight_pos m).le)

variable [IsSimpleGroup G]

theorem single_bounds {i j : ℕ} (hi : i ≤ commutatorDepth k X) (hj : j ≤ gridSize X + 1) :
    lowerEnergy k X S ≤ h.single i j ∧ h.single i j ≤ upperEnergy k X R := by
  obtain ⟨bl,bu,cp,cs⟩ := h.critical.regime.usable_grid hj
  obtain ⟨word,nx,_⟩ := h.witness_spec hi
  exact h.critical.single_range h.lower h.aux nx word bl bu cp cs

theorem pair_bounds {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ gridSize X + 1) :
    lowerEnergy k X S ≤ h.pair i j m ∧ h.pair i j m ≤ upperEnergy k X R := by
  obtain ⟨bl,bu,cp,cs⟩ := h.critical.regime.usable_grid hj
  obtain ⟨word,nx,_⟩ := h.witness_spec (Nat.succ_le_of_lt hi)
  exact h.critical.pair_range h.lower h.aux nx word (h.witness_spec hi.le).1
    bl bu cp cs (weight_pos m).le (weight_le m)

theorem single_pos {i j : ℕ} (hi : i ≤ commutatorDepth k X) (hj : j ≤ gridSize X + 1) :
    0 < h.single i j := h.critical.lowerEnergy_pos.trans_le (h.single_bounds hi hj).1

theorem pair_pos {i j m : ℕ} (hi : i < commutatorDepth k X) (hj : j ≤ gridSize X + 1) :
    0 < h.pair i j m := h.critical.lowerEnergy_pos.trans_le (h.pair_bounds hi hj).1

theorem grid_bounds : GridBounds h.singleLog h.pairLog (commutatorDepth k X)
    (gridSize X) (halvings k X) (logRange k X) (log 17) := by
  have le {a b : ℝ} (ha : lowerEnergy k X S ≤ a ∧ a ≤ upperEnergy k X R)
      (hb : lowerEnergy k X S ≤ b ∧ b ≤ upperEnergy k X R) :
      log a - log b ≤ logRange k X :=
    (sub_le_sub (log_le_log (h.critical.lowerEnergy_pos.trans_le ha.1) ha.2)
      (log_le_log h.critical.lowerEnergy_pos hb.1)).trans (h.critical.log_interval h.lower h.upper)
  constructor
  · intro i hi m _
    exact le (h.pair_bounds hi (by omega)) (h.pair_bounds hi (by omega))
  · intro i hi
    exact le (h.single_bounds hi.le le_rfl) (h.single_bounds hi.le (by omega))
  · intro j hj
    exact le (h.single_bounds (Nat.zero_le _) (by omega)) (h.single_bounds le_rfl (by omega))
  · intro i hi j hj
    unfold pairLog singleLog
    have pos := h.single_pos hi.le (show j+2 ≤ gridSize X + 1 by omega)
    rw [← log_mul (by norm_num) pos.ne']
    exact sub_le_sub (log_le_log (h.pair_pos hi (by omega)) (h.pair_upper hi hj))
      (log_le_log (h.single_pos hi (by omega)) (h.pair_lower (by omega)))

theorem select :
    ∃ i < commutatorDepth k X, ∃ j < gridSize X, ∃ m < halvings k X,
      gridLoss h.pairLog i j m ≤ selectionError k := by
  have reg := h.critical.regime
  obtain ⟨i,hi,j,hj,m,hm,le⟩ := h.grid_bounds.select reg.depth_pos reg.grid_pos reg.halvings_pos
  exact ⟨i,hi,j,hj,m,hm,le.trans reg.selection_bound⟩

end FailedWindow
end BabaiDiameter
