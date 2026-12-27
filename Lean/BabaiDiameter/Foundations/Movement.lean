import BabaiDiameter.Foundations.Displacement
import BabaiDiameter.Foundations.Conjugates

set_option autoImplicit false

namespace BabaiDiameter
open Matrix Finset Real Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G] [Nontrivial G] {S T : Finset G}

/-- Extract an actual generator with large displacement for any nonzero mean-zero vector. -/
theorem generator_moves (gen : Admissible T) {v : G → ℝ}
    (zero : ∑ x, v x = 0) (pos : 0 < l2Norm v) :
    ∃ g ∈ T, regularGap T * l2Norm v ≤ displacement v g := by
  obtain ⟨g, hg, mx⟩ := T.exists_max_image (displacement v) ⟨1, gen.unit⟩
  refine ⟨g, hg, (le_div_iff₀ pos).mp ?_⟩
  apply (gap_minimum gen.generates).2
  refine ⟨(l2Norm v)⁻¹ • v, ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, zero, mul_zero]
  · rw [l2Norm_real_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  intro s hs
  rw [displacement_smul, abs_of_pos (inv_pos.mpr pos), mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (mx s hs) pos.le

theorem gap_pos_of_admissible (h : Admissible T) : 0 < regularGap T :=
  (comparison h.generates (le_max_left 1 (log (Nat.card G : ℝ))) (le_max_right _ _)).1

/-- Apply optimality to a different generating set, allowing a small perturbation of v. -/
theorem extremal_moves {F L : ℝ} (best : Extremal F L S) (ht : Admissible T)
    {v z : G → ℝ} (hv : l2Norm v = inverseGap S)
    (hz : l2Norm z ≤ l2Norm v / 4) (zero : ∑ x, (v + z) x = 0) :
    ∃ g ∈ T, 3 * exp (budget F L S) / (4 * exp (budget F L T)) ≤ displacement (v + z) g := by
  have sp := gap_pos_of_admissible best.1
  have tp := gap_pos_of_admissible ht
  have vp : 0 < l2Norm v := hv.symm ▸ inv_pos.mpr sp
  have lower : 3 * l2Norm v / 4 ≤ l2Norm (v + z) := by
    have sub := l2Norm_sub_le (v + z) z
    rw [add_sub_cancel_right] at sub
    linarith
  obtain ⟨g, hg, bound⟩ := generator_moves ht zero ((by positivity : 0 < 3 * l2Norm v / 4).trans_le lower)
  refine ⟨g, hg, le_trans ?_ ((mul_le_mul_of_nonneg_left lower tp.le).trans bound)⟩
  rw [hv, inverseGap, div_le_iff₀ (by positivity)]
  calc
    _ = (3 * (regularGap S)⁻¹) * (regularGap S * exp (budget F L S)) := by
      field_simp
    _ ≤ (3 * (regularGap S)⁻¹) * (regularGap T * exp (budget F L T)) :=
      mul_le_mul_of_nonneg_left (best.2 T ht) (by positivity)
    _ = _ := by ring

omit [Nontrivial G] in
/-- A short conjugate moves v+z. M can be the paper's D₊ or any upper bound on the costs. -/
theorem movement [IsSimpleGroup G] {F L X M : ℝ} (best : Extremal F L S)
    (cap : ∀ A : Finset G, Admissible A → exp (budget F L A) ≤ M)
    (size : log (Nat.card G : ℝ) ≤ X) {R : Finset G}
    (gen : Subgroup.closure (R : Set G) = ⊤) {x : G} (hx : x ≠ 1)
    {v z : G → ℝ} (hv : l2Norm v = inverseGap S)
    (hz : l2Norm z ≤ l2Norm v / 4) (zero : ∑ t, (v + z) t = 0) :
    ∃ g ∈ ball R (⌈2 * X⌉₊ : ℝ),
      3 * exp (budget F L S) / (4 * M) ≤ displacement (v + z) (g * x * g⁻¹) := by
  classical
  let C := conjugates R {x} ⌈2 * X⌉₊
  have top : Subgroup.normalClosure ({x} : Set G) = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro eq
    have mem : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    rw [eq] at mem
    exact hx (Subgroup.mem_bot.mp mem)
  let T := univ.filter fun y => y = 1 ∨ y ∈ C ∨ y⁻¹ ∈ C
  have mem (y : G) : y ∈ T ↔ y = 1 ∨ y ∈ C ∨ y⁻¹ ∈ C := by simp [T]
  have ht : Admissible T := by
    refine ⟨(mem 1).mpr (.inl rfl), ?_, top_unique ?_⟩
    · intro y hy
      rw [mem, inv_inv]
      rcases (mem y).mp hy with rfl|h|h
      · exact Or.inl inv_one
      · exact Or.inr (.inr h)
      · exact Or.inr (.inl h)
    rw [← top, ← short_normal_generation gen _ size]
    exact Subgroup.closure_mono (show C ⊆ (T : Set G) from fun y hy => (mem y).mpr (.inr (.inl hy)))
  obtain ⟨y, hy, bd⟩ := extremal_moves best ht hv hz zero
  have cp := (exp_pos _).trans_le (cap T ht)
  have lower : 3 * exp (budget F L S) / (4 * M) ≤ displacement (v + z) y :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (cap T ht) (by norm_num : (0 : ℝ) ≤ 4))).trans bd
  have get (a : G) (ha : a ∈ C) (eq : displacement (v + z) a = displacement (v + z) y) :
      ∃ g ∈ ball R (⌈2 * X⌉₊ : ℝ),
        3 * exp (budget F L S) / (4 * M) ≤ displacement (v + z) (g * x * g⁻¹) := by
    obtain ⟨g, hg, w, hw, rfl⟩ := ha
    rw [Set.mem_singleton_iff.mp hw] at eq
    exact ⟨g, hg, lower.trans_eq eq.symm⟩
  rcases (mem y).mp hy with rfl|h|h
  · have eq : displacement (v + z) 1 = 0 := by simp [displacement, l2Norm_def]
    rw [eq] at lower
    exact False.elim ((by positivity : 0 < 3 * exp (budget F L S) / (4*M)).not_ge lower)
  · exact get _ h rfl
  · exact get _ h (displacement_inv _ _)

end BabaiDiameter
