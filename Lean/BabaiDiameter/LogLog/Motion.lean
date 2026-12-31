import BabaiDiameter.LogLog.Fibre

/-! Displacements for permutations of a finite index set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Finset
variable {I J Q : Type*} [Fintype I] [Fintype J] [Group Q]

def motion (e : Equiv.Perm I) (v : I → ℝ) := l2Norm (v ∘ e - v)

namespace motion

variable (e d : Equiv.Perm I) (v w : I → ℝ)

theorem nonneg : 0 ≤ motion e v := l2Norm_nonneg _

theorem one : motion 1 v = 0 := by
  unfold motion
  rw [l2Norm_eq_zero]
  exact sub_self v

theorem inv : motion e⁻¹ v = motion e v := by
  unfold motion
  rw [← l2Norm_comp_equiv (v ∘ (e⁻¹ : Equiv.Perm I) - v) e]
  have eq : (v ∘ (e⁻¹ : Equiv.Perm I) - v) ∘ e = v - v ∘ e := by
    ext i
    simp only [Function.comp_apply,Pi.sub_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  rw [eq,l2Norm_sub_comm]

theorem mul : motion (e*d) v ≤ motion e v + motion d v := by
  unfold motion
  apply (l2Norm_sub_le_add_sub _ (v ∘ d) _).trans
  apply add_le_add_left
  exact (l2Norm_comp_equiv (v ∘ e - v) d).le

theorem smul (c : ℝ) : motion e (c • v) = |c| * motion e v := by
  change l2Norm (c • (v ∘ e) - c • v) = _
  rw [← smul_sub,l2Norm_real_smul]
  rfl

theorem move : motion e w ≤ motion e v + 2 * l2Norm (v-w) := by
  have eq : (w ∘ e - v ∘ e) = (w-v) ∘ e := rfl
  have a := l2Norm_sub_le_add_sub (w ∘ e) (v ∘ e) w
  rw [eq,l2Norm_comp_equiv,l2Norm_sub_comm w v] at a
  unfold motion
  linarith only [a,l2Norm_sub_le_add_sub (v ∘ e) v w]

theorem project (f : I → J) (e' : Equiv.Perm J) (eq : ∀ i, f (e i) = e' (f i)) :
    motion e' (fibre f v) ≤ motion e v := by
  unfold motion
  rw [← fibre.change f v e e' eq]
  exact fibre.contract _ _ _

theorem overlap (h : motion e v < l2Norm v) : ∃ i, v i ≠ 0 ∧ v (e i) ≠ 0 := by
  by_contra! hn
  apply h.not_ge
  apply le_of_sq_le_sq _ (nonneg e v)
  rw [motion,l2Norm_sq_real,l2Norm_sq_real]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,Function.comp_apply]
  by_cases hi : v i = 0
  · simp [hi,sq_nonneg]
  · rw [hn i hi,zero_sub,neg_sq]

end motion

open Classical in
def motionBalls (a : Q →* Equiv.Perm I) (v : I → ℝ) [Fintype Q] : BallSystem Q where
  sets r := univ.filter (fun x => motion (a x) v ≤ r)
  one := fun h => mem_filter.mpr ⟨mem_univ _,by rwa [map_one,motion.one]⟩
  inv := fun h => mem_filter.mpr ⟨mem_univ _,by rw [map_inv,motion.inv]; exact (mem_filter.mp h).2⟩
  mono := fun le _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans le⟩
  mul := fun _ _ hg hh => mem_filter.mpr ⟨mem_univ _,by
    rw [map_mul]
    exact (motion.mul _ _ _).trans (add_le_add (mem_filter.mp hg).2 (mem_filter.mp hh).2)⟩

theorem mem_motion [Fintype Q] {a : Q →* Equiv.Perm I} {u : I → ℝ} {x : Q} {r : ℝ} :
    x ∈ (motionBalls a u).sets r ↔ motion (a x) u ≤ r := by
  classical simp [motionBalls]

theorem motion_left [Group I] (g : I) (v : I → ℝ) :
    motion (Equiv.mulLeft g) v = displacement v g := by
  rw [← motion.inv]
  rfl

end BabaiDiameter.LogLog
