import BabaiDiameter.Segment.Short
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Maximal disjointness at a fixed distance and the resulting covering bound. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
variable {G : Type*} [Group G]

theorem BallSystem.net (V : BallSystem G) (A : Finset G) {t : ℝ} (tp : 0 ≤ t) :
    ∃ D : Finset G, D ⊆ A ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ V.sets t) ∧
      ∀ x ∈ A, ∃ y ∈ D, x⁻¹*y ∈ V.sets t := by
  classical
  let sep := fun D : Finset G => ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ V.sets t
  let F := A.powerset.filter sep
  have ne : F.Nonempty := ⟨∅,by simp [F,sep]⟩
  obtain ⟨D,hd,maximal⟩ := F.exists_max_image Finset.card ne
  obtain ⟨sub,hsep⟩ := mem_filter.mp hd
  have sub' := mem_powerset.mp sub
  refine ⟨D,sub',hsep,?_⟩
  intro x hx
  by_contra! no
  have nx : x ∉ D := fun h => no x h (by rw [inv_mul_cancel]; exact V.one tp)
  have ins : insert x D ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub'),?_⟩
    intro y hy z hz diff
    rcases mem_insert.mp hy with rfl | hdy <;> rcases mem_insert.mp hz with rfl | hdz
    · exact (diff rfl).elim
    · exact no _ hdz
    · intro h
      exact no _ hdy (by simpa only [_root_.mul_inv_rev,inv_inv] using V.inv h)
    · exact hsep y hdy z hdz diff
  have up := maximal _ ins
  rw [card_insert_of_notMem nx] at up
  omega

variable [Fintype G] [DecidableEq G]

theorem jump_distance (w : G → ℝ) (x y : G) :
    l2Norm (jump w x - jump w y) = displacement w (x⁻¹*y) := by
  have e := jump_mul w x (x⁻¹*y)
  rw [mul_inv_cancel_left] at e
  rw [e,sub_add_cancel_left,l2Norm_neg,l2Norm_unitary_mulVec ((regularAction G).unitary _),
    jump_norm]

theorem Radial.triangle {I : Type*} [Fintype I] (a b d : I → ℂ) :
    l2Norm (a-d) ≤ l2Norm (a-b) + l2Norm (b-d) := by
  simpa only [sub_add_sub_cancel] using l2Norm_add_le (a-b) (b-d)

omit [Group G] [Fintype G] [DecidableEq G] in
theorem net_size {D : Finset G} {r : ℕ} (hr : 100000 ≤ r)
    (mass : (1:ℝ)/2 ≤ D.card * exp (-((r:ℝ)/1600))) :
    D.Nonempty ∧ (r:ℝ)/2000 ≤ log (D.card:ℝ) := by
  have ne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul] at mass
    norm_num at mass
  have dp : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have h := log_le_log (by norm_num) mass
  rw [one_div,log_inv,log_mul dp.ne' (exp_pos _).ne',log_exp] at h
  have large : (100000:ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨ne,by linarith only [large,h,log_two_lt_d9]⟩

end BabaiDiameter
