import BabaiDiameter.LogLog.FrozenLocal

/-! Lifting short words from the paired alphabet to the underlying group. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

variable {G F I : Type} [Group G] [Group F] {V : BallSystem G} {H : Subgroup G}
  {D : Finset H} {α : H →* F} {π : H → Equiv.Perm I} {Z : ℕ}

def alphabet (D : Finset H) (α : H →* F) (π : H → Equiv.Perm I) : Finset (F × Equiv.Perm I) :=
  D.image (pair α π)

theorem scale_bounds (large : 10^10 ≤ Z) : 2 ≤ (Z:ℝ)^390 ∧
    2*(4*(Z:ℝ)^16) ≤ (Z:ℝ)^390 ∧ 2*(Z:ℝ)^16 * (Z:ℝ)^80 ≤ (Z:ℝ)^390 := by
  have big : (8:ℝ) ≤ Z := by exact_mod_cast (show 8 ≤ Z by omega)
  have one : (1:ℝ) ≤ Z := by linarith only [big]
  have two : (2:ℝ) ≤ Z := by linarith only [big]
  refine ⟨two.trans (le_self_pow₀ one (by decide)),?_,?_⟩
  · rw [← mul_assoc,show (2:ℝ)*4 = 8 by norm_num]
    apply (mul_le_mul_of_nonneg_right big (by positivity)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  · apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right two (by positivity)) (by positivity)).trans
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ one (by decide)

theorem Compatible.signed_letter (a : Compatible V Z α π) (large : 10^10 ≤ Z)
    (short : ∀ x ∈ D, x.val ∈ V.sets 2)
    {y : F × Equiv.Perm I} (hy : y ∈ alphabet D α π ∨ y⁻¹ ∈ alphabet D α π) :
    ∃ x : H, x.val ∈ V.sets 2 ∧ pair α π x = y := by
  rcases hy with pos | neg
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp pos
    exact ⟨x,short x hx,rfl⟩
  · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp neg
    have sm := short x hx
    have win : InWindow V Z x := V.mono (scale_bounds large).1 sm
    exact ⟨x⁻¹,V.inv sm,by rw [a.inv_pair win,e,inv_inv]⟩

theorem Compatible.lift_list (a : Compatible V Z α π) (large : 10^10 ≤ Z)
    (short : ∀ x ∈ D, x.val ∈ V.sets 2) (w : List (F × Equiv.Perm I))
    (letters : ∀ y ∈ w, y ∈ alphabet D α π ∨ y⁻¹ ∈ alphabet D α π) :
    ∃ v : List H, (∀ x ∈ v, x.val ∈ V.sets 2) ∧ v.map (pair α π) = w := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y w ih =>
    rw [List.forall_mem_cons] at letters
    obtain ⟨x,hx,rfl⟩ := a.signed_letter large short letters.1
    obtain ⟨v,mem,rfl⟩ := ih letters.2
    exact ⟨x::v,List.forall_mem_cons.mpr ⟨hx,mem⟩,rfl⟩

theorem Compatible.ball_lift (a : Compatible V Z α π) (large : 10^10 ≤ Z)
    (short : ∀ x ∈ D, x.val ∈ V.sets 2) {t : ℝ} (pos : 0 ≤ t) (room : 2*t ≤ (Z:ℝ)^390)
    {y : F × Equiv.Perm I} (hy : y ∈ ball (alphabet D α π) t) :
    ∃ x : H, x.val ∈ V.sets (2*t) ∧ pair α π x = y := by
  obtain ⟨w,letters,len,rfl⟩ := (mem_ball_iff pos).mp hy
  obtain ⟨v,mem,rfl⟩ := a.lift_list large short w letters
  rw [List.length_map] at len
  have fit := mul_le_mul_of_nonneg_left len (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨v.prod,V.mono fit (product_cost (by norm_num) v mem),
    a.product (by norm_num) v mem (fit.trans room)⟩

theorem Compatible.kernel (a : Compatible V Z α π) (large : 10^10 ≤ Z)
    (short : ∀ x ∈ D, x.val ∈ V.sets 2)
    (y : F × Equiv.Perm I) (hy : y ∈ ball (alphabet D α π) (4*(Z:ℝ)^16)) :
    (MonoidHom.fst F (Equiv.Perm I)) y = 1 → (MonoidHom.snd F (Equiv.Perm I)) y = 1 := by
  have room := (scale_bounds large).2.1
  obtain ⟨x,hx,rfl⟩ := a.ball_lift large short (by positivity) room hy
  exact a.central x (V.mono room hx)

end BabaiDiameter.LogLog.Frozen
