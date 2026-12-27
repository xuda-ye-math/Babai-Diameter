import BabaiDiameter.Lifts.Schreier

/-! Short relations suffice to pass a soluble kernel through a local map. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

theorem cost {Y : ℝ} {l : ℕ} (large : 16 ≤ Y) (fit : (4:ℝ)^l ≤ Y) :
    4^l * (3*1 + overhead 1 (Y^11)) ≤ Y^40 := by
  have one : 1 ≤ Y := by linarith
  have le : 1 ≤ Y^11 := one_le_pow₀ one
  have h : 3*1 + overhead 1 (Y^11) ≤ 9*Y^11 := by
    linarith only [le,Length.cost_le le (show (0:ℝ) ≤ 1 from zero_le_one)]
  have pos : 0 ≤ Y := by linarith
  have nn := overhead_nn (X:=Y^11) (show (0:ℝ) ≤ 1 from zero_le_one)
  apply (mul_le_mul fit h (by positivity) pos).trans
  apply le_trans _ (pow_le_pow_right₀ one (show 13 ≤ 40 by decide))
  calc
    _ ≤ Y*(Y*Y^11) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) pos
    _ = _ := by ring

theorem trivial [Finite H] {B : BallSystem H} {S : Finset H} {Y : ℝ} {l : ℕ}
    {p : H →* P} {f : H →* G} (gen : Generating B S 1 (Y^11))
    (large : 16 ≤ Y) (fit : (4:ℝ)^l ≤ Y) (a : Lift B 1 p)
    (ker : Layers.term p.ker l ≤ f.ker)
    (locality : ∀ h ∈ B.sets (Y^40), f h = 1 → h = 1) :
    Layers.term p.ker l = ⊥ := by
  have h := gen.bound (by norm_num : (0:ℝ) ≤ 3*1) (a.controlled gen) le_rfl (cost large fit)
  obtain ⟨T,eq,short⟩ := h
  apply bot_unique
  rw [← eq]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have m : x ∈ Layers.term p.ker l := eq ▸ Subgroup.subset_closure hx
  exact Subgroup.mem_bot.mpr (locality _ (short hx) (MonoidHom.mem_ker.mp (ker m)))

theorem projection (q : G →* P) (f : H →* G) {l : ℕ} (k : Layers.term q.ker l = ⊥) :
    Layers.term (q.comp f).ker l ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff,Layers.map]
  apply bot_unique
  refine (Layers.mono ?_ l).trans k.le
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem soluble {A : Subgroup H} {l : ℕ} (h : Layers.term A l = ⊥) : Group.IsSolvable A := by
  rw [← Layers.inside,Subgroup.map_eq_bot_iff,A.subtype.ker_eq_bot_iff.mpr
    A.subtype_injective] at h
  exact ⟨l,bot_unique h⟩

end BabaiDiameter.Lifts
