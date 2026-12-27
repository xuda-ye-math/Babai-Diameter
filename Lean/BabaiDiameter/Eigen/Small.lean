import BabaiDiameter.Eigen.Kernel
import BabaiDiameter.Layers.Central
import BabaiDiameter.Eigen.Endomorphisms

/-! A small conjugation image controls the derived length. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

open Real Subgroup Length
variable [Group.IsSolvable G] {x : ℝ} {n : ℕ}

theorem automorphism_case {A : Type*} [Group A] [Finite A]
    (p : Prior x) (lo : 2 ≤ n) (fit : (n:ℝ) ≤ 1+2*x)
    (size : Nat.card A ≤ n^2) (f : G →* MulAut A) (ker : Layers.term f.ker 2 = ⊥) :
    Subgroup.derivedSeries G (Length.allowance n + 1) = ⊥ := by
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr size)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at le
  have le' := pow_le_pow_left₀ (Layers.card_log A) le 2
  have im := log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α:=f.range)))
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ f.range.subtype_injective))
  have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  obtain ⟨i,z,h⟩ := p.small (H:=f.range) lo fit
    (by linarith only [im,le',Layers.automorphisms A,sq_nonneg (log n)])
  refine later (n:=i+2) ?_ (by omega)
  rw [← Layers.top,Layers.add,Layers.top]
  exact bot_unique ((Layers.mono (image_kernel f z) 2).trans ker.le)

omit [Group.IsSolvable G] in
theorem trivial_case {D Z : Subgroup G} [Z.Normal] (cover : centralizer (D : Set G) ≤ Z)
    (z : Z ≤ center G) (size : Nat.card (D.map (QuotientGroup.mk' Z)) = 1) :
    Subgroup.derivedSeries G 1 = ⊥ := by
  have sub : D ≤ Z := by
    rw [← QuotientGroup.ker_mk' Z,← Subgroup.map_eq_bot_iff]
    exact Subgroup.card_eq_one.mp size
  have all : (⊤ : Subgroup G) ≤ Z := by
    apply le_trans _ cover
    intro g _
    exact mem_centralizer_iff.mpr fun d hd => (mem_center_iff.mp (z (sub hd)) g).symm
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_zero]
  apply commutator_eq_bot_iff_le_centralizer.mpr
  exact fun _ h => mem_centralizer_iff.mpr fun g _ => mem_center_iff.mp (z (all h)) g

end BabaiDiameter.Eigen
