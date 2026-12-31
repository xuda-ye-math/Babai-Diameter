import BabaiDiameter.LogLog.FrozenOrbitLabels

/-! Repeated refinement with a common character profile. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
variable [Fintype I] [DecidableEq I] [Nonempty I] {A : G → Matrix I I ℂ}
variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}
variable [Finite G] [IsMulCommutative C]

theorem Frame.iterate (f : Frame T l Z R A) {D : Type} [Fintype D] (c : G → D)
    [Nontrivial B] (norm : Subgroup.closure (diff T c) ≤ Subgroup.normalizer (B : Set G))
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10)
    (term : Layers.term (Subgroup.closure (diff T c)) j ≤ Subgroup.centralizer (B : Set G))
    (ready : p.Ready inc j) :
    ∃ z ∈ ball T ((Z:ℝ)^277), z ≠ 1 ∧
      log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ log (Fintype.card D) + 64*(j:ℝ)*(log R)^2 := by
  induction j generalizing D B with
  | zero =>
    obtain ⟨x,ne,cost⟩ := ready.witness f.large
    refine ⟨x.toMul.val,(f.geom.mem _ _ (by positivity)).mpr cost,(add_ne_iff x).mp ne,?_⟩
    rw [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact count_records f.adm c (term.trans
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.toMul.property)))
  | succ j ih =>
    have dec : (4:ℝ)^j ≤ (Z:ℝ)^10 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ j)).trans depth
    obtain ⟨D',fin,v,K,le,count,nt,h,normal,central⟩ := f.step c rfl norm dec term ready
    obtain ⟨z,small,ne,bound⟩ := ih (fun g => (c g,v g)) normal dec central h
    let _ : Nonempty D := ⟨c 1⟩
    let _ : Nonempty D' := ⟨v 1⟩
    exact ⟨z,small,ne,bound.trans (record_step count)⟩

end BabaiDiameter.LogLog.Frozen
