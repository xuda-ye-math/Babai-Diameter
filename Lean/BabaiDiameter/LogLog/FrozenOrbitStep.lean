import BabaiDiameter.LogLog.FrozenOrbitTransfer

/-! One step of the induction reduces the number of remaining rounds by one. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

structure Frame [Fintype I] [DecidableEq I] (T : Finset G) (l : G → ℝ)
    (Z R : ℕ) (A : G → Matrix I I ℂ) : Prop where
  geom : Geometry (wordBalls T) l
  adm : Admissible T
  large : 10^10 ≤ Z
  lo : 100 ≤ R
  slow : R^4000 ≤ Z
  size : log (Nat.card G) ≤ (Z:ℝ)
  chart : Blocks.Chart (wordBalls T) ((Z:ℝ)^300) Z A
  dim : Fintype.card I ≤ R
  gap : ∀ g ∈ (wordBalls T).sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
    (Fintype.card I:ℝ) ≤ (A g-1).frobeniusNorm^2

theorem diff_cost {D : Type} (c : G → D) : ∀ x ∈ diff T c, x ∈ ball T 2 := by
  rintro _ ⟨a,ha,b,hb,_,rfl⟩
  exact ball_mono (by norm_num : (1:ℝ)+1 ≤ 2)
    (mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (subset_ball le_rfl ha))
      (subset_ball le_rfl hb))

theorem diff_refine {D E : Type} (c : G → D) (v : G → E) :
    Subgroup.closure (diff T (fun g => (c g,v g))) ≤ Subgroup.closure (diff T c) := by
  apply Subgroup.closure_mono
  rintro _ ⟨a,ha,b,hb,h,rfl⟩
  exact ⟨a,ha,b,hb,congrArg Prod.fst h,rfl⟩

variable [Fintype I] [DecidableEq I] [Nonempty I] {A : G → Matrix I I ℂ}
variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}
variable [Finite G] [IsMulCommutative C]

theorem Frame.step (f : Frame T l Z R A) {D : Type} (c : G → D) [Nontrivial B]
    (eq : H = Subgroup.closure (diff T c)) (norm : H ≤ Subgroup.normalizer (B : Set G))
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10)
    (trivial : Layers.term H (j+1) ≤ Subgroup.centralizer (B : Set G))
    (ready : p.Ready inc (j+1)) :
    ∃ (D' : Type) (_ : Fintype D') (v : G → D') (K : Subgroup G) (le : K ≤ C),
      log (Fintype.card D') ≤ 64*(log R)^2 ∧ Nontrivial K ∧ p.Ready le j ∧
      let W := Subgroup.closure (diff T (fun g => (c g,v g)))
      W ≤ Subgroup.normalizer (K : Set G) ∧ Layers.term W j ≤ Subgroup.centralizer (K : Set G) := by
  have ab : IsMulCommutative B := isMulCommutative_iff.mpr
    (fun x y => Subtype.ext (setLike_mul_comm (inc x.property) (inc y.property)))
  obtain ⟨P,test,cases,select⟩ := ready.tests f.geom f.large H
  obtain ⟨D',fin,v,y,count,ne,len,tests,term⟩ :=
    refinement (wordBalls T) l f.geom.zero f.geom.mem f.geom.nn Z R f.large f.lo f.slow f.size A
      f.chart f.dim f.gap T (fun _ h => subset_ball le_rfl h) c H eq B norm j depth trivial
      P test cases
  have sub := (diff_refine (T:=T) c v).trans eq.ge
  obtain ⟨K,le,nt,normal,central,h⟩ :=
    (select y tests).descend f.geom f.large f.size ne len rfl (diff_cost (fun g => (c g,v g)))
      (sub.trans norm) term
  exact ⟨D',fin,v,K,le,count,nt,h,normal,central⟩

end BabaiDiameter.LogLog.Frozen
