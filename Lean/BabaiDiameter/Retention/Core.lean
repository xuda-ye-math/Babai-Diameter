import BabaiDiameter.Retention.Conjugates
import BabaiDiameter.Retention.Schreier
import BabaiDiameter.Retention.Intersection

/-! Combining all translates within one normal subgroup before taking the final normal closure. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

variable [Finite G]

theorem descend [P.Normal] [B.Normal] (g : Generating V S s X)
    (p : ⁅P,P⁆ = P) (pop : P ≤ N) (i : N ≤ B) (sub : B ≤ D)
    (n : Stable D N) (c : Controlled V r N) (b : Controlled V t B)
    (tn : 0 ≤ t) (tr : t ≤ r) (e : overhead t X ≤ r) :
    Hold V (overhead s X + 64*(D.index:ℝ)^3*(2*(D.index*s)+r)) P N.normalCore := by
  classical
  let : Fintype B := Fintype.ofFinite _
  choose f k rep using representatives D g
  let J := fun j => (shift (f j) N).subgroupOf B
  have h := g.pos
  have rn := tn.trans tr
  have extra : r ≤ 2*(D.index*s)+r := by
    have : 0 ≤ 2*(D.index*s) := by positivity
    linarith only [this]
  have l : ∀ j, Hold (V.restrict B) (2*(D.index*s)+r) (P.subgroupOf B) (J j) :=
    fun j => shift_hold sub i pop n c (k j) rn (by positivity)
  have size : (Nat.card (G ⧸ D):ℝ) ≤ 2*D.index := by rw [D.index_eq_card]; linarith
  obtain ⟨L,_,a,d,w⟩ := intersection (restrict_gen b tn g.size)
    (restrict_perfect (pop.trans i) p) (one_le_index D) size (tr.trans extra) (e.trans extra) J l
  apply normalize g (outside w) (by positivity)
  · exact (map_subgroupOf_eq_of_le (pop.trans i)).ge.trans (map_mono a)
  · refine le_trans (le_iInf (f := fun j => shift (f j) N) ?_) (test_core rep n)
    intro j
    exact map_le_iff_le_comap.mpr (d.trans (iInf_le J j))

theorem meet_normal [B.Normal] [Fintype D] (g : Generating V S s X) (p : ⁅P,P⁆ = P)
    (pB : P ≤ B) (i : B ≤ D) (c : Controlled V t B)
    (tn : 0 ≤ t) (d : Controlled V r D) (rn : 0 ≤ r)
    (a : Hold (V.restrict D) Y (P.subgroupOf D) (A.subgroupOf D)) (yn : 0 ≤ Y) :
    ∃ N : Subgroup G, Stable D N ∧ P ≤ N ∧ N ≤ B ∧ N ≤ A ∧
      Controlled V (overhead r X + (2*Y+2*t)) N := by
  obtain ⟨M,n,u,v,w⟩ := a
  have j := join (restrict_gen d rn g.size) w (inside c i) yn tn
  let K := ⁅M,B.subgroupOf D⁆
  have l : P.subgroupOf D ≤ K :=
    (restrict_perfect (pB.trans i) p).ge.trans (commutator_mono u (subgroupOf_mono _ pB))
  exact ⟨K.map D.subtype,stable,(map_subgroupOf_eq_of_le (pB.trans i)).ge.trans (map_mono l),
    map_le_iff_le_comap.mpr (commutator_le_right _ _),
    map_le_iff_le_comap.mpr ((commutator_le_left _ _).trans v),outside j⟩

end BabaiDiameter.Retention
