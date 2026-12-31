import BabaiDiameter.LogLog.BridgeComplex
import BabaiDiameter.LogLog.BridgeRecover
import BabaiDiameter.LogLog.CentralStep

/-! A real road at a stalled stage and the unsaturated-ball lower bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN Matrix
open scoped Classical

namespace Bridge

structure Active {s : Scales} (x : Stage s) where
  N : Scale
  R : N.R = (s.R:ℝ)
  m : N.m = s.m
  small : N.J ≤ x.base
  U : x.f.Q →* (E (Fintype.card x.f.I) ≃ₗᵢ[ℝ] E (Fintype.card x.f.I))
  v : (x.f.I → ℝ) ≃ E (Fintype.card x.f.I)
  norm : ∀ a b, ‖v a - v b‖ = l2Norm (a-b)
  motion_eq : ∀ g a, ‖U g (v a) - v a‖ = motion (x.f.view.action g) a
  p : Road N U (v x.v) x.base

namespace Active
variable {G : Type} [Group G] (V : BallSystem G) {r : ℝ}

theorem outside (rp : 0 < r) (gen : Admissible (V.sets r))
    (miss : ¬ ∀ z, z ∈ V.sets (2*r)) :
    ∃ g ∈ V.sets (3*r), g ∉ V.sets (2*r) := by
  by_contra! h
  have step (a : G) (ha : a ∈ V.sets r) (b : G) (hb : b ∈ V.sets (2*r)) :
      a*b ∈ V.sets (2*r) :=
    h _ (V.mono (by linarith only : r+2*r ≤ 3*r)
      (V.mul rp.le (by positivity) ha hb))
  apply miss
  intro z
  have hz : z ∈ Subgroup.closure (V.sets r : Set G) := by rw [gen.generates]; trivial
  exact Subgroup.closure_induction_left (p := fun z _ => z ∈ V.sets (2*r))
    (V.one (by positivity)) (fun a ha b _ => step a ha b)
    (fun a ha b _ => step _ (V.inv ha) b) hz

theorem doubling (rp : 0 < r) (gen : Admissible (V.sets r))
    (miss : ¬ ∀ z, z ∈ V.sets (2*r)) {t : ℝ} (room : 4*r ≤ t) :
    2*(V.sets r).card ≤ (V.sets t).card := by
  obtain ⟨g,hg,notin⟩ := outside V rp gen miss
  let A := V.sets r
  let B := A.image (fun a => g*a)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro b hb mem
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
    apply notin
    have h := V.mul rp.le rp.le hb (V.inv ha)
    rwa [mul_inv_cancel_right,←two_mul] at h
  have sub : A ∪ B ⊆ V.sets t := by
    intro b hb
    rcases Finset.mem_union.mp hb with h|h
    · exact V.mono (by linarith only [room,rp] : r ≤ t) h
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact V.mono (by linarith only [room] : 3*r+r ≤ t)
        (V.mul (by positivity) rp.le hg ha)
  have b := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,show B.card = A.card from
    Finset.card_image_of_injective A (mul_right_injective g),←two_mul] at b
  exact b

end Active
end Bridge

end BabaiDiameter.LogLog
