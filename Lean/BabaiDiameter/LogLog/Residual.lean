import BabaiDiameter.LogLog.View

/-! A construction of the residual without a choice of composition series.
Take the join of the perfect subgroups with no nontrivial small quotient.
A minimal lift of any such subgroup has the same two properties. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Real
variable {G Q : Type*} [Group G] [Group Q] {B : ℝ} {H K D : Subgroup G}

structure Deep (B : ℝ) (D : Subgroup G) : Prop where
  perfect : ⁅D,D⁆ = D
  large : ∀ N : Subgroup G, D ≤ Subgroup.normalizer (N : Set G) →
    log (N.relIndex D : ℝ) ≤ B → D ≤ N

theorem Deep.map (d : Deep B D) (f : G →* Q) : Deep B (D.map f) := by
  refine ⟨by rw [← map_commutator,d.perfect],?_⟩
  intro N norm size
  rw [map_le_iff_le_comap] at norm ⊢
  apply d.large _ (norm.trans (le_normalizer_comap f))
  rwa [relIndex_comap]

def residual (B : ℝ) (H : Subgroup G) : Subgroup G :=
  ⨆ D : Subgroup G, ⨆ (_ : D ≤ H ∧ Deep B D), D

theorem Deep.le (d : Deep B D) (h : D ≤ H) : D ≤ residual B H :=
  le_iSup_of_le D (le_iSup_of_le ⟨h,d⟩ le_rfl)

theorem residual_le (B : ℝ) (H : Subgroup G) : residual B H ≤ H :=
  iSup_le fun _ => iSup_le fun hd => hd.1

theorem residual_mono (B : ℝ) (le : H ≤ K) : residual B H ≤ residual B K :=
  iSup_le fun _ => iSup_le fun hd => hd.2.le (hd.1.trans le)

variable [Finite G]

theorem rel_pos (H K : Subgroup G) : 0 < H.relIndex K :=
  Subgroup.index_pos (H := H.subgroupOf K)

theorem deep_residual (B : ℝ) (H : Subgroup G) : Deep B (residual B H) := by
  constructor
  · refine le_antisymm (commutator_le_self _) ?_
    refine iSup_le fun D => iSup_le fun hd => ?_
    exact hd.2.perfect.ge.trans (commutator_mono (hd.2.le hd.1) (hd.2.le hd.1))
  intro N norm size
  refine iSup_le fun D => iSup_le fun hd => ?_
  have sub := hd.2.le hd.1
  apply hd.2.large N (sub.trans norm)
  exact (log_le_log (Nat.cast_pos.mpr (rel_pos _ _))
    (Nat.cast_le.mpr (relIndex_le_of_le_right sub (rel_pos _ _).ne'))).trans size

theorem residual_idem (B : ℝ) (H : Subgroup G) :
    residual B (residual B H) = residual B H :=
  le_antisymm (residual_le ..) ((deep_residual B H).le le_rfl)

theorem deep_iff : Deep B D ↔ residual B D = D :=
  ⟨fun d => le_antisymm (residual_le ..) (d.le le_rfl),fun e => e ▸ deep_residual B D⟩

theorem Deep.lift [Finite Q] {T : Subgroup Q} (d : Deep B T)
    (f : G →* Q) (le : T ≤ H.map f) :
    ∃ A : Subgroup G, A ≤ H ∧ A.map f = T ∧ Deep B A := by
  let C := {A : Subgroup G | A ≤ H ∧ T ≤ A.map f}
  obtain ⟨A,ha,hmin⟩ := (Set.toFinite C).exists_minimal (show C.Nonempty from ⟨H,le_rfl,le⟩)
  have minimal {L : Subgroup G} (sub : L ≤ A) (full : T ≤ L.map f) : A ≤ L :=
    hmin ⟨sub.trans ha.1,full⟩ sub
  have eq : A.map f = T := by
    refine le_antisymm (map_le_iff_le_comap.mpr ?_) ha.2
    apply le_trans (minimal (inf_le_left (a:=A) (b:=T.comap f)) ?_) inf_le_right
    intro y hy
    obtain ⟨x,hx,rfl⟩ := ha.2 hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  refine ⟨A,ha.1,eq,⟨le_antisymm (commutator_le_self _) (minimal (commutator_le_self _) ?_),?_⟩⟩
  · rw [map_commutator,eq,d.perfect]
  intro N norm size
  let L := N ⊓ A
  have sub : L ≤ A := inf_le_right
  have nm : A ≤ Subgroup.normalizer (L : Set G) :=
    (le_inf norm le_normalizer).trans inf_normalizer_le_normalizer_inf
  have n : T ≤ Subgroup.normalizer (L.map f : Set Q) := by
    rw [← eq]
    exact (map_mono nm).trans (le_normalizer_map f)
  have sm : log ((L.map f).relIndex T : ℝ) ≤ B := by
    rw [← eq,← relIndex_comap]
    have r : (comap f (L.map f)).relIndex A ≤ L.relIndex A :=
      relIndex_le_of_le_left (le_comap_map _ _) (rel_pos _ _).ne'
    rw [show L = N ⊓ A from rfl,inf_relIndex_right] at r
    exact (log_le_log (Nat.cast_pos.mpr (rel_pos _ _)) (Nat.cast_le.mpr r)).trans size
  exact (minimal sub (d.large _ n sm)).trans inf_le_left

theorem residual_map [Finite Q] (B : ℝ) (H : Subgroup G) (f : G →* Q) :
    (residual B H).map f = residual B (H.map f) := by
  refine le_antisymm (((deep_residual B H).map f).le (map_mono (residual_le ..))) ?_
  obtain ⟨A,sub,eq,deep⟩ := (deep_residual B _).lift f (residual_le B (H.map f))
  exact eq.ge.trans (map_mono (deep.le sub))

end BabaiDiameter.LogLog
