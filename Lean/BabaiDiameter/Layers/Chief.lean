import BabaiDiameter.Layers.Descent

/-! Minimal normal subgroups in quotients detect strict descent in an ambient group. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

structure Minimal (A : Subgroup G) : Prop where
  normal : A.Normal
  nonzero : A ≠ ⊥
  minimal : ∀ L : Subgroup G, L.Normal → L ≤ A → L ≠ ⊥ → A ≤ L

theorem section_minimal {N W : Subgroup G} [N.Normal] (n : W.Normal) (lt : N < W)
    (maximal : ∀ L : Subgroup G, L.Normal → L < W → N ≤ L → L ≤ N) :
    Minimal (W.map (QuotientGroup.mk' N)) := by
  let f := QuotientGroup.mk' N
  have onto : Function.Surjective f := QuotientGroup.mk'_surjective N
  have k : f.ker = N := QuotientGroup.ker_mk' _
  refine ⟨n.map _ onto,fun eq => lt.not_ge (by rwa [← k,← Subgroup.map_eq_bot_iff]),?_⟩
  intro L nl sub nz
  have le : L.comap f ≤ W := (comap_mono sub).trans
    (comap_map_eq_self (k.le.trans lt.le)).le
  apply Subgroup.map_le_iff_le_comap.mpr
  by_contra no
  have h : N ≤ L.comap f := by
    refine k.ge.trans ?_
    intro x hx
    rw [mem_comap,MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have q := maximal _ (nl.comap f) (lt_of_le_not_ge le no) h
  apply nz
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := onto y
  exact mem_bot.mpr (MonoidHom.mem_ker.mp (k.ge (q hy)))

theorem cuts_of_sections [Finite G] (J : Subgroup G)
    (all : ∀ (N : Subgroup G) [N.Normal] (A : Subgroup (G ⧸ N)), Minimal A →
      J.map (QuotientGroup.mk' N) ≤ centralizer (A : Set (G ⧸ N))) : Cuts J := by
  intro W n nz
  let T := {L : Subgroup G | L.Normal ∧ L < W}
  have ne : T.Nonempty := ⟨⊥,inferInstance,bot_lt_iff_ne_bot.mpr nz⟩
  obtain ⟨N,⟨nn,lt⟩,best⟩ := (Set.toFinite T).exists_maximal ne
  have m := section_minimal n lt (fun _ a b => best ⟨a,b⟩)
  have h := commutator_eq_bot_iff_le_centralizer.mpr (all N _ m)
  rw [← Subgroup.map_commutator,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at h
  exact lt_of_le_of_lt h lt


end BabaiDiameter.Layers
