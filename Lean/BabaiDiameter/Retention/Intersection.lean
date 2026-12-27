import BabaiDiameter.Retention.Join

/-! A balanced commutator tree for intersecting an arbitrary family of stabilizers. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

variable [Finite G] [Finite ι]

theorem intersection (g : Generating V S s X) (p : ⁅P,P⁆ = P)
    (a : 1 ≤ Y) (m : (Nat.card ι : ℝ) ≤ 2*Y)
    (sm : s ≤ r) (en : overhead s X ≤ r) (D : ι → Subgroup G)
    (h : ∀ i, Hold V r P (D i)) : Hold V (64*Y^3*r) P (⨅ i, D i) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let L := fun T : Finset ι => ⨅ i ∈ T, D i
  let F := fun T : Finset ι => fun t : ℝ => Hold V t P (L T)
  have rn := g.pos.trans sm
  have start (T : Finset ι) (u : T.card ≤ 1) : F T r := by
    rcases T.eq_empty_or_nonempty with e|n
    · exact (full (P := P) (A := L T) g (by simp [L,e])).mono sm
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (u.antisymm n.card_pos)
    simpa [F,L,hi] using h i
  have step (U W : Finset ι) (t : ℝ) (l : r ≤ t) (x : F U t) (y : F W t) :
      F (U ∪ W) (8*t) := by
    apply (merge g p x y (rn.trans l) (en.trans l)).weaken
    apply le_iInf
    intro i
    apply le_iInf
    intro hi
    rcases Finset.mem_union.mp hi with hu|hw
    · exact inf_le_left.trans (iInf₂_le i hu)
    · exact inf_le_right.trans (iInf₂_le i hw)
  obtain ⟨t,l,q⟩ := Coordinates.all_indices start step rn a m
  exact (Hold.mono q l).weaken (le_iInf (fun i => iInf₂_le i (Finset.mem_univ i)))

end BabaiDiameter.Retention
