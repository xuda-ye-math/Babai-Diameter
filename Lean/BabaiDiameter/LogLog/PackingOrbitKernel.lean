import BabaiDiameter.LogLog.PackingOrbitReach
import BabaiDiameter.LogLog.PackingOrbitCover

/-! The action on components has a kernel of at most exponential order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Equiv Subgroup Depth.Normalizer Real Finset
variable {I : Type} [Fintype I] [DecidableEq I] {K H : Subgroup (Perm I)}
  {r : ℕ} {T : Finset I}

private theorem root_bound (stable : ∀ g ∈ H, ∀ z, g z ∈ block (network K r) z)
    (D : Finset I) (t : I) :
    remaining H D ≤ remaining H (insert t D) + (block (network K r) t).ncard := by
  rw [reveal H D t]
  apply add_le_add_right
  have inc : block (hold H D) t ⊆ block (network K r) t := by
    rintro _ ⟨g,hg,rfl⟩
    exact stable g hg.1 t
  have le := Nat.cast_le (α := ℝ) |>.mpr (Set.ncard_mono inc)
  linarith only [le,log_le_sub_one_of_pos (Nat.cast_pos.mpr (block_pos (hold H D) t))]

private theorem record_seed (trans : Transitive K) (least : Least K r)
    (sub : H ≤ K) (stable : ∀ g ∈ H, ∀ z, g z ∈ block (network K r) z)
    (dom : ∀ z, ∃ t ∈ T, Near K r z t) :
    log (Nat.card H) ≤ remaining H T + Fintype.card I + 3*log r * T.card := by
  let N := network K r
  let v (D : Finset I) := remaining H D + (reached N D).ncard
  have nn : 0 ≤ log r := log_nonneg (Nat.one_le_cast.mpr least.positive)
  have step (D : Finset I) (_ : ∅ ⊆ D) (dt : D ⊆ T) (ne : D ≠ T) :
      ∃ t ∈ T, t ∉ D ∧ v D ≤ v (insert t D) + 3*log r := by
    rcases grow_or_start trans least dom dt ne with near|fresh
    · obtain ⟨t,ht,out,x,hx,y,z,a,b,c⟩ := near
      refine ⟨t,ht,out,?_⟩
      unfold v
      rw [reached_insert]
      have le : ((reached N D).ncard:ℝ) ≤ (block N t ∪ reached N D).ncard :=
        Nat.cast_le.mpr (Set.ncard_mono Set.subset_union_right)
      linarith only [le,three_points sub hx a b c]
    · obtain ⟨t,ht,out,d⟩ := fresh
      refine ⟨t,ht,out,?_⟩
      unfold v N
      rw [reached_insert,Set.ncard_union_eq d,Nat.cast_add]
      linarith only [nn,root_bound stable D t]
  have first := charge v _ (by positivity) (empty_subset T) step
  have none : reached N ∅ = ∅ := by ext; simp [reached]
  have le : ((reached N T).ncard:ℝ) ≤ Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Set.ncard_le_card _)
  have zero : v ∅ = log (Nat.card H) := by simp [v,remaining,hold_empty,none]
  rw [zero] at first
  unfold v at first
  linarith only [first,le]

theorem kernel_bound (trans : Transitive K) (least : Least K r) (bad : ¬Rich K) :
    log (Nat.card (componentAction K r).ker) ≤ 20000*(Fintype.card I:ℝ) := by
  let H := (componentAction K r).ker.map K.subtype
  have sub : H ≤ K := map_subtype_le _
  have stable : ∀ g ∈ H, ∀ z, g z ∈ block (network K r) z :=
    fun _ h => action_kernel h
  obtain ⟨T,cost,dom,small⟩ := cover trans least bad
  have first := record_seed trans least sub stable dom
  have eq : Nat.card H = Nat.card (componentAction K r).ker :=
    card_map_of_injective K.subtype_injective
  rw [← eq]
  linarith only [first,rest sub T small,cost,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end BabaiDiameter.LogLog.Packing.Orbit
