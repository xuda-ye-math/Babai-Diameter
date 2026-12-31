import BabaiDiameter.LogLog.DepthFinish

/-! Pointwise stabilizers and the logarithmic cost of specifying the
image of a new point after the images on a set are known. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Subgroup Equiv Real Depth.Normalizer
variable {I : Type} {K H : Subgroup (Perm I)} {x y : I} {S T : Finset I}

def hold (K : Subgroup (Perm I)) (S : Finset I) : Subgroup (Perm I) where
  carrier := {g | g ∈ K ∧ ∀ i ∈ S, g i = i}
  one_mem' := ⟨K.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    intro g h a b
    exact ⟨K.mul_mem a.1 b.1,fun i hi => by rw [Perm.mul_apply,b.2 i hi,a.2 i hi]⟩
  inv_mem' := by
    intro g a
    exact ⟨K.inv_mem a.1,fun i hi => Perm.inv_eq_iff_eq.mpr (a.2 i hi).symm⟩

theorem mem_hold {g : Perm I} : g ∈ hold K S ↔ g ∈ K ∧ ∀ i ∈ S, g i = i := Iff.rfl

theorem hold_le (K : Subgroup (Perm I)) (S : Finset I) : hold K S ≤ K :=
  fun _ h => h.1

theorem hold_mono (h : H ≤ K) (sub : S ⊆ T) : hold H T ≤ hold K S :=
  fun _ a => ⟨h a.1,fun z hz => a.2 z (sub hz)⟩

theorem hold_empty (K : Subgroup (Perm I)) : hold K ∅ = K :=
  le_antisymm (hold_le ..) (fun _ h => ⟨h,by simp⟩)

theorem hold_single {g : Perm I} : g ∈ hold K {x} ↔ g ∈ K ∧ g x = x := by
  simp [mem_hold]

theorem hold_insert [DecidableEq I] (K : Subgroup (Perm I)) (S : Finset I) (x : I) :
    hold K (insert x S) = hold (hold K S) {x} := by
  ext g
  rw [hold_single,mem_hold,mem_hold,Finset.forall_mem_insert]
  tauto

theorem block_mul (K : Subgroup (Perm I)) (x : I) :
    (block K x).ncard * Nat.card (hold K {x}) = Nat.card K := by
  have eq : block K x = MulAction.orbit K x := by
    ext z
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g,hg,e⟩ => ⟨⟨g,hg⟩,e⟩,fun ⟨g,e⟩ => ⟨g.val,g.property,e⟩⟩
  have map : hold K {x} = (MulAction.stabilizer K x).map K.subtype := by
    ext g
    rw [hold_single,mem_map]
    exact ⟨fun ⟨hg,e⟩ => ⟨⟨g,hg⟩,e,rfl⟩,fun ⟨u,hu,e⟩ => e ▸ ⟨u.property,hu⟩⟩
  rw [eq,← MulAction.index_stabilizer,map,card_map_of_injective K.subtype_injective,index_mul_card]

variable [Finite I]

theorem block_pos (K : Subgroup (Perm I)) (x : I) : 0 < (block K x).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,Depth.Normalizer.refl K x⟩

theorem block_le (h : H ≤ K) (x : I) : (block H x).ncard ≤ (block K x).ncard := by
  apply Set.ncard_mono
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,h hg,rfl⟩

theorem log_block (K : Subgroup (Perm I)) (x : I) :
    log (Nat.card K) = log ((block K x).ncard:ℝ) + log (Nat.card (hold K {x})) := by
  rw [← block_mul K x,Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr (block_pos K x)).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem log_le {H K : Subgroup (Perm I)} (h : H ≤ K) :
    log (Nat.card H) ≤ log (Nat.card K) :=
  log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (inclusion_injective h)))

end BabaiDiameter.LogLog.Packing.Orbit
