import BabaiDiameter.FactorAction.Reduction

/-! The cost of specifying the destination and outer action of one coordinate. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

variable [Finite ι] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))

noncomputable def perm (q : G →* MulAut (∀ i, T i)) : G →* Equiv.Perm ι :=
  (permutation na).comp q

theorem fixes : perm na q x i = i ↔ Route (q x) i i := fixed_iff na

theorem same : perm na q x i = perm na q y i ↔ Route (q (x⁻¹*y)) i i := by
  rw [← fixes na,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

noncomputable def stabilizer (q : G →* MulAut (∀ i, T i)) (i : ι) : Subgroup G :=
  let : MulAction G ι := MulAction.compHom ι (perm na q)
  MulAction.stabilizer G i

theorem size (q : G →* MulAut (∀ i, T i)) (i : ι) :
    (stabilizer na q i).index ≤ Nat.card ι := by
  let : MulAction G ι := MulAction.compHom ι (perm na q)
  change (MulAction.stabilizer G i).index ≤ _
  rw [MulAction.index_stabilizer]
  exact Set.ncard_le_card _

theorem inner_le (q : G →* MulAut (∀ i, T i)) (i : ι) :
    atCoord q i ≤ stabilizer na q i := by
  rintro x ⟨z,h⟩
  change perm na q x i = i
  apply (fixes na).mpr
  intro u
  rw [h.eval]
  simp

include na in
theorem index_le [∀ i, Finite (T i)] (q : G →* MulAut (∀ i, T i)) (i : ι) :
    (atCoord q i).index ≤ (inn (T i)).index * Nat.card ι := by
  let D := stabilizer na q i
  let f := q.comp D.subtype
  have h : ∀ x : D, Route (f x) i i := fun x => (fixes na).mp x.property
  have eq : (atCoord q i).subgroupOf D = atCoord f i := rfl
  rw [← relIndex_mul_index (inner_le na q i)]
  exact Nat.mul_le_mul (show ((atCoord q i).subgroupOf D).index ≤ _ by
    rw [eq,coord_eq h]; exact index_inner _) (size na q i)

end BabaiDiameter.Records
