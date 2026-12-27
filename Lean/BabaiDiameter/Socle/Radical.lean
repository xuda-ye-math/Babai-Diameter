import BabaiDiameter.Socle.Product

/-! Choosing a soluble normal subgroup whose quotient has no nontrivial soluble normal subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

def Reduced (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥

theorem above {p : G →* H} [Group.IsSolvable p.ker] (A : Subgroup H)
    [Group.IsSolvable A] : Group.IsSolvable (A.comap p) := by
  let f := (p.comp (A.comap p).subtype).codRestrict A (fun x => x.property)
  have l : p.ker ≤ A.comap p := by
    intro x hx
    rw [mem_comap,MonoidHom.mem_ker.mp hx]
    exact A.one_mem
  apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion l) f
  rw [inclusion_range]
  intro x hx
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))

theorem radical (G : Type*) [Group G] [Finite G] :
    ∃ (N : Subgroup G) (_ : N.Normal), Group.IsSolvable N ∧ Reduced (G ⧸ N) := by
  let S := {A : Subgroup G | A.Normal ∧ Group.IsSolvable A}
  have init : (⊥ : Subgroup G) ∈ S := ⟨inferInstance,inferInstance⟩
  obtain ⟨N,⟨n,s⟩,maximal⟩ := (Set.toFinite S).exists_maximal ⟨_,init⟩
  refine ⟨N,n,s,?_⟩
  intro A a b
  let p := QuotientGroup.mk' N
  have ker : p.ker = N := QuotientGroup.ker_mk' _
  have : Group.IsSolvable p.ker := ker.symm ▸ s
  have m : A.comap p ∈ S := ⟨a.comap p,above A⟩
  have l : N ≤ A.comap p := by
    intro x hx
    rw [mem_comap,MonoidHom.mem_ker.mp (ker.ge hx)]
    exact A.one_mem
  rw [← map_comap_eq_self_of_surjective (f:=p) (QuotientGroup.mk'_surjective N) A]
  rw [Subgroup.map_eq_bot_iff]
  exact (maximal m l).trans ker.ge

theorem Reduced.nonabelian (r : Reduced G) (a : Layers.Minimal A) :
    ¬ IsMulCommutative A := fun c =>
  a.nonzero (r A a.normal (Group.isSolvable_of_comm (fun x y => Subtype.ext
    (mem_centralizer_iff.mp (le_centralizer_iff_isMulCommutative.mpr c y.property) _ x.property))))

end BabaiDiameter.Socle
