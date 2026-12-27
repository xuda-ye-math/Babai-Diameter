import BabaiDiameter.Socle.Idempotent

/-! Multiplication identifies a centerless socle with the direct product of its simple factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

universe u
def Split (G : Type u) [Group G] : Prop :=
  ∃ (I : Type u) (_ : Finite I) (T : I → Type u) (_ : ∀ i, Group (T i))
    (_ : ∀ i, Finite (T i)) (_ : ∀ i, IsSimpleGroup (T i)),
      (∀ i, ¬ IsMulCommutative (T i)) ∧ Nonempty ((∀ i, T i) ≃* G)

theorem pairwise (G : Type*) [Group G] :
    Pairwise (fun A B : Atoms G => ∀ x y : G, x ∈ A.val → y ∈ B.val → Commute x y) := by
  intro A B ne x y hx hy
  exact (mem_centralizer_iff.mp (commute A.property B.property (mt Subtype.ext ne) hx) y hy).symm

theorem decompose [Finite G] (gen : soc G = ⊤) (cen : Subgroup.center G = ⊥) :
    Split G := by
  classical
  let I := Atoms G
  let T := fun i : I => ↥i.val
  let : Fintype I := Fintype.ofFinite _
  have simple' (i : I) : IsSimpleGroup (T i) := simple gen i.property
  have na (i : I) : ¬ IsMulCommutative (T i) := nonabelian gen cen i.property
  let f : (∀ i, T i) →* G := noncommPiCoprod (H:=fun i : I => i.val) (pairwise G)
  have onto : Function.Surjective f := MonoidHom.range_eq_top.mp
    (noncommPiCoprod_range.trans gen)
  have inj : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    funext i
    by_contra ne
    obtain ⟨y,hy⟩ := exists_ne (1:T i)
    have k := MonoidHom.mem_ker.mp (Sections.coordinate (T:=T) (na i) hx ne y)
    exact hy (Subtype.ext ((noncommPiCoprod_mulSingle
      (hcomm:=pairwise G) i y).symm.trans k))
  exact ⟨I,inferInstance,T,inferInstance,inferInstance,simple',na,
    ⟨MulEquiv.ofBijective f ⟨inj,onto⟩⟩⟩

theorem split_minimal [Finite G] (a : Layers.Minimal A) (na : ¬ IsMulCommutative A) :
    Split A := decompose (generated a) (center a na)

end BabaiDiameter.Socle
