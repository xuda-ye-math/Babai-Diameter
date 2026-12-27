import BabaiDiameter.Visible.Product

/-! Passing from short inner actions to a subgroup quotient with soluble kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Visible
open Subgroup FactorAction Coordinates Records Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G ι : Type*} [Group G] {V : BallSystem G} {s t r X L : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  (na : ∀ i, ¬ IsMulCommutative (T i))

variable {H K : Type*} [Group H] [Group K]

def Lifted (V : BallSystem G) (r : ℝ) (H : Type*) [Group H] : Prop :=
  ∃ (B : Subgroup G) (f : B →* H), Group.IsSolvable f.ker ∧
    ∀ x : H, ∃ y : B, y.val ∈ V.sets r ∧ f y = x

theorem Lifted.mono (h : Lifted V r H) (l : r ≤ t) : Lifted V t H := by
  obtain ⟨D,f,k,u⟩ := h
  refine ⟨D,f,k,fun x => ?_⟩
  obtain ⟨y,m,e⟩ := u x
  exact ⟨y,V.mono l m,e⟩

theorem Lifted.restrict (h : Lifted V r H) :
    ∃ (D : Subgroup G) (f : D →* H), Group.IsSolvable f.ker ∧
      ∀ [Fintype D], Lifts.Lift (V.restrict D) r f := by
  obtain ⟨D,f,k,u⟩ := h
  refine ⟨D,f,k,fun x => ?_⟩
  obtain ⟨y,m,e⟩ := u x
  exact ⟨y,V.mem_restrict.mpr m,e⟩

theorem lifted {φ : G →* K} [Group.IsSolvable φ.ker] {e : H →* K}
    (inj : Function.Injective e) (h : ∀ x : H, ∃ y ∈ V.sets r, φ y = e x) :
    Lifted V r H := by
  let B := e.range.comap φ
  let a := MonoidHom.ofInjective inj
  let f : B →* H := a.symm.toMonoidHom.comp (φ.subgroupComap e.range)
  have eq (y : B) : e (f y) = φ y.val :=
    congrArg Subtype.val (a.apply_symm_apply (φ.subgroupComap e.range y))
  have sub : f.ker.map B.subtype ≤ φ.ker := by
    rintro _ ⟨y,m,rfl⟩
    exact MonoidHom.mem_ker.mpr ((eq y).symm.trans (by rw [MonoidHom.mem_ker.mp m,map_one]))
  let b := B.subtype.comp f.ker.subtype
  let p : f.ker →* φ.ker := b.codRestrict _ fun z => sub ⟨_,z.property,rfl⟩
  have u : Function.Injective p := fun _ _ t => Subtype.ext (Subtype.ext (congrArg (fun x : φ.ker => x.val) t))
  refine ⟨B,f,Group.isSolvable_of_isSolvable_injective u,fun x => ?_⟩
  obtain ⟨y,m,t⟩ := h x
  let z : B := ⟨y,show φ y ∈ e.range from ⟨x,t.symm⟩⟩
  exact ⟨z,m,inj ((eq z).trans t)⟩

end BabaiDiameter.Visible
