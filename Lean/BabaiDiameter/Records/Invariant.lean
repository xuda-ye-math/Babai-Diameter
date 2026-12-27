import BabaiDiameter.Records.Coordinate

/-! Recording one permutation and the component automorphisms on an invariant subset. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

variable [Finite ι] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))

def Invariant (q : G →* MulAut (∀ i, T i)) (M : Set ι) : Prop :=
  ∀ x i, perm na q x i ∈ M ↔ i ∈ M

abbrev Table (T : ι → Type*) [∀ i, Group (T i)] (M : Set ι) :=
  Equiv.Perm M × (∀ i : M, MulAut (T i))

theorem table (inv : Invariant na q M) :
    ∃ f : G → Table T M, ∀ x y, f x = f y → ∀ i ∈ M, Equal q i x y := by
  let p := fun x => (perm na q x).subtypePerm (p:=fun i => i ∈ M) (inv x)
  let w := representative p
  have r (x : G) (i : M) : Route (q ((w x)⁻¹*x)) i.val i.val := by
    apply (same na).mp
    exact congrArg (fun z : Equiv.Perm M => (z i).val) (chosen p x)
  refine ⟨fun x => (p x,fun i => (r x i).iso),fun x y e i hi => ?_⟩
  let j : M := ⟨i,hi⟩
  have a : w x = w y := congr_rep (congrArg Prod.fst e)
  have b : (r x j).iso = (r y j).iso := congrArg (fun z : Table T M => z.2 j) e
  apply relative (r x j)
  intro v
  have t := DFunLike.congr_fun b (v j)
  rw [Route.eval,Route.eval] at t
  exact t.trans (by rw [a])

variable [∀ i, Finite (T i)]

theorem record (inv : Invariant na q M) (I : Set ι)
    (sn : 0 ≤ s) (le : s+s ≤ t) (sub : S ⊆ V.sets s) :
    ∃ f : S → Table T M × (∀ i : I, Code V q t i),
    ∀ x y, f x = f y → ∀ i ∈ I ∪ M, Equal q i x.val y.val := by
  obtain ⟨a,h⟩ := table na inv
  choose b k using fun i : I => coordinate i.val q sn le sub
  refine ⟨fun x => (a x.val,fun i => b i x),fun x y e i hi => ?_⟩
  rcases hi with u|u
  · exact k ⟨i,u⟩ _ _ (congrFun (congrArg Prod.snd e) ⟨i,u⟩)
  exact h _ _ (congrArg Prod.fst e) i u

end BabaiDiameter.Records
