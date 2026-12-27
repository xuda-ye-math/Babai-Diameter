import BabaiDiameter.Records.Total

/-! Transport of isolated lifts along the orbits of the simple factors. -/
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

omit [∀ i, Finite (T i)] in
theorem route (q : G →* MulAut (∀ i, T i)) (x : G) (i : ι) :
    Route (q x) i (perm na q x i) := dest_route na (q x) i

variable [DecidableEq ι]

omit [∀ i, Finite (T i)] in
theorem single (x : G) (q : G →* MulAut (∀ i, T i)) (i : ι) (v : T i) :
    q x (Pi.mulSingle i v) = Pi.mulSingle (perm na q x i) ((route na q x i).iso v)
      := by
  funext k
  by_cases e : k = perm na q x i
  · subst k
    rw [Pi.mulSingle_eq_same]
    have h := (route na q x i).eval (Pi.mulSingle i v)
    rw [Pi.mulSingle_eq_same] at h
    exact h.symm
  · rw [Pi.mulSingle_eq_of_ne e]
    obtain ⟨l,rfl⟩ := (perm na q x).surjective k
    exact (route na q x l _).mpr (Pi.mulSingle_eq_of_ne
      (show l ≠ i from fun t => e (congrArg _ t)) v)

end BabaiDiameter.Visible
