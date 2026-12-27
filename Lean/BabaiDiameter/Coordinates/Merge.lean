import BabaiDiameter.Coordinates.Balanced
import BabaiDiameter.Coordinates.Intersection

/-! Isolating a nontrivial coordinate at polynomial cost in the logarithmic order. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]
variable {F : BallSystem (∀ i, T i)} {v₁ v₂ : ∀ i, T i}
  [∀ i, IsSimpleGroup (T i)]

def Alive (F : BallSystem (∀ i, T i)) (i : ι) (A : Finset ι) (t : ℝ) : Prop :=
  ∃ v ∈ F.sets t, v i ≠ 1 ∧ ∀ j ∈ A, i ≠ j → v j = 1

theorem merge [DecidableEq ι] (na : ¬ IsMulCommutative (T i))
    (size : log (Nat.card (∀ i, T i)) ≤ X)
    (gen : Subgroup.closure (F.sets s : Set (∀ i, T i)) = ⊤) (sn : 0 ≤ s)
    (fit : ⌈2*X⌉₊*s ≤ t) {A B : Finset ι} (a : Alive F i A t) (b : Alive F i B t) :
    Alive F i (A ∪ B) (8*t) := by
  obtain ⟨x,p,u,ha⟩ := a
  obtain ⟨y,q,v,hb⟩ := b
  obtain ⟨g,z,m⟩ := keep na size gen sn u v
  have tn : 0 ≤ t := le_trans (by positivity) fit
  have l := F.conjugate tn tn (F.mono fit z) q
  have c := F.commutator tn (by positivity) p l
  refine ⟨_,F.mono (by linarith : 2*t+2*(2*t+t) ≤ 8*t) c,m,fun j p e => ?_⟩
  exact kill g ((mem_union.mp p).imp (fun b => ha _ b e) (fun b => hb _ b e))

theorem combine [DecidableEq ι] (na : ¬ IsMulCommutative (T i))
    (size : log (Nat.card (∀ i, T i)) ≤ X) (big : 1 ≤ X) (count : (Nat.card ι:ℝ) ≤ 2*X)
    (gen : Subgroup.closure (F.sets s : Set (∀ i, T i)) = ⊤) (sn : 0 ≤ s) (tn : 0 ≤ t)
    (fit : ⌈2*X⌉₊*s ≤ t) (start : ∀ j, ∃ v ∈ F.sets t, v i ≠ 1 ∧ (i ≠ j → v j = 1)) :
    ∃ z : T i, z ≠ 1 ∧ Pi.mulSingle i z ∈ F.sets (64*X^3*t) := by
  let : Fintype ι := Fintype.ofFinite _
  have leaf (A : Finset ι) (small : A.card ≤ 1) : Alive F i A t := by
    by_cases ne : A.Nonempty
    · obtain ⟨j,hj⟩ := ne
      obtain ⟨x,p,l,b⟩ := start j
      exact ⟨x,p,l,fun k a => (card_le_one.mp small j hj k a) ▸ b⟩
    obtain ⟨x,p,l,_⟩ := start i
    exact ⟨x,p,l,fun k m => (ne ⟨k,m⟩).elim⟩
  obtain ⟨r,l,x,m,n,p⟩ := all_indices leaf
    (fun _ _ _ u => merge na size gen sn (fit.trans u)) tn big count
  have e : Pi.mulSingle i (x i) = x := by
    funext j
    by_cases a : j = i
    · subst j; rw [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne a,p j (mem_univ j) (Ne.symm a)]
  exact ⟨x i,n,by rw [e]; exact F.mono l m⟩

end BabaiDiameter.Coordinates
