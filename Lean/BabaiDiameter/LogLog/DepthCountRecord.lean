import BabaiDiameter.LogLog.DepthCountPoint
import BabaiDiameter.LogLog.DepthCode

/-! Add one common image to two nonempty cells. Every pair of compatible
realizations of the new records agrees on the new entry. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Finset

namespace Eliminate

variable {α J : Type} [DecidableEq J] {r i t d n : ℕ}
  {σ : α → Equiv.Perm J} {E : Finset α}

abbrev Match (σ : α → Equiv.Perm J) (E : Finset α) (u v : List (J × J)) (h : J) :=
  ∃ x ∈ cell σ E u, ∃ y ∈ cell σ E v, σ x h = σ y h

theorem enter {u : List (J × J)} {h k : J} {x : α} :
    x ∈ cell σ E ((h,k)::u) ↔ x ∈ cell σ E u ∧ σ x h = k := by
  simp only [mem_cell,List.forall_mem_cons]
  tauto

theorem extend {u v : List (J × J)} (hu : (cell σ E u).Nonempty) (hv : (cell σ E v).Nonempty)
    (h : J) (D : Prop) [Decidable D] (ok : D → Match σ E u v h) :
    ∃ u' v' : List (J × J),
      u'.length ≤ u.length + (if D then 1 else 0) ∧
      v'.length ≤ v.length + (if D then 1 else 0) ∧
      (cell σ E u').Nonempty ∧ (cell σ E v').Nonempty ∧
      cell σ E u' ⊆ cell σ E u ∧ cell σ E v' ⊆ cell σ E v ∧
      (D → ∀ x ∈ cell σ E u', ∀ y ∈ cell σ E v', σ x h = σ y h) := by
  by_cases test : D
  · obtain ⟨x,hx,y,hy,e⟩ := ok test
    refine ⟨(h,σ x h)::u,(h,σ x h)::v,by simp [test],by simp [test],
      ⟨x,enter.mpr ⟨hx,rfl⟩⟩,⟨y,enter.mpr ⟨hy,e.symm⟩⟩,
      fun _ k => (enter.mp k).1,fun _ k => (enter.mp k).1,?_⟩
    intro _ x' hx' y' hy'
    exact (enter.mp hx').2.trans (enter.mp hy').2.symm
  exact ⟨u,v,by simp [test],by simp [test],hu,hv,Subset.refl _,Subset.refl _,
    fun h => (test h).elim⟩

abbrev Leaf (r i : ℕ) := Bits r × Bits i

abbrev Records (r i : ℕ) (J : Type) := Leaf r i → List (J × J)

def region (i t : ℕ) (q : Bits r) : Finset (Leaf r i) :=
  (univ.filter fun z => distance q z < t) ×ˢ univ

theorem mem_region {l : Leaf r i} {q : Bits r} : l ∈ region i t q ↔ distance q l.1 < t := by
  simp [region]

theorem card_region (i t : ℕ) (q : Bits r) :
    (region i t q).card = (univ.filter fun z => distance q z < t).card * 2^i := by
  rw [region,card_product,card_univ]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

def Realizes (σ : α → Equiv.Perm J) (E : Finset α) (g : Leaf r i → Equiv.Perm J)
    (t : ℕ) (a b : Records r i J) (Z : Finset (Equiv.Perm J)) : Prop :=
  ∀ x y : Leaf r i → α, (∀ l, x l ∈ cell σ E (a l)) → (∀ l, y l ∈ cell σ E (b l)) →
    ∃ z ∈ Z, ∀ h : J, ∀ q : Bits r,
      (∀ l : Leaf r i, distance q l.1 < t →
        σ (x l) ((g l)⁻¹ h) = σ (y l) ((g l)⁻¹ h)) → z h = h

variable {g : Leaf r i → Equiv.Perm J} {a b : Records r i J} {Z : Finset (Equiv.Perm J)}

theorem Realizes.nonempty (realize : Realizes σ E g t a b Z)
    (ne : ∀ l, (cell σ E (a l)).Nonempty ∧ (cell σ E (b l)).Nonempty) :
    Z.Nonempty := by
  choose x hx using fun l => (ne l).1
  choose y hy using fun l => (ne l).2
  obtain ⟨z,hz,_⟩ := realize x y hx hy
  exact ⟨z,hz⟩

theorem Realizes.restrict (realize : Realizes σ E g t a b Z)
    {a' b' : Records r i J} (sa : ∀ l, cell σ E (a' l) ⊆ cell σ E (a l))
    (sb : ∀ l, cell σ E (b' l) ⊆ cell σ E (b l))
    (q : Bits r) (h : J)
    (agree : ∀ l, distance q l.1 < t → ∀ x ∈ cell σ E (a' l), ∀ y ∈ cell σ E (b' l),
      σ x ((g l)⁻¹ h) = σ y ((g l)⁻¹ h)) :
    Realizes σ E g t a' b' (retain Z h) := by
  intro x y hx hy
  obtain ⟨z,hz,test⟩ := realize x y (fun l => sa l (hx l)) (fun l => sb l (hy l))
  exact ⟨z,mem_filter.mpr ⟨hz,test h q (fun l hl => agree l hl _ (hx l) _ (hy l))⟩,test⟩

end Eliminate
end BabaiDiameter.LogLog.Depth
