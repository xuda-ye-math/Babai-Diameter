import BabaiDiameter.Sections.Retain

/-! A short perfect central extension from pairwise commutator witnesses. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

variable {A : Subgroup P} {C : Subgroup G} [Group.IsPerfect A]

def Witness (V : BallSystem G) (q : G →* P) (A : Subgroup P) (C : Subgroup G) (r : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ x ∈ V.sets r, ∃ y ∈ V.sets r,
    q x = a ∧ q y = b ∧ ⁅x,y⁆ ∈ C

theorem Witness.short [Finite A] (w : Witness V q A C r) (rn : 0 ≤ r)
    (size : log (Nat.card A) ≤ X) (large : 16 ≤ Y) (le : X ≤ Y) :
    Short V q A C (r*Y^3) := by
  have h (a b : A) : ∃ u ∈ V.sets (2*r+2*r), u ∈ C ∧ q u = A.subtype ⁅a,b⁆ := by
    obtain ⟨x,hx,y,hy,f,g,c⟩ := w _ a.property _ b.property
    refine ⟨⁅x,y⁆,V.commutator rn rn hx hy,c,?_⟩
    rw [map_commutatorElement,map_commutatorElement,f,g]
    rfl
  intro a ha
  obtain ⟨u,hu,m,e⟩ := Width.commutators (p:=q) (e:=A.subtype) (V:=V) (D:=C)
    (by positivity) size h ⟨a,ha⟩
  exact ⟨u,V.mono (Width.central_cost rn large le) hu,m,e⟩

structure Cover (V : BallSystem G) (q : G →* P) (A : Subgroup P) (r : ℝ)
    (D : Subgroup G) : Prop where
  image : D.map q = A
  perfect : Group.IsPerfect D
  central : Central q D
  short : ∀ x ∈ D, x ∈ V.sets r

end BabaiDiameter.Sections
