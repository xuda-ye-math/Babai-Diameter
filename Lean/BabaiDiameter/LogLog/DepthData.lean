import BabaiDiameter.Layers.Controlled

/-! Balanced commutators in a group, and the successive centralizers
used when testing one leaf against its siblings. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Layers
open scoped commutatorElement
variable {G : Type} [Group G]

def values (S : Set G) : ℕ → Set G
  | 0 => S
  | i + 1 => {x | ∃ a ∈ values S i, ∃ b ∈ values S i, ⁅a,b⁆ = x}

def derived (L : Subgroup G) : ℕ → Subgroup G
  | 0 => L
  | i + 1 => ⁅derived L i,derived L i⁆

inductive Test (F : Finset G) (P : ℝ) : ℕ → Subgroup G → Prop
  | start : Test F P 0 ⊥
  | further {i : ℕ} {H : Subgroup G} (prev : Test F P i H)
      (L : Subgroup G) (normal : L.Normal) (ctl : Controlled (wordBalls F) (P^10) L)
      (K : Subgroup G) (nk : K.Normal) (eq : ∀ x, x ∈ K ↔ ∀ y ∈ L, ⁅x,y⁆ ∈ H) :
      Test F P (i+1) K

def Limit (F : Finset G) (P : ℝ) (m J : ℕ) :=
  ∀ (i : ℕ), i ≤ J → ∀ C : Subgroup G, Test F P i C →
    ∀ x y : Fin m → G, (∀ j, x j ∈ ball F (P^16) ∧ y j ∈ ball F (P^16)) →
      (∀ j, ⁅x j,y j⁆ ∉ C) → (∀ j k, j < k → ⁅x j,y k⁆ ∈ C) → False

end BabaiDiameter.LogLog.Depth
