import BabaiDiameter.LogLog.FrozenOrbitAction

/-! Characters on one normal subgroup throughout the induction. The radius
is indexed by the number of rounds still available. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
noncomputable section

structure Profile (C : Subgroup G) (l : G → ℝ) (Z : ℕ) where
  chars : Set (Additive C →+ AddCircle (1:ℝ))
  test : ∀ x, (∀ χ ∈ chars, ‖χ x‖ < 1/8) → l x.toMul.val ≤ (Z:ℝ)^276

def reach (Z j : ℕ) : ℝ := j*(Z:ℝ)^110

def Short (B : Subgroup G) (l : G → ℝ) (Z : ℕ) : Prop :=
  ∀ x : Additive B, l x.toMul.val ≤ (Z:ℝ)^276

def Profile.Separates (p : Profile C l Z) : Prop :=
  ∀ x, (∀ χ ∈ p.chars, χ x = 0) → x = 0

variable [C.Normal] {p : Profile C l Z} {inc : B ≤ C}

def pull (inc : B ≤ C) (g : G) : Additive B →+ Additive C :=
  (orbitAction C g).comp (MonoidHom.toAdditive (Subgroup.inclusion inc))

theorem pull_value (inc : B ≤ C) (g : G) (x : Additive B) :
    (pull inc g x).toMul.val = g⁻¹*x.toMul.val*g :=
  orbitAction_value _ _

theorem pull_one (inc : B ≤ C) (x : Additive B) :
    (pull inc 1 x).toMul.val = x.toMul.val := by simp [pull_value]

def Profile.Tiny (p : Profile C l Z) (inc : B ≤ C) (x : Additive B) (s : ℝ) : Prop :=
  ∀ χ ∈ p.chars, ∀ g, l g ≤ s → ‖χ (pull inc g x)‖ ≤ (Z:ℝ)⁻¹^40

def Profile.Ready (p : Profile C l Z) (inc : B ≤ C) (j : ℕ) : Prop :=
  Short B l Z ∨ (p.Separates ∧ ∃ X : Set (Additive B), AddSubgroup.closure X = ⊤ ∧
    (∀ x ∈ X, l x.toMul.val ≤ (Z:ℝ)^277) ∧ ∀ x ∈ X, p.Tiny inc x (reach Z j))

def Profile.Selected (p : Profile C l Z) (inc : B ≤ C) (j : ℕ) (y : Additive B) : Prop :=
  Short B l Z ∨ (p.Separates ∧ p.Tiny inc y (reach Z j + (Z:ℝ)^4))

def Profile.restrictions (p : Profile C l Z) (inc : B ≤ C) (j : ℕ) :
    Set (Additive B →+ AddCircle (1:ℝ)) :=
  {χ | ∃ ψ ∈ p.chars, ∃ g, l g ≤ reach Z j + (Z:ℝ)^4 ∧ ψ.comp (pull inc g) = χ}

theorem Profile.Ready.witness [Nontrivial B] (large : 10^10 ≤ Z) (h : p.Ready inc j) :
    ∃ x : Additive B, x ≠ 0 ∧ l x.toMul.val ≤ (Z:ℝ)^277 := by
  rcases h with short | ⟨_,X,gen,cost,_⟩
  · obtain ⟨x,hx⟩ := exists_ne (0 : Additive B)
    exact ⟨x,hx,(short x).trans (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ Z by omega)) (by decide))⟩
  · by_contra no
    have sub : AddSubgroup.closure X ≤ ⊥ := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      exact AddSubgroup.mem_bot.mpr (by by_contra ne; exact no ⟨x,ne,cost x hx⟩)
    rw [gen] at sub
    exact top_ne_bot (le_antisymm sub bot_le)

end
end BabaiDiameter.LogLog.Frozen
