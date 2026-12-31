import BabaiDiameter.LogLog.FrozenChoice
import BabaiDiameter.LogLog.FrozenQuotient
import BabaiDiameter.Layers.Central
import BabaiDiameter.Layers.Sparse

/-! Short paired words fixing a designated set of points. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Frozen
open Subgroup Vtlean.NonVN
open scoped commutatorElement

variable {F I : Type} [Group F] {S : Finset (F × Equiv.Perm I)}
  {Z j r s : ℕ} {P Q : Finset I}

def anchors (F : Type) [Group F] (P : Finset I) : Subgroup (F × Equiv.Perm I) where
  carrier := {x | ∀ i ∈ P, x.2 i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy i hi
    change x.2 (y.2 i) = i
    rw [hy i hi,hx i hi]
  inv_mem' := by
    intro x hx i hi
    change x.2⁻¹ i = i
    rw [Equiv.Perm.inv_eq_iff_eq,hx i hi]

def mark (S : Finset (F × Equiv.Perm I)) (P : Finset I) : Set (F × Equiv.Perm I) :=
  {x | x ∈ S ∧ ∀ i ∈ P, x.2 i = i}

def letters (S : Finset (F × Equiv.Perm I)) (j : ℕ) (P : Finset I) (r : ℕ) :
    Set (F × Equiv.Perm I) :=
  {x | x ∈ ball S r ∧ x.1 ∈ Subgroup.derivedSeries F j ∧ x ∈ anchors F P}

def paired (S : Finset (F × Equiv.Perm I)) (j : ℕ) (P : Finset I) (r : ℕ) :
    Subgroup (F × Equiv.Perm I) :=
  Subgroup.closure (letters S j P r)

theorem paired_mono (sub : P ⊆ Q) (le : r ≤ s) : paired S j Q r ≤ paired S j P s := by
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨ball_mono (Nat.cast_le.mpr le) hx.1,hx.2.1,fun i hi => hx.2.2 i (sub hi)⟩

theorem paired_fix : paired S j P r ≤ anchors F P :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.2.2

theorem marked_fix : Subgroup.closure (mark S P) ≤ anchors F P :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.2

theorem paired_abelian (trivial : Subgroup.derivedSeries F (j+1) = ⊥)
    (kernel : ∀ x ∈ ball S (4*(Z:ℝ)^16),
      (MonoidHom.fst F (Equiv.Perm I)) x = 1 → (MonoidHom.snd F (Equiv.Perm I)) x = 1)
    (P : Finset I) (r : ℕ) (le : r ≤ Z^16) : IsMulCommutative (paired S j P r) := by
  apply Subgroup.commutator_self_eq_bot_iff.mp
  apply bot_unique
  apply Layers.test
  intro x hx y hy
  have small (a : F × Equiv.Perm I) (ha : a ∈ letters S j P r) :
      a ∈ (wordBalls S).sets ((Z:ℝ)^16) :=
    ball_mono (by exact_mod_cast le : (r:ℝ) ≤ (Z:ℝ)^16) ha.1
  have cost : ⁅x,y⁆ ∈ ball S (4*(Z:ℝ)^16) := by
    have c := (wordBalls S).commutator (by positivity) (by positivity) (small x hx) (small y hy)
    rwa [show 4*(Z:ℝ)^16 = 2*(Z:ℝ)^16+2*(Z:ℝ)^16 by ring]
  have fst : (MonoidHom.fst F (Equiv.Perm I)) ⁅x,y⁆ = 1 := by
    rw [map_commutatorElement]
    have e := Subgroup.commutator_mem_commutator hx.2.1 hy.2.1
    rwa [← Subgroup.derivedSeries_succ,trivial,Subgroup.mem_bot] at e
  exact Subgroup.mem_bot.mpr (Prod.ext fst (kernel _ cost fst))

end BabaiDiameter.LogLog.Frozen
