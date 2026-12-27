import BabaiDiameter.Coordinates.Faithful
import BabaiDiameter.Coordinates.Product

/-! Polynomial overhead for a direct product using only its individual simple diameters. -/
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

open Vtlean.NonVN

def Limit (G : Type*) [Group G] [Finite G] (t : ℝ) : Prop :=
  ∀ A : Finset G, Subgroup.closure (A : Set G) = ⊤ →
    ((SimpleGraph.mulCayley (A : Set G)).diam:ℝ) ≤ t

theorem full [Finite G] [Nontrivial G] {B : BallSystem G} (p : Limit G t)
    (sn : 0 ≤ s) (tn : 0 ≤ t) (gen : Subgroup.closure (B.sets s : Set G) = ⊤) :
    ∀ x, x ∈ B.sets (t*s) := by
  intro x
  exact B.words sn tn (Finset.Subset.refl _) ((Vtlean.FiniteSimple.diam_le_iff gen tn).mp
    (p _ gen) x)

theorem direct (na : ∀ i, ¬ IsMulCommutative (T i))
    (size : log (Nat.card (∀ i, T i)) ≤ X) (big : 1 ≤ X) (le : 1 ≤ t)
    (lim : ∀ i, Limit (T i) t) (A : Finset (∀ i, T i))
    (p : Subgroup.closure (A : Set (∀ i, T i)) = ⊤) :
    ∀ x, x ∈ ball A (40000*X^7*t) := by
  let B := wordBalls A
  have gen : Subgroup.closure ((base B MulAut.conj).sets 1 : Set (∀ i, T i)) = ⊤ := by
    rw [base_id (center na)]
    exact top_unique (p ▸ Subgroup.closure_mono (Finset.coe_subset.mpr (subset_ball le_rfl)))
  have each (i : ι) := full (lim i) zero_le_one (zero_le_one.trans le) (generates gen i)
  simp only [mul_one] at each
  have l := product na size big zero_le_one le gen each
  rw [base_id (center na)] at l
  exact l

end BabaiDiameter.Coordinates
