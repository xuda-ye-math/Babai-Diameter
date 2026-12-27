import BabaiDiameter.Classification.Statement
import BabaiDiameter.Reduction.Nonalternating

/-! The classification statement suffices to remove every finite list of exceptions.
No finiteness property of a candidate presentation is required in the supremum. -/

set_option autoImplicit false
namespace BabaiDiameter
open Real
universe u v
variable {G : Type u} [Group G] [Fintype G] {k X : ℝ} {S : Finset G} {w : G → ℝ}

/-- A critical group has order larger than the free parameter. -/
theorem Critical.order_gt [Nontrivial G] (h : Critical k X S w) : k < (Nat.card G : ℝ) := by
  have kp : 0 ≤ k := by linarith [h.lower]
  have xp : 1 ≤ log X := by linarith [h.lower,h.big]
  exact ((le_mul_of_one_le_right kp xp).trans_lt h.large).trans
    ((log_le_self (Nat.cast_nonneg _)).trans_lt
      (Nat.cast_lt.mpr (Vtlean.FiniteSimple.diam_lt_order h.optimal.1.generates)))

/-- Every degree bound and every size constant here is chosen before the group. -/
theorem Critical.excludes_list [Nontrivial G] (h : Critical k X S w)
    {ι : Type v} [Fintype ι] (F : ι → Type) [∀ i, Group (F i)]
    (bound : (Finset.univ.sup (fun i => Nat.card (F i)) : ℕ) ≤ k)
    (i : ι) (e : G ≃* F i) : False := by
  have hi : Nat.card (F i) ≤ Finset.univ.sup (fun j => Nat.card (F j)) :=
    Finset.le_sup (f := fun j => Nat.card (F j)) (Finset.mem_univ i)
  apply h.order_gt.not_ge
  rw [Nat.card_congr e.toEquiv]
  exact (Nat.cast_le.mpr hi).trans bound

noncomputable def sporadicMaximum : ℕ :=
  Finset.univ.sup (fun i : TauCeti.SporadicName => Nat.card i.Group)

theorem Critical.lie [IsSimpleGroup G] (h : Critical k X S w)
    (cfsg : TauCeti.ClassificationStatement.{0}) (high : (sporadicMaximum : ℝ) ≤ k)
    (other : ¬ IsAlternatingCopy G) :
    ∃ i : TauCeti.ValidLieTypeIndex, Nonempty (G ≃* i.Group) := by
  rcases nonabelian_cases cfsg G h.nonabelian with ha | hi | ⟨i, ⟨e⟩⟩
  · exact (other ha).elim
  · exact hi
  · exact (h.excludes_list (fun j : TauCeti.SporadicName => j.Group) high i e).elim

/-- Failure of the uniform bound produces arbitrarily large parameters and a
nonalternating Lie-type group, with the original ambient scale retained. -/
theorem lie_of_failure (cfsg : TauCeti.ClassificationStatement.{0})
    (bad : ¬ QuasipolynomialDiameter.{u}) (K C : ℝ) (hc : 0 ≤ C) :
    ∃ (k X : ℝ) (G : Type u) (_ : Group G) (_ : Fintype G) (_ : IsSimpleGroup G)
      (S : Finset G) (w : G → ℝ) (i : TauCeti.ValidLieTypeIndex),
      K ≤ k ∧ Critical k X S w ∧ ¬ IsAlternatingCopy G ∧
        C * log X ^ 2 < log (Nat.card G) ∧ Nonempty (G ≃* i.Group) := by
  obtain ⟨k, X, G, grp, fin, simple, S, w, hi, h, other, size⟩ :=
    large_nonalt_of_failure bad (max K (sporadicMaximum : ℝ)) C hc
  obtain ⟨i, e⟩ := h.lie cfsg ((le_max_right _ _).trans hi) other
  exact ⟨k, X, G, grp, fin, simple, S, w, i, (le_max_left _ _).trans hi, h, other, size, e⟩

end BabaiDiameter
