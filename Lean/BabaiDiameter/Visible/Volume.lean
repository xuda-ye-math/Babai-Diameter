import BabaiDiameter.Visible.Quotient
import BabaiDiameter.Dimension.Geodesic

/-! A lower bound on the coordinate volume before and after reaching the diameter. -/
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

theorem volume [Finite G] [Nontrivial G] (gen : closure (V.sets r : Set G) = ⊤)
    (rn : 0 ≤ r) (xp : 0 < X) (sz : log X ≤ log (Nat.card G)) (l : X*r ≤ t) :
    log X ≤ log (V.sets t).card := by
  let : Fintype G := Fintype.ofFinite _
  have h := V.admissible rn (Finset.Subset.refl _) gen
  have k := V.words rn xp.le (Finset.Subset.refl (V.sets r))
  have m := Finset.Subset.trans k (V.mono l)
  rcases lt_or_ge X ((SimpleGraph.mulCayley (V.sets r : Set G)).diam:ℝ) with a|a
  · exact log_le_log xp ((h.card_before_diameter xp.le a).le.trans
      (Nat.cast_le.mpr (Finset.card_le_card m)))
  · have e : V.sets t = Finset.univ := Finset.eq_univ_of_forall
      fun y => m ((Vtlean.FiniteSimple.diam_le_iff gen xp.le).mp a y)
    rw [e,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact sz

theorem point_volume (gen : closure ((base V q).sets r : Set (∀ i, T i)) = ⊤)
    (rn : 0 ≤ r) (xp : 0 < X) (sz : log X ≤ log (Nat.card (T i))) (l : X*r ≤ t) :
    log X ≤ log ((point V q i).sets t).card :=
  volume (generates gen i) rn xp sz l

end BabaiDiameter.Visible
