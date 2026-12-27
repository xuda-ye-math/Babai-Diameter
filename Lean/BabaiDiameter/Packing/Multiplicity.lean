import BabaiDiameter.Packing.Packets
import BabaiDiameter.Packing.Pullback
import BabaiDiameter.Summands.Factors

/-! The combined number of factors and disjoint five-letter sets is small. -/
set_option autoImplicit false
namespace BabaiDiameter.Packing
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Blocks Detection Finset
attribute [local irreducible] Length.stretch
variable [Finite G] [Group.IsSolvable f.ker] [Fintype ι]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
    {a : ι → ℕ}

theorem total (r : Regime k X) (small : log (Nat.card G) ≤ X)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart F s (Length.stretch X) M) (p : Lower F s (Length.stretch X) M b)
    (l : Lifts.Lift F s f) {u : ((Σ i, Fin (a i)) → Five) →* (∀ i, T i)}
    (inj : Function.Injective u) :
    ((Fintype.card ι:ℝ) + ∑ i, (a i:ℝ))*b ≤ 704*Fintype.card I*log (2*Fintype.card I)^2 := by
  let D := u.range.comap f
  let : Fintype D := Fintype.ofFinite _
  have := kernel (q:=f) inj
  have : IsSimpleGroup Five := simple
  have t := Summands.factors r (Detection.smaller small D)
    (T:=fun _ : (Σ i, Fin (a i)) => Five) (fun _ => nonabelian)
    (h.restrict D) (p.restrict D) (lift inj l)
  have k := Summands.factors r small na h p l
  rw [Nat.card_eq_fintype_card] at k
  simp only [Nat.card_sigma,Nat.card_fin,Nat.cast_sum] at t
  linarith only [t,k]

end BabaiDiameter.Packing
