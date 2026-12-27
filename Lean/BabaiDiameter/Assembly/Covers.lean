import BabaiDiameter.Assembly.Realized
import BabaiDiameter.LowDegree.Counts
import BabaiDiameter.Classification.Equivalence

/-! A disjunction of matrix cover conditions, with allowance for a finite number of exceptional orders. -/
set_option autoImplicit false
namespace BabaiDiameter.Assembly
open Natural TauCeti
open Real (log)
universe u

def Covered (G : Type u) [Group G] [Fintype G] : Prop := Realized G ∨ LowDegree.Bounded G

def MatrixCovers : Prop :=
  ∃ D : ℕ, ∀ (i : ValidLieTypeIndex) [Fintype i.Group] [IsSimpleGroup i.Group],
    ¬ IsMulCommutative i.Group → ¬ IsAlternatingCopy i.Group →
      D < Nat.card i.Group → Covered i.Group

theorem Covered.transfer {G G' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']
    (e : G ≃* G') : Covered G → Covered G' :=
  Or.imp (Realized.transfer e) (LowDegree.Bounded.transfer e)

variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {S : Finset G} {v : G → ℝ}
  {k X C L : ℝ} {d b m : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
  {N : G → Matrix (Fin m) (Fin m) ℂ}

theorem Covered.counts (a : Covered G) (degree : Expenses.DegreeBound.{u} C)
    (outer : Passes.OuterIndex.{u} b) (h : Critical k X S v)
    (p : TransferCost.Params.{u} C X L) (l : L^6 ≤ radiusScale k X)
    (short : ModelAt v k X (radiusScale k X^40) M)
    (long : ModelAt v k X (longRadius k X S) N)
    (huge : 10^460 ≤ k) (fit : 10^26*CentralBounds.factor b C ≤ k)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    Counts M v k X (log S.card) Motion.gapMargin (CentralBounds.factor b C) := by
  rcases a with ⟨H,F,W,gh,ff,tf,aw,mw,fd,π,ρ,z⟩ | a
  · exact CentralBounds.counts degree outer h p l short long z huge fit dim
  · exact LowDegree.counts degree outer h p l short long a huge dim

end BabaiDiameter.Assembly
