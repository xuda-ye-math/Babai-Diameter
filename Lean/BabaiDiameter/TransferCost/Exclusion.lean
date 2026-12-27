import BabaiDiameter.TransferCost.Density
import BabaiDiameter.Expenses.Upper
import BabaiDiameter.Blocks.Domain

/-! A large simple factor cannot lift on the domain of the long model. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
variable {H : Type u} [Group H] [Fintype H] [IsSimpleGroup H] {v : H → ℝ} {A : Finset H}

open Blocks
attribute [local irreducible] Length.stretch
variable [Finite G]

theorem large_impossible {B : Type u} [Group B] [Finite B] [IsSimpleGroup B]
    {d : ℕ} {N : G → Matrix (Fin d) (Fin d) ℂ} (degree : Expenses.DegreeBound.{u} C)
    (cc : 1 ≤ C) (reg : Regime k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V r (Length.stretch X) N) (na : ¬ IsMulCommutative B)
    (lg : Large C X B) (l : Lifted V r B) : False := by
  classical
  obtain ⟨D,f,b,h⟩ := l.restrict
  let : Fintype D := Fintype.ofFinite _
  exact lg.2.not_ge (Expenses.long degree cc reg (Retention.restrict_size D sz)
    (c.restrict D) na lg.1 h)

omit [IsSimpleGroup H] [Finite ι] in
theorem exclude {d : ℕ} {N : G → Matrix (Fin d) (Fin d) ℂ}
    (degree : Expenses.DegreeBound.{u} C) (h : Critical k X A v)
    (p : Params.{u} C X L) (l : L^6 ≤ radiusScale k X) (sz : log (Nat.card G) ≤ X)
    (c : Chart V (shortRadius k X A 1500) (Length.stretch X) N)
    (na : ∀ i, ¬ IsMulCommutative (T i)) (i : ι) (lg : Large C X (T i)) :
    ¬ Lifted V (20000*X^6*shortRadius k X A 1900) (T i) :=
  fun u => large_impossible degree p.cc h.regime sz c (na i) lg (u.mono (isolate_fit h p l))

end BabaiDiameter.TransferCost
