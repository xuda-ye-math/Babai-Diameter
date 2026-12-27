import BabaiDiameter.TransferCost.Charges

/-! Bounding any short alphabet generating a sufficiently small subgroup of the counterexample. -/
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
variable [Finite G] {U : ℝ} {d : ℕ} {N : G → Matrix (Fin d) (Fin d) ℂ}

theorem bound (degree : Expenses.DegreeBound.{u} C) (outer : Passes.OuterIndex.{u} b)
    (h : Critical k X A v) (p : Params.{u} C X L) (l : L^6 ≤ radiusScale k X)
    (g : Generating V S s X) (sp : 0 < S.card) (sr : s ≤ radiusScale k X^30)
    (shrink : log (Nat.card G) ≤ (1-1/2^100)*log (Nat.card H))
    (c : Chart V (shortRadius k X A 1500) (Length.stretch X) N)
    (cost : Charges V (radiusScale k X*s) U) :
    log S.card ≤ (2+3*(b:ℝ))*U + (3+2*(b:ℝ))*(log A.card/log X^6) := by
  obtain ⟨I,f,T,t,fi,j,q,na,u,bk,z⟩ := Socle.representation G
  have sz := z.trans g.size
  have e : Setup C X L V s q := ⟨p,g.pos,na,sz,p.gen na u sz g⟩
  have room := (poly_fit h p l g.pos sr (by decide : 3 ≤ 6)).trans (spare h)
  have dense (i : I) (_ : Large C X (T i)) :=
    point_lift h e l sr (z.trans shrink) i
  obtain ⟨M,a,w⟩ := transfer outer e g sp (threshold_nn h) room dense
    (exclude degree h p l g.size c na)
  have low : s+s ≤ radiusScale k X*s := by
    linarith only [mul_le_mul_of_nonneg_right h.regime.scale_two g.pos]
  have rad := cost.fibre g.pos low q
  have prod := cost.section_bound na a (mul_le_mul_of_nonneg_right l g.pos)
  have smaller : log (Nat.card (∀ i, T i)) ≤ log (Nat.card H) :=
    (z.trans shrink).trans (by linarith only [h.group_large])
  apply w.trans
  linarith only [rad,mul_le_mul_of_nonneg_left prod (by positivity : (0:ℝ) ≤ 1+3*(b:ℝ)),
    mul_le_mul_of_nonneg_left (pays h smaller) (by positivity : (0:ℝ) ≤ 3+2*(b:ℝ))]

end BabaiDiameter.TransferCost
