import BabaiDiameter.TransferCost.Fit

/-! The centralizer transfer inequality before applying the two local models. -/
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

variable [Finite G] [Group.IsSolvable q.ker]

def Dense (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (t a : ℝ) (i : ι) : Prop :=
  a * log (Nat.card (T i)) ≤ log ((point V q i).sets t).card

theorem transfer (outer : Passes.OuterIndex.{u} b) (h : Setup C X L V s q)
    (g : Generating V S s X) (sp : 0 < S.card) (an : 0 ≤ a) (short : L^3*s ≤ r)
    (lift : ∀ i, Large C X (T i) → Dense V q (L^2*s) a i →
      ∀ y, y ∈ (point V q i).sets r)
    (obstruction : ∀ i, Large C X (T i) → ¬ Lifted V (20000*X^6*r) (T i)) :
    ∃ M : Set ι, Lifted V (L^6*s) (∀ i : M, T i) ∧
      log S.card ≤ log (fibre V q s).card + (1+3*(b:ℝ))*amount T M +
        (3+2*(b:ℝ))*(a*log (Nat.card (∀ i, T i))) := by
  classical
  let I := selected C X a V q (L^2*s)
  let M := seen h.na V q (L^4*s)
  have len (i : ι) (u : Large C X (T i)) (n : i ∉ I) :
      ∀ y, y ∈ (point V q i).sets r :=
    lift i u (le_of_not_ge (fun le => n ⟨u,le⟩))
  have det := h.detect (I:=I) short len obstruction
  have big : 2 ≤ X := by linarith only [h.param.big]
  have le : s+s ≤ L^2*s := by
    linarith only [h.param.seed g.pos,g.pos,mul_nonneg h.pos g.pos]
  refine ⟨M,h.all g,Records.total (I:=I) outer h.na big h.sz (invariant h.na V q _)
    g.pos le g.short sp (fun _ m => h.low m.1) an (fun _ m => m.2) ?_⟩
  intro x hx y hy
  exact known g.pos (mul_nonneg h.pos g.pos) (h.param.seed g.pos) h.gen det g.short hx hy

end BabaiDiameter.TransferCost
