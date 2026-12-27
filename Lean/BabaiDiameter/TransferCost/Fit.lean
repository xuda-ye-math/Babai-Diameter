import BabaiDiameter.TransferCost.Detect

/-! Accounting for all commutators and orbit representatives within the short model. -/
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

namespace Params
variable (p : Params.{u} C X L)
include p
theorem seed (sn : 0 ≤ s) : 2*(s+s)+2*(L*s) ≤ L^2*s := by
  have h : 4+2*L ≤ L^2 := by nlinarith only [p.large]
  linarith only [mul_le_mul_of_nonneg_right h sn]

theorem visible (sn : 0 ≤ s) : 2*X*(2*(2*X*s)+L^4*s) ≤ L^6*s := by
  have xp := p.xpos
  have b : 4*X ≤ L := by linarith only [p.linear,p.big]
  have u := b.trans (le_self_pow₀ p.one (by decide : (4:ℕ) ≠ 0))
  have n := p.one
  have v : 2*X*(4*X+L^4) ≤ L^6 := by
    calc
      _ ≤ 2*X*(2*L^4) := mul_le_mul_of_nonneg_left (by linarith only [u]) (by positivity)
      _ = (4*X)*L^4 := by ring
      _ ≤ L*L^4 := mul_le_mul_of_nonneg_right b (by positivity)
      _ = L^5 := (pow_succ' L 4).symm
      _ ≤ _ := pow_le_pow_right₀ n (by decide)
  linarith only [mul_le_mul_of_nonneg_right v sn]

end Params

namespace Setup
variable (h : Setup C X L V s q) [DecidableEq ι]
include h

theorem all [Finite G] [Group.IsSolvable q.ker] (g : Generating V S s X) :
    Lifted V (L^6*s) (∀ i : seen h.na V q (L^4*s), T i) := by
  have n := h.sn
  exact (Visible.all_seen h.na q g (Socle.number h.sz)
    (by positivity : 0 ≤ L^4*s)).mono (h.param.visible n)

end Setup

end BabaiDiameter.TransferCost
