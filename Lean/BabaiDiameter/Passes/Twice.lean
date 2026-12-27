import BabaiDiameter.Passes.Degrees

/-! Short generation on permutation kernels for all degrees up to twice the size parameter. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

noncomputable def twice (X Z : ℝ) := step X Z (step X Z (6*X))

theorem twice_ge (big : 1 ≤ X) (l : 6*X ≤ Z) :
    6*X ≤ twice X Z := step_ge big (step_ge big le_rfl l) l

theorem conclude {k : ℝ} (r : Regime k X) (ests : Estimates.{u} X Z) :
    OnSubgroups.{u} X (2*X) (twice X Z) := by
  have x := r.xpos
  have hi : 2 ≤ log X := by linarith only [r.log_high]
  have mid := middle_upper r.large r.log_high
  have m : 1 ≤ middle X := by unfold middle; nlinarith only [hi]
  have start := start_small r.log_high
  have sy : 20*log (middle X)^2 ≤ 2*X := by
    have t := Real.log_le_self r.positive.le
    exact le_of_sq_le_sq (start.trans (by nlinarith only [x,t])) (by linarith)
  intro L _ _ V S s P A _ g p l sz
  exact advance (U:=2*X) x hi (step_ge x le_rfl ests.large) (by linarith) le_rfl mid
    (last_step (by linarith only [r.large])) ests
    (advance x hi le_rfl m mid sy le_rfl ests (tiny x start)) g p l sz

noncomputable def radius (X Z : ℝ) := price X (twice X Z) Z

theorem radius_ge (big : 1 ≤ X) (l : 6*X ≤ Z) :
    6*X ≤ radius X Z := price_ge big (twice_ge big l) l

theorem generate {k : ℝ} (r : Regime k X) (ests : Estimates.{u} X Z)
    {L : Type u} [Group L] [Finite L] {F : BallSystem L} {A : Finset L}
    {T : ι → Type u} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] {q : L →* MulAut (∀ i, T i)}
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : inn (∀ i, T i) ≤ q.range)
    (sz : log (Nat.card (∀ i, T i)) ≤ X) (g : Generating F A s X) :
    closure ((Coordinates.base F q).sets (radius X Z*s) : Set (∀ i, T i)) = ⊤ :=
  InnerKernel.base na (conclude r ests) h g r.xpos (Socle.number sz) (Socle.number sz)
    (twice_ge r.xpos ests.large) ests.large (fun i => ests.outer _ (na i) (Socle.each_size sz i))

end BabaiDiameter.Passes
