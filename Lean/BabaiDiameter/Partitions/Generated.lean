import BabaiDiameter.Partitions.Totals
import BabaiDiameter.Length.Layers

/-! Counting short generators of a soluble group in a separated local chart. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Selection Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G} {b : Fin (depth Y) → G}
variable [DecidableEq J] (h : Setting V s Y D M e π χ)
  (w : Common V s Y D χ T R)
variable {x y : G}

attribute [local irreducible] Length.stretch
variable [Finite G] {k X : ℝ}

def Estimates (V : BallSystem G) (s Y : ℝ) (M : G → Matrix I I ℂ) (A : Finset G) : Prop :=
  log A.card ≤ 10^15*Fintype.card I ∧
  ∀ τ : ℝ, Commuting.Small V s Y M τ → 0 ≤ τ → τ ≤ 1/20 →
    log A.card ≤ 150000*log Y^3*(1+Fintype.card I*τ^2)

theorem generated [Group.IsSolvable G] (r : Regime k X)
    (c : Chart V s (Length.stretch X) M)
    (a : A.Nonempty) (g : Layers.Generating V A s X) :
    Estimates V s (Length.stretch X) M A := by
  let Y := Length.stretch X
  obtain ⟨D,n,_,two,cap,B,sub,_,_,_,cl⟩ := Length.central_layers r g ⊤
  obtain ⟨U,u,J,l,e,π,χ,h,t⟩ := Selection.setting c D two
  let : Fintype J := Fintype.ofSurjective e h.onto
  obtain ⟨T,R,w⟩ := h.common
  have gen : Layers.Controlled V (s*Y^40) D := ⟨B,cl,coe_subset.mpr sub⟩
  have capture (x) (p : Within V s Y 30 x) := cap x p (Subgroup.mem_top _)
  refine ⟨ordinary h w gen capture a g.short g.size (Length.scale_large r)
    (Length.scale_le r) (Length.scale_cost r),fun τ p lo hi => ?_⟩
  have l : 0 ≤ log (Length.stretch X) := log_nonneg c.one
  have z := encoded h w gen capture a g.short t (small h.chart D (p.basis u) lo hi) (by positivity)
  exact z.trans_eq (by ring)

end BabaiDiameter.Partitions
