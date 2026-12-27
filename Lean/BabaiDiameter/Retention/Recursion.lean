import BabaiDiameter.Retention.Blocks

/-! A uniform estimate for maximal subgroups gives the same kind of estimate for all subgroups. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

universe u
def OnMaximal (X Y R : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] {V : BallSystem G} {S : Finset G} {s : ℝ}
    {P A : Subgroup G} [P.Normal], Generating V S s X →
    ⁅P,P⁆ = P → P ≤ A → IsCoatom A → (A.index:ℝ) ≤ Y → Hold V (R*s) P A

def OnSubgroups (X Y R : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] {V : BallSystem G} {S : Finset G} {s : ℝ}
    {P A : Subgroup G} [P.Normal], Generating V S s X →
    ⁅P,P⁆ = P → P ≤ A → (A.index:ℝ) ≤ Y → Hold V (R*s) P A

variable {R : ℝ}

theorem recurse (big : 1 ≤ X) (large : 1 ≤ R) (h : OnMaximal.{u} X Y R) (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G] {V : BallSystem G} {S : Finset G} {s : ℝ}
      {P A : Subgroup G} [P.Normal], Generating V S s X →
      ⁅P,P⁆ = P → P ≤ A → (A.index:ℝ) ≤ Y → A.index = n →
      Hold V (cost X R A.index s) P A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ V S s P A _ g p l u eq
    obtain e|⟨D,d,a⟩ := eq_top_or_exists_le_coatom A
    · exact (full g e).mono (cost_ge big large (one_le_index A) g.pos)
    let : Fintype D := Fintype.ofFinite _
    have le : D.index ≤ A.index := by
      obtain e|l := a.eq_or_lt
      · exact le_of_eq (congrArg index e.symm)
      exact (index_strictAnti l).le
    have b : (D.index:ℝ) ≤ Y := (Nat.cast_le.mpr le).trans u
    apply refine_block big large g p a d.1 (h g p (l.trans a) d b)
    have m := strict_drop a d.1
    have sn := g.pos
    exact ih _ (m.trans_eq eq) (restrict_gen (schreier D g) (by positivity) g.size)
      (restrict_perfect (l.trans a) p) (subgroupOf_mono D l)
      ((Nat.cast_le.mpr m.le).trans u) rfl

theorem transitive (big : 1 ≤ X) (large : 1 ≤ R) (h : OnMaximal.{u} X Y R) :
    OnSubgroups.{u} X Y (Y^14*(6*X*R)) := by
  intro G _ _ V S s P A _ g p l u
  apply (recurse big large h _ g p l u rfl).mono
  have sn := g.pos
  unfold cost
  rw [mul_assoc _ _ s,mul_assoc (6*X)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u _) (by positivity)

end BabaiDiameter.Retention
