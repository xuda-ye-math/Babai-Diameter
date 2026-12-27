import BabaiDiameter.Detection.Columns

/-! Split the factors between the two finite actions and the remaining central cover. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch
open Sections
variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {f : G →* (∀ i, T i)} [Finite G] [Group.IsSolvable f.ker]
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {E R : Set G} [DecidableEq J]

variable [Fintype J] {b : ℝ} (r : Regime k X) (na : ∀ i, ¬ IsMulCommutative (T i))
  (h : Columns.Setting V s (Length.stretch X) D M e π χ)
  (p : Lower V s (Length.stretch X) M b) (small : log (Nat.card G) ≤ X)
include h r na p small

theorem three [D.Normal] (w : Columns.Common V s (Length.stretch X) D χ E R)
    (gen : Layers.Controlled V (s*Length.stretch X^40) D)
    (capt : Captured V s (Length.stretch X) f D)
    (sub : S ⊆ V.sets s) (a : ∀ z, ∃ x ∈ S, f x = z) :
    ∃ A : Set ι, ∃ B : Set A, ∃ L₁ : Subgroup (Equiv.Perm J),
      ∃ L₂ : Subgroup (Columns.Target χ E),
      Visible (fun i : (Aᶜ : Set ι) => T i) L₁ (Length.total X)
        (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j)) ∧
      Visible (fun i : (Bᶜ : Set A) => T i.val) L₂ (Length.total X)
        (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1)) ∧
      ∃ W : Subgroup G, Sections.Cover V f (block T (nested B))
        (s*Length.stretch X^26) W := by
  obtain ⟨A,v,U,t,m⟩ := permutation_factors r na h p small sub a
  have := project_soluble (f:=f) (A:=A)
  obtain ⟨B,u,l⟩ := column_factors r (fun i : A => na i) h p small w m t
  refine ⟨A,B,_,_,v,u,?_⟩
  have := block_perfect na (nested B)
  have lifted (z) (hz : z ∈ block T (nested B)) :
      ∃ x, Fixed V s (Length.stretch X) π 20 x ∧ w.action h x = 1 ∧ f x = z := by
    have hz' : z ∈ block T A := mono (show nested B ⊆ A from by
      rintro _ ⟨i,_,rfl⟩
      exact i.2) hz
    rw [← Sections.range] at hz'
    obtain ⟨y,rfl⟩ := hz'
    obtain ⟨x,m,n,e⟩ := l y (nested_member hz)
    exact ⟨x.val,m,n,(project_eq x).symm.trans (congrArg (extend A) e)⟩
  obtain ⟨W,_,c⟩ := residual h w (Length.scale_le r) small (size a small) gen capt lifted
  exact ⟨W,c⟩

end BabaiDiameter.Detection
