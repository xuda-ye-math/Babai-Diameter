import BabaiDiameter.Partitions.Steps

/-! Three finite partitions leave a commuting set to be charged once. -/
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

include h w

theorem three (gen : Layers.Controlled V (s*Y^40) D)
    (capture : ∀ x, Within V s Y 30 x → x ∈ Subgroup.centralizer (D : Set G) → x ∈ D)
    (a : A.Nonempty) (sub : A ⊆ V.sets s) (cap : Cap V s Y D U) :
    ∃ B C : Finset G, B.Nonempty ∧ C.Nonempty ∧ (∀ x ∈ B, Fixed V s Y π 10 x) ∧
      (∀ x ∈ C, Row V s Y D π T x) ∧
      log A.card ≤ cost A π + cost B (w.action h) + cost C (profile χ T) + U := by
  obtain ⟨B,b,l,f⟩ := translate a π
  have p (x) (m : x ∈ B) : Fixed V s Y π 10 x := by
    obtain ⟨y,r,z,s,e,rfl⟩ := f _ m
    exact fixed h (sub r) (sub s) e
  obtain ⟨C,c,k,g⟩ := translate b (w.action h)
  have q (x) (m : x ∈ C) : Fixed V s Y π 20 x ∧ Row V s Y D π T x := by
    obtain ⟨y,r,z,s,e,rfl⟩ := g _ m
    exact admissible h w gen (p y r) (p z s) e
  obtain ⟨E,u,t,v⟩ := translate c (profile χ T)
  have last (x) (m : x ∈ E) : x ∈ axis D ∧ Within V s Y 120 x := by
    obtain ⟨y,r,z,s,e,rfl⟩ := v _ m
    have h' := central h w gen (q y r) (q z s) e
    exact ⟨⟨capture _ h'.1 h'.2,h'.2⟩,h.chart.mono h'.1 (by decide)⟩
  refine ⟨B,C,b,c,p,fun x m => (q x m).2,?_⟩
  linarith only [l,k,t,cap E u (fun _ m => (last _ m).1) (fun _ m => (last _ m).2)]

end BabaiDiameter.Partitions
