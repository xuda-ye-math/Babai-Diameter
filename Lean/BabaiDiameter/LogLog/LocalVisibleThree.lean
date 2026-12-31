import BabaiDiameter.LogLog.LocalVisibleSplit
import BabaiDiameter.LogLog.LocalVisibleCover

/-! The two local actions and their common kernel. The same witnesses work
for every displacement lower bound and also without such a bound. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalVisible
open Real Subgroup Sections Detection Blocks Phases Vtlean.NonVN
variable {G ι I J : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]
  [DecidableEq J] [Fintype J] {V : BallSystem G} {s Y : ℝ} {D : Subgroup G}
  {M : G → Matrix I I ℂ} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {E R : Set G} {m : ℕ} {T : ι → Type} [∀ i, Group (T i)]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {f : G →* (∀ i, T i)} {S : Finset G}
  (na : ∀ i, ¬ IsMulCommutative (T i))
  (h : Columns.Setting V s Y D M e σ χ) (small : log (Nat.card (∀ i, T i)) ≤ Y)
  (cost : (4:ℝ)^m ≤ Y)
include na h small cost

theorem permutation_factors (endAt : Layers.term f.ker m = ⊥)
    (sub : S ⊆ V.sets s) (a : ∀ z, ∃ x ∈ S, f x = z) :
    ∃ A : Set ι, Visible (fun i : (Aᶜ : Set ι) => T i) (Lifts.second S σ).range m
      (fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j)) ∧
    ∃ U : Finset (Detection.above f A), (∀ z, ∃ x ∈ U, projectTo f A x = z) ∧
      ∀ x ∈ U, Fixed V s Y σ 10 x.val := by
  have rad {x} (p : x ∈ ball S (Y^10)) : Within V s Y 10 x := by
    have u := V.words h.chart.start (pow_nonneg h.chart.Ypos.le 10) sub p
    rw [mul_comm] at u
    exact u
  obtain ⟨A,v,l⟩ := split na (h.toSystem.toAction.exactOn sub) a endAt small (perm_size h)
    (by linarith only [h.chart.large]) cost
    (test:=fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j))
    (fun _ p _ lo => moved lo h (h.chart.mono (rad p) (by decide)))
  refine ⟨A,v,hidden _ ?_⟩
  intro z hz
  obtain ⟨x,hx,u,t⟩ := l z hz
  exact ⟨x,⟨rad hx,t⟩,u⟩

theorem column_factors (w : Columns.Common V s Y D χ E R)
    {H : Subgroup G} {g : H →* (∀ i, T i)} (endAt : Layers.term g.ker m = ⊥)
    {U : Finset H} (sub : ∀ x ∈ U, Fixed V s Y σ 10 x.val) (a : ∀ z, ∃ x ∈ U, g x = z) :
    ∃ B : Set ι, Visible (fun i : (Bᶜ : Set ι) => T i)
      (Lifts.second U (fun x => w.action h x.val)).range m
      (fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1)) ∧
    ∀ z ∈ block T B, ∃ x : H, Fixed V s Y σ 20 x.val ∧ w.action h x.val = 1 ∧ g x = z := by
  have := h.finite_target w.small
  have o := fixed_image sub
  have ok {x} (p : x ∈ ball U (Y^10)) :=
    short_fixed h o (Detection.projected (pow_nonneg h.chart.Ypos.le 10) p)
  obtain ⟨B,v,l⟩ := split na (exact_restrict (w.exactOn h o)) a endAt small (column_size h w)
    (by linarith only [h.chart.large]) cost
    (test:=fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1))
    (fun _ p _ lo => changed lo h w (Fixed.mono h.toSystem.toAction (ok p) (by decide)))
  refine ⟨B,v,fun z hz => ?_⟩
  obtain ⟨x,hx,u,t⟩ := l z hz
  exact ⟨x,ok hx,t,u⟩

theorem three [D.Normal] (w : Columns.Common V s Y D χ E R)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) (gen : Layers.Controlled V (s*Y^40) D)
    (capt : Captured V s Y f D) (endAt : Layers.term f.ker m = ⊥)
    (sub : S ⊆ V.sets s) (a : ∀ z, ∃ x ∈ S, f x = z) :
    ∃ A : Set ι, ∃ B : Set A, ∃ L₁ : Subgroup (Equiv.Perm J),
      ∃ L₂ : Subgroup (Columns.Target χ E),
      Visible (fun i : (Aᶜ : Set ι) => T i) L₁ m
        (fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ j)) ∧
      Visible (fun i : (Bᶜ : Set A) => T i.val) L₂ m
        (fun u => ∀ b : ℝ, Lower V s Y M b → u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1)) ∧
      ∃ W, Cover V f (block T (nested B)) (s*Y^26) W := by
  obtain ⟨A,v,U,t,p⟩ := permutation_factors na h small cost endAt sub a
  obtain ⟨B,u,l⟩ := column_factors (fun i : A => na i) h (projected_size small A) cost w
    (projected_end endAt A) p t
  refine ⟨A,B,_,_,v,u,?_⟩
  have := block_perfect na (nested B)
  have lifted (z) (hz : z ∈ block T (nested B)) :
      ∃ x, Fixed V s Y σ 20 x ∧ w.action h x = 1 ∧ f x = z := by
    have hz' : z ∈ block T A := Sections.mono (show nested B ⊆ A from by
      rintro _ ⟨i,_,rfl⟩
      exact i.2) hz
    rw [← Sections.range] at hz'
    obtain ⟨y,rfl⟩ := hz'
    obtain ⟨x,m,n,e⟩ := l y (nested_member hz)
    exact ⟨x.val,m,n,(project_eq x).symm.trans (congrArg (extend A) e)⟩
  obtain ⟨W,_,c⟩ := residual h w vol small gen capt lifted
  exact ⟨W,c⟩

end BabaiDiameter.LogLog.LocalVisible
