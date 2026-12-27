import BabaiDiameter.Segment.Net
import BabaiDiameter.Segment.Good

/-! Packing actual endpoints and ruling out failure of the model window. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)
open Vtlean.NonVN Finset
variable {M : ℕ}

theorem good_displacement (hm : (M:ℝ)=X^10) {x : Trial G l M} (hx : c.good x) :
    c.product x ∈ dispBall s.vector (100*c.radius M) := by
  rw [mem_dispBall,← jump_norm]
  change l2Norm (c.actual x) ≤ _
  have h1 := l2Norm_add_le (c.actual x-c.total x) (c.total x)
  rw [sub_add_cancel] at h1
  linarith only [c.radius_pos hm,hx.2.1,hx.2.2,h1]

theorem good_cover (hm : (M:ℝ)=X^10) {x : Trial G l M} (hx : c.good x)
    {y : G} (hy : (c.product x)⁻¹*y ∈ dispBall s.vector (c.radius M/2000)) :
    l2Norm (c.total x - jump s.vector y) ≤ c.radius M/100 := by
  have a := mem_dispBall.mp hy
  rw [← jump_distance] at a
  refine (Radial.triangle _ (c.actual x) _).trans ?_
  rw [l2Norm_sub_comm (c.total x)]
  change l2Norm (c.actual x - jump s.vector y) ≤ _ at a
  linarith only [a,hx.2.2,c.radius_pos hm]

theorem separated_endpoints (tiny : selectionError k ≤ 1/10^20)
    (hm : (M:ℝ)=X^10) :
    ∃ D : Finset G, D.Nonempty ∧ (r:ℝ)/2000 ≤ log (D.card:ℝ) ∧
      D ⊆ ball A (M*l*radiusScale k X^205) ∧
      D ⊆ dispBall s.vector (100*c.radius M) ∧
      ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ dispBall s.vector (c.radius M/2000) := by
  let P := ball A (M*l*radiusScale k X^205) ∩ dispBall s.vector (100*c.radius M)
  let E := fun y : G => fun x : Trial G l M =>
    l2Norm (c.total x - jump s.vector y) ≤ c.radius M/100
  obtain ⟨D,sub,sep,cover⟩ := (displacementBalls s.vector).net P
    (div_nonneg (c.radius_pos hm).le (by norm_num : (0:ℝ) ≤ 2000))
  have mass : (1:ℝ)/2 ≤ D.card * exp (-((r:ℝ)/1600)) := by
    refine (c.good_mass tiny hm).trans (le_trans ((c.experiment M).pr_mono ?_)
      ((c.experiment M).pr_exists_mem_le_card_mul D (E:=E)
        (fun y _ => c.concentration tiny hm (jump s.vector y))))
    intro x hx
    obtain ⟨y,hy,near⟩ := cover _ (mem_inter.mpr ⟨hx.1,c.good_displacement hm hx⟩)
    exact ⟨y,hy,c.good_cover hm hx near⟩
  obtain ⟨ne,sz⟩ := net_size h.rank_min mass
  exact ⟨D,ne,sz,fun _ hd => (mem_inter.mp (sub hd)).1,
    fun _ hd => (mem_inter.mp (sub hd)).2,sep⟩

end BabaiDiameter.CutData

namespace BabaiDiameter
open Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}

theorem FailedWindow.Selected.many {h : FailedWindow k X S v R A r}
    (s : h.Selected i j m) (tiny : selectionError k ≤ 1/10^20) :
    ManyEndpoints A (displacementBalls s.vector) X (radiusScale k X) s.value r := by
  intro l lo hi
  let c : CutData s l := ⟨lo,hi,by linarith only [tiny]⟩
  obtain ⟨N,hn⟩ := h.critical.integral
  have hm : ((N^10:ℕ):ℝ)=X^10 := by rw [Nat.cast_pow,hn]
  have d := c.separated_endpoints tiny hm
  unfold CutData.radius at d
  rw [hm] at d
  exact d

theorem FailedWindow.impossible (h : FailedWindow k X S v R A r)
    (tiny : selectionError k ≤ 1/10^20) : False := by
  obtain ⟨i,j,m,s⟩ := h.selection
  exact h.no_endpoints _ _ (s.value_positive (by linarith only [tiny])) (s.many tiny)

theorem Critical.models (h : Critical k X S v) (large : 10^132 ≤ k) :
    WindowModel v k X (radiusScale k X^40) ∧
    WindowModel v k X (budgetRadius k X S * exp (-(1000 * (k * log X)))) := by
  rcases h.two_windows with pair | ⟨R,A,r,failure⟩
  · exact pair
  · exact (failure.impossible (selectionError_small (by norm_num) (by
      apply le_trans _ large
      norm_num))).elim

end BabaiDiameter
