import BabaiDiameter.Selection.Products
import BabaiDiameter.Selection.Quotient
import BabaiDiameter.Blocks.Partition

/-! A logarithmic family of short elements separates the stable block labels. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset
open Real (log log_pow log_le_log log_nonneg)
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}
open Matrix Diagonal Blocks
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {d : G → I → ℂ} {L : Subgroup G}
  {e : I → J} {π : G → Equiv.Perm J} {x y z : G} {i j : I} {k n : ℕ}

variable (h : Spectra V s Y L M d) (r : Labels V s Y L d k e)
include h r

theorem witness (i j : I) :
    ∃ x ∈ L, Within V s Y 112 x ∧ (e i = e j ∨ tiny Y 210 < ‖d x i - d x j‖) := by
  by_cases eq : e i = e j
  · exact ⟨1,L.one_mem,h.toChart.id _,.inl eq⟩
  have no : ¬edge V s Y L d k i j := fun t => eq ((r.eq i j).mpr (.rel i j t))
  unfold edge at no
  push Not at no
  obtain ⟨x,m,g⟩ := no
  have b := Nat.le_succ_of_le r.bound
  exact ⟨x,m.1,V.mono (h.toChart.fit b) m.2,.inr ((h.toChart.low b).trans_lt g)⟩

theorem separate (comm : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x) :
    ∃ t : Fin (depth Y) → G, (∀ a, t a ∈ L ∧ Within V s Y 114 (t a)) ∧
      ∀ i j, e i ≠ e j → ∃ a, tiny Y 240 < ‖d (t a) i - d (t a) j‖ := by
  choose f sub short far using fun p : I × I => witness h r p.1 p.2
  let w := fun A : Finset (I × I) => A.noncommProd f (pairwise comm sub A)
  have b : (Fintype.card (I × I):ℝ) ≤ Y^2 := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2
  have ok (A) : w A ∈ L ∧ Within V s Y 114 (w A) := products h.toChart comm sub short b A
  let hit := fun (p : I × I) A => e p.1 = e p.2 ∨ tiny Y 240 < ‖d (w A) p.1 - d (w A) p.2‖
  have t : Covers hit := by
    intro p A out
    by_contra bad
    have l := not_or.mp (not_or.mp bad).1
    have u := not_or.mp (not_or.mp bad).2
    have v : (w A)⁻¹*w (insert p A) = f p := by
      unfold w
      rw [noncommProd_insert_of_notMem _ _ _ _ out,comm (f p) (sub p) _ (ok A).1,
        inv_mul_cancel_left]
    have a := ok A
    have c := ok (insert p A)
    have g := h.toChart
    have q := quotient h a.1 (g.mono a.2 (by decide)) c.1 (g.mono c.2 (by decide))
      (by rw [v]; exact g.mono (short p) (by decide)) (le_of_not_gt l.2) (le_of_not_gt u.2)
    rw [v] at q
    exact ((far p).resolve_left l.1).not_ge q
  obtain ⟨A,a⟩ := t.few h.large (b.trans (pow_le_pow_right₀ h.toChart.one (by decide)))
  refine ⟨fun j => w (A j),fun j => ok _,fun i j ne => ?_⟩
  obtain ⟨n,z⟩ := a (i,j)
  exact ⟨n,z.resolve_left ne⟩

end BabaiDiameter.Selection
