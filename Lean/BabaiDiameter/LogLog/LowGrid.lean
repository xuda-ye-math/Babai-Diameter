import BabaiDiameter.LogLog.LowGridBudget

/-! At a retained interval choose the maximal short centralizer on the
intermediate ball. Its size controls the larger ball up to a fixed floor. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Low
open Vtlean.NonVN Finset Real Screen
open scoped Classical
namespace Grid
variable {s : Scales} {x : Stage s} {w b : ℝ}

theorem best (h : Low x) {r : ℝ} (rp : 1 ≤ r) :
    ∃ y ∈ ball x.A r, y ≠ 1 ∧
      Thin (wordBalls x.A) r (center (wordBalls x.A) r y) := by
  let D := (ball x.A r).filter (fun y => y ≠ 1)
  have many : 1 < x.A.card := by
    by_contra! small
    exact h.bp.not_ge (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast small))
  obtain ⟨g,hg,ng⟩ := exists_mem_ne many 1
  have ne : D.Nonempty := ⟨g,mem_filter.mpr ⟨subset_ball rp hg,ng⟩⟩
  obtain ⟨y,hy,best⟩ := exists_max_image D (center (wordBalls x.A) r) ne
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,
    fun z hz nz => best z (mem_filter.mpr ⟨hz,nz⟩)⟩

theorem upper {r : ℝ} (rp : 1 ≤ r) (y : x.f.Q) :
    center (wordBalls x.A) r y ≤ x.growth r :=
  log_le_log (center_pos (wordBalls x.A) (zero_le_one.trans rp) y)
    (Nat.cast_le.mpr (card_filter_le _ _))

end Grid

theorem grid {s : Scales} {x : Stage s} {w : ℝ}
    (u : Span s s.J) (h : Low x) (lo : 10^600 ≤ w) (hi : w ≤ 2*s.q*s.ℓ) :
    ∃ a : ℝ, 1 ≤ a ∧ w^600*a ≤ (L s.J:ℝ) ∧ w^600*a ≤ (s.R:ℝ) ∧
      x.growth (w^600*a) ≤ x.growth a + x.b/Real.sqrt w ∧
      ∃ y ∈ ball x.A (w^10*a), y ≠ 1 ∧
        Thin (wordBalls x.A) (w^10*a) (center (wordBalls x.A) (w^10*a) y) ∧
        Thin (wordBalls x.A) (w^600*a) (2*max (center (wordBalls x.A) (w^10*a) y) (x.b/w^2)) := by
  have wp : 1 ≤ w := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)).trans lo
  let V := wordBalls x.A
  let r (n : ℕ) := (w^600)^n
  have rp (i : ℕ) : 1 ≤ r i := one_le_pow₀ (one_le_pow₀ wp)
  have rm : Monotone r := fun _ _ ij => pow_le_pow_right₀ (one_le_pow₀ wp) ij
  obtain ⟨fit,le⟩ := Grid.horizon u wp hi
  choose z mem nz best using fun i => Grid.best h (rp i)
  let c (i : ℕ) := max (center V (r i) (z i)) (x.b/w^2)
  let g (i : ℕ) := x.growth (r i)
  have gm : Monotone g := fun i _ ij => volume_mono V (zero_le_one.trans (rp i)) (rm ij)
  have cm : Monotone c := by
    intro i j ij
    apply max_le_max _ le_rfl
    exact (center_mono V (zero_le_one.trans (rp i)) (rm ij) _).trans
      (best j _ (ball_mono (rm ij) (mem i)) (nz i))
  have gh : g (Grid.steps w) ≤ 2*x.b := (volume_mono V
    (zero_le_one.trans (rp _)) (fit.trans le)).trans h.low
  have ch : c (Grid.steps w) ≤ 2*x.b :=
    max_le ((Grid.upper (rp _) _).trans gh)
      ((div_le_self h.bp.le (one_le_pow₀ wp)).trans (by linarith only [h.bp]))
  obtain ⟨i,lt,slow,ok⟩ := Grid.interval h.bp wp g c gm cm (growth_nonneg x _)
    (le_max_right _ _) gh ch
  have size : r (i+1) ≤ L s.J := (rm lt).trans fit
  have next : w^600*r i = r (i+1) := (pow_succ' _ _).symm
  have inc : r i ≤ w^10*r i :=
    le_mul_of_one_le_left (zero_le_one.trans (rp i)) (one_le_pow₀ wp)
  obtain ⟨y,hy,ny,top⟩ := Grid.best h ((rp i).trans inc)
  refine ⟨r i,rp i,next.le.trans size,next.le.trans (size.trans le),
    by rw [next]; exact slow,y,hy,ny,top,?_⟩
  rw [next]
  intro v hv nv
  apply (best (i+1) v hv nv).trans
  apply (le_max_left _ (x.b/w^2)).trans
  apply ok.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le_max _ le_rfl
  exact (center_mono V (zero_le_one.trans (rp i)) inc _).trans
    (top _ (ball_mono inc (mem i)) (nz i))

end BabaiDiameter.LogLog.Low
