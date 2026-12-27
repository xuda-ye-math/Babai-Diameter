import BabaiDiameter.Segment.Variance

/-! The first block of steps, viewed as one random segment. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m}

abbrev Segment (G : Type*) (l : ℝ) := Radial.Path G ⌊l⌋₊

noncomputable def law (_c : CutData s l) : Law (Segment G l) := sample s.stepLaw ⌊l⌋₊

noncomputable def finish (_c : CutData s l) (x : Segment G l) : G := Radial.endpoint id x

noncomputable def raw (_c : CutData s l) (x : Segment G l) := mart id (regularAction G) s.short x
noncomputable def full (_c : CutData s l) (x : Segment G l) := mart id (regularAction G) s.uncut x

variable (c : CutData s l)

theorem raw_mean : mean c.law c.raw = 0 := mart_mean _ _ s.short_zero _
theorem full_mean : mean c.law c.full = 0 := mart_mean _ _ s.uncut_zero _

theorem raw_energy : Radial.energy c.law c.raw = (⌊l⌋₊:ℝ)*Radial.energy s.stepLaw s.short :=
  mart_energy _ _ s.short_zero _

theorem raw_le : Radial.energy c.law c.raw ≤ l*s.value := by
  rw [c.raw_energy]
  exact mul_le_mul c.floor_bounds.2 s.short_upper (Radial.energy_nonneg _ _) (by linarith [c.two])

theorem raw_fourth :
    (c.law.ex fun x => l2Norm (c.raw x)^4) ≤ 10^6*(l*s.value)^2 := by
  have le := fourth id (regularAction G) s.short_zero s.short_bound ⌊l⌋₊
  apply le.trans
  have eq : (20*√s.value)^4 = 20^4*s.value^2 := by
    rw [mul_pow,show (√s.value)^4 = ((√s.value)^2)^2 by ring,sq_sqrt s.value_nonneg]
  rw [eq]
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) c.floor_bounds.2 2
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg s.value),sq_nonneg (l*s.value)]

theorem raw_test (P : Matrix G G ℂ) :
    Radial.energy c.law (fun x => P *ᵥ c.raw x) ≤ 3*l*hs c.first (Pᴴ*P) :=
  prefix_test s.stepLaw (regularAction G) (jump s.vector) s.short s.short_zero
    s.short_test P c.large c.floor_bounds.2

variable [IsSimpleGroup G]

theorem raw_lower (tiny : selectionError k ≤ 1/10^20) :
    78/100*(l*s.value) ≤ Radial.energy c.law c.raw := by
  rw [c.raw_energy]
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have up := mul_le_mul c.floor_bounds.1 (s.short_lower c.small tiny)
    (by positivity) (Nat.cast_nonneg _)
  linarith only [up,mul_pos lp vp]

theorem raw_difference : Radial.energy c.law (fun x => c.full x - c.raw x) ≤
    232*selectionError k*(l*s.value) := by
  have z : mean s.stepLaw (fun x => s.uncut x - s.short x) = 0 := by
    rw [mean_sub,s.uncut_zero,s.short_zero,sub_zero]
  simp only [law,full,raw,← mart_sub,mart_energy _ _ z]
  exact (mul_le_mul c.floor_bounds.2 (s.short_error c.small)
    (Radial.energy_nonneg _ _) (by linarith [c.two])).trans_eq (by ring)

theorem raw_projection :
    Radial.energy c.law (fun x => c.E₀ *ᵥ c.raw x) ≤
      2151*selectionError k*(l*s.value) := by
  have le := c.raw_test c.E₀
  rw [c.projection₀.conjTranspose_eq,c.projection₀.mul_self] at le
  exact (le.trans (mul_le_mul_of_nonneg_left c.spectral_mass
    (by linarith [c.two]))).trans_eq (by ring)

end BabaiDiameter.CutData
