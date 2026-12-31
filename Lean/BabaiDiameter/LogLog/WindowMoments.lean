import BabaiDiameter.LogLog.WindowTransfer
import BabaiDiameter.Segment.Variance

namespace BabaiDiameter.LogLog.Window
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
namespace Run.Selected
variable {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} (s : h.Selected i j m)

noncomputable def uncut := centered s.stepLaw (jump s.vector)
noncomputable def short := centered s.stepLaw (clip (10*√s.value) (jump s.vector))

theorem short_zero : Radial.mean s.stepLaw s.short = 0 := mean_centered _ _
theorem uncut_zero : Radial.mean s.stepLaw s.uncut = 0 := mean_centered _ _

theorem short_bound (x : G) : l2Norm (s.short x) ≤ 20*√s.value :=
  (centered_bound _ _ (clip_bound _ (by positivity)) x).trans_eq (by ring)

theorem short_test (P : Matrix G G ℂ) :
    Radial.energy s.stepLaw (fun x => P *ᵥ s.short x) ≤
      Radial.energy s.stepLaw (fun x => P *ᵥ jump s.vector x) := by
  rw [short,mulVec_centered]
  exact (energy_centered_le _ _).trans (clip_test _ _ _ _)

theorem short_upper : Radial.energy s.stepLaw s.short ≤ s.value := by
  have t := s.short_test 1
  simp only [one_mulVec,energy_jump] at t
  exact t

variable (small : selectionError k ≤ 1/100)
include small

theorem short_error : Radial.energy s.stepLaw (fun x => s.uncut x - s.short x) ≤
    232 * selectionError k * s.value := by
  apply (centered_loss s.stepLaw (jump s.vector) (clip (10*√s.value) (jump s.vector))).trans
  simp only [clip_loss,jump_norm]
  exact s.tails small

end Run.Selected
end BabaiDiameter.LogLog.Window

/-! Retained second moment after the first truncation. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m}
namespace Run.Selected
variable (s : h.Selected i j m) (small : selectionError k ≤ 1/100)
include small

theorem uncut_lower : (1-selectionError k)*s.value ≤ Radial.energy s.stepLaw s.uncut := by
  rw [uncut,Radial.variance,mean_jump,complexVector_norm,energy_jump]
  have le := pow_le_pow_left₀ (l2Norm_nonneg _) (s.drift small) 2
  rw [div_pow,sq_sqrt s.value_nonneg] at le
  change _ ≤ s.value - _
  have up := mul_le_mul_of_nonneg_left h.reg.inv_square s.value_nonneg
  rw [← mul_div_assoc,mul_one] at up
  linarith only [le,up]

theorem short_lower (tiny : selectionError k ≤ 1/10^20) :
    79/100*s.value ≤ Radial.energy s.stepLaw s.short := by
  linarith only [s.uncut_lower small,energy_near s.stepLaw s.uncut s.short,
    s.short_error small,mul_le_mul_of_nonneg_right tiny s.value_nonneg,s.value_nonneg]

end Run.Selected

namespace Cut
variable (c : Cut s l)

include c in
theorem scale_large : 10^20 ≤ l := h.reg.scale_large.trans
  ((le_self_pow₀ h.radius_exceeds.le (by decide : 20 ≠ 0)).trans c.lower)

include c in
theorem floor_bounds : 99/100*l ≤ (⌊l⌋₊:ℝ) ∧ (⌊l⌋₊:ℝ) ≤ l := by
  have lp := zero_lt_one.trans c.large
  exact ⟨by linarith only [c.scale_large,Nat.lt_floor_add_one l],Nat.floor_le lp.le⟩

end Cut
end BabaiDiameter.LogLog.Window

/-! The first block of steps, viewed as one random segment. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m}

abbrev Segment (G : Type) (l : ℝ) := Radial.Path G ⌊l⌋₊

noncomputable def law (_c : Cut s l) : Law (Segment G l) := sample s.stepLaw ⌊l⌋₊

noncomputable def finish (_c : Cut s l) (x : Segment G l) : G := Radial.endpoint id x

noncomputable def raw (_c : Cut s l) (x : Segment G l) := mart id (regularAction G) s.short x
noncomputable def full (_c : Cut s l) (x : Segment G l) := mart id (regularAction G) s.uncut x

variable (c : Cut s l)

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

end BabaiDiameter.LogLog.Window.Cut

/-! Truncating a segment and removing the principal spectral subspace. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
open scoped ComplexOrder
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def trimmed (x : Segment G l) := clip (X*√(l*s.value)) c.raw x
noncomputable def compressed (x : Segment G l) := (1-c.E₀) *ᵥ c.trimmed x
noncomputable def block := centered c.law c.compressed

theorem block_zero : mean c.law c.block = 0 := mean_centered _ _

theorem trimmed_error :
    Radial.energy c.law (fun x => c.raw x - c.trimmed x) ≤ selectionError k * (l*s.value) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have xp := h.reg.positive
  have b : 10^6 ≤ X^2 * selectionError k := by
    have h1 := mul_le_mul_of_nonneg_left h.reg.inverse_le_error (sq_nonneg X)
    rw [show X^2*(1/X)=X by field_simp] at h1
    linarith only [h1,h.reg.large]
  apply le_of_mul_le_mul_left _ (show 0 < (X*√(l*s.value))^2 by positivity)
  refine (clip_fourth c.law c.raw (by positivity)).trans (c.raw_fourth.trans ?_)
  rw [mul_pow X,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (l*s.value))]

theorem compressed_error :
    Radial.energy c.law (fun x => c.raw x - c.compressed x) ≤
      2152*selectionError k*(l*s.value) := by
  apply le_trans _ ((add_le_add c.trimmed_error c.raw_projection).trans_eq (by ring))
  unfold Radial.energy
  rw [← Law.ex_add]
  apply Law.ex_mono
  intro x
  simp only [compressed,trimmed,clip]
  split
  · rw [mulVec_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sub_mulVec,one_mulVec,sub_sub_cancel,sub_self,l2Norm_zero]
    simp

theorem block_error :
    Radial.energy c.law (fun x => c.raw x - c.block x) ≤
      2152*selectionError k*(l*s.value) :=
  (uncentered_loss _ _ _ c.raw_mean).trans c.compressed_error

theorem full_error :
    Radial.energy c.law (fun x => c.full x - c.block x) ≤
      4768*selectionError k*(l*s.value) := by
  exact (energy_diff c.law c.full c.raw c.block).trans (by
    linarith only [c.raw_difference,c.block_error])

theorem block_upper : Radial.energy c.law c.block ≤ l*s.value := by
  refine (energy_centered_le _ _).trans (le_trans ?_ c.raw_le)
  refine le_trans (clip_test c.law c.raw (X*√(l*s.value)) (1-c.E₀)) ?_
  exact c.law.ex_mono fun x =>
    pow_le_pow_left₀ (l2Norm_nonneg _) (c.projection₀.one_sub.l2Norm_mulVec_le _) _

theorem block_lower (tiny : selectionError k ≤ 1/10^20) :
    3/5*(l*s.value) ≤ Radial.energy c.law c.block := by
  have nn := mul_nonneg (zero_lt_one.trans c.large).le s.value_nonneg
  linarith only [c.raw_lower tiny,c.block_error,mul_le_mul_of_nonneg_right tiny nn,nn,
    energy_near c.law c.raw c.block]

theorem block_norm (x : Segment G l) : l2Norm (c.block x) ≤ 2*(X*√(l*s.value)) := by
  have xp := h.reg.positive
  have h1 (y : Segment G l) : l2Norm (c.compressed y) ≤ X*√(l*s.value) :=
    (c.projection₀.one_sub.l2Norm_mulVec_le _).trans (clip_bound _ (by positivity) y)
  exact centered_bound _ _ h1 _

theorem block_direction (u : G → ℂ) :
    (c.law.ex fun x => Radial.dot u (c.block x)^2) ≤
      9*(l*s.value)/r * l2Norm u^2 := by
  have lp := zero_lt_one.trans c.large
  have first := directional c.law c.first_positive.isHermitian
    c.projection₀.one_sub.isHermitian (by positivity) c.raw_test u
  apply (scalar_centered_le c.law c.compressed u).trans
  refine le_trans ?_ (first.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right c.complement (sq_nonneg (l2Norm u)))
      (by positivity)).trans_eq (by ring)))
  apply c.law.ex_mono
  intro x
  simp only [compressed,trimmed,clip]
  split
  · rw [mulVec_zero]
    simp only [Radial.dot,dotProduct_zero,Complex.zero_re,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact sq_nonneg _
  · exact le_rfl

end BabaiDiameter.LogLog.Window.Cut
