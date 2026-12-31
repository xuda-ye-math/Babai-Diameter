import BabaiDiameter.LogLog.LocalDepthShort
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit truncation, action and nilpotent depths for the soluble
section estimate. All logarithms are natural. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.LocalDepth
open Real Subgroup

def generators (Z : ℕ) := 2*Z
def truncation (Z : ℕ) := ⌈(10^11:ℝ) * log Z⌉₊
def actionDepth (Z : ℕ) := ⌈4 * (10^9:ℝ) * log Z⌉₊
def classDepth (Z : ℕ) := ⌈10 * log (Z:ℝ)⌉₊
def radius (Z : ℕ) (b : ℝ) (i : ℕ) := 8^i * (2 * ((generators Z:ℝ) * b))

variable {Z : ℕ} (large : 10^30 ≤ Z)
include large

theorem zpos : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)

theorem log_large : 1 ≤ log (Z:ℝ) := by
  have h : 2^2 ≤ (Z:ℝ) := by exact_mod_cast (show 2^2 ≤ Z by omega)
  have u := log_le_log (by positivity) h
  rw [log_pow,Nat.cast_ofNat] at u
  linarith only [u,log_two_gt_d9]

theorem truncation_le : (truncation Z:ℝ) ≤ (10^11:ℝ)*log Z + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (zero_le_one.trans (log_large large)))).le

theorem generator_depth : generators Z * truncation Z ≤ Z^3 := by
  have h : (10:ℝ)^30 ≤ Z := by exact_mod_cast large
  have z := zpos large
  have le : 2 * (truncation Z:ℝ) ≤ (Z:ℝ)^2 := by
    linarith only [truncation_le large, log_le_sub_one_of_pos z,mul_le_mul_of_nonneg_left h z.le]
  unfold generators
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left le z.le]

theorem action_room (d : ℕ) (pos : 1 ≤ d) (small : d ≤ generators Z * truncation Z) :
    ⌈(10^9:ℝ) * log (2*(d:ℝ))⌉₊ ≤ actionDepth Z := by
  apply Nat.ceil_mono
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr pos
  have h : (d:ℝ) ≤ (Z:ℝ)^3 := by exact_mod_cast small.trans (generator_depth large)
  have b := log_le_log dp h
  rw [log_pow,Nat.cast_ofNat] at b
  rw [log_mul (by norm_num) dp.ne']
  linarith only [b,log_large large,log_two_lt_d9]

theorem class_room :
    Z * (generators Z * truncation Z) + 1 ≤ 2 ^ classDepth Z := by
  have z2 : 2 ≤ Z := by omega
  have le : Z * (generators Z * truncation Z) + 1 ≤ Z^5 := by
    have x := Nat.mul_le_mul_left Z (generator_depth large)
    rw [← pow_succ'] at x
    have q := Nat.mul_le_mul_right (Z^4) z2
    rw [← pow_succ'] at q
    change Z * (generators Z * truncation Z) ≤ Z^4 at x
    change 2*Z^4 ≤ Z^5 at q
    have p : 0 < Z^4 := pow_pos (by omega) _
    omega
  apply le.trans
  have z := zpos large
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  have a : 10*log (Z:ℝ) ≤ classDepth Z := Nat.le_ceil _
  have b : (0.5:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (classDepth Z))]

theorem depth_room : actionDepth Z + (classDepth Z + 1) < truncation Z := by
  have lg := log_large large
  have n := zero_le_one.trans lg
  have a : (actionDepth Z:ℝ) < 4 * (10^9:ℝ) * log Z + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have b : (classDepth Z:ℝ) < 10 * log Z + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have low : (10^11:ℝ) * log Z ≤ truncation Z := Nat.le_ceil _
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [lg,a,b,low]

theorem radius_span {i : ℕ} (hi : i ≤ truncation Z) :
    8^i * (2 * (generators Z:ℝ)^2) ≤ (Z:ℝ) ^ (10^12:ℕ) := by
  have z := zpos large
  have l : 0 < (generators Z:ℝ) := by unfold generators; positivity
  have gp : log (generators Z:ℝ) = log 2 + log (Z:ℝ) := by
    unfold generators
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) z.ne']
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by positivity),log_pow,log_pow,gp,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat]
  have k := (Nat.cast_le (α:=ℝ)).mpr hi
  have u := log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  linarith only [k,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) i),
    log_two_lt_d9,truncation_le large,log_large large]

theorem radius_room {i : ℕ} (hi : i ≤ truncation Z) {b : ℝ} (bp : 0 < b) :
    (generators Z:ℝ) * radius Z b i ≤ b * (Z:ℝ)^(10^12:ℕ) := by
  unfold radius
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left (radius_span large hi) bp.le)

theorem start_room {b : ℝ} (bp : 0 < b) : b ≤ radius Z b 0 := by
  have l : 1 ≤ (generators Z:ℝ) := by
    exact_mod_cast (show 1 ≤ generators Z by unfold generators; omega)
  unfold radius
  rw [pow_zero,one_mul]
  linarith only [bp,le_mul_of_one_le_left bp.le l]

omit large in
theorem next_room {b : ℝ} (bp : 0 < b) (i : ℕ) :
    2*((generators Z:ℝ)*b) + 4*radius Z b i ≤ radius Z b (i+1) := by
  have p := le_mul_of_one_le_left
    (show 0 ≤ 2*((generators Z:ℝ)*b) by positivity)
    (one_le_pow₀ (n:=i) (show (1:ℝ) ≤ 8 by norm_num))
  unfold radius
  rw [pow_succ]
  linarith only [p,show 0 ≤ (generators Z:ℝ)*b by positivity]

variable {G : Type*} [Group G] {V : BallSystem G} {b : ℝ}

theorem small_of_volume (bp : 0 < b)
    (vol : log ((V.sets (b * (Z:ℝ)^(10^12:ℕ))).card : ℝ) ≤ Z)
    {i : ℕ} (hi : i ≤ truncation Z) : Small V (generators Z) (radius Z b i) := by
  apply lt_of_le_of_lt (Finset.card_le_card (V.mono (radius_room large hi bp)))
  have z := zpos large
  have p := V.positive (show 0 ≤ b*(Z:ℝ)^(10^12:ℕ) by positivity)
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat,
    ← log_lt_log_iff (Nat.cast_pos.mpr p) (by positivity),log_pow]
  apply lt_of_le_of_lt vol
  unfold generators
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_lt_mul_of_pos_left log_two_gt_d9 z,z]

end BabaiDiameter.LogLog.LocalDepth
