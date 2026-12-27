import BabaiDiameter.Segment.Normalize
import BabaiDiameter.Walk.Length

/-! Comparing a concatenation of centered segments to the actual product. -/
set_option autoImplicit false
namespace BabaiDiameter.CutData
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m} (c : CutData s l)

noncomputable def product {M : ℕ} (x : Trial G l M) := Radial.endpoint c.finish x

noncomputable def actual {M : ℕ} (x : Trial G l M) := jump s.vector (c.product x)

noncomputable def untrimmed {M : ℕ} (x : Trial G l M) :=
  mart c.finish (regularAction G) c.full x

variable {M : ℕ}

theorem centered_error :
    Radial.energy (c.experiment M) (fun x => c.untrimmed x - c.total x) ≤
      4768*selectionError k*(M*l*s.value) := by
  have hz : mean c.law (fun x => c.full x - c.block x) = 0 := by
    rw [mean_sub,c.full_mean,c.block_zero,sub_zero]
  simp only [experiment,untrimmed,total,← mart_sub,mart_energy _ _ hz]
  exact (mul_le_mul_of_nonneg_left c.full_error (Nat.cast_nonneg M)).trans_eq (by ring)

theorem segment_drift (x : Segment G l) :
    l2Norm (jump s.vector (c.finish x) - c.full x) ≤ l*(√s.value / radiusScale k X ^ 700) := by
  have le := s.drift c.small
  rw [← complexVector_norm,← mean_jump] at le
  have eq : jump s.vector (c.finish x) = mart id (regularAction G) (jump s.vector) x :=
    (mart_jump id s.vector x).symm
  rw [eq,full,← mart_sub]
  simp only [FailedWindow.Selected.uncut,centered,sub_sub_cancel]
  exact (mart_bound _ _ _ (fun _ => le) _).trans
    (mul_le_mul_of_nonneg_right c.floor_bounds.2 (by
      have := h.critical.radius_exceeds
      positivity))

theorem product_drift (x : Trial G l M) :
    l2Norm (c.actual x - c.untrimmed x) ≤ (M*l)*(√s.value / radiusScale k X ^ 700) := by
  rw [actual,product,← mart_jump,untrimmed,← mart_sub,mul_assoc]
  exact mart_bound _ _ _ c.segment_drift _

omit [IsSimpleGroup G] in
include c in
theorem many_steps (hm : (M:ℝ) = X^10) {n : ℕ} (hn : 32 ≤ n) :
    M*l / (radiusScale k X)^n ≤ selectionError k := by
  have qp := h.critical.radius_exceeds
  have reg := h.critical.regime
  have ml : (M:ℝ)*l ≤ radiusScale k X ^ 31 := by
    rw [hm,pow_succ _ 30,mul_comm (_^30)]
    exact mul_le_mul (reg.dominates_fixed (m:=10) (by norm_num)) c.upper (by linarith [c.two])
      (zero_lt_one.trans qp).le
  refine le_trans ?_ reg.inverse_le_error
  rw [div_le_div_iff₀ (by positivity) reg.positive,one_mul]
  apply le_trans (b:=radiusScale k X ^ 32) _ (pow_le_pow_right₀ qp.le hn)
  rw [pow_succ]
  apply mul_le_mul ml _ reg.positive.le (by positivity)
  simpa only [pow_one] using reg.dominates_fixed (m:=1) (by norm_num)

theorem drift_energy (hm : (M:ℝ) = X^10) :
    Radial.energy (c.experiment M) (fun x => c.actual x - c.untrimmed x) ≤
      selectionError k * (M*l*s.value) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  apply (c.experiment M).ex_le_const
  intro x
  apply le_trans (pow_le_pow_left₀ (l2Norm_nonneg _) (c.product_drift x) 2)
  rw [mul_pow,div_pow,sq_sqrt vp.le,← pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (c.many_steps hm (n:=700*2) (by decide))
    (by positivity))
  exact le_of_eq (by ring)

theorem actual_error (hm : (M:ℝ) = X^10) :
    Radial.energy (c.experiment M) (fun x => c.actual x - c.total x) ≤
      9538*selectionError k*(M*l*s.value) := by
  exact (energy_diff _ _ c.untrimmed _).trans (by
    linarith only [c.drift_energy hm,c.centered_error (M:=M)])

theorem total_energy (M : ℕ) :
    Radial.energy (c.experiment M) c.total ≤ M*l*s.value := by
  unfold experiment total
  rw [mart_energy _ _ c.block_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left c.block_upper (Nat.cast_nonneg _)

end BabaiDiameter.CutData
