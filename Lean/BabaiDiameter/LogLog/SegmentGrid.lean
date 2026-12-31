import BabaiDiameter.LogLog.Segment
import BabaiDiameter.LogLog.LowGridBudget

/-! Selecting one interval with slow growth of both the volume and the
largest centralizer of a nonidentity element. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

private theorem grid_horizon {s : Scales} (w : World s) :
    let v := s.q*s.ℓ
    (v^100)^Low.Grid.steps v*(s.R:ℝ)^(0.04:ℝ) ≤ (s.R:ℝ)^(0.041:ℝ) := by
  intro v
  have v1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le s.q1 s.ℓ1
  have vp := zero_lt_one.trans_le v1
  have n : (Low.Grid.steps v:ℝ) ≤ 101*√v := by
    unfold Low.Grid.steps
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 100*√v),one_le_sqrt.mpr v1]
  have room : 20200*v ≤ 0.001*s.J := by
    have q : 20200000 ≤ s.q := (by norm_num : (20200000:ℝ) ≤ 10^8).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide)).trans w.large)
    unfold v
    linarith only [s.Jlo,mul_le_mul_of_nonneg_right q (mul_nonneg s.qp.le s.ℓp.le)]
  have cost : (Low.Grid.steps v:ℝ)*(100*log v) ≤ 20200*v := by
    calc
      _ ≤ (101*√v)*(100*(2*√v)) :=
        mul_le_mul n (mul_le_mul_of_nonneg_left (Low.Grid.logarithm vp) (by norm_num))
          (mul_nonneg (by norm_num) (log_nonneg v1)) (by positivity)
      _ = 20200*v := by linarith only [sq_sqrt vp.le]
  have rp := s.Rp
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat,log_rpow rp,log_rpow rp]
  change (Low.Grid.steps v:ℝ)*(100*log v)+0.04*s.J ≤ 0.041*s.J
  linarith only [cost,room]

theorem grid {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (w : World s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (many : ¬ Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ))) :
    let v := s.q*s.ℓ
    ∃ a : ℝ, 1 ≤ a ∧ v^100*a ≤ (s.R:ℝ)^(0.041:ℝ) ∧
      x.fLog (v^100*a) ≤ x.fLog a+x.base/√v ∧
      ∃ y ∈ x.balls.sets a, y ≠ 1 ∧ x.base/v ≤ center x.balls a y ∧
        Thin x.balls (v^100*a) (√(x.base*center x.balls a y)) := by
  intro v
  have bp := (s.Jp.trans_le st.big).trans_le x.base_lower
  have v1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le s.q1 s.ℓ1
  have vp := zero_lt_one.trans_le v1
  let r (i : ℕ) := (v^100)^i*(s.R:ℝ)^(0.04:ℝ)
  have r0 : r 0 = (s.R:ℝ)^(0.04:ℝ) := by simp [r]
  have r1 : 1 ≤ r 0 := by rw [r0]; exact one_le_rpow s.R1 (by norm_num)
  have rm : Monotone r := fun _ _ ij => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ v1) ij) (rpow_nonneg s.Rp.le _)
  have rp (i : ℕ) : 0 ≤ r i := zero_le_one.trans (r1.trans (rm (Nat.zero_le i)))
  have fit : r (Low.Grid.steps v) ≤ (s.R:ℝ)^(0.041:ℝ) := grid_horizon w
  have limit := fit.trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.041:ℝ) ≤ 0.08))
  have endthin := thin.mono (rp _) limit le_rfl
  have start : ¬ Thin x.balls (r 0) (x.base/v) := by rw [r0]; exact many
  unfold Thin at start
  push Not at start
  obtain ⟨a,ha,na,high⟩ := start
  have selection (i : ℕ) : ∃ y ∈ x.balls.sets (r i), y ≠ 1 ∧
      Thin x.balls (r i) (center x.balls (r i) y) := by
    let D := (x.balls.sets (r i)).filter (· ≠ 1)
    have ne : D.Nonempty := ⟨a,Finset.mem_filter.mpr
      ⟨x.balls.mono (rm (Nat.zero_le i)) ha,na⟩⟩
    obtain ⟨y,hy,best⟩ := D.exists_max_image (center x.balls (r i)) ne
    exact ⟨y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2,
      fun z hz nz => best z (Finset.mem_filter.mpr ⟨hz,nz⟩)⟩
  choose z mem nz best using selection
  let c (i : ℕ) := center x.balls (r i) (z i)
  let g (i : ℕ) := x.fLog (r i)
  have gm : Monotone g := fun i _ ij => Active.fLog_mono x (rp i) (rm ij)
  have cm : Monotone c := fun i j ij => (center_mono x.balls (rp i) (rm ij) _).trans
    (best j _ (x.balls.mono (rm ij) (mem i)) (nz i))
  have clo : x.base/v ≤ c 0 := high.le.trans (best 0 _ ha na)
  have floor : x.base/v^2 ≤ c 0 :=
    (div_le_div_of_nonneg_left bp.le vp (le_self_pow₀ v1 (by decide))).trans clo
  have cap : r (Low.Grid.steps v) ≤ (s.R:ℝ)^1200 := by
    apply fit.trans
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le s.R1 (by norm_num)
  have gh : g (Low.Grid.steps v) ≤ 2*x.base :=
    (Active.fLog_mono x (rp _) cap).trans (st.high.trans (by linarith only [bp]))
  have ch : c (Low.Grid.steps v) ≤ x.base/10 := endthin _ (mem _) (nz _)
  obtain ⟨i,lt,slow,ok⟩ := Low.Grid.interval bp v1 g c gm cm
    (bp.le.trans (Active.fLog_mono x zero_le_one r1)) floor gh (ch.trans (by linarith only [bp]))
  have next : v^100*r i = r (i+1) := by
    unfold r
    rw [pow_succ' (v^100) i,mul_assoc]
  have cl := clo.trans (cm (Nat.zero_le i))
  have cp : 0 ≤ c i := (div_nonneg bp.le vp.le).trans cl
  have cu := (cm lt.le).trans ch
  have root : 2*c i ≤ √(x.base*c i) := by
    apply le_sqrt_of_sq_le
    have four : 4*c i ≤ x.base := by linarith only [cu,bp]
    linarith only [mul_le_mul_of_nonneg_right four cp]
  refine ⟨r i,r1.trans (rm (Nat.zero_le i)),next.le.trans ((rm lt).trans fit),
    by rw [next]; exact slow,z i,mem i,nz i,cl,?_⟩
  rw [next]
  exact fun y hy ny => (best (i+1) y hy ny).trans (ok.trans root)

end BabaiDiameter.LogLog.Bridge
