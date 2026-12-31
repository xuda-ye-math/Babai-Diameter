import BabaiDiameter.LogLog.CentralStep

/-! In the small-table case the width alternative excludes disjoint
pairs at every word radius up to the common ceiling. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Scales
variable (s : Scales)

theorem W_root {i n : ℕ} (size : i*n ≤ 1000) (np : 0 < n) :
    s.ℓ^i ≤ s.W^(1/(n:ℝ):ℝ) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have a := rpow_le_rpow (pow_nonneg s.ℓp.le _) (s.ℓpow size) (by positivity : 0 ≤ 1/(n:ℝ))
  rw [pow_mul,← rpow_natCast_mul (pow_nonneg s.ℓp.le _),mul_one_div_cancel p.ne',
    rpow_one] at a
  exact a

theorem ellZ : s.ℓ^2 ≤ s.Z :=
  (s.W_root (by decide : 2*2 ≤ 1000) (by decide)).trans
    (rpow_le_rpow_of_exponent_le s.W1 (by norm_num))

theorem ceiling : 2*s.W^5 ≤ exp s.Z := by
  rw [← log_le_iff_le_exp (mul_pos (by norm_num) (pow_pos s.Wp _)),
    log_mul (by norm_num) (pow_pos s.Wp _).ne',log_pow,s.logW]
  push_cast
  exact le_trans (by nlinarith only [s.ℓ_large,log_two_lt_d9]) s.ellZ

theorem ceiling_room : log (exp s.Z+2*s.W^5) ≤ 2*s.Z := by
  have b : 0 < exp s.Z+2*s.W^5 :=
    add_pos (exp_pos _) (mul_pos (by norm_num) (pow_pos s.Wp _))
  refine (log_le_log b (add_le_add le_rfl s.ceiling)).trans ?_
  rw [← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [s.Z1,log_two_lt_d9]

theorem ceiling_le : exp s.Z+2*s.W^5 ≤ (s.U:ℝ) := by
  rw [← log_le_log_iff (add_pos (exp_pos _) (mul_pos (by norm_num) (pow_pos s.Wp _))) s.Up]
  refine s.ceiling_room.trans (le_trans ?_ s.Ulo)
  exact (mul_le_mul_of_nonneg_right (by linarith only [s.ℓ_large] : 2 ≤ s.ℓ) s.Zp.le).trans
    (by rw [mul_comm]; exact s.Zell.trans (le_mul_of_one_le_right s.Wp.le s.ℓ1))

end Scales

structure Low (x : Stage s) : Prop where
  big : s.J ≤ x.b
  small : x.b ≤ s.bStar
  low : x.growth s.R ≤ 2*x.b
  upper : ∀ a : ℝ, (s.R:ℝ) ≤ a → x.growth a ≤ x.b*a^(1/s.ℓ)
  fit : ball x.A (exp s.Z) ⊆ x.f.V.sets s.short
  central : ∀ u ∈ ball x.A (exp s.Z), u ≠ 1 → ∀ v ∈ ball x.A (exp s.Z), v ≠ 1 →
    v ∉ centralizer (normalClosure ({u} : Set x.f.Q) : Set x.f.Q)

theorem World.low (w : World s) {cut : Cutoff s.a.A s.P} {M : ℝ} {x : Stage s}
    (st : x.Stalled cut M) (small : x.b ≤ s.bStar) : Low x := by
  have wp := s.Wp
  have one := one_le_exp s.Zp.le
  have fit := (x.words (exp_pos s.Z).le).trans
    (x.short cut st.ready ((le_add_of_nonneg_right (by positivity)).trans s.ceiling_le))
  refine ⟨st.big,small,st.low,fun a ha =>
    (x.word_growth (s.Rp.le.trans ha)).trans (st.power ha),fit,?_⟩
  intro u hu nu v hv nv com
  apply st.blocked
  apply width_drop x cut st.ready small M w.e w.ready.lifts one s.ceiling_le
    s.ceiling_room _ u v hu hv nu nv
  · intro g
    exact mem_centralizer_iff.mp com _
      (Normal.conj_mem _ (subset_normalClosure (Set.mem_singleton _)) g)
  intro z hz nz
  have al : x.A ⊆ x.f.V.sets ((s.P:ℝ)^10) :=
    (subset_ball one).trans (fit.trans (x.f.V.mono
      (s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide)))))
  obtain ⟨F,sub,_,neg⟩ := w.conjugators x.f x.A x.good al z nz hz
  have le : s.W^5/10 ≤ s.W^5 := div_le_self (by positivity) (by norm_num)
  exact fun sm => neg (sm.subgroup (Subgroup.closure_mono
    (Set.image_mono (Finset.coe_subset.mpr (sub.trans (ball_mono le))))))

end BabaiDiameter.LogLog
