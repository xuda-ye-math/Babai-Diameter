import BabaiDiameter.LogLog.LowSocle

/-! Volume loss to the soluble part and to the quotient are estimated
separately on the same short generating alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

structure Lens (x : Stage s) (a : ℝ) where
  I : Type
  [f : Fintype I]
  [de : DecidableEq I]
  N : x.f.Q → Matrix I I ℂ
  b : ℝ
  ap : 0 < a
  initial : 2*a ≤ (s.R:ℝ)
  cover : 2*a*L s.J ≤ b
  lim : b ≤ reach s.J
  rank : (Fintype.card I:ℝ)*s.J ≤ 10^21*x.b
  chart : Blocks.Chart (wordBalls x.A) b (Y s.J) N

attribute [instance] Lens.f Lens.de

theorem short_boundary (s : Scales) : s.short ≤ (s.P:ℝ)^35 := by
  have a := s.ℓ_le.trans s.W_le_P
  have b : 2 ≤ (s.P:ℝ) := by linarith only [a,s.ℓ_large]
  unfold Scales.short
  apply (mul_le_mul_of_nonneg_right b (pow_nonneg s.Pp.le _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ s.P1 (by decide)

namespace Lens
variable {a : ℝ} (l : Lens x a) {E : Finset x.f.Q}
include l

theorem vol (u : Span s s.J) (h : Low x) : x.growth (l.b*(Y s.J)^50) ≤ Y s.J := by
  have p := zero_le_one.trans (u.Lp.trans u.LY)
  exact (volume_mono (wordBalls x.A) (l.chart.nn 50)
    (mul_le_mul_of_nonneg_right l.lim (pow_nonneg p _))).trans (u.chart_volume h)

theorem differences (sub : E ⊆ ball x.A a) : Depth.diff E ⊆ ball x.A (2*a) := by
  intro z hz
  obtain ⟨b,hb,c,hc,rfl⟩ := Depth.mem_diff.mp hz
  rw [two_mul]
  exact (wordBalls x.A).mul l.ap.le l.ap.le ((wordBalls x.A).inv (sub hb)) (sub hc)

theorem soluble (u : Span s s.J) (h : Low x) (sub : E ⊆ ball x.A a) (ne : E.Nonempty)
    [Group.IsSolvable (closure (Depth.diff E:Set x.f.Q))] :
    log (E.card:ℝ) ≤ 10^9*Fintype.card l.I := by
  have ap := l.ap
  have len := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*a) u.Lp).trans l.cover
  have sh := (l.differences sub).trans (ball_mono len)
  have deep := u.short_depth h (closure (Depth.diff E:Set x.f.Q))
    ⟨_,rfl,Finset.coe_subset.mpr (sh.trans (ball_mono
      (by linarith only [l.lim,u.reach_pos] : l.b ≤ 3*reach s.J)))⟩
  obtain ⟨v,hv⟩ := ne
  have one : 1 ∈ Depth.diff E := Depth.mem_diff.mpr ⟨v,hv,v,hv,inv_mul_cancel _⟩
  have mono : E.card ≤ (Depth.diff E).card :=
    Finset.card_le_card_of_injOn (fun t => v⁻¹*t)
      (fun t ht => Depth.mem_diff.mpr ⟨v,hv,t,ht,rfl⟩)
      (mul_right_injective _).injOn
  refine (log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hv⟩))
    (Nat.cast_le.mpr mono)).trans (soluble_table l.chart (l.vol u h) _ sh deep u.cost
      ⟨_,one⟩ one ?_)
  intro z hz
  obtain ⟨v,hv,y,hy,rfl⟩ := Depth.mem_diff.mp hz
  exact Depth.mem_diff.mpr ⟨y,hy,v,hv,by group⟩

def Strong := Gap ((wordBalls x.A).sets (l.b*Y s.J^300)) (1/10^242) l.N

set_option maxHeartbeats 550000 in
theorem loss (p : Funds w r) (h : Low x) (sub : E ⊆ ball x.A a) (ne : E.Nonempty)
    (sm : Small s.B (closure (Depth.diff E:Set x.f.Q))) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ 30000*w.e.C*Fintype.card l.I ∧
      (∀ b : ℝ, Detection.Lower (wordBalls x.A) l.b (Y s.J) l.N b →
        H*b ≤ 30000*w.e.C*Fintype.card l.I*log (2*Fintype.card l.I)^2) ∧
      log (E.card:ℝ) ≤ 10^9*Fintype.card l.I + (1+3*(w.e.b:ℝ))*1000*H*log (2+H) := by
  have u := narrow w
  let J := closure (Depth.diff E:Set x.f.Q)
  let : Fintype J := Fintype.ofFinite _
  have ctl : Controlled (wordBalls x.A) (2*a) J :=
    ⟨_,rfl,Finset.coe_subset.mpr (l.differences sub)⟩
  have len := l.initial.trans (u.le_exp.trans (exp_le_exp.mpr u.high))
  have mem : Controlled x.f.V ((s.P:ℝ)^35) J :=
    ⟨_,rfl,Finset.coe_subset.mpr (((l.differences sub).trans (ball_mono len)).trans
      (h.fit.trans (x.f.V.mono (short_boundary _))))⟩
  obtain ⟨m⟩ := w.amplified x.f
  obtain ⟨R,n,sol,red,num⟩ := radical_size w.ready (w.data m) J sm mem
  obtain ⟨B,be,bn,le,bs⟩ := PackingReduction.soluble ne rfl R
  have base := l.soluble u h (be.trans sub) bn

  let φ := QuotientGroup.mk' R
  have : Group.IsSolvable φ.ker := (QuotientGroup.ker_mk' R).symm ▸ sol
  obtain ⟨S,inc,sh,kernel⟩ := p.socle h (mul_pos (by norm_num) l.ap) l.initial ctl φ
    red (QuotientGroup.mk'_surjective R) num
  have stop := u.stop h φ S (kernel.mono
    (mul_le_mul_of_nonneg_left (l.cover.trans l.lim) (by norm_num)))
  have vol := LocalVisible.restrict_volume (V:=wordBalls x.A) (H:=J)
    (t:=l.b*Y s.J^50) (l.chart.nn 50) le_rfl (l.vol u h)
  obtain ⟨H,nn,small,rate,mass⟩ := local_radical w.e (l.chart.restrict J) vol φ red S
    (inc.trans (((wordBalls x.A).restrict J).mono l.cover)) sh stop u.cost
  exact ⟨H,nn,small,fun b low => rate b (low.restrict J),le.trans (add_le_add base mass)⟩

end Lens
end Low
end BabaiDiameter.LogLog
