import BabaiDiameter.LogLog.LowTestScale

/-! On the narrow window, either the full trace test succeeds or
a short element has a centralizer of large logarithmic size. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

set_option maxRecDepth 4200

structure Success (x : Stage s) where
  l : Lens x (L s.J)
  wide : l.b = (Y s.J)^2
  gap : l.Strong
  lift : Lifted (ball x.A (l.b*(Y s.J)^300)) (1/(Y s.J)^900) l.N

namespace Span
variable (u : Span s s.J)
include u

theorem end_le : reach s.J ≤ s.R :=
  (u.inside.trans u.within).trans_eq (exp_log s.Rp)

theorem full : 2*(zone s.J+2) ≤ s.R :=
  (le_mul_of_one_le_right (by linarith only [u.zp] : 0 ≤ 2*(zone s.J+2)) u.Lp).trans
    (u.ample.trans u.end_le)

theorem spare : 2*(L s.J:ℝ) ≤ s.R := by
  have p := lp s.J
  refine le_trans ?_ (u.ample.trans u.end_le)
  exact mul_le_mul_of_nonneg_right (by linarith only [u.zp]) p.le

theorem acc :
    1/(Q s.J)^5 + 1/(samples s.J:ℝ)^970 ≤ 1/(Y s.J)^900 := by
  let y := Y s.J
  have p : 0 < y := zero_lt_one.trans_le u.y1
  have b := one_div_le_one_div_of_le (pow_pos p _) u.highprec
  have k := one_div_le_one_div_of_le (pow_pos p _) (u.prec.trans
    (le_self_pow₀ u.q1 (by decide : 5 ≠ 0)))

  apply (add_le_add k b).trans
  rw [← add_div,div_le_div_iff₀ (pow_pos p _) (pow_pos p _),one_mul]
  have le : 1+1 ≤ y^100 := (by linarith only [u.largeY] : 1+1 ≤ Y s.J).trans
    (le_self_pow₀ u.y1 (by decide))
  apply (mul_le_mul_of_nonneg_right le (pow_nonneg p.le _)).trans
  rw [← pow_add]

theorem base (h : Low x) (z : Compression x s.J) : Nonempty (Lens x (zone s.J+2)) := by
  refine ⟨⟨Fin z.d,z.M,reach s.J,by linarith only [u.zp],u.full,u.ample,le_rfl,?_,
    u.chart h z⟩⟩
  rw [Fintype.card_fin]
  linarith only [Compression.rank (z:=z) h,h.bp]

theorem size (h : Low x) (z : Compression x s.J) :
    (Fintype.card (Fin z.d):ℝ) ≤ (samples s.J:ℝ)^3 := by
  rw [Fintype.card_fin]
  exact (by linarith only [z.size h u,z.dp] : (z.d:ℝ) ≤ (L s.J:ℝ)^2).trans
    (u.Y2.trans (u.ys.trans (le_self_pow₀ u.sample1 (by decide))))

end Span

set_option maxRecDepth 18000 in
theorem tight {a b : ℝ} (p : 0 < b) (le : b^1000 ≤ a^970) :
    1/a^970 ≤ Diagonal.tiny b 1000 := by
  unfold Diagonal.tiny
  apply one_div_le_one_div_of_le _ le
  positivity

set_option maxHeartbeats 700000 in
theorem test (h : Low x) (u : Span s s.J) (z : Compression x s.J)
    (pass : Trace.LocalTests (wordBalls x.A) Trace.tests (sampleBall s.J) (ball x.A (zone s.J))) :
    Nonempty (Success x) := by
  let j := s.J
  let V := wordBalls x.A
  have inc : ball x.A (zone j) ⊆ table x j := ball_mono (u.zv.trans u.inside)
  have model := z.model.restrict inc (V.one (zero_le_one.trans u.zp))
    (fun _ a => mem_ball_inv a) le_rfl
  have sep := z.sep.mono inc le_rfl
  have prec := one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le u.sample1) _)
    (u.room_samples.trans (le_self_pow₀ u.q1 (by decide : 9 ≠ 0)))
  have vol := (u.volume_limit h (u.test_dom.trans (u.zv.trans u.inside))).trans (u.LY.trans u.ys)
  unfold sampleBall at vol
  obtain ⟨y,hy,ny,_⟩ := Grid.best h u.ly1
  have dom : V.sets ((samples j:ℝ)^20000*sampleBall j) ⊆ ball x.A (zone j) := by
    unfold zone
    exact Finset.Subset.refl _
  have eq : fieldSize j*(samples j:ℝ)^1500 ≤ sampleBall j := by unfold sampleBall; exact le_rfl
  obtain ⟨I,f,d,N,_,hi,m,b,g,lift⟩ := trace_gap model sep u.many (u.size h z) prec
    u.fp.le eq dom vol pass hy ny

  have a : (Fintype.card I:ℝ) ≤ 3*(z.d:ℝ) := by
    rw [Fintype.card_fin] at hi
    exact_mod_cast hi
  have c : Blocks.Chart V ((Y j)^2) (Y j) N := by
    refine ⟨u.largeY,sq_nonneg _,a.trans ((z.size h u).trans u.Y2),?_,b⟩
    have pr : 1/(samples s.J:ℝ)^970 ≤ Diagonal.tiny (Y s.J) 1000 :=
      tight (zero_lt_one.trans_le u.y1) u.highprec
    exact m.restrict (Finset.Subset.refl _) m.one m.inv pr
  have len : 2*(L j:ℝ)*L j ≤ Y j^2 := by
    rw [mul_assoc,← sq]
    exact u.Ylo.trans (le_self_pow₀ u.y1 (by decide))
  have rle : Y j^2 ≤ reach j :=
    u.sy.trans ((le_self_pow₀ u.sample1 (by decide : 31000 ≠ 0)).trans u.roomier)
  have rank : (Fintype.card I:ℝ)*j ≤ 10^21*x.b := by
    unfold j
    linarith only [mul_le_mul_of_nonneg_right a s.Jp.le,Compression.rank (z:=z) h,h.bp]
  let l : Lens x (L j) := ⟨I,N,Y j^2,lp _,u.spare,len,rle,rank,c⟩
  have len' : V.sets (fieldSize j) ⊆ table x j :=
    (V.mono (u.fields.trans u.test_dom)).trans inc
  exact ⟨⟨l,rfl,g,(lift _ (z.lift.mono len' le_rfl)).mono (Finset.Subset.refl _) u.acc⟩⟩

end Low
end BabaiDiameter.LogLog
