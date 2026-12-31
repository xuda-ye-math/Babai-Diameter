import BabaiDiameter.LogLog.ScreenSettings

/-! Uniform constants for the two finite differences and the moment order. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open Real Moments
open BabaiDiameter.Testing (Scale)

private theorem choose_constants {α : ℝ} (ap : 0 < α) (a1 : α ≤ 1) :
    ∃ u : Settings α, 10^7/u.ζ ≤ u.K ∧ 8000*(2:ℝ)^u.j*(10000/u.η^2) ≤ u.K ∧
      20*log (u.D.card:ℝ) ≤ u.K := by
  let c := α^2/4
  let δ := c^2/10^8
  let η := δ/1000
  let ξ := η^3/10^10
  have cp : 0 < c := by unfold c; positivity
  have dp : 0 < δ := by unfold δ; positivity
  have hp : 0 < η := by unfold η; positivity
  have xp : 0 < ξ := by unfold ξ; positivity
  have ca : c ≤ α/4 :=
    div_le_div_of_nonneg_right (pow_le_of_le_one ap.le a1 (by decide)) (by norm_num)
  have cs : c ≤ 1 := by linarith only [ca,a1]
  have dc : δ ≤ c :=
    (div_le_self (sq_nonneg c) (by norm_num : (1:ℝ) ≤ 10^8)).trans
      (pow_le_of_le_one cp.le cs (by decide))
  have ds := dc.trans cs
  have hs : η ≤ 1/1000 := div_le_div_of_nonneg_right ds (by norm_num)
  have xh : ξ ≤ η :=
    (div_le_self (by positivity : 0 ≤ η^3) (by norm_num : (1:ℝ) ≤ 10^10)).trans
      (pow_le_of_le_one hp.le (by linarith only [hs]) (by decide))
  obtain ⟨D,net⟩ := phase_net hp
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(20/c)/ξ)
  have jc : 2*(20/c) ≤ exp (ξ*j) :=
    ((div_le_iff₀' xp).mp hj.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  let ζ := ξ/(2:ℝ)^j
  have zp : 0 < ζ := by unfold ζ; positivity
  have zs : ζ ≤ ξ := div_le_self xp.le (one_le_pow₀ (by norm_num))
  have zd := zs.trans xh
  have za := zd.trans ((div_le_self dp.le (by norm_num : (1:ℝ) ≤ 1000)).trans (dc.trans ca))
  let K := max 1000 (max (10^7/ζ) (max (8000*(2:ℝ)^j*(10000/η^2)) (20*log D.card)))
  let u : Settings α := ⟨c,δ,η,ξ,ζ,j,D,K,ap,a1,rfl,cp,cs,rfl,dp,ds,rfl,hp,hs,xp,
    le_rfl,net,jc,zp,zs,za,zd,div_mul_cancel₀ _ (by positivity),le_max_left _ _⟩
  refine ⟨u,?_,?_,?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

private theorem moment_order {η w H : ℝ} {j : ℕ} (wp : 0 < w)
    (hp : 0 < η) (hs : η ≤ 1/1000)
    (room : 8000*(2:ℝ)^j*(10000/η^2)*w ≤ H) :
    ∃ N : ℕ, 10000 ≤ η^2*N ∧ 4000*w*((N*2^j:ℕ):ℝ) ≤ H ∧
      H ≤ 8000*w*((N*2^j:ℕ):ℝ) := by
  let d := 4000*w*(2:ℝ)^j
  let N := ⌊H/d⌋₊
  have dp : 0 < d := by unfold d; positivity
  have a : 1 ≤ 10000/η^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    nlinarith only [hp,hs]
  have b : 2*(10000/η^2) ≤ H/d := by
    rw [le_div_iff₀ dp]
    unfold d
    linarith only [room]
  have c : 2 ≤ H/d := by linarith only [a,b]
  have floor : H/d < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have lo : 10000/η^2 ≤ (N:ℝ) := by linarith only [a,b,floor]
  have hi := (le_div_iff₀ dp).mp (Nat.floor_le (by linarith only [c] : 0 ≤ H/d))
  have fit := (div_le_iff₀ dp).mp (show H/d ≤ 2*(N:ℝ) by linarith only [floor,c])
  refine ⟨N,(div_le_iff₀' (by positivity)).mp lo,?_,?_⟩
  · push_cast
    change (N:ℝ)*d ≤ H at hi
    unfold d at hi
    linarith only [hi]
  · push_cast
    unfold d at fit
    linarith only [fit]

private theorem test_count {w H ζ m : ℝ} (wp : 100 ≤ w) (zp : 0 < ζ)
    (zw : 10^7 ≤ w*ζ) (mp : 0 ≤ m) (fit : H ≤ 8000*w*m) :
    ∃ n : ℕ, 0 < n ∧ H/1000 ≤ n*(ζ*m/100) ∧
      1+(n:ℝ)*2 ≤ w^3 ∧ 100*((1+(n:ℝ))*(1+n*2)) ≤ w^6 := by
  let n := ⌈10000*w/ζ⌉₊
  have wn : 0 ≤ w := by linarith only [wp]
  have pos : 0 < 10000*w/ζ := div_pos (by linarith only [wp]) zp
  have k : 10000*w ≤ (n:ℝ)*ζ := (div_le_iff₀ zp).mp (Nat.le_ceil _)
  have bound : 10000*w/ζ ≤ w^2/2 := by
    rw [div_le_iff₀ zp]
    linarith only [mul_le_mul_of_nonneg_right zw wn,wn]
  have sq : 600 ≤ w^2 := by nlinarith only [wp]
  have cn : (n:ℝ) ≤ w^2 := by
    have less : (n:ℝ) < 10000*w/ζ+1 := Nat.ceil_lt_add_one pos.le
    linarith only [sq,bound,less]
  have lt : 1+(n:ℝ)*2 ≤ 3*w^2 := by linarith only [cn,sq]
  refine ⟨n,Nat.ceil_pos.mpr pos,?_,?_,?_⟩
  · have small : 800*w ≤ (n:ℝ)*ζ := by linarith only [k,wn]
    linarith only [fit,mul_le_mul_of_nonneg_right small mp]
  · apply lt.trans
    linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ w by linarith only [wp]) (sq_nonneg w)]
  · have first : 1+(n:ℝ) ≤ 2*w^2 := by linarith only [cn,sq]
    calc
      _ ≤ 100*((2*w^2)*(3*w^2)) := by gcongr
      _ = 600*w^4 := by ring
      _ ≤ w^2*w^4 := mul_le_mul_of_nonneg_right sq (by positivity)
      _ = _ := by ring

private theorem decay {w ζ : ℝ} (wp : 0 < w) (zp : 0 < ζ) (zw : 10^7 ≤ w*ζ) :
    exp (-w) ≤ ζ ∧ exp (-(50*w)) ≤ ζ/10000*exp (-(3*w)) := by
  have rare : exp (-w) ≤ ζ/10000 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have e : w ≤ exp w := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    linarith only [zw,mul_le_mul_of_nonneg_right e zp.le]
  refine ⟨rare.trans (div_le_self zp.le (by norm_num)),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right rare (exp_pos (-(3*w))).le)
  rw [← exp_add,exp_le_exp]
  linarith only [wp]

theorem parameters {α : ℝ} (ap : 0 < α) (a1 : α ≤ 1) :
    ∃ u : Settings α, ∀ {w H : ℝ}, u.K ≤ w → u.K*w^2 ≤ H →
      ∃ s : Testing.Scale, s.h = H ∧ s.W = w ∧ s.ε = exp (-(50*w)) ∧
      Nonempty (Setup u s) ∧ s.ζ*(s.n:ℝ) ≤ H/w ∧
      H/(u.K*w) ≤ s.ζ*s.n/100 ∧
      ∃ n : ℕ, 0 < n ∧ s.h/1000 ≤ n*(s.ζ*s.n/100) ∧
        1+(n:ℝ)*2 ≤ w^3 ∧ 100*((1+(n:ℝ))*(1+n*2)) ≤ w^6 := by
  obtain ⟨u,kz,km,kd⟩ := choose_constants ap a1
  refine ⟨u,?_⟩
  intro w H kw kh
  have wp : 100 ≤ w := by linarith only [u.large,kw]
  have wp' : 0 < w := by linarith only [wp]
  have kp : 0 < u.K := by linarith only [u.large]
  have kz' : 10^7 ≤ u.K*u.ζ := (div_le_iff₀ u.zp).mp kz
  have zw : 10^7 ≤ w*u.ζ := kz'.trans (mul_le_mul_of_nonneg_right kw u.zp.le)
  have room : u.K*w ≤ H :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [wp] : w ≤ w^2) kp.le).trans kh
  obtain ⟨N,big,low,fit⟩ := moment_order wp' u.hp u.hs
    ((mul_le_mul_of_nonneg_right km wp'.le).trans room)
  let m := N*2^u.j
  have mn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have mp : 0 < m := by
    have np : 0 < N := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at big
      norm_num at big
    unfold m
    positivity
  have wm := mul_nonneg wp'.le mn
  have zs : u.ζ ≤ 1/100 := by linarith only [u.zd,u.hs,u.edef]
  have lower : 2000*w*m ≤ H := by linarith only [low,wm]
  have loss : 1000*w ≤ u.ζ*m := by
    apply le_of_mul_le_mul_left _ wp'
    linarith only [mul_le_mul_of_nonneg_right kz' (sq_nonneg w),
      mul_le_mul_of_nonneg_right (kh.trans fit) u.zp.le,sq_nonneg w]
  have space : 2*(m:ℝ)+log (u.D.card:ℝ) ≤ H/10 := by
    have price : 20*log (u.D.card:ℝ) ≤ H :=
      kd.trans ((le_mul_of_one_le_right kp.le (by linarith only [wp])).trans room)
    linarith only [low,price,mul_le_mul_of_nonneg_right wp mn,mn]
  obtain ⟨rare,es⟩ := decay wp' u.zp zw
  let s : Scale := ⟨H,w,u.ζ,exp (-(50*w)),m,wp,u.zp,zs,mp,lower,loss,rare,
    (exp_pos _).le,es⟩
  refine ⟨s,rfl,rfl,rfl,⟨⟨N,rfl,big,space,rfl⟩⟩,?_,?_,test_count wp u.zp zw mn fit⟩
  · change u.ζ*m ≤ H/w
    rw [le_div_iff₀ wp']
    linarith only [lower,mul_le_mul_of_nonneg_right zs wm,wm]
  change H/(u.K*w) ≤ u.ζ*m/100
  rw [div_le_iff₀ (by positivity)]
  linarith only [fit,mul_le_mul_of_nonneg_right kz' wm,wm]

end BabaiDiameter.LogLog.Screen
