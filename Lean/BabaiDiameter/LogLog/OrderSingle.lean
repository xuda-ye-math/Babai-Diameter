import BabaiDiameter.LogLog.OrderProbability

/-! An order bound for a given element follows by using its conjugacy
class inside the same difference distribution at four times the radius. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}
open Screen

theorem Available.mono {V : BallSystem G} (a : Available V K d) (le : d ≤ F) :
    Available V K F := by
  obtain ⟨I,f,i,U,ρ,P,g,m,p,q,h,r⟩ := a
  exact ⟨I,f,i,U,ρ,P,g,m,p,q,h.trans le,r⟩

theorem thin_mono {V : BallSystem G} {a b x y : ℝ} (h : Thin V b y) (ha : 0 ≤ a)
    (le : a ≤ b) (cost : y ≤ x) : Thin V a x :=
  fun z hz nz => (center_mono V ha le z).trans ((h z (V.mono le hz) nz).trans cost)

theorem long [Finite G] (V : BallSystem G) {a : ℝ} (ap : 0 < a)
    (large : K^80 ≤ F) (big : 10^30 ≤ K)
    (base : F ≤ log ((V.sets a).card:ℝ))
    (upper : log ((V.sets (8*a)).card:ℝ) ≤ log ((V.sets a).card:ℝ)+F/(10^15*K))
    (thin : Thin V (K^2*(4*a)) (F/(10^15*K)))
    (yes : Available (V.dilate (by positivity : 0 ≤ 4*a)) K F)
    (z : G) (hz : z ∈ V.sets a) (nz : z ≠ 1) : K < orderOf z := by
  have kp : 1 ≤ K := by linarith only [big]
  have pk := zero_lt_one.trans_le kp
  have fp := (pow_pos pk _).trans_le large
  have op : 0 < (orderOf z:ℝ) := Nat.cast_pos.mpr (orderOf_pos _)

  let V' := V.dilate (by positivity : 0 ≤ 4*a)
  let h := log ((V.sets (4*a)).card:ℝ)
  have grow : log ((V.sets a).card:ℝ) ≤ h :=
    volume_mono V ap.le (by linarith only [ap])
  have b := base.trans grow
  have c : F/(10^15*K) ≤ h/10 :=
    div_le_div₀ (fp.le.trans b) b (by norm_num) (by linarith only [kp])
  have top : log ((V'.sets 2).card:ℝ) ≤ h+h/10 := by
    change log ((V.sets (2*(4*a))).card:ℝ) ≤ _
    rw [show 2*(4*a)=8*a by ring]
    exact upper.trans (add_le_add grow c)
  have thin' : Thin V' (K^2) (h/3) := fun x hx nx =>
    (thin x hx nx).trans (by linarith only [c,b,fp])
  have tl : 2 ≤ orderOf z := by
    have p := orderOf_pos z
    have n := mt orderOf_eq_one_iff.mp nz
    omega
  by_contra! tu
  have eq : h = log ((V'.sets 1).card:ℝ) := by
    change h = log ((V.sets (1*(4*a))).card:ℝ)
    rw [one_mul]
  have hi := probability V' eq (large.trans b) big top thin' (yes.mono b) tl tu
  have cmp := exp_le_exp.mp ((lower V ap z hz).trans hi)

  have cent := thin_mono thin (by positivity : 0 ≤ 2*a)
    ((by linarith only [ap] : 2*a ≤ 4*a).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ kp))) le_rfl z
    (V.mono (by linarith only [ap]) hz) nz
  have u := (volume_mono V (by positivity : 0 ≤ 4*a)
    (by linarith only [ap] : 4*a ≤ 8*a)).trans upper
  have rel : 1000*(F/(10^15*K)) ≤ h/(10^12*orderOf z) := by
    rw [show 1000*(F/(10^15*K))=F/(10^12*K) by field_simp; norm_num]
    exact div_le_div₀ (fp.le.trans b) b (by positivity)
      (mul_le_mul_of_nonneg_left tu (by positivity))
  linarith only [cent,u,cmp,rel,div_pos fp (by positivity : 0 < 10^15*K)]

end BabaiDiameter.LogLog.Orders
