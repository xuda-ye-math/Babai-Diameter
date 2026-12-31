import BabaiDiameter.LogLog.OrderRotation
import BabaiDiameter.LogLog.OrderExtract

/-! Uniform probability bound for the order of a difference. It applies
to both a spectral band and a projection in a replicated action. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}

open Screen

set_option maxHeartbeats 650000 in
theorem probability (V : BallSystem G) (eq : F = log ((V.sets 1).card:ℝ))
    (large : K^80 ≤ F) (big : 10^30 ≤ K)
    (top : log ((V.sets 2).card:ℝ) ≤ F+F/10) (thin : Thin V (K^2) (F/3))
    (yes : Available V K F) (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K) :
    orderMass V t ≤ exp (-(F/(10^12*t))) := by
  by_contra! bad
  obtain ⟨Λ,f,μ,X,H,uniform,inj,ep,loc,sparse,loss⟩ := pairs V eq large big top thin tl tu bad
  obtain ⟨I,g,m,U,ρ,P,uni,st,pr,dp,sz,dm,mv,cf⟩ := yes
  obtain ⟨L,J,l,d,j,n,nj,A,W,σ,un,iso,state,lo,hi,dom,move,coeff⟩ :=
    replicate V U uni ρ P st pr big dp sz dm mv cf tl tu
  have k : 0 < K := by linarith only [big]
  have mem (i i' : Λ) (a b : G) (ha : Listed t (X i) (H i) a)
      (hb : Listed t (X i') (H i') b) (ne : a ≠ b) :
      ‖trace (σ*A (a⁻¹*b))‖ ≤ 1/K^40 := by
    apply coeff _ _ (mt inv_mul_eq_one.mp ne)
    exact V.mono (by linarith only : K^2/2+K^2/2 ≤ K^2)
      (V.mul (by positivity) (by positivity) (V.inv (loc _ _ ha)) (loc _ _ hb))

  have half := regular A un W iso σ state big dom tl tu X H mem μ
    (fun z => (sparse z).trans (frequency big large))
  obtain ⟨ν,prob,size,limit⟩ := select μ uniform _ half
  have small : 1 ≤ K^2 :=
    one_le_pow₀ (by linarith only [big] : 1 ≤ K)
  exact rotation (V.sets 1) ν (fun i => X i.val) (fun i => H i.val)
    A un W iso σ state eq big large tl tu dom lo hi prob
    (fun _ _ a => Subtype.ext (inj a)) (fun i => ep i.val)
    (by linarith only [loss,size])
    (fun z => (limit _).trans (mul_le_mul_of_nonneg_left (sparse z) (by norm_num)))
    (fun i i' a b => mem i.val i'.val a b)
    (fun i => i.property) (fun z hz => move z (V.mono small hz))

end BabaiDiameter.LogLog.Orders
