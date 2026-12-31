import BabaiDiameter.LogLog.OrderPairsFiber
import BabaiDiameter.LogLog.OrderPairsUnion

/-! Bound the mass of a value occurring anywhere in a list. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

variable {Λ : Type} {V : BallSystem G} {K F : ℝ} {t : ℕ} {X H : Λ → G}

theorem Sample.point [Fintype Λ] [Nonempty Λ] (d : Sample V t X H)
    (size : exp (11*F/6) ≤ (Fintype.card Λ:ℝ))
    (eq : F = log ((V.sets 1).card:ℝ)) (big : 10 ≤ K) (tu : (t:ℝ) ≤ K)
    (thin : Thin V (K^2) (F/3)) (top : log ((V.sets 2).card:ℝ) ≤ F+F/10)
    (room : 24*K ≤ F) (z : G) :
    (unif Λ).pr (fun i => Listed t (X i) (H i) z) ≤ exp (-(F/3)) := by
  let Y (i : Λ) := H i*X i*(H i)⁻¹
  have hy (i : Λ) : Y i ∈ V.sets 4 :=
    V.mono (by norm_num : (2:ℝ)*1+2 ≤ 4)
      (V.conjugate zero_le_one (by norm_num) (d.h i) (d.x i))
  have ord (i : Λ) : orderOf (Y i) = t := by
    refine Eq.trans ?_ (d.ord i)
    exact SemiconjBy.orderOf_eq (H i)⁻¹ (by
      show (H i)⁻¹*(H i*X i*(H i)⁻¹) = X i*(H i)⁻¹
      group)
  have inj : Function.Injective fun i => (Y i,H i) := by
    intro i j e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    unfold Y at a
    rw [b] at a
    exact d.inj (Prod.ext (mul_left_cancel (mul_right_cancel a)) b)
  have fp : 0 ≤ F := by linarith only [room,big]
  have total : 4*t*exp (-(F/2)) ≤ exp (-(F/3)) := by
    have le : 4*t ≤ exp (F/6) := by linarith only [tu,room,add_one_le_exp (F/6)]
    apply (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only
  refine le_trans (four (unif Λ) (t:=t)
    (fun n i => 0 < n ∧ z = X i^n) (fun n i => 0 < n ∧ z = Y i^n)
    (fun n i => z = H i*X i^n) (fun n i => z = X i^(n+1)*(H i)⁻¹)
    ?_ ?_ ?_ ?_ ?_) total
  · rintro i (⟨n,np,hi,e | e⟩ | ⟨n,hi,e | e⟩)
    · exact ⟨n,hi,.inl (.inl ⟨np,e⟩)⟩
    · refine ⟨n,hi,.inl (.inr ⟨np,e.trans ?_⟩)⟩
      exact map_pow (MulAut.conj (H i)) (X i) n
    · exact ⟨n,hi,.inr (.inl e)⟩
    · exact ⟨n,hi,.inr (.inr e)⟩
  · exact fun n hn => d.power size eq big tu thin X
      (fun i => V.mono (by norm_num : (2:ℝ) ≤ 4) (d.x i)) d.ord d.inj n hn z
  · exact fun n hn => d.power size eq big tu thin Y hy ord inj n hn z
  · intro n _
    refine d.mixed size top fp ?_
    intro i hi j hj e
    rw [e] at hi
    exact mul_right_cancel (hi.symm.trans hj)
  · intro n _
    refine d.mixed size top fp ?_
    intro i hi j hj e
    rw [e] at hi
    exact inv_inj.mp (mul_left_cancel (hi.symm.trans hj))

theorem scale (V : BallSystem G) (eq : F = log ((V.sets 1).card:ℝ))
    (large : K^80 ≤ F) (big : 10^30 ≤ K) (tl : 2 ≤ t)
    (bad : exp (-(F/(10^12*t))) < orderMass V t) :
    let A := table (V.sets 1) t
    A.Nonempty ∧ exp (11*F/6) ≤ (A.card:ℝ) ∧
      2*F-log (A.card:ℝ) ≤ F/(10^12*t) ∧ 24*K ≤ F := by
  intro A
  have kp : 24 ≤ K := (by norm_num : (24:ℝ) ≤ 10^30).trans big
  have room : 24*K ≤ F :=
    (show 24*K ≤ K^2 by nlinarith only [kp]).trans
      ((pow_le_pow_right₀ (by linarith only [kp] : 1 ≤ K) (by decide : 2 ≤ 80)).trans large)
  have fp : 0 ≤ F := by linarith only [kp,room]
  have tp : 2 ≤ (t:ℝ) := by exact_mod_cast tl
  have bound : F/(10^12*t) ≤ F/6 :=
    div_le_div_of_nonneg_left fp (by norm_num) (by linarith only [tp])
  have one : exp F = ((V.sets 1).card:ℝ) := eq ▸ exp_log (Nat.cast_pos.mpr (V.positive zero_le_one))
  have count : exp (2*F-F/(10^12*t)) ≤ (A.card:ℝ) := by
    rw [mass,lt_div_iff₀ (by have := V.positive zero_le_one; positivity)] at bad
    rw [show 2*F-F/(10^12*t) = -(F/(10^12*t))+(F+F) by ring,exp_add,exp_add,one]
    exact bad.le
  have ap : 0 < (A.card:ℝ) := (exp_pos _).trans_le count
  exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp ap),
    (exp_le_exp.mpr (by linarith only [bound])).trans count,
    by linarith only [(le_log_iff_exp_le ap).mpr count],room⟩

end BabaiDiameter.LogLog.Orders
