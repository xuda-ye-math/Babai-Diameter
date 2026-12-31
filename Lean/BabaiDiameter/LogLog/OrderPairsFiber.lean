import BabaiDiameter.LogLog.OrderPairsMass

/-! A label can be recovered from a power root and its second endpoint.
With a mixed entry fixed, the difference alone suffices. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Screen Real
open scoped Classical

variable {G : Type} [Group G]

open Finset
variable {Λ : Type} {V : BallSystem G} {K F : ℝ} {t : ℕ} {X H : Λ → G}

structure Sample (V : BallSystem G) (t : ℕ) (X H : Λ → G) : Prop where
  inj : Function.Injective fun i => (X i,H i)
  x : ∀ i, X i ∈ V.sets 2
  h : ∀ i, H i ∈ V.sets 1
  ord : ∀ i, orderOf (X i) = t

namespace Sample

variable (d : Sample V t X H)

include d in
theorem radius (big : 10 ≤ K) (tu : (t:ℝ) ≤ K) (i : Λ) (z : G)
    (listed : Listed t (X i) (H i) z) : z ∈ V.sets (K^2/2) := by
  have room : 2+2*K ≤ K^2/2 := by nlinarith only [big,sq_nonneg (K-10)]
  have short (n : ℕ) (h : n ≤ t) : X i^n ∈ V.sets (2*K) := by
    have le := (Nat.cast_le.mpr h).trans tu
    exact V.mono (by linarith only [le] : (n:ℝ)*2 ≤ 2*K)
      (Powers.word (by norm_num) (d.x i) n)
  have kn : 0 ≤ 2*K := by linarith only [big]
  rcases listed with ⟨n,_,hn,rfl | rfl⟩ | ⟨n,hn,rfl | rfl⟩
  · exact V.mono (by linarith only [room]) (short n hn.le)
  · exact V.mono (by linarith only [room] : 2*1+2*K ≤ K^2/2)
      (V.conjugate zero_le_one kn (d.h i) (short n hn.le))
  · exact V.mono (by linarith only [room] : 1+2*K ≤ K^2/2)
      (V.mul zero_le_one kn (d.h i) (short n hn.le))
  · exact V.mono (by linarith only [room] : 2*K+1 ≤ K^2/2)
      (V.mul kn zero_le_one (short (n+1) hn) (V.inv (d.h i)))

variable [Fintype Λ] [Nonempty Λ]

theorem estimate (size : exp (11*F/6) ≤ (Fintype.card Λ:ℝ))
    {A : Type} (S : Finset A) (bound : (S.card:ℝ) ≤ exp (4*F/3))
    (f : Λ → A) {Q : Λ → Prop} (mem : ∀ i, Q i → f i ∈ S)
    (inj : ∀ i, Q i → ∀ j, Q j → f i = f j → i = j) :
    (unif Λ).pr Q ≤ exp (-(F/2)) := by
  have le : (univ.filter Q).card ≤ S.card :=
    card_le_card_of_injOn f (fun i h => mem i (mem_filter.mp h).2)
      (fun i hi j hj => inj i (mem_filter.mp hi).2 j (mem_filter.mp hj).2)
  rw [pr_unif,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  apply ((Nat.cast_le.mpr le).trans bound).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left size (exp_pos (-(F/2))).le)
  rw [← exp_add,exp_le_exp]
  linarith only

include d in
theorem power (size : exp (11*F/6) ≤ (Fintype.card Λ:ℝ))
    (eq : F = log ((V.sets 1).card:ℝ)) (big : 10 ≤ K) (tu : (t:ℝ) ≤ K)
    (thin : Thin V (K^2) (F/3)) (Y : Λ → G) (hy : ∀ i, Y i ∈ V.sets 4)
    (ord : ∀ i, orderOf (Y i) = t) (inj : Function.Injective fun i => (Y i,H i))
    (n : ℕ) (hn : n < t) (z : G) :
    (unif Λ).pr (fun i => 0 < n ∧ z = Y i^n) ≤ exp (-(F/2)) := by
  by_cases ok : ∃ i, 0 < n ∧ z = Y i^n
  case neg =>
    exact ((unif Λ).pr_eq_zero (E:=fun i => 0 < n ∧ z = Y i^n)
      (fun i h => ok ⟨i,h⟩)).trans_le (exp_pos _).le
  obtain ⟨i,np,rfl⟩ := ok
  have hi : (n:ℝ) ≤ K := (Nat.cast_le.mpr hn.le).trans tu
  have room : 4*K ≤ K^2 := by nlinarith only [big,sq_nonneg (K-10)]
  have len : Y i^n ∈ V.sets (K^2) :=
    V.mono (by linarith only [hi,room] : (n:ℝ)*4 ≤ K^2)
      (Powers.word (by norm_num) (hy i) n)
  have ne := pow_ne_one_of_lt_orderOf np.ne' (hn.trans_eq (ord i).symm)
  let C := (V.sets (K^2)).filter fun g => Commute g (Y i^n)
  have cap : (C.card:ℝ) ≤ exp (F/3) :=
    (log_le_iff_le_exp (center_pos V (sq_nonneg K) (Y i^n))).mp (thin _ len ne)
  have bnd : ((C ×ˢ V.sets 1).card:ℝ) ≤ exp (4*F/3) := by
    rw [card_product,Nat.cast_mul,show 4*F/3 = F/3+F by ring,exp_add,
      show exp F = ((V.sets 1).card:ℝ) from eq ▸ exp_log (Nat.cast_pos.mpr (V.positive zero_le_one))]
    exact mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)
  refine estimate size _ bnd (fun j => (Y j,H j)) ?_ (fun _ _ _ _ e => inj e)
  intro j hj
  exact mem_product.mpr ⟨mem_filter.mpr ⟨V.mono (by linarith only [room,big] : 4 ≤ K^2)
    (hy j),by rw [hj.2]; exact Commute.self_pow _ _⟩,d.h j⟩

include d in
theorem mixed (size : exp (11*F/6) ≤ (Fintype.card Λ:ℝ))
    (top : log ((V.sets 2).card:ℝ) ≤ F+F/10) (fp : 0 ≤ F)
    {Q : Λ → Prop} (recov : ∀ i, Q i → ∀ j, Q j → X i = X j → H i = H j) :
    (unif Λ).pr Q ≤ exp (-(F/2)) := by
  have bnd : ((V.sets 2).card:ℝ) ≤ exp (4*F/3) :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr (V.positive (by norm_num : (0:ℝ) ≤ 2)))).mp
      (by linarith only [fp,top])
  exact estimate size _ bnd X (fun i _ => d.x i) (fun i hi j hj e =>
    d.inj (Prod.ext e (recov i hi j hj e)))

end Sample
end BabaiDiameter.LogLog.Orders
