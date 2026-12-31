import BabaiDiameter.Caps.Subset
import BabaiDiameter.Radial.Hitting

/-! Compare successive even moments by increasing the target at each
doubling. If no pair yields a cap, the last bound is violated. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open Matrix Finset Real Moments
open scoped ComplexConjugate

variable {α I : Type*} [Fintype I]

private theorem initial {η ξ t : ℝ} {N : ℕ} {μ : Law α} {v : α → I → ℂ}
    (hp : 0 < η) (hs : η ≤ 1/1000) (tp : 0 < t) (xp : 0 < ξ)
    (xs : ξ ≤ η^3/10^10)
    (many : exp (-(ξ*N)) ≤ (μ.prod μ).pr
      (fun b => (1-3*ξ)*t ≤ ‖ip (v b.1) (v b.2)‖)) :
    ((1-η)*t)^(2*N) ≤ correlation μ v (2*N) := by
  have tiny : ξ ≤ η/10 := by
    have p : η^3 ≤ η := pow_le_of_le_one hp.le (by linarith) (by decide)
    linarith only [xs,hp,p]
  have pos : 0 < 1-3*ξ := by linarith
  have lower : (1-η)*t ≤ exp (-(ξ/2))*((1-3*ξ)*t) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ tp.le
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) pos.le)
    linarith only [tiny,xp,sq_nonneg ξ]
  rw [correlation,← Law.ex_prod μ μ (fun b => ‖ip (v b.1) (v b.2)‖^(2*N))]
  apply le_trans _ (Radial.event_lower _ _ (fun b => by positivity)
    (fun b h => pow_le_pow_left₀ (mul_pos pos tp).le h (2*N)))
  apply le_trans _ (mul_le_mul_of_nonneg_right many (by positivity))
  apply (pow_le_pow_left₀ (mul_nonneg (by linarith) tp.le) lower (2*N)).trans_eq
  rw [mul_pow (exp _),← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem cap {η ξ C t : ℝ} {N j : ℕ} {A : Finset α} {D : Finset ℂ}
    (net : PhaseNet η D) (a : A.Nonempty) (v : α → I → ℂ)
    (unit : ∀ i ∈ A, l2Norm (v i) = 1)
    (hp : 0 < η) (hs : η ≤ 1/1000) (big : 10000 ≤ η^2*N)
    (tp : 0 < t) (xp : 0 < ξ) (xs : ξ ≤ η^3/10^10)
    (cp : 1 ≤ C) (jc : 2*C ≤ Real.exp (ξ*j))
    (many : exp (-(ξ*N)) ≤ ((unifOn A a).prod (unifOn A a)).pr
      (fun b => (1-3*ξ)*t ≤ ‖ip (v b.1) (v b.2)‖))
    (upper : correlation (unifOn A a) v (4*(N*2^j)) ≤ (C*t)^(4*(N*2^j)))
    (space : 2*((N*2^j:ℕ):ℝ) + log (D.card:ℝ) ≤ log (A.card:ℝ) / 10) :
    ∃ B : Finset α, ∃ b : B.Nonempty, B ⊆ A ∧
      9/10 * log (A.card:ℝ) ≤ log (B.card:ℝ) ∧
      (1-4*η)*t ≤ l2Norm (sumVec (unifOn B b) v (fun _ => 1))^2 := by
  let μ := unifOn A a
  let n (i : ℕ) := N*2^i
  let level (i : ℕ) := exp (ξ*i)*((1-η)*t)
  have pos : 0 < (1-η)*t := mul_pos (by linarith) tp
  have rise (i : ℕ) : (1-η)*t ≤ level i :=
    le_mul_of_one_le_left pos.le (one_le_exp (by positivity))
  by_contra stop
  have improve (i : ℕ) (le : i ≤ j)
      (lo : level i ^ (2*n i) ≤ correlation μ v (2*n i)) :
      level (i+1) ^ (4*n i) < correlation μ v (4*n i) := by
    by_contra! small
    have cmp : Comparable μ v (n i) (level (i+1)) (2*ξ*n i) := by
      refine ⟨pos.trans_le (rise _),?_,small⟩
      have next : level (i+1) = exp ξ * level i := by
        unfold level
        rw [Nat.cast_succ,mul_add,mul_one,add_comm,exp_add,mul_assoc]
      apply le_trans _ lo
      rw [next,mul_pow (exp ξ),← exp_nat_mul,← mul_assoc,← exp_add,
        Nat.cast_mul 2 (n i),Nat.cast_ofNat]
      rw [show -(2*ξ*n i)+2*n i*ξ = 0 by ring,exp_zero,one_mul]
    have inc : (N:ℝ) ≤ n i :=
      Nat.cast_le.mpr (Nat.le_mul_of_pos_right N (by positivity))
    have large := big.trans (mul_le_mul_of_nonneg_left inc (sq_nonneg η))
    have loss : 2*ξ*n i ≤ η^3*n i/10^7 := by
      linarith only [mul_le_mul_of_nonneg_right xs (Nat.cast_nonneg (n i)),
        mul_nonneg xp.le (Nat.cast_nonneg (n i))]
    have nle : (n i:ℝ) ≤ ((N*2^j:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) le))
    obtain ⟨B,b,sub,vol,good⟩ := net.large_subset a v unit cmp hp (by linarith) large loss
      (by linarith only [nle,space])
    apply stop
    refine ⟨B,b,sub,vol,le_trans ?_ good⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (rise (i+1)) (by linarith : 0 ≤ 1-3*η))
    linarith only [mul_nonneg (sq_nonneg η) tp.le]
  have grow (i : ℕ) (le : i ≤ j) :
      level i ^ (2*n i) ≤ correlation μ v (2*n i) := by
    induction i with
    | zero =>
      simpa only [level,n,Nat.cast_zero,mul_zero,exp_zero,one_mul,pow_zero,mul_one] using
        initial hp hs tp xp xs many
    | succ i ih =>
      have ij := Nat.le_of_succ_le le
      rw [show 2*n (i+1) = 4*n i by unfold n; rw [pow_succ]; ring]
      exact (improve i ij (ih ij)).le
  have last : C*t ≤ level (j+1) := by
    have b := jc.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ j)) xp.le))
    apply le_trans _ (mul_le_mul_of_nonneg_right b pos.le)
    have c := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2*(1-η))
      (mul_nonneg (zero_le_one.trans cp) tp.le)
    linarith only [c]
  exact (improve j le_rfl (grow j le_rfl)).not_ge
    (upper.trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans cp) tp.le) last _))

end BabaiDiameter.LogLog.Screen
