import BabaiDiameter.Caps.Phase

/-! Uniform samples with comparable moments contain a large subset with a coherent mean. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {A : Finset α} {η t E : ℝ} {D : Finset ℂ} {n : ℕ}

theorem PhaseNet.subset (net : PhaseNet η D) (a : A.Nonempty) (v : α → I → ℂ)
    (unit : ∀ i ∈ A, l2Norm (v i) = 1) (cmp : Comparable (unifOn A a) v n t E)
    (hp : 0 < η) (hs : η ≤ 1) (big : 10000 ≤ η^2*n) (loss : E ≤ η^3*n/10^7) :
    ∃ B : Finset α, ∃ b : B.Nonempty, B ⊆ A ∧
      exp (-(2*n))*A.card < (D.card:ℝ)*B.card ∧
      (1-3*η)*t ≤ l2Norm (sumVec (unifOn B b) v (fun _ => 1))^2 := by
  classical
  obtain ⟨i,hi⟩ := id a
  obtain ⟨w,hw,le⟩ := two_moments cmp ⟨_,unit i hi⟩ hp hs big loss
  have p := cmp.pos
  have nn := sub_nonneg.mpr hs
  obtain ⟨z,hz,get⟩ := net.select (unifOn A a) (fun x => ip w (v x))
    (mul_nonneg nn p.le) hs
  have le' : exp (-(2*n)) < (unifOn A a).pr (fun x => (1-η)*t < ‖ip w (v x)‖^2) := by
    simpa only [ip_swap w,Complex.norm_conj] using le
  have mass := le'.trans_le get
  rw [pr_unifOn,← mul_div_assoc,lt_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr a))] at mass
  let B := A.filter (fun x => (1-η)*√((1-η)*t) ≤ (z*ip w (v x)).re)
  have b : B.Nonempty := by
    have pp := card_pos.mpr a
    have up : 0 < (D.card:ℝ)*B.card := (mul_pos (exp_pos _) (Nat.cast_pos.mpr pp)).trans mass
    exact card_pos.mp (Nat.cast_pos.mp
      (pos_of_mul_pos_right up (Nat.cast_nonneg _)))
  refine ⟨B,b,filter_subset _ _,mass,?_⟩
  have bound : (1-η)*√((1-η)*t) ≤ l2Norm (sumVec (unifOn B b) v (fun _ => 1)) := by
    apply mean_projection _ _ hw (net.unit z hz)
    rw [support_unifOn]
    exact fun j hj => (mem_filter.mp hj).2
  apply le_trans _ (pow_le_pow_left₀ (by positivity) bound 2)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg η)
    (show 0 ≤ 3-η by linarith)) p.le]

theorem PhaseNet.large_subset (net : PhaseNet η D) (a : A.Nonempty) (v : α → I → ℂ)
    (unit : ∀ i ∈ A, l2Norm (v i) = 1) (cmp : Comparable (unifOn A a) v n t E)
    (hp : 0 < η) (hs : η ≤ 1) (big : 10000 ≤ η^2*n) (loss : E ≤ η^3*n/10^7)
    (space : 2*n + log (D.card:ℝ) ≤ log (A.card:ℝ) / 10) :
    ∃ B : Finset α, ∃ b : B.Nonempty, B ⊆ A ∧
      9/10 * log (A.card:ℝ) ≤ log (B.card:ℝ) ∧
      (1-3*η)*t ≤ l2Norm (sumVec (unifOn B b) v (fun _ => 1))^2 := by
  obtain ⟨B,b,sub,sz,le⟩ := net.subset a v unit cmp hp hs big loss
  refine ⟨B,b,sub,?_,le⟩
  have ap : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr a)
  have bp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr b)
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr net.nonempty)
  have u := log_le_log (by positivity) sz.le
  rw [log_mul (exp_pos _).ne' ap.ne',log_exp,log_mul dp.ne' bp.ne'] at u
  linarith only [space,u]

end BabaiDiameter.Moments
