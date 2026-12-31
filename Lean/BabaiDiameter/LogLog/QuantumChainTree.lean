import BabaiDiameter.LogLog.QuantumChainLaw

/-! Induct from the last test to the first. The same distribution of
later letters works for every admissible prefix. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

namespace Data

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {r t k R ε γ : ℝ}
  [Nonempty I] (d : Data V M R ε γ) (hr : 0 ≤ r) {n : ℕ} {μ : Law G}

include d hr

theorem margin (ht : 0 ≤ t) (room : 4*((((n+1:ℕ):ℝ))*r+t) ≤ R)
    (supp : ∀ u ∈ μ.support, u ∈ V.sets ((n:ℝ)*r))
    {x y p : G} (hx : x ∈ V.sets r) (hy : y ∈ V.sets r) (hp : p ∈ V.sets t)
    (noncomm : ¬ Commute x y) (comm : ∀ u ∈ μ.support, Commute x u) :
    let T := probe (M p) (M x)
    T.opNorm ≤ 1 ∧
      γ/2 ≤ (sample M μ p * T).trace.re - (sample M μ (y*p) * T).trace.re := by
  let k := (n:ℝ)*r + r + t
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at room
  have kn : 0 ≤ k := by unfold k; positivity
  have kr : 4*k ≤ R := room
  have l : 0 ≤ (n:ℝ)*r := by positivity
  have a : x ∈ V.sets k := V.mono (by unfold k; linarith only [l,ht]) hx
  have b : p ∈ V.sets k := V.mono (by unfold k; linarith only [l,hr]) hp
  refine ⟨probe_op (d.unit kn kr b) (d.unit kn kr a),?_⟩
  have hi : 1-5*ε ≤ (sample M μ p * probe (M p) (M x)).trace.re := by
    rw [sample,mean_trace]
    apply μ.const_le_ex_support
    intro u hu
    exact d.high kn kr a (V.mono (by unfold k; linarith only [hr,ht]) (supp u hu)) b (comm u hu)
  have lo : (sample M μ (y*p) * probe (M p) (M x)).trace.re ≤ 1-γ+5*ε := by
    rw [sample,mean_trace]
    apply μ.ex_le_const_support
    intro u hu
    rw [← mul_assoc u y]
    exact d.low kn kr a (V.mono (le_add_of_nonneg_right ht) (V.mul l hr (supp u hu) hy))
      b (noncommute noncomm (comm u hu))
  linarith only [hi,lo,d.small,d.model.nonneg]

theorem tree (n : ℕ) (a b : Fin n → G) (bounded : ∀ i, a i ∈ V.sets r ∧ b i ∈ V.sets r)
    (fail : ∀ i, ¬ Commute (a i) (b i)) (pass : ∀ i j, i < j → Commute (a i) (b j))
    (t : ℝ) (ht : 0 ≤ t) (room : 4*((n:ℝ)*r+t) ≤ R) :
    ∃ μ : Law G, Valid V r b μ ∧ ∀ p ∈ V.sets t,
      State (sample M μ p) ∧ (n:ℝ)*γ^2 ≤ 5000 * entropy (sample M μ p) := by
  induction n generalizing t with
  | zero =>
    refine ⟨Law.pure 1,start V r b,?_⟩
    intro p hp
    have s : State (sample M (Law.pure 1) p) := by
      apply State.mean
      intro u hu
      rw [Law.support_pure,Finset.mem_singleton] at hu
      rw [hu,one_mul]
      exact pure_state (d.unit ht (by simpa only [Nat.cast_zero,zero_mul,zero_add] using room) hp)
    rw [Nat.cast_zero,zero_mul]
    exact ⟨s,mul_nonneg (by norm_num) s.entropy_nonneg⟩
  | succ n ih =>
    have step : 4*((n:ℝ)*r + (r+t)) ≤ R := by
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc] at room
      exact room
    obtain ⟨μ,v,budget⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => bounded i.succ) (fun i => fail i.succ)
      (fun i j h => pass _ _ (Fin.succ_lt_succ_iff.mpr h)) (r+t) (add_nonneg hr ht) step
    refine ⟨extend μ (b 0),v.step hr (bounded 0).2,?_⟩
    intro p hp
    obtain ⟨s,h⟩ := budget p (V.mono (le_add_of_nonneg_left hr) hp)
    obtain ⟨s',h'⟩ := budget _ (V.mul hr ht (bounded 0).2 hp)
    have comm := v.comm (a 0) (fun j => pass _ _ (Fin.succ_pos j))
    obtain ⟨op,sep⟩ := d.margin hr ht room v.short (bounded 0).1 (bounded 0).2 hp (fail 0) comm
    have diff := split_gain s s' op d.range.1 sep
    rw [sample_extend,Nat.cast_succ]
    exact ⟨(fair s s').1,by linarith only [h,h',diff]⟩

end Data
end Chain
end BabaiDiameter.LogLog.Quantum
