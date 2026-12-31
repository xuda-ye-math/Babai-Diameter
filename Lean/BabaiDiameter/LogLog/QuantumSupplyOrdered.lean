import BabaiDiameter.LogLog.QuantumSupply

/-! Quotient commutation gives commutation modulo the earlier kernel.
The perfect later residual commutes with the original lifted labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open scoped Classical commutatorElement

theorem ordered_supply {s : Scales} (large : 10^600 ≤ s.q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (M : s.a.G → Matrix I I ℂ)
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (hiM : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^2)
    {C : ℝ} (loC : 1 ≤ C) (hiC : C ≤ s.P) {n : ℕ} (ne : (n:ℝ) ≤ s.P)
    (f g : Fin n → Frame s) (o : Ordered f g) (inc : ∀ i, (g i).H ≤ (f i).H)
    (p : Fin n → Position s.original M s.P C)
    (eq : ∀ i, (p i).H = (f i).H ∧ (p i).D = (f i).D)
    (central : ∀ i a, ∃ b : (f i).H, b.val = (p i).x a ∧
      ∀ u : (f i).H, u.val ∈ (g i).H → Commute ((f i).view.q b) ((f i).view.q u)) :
    ∑ i, Real.log (p i).k ≤ 160*C*s.W := by
  have plarge : 10^30 ≤ (s.P:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (30:ℕ) ≤ 600)).trans
      (large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P)))
  have dim : (Fintype.card I:ℝ)^10 ≤ s.P := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hiM 10).trans
    rw [← pow_mul]
    exact s.Y_power (by norm_num; linarith only [s.ℓ_large])
  have bound : Real.log (Fintype.card I) ≤ 2*s.W := by
    have h := Real.log_le_log (by positivity) hiM
    rw [Real.log_pow,s.logY] at h
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right s.Wp.le (by linarith only [Real.log_two_lt_d9])) (by norm_num))
  have nested (i j) (ij : i < j) : (p j).H ≤ (p i).H := by
    rw [(eq j).1,(eq i).1]
    exact (o i j ij).trans (inc i)
  have first (i j) (ij : i < j) (a) (u : s.a.G) (hu : u ∈ (p j).H) :
      ⁅(p i).x a,u⁆ ∈ Subgroup.centralizer ((p i).D : Set s.a.G) := by
    obtain ⟨b,hb,comm⟩ := central i a
    rw [(eq j).1] at hu
    have ug := o i j ij hu
    let v : (f i).H := ⟨u,inc i ug⟩
    rw [← hb,(eq i).2]
    apply ((f i).reduced.kill (g:=⁅b,v⁆)).mp
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (comm v ug).eq
  have last (i j) (ij : i < j) (a) :
      (p i).x a ∈ Subgroup.centralizer ((p j).D : Set s.a.G) := by
    obtain ⟨b,hb,comm⟩ := central i a
    rw [← hb,(eq j).2]
    apply (f i).pull ((o i j ij).trans (inc i)) b
    exact fun u hu => comm u (o i j ij (residual_le _ _ hu))
  have result := ordered_labels s.original M _ _ plarge model dim
    (s.a.card_le.trans s.X_bound) loC hiC ne p nested first last
  exact (result.trans (mul_le_mul_of_nonneg_left bound
    (mul_nonneg (by norm_num) (zero_le_one.trans loC)))).trans_eq (by ring)

end BabaiDiameter.LogLog.Quantum
