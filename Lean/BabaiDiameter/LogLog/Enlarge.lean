import BabaiDiameter.LogLog.Stack

/-! Use at least as many compressed dimensions as original dimensions.
The first summand retains its full separation from every scalar. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Real Finset
open scoped ComplexOrder Kronecker
variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {ε δ γ : ℝ}

namespace Trace

theorem choose_copies {p d : ℕ} (pos : 0 < p) (le : p ≤ d) :
    ∃ n : ℕ, 0 < n ∧ d ≤ p*n ∧ p*n ≤ 2*d := by
  refine ⟨d / p + 1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mod_add_div d p
    have b := Nat.mod_lt d pos
    omega
  · rw [Nat.mul_add,Nat.mul_one]
    have a := Nat.mul_div_le d p
    omega

omit [DecidableEq J] in
theorem deficit_sum {N : G → Matrix J J ℂ} (h : LocalModel Ω ε M)
    (g : Gap Ω (gain/2) N) {n : ℕ} (le : Fintype.card I ≤ Fintype.card J*n) :
    Gap Ω (1/10^242) (fun x => stack (M x) (copies n (N x))) := by
  intro x hx nx
  have a := (trace_le (M x)).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_one_of_unitary (h.unitary x hx)) (Nat.cast_nonneg _))
  have b := mul_le_mul_of_nonneg_right (g x hx nx) (Nat.cast_nonneg (α:=ℝ) n)
  have c := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_mul] at c
  rw [stack.tr,copies.tr,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_natCast]
  unfold gain at b
  linarith only [a,b,c,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

set_option maxRecDepth 15000 in
theorem output_cost {X : ℕ} (large : (10:ℝ)^40 ≤ X) (a : ε ≤ 1/(X:ℝ)^1000)
    (nn : 0 ≤ ε) :
    let b := 1/(X:ℝ)^980
    ε ≤ 1/(X:ℝ)^970 ∧ ε+b < 1 ∧ 4*(ε+b) ≤ 1/(X:ℝ)^970 ∧
      b+(ε+b) ≤ 1/(X:ℝ)^970 ∧ ε+b ≤ gain/2 := by
  intro b
  have p : 1 ≤ (X:ℝ) := by linarith
  have xp := zero_lt_one.trans_le p
  have eb := a.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ p (by decide : 980 ≤ 1000)))
  have big : 8*b ≤ 1/(X:ℝ)^970 := by
    have t := le_self_pow₀ (n:=10) p (by decide)
    unfold b
    rw [show 980 = 10+970 from rfl,pow_add]
    field_simp
    linarith only [large,t]
  have lo : (10:ℝ)^250 ≤ (X:ℝ)^980 :=
    (le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide) : (10:ℝ)^250 ≤ (10^40)^7)
      (pow_le_pow_left₀ (by positivity) large _)).trans (pow_le_pow_right₀ p (by decide))
  have l := one_div_le_one_div_of_le (by positivity) lo
  change ε ≤ b at eb
  change b ≤ _ at l
  unfold gain
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [nn,l,big,eb]

set_option maxRecDepth 15000 in
theorem enlarge {X : ℕ} (h : LocalModel Ω ε M) (sep : Separated Ω (1/20000) M)
    (large : (10:ℝ)^40 ≤ X) (prec : ε ≤ 1/(X:ℝ)^1000)
    (s : Success Ω M X) {w : G} (hw : w∈Ω) (nw : w≠1) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (N : G → Matrix J J ℂ),
      Fintype.card I ≤ Fintype.card J ∧ Fintype.card J ≤ 3*Fintype.card I ∧
      LocalModel Ω (1/(X:ℝ)^970) N ∧ Separated Ω (1/20000) N ∧ Gap Ω (1/10^242) N ∧
      ∀ δ, Lifted Ω δ M → Lifted Ω (δ + 1/(X:ℝ)^970) N := by
  obtain ⟨P,p,le,g⟩ := s
  have pos : 0 < P.rank := by
    by_contra! no
    have v := g w hw nw
    rw [Nat.eq_zero_of_le_zero no,Nat.cast_zero,mul_zero] at v
    exact (norm_nonneg _).not_gt v
  obtain ⟨W,i,u⟩ := p.exists_isometry
  let : Nonempty (Fin P.rank) := Fin.pos_iff_nonempty.mp pos
  obtain ⟨e,sm,fit,cost,gap⟩ := output_cost large prec h.nonneg
  obtain ⟨T,t,err,near⟩ := corner i u h
    (fun x hx => (opNorm_le_frobeniusNorm _).trans (le x hx)) (by positivity) sm
  have b : Gap Ω (gain/2) T := by
    intro x hx nx
    apply (change_trace (near x hx)).trans
    rw [trace_mul_cycle,u,Fintype.card_fin]
    linarith only [g x hx nx,mul_le_mul_of_nonneg_right gap
      (Nat.cast_nonneg (α:=ℝ) P.rank)]
  obtain ⟨n,hn,d,D⟩ := choose_copies pos P.rank_le_card_height
  let R := I ⊕ (Fin P.rank × Fin n)
  have c : Fintype.card R = Fintype.card I + P.rank*n := by
    simp only [R,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  refine ⟨R,inferInstance,inferInstance,fun x => stack (M x) (copies n (T x)),
    by rw [c]; omega,by rw [c]; omega,
    stack.model (h.restrict (Subset.refl _) h.one h.inv e)
      (copies.model hn (t.restrict (Subset.refl _) h.one h.inv fit)),
    stack.separated sep _,deficit_sum h b (by rwa [Fintype.card_fin]),?_⟩
  intro δ z
  have a := lift_through i err z
  exact stack.lifted (z.mono (Subset.refl _) (le_add_of_nonneg_right (by positivity)))
    (copies.lifted n (a.mono (Subset.refl _) (add_le_add_right cost _)))

end Trace
end BabaiDiameter.LogLog
