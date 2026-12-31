import BabaiDiameter.LogLog.MotherAccuracy
import BabaiDiameter.LogLog.LieInput

/-! One model is fixed before choosing a chain of quotients. It is
extended by the identity off its domain for use with finite laws. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Vtlean.NonVN Subgroup
open scoped Classical

structure Mother (s : Scales) where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  [ne : Nonempty I]
  M : s.a.G → Matrix I I ℂ
  unit : ∀ x, M x ∈ unitaryGroup I ℂ
  lo : s.W^10 ≤ (Fintype.card I:ℝ)
  hi : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^2
  model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M
  gap : Gap (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/10^242) M

attribute [instance] Mother.ft Mother.dec Mother.ne

namespace Mother
variable {s : Scales} {I : Type} [Fintype I] [DecidableEq I]
  {G : Type} [Group G] {Ω : Finset G} {ε γ : ℝ} {M : G → Matrix I I ℂ}

omit [DecidableEq I] in
theorem copy_gap (n : ℕ) (h : Gap Ω γ M) : Gap Ω γ (fun x => copies n (M x)) := by
  intro x hx ne
  rw [copies.tr,norm_mul,Complex.norm_natCast,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx ne) (Nat.cast_nonneg _)

theorem extend (a : LocalModel Ω ε M) (b : Gap Ω γ M) :
    ∃ N : G → Matrix I I ℂ, (∀ x, N x ∈ unitaryGroup I ℂ) ∧
      LocalModel Ω ε N ∧ Gap Ω γ N := by
  let N (x : G) := if x ∈ Ω then M x else 1
  have eq (x : G) (h : x ∈ Ω) : N x = M x := ite_eq_left h
  have unit (x) : N x ∈ unitaryGroup I ℂ := by
    by_cases h : x ∈ Ω
    · exact (eq x h).symm ▸ a.unitary x h
    rw [show N x = 1 from ite_eq_right h]
    exact (unitaryGroup I ℂ).one_mem
  refine ⟨N,unit,⟨a.dimension,a.nonneg,a.one,a.inv,fun x _ => unit x,
    (eq 1 a.one).trans a.identity,?_,?_⟩,?_⟩
  · intro x h
    rw [eq _ (a.inv _ h),eq _ h,a.adjoint _ h]
  · intro x h y g k
    rw [eq _ k,eq _ h,eq _ g]
    exact a.approx _ h _ g k
  intro x hx ne
  rw [eq _ hx]
  exact b x hx ne

theorem inflate {N : s.a.G → Matrix I I ℂ}
    (h : LocalModel (s.original.sets (radius s)) (1/radius s) N)
    (g : Gap (s.original.sets (radius s)) (1/10^242) N)
    (z : (Fintype.card I:ℝ) ≤ 1200000*s.a.Y) : Nonempty (Mother s) := by
  let n := s.a.W^10
  have pos : 0 < n := pow_pos (Nat.cast_pos.mp s.Wp) _
  have ns : (n:ℝ) = s.W^10 := Nat.cast_pow _ _
  let _ := h.dimension
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
  obtain ⟨M,u,l,w⟩ := extend (copies.model pos h) (copy_gap n g)
  refine ⟨⟨_,M,u,?_,?_,l,w⟩⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,ns]
    exact le_mul_of_one_le_left (pow_nonneg s.Wp.le _) (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,ns,sq]
  apply (mul_le_mul_of_nonneg_right z (pow_nonneg s.Wp.le _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (copies_fit s) s.Yp.le

end Mother
end BabaiDiameter.LogLog
