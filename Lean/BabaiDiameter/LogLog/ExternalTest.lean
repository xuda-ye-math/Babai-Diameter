import BabaiDiameter.LogLog.World

/-! An element outside the current subgroup may still be tested
using only conjugators from the prescribed alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

namespace World
variable {s : Scales} {f : Frame s} {L : Subgroup f.Q}

private theorem external_size {c : ℝ} (h : c ≤ s.W^5) :
    1+c*(s.W^5/10+1) ≤ s.W^10 := by
  have aux : 10 ≤ s.W^5 := (le_trans (by norm_num) s.W_large).trans
    (le_self_pow₀ s.W1 (by decide))
  have le : c*(s.W^5/10+1) ≤ s.W^5*(s.W^5/10+1) :=
    mul_le_mul_of_nonneg_right h (by linarith only [aux])
  linarith only [le,mul_le_mul_of_nonneg_left aux (pow_nonneg s.Wp.le 5),aux]

theorem external_test (w : World s) (A : Finset f.Q)
    (unit : 1 ∈ A) (symm : ∀ x ∈ A, x⁻¹ ∈ A) (gen : Subgroup.closure (A:Set f.Q) = L)
    (sub : A ⊆ f.V.sets ((s.P:ℝ)^6)) (z : f.Q) (len : z ∈ f.V.sets ((s.P:ℝ)^6))
    (act : z ∉ centralizer (residual s.B L : Set f.Q)) :
    ∃ E : Finset f.Q, 1 ∈ E ∧ E ⊆ ball A (s.W^5/10) ∧ (E.card:ℝ) ≤ s.W^10 ∧
      ¬ Small s.B (Subgroup.closure ((fun g => g*z*g⁻¹) '' (E:Set f.Q))) := by
  let T := insert z (insert z⁻¹ A)
  let H := Subgroup.closure (T:Set f.Q)
  have incl (x : f.Q) : x ∈ T ↔ x = z ∨ x = z⁻¹ ∨ x ∈ A := by
    simp only [T,Finset.mem_insert]
  have tunit := (incl _).mpr (Or.inr (Or.inr unit))
  have tm : ∀ x ∈ T, x⁻¹ ∈ T := by
    intro x hx
    apply (incl _).mpr
    rcases (incl _).mp hx with rfl|rfl|a
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (inv_inv _)
    · exact Or.inr (Or.inr (symm _ a))
  have short : T ⊆ f.V.sets ((s.P:ℝ)^6) := by
    intro x hx
    rcases (incl _).mp hx with rfl|rfl|a
    · exact len
    · exact f.V.inv len
    · exact sub a
  have le : L ≤ H := gen.ge.trans (Subgroup.closure_mono
    fun x hx => (incl x).mpr (Or.inr (Or.inr hx)))
  have nz : z ∉ centralizer (residual s.B H : Set f.Q) :=
    fun e => act (centralizer_le (residual_mono s.B le) e)
  have non : ¬ Small s.B H := by
    intro h
    apply nz
    rw [show residual s.B H = ⊥ from h]
    exact mem_centralizer_iff.mpr (fun x hx => by rw [mem_bot.mp hx,one_mul,mul_one])
  have ctl : Controlled f.V ((s.P:ℝ)^6) H := ⟨T,rfl,Finset.coe_subset.mpr short⟩
  obtain ⟨g,p⟩ := Frame.auxiliary ctl non
  obtain ⟨D,d,table⟩ := passage_table T tunit tm rfl p
  let u : H := ⟨z,Subgroup.subset_closure ((incl _).mpr (.inl rfl))⟩
  have survives : p.ρ u ≠ 1 := by
    intro e
    have k := p.ker_eq.le (MonoidHom.mem_ker.mpr e)
    apply nz
    rw [← residual_subtype]
    apply mem_centralizer_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact congrArg H.subtype (mem_centralizer_iff.mp k _ hx)
  have tiny (x : H) (hx : x.val ∈ f.V.sets ((s.P:ℝ)^6)) :
      p.ρ x ∈ g.V.sets ((s.P:ℝ)^10) :=
    g.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 10)) (p.short hx)
  have letters : D ⊆ g.V.sets ((s.P:ℝ)^10) := by
    intro y hy
    obtain ⟨v,rfl,hv⟩ := (table _).mp hy
    exact tiny v (short hv)
  obtain ⟨F,inc,count,big⟩ := w.conjugators g D d letters (p.ρ u) survives (tiny u len)
  have t : 0 ≤ s.W^5/10 := by have := s.Wp; positivity
  obtain ⟨E,j,k,b,c⟩ := external_transfer A z rfl p.ρ D table u rfl t F inc big
  exact ⟨E,j,k,b.trans (external_size count),c⟩

end World
end BabaiDiameter.LogLog
