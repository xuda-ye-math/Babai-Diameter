import BabaiDiameter.LogLog.OnePass
import BabaiDiameter.LogLog.PassageWords

/-! The first passage preserves the alphabet, as its projection kernel
centralizes the residual and misses all short nonidentity elements. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN

namespace Internal
variable {s : Scales} {m : ℕ} {f g h : Frame s} {L : Subgroup f.Q} {L' : Subgroup g.Q}
  {A : Finset f.Q}

theorem two (s : Scales) : 2 ≤ 8*s.W^5 := by
  linarith only [one_le_pow₀ (n:=5) s.W1]

theorem room (ml : (m:ℝ) ≤ 10^501*s.W) (large : 10^600 ≤ s.q) :
    4*(m:ℝ)+12+(2*(m:ℝ)+2+4*s.W^5)*1 ≤ 8*s.W^5 := by
  have coef : 10^501 ≤ s.W :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 501 ≤ 600)).trans
      (large.trans (s.q_le.trans s.ℓ_le))
  have le : (m:ℝ) ≤ s.W^2 := ml.trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_right coef s.Wp.le)
  linarith only [le,mul_le_mul_of_nonneg_right s.W_large (sq_nonneg s.W),
    one_le_pow₀ (n:=2) s.W1,pow_le_pow_right₀ s.W1 (by decide : 3 ≤ 5)]

theorem short (s : Scales) : s.short ≤ (s.P:ℝ)^6 := by
  rw [Scales.short,pow_succ' (s.P:ℝ) 5]
  exact mul_le_mul_of_nonneg_right (by linarith only [s.P_large]) (pow_nonneg s.Pp.le _)

theorem survive (p : View.Passage s.B f.view g.view L)
    (test : ∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B L : Set f.Q) → z = 1)
    (z : L) (sz : z.val ∈ f.V.sets ((s.P:ℝ)^6)) (eq : p.ρ z = 1) : z.val = 1 := by
  have k := p.ker_eq.le (MonoidHom.mem_ker.mpr eq)
  apply test _ sz
  rw [← residual_subtype]
  apply mem_centralizer_iff.mpr
  rintro _ ⟨u,hu,rfl⟩
  exact congrArg L.subtype (mem_centralizer_iff.mp k _ hu)

theorem first (unit : 1 ∈ A) (symm : ∀ u ∈ A, u⁻¹ ∈ A)
    (big : 0 < log (A.card:ℝ)) (fit : ball A (8*s.W^5) ⊆ f.V.sets s.short)
    (gen : Subgroup.closure (A:Set f.Q) = L)
    (test : ∀ z ∈ f.V.sets ((s.P:ℝ)^6),
      z ∈ centralizer (residual s.B L : Set f.Q) → z = 1) :
    ∃ (g : Frame s) (p : View.Passage s.B f.view g.view L) (D : Finset g.Q),
      Admissible D ∧ log (A.card:ℝ) ≤ log (D.card:ℝ) ∧
      ∀ y, y ∈ D ↔ ∃ u : L, p.ρ u = y ∧ u.val ∈ A := by
  have le : 1 ≤ 8*s.W^5 := one_le_two.trans (two s)
  have sub := (subset_ball le (S:=A)).trans fit
  have many : 1 < A.card := by
    by_contra! h
    exact big.not_ge (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h))
  have non : ¬ Small s.B L := by
    intro sm
    obtain ⟨x,hx,nx⟩ := Finset.exists_mem_ne many 1
    apply nx (test x (f.V.mono (short s) (sub hx)) ?_)
    rw [show residual s.B L = ⊥ from sm]
    apply mem_centralizer_iff.mpr
    intro y hy
    rw [Subgroup.mem_bot.mp hy,one_mul,mul_one]
  have ctl : Controlled f.V s.short L := ⟨A,gen,Finset.coe_subset.mpr sub⟩
  obtain ⟨g,p⟩ := Frame.descend ctl non
  obtain ⟨D,adm,eq⟩ := passage_table A unit symm gen p
  let r : A → L := fun u => ⟨u.val,gen.le (Subgroup.subset_closure u.property)⟩
  let d : A → D := fun u => ⟨p.ρ (r u),(eq _).mpr ⟨r u,rfl,u.property⟩⟩
  have inj : Function.Injective d := by
    intro u v e
    have same : p.ρ (r u) = p.ρ (r v) := congrArg Subtype.val e
    have k : p.ρ ((r u)⁻¹*r v) = 1 := by rw [map_mul,map_inv,same,inv_mul_cancel]
    have hdiff : u.val⁻¹*v.val ∈ ball A (1+1) :=
      mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (subset_ball le_rfl u.property))
        (subset_ball le_rfl v.property)
    have sv := f.V.mono (short s) (fit (ball_mono (by linarith only [two s]) hdiff))
    exact Subtype.ext (inv_mul_eq_one.mp (survive p test _ sv k))
  have count := Fintype.card_le_of_injective d inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  exact ⟨g,p,D,adm,log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr count),eq⟩

end Internal
end BabaiDiameter.LogLog
