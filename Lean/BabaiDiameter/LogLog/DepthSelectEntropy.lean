import BabaiDiameter.LogLog.DepthData
import Shared.Probability.Events

/-! Shannon entropy in nats. A fair mixture of distributions with
disjoint supports gains exactly the entropy of a fair bit. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Selection
open Real Finset
variable {α J : Type}

def mix (p q : Law α) := (coin (1/2)).bind fun b => if b then p else q

theorem mix_support (p q : Law α) (E : Finset α)
    (hp : p.support ⊆ E) (hq : q.support ⊆ E) : (mix p q).support ⊆ E := by
  intro x hx
  obtain ⟨b,_,hb⟩ := Law.mem_support_bind.mp hx
  cases b
  · exact hq hb
  · exact hp hb

private theorem mix_image (p q : Law α) (f : α → J) (j : J) :
    ((mix p q).map f).mass j = ((p.map f).mass j + (q.map f).mass j)/2 := by
  classical
  let u := fun x => if f x = j then (1:ℝ) else 0
  change (coin (1/2)).ex (fun b => (if b then p else q).ex u) =
    (p.ex u + q.ex u)/2
  norm_num [coin,Law.ofFinset]
  ring

variable [Fintype J]

def H (p : Law J) := ∑ j, negMulLog (p.mass j)

theorem H_nonneg (p : Law J) : 0 ≤ H p :=
  sum_nonneg fun j _ => negMulLog_nonneg (p.mass_nonneg j) (p.mass_le_one j)

theorem H_bound [Nonempty J] (p : Law J) : H p ≤ log (Fintype.card J) := by
  let n := (Fintype.card J : ℝ)
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have total : ∑ _j : J, n⁻¹ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  have h := concaveOn_negMulLog.le_map_sum (p := p.mass)
    (fun j _ => inv_nonneg.mpr pos.le) total (fun j _ => p.mass_nonneg j)
  simp only [smul_eq_mul,← mul_sum,p.sum_mass,mul_one] at h
  apply le_of_mul_le_mul_left _ (inv_pos.mpr pos)
  unfold H
  exact h.trans_eq (by simp only [negMulLog_def,log_inv,neg_mul_neg,n])

private theorem gain {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y ≤ 2 * negMulLog ((x+y)/2) := by
  have h := concaveOn_negMulLog.2 (show x ∈ Set.Ici 0 from hx)
    (show y ∈ Set.Ici 0 from hy) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*x+1/2*y = (x+y)/2 by ring] at h
  linarith only [h]

private theorem gain_disjoint {x y : ℝ} (disjoint : x = 0 ∨ y = 0) :
    negMulLog x + negMulLog y + (x+y)*log 2 = 2 * negMulLog ((x+y)/2) := by
  rw [div_eq_mul_inv,negMulLog_mul]
  rcases disjoint with rfl|rfl <;> simp only [zero_add,add_zero,
    negMulLog_def,log_inv] <;> ring

theorem H_mix (p q : Law α) (f : α → J) :
    H (p.map f) + H (q.map f) ≤ 2 * H ((mix p q).map f) := by
  unfold H
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mix_image]
  exact gain (Law.mass_nonneg _ _) (Law.mass_nonneg _ _)

theorem H_split (p q : Law α) (f : α → J)
    (sep : ∀ x ∈ p.support, ∀ y ∈ q.support, f x ≠ f y) :
    H (p.map f) + H (q.map f) + 1 ≤ 2 * H ((mix p q).map f) := by
  have spare : 1 ≤ ∑ j, ((p.map f).mass j + (q.map f).mass j) * log 2 := by
    rw [← sum_mul,sum_add_distrib,Law.sum_mass,Law.sum_mass]
    linarith only [Vtlean.NonVN.half_le_log_two]
  apply le_trans (add_le_add le_rfl spare)
  unfold H
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mix_image]
  apply le_of_eq
  apply gain_disjoint
  by_cases h : j ∈ (p.map f).support
  · right
    apply Law.mass_eq_zero
    intro hj
    obtain ⟨x,hx,fx⟩ := Law.mem_support_map.mp h
    obtain ⟨y,hy,fy⟩ := Law.mem_support_map.mp hj
    exact sep x hx y hy (fx.trans fy.symm)
  · exact Or.inl (Law.mass_eq_zero h)

end BabaiDiameter.LogLog.Depth.Selection
