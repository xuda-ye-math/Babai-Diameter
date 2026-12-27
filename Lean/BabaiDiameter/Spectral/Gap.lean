import BabaiDiameter.Models.Parameters
import BabaiDiameter.Foundations.States

/-! A discrete spectral gap by counting the eigenvalues that can approach
a grid of thresholds. Multiplicities are included in the count. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
variable {I : Type*} [Fintype I] {d : I → ℝ} {F a δ : ℝ} {r : ℕ}

theorem trace_count (nn : ∀ i, 0 ≤ d i) (tr : ∑ i, d i = F) (a : ℝ) :
    ((univ.filter fun i => a ≤ d i).card : ℝ) * a ≤ F := by
  rw [← tr]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=univ.filter fun i => a ≤ d i) nn)
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=univ.filter fun i => a ≤ d i)
      (f:=fun _ => a) (g:=d) fun _ hi => (mem_filter.mp hi).2)

theorem threshold_grid (nn : ∀ i, 0 ≤ d i) (tr : ∑ i, d i = F) (fp : 0 < F)
    (rp : 0 < r) (dp : 0 < δ) (room : 3*δ*r ≤ F/r) :
    ∃ t : ℝ, 2*F/r ≤ t ∧ t ≤ 3*F/r ∧ ∀ i, δ ≤ |d i - t| := by
  have rp' : 0 < (r:ℝ) := Nat.cast_pos.mpr rp
  have one : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  let B := univ.filter fun i => F/r ≤ d i
  have count : B.card ≤ r := by
    have le : (B.card:ℝ)*(F/r) ≤ F := trace_count nn tr _
    rw [← mul_div_assoc,div_le_iff₀ rp',mul_comm F] at le
    exact Nat.cast_le.mp (le_of_mul_le_mul_right le fp)
  let tick := fun n : Fin (r+1) => 2*F/r + 3*δ*n.val
  have bounds (n : Fin (r+1)) : 2*F/r ≤ tick n ∧ tick n ≤ 3*F/r := by
    have le : (n.val:ℝ) ≤ r := Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)
    unfold tick
    rw [mul_div_assoc,mul_div_assoc]
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [room,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 3*δ)]⟩
  by_contra! bad
  have close (n : Fin (r+1)) : ∃ i : B, |d i.val - tick n| < δ := by
    obtain ⟨i,hi⟩ := bad _ (bounds n).1 (bounds n).2
    have low := (bounds n).1
    rw [mul_div_assoc] at low
    refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hi⟩
    linarith only [low,(abs_lt.mp hi).1,room,dp,mul_le_mul_of_nonneg_left one dp.le]
  choose f hf using close
  have sep (n m : Fin (r+1)) (lt : n.val < m.val) : f n ≠ f m := by
    intro eq
    have u := (abs_lt.mp (hf n)).2
    have v := (abs_lt.mp (hf m)).1
    rw [eq] at u
    have le : (n.val:ℝ) + 1 ≤ m.val := by exact_mod_cast (Nat.succ_le_of_lt lt)
    unfold tick at u v
    linarith only [u,v,dp,mul_le_mul_of_nonneg_left le dp.le]
  have inj : Function.Injective f := by
    intro n m h
    rcases lt_trichotomy n.val m.val with lt|eq|gt
    · exact (sep n m lt h).elim
    · exact Fin.ext eq
    exact (sep m n gt h.symm).elim
  have large := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at large
  exact Nat.not_succ_le_self _ (large.trans count)

theorem Regime.cut_room {k X : ℝ} (reg : Regime k X) (fp : 0 < F)
    (rp : 0 < r) (small : (r:ℝ) ≤ X^2) :
    3 * (F / X^6) * r ≤ F / r := by
  have xp := reg.positive
  have rpos : 0 < (r:ℝ) := Nat.cast_pos.mpr rp
  field_simp
  have h : 3 ≤ X^2 := by linarith [reg.large,le_self_pow₀ reg.xpos (by decide : 2 ≠ 0)]
  linarith only [pow_le_pow_left₀ rpos.le small 2,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X^4)]

end BabaiDiameter
