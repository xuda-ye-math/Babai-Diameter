import BabaiDiameter.LogLog.DepthData
import BabaiDiameter.Layers.Words

/-! Short generators for successive commutator trees, and their expansion into leaves. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Real Layers
open scoped commutatorElement

namespace Tree
variable {G : Type} [Group G] {F : Finset G} {S : Set G} {P : ℝ} {m J i h : ℕ}

def seeds (F : Finset G) (S : Set G) (m : ℕ) : ℕ → Set G
  | 0 => S
  | i + 1 => {v | ∃ x ∈ seeds F S m i, ∃ y ∈ seeds F S m i,
      ∃ g ∈ ball F (m : ℝ), ⁅x, g*y*g⁻¹⁆ = v}

theorem expand {t : ℝ} (tp : 0 ≤ t) {g x : G} (hg : g ∈ ball F t)
    (hx : x ∈ seeds F S m i) :
    g*x*g⁻¹ ∈ values {v : G | ∃ a ∈ S, ∃ u ∈ ball F (t + (i:ℝ)*m), u*a*u⁻¹ = v} i := by
  induction i generalizing g x t with
  | zero =>
    rw [values, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨x,hx,g,hg,rfl⟩
  | succ i ih =>
    rw [seeds] at hx
    obtain ⟨x,hx,y,hy,u,hu,rfl⟩ := hx
    have e : t + ((i.succ : ℕ) : ℝ)*m = t + m + (i:ℝ)*m := by rw [Nat.cast_succ]; ring
    rw [values, e]
    have nn : 0 ≤ t + m := add_nonneg tp (Nat.cast_nonneg _)
    have gx : g ∈ ball F (t + m) := ball_mono (le_add_of_nonneg_right (Nat.cast_nonneg _)) hg
    refine ⟨_,ih nn gx hx,_,ih nn (mem_ball_mul tp (Nat.cast_nonneg _) hg hu) hy,?_⟩
    simpa only [MulAut.conj_apply, mul_inv_rev, mul_assoc] using
      (map_commutatorElement (MulAut.conj g) x (u*y*u⁻¹)).symm

theorem length (sub : S ⊆ (F : Set G)) (i m : ℕ) :
    seeds F S m i ⊆ (ball F ((4:ℝ)^i * (1+2*m) - 2*m) : Set G) := by
  induction i with
  | zero =>
    rw [seeds, pow_zero, one_mul, add_sub_cancel_right]
    exact sub.trans (Finset.coe_subset.mpr (subset_ball le_rfl))
  | succ i ih =>
    have nn : 0 ≤ (4:ℝ)^i * (1+2*m) - 2*m := by
      linarith only [mul_le_mul_of_nonneg_right
        (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 4))
        (by positivity : 0 ≤ 1 + 2 * (m : ℝ))]
    rw [seeds]
    rintro _ ⟨x,hx,y,hy,g,hg,rfl⟩
    apply (wordBalls F).mono _ ((wordBalls F).commutator nn
      (add_nonneg (by positivity : 0 ≤ 2*(m:ℝ)) nn) (ih hx)
      ((wordBalls F).conjugate (Nat.cast_nonneg _) nn hg (ih hy)))
    rw [pow_succ]
    linarith

theorem short (sub : S ⊆ (F : Set G)) (large : 10^10 ≤ P)
    (ms : (m:ℝ) ≤ P) (j : (4:ℝ)^J ≤ P) (hi : i ≤ J) :
    seeds F S m i ⊆ (ball F (P^5) : Set G) := by
  have p : 1 ≤ P := by linarith
  have h : (4:ℝ)^i ≤ P := (pow_le_pow_right₀ (by norm_num) hi).trans j
  apply (length sub i m).trans
  apply Finset.coe_subset.mpr
  apply ball_mono
  have mul := mul_le_mul h (by linarith only [p,ms] : 1+2*(m:ℝ) ≤ 3*P)
    (by positivity) (by linarith : 0 ≤ P)
  linarith only [mul, sq_nonneg P, Nat.cast_nonneg (α:=ℝ) m, pow_le_pow_right₀ p (by decide : 3 ≤ 5),
    mul_le_mul_of_nonneg_right large (sq_nonneg P)]

theorem derived_term (N : Subgroup G) (i : ℕ) : derived N i = term N i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [derived, Layers.succ, ih]

theorem ceil_cost (large : 10^10 ≤ P) : (⌈2*P^5⌉₊ : ℝ) ≤ 3*P^5 := by
  have p : 1 ≤ P := by linarith
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*P^5), one_le_pow₀ (n:=5) p]

variable [Finite G]

theorem controlled (gen : closure (F : Set G) = ⊤)
    (large : 10^10 ≤ P) (size : log (Nat.card G) ≤ P^5)
    (j : (4:ℝ)^J ≤ P) (hi : i ≤ J) (short : S ⊆ (ball F (P^5) : Set G)) :
    Controlled (wordBalls F) (P^10) (derived (normalClosure S) i) := by
  have p : 1 ≤ P := by linarith
  have genF : Generating (wordBalls F) F 1 (P^5) := ⟨size,zero_le_one,subset_ball le_rfl,gen⟩
  have hp : 0 ≤ P^5 := by positivity
  have oh := overhead_nn (X:=P^5) (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [derived_term]
  apply genF.bound (add_nonneg oh hp) (genF.closure_cost hp short) hi
  have b : overhead 1 (P^5) ≤ 6*P^5 := by unfold overhead; linarith only [ceil_cost large]
  have mul := mul_le_mul j
    (show overhead 1 (P^5) + P^5 + overhead 1 (P^5) ≤ 13*P^5 by linarith)
    (by positivity) (by linarith : 0 ≤ P)
  linarith only [mul,show 0 ≤ P^6 by positivity,pow_le_pow_right₀ p (by decide : 7 ≤ 10),
    mul_le_mul_of_nonneg_right large (show 0 ≤ P^6 by positivity)]

end Tree
end BabaiDiameter.LogLog.Depth
