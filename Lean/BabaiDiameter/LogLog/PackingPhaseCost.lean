import BabaiDiameter.LogLog.PackingPhaseCode

/-! Large ranks allow entrywise coding. At small rank the number of
selected rows times the logarithm of the row budget is linear in the rank. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

variable {G A B : Type} {Y : Finset G} {p : G → A → B → ℂ} {k : ℝ} {r : ℕ}

def Records (Y : Finset G) (p : G → A → B → ℂ) (k : ℝ) (r : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (c : G → C), log ((Y.image c).card:ℝ) ≤ 10^10*(r:ℝ) ∧
    ∀ y ∈ Y, ∀ t ∈ Y, c y = c t → ∀ i j, ‖p y i j-p t i j‖ ≤ 1/k^10

theorem low_cost {n : ℕ} (rp : 0 < r) (nr : 2^n ≤ 2*r^2) :
    (n:ℝ)*log ((↑(r^2:ℕ)):ℝ) ≤ 10^10*(r:ℝ) := by
  have one : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr rp
  have pos := zero_lt_one.trans_le one
  have b := log_le_log (show (0:ℝ) < 2^n by positivity)
    (show (2:ℝ)^n ≤ 2*(r:ℝ)^2 by exact_mod_cast nr)
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at b
  have e := log_le_self (sqrt_nonneg (r:ℝ))
  rw [log_sqrt pos.le] at e
  have nle : (n:ℝ) ≤ 10*√(r:ℝ) := by
    have ll : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [b,e,one_le_sqrt.mpr one,log_two_lt_d9,
      mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) n)]
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
  calc
    _ ≤ 10*√(r:ℝ) * (4*√(r:ℝ)) :=
      mul_le_mul nle (by linarith only [e]) (mul_nonneg (by norm_num) (log_nonneg one))
        (by positivity)
    _ = 40*r := by rw [show (10:ℝ)*√(r:ℝ)*(4*√(r:ℝ)) = 40*(√(r:ℝ))^2 by ring,sq_sqrt pos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) pos.le

private def width (k : ℝ) : ℕ := ⌈100*k⌉₊

private theorem fit (big : 10^30 ≤ k) :
    1 + gap k/2 ≤ 2^width k*(gap k/2) := by
  have kp := pos big
  have cost : (3:ℝ)*k^20 ≤ 2^width k := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow,Nat.cast_ofNat]
    have le : 100*k ≤ (width k:ℝ) := Nat.le_ceil _
    have ll : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [le,log_le_self kp.le,log_le_self (by norm_num : (0:ℝ) ≤ 3),
      mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) (width k)),base big]
  unfold gap
  field_simp
  linarith only [cost,one_le_pow₀ (n:=20) (base big)]

private theorem scalar (v : G → ℂ) (unit : ∀ y, ‖v y‖ = 1) (big : 10^30 ≤ k) :
    RowLimit Y (fun y (_ : Unit) => v y) (gap k) (2^(width k * 2)) := by
  intro Z _ sep
  have gp := gap_pos big
  have h := bounded_packing Z v (by positivity : 0 < gap k/2) (fit big)
    (fun y _ => (unit y).le) (by
      intro y hy t ht ne
      obtain ⟨_,h⟩ := sep y hy t ht ne
      rw [add_halves]
      exact h)
  rwa [Complex.finrank_real_complex] at h

private theorem high_cost [Fintype A] [Fintype B] (big : 10^30 ≤ k)
    (ac : (Fintype.card A:ℝ) ≤ k) (bc : (Fintype.card B:ℝ) ≤ k)
    (large : k^4 ≤ (r:ℝ)) :
    (Fintype.card (A × B):ℝ) * log ((↑(2^(width k * 2):ℕ)):ℝ) ≤ 10^10*(r:ℝ) := by
  have kp := pos big
  have le : (width k:ℝ) ≤ 101*k := by
    have h : (width k:ℝ) < 100*k+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,base big]
  rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [log_pow]
  push_cast
  have lp : 0 ≤ log 2 := log_nonneg (by norm_num)
  calc
    _ ≤ k*k*((101*k*2)*1) := by gcongr; linarith only [log_two_lt_d9]
    _ = 202*k^3 := by ring
    _ ≤ _ := mul_le_mul (by norm_num)
      ((pow_le_pow_right₀ (base big) (by decide : (3:ℕ) ≤ 4)).trans large) (by positivity)
      (by positivity)

theorem high [Fintype A] [Fintype B] (ne : Y.Nonempty) (big : 10^30 ≤ k)
    (ac : (Fintype.card A:ℝ) ≤ k) (bc : (Fintype.card B:ℝ) ≤ k)
    (large : k^4 ≤ (r:ℝ)) (unit : ∀ y i j, ‖p y i j‖ = 1) : Records Y p k r := by
  obtain ⟨C,ft,c,l,corr⟩ := encode (fun y (i : A × B) (_ : Unit) => p y i.1 i.2)
    ne (gap_pos big) univ (2^(width k * 2)) (fun i _ =>
      scalar (fun y => p y i.1 i.2) (fun y => unit y _ _) big)
  rw [card_univ] at l
  exact ⟨C,ft,c,l.trans (high_cost big ac bc large),fun y hy t ht eq i j =>
    (corr _ hy _ ht eq (i,j) (mem_univ _) ()).trans (twice big)⟩

end BabaiDiameter.LogLog.Packing.PhaseRows
