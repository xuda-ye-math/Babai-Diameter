import BabaiDiameter.LogLog.CycloVariation
import BabaiDiameter.LogLog.CycloAverage

/-! The sample maximum and the interpolation parameters. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo
open Polynomial Finset
variable {D i N L : ℕ} {S : Finset ℂ} {P : ℂ → ℂ[X]} {M δ B H Y : ℝ}

theorem parameters (d2 : 2 ≤ D) (large : 10^10 ≤ Y) (small : (D:ℝ)^1000 ≤ Y) :
    (↑(D^10):ℝ) ≤ Y^5 ∧ Y^5 ≤ Y^6 ∧
    ∃ L : ℕ, 0 < L ∧ 96*(D:ℝ)^2*Y^5 ≤ L ∧ 2*(L:ℝ)*(D:ℝ)^2 ≤ Y^6 := by
  have dp : (2:ℝ) ≤ D := by exact_mod_cast d2
  have d : (1:ℝ) ≤ D := by linarith only [dp]
  have y : 1 ≤ Y := by linarith only [large]
  have yp := zero_lt_one.trans_le y
  have lo : 96 ≤ (D:ℝ)^10 :=
    le_trans (by norm_num : (96:ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) dp _)
  have v : 4*(D:ℝ)^14 ≤ Y := by
    calc
      _ ≤ (D:ℝ)^2 * (D:ℝ)^14 := by
        exact mul_le_mul_of_nonneg_right (by nlinarith only [dp]) (by positivity)
      _ = (D:ℝ)^16 := by ring
      _ ≤ Y := (pow_le_pow_right₀ d (by decide : 16 ≤ 1000)).trans small
  have pos : 1 ≤ (D:ℝ)^12*Y^5 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ d) (one_le_pow₀ y)
  refine ⟨?_,pow_le_pow_right₀ y (by decide),⌈(D:ℝ)^12*Y^5⌉₊,Nat.ceil_pos.mpr
    (zero_lt_one.trans_le pos),?_,?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ d (by decide : 10 ≤ 1000)).trans
      (small.trans (le_self_pow₀ y (by decide)))
  · apply le_trans _ (Nat.le_ceil _)
    linarith only [mul_le_mul_of_nonneg_right lo (show 0 ≤ (D:ℝ)^2*Y^5 by positivity)]
  · have hi := Nat.ceil_lt_add_one (zero_le_one.trans pos)
    have lt : (⌈(D:ℝ)^12*Y^5⌉₊:ℝ) ≤ 2*((D:ℝ)^12*Y^5) := by linarith only [hi,pos]
    linarith only [mul_le_mul_of_nonneg_right lt (sq_nonneg (D:ℝ)),
      mul_le_mul_of_nonneg_right v (show 0 ≤ Y^5 by positivity)]

theorem short_interval (inside : (i:ℝ) ≤ H) (nB : (N:ℝ) ≤ B) (bH : B ≤ H) :
    ∃ b : ℕ, ∀ j ∈ range N, (↑(b+j):ℝ) ≤ H ∧ ‖(↑(b+j):ℂ) - (i:ℂ)‖ ≤ B := by
  refine ⟨i-N,?_⟩
  intro j hj
  have jn := mem_range.mp hj
  have dist : ‖(↑(i-N+j):ℂ) - (i:ℂ)‖ ≤ B := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast i,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_le]
    have e1 : (i:ℝ) ≤ (↑(i-N+j):ℝ)+N := by exact_mod_cast (show i ≤ i-N+j+N by omega)
    have e2 : (↑(i-N+j):ℝ) ≤ i+(N:ℝ) := by exact_mod_cast (show i-N+j ≤ i+N by omega)
    constructor <;> linarith
  refine ⟨?_,dist⟩
  rcases le_total i N with h | h
  · exact (Nat.cast_le.mpr (show i-N+j ≤ N by omega)).trans (nB.trans bH)
  · exact (Nat.cast_le.mpr (show i-N+j ≤ i by omega)).trans inside

theorem samples_max (ne : S.Nonempty) (P : ℂ → ℂ[X]) (hp : 0 ≤ H) :
    ∃ (z : ℂ) (i : ℕ), z ∈ S ∧ (i:ℝ) ≤ H ∧
      ∀ w ∈ S, ∀ j : ℕ, (j:ℝ) ≤ H → ‖(P w).eval (j:ℂ)‖ ≤ ‖(P z).eval (i:ℂ)‖ := by
  let A := S ×ˢ range (⌊H⌋₊+1)
  have iff (z : ℂ) (i : ℕ) : (z,i) ∈ A ↔ z ∈ S ∧ (i:ℝ) ≤ H := by
    rw [mem_product,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hp]
  obtain ⟨w,hw⟩ := ne
  obtain ⟨⟨z,i⟩,hzi,top⟩ := exists_max_image A
    (fun t => ‖(P t.1).eval (t.2:ℂ)‖) ⟨(w,0),(iff w 0).mpr ⟨hw,by simpa using hp⟩⟩
  obtain ⟨hz,hi⟩ := (iff _ _).mp hzi
  exact ⟨z,i,hz,hi,fun u hu j hj => top (u,j) ((iff _ _).mpr ⟨hu,hj⟩)⟩

theorem sample_estimate (d2 : 2 ≤ D) (nB : (↑(D^10):ℝ) ≤ B) (bH : B ≤ H)
    (lp : 0 < L) (spread : 96*(D:ℝ)^2*B ≤ L) (room : 2*(L:ℝ)*(D:ℝ)^2 ≤ H)
    (ne : S.Nonempty) (size : S.card ≤ D) (deg : ∀ z ∈ S, (P z).natDegree < D)
    (roots : ∀ z ∈ S, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2)
    (bounded : ∀ i : ℕ, (i:ℝ) ≤ H → ‖∑ z ∈ S, z^i * (P z).eval (i:ℂ)‖ ≤ δ) :
    ∀ z ∈ S, ∀ i : ℕ, (i:ℝ) ≤ H → ‖(P z).eval (i:ℂ)‖ ≤ 2*δ := by
  have hp := (Nat.cast_nonneg _).trans (nB.trans bH)
  obtain ⟨z,i,hz,inside,maximal⟩ := samples_max ne P hp
  let M := ‖(P z).eval (i:ℂ)‖
  have mp : 0 ≤ M := norm_nonneg _
  obtain ⟨b,hb⟩ := short_interval inside nB bH
  have pr : M ≤ δ + M/4 := by
    refine average (P:=P) (i:=i) (b:=b) d2 size mp roots hz (fun w hw => maximal w hw i inside)
      (fun j hj => ?_)
    obtain ⟨hi,hd⟩ := hb j hj
    apply constant_row (by omega) size mp roots hz (bounded _ hi)
    intro w hw
    exact sample_variation (by omega) _ (deg w hw) lp spread room (maximal w hw) inside hd
  exact fun u hu k hk => (maximal u hu k hk).trans (show M ≤ 2*δ by linarith)

end BabaiDiameter.LogLog.Cyclo
