import BabaiDiameter.LogLog.SlenderTableRecords

/-! The soluble count and the total loss after extracting the short-depth subtable. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Slender

variable {s : Scales} (w : World s)

include w in
theorem bound (b : Tables.Rates s) {G : Type} [Group G] [Fintype G]
    (V : BallSystem G) (sol : Layers.term (⊤ : Subgroup G) (Tables.depth s) = ⊥)
    (chain : ShortChains (V.sets (10*b.r):Set G) s.count)
    {c : ℝ} (nn : 0 ≤ c) (limit : Limit V (10*b.r) c)
    (Y : Finset G) (ne : Y.Nonempty) (sub : Y ⊆ V.sets 2)
    (pair : ∀ x ∈ Y, ∀ y ∈ Y, x⁻¹*y ∈ V.sets 2) :
    log (Y.card:ℝ) ≤ 5*(s.W^4*c) := by
  have n {a : ℕ} (h : a ≤ s.count+1) : (a:ℝ) ≤ s.W^2 := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_succ] at e
    exact e.trans (Tables.count_upper w)
  refine finish V sol b.lo b.ladder b.len chain ?_ ?_ ?_ Y ne sub pair
  · intro A _ few len comm
    exact (conjugate_list limit b.rp b.lo A len comm).trans
      (mul_le_mul_of_nonneg_right ((n few).trans (pow_le_pow_right₀ s.W1 (by decide))) nn)
  · intro A B _ _ ac bc D dn ds x z f xm zm shape central
    have t : Spectral.Table V b.T b.r D x z f :=
      ⟨b.rp,b.fit',ds,xm,zm,shape,central⟩
    refine (array_list limit t dn).trans (mul_le_mul_of_nonneg_right ?_ nn)
    exact (mul_le_mul (n ac) (n bc) (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  intro D dn ds comm
  exact (limit D dn (ds.trans (V.mono (by linarith only [b.rp]))) comm).trans
    (le_mul_of_one_le_left nn (one_le_pow₀ s.W1))

theorem loss {u v z : ℝ} (zp : 0 ≤ z) (mass : u ≤ 2*v+z/s.W^4)
    (amount : v ≤ 5*(s.W^4*(z/s.W^20))) : u ≤ z/s.W^3 := by
  have p := s.Wp
  have e : s.W^4*(z/s.W^20) ≤ z/s.W^4 := by
    rw [show s.W^4*(z/s.W^20) = z/s.W^16 by field_simp]
    exact div_le_div_of_nonneg_left zp (pow_pos p _) (pow_le_pow_right₀ s.W1 (by decide))
  have a : 11*z/s.W^4 ≤ z/s.W^3 := by
    rw [pow_succ' s.W 3,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ p]
    exact (mul_le_mul_of_nonneg_right (by linarith only [s.W_large] : 11 ≤ s.W) zp).trans_eq
      (mul_comm _ _)
  rw [mul_div_assoc] at a
  linarith only [mass,amount,e,a]

end Slender
end BabaiDiameter.LogLog.Packing
