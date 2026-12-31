import BabaiDiameter.LogLog.RootTree
import BabaiDiameter.LogLog.TraceGap

/-! Packing in the real vector space of compressed complex matrices.
The number of dyadic subdivisions can be bounded by the rank parameter. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.RootWord
open Matrix Real
open scoped Classical Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {E : Matrix I I ℂ} {r : ℕ}

omit [DecidableEq I] in
private theorem space (lo : 100 ≤ r) (rank : E.rank ≤ 2*r) :
    (r+3) * (E.rank * E.rank * 2) < r^5 := by
  have p : 0 < r := by omega
  calc
    _ ≤ (2*r) * ((2*r) * (2*r) * 2) := by gcongr; omega
    _ = r^3 * 16 := by ring
    _ < r^3 * r^2 := Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by decide : 16 < 100^2) (Nat.pow_le_pow_left lo 2)) (by positivity)
    _ = _ := by ring

private theorem fit (lo : 100 ≤ r) :
    1 + 1/(4*(r:ℝ)) ≤ 2^(r+3) * (1/(4*(r:ℝ))) := by
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have bound : (r:ℝ) + 1 ≤ 2^r := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=r) : r+1 ≤ 2^r)
  rw [pow_add]
  field_simp
  linarith

theorem collision {s : Scales} (lo : 100 ≤ r) (hi : (r:ℝ)^5 ≤ s.W)
    (proj : IsStarProjection E) (rank : E.rank ≤ 2*r)
    (X : Fin s.a.Y → Matrix I I ℂ) (small : ∀ i, (X i).opNorm ≤ 1) :
    ∃ i j, i ≠ j ∧ (E*X i*E - E*X j*E).opNorm ≤ 1/(2*(r:ℝ)) := by
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨W,iso,eq⟩ := proj.exists_isometry
  let u := fun i => Wᴴ*X i*W
  have norm (i : Fin s.a.Y) : ‖u i‖ ≤ 1 := by
    rw [← opNorm_eq_norm]
    have left := opNorm_le_one_of_isometry iso
    have right : Wᴴ.opNorm ≤ 1 := (opNorm_conjTranspose _).trans_le left
    exact opNorm_mul_le_one (opNorm_mul_le_one right (small i)) left
  by_contra! no
  have apart (i j : Fin s.a.Y) (ne : i ≠ j) :
      1/(4*(r:ℝ)) + 1/(4*(r:ℝ)) ≤ ‖u i - u j‖ := by
    rw [← opNorm_eq_norm,← opNorm_isometry_conj iso]
    have le := (no i j ne).le
    rw [← eq] at le
    simp only [u,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc] at le ⊢
    apply le.trans'
    field_simp
    linarith
  have pack := bounded_packing Finset.univ u (by positivity) (fit lo)
    (fun i _ => norm i) (fun x _ y _ h => apart x y h)
  rw [Finset.card_univ,Fintype.card_fin,Module.finrank_matrix,Complex.finrank_real_complex,
    Fintype.card_fin] at pack
  have cap : r^5 ≤ s.a.W := by unfold Scales.W at hi; exact_mod_cast hi
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    ((space lo rank).trans_le cap)).not_ge pack

omit [DecidableEq I] in
private theorem corner (proj : IsStarProjection E) {X : Matrix I I ℂ} {L : ℝ}
    (leak : (E*X-X*E).opNorm ≤ L) : (X*E-E*X*E).opNorm ≤ L := by
  have he : E*E = E := proj.isIdempotentElem
  have bound := opNorm_mul_le_left (X*E-E*X) proj.opNorm_le_one
  rw [opNorm_sub_comm (X*E) (E*X)] at bound
  rw [Matrix.sub_mul,Matrix.mul_assoc X,he] at bound
  exact bound.trans leak

theorem difference {G : Type} [Group G] {M : G → Matrix I I ℂ}
    {Ω : Finset G} {ε L a : ℝ} (model : LocalModel Ω ε M)
    (proj : IsStarProjection E) {x y : G} (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : x⁻¹*y ∈ Ω)
    (cx : (E*M x-M x*E).opNorm ≤ L) (cy : (E*M y-M y*E).opNorm ≤ L)
    (close : (E*M x*E-E*M y*E).opNorm ≤ a) :
    ((1-M (x⁻¹*y))*E).opNorm ≤ a + 2*L + ε := by
  have d : (M x*E-M y*E).opNorm ≤ a + 2*L := by
    have e := opNorm_sub_le_add_sub (E*M x*E) (E*M y*E) (M y*E)
    rw [opNorm_sub_comm (E*M y*E) (M y*E)] at e
    linarith only [e,corner proj cx,corner proj cy,close,
      opNorm_sub_le_add_sub (M x*E) (E*M x*E) (M y*E)]
  have err := model.approx x hx (x⁻¹*y) hd (by rwa [mul_inv_cancel_left])
  rw [mul_inv_cancel_left] at err
  rw [← opNorm_unitary_mul (model.unitary x hx),← Matrix.mul_assoc,Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul]
  apply (opNorm_sub_le_add_sub _ (M y*E) _).trans
  apply add_le_add d
  rw [← Matrix.sub_mul]
  exact (opNorm_mul_le_left _ proj.opNorm_le_one).trans err

end BabaiDiameter.LogLog.RootWord
