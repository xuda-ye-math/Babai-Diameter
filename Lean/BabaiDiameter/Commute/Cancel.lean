import BabaiDiameter.Commute.Law

/-! Removing the two occurrences of one letter in a four-letter commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments Averaging
open scoped commutatorElement
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J]
  {V : BallSystem G} {s : Scale} {R : ℝ} {M : G → Matrix I I ℂ}
  (T : Tests V s R) {x y : G} (h : LocalModel (V.sets R) s.ε M)

theorem Tests.comm_dom (T : Tests V s R) : V.sets (24*T.r) ⊆ V.sets R :=
  V.mono (by linarith only [T.room,T.r_one])

include h

theorem invert_move (hx : x ∈ V.sets R) (B : Matrix I J ℂ) :
    (M x⁻¹*B-B).frobeniusNorm = (M x*B-B).frobeniusNorm := by
  rw [← h.act_diff hx,h.adjoint x hx,Compare.undo (h.unitary x hx),frobeniusNorm_sub_comm]

theorem cancel_move (hx : x ∈ V.sets R) (hy : y ∈ V.sets R) (B : Matrix I J ℂ) :
    (M x * (M y * (M x⁻¹ * (M y⁻¹ * B))) - B).frobeniusNorm ≤
      (M x*(M y⁻¹*B)-M y⁻¹*B).frobeniusNorm + (M x*B-B).frobeniusNorm := by
  apply (frobeniusNorm_sub_le_add_sub _ (M x*B) _).trans
  rw [h.act_diff hx]
  have hy' : M y*(M y⁻¹*B) = B := by
    rw [h.adjoint _ hy,Compare.undo (h.unitary _ hy)]
  apply add_le_add_left
  apply le_of_eq
  calc
    _ = (M y*(M x⁻¹*(M y⁻¹*B))-M y*(M y⁻¹*B)).frobeniusNorm :=
        by rw [hy']
    _ = _ := by rw [h.act_diff hy,invert_move h hx]

theorem word_error (hx : x ∈ V.sets (6*T.r)) (hy : y ∈ V.sets (6*T.r))
    {B : Matrix I J ℂ} (unit : B.frobeniusNorm ≤ 1) :
    (M ⁅x,y⁆*B-M x*(M y*(M x⁻¹*(M y⁻¹*B)))).frobeniusNorm ≤ 3*s.ε := by
  have rp : 0 ≤ 6*T.r := by linarith only [T.r_one]
  have e := h.ball_error V rp [x,y,x⁻¹,y⁻¹] (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact V.inv hx
    · exact V.inv hy)
    (by simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
        apply V.mono; linarith only [T.room,T.r_one])
  have m := op_delta e unit
  simpa [commutatorElement_def,Matrix.mul_assoc,mul_assoc] using m

theorem comm_point (hx : x ∈ V.sets (6*T.r)) (hy : y ∈ V.sets (6*T.r))
    {B : Matrix I J ℂ} (unit : B.frobeniusNorm ≤ 1) :
    (M ⁅x,y⁆*B-B).frobeniusNorm^2 ≤ 18*s.ε^2 +
      4*(M x*(M y⁻¹*B)-M y⁻¹*B).frobeniusNorm^2 + 4*(M x*B-B).frobeniusNorm^2 := by
  have h1 := word_error T h hx hy unit
  have h2 := cancel_move h (T.six_dom hx) (T.six_dom hy) B
  apply le_trans (twice _ (M x*(M y*(M x⁻¹*(M y⁻¹*B)))) _)
  linarith only [pow_le_pow_left₀ (frobeniusNorm_nonneg _) h1 2,
    le_twice (frobeniusNorm_nonneg _) h2]

end BabaiDiameter.Testing
