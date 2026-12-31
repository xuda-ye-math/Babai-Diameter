import BabaiDiameter.LogLog.QuantumQuotientPolar
import BabaiDiameter.LogLog.QuantumEmbedding

/-! Transfer a matrix coefficient of a word to the quotient model. The
empty word uses exact preservation of the identity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace QuotientCorner

variable {G Q K J : Type} [Group G] [Group Q] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] {V : BallSystem G} {q : G →* Q} {Ω : Finset Q}
  {L : G → Matrix K K ℂ} {W : Matrix K J ℂ} {r ε : ℝ}
  {N : Q → Matrix J J ℂ} {δ : ℝ} (d : QuotientCorner V q Ω L W r ε)

include d in
theorem word (hN : LocalModel Ω δ N)
    (near : ∀ a ∈ V.sets r, (L a * W - W * N (q a)).opNorm ≤ 13*ε)
    (small : 13*ε ≤ δ) (w : List G) {t : ℝ} (ht : 0 ≤ t)
    (hw : (w.length:ℝ)*t ≤ r) (letters : ∀ x ∈ w, x ∈ V.sets t) :
    (Wᴴ * (w.map L).prod * W - N (q w.prod)).opNorm ≤ 2*w.length*δ := by
  by_cases wn : w.length = 0
  · rw [List.length_eq_zero_iff.mp wn]
    simp [hN.identity,d.iso]
  have ha := V.mono hw (V.product ht w letters)
  have sub := V.mono (hw.trans (by linarith only [d.radius] : r ≤ 3*r))
  have app := d.model.ball_error V ht w letters sub
  have hw' := opNorm_le_one_of_isometry d.iso
  have left := (opNorm_mul_le_right ((opNorm_conjTranspose W).trans_le hw') _).trans (near _ ha)
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,d.iso,Matrix.one_mul] at left
  apply (opNorm_sub_le_add_sub _ (Wᴴ * L w.prod * W) _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  have a := (opNorm_mul_le_left (Wᴴ * ((w.map L).prod - L w.prod)) hw').trans
    (opNorm_mul_le_right ((opNorm_conjTranspose W).trans_le hw') _)
  rw [opNorm_sub_comm (w.map L).prod] at a
  have n : (1:ℝ) ≤ w.length := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr wn
  have m : (((w.length - 1:ℕ)):ℝ) ≤ w.length := by exact_mod_cast Nat.sub_le _ _
  have first := (a.trans app).trans (mul_le_mul m
    (by linarith only [d.model.nonneg,small] : ε ≤ δ) d.model.nonneg (Nat.cast_nonneg _))
  have second := (left.trans small).trans (le_mul_of_one_le_left hN.nonneg n)
  exact (add_le_add first second).trans_eq (by ring)

omit [DecidableEq K] in
theorem coeff {A B ω : Matrix J J ℂ} (s : State ω) (diff : (A-B).opNorm ≤ δ) :
    ‖(ω*A).trace - (ω*B).trace‖ ≤ δ := by
  rw [← trace_sub,← Matrix.mul_sub,trace_mul_comm]
  apply (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
  rw [s.traceNorm_eq,mul_one]
  exact diff

end QuotientCorner

variable {I G : Type} [Fintype I] [DecidableEq I]

theorem copies_prod (B : ℕ) (L : G → Matrix I I ℂ) (w : List G) :
    copies B (w.map L).prod = (w.map (fun x => copies B (L x))).prod := by
  induction w with
  | nil => simp [copies.id]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← copies.mul,ih]

end BabaiDiameter.LogLog.Quantum
