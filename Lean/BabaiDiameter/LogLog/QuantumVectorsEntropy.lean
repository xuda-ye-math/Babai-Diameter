import BabaiDiameter.LogLog.QuantumVectorsBounds

/-! Restriction of each entropy comparison to the sum of the two
supporting subspaces. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace PhaseVectors

variable {G I : Type} {d m : ℝ} {j J : ℕ}

variable [Fintype I] [DecidableEq I] {ρ A B : Matrix I I ℂ}

omit [Fintype I] [DecidableEq I] in
theorem average_rank [Fintype I] (μ : Law G) (X : G → Matrix I I ℂ) :
    (mean μ (fun x => project (X x))).rank ≤ μ.support.card := by
  apply (rank_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ μ.support, 1 := by
      refine sum_le_sum fun x _ => ?_
      rw [← Complex.coe_smul]
      exact (rank_smul_le _ _).trans (rank_vecMulVec_le _ _)
    _ = _ := by simp

omit [DecidableEq I] in
theorem union_support (A B : Matrix I I ℂ) :
    ∃ P : Matrix I I ℂ, IsStarProjection P ∧ P*A = A ∧ P*B = B ∧ P.rank ≤ A.rank+B.rank := by
  let X := LinearMap.range A.mulVecLin
  let Y := LinearMap.range B.mulVecLin
  obtain ⟨P,hp,h⟩ := exists_isProjection_range_eq (X ⊔ Y)
  refine ⟨P,hp,Plateau.supports hp (h ▸ le_sup_left),Plateau.supports hp (h ▸ le_sup_right),?_⟩
  rw [Matrix.rank,h]
  exact Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq X Y)

theorem loss (ha : State A) (hb : State B) (dp : 1 ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110)
    (ra : (A.rank:ℝ) ≤ room d J) (rb : (B.rank:ℝ) ≤ room d J)
    (dist : (A-B).traceNorm ≤ 4*(1/m^400)) : entropy A - entropy B ≤ 1/m^50 := by
  obtain ⟨P,proj,ea,eb,r⟩ := union_support A B
  have dim : (P.rank:ℝ) ≤ 2*room d J := by
    rw [two_mul]
    apply (Nat.cast_le.mpr r).trans
    rw [Nat.cast_add]
    exact add_le_add ra rb
  have h := (room_bounds dp J).1
  have p := zero_le_one.trans h
  have mp : 0 < m := by linarith only [big]
  have cap : room d J * B.opNorm ≤ 2*room d J := by
    have b := (opNorm_le_traceNorm B).trans_eq hb.traceNorm_eq
    linarith only [mul_le_of_le_one_right p b,p]
  apply le_trans _ (continuity_cost dp size big ju)
  exact Plateau.loss ha hb proj ea eb dim h h cap (by positivity) (leakage_size big) dist

theorem encode_upper (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110)
    (U : G → Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (μ : Law G) (few : μ.support.card ≤ 2^J)
    (move : ∀ x ∈ μ.support, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400) :
    entropy (mean μ (fun x => project (U x*CFC.sqrt ρ))) ≤ 3*m := by
  let X (x : G) := U x*CFC.sqrt ρ
  let Ω := mean μ (fun x => project (X x))
  have ha : State Ω := State.mean μ (fun x _ => project_unit st (uni x))
  obtain ⟨F,B,b,proj,supp,r,dist⟩ := compressed st rank U uni move
  have dp := Cluster.rank_low st rank
  obtain ⟨_,r1,r2⟩ := room_bounds dp J
  have ra : (Ω.rank:ℝ) ≤ room d J := by
    apply le_trans _ r2
    exact_mod_cast (average_rank μ X).trans few
  have rb : (B.rank:ℝ) ≤ room d J := by
    have h : B.rank ≤ F.rank := by simpa only [supp] using rank_mul_le_left F B
    exact ((Nat.cast_le.mpr h).trans r).trans r1
  have low := loss ha b dp size big ju ra rb dist
  have high := (Plateau.upper b proj supp r).trans (log_rank dp size)
  have mp : 1 ≤ m := by linarith only [big]
  have e : 1/m^50 ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ mp) |>.trans_eq (by norm_num)
  change entropy Ω ≤ _
  linarith only [low,high,e,mp]

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
