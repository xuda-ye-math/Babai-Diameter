import BabaiDiameter.Squeeze.Blocks
import BabaiDiameter.Squeeze.Packing
import BabaiDiameter.Squeeze.Tail
import BabaiDiameter.Motion.Speed
import BabaiDiameter.Balance.Sample

/-! Either the initial movement is large, or there is a slow difference. -/
set_option autoImplicit false
namespace BabaiDiameter.Squeeze
open Matrix Real Balance Motion
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {S Ω : Finset G} {M : G → Matrix I I ℂ} {ε t : ℝ} {n : ℕ}
  {V : BallSystem G} {w : G} {g : Fin n → G} {U L : Fin n → Matrix I I ℂ}
  (h : LocalModel Ω ε M)
include h

theorem slow_diff (B : Matrix I I ℂ) {x y : G} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hd : x⁻¹*y ∈ Ω) :
    speed B (M (x⁻¹*y)) 1 ≤ ε*B.frobeniusNorm + (M x*B-M y*B).frobeniusNorm := by
  apply (speed_op B _ ((M x)ᴴ * M y) _).trans
  have le := h.diff_approx hx hy hd
  rw [opNorm_sub_comm] at le
  refine add_le_add (mul_le_mul_of_nonneg_right le (frobeniusNorm_nonneg _)) ?_
  rw [speed,one_smul,← HS.isometry (h.unitary _ hx),Matrix.mul_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,show M x*(M x)ᴴ = 1 from (h.unitary _ hx).2,
    Matrix.one_mul,frobeniusNorm_sub_comm]

set_option maxRecDepth 4096 in
theorem slow_letter (a : Sample V M ε t w g U L)
    (np : (0:ℝ) < n) (fine : ε ≤ 1/10^51) (ne : 0 < S.card)
    (dom : V.sets t ⊆ Ω) (sub : S ⊆ V.sets t)
    (diff : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ V.sets t)
    (small : 10^210*(M w-1).frobeniusNorm^4 < log S.card) :
    ∃ y ∈ V.sets t, y ≠ 1 ∧
      speed (gram L) (M y) 1 ≤ 100*(n*(M w-1).frobeniusNorm/10^50) := by
  have sp := frobeniusNorm_nonneg (M w-1)
  obtain ⟨P,p,rank,tail⟩ := cut L a.norm np sp
  have hy (x : G) (hx : x ∈ S) := dom (sub hx)
  obtain ⟨x,hx,y,hy',nx,bd⟩ := collision p (fun x hx => h.norm_le (hy x hx)) ne rank small
  have hd := diff x hx y hy'
  refine ⟨x⁻¹*y,hd,mt inv_mul_eq_one.mp nx,?_⟩
  have le := compare p (h.unitary _ (hy x hx)) (h.unitary _ (hy y hy')) tail
    (a.invariant _ ⟨x,sub hx,rfl⟩) (a.invariant _ ⟨y,sub hy',rfl⟩) bd
  apply (slow_diff h (gram L) (hy x hx) (hy y hy') (dom hd)).trans
  have be := mul_le_mul_of_nonneg_right fine (frobeniusNorm_nonneg (gram L))
  have bound := gram_bound L a.norm a.op
  linarith only [bound,le,be,show 0 ≤ (n:ℝ)*(M w-1).frobeniusNorm by positivity]

end BabaiDiameter.Squeeze
