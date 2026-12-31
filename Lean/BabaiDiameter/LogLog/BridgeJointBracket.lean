import BabaiDiameter.LogLog.BridgeJointError

/-! A commutator joins two sets of projection tests. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open Joint

namespace Joint
variable {G : Type} [Group G] {d : ℕ} (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d)

def bracket (a c : G) := (c*a)⁻¹*(a*c)

theorem bracket_ne {a c : G} (h : ¬ Commute a c) : bracket a c ≠ 1 :=
  fun eq => h (inv_mul_eq_one.mp eq).symm

theorem bracket_inv (a c : G) : (bracket a c)⁻¹ = bracket c a := by
  rw [bracket,bracket,mul_inv_rev,inv_inv]

theorem bracket_as_conj (a c : G) : bracket a c = a⁻¹*(c⁻¹*a*(c⁻¹)⁻¹) := by
  unfold bracket
  group

theorem move_inv (g : G) : ‖U g⁻¹ v-v‖ = ‖U g v-v‖ := by
  have e := Contract.δ_diff U v g 1
  rw [mul_one,show Contract.δ U v 1 = v-v by rw [Contract.δ,map_one]; rfl] at e
  change _ = ‖v-v-Contract.δ U v g‖ at e
  rw [sub_self,zero_sub,norm_neg] at e
  exact e

theorem norm_conj (g a : G) :
    ‖U (g*a*g⁻¹) v-v‖ ≤ ‖U a v-v‖ + 2*‖U g v-v‖ := by
  have e := Contract.twist_size U v a g⁻¹
  rw [inv_inv] at e
  rw [← move_inv U v g]
  exact e

theorem norm_bracket (a c : G) :
    ‖U (bracket a c) v-v‖ ≤ 2*‖U a v-v‖+2*‖U c v-v‖ := by
  rw [bracket]
  change ‖Contract.δ U v ((c*a)⁻¹*(a*c))‖ ≤ _
  rw [Contract.δ_diff]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (Contract.δ_mul_le U v a c) (Contract.δ_mul_le U v c a)).trans
  unfold Contract.δ
  exact le_of_eq (by ring)

end Joint

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

theorem err_initial_conj (b : ℕ) (hi : b < 2*N.m) (g y : G)
    (short : ‖U g v-v‖ ≤ N.R) :
    p.err b (g*y*g⁻¹) ≤ p.err b y+2*(√f/N.R^250) :=
  p.err_conj 0 b (Nat.zero_le b) hi g y (by rwa [p.start])

theorem err_bracket (b : ℕ) (hi : b < 2*N.m) (a c : G)
    (short : ‖U c v-v‖ ≤ N.R) :
    p.err b (bracket a c) ≤ 2*p.err b a + 2*(√f/N.R^250) := by
  rw [bracket_as_conj]
  apply (p.err_mul _ _ _).trans
  rw [p.err_inv]
  have k := p.err_initial_conj b hi c⁻¹ a (by rwa [move_inv])
  linarith only [k]

theorem err_bracket_right (b : ℕ) (hi : b < 2*N.m) (a c : G)
    (short : ‖U a v-v‖ ≤ N.R) :
    p.err b (bracket a c) ≤ 2*p.err b c + 2*(√f/N.R^250) := by
  rw [← p.err_inv,bracket_inv]
  exact p.err_bracket b hi c a short

end BabaiDiameter.LogLog.Bridge.Road
