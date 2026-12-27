import BabaiDiameter.Balance.Words
import BabaiDiameter.Balance.Overlap

/-! A bounded list of conjugates with approximately invariant Gram sum. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix Finset
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {n : ℕ} {s t ε : ℝ} {M : G → Matrix I I ℂ} {Ω : Finset G}

structure Sample (V : BallSystem G) (M : G → Matrix I I ℂ) (ε t : ℝ) (w : G)
    (g : Fin n → G) (U : Fin n → Matrix I I ℂ) (L : Fin n → Matrix I I ℂ) : Prop where
  short : ∀ i, g i ∈ V.sets (4*n^2*t)
  unit : ∀ i, U i ∈ unitaryGroup I ℂ
  error : ∀ i, (M (g i) - U i).opNorm ≤ 4*n^2*ε
  eq : ∀ i, L i = rot (U i) (M w-1)
  normal : ∀ i, Normal (L i)
  norm : ∀ i, (L i).frobeniusNorm = (M w-1).frobeniusNorm
  op : ∀ i, (L i).opNorm ≤ 2
  invariant : Balanced (M '' (V.sets t : Set G)) (gram L) (n*(M w-1).frobeniusNorm/10^50)

theorem sample (V : BallSystem G) (h : LocalModel Ω ε M)
    (large : (10:ℝ)^104 ≤ n) {w : G} (hw : w ∈ Ω) (sp : 0 < (M w-1).frobeniusNorm)
    (tp : 0 ≤ t) (dom : V.sets (4*n^2*t) ⊆ Ω) :
    ∃ (g : Fin n → G) (U L : Fin n → Matrix I I ℂ), Sample V M ε t w g U L := by
  let D := M w-1
  have u := h.unitary _ hw
  have op : D.opNorm ≤ 2 := deviation_op u
  have le : (D * Dᴴ).frobeniusNorm ≤ 2*D.frobeniusNorm := by
    apply (frobeniusNorm_mul_le_opNorm_mul _ _).trans
    rw [frobeniusNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right op (frobeniusNorm_nonneg _)
  obtain ⟨g,U,hu,bal⟩ := model V h large sp tp dom _ le
  have unit := fun i => (hu i).2.1
  refine ⟨g,U,fun i => rot (U i) D,fun i => (hu i).1,unit,fun i => (hu i).2.2,
    fun _ => rfl,fun i => rotate_normal (unit i) (deviation u),
    fun i => rotated (unit i) _,fun i => (rot_op (unit i) _).trans op,?_⟩
  have eq : gram (fun i => rot (U i) D) = ∑ i, rot (U i) (D*Dᴴ) :=
    sum_congr rfl fun i _ => rotate_square (unit i) D
  rw [eq]
  exact bal

end BabaiDiameter.Balance
