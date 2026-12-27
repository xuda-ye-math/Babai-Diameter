import BabaiDiameter.Records.Counting

/-! A failure of the coordinate records gives a short base element on the unrecorded factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

variable [Finite ι] [∀ i, Finite (T i)]

def Detect (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (t : ℝ) (D : Set ι) : Prop :=
  ∀ w ∈ (base V q).sets t, (∀ i ∈ D, w i = 1) → w = 1

theorem known {D : Set ι} {b : ℝ} (sn : 0 ≤ s) (rn : 0 ≤ r) (le : 2*(s+s)+2*r ≤ b)
    (gen : closure ((base V q).sets r : Set (∀ i, T i)) = ⊤)
    (h : Detect V q b D) (sub : S ⊆ V.sets s) (hx : x ∈ S) (hy : y ∈ S)
    (same : ∀ i ∈ D, Equal q i x y) : x⁻¹*y ∈ q.ker := by
  have e : (q (x⁻¹*y)).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro w hw
    have c := bracket (V.diff sn sn (sub hx) (sub hy)) hw (add_nonneg sn sn) rn
    apply mul_inv_eq_one.mp
    apply h _ ((base V q).mono le c)
    intro i hi
    rw [Pi.mul_apply,Pi.inv_apply,same i hi w,mul_inv_cancel]
  exact MonoidHom.mem_ker.mpr (MulEquiv.ext fun v => DFunLike.congr_fun e v)

end BabaiDiameter.Records
