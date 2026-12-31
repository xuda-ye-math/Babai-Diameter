import BabaiDiameter.LogLog.ShiftSpaceBlocksOrbit
import BabaiDiameter.LogLog.ShiftSpaceBlocksPeriod
import BabaiDiameter.LogLog.ShiftSpaceBlocksAccumulate

/-! A short monic relation for conjugation, read from the local block action. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Polynomial BlockShift

theorem short_relation {G I J M : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [AddCommGroup M] {V : BallSystem G} {Z : ℕ}
    (large : 10 ^ 10 ≤ Z) {A : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
    {L : Subgroup G} (h : Blocks.Action V ((Z : ℝ) ^ 300) Z L A e π)
    (R : ℕ) (lo : 100 ≤ R) (dim : Fintype.card I ≤ R) (small : R ^ 4000 ≤ Z)
    (ι : M → G) (zero : ι 0 = 1) (add : ∀ x y, ι (x + y) = ι x * ι y)
    (inj : Function.Injective ι) (x : G) (sx : x ∈ V.sets (2 * (Z : ℝ) ^ 21))
    (a : ℕ → M → M) (act : ∀ n y, ι (a n y) = (x ^ n)⁻¹ * ι y * x ^ n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ R ^ 4 ∧ (∀ j, |f.coeff j| ≤ 1) ∧
      ∀ y : M, ι y ∈ L → ι y ∈ V.sets ((Z : ℝ) ^ 277) →
        ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j • a j y = 0 := by
  obtain ⟨f, monic, deg, coeff, div⟩ := short_multiple lo
  refine ⟨f, monic, deg.le, coeff, ?_⟩
  intro y ly sy
  have t := h.toChart
  have hx := short_input large sx
  have hy := short_value large (by decide) sy
  obtain ⟨w, near⟩ := cellwise (h.scalar (ι y) ly (t.mono hy (by decide)))
  have few : Fintype.card J ≤ R := (Fintype.card_le_of_surjective e h.onto).trans dim
  have le : R ^ 4 ≤ Z :=
    (pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 4 ≤ 4000)).trans small
  have short : ((f.natDegree + 1 : ℕ) : ℝ) ≤ (Z : ℝ) := by
    exact_mod_cast (show f.natDegree + 1 ≤ Z by omega)
  apply detect (e := e) t zero add inj (fun j => f.coeff j • a j y)
    (fun j => f.coeff j • (w ∘ ((π x) ^ j : Equiv.Perm J))) short _ (cancellation (π x) w few div)
  intro j hj
  obtain ⟨len, close⟩ := power_transport h hx hy near
    ((Nat.cast_le.mpr hj.le).trans short)
  rw [← act] at len close
  exact signed t zero add len close (coeff j)

end BabaiDiameter.LogLog
