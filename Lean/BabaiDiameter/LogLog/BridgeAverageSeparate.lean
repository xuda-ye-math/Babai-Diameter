import BabaiDiameter.LogLog.BridgeUnitary
import BabaiDiameter.LogLog.QuantumBlocksMain

/-! Separate compact convex sets of expectation vectors from an upper orthant. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

namespace Averaging

variable {Y : Type} [Fintype Y]

theorem coefficients (f : (Y → ℝ) →L[ℝ] ℝ) (z : Y → ℝ) :
    f z = ∑ i, f (Pi.single i 1) * z i := by
  conv_lhs => rw [←Finset.univ_sum_single z,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (z i) = z i • (Pi.single i (1:ℝ)) by
    rw [←Pi.single_smul',smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]

theorem separate {C : Set (Y → ℝ)} (ne : C.Nonempty) (cv : Convex ℝ C)
    (comp : IsCompact C) {θ : ℝ} (fail : ∀ z ∈ C, ¬∀ i, θ ≤ z i) :
    ∃ μ : Law Y, ∀ z ∈ C, μ.ex z < θ := by
  let t := fun _ : Y => θ
  have dis : Disjoint C (Set.Ici t) := Set.disjoint_left.mpr fun z h h' => fail z h h'
  obtain ⟨f,u,v,le,lt,gt⟩ :=
    geometric_hahn_banach_compact_closed cv comp (convex_Ici t) isClosed_Ici dis
  have top := gt t Set.self_mem_Ici
  let w := fun i : Y => f (Pi.single i 1)
  have nn (i : Y) : 0 ≤ w i := by
    by_contra! h
    let c := (f t-v)/(-w i)
    have cp : 0 ≤ c := div_nonneg (sub_nonneg.mpr top.le) (neg_nonneg.mpr h.le)
    have step : t+c • Pi.single i (1:ℝ) ∈ Set.Ici t :=
      Set.mem_Ici.mpr <| le_add_of_nonneg_right (smul_nonneg cp (Pi.single_nonneg.mpr zero_le_one))
    have j := gt _ step
    rw [map_add,map_smul,smul_eq_mul] at j
    have eq : c*(-w i)=f t-v := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    change v < f t + c*w i at j
    linarith only [eq,j]
  have pos : 0 < ∑ i, w i := by
    by_contra! h
    have zw (i) : w i = 0 :=
      le_antisymm ((Finset.single_le_sum (f:=w) (fun j _ => nn j)
        (Finset.mem_univ i)).trans h) (nn i)
    obtain ⟨z,hz⟩ := ne
    have e (x) : f x = 0 := by
      rw [coefficients]
      change ∑ i, w i*x i = 0
      simp only [zw,zero_mul,Finset.sum_const_zero]
    exact (le _ hz).not_ge (by linarith only [top,lt,e t,e z])
  let p := fun i => w i/(∑ j, w j)
  have pm : ∑ i, p i = 1 := by unfold p; rw [←Finset.sum_div,div_self pos.ne']
  refine ⟨Law.ofMass p (fun i => div_nonneg (nn i) pos.le) pm,?_⟩
  intro z hz
  rw [Law.ex_ofMass]
  have b := ((le z hz).trans lt).trans top
  rw [coefficients,coefficients f t] at b
  change ∑ i, w i*z i < ∑ i, w i*θ at b
  rw [←Finset.sum_mul] at b
  simp only [p,div_mul_eq_mul_div,←Finset.sum_div]
  exact (div_lt_iff₀' pos).mpr b

end Averaging

end BabaiDiameter.LogLog.Bridge
