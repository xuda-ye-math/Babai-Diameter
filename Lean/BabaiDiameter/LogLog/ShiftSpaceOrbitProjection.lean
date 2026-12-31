import BabaiDiameter.LogLog.ShiftSpaceOrbitSample
import BabaiDiameter.LogLog.ShiftSpaceOrbitBasis

/-! A common nonzero difference obtained from a product of geometric sums. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open Finset Module Module.End

variable {G E J : Type} [Group G] [AddCommGroup E] [Module ℂ E] [Fintype J] {p l d : ℕ}

theorem common_operator (hp : p.Prime) (big : Fintype.card J < p ^ l)
    (R : G →* End ℂ E) (b : Basis J ℂ E) (ψ : J → G →* ℂ)
    (eig : ∀ i t, R (t ^ d) (b i) = ψ i t • b i) (law : ∀ i t, ψ i t ^ p = 1)
    (j : J) (g : G) (hit : ψ j g ≠ 1) :
    ∃ (c : List G) (A : End ℂ E), c.length = p ^ l ∧ A ≠ 0 ∧
      ∀ u, ψ j u = ψ j g → (c.map R).sum * (R (u ^ d) - 1) = A := by
  classical
  obtain ⟨w, fixed, detects⟩ := sample hp big ψ law (ψ j)
  let y (a : Fin l → Fin p) := word w (fun k => (a k).val) ^ d
  let c := (univ : Finset (Fin l → Fin p)).toList.map y
  let C := (c.map R).sum
  have count : c.length = p ^ l := by
    unfold c
    rw [List.length_map, length_toList, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have sum : C = ∑ a : Fin l → Fin p, R (y a) := by
    unfold C c
    rw [List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
    rfl
  have val (i : J) : C (b i) =
      (∏ k, ∑ a : Fin p, ψ i (w k) ^ a.val) • b i := by
    rw [sum, LinearMap.sum_apply, Fintype.prod_sum, sum_smul]
    apply sum_congr rfl
    intro a _
    unfold y
    rw [eig, map_word]
  have keep : C (b j) ≠ 0 := by
    rw [val]
    apply smul_ne_zero _ (b.ne_zero j)
    simp only [fixed, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      prod_const]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have kill (i : J) (active : ∃ v, ψ j v = 1 ∧ ψ i v ≠ 1) : C (b i) = 0 := by
    obtain ⟨k, hk⟩ := detects i active
    have z : (∑ a : Fin p, ψ i (w k) ^ a.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun a => ψ i (w k) ^ a)]
      exact (primitive hp (law i _) hk).geom_sum_eq_zero hp.one_lt
    rw [val, prod_eq_zero (mem_univ k) z, zero_smul]
  have act (i : J) (u : G) :
      (C * (R (u ^ d) - 1)) (b i) = (ψ i u - 1) • C (b i) := by
    rw [mul_apply_eq_comp, LinearMap.sub_apply, eig, one_apply_eq_self, map_sub, map_smul,
      sub_smul, one_smul]
  refine ⟨c, C * (R (g ^ d) - 1), count, ?_, ?_⟩
  · intro z
    have t := act j g
    rw [z, LinearMap.zero_apply] at t
    exact smul_ne_zero (sub_ne_zero.mpr hit) keep t.symm
  intro u same
  apply b.ext
  intro i
  change (C * (R (u ^ d) - 1)) (b i) = _
  rw [act, act]
  by_cases eq : ψ i u = ψ i g
  · rw [eq]
  have active : ∃ v, ψ j v = 1 ∧ ψ i v ≠ 1 := by
    refine ⟨u⁻¹ * g, by rw [map_mul, ← same, ← map_mul, inv_mul_cancel, map_one], ?_⟩
    intro h
    apply eq
    calc
      ψ i u = ψ i u * ψ i (u⁻¹ * g) := by rw [h, mul_one]
      _ = ψ i g := by rw [← map_mul, mul_inv_cancel_left]
  rw [kill i active, smul_zero, smul_zero]

end BabaiDiameter.LogLog.Orbit
