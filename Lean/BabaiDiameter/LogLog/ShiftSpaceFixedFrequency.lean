import BabaiDiameter.LogLog.ShiftSpaceFixedBridge
import BabaiDiameter.LogLog.ShiftSpaceOrbit

/-! A nontrivial frequency would yield a nonzero short common difference. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed.Peak
open Finset ShiftSpace
open scoped Classical

variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}
  {C : Model d k} (h : Peak C)

theorem trivial_frequency [Fintype I] {Ω : Type} [Fintype Ω]
    (hi : Fintype.card I ≤ 4 * d.Z)
    (B : Ω → Type) [∀ i, CommGroup (B i)] [∀ i, Finite (B i)]
    (β : ∀ i, FreeGroup I →* B i) (onto : ∀ i, Function.Surjective (β i))
    (ble : ∀ i, Nat.card (B i) ^ 100 ≤ d.Z) (μ : Ω → ℝ) (nonneg : ∀ i, 0 ≤ μ i)
    (mass : ∀ i, ∑ j ∈ univ.filter
      (fun j => ¬ Function.Surjective (fun u : FreeGroup I => (β i u, β j u))), μ j ≤ 1 / 32)
    (total : 1 ≤ ∑ i, μ i)
    (diff : ∀ x, ∀ bad : Finset Ω, (∑ i ∈ bad, μ i) ≤ 1 / 32 →
      (∀ i, i ∉ bad → ∃ (u : FreeGroup I) (y : M), len u ≤ d.Z ^ 3 ∧ β i u = 1 ∧
        d.short y ≤ (d.Z : ℝ) ^ 280 ∧ d.a u y - y = x) → x = 0) :
    h.n = 1 := by
  by_contra ne
  have gt : 1 < h.n := lt_of_le_of_ne h.pos (Ne.symm ne)
  obtain ⟨A, bad, nz, cheap, good⟩ :=
    orbit_words d.largeZ hi gt h.slow B β onto ble μ nonneg mass h.dim_R h.R
      h.comm_R h.law_R h.peak_R
  have outside : ∃ i, i ∉ bad := by
    by_contra! inside
    rw [eq_univ_of_forall inside] at cheap
    linarith
  obtain ⟨i, hi'⟩ := outside
  obtain ⟨u, c, _, _, cost, support, eq⟩ := good i hi'
  obtain ⟨read, bound⟩ := h.delta_read c u support
  obtain ⟨x, hit⟩ := read.nonzero bound (delta_small c cost) (h.matrix_ne nz eq)
  apply hit
  apply diff _ bad cheap
  intro j hj
  obtain ⟨w, l, hw, beta, card, lengths, same⟩ := good j hj
  refine ⟨w, h.lift l x.val, hw, beta, h.lift_short x l w card lengths, ?_⟩
  have agree := (h.delta_read l w lengths).1.eq read (h.matrix_eq same eq)
  exact DFunLike.congr_fun agree x.val

theorem fixed (one : h.n = 1) (x : M) (u : FreeGroup I) : d.a u (h.F x) = h.F x := by
  have letter (v : I × Bool) : d.a (FreeGroup.mk [v]) (h.F x) = h.F x := by
    have l : len (FreeGroup.mk [v]) ≤ d.Z ^ 5 :=
      (len_mk [v]).trans (Nat.one_le_pow _ _ d.zp)
    have law := h.law (FreeGroup.mk [v])
    rw [one, pow_one] at law
    exact DFunLike.congr_fun ((h.translate l).1.eq h.read law) x
  have aux (l : List (I × Bool)) : d.a (FreeGroup.mk l) (h.F x) = h.F x := by
    induction l with
    | nil => exact d.one _
    | cons v l ih =>
      change d.a (FreeGroup.mk [v] * FreeGroup.mk l) (h.F x) = h.F x
      rw [d.act, letter, ih]
  simpa only [FreeGroup.mk_toWord] using aux u.toWord

theorem witness (one : h.n = 1) :
    ∃ z : M, z ≠ 0 ∧ d.short z ≤ (d.Z : ℝ) ^ 276 ∧ (∀ u, d.a u z = z) ∧
      ∀ χ ∈ d.P, ‖χ z‖ ≤ d.ρ := by
  obtain ⟨x, hit⟩ := h.read.nonzero h.bound (d.peak_small.trans (by norm_num)) h.nz
  exact ⟨h.F x.val, hit, h.mark x, h.fixed one x.val,
    fun χ hχ => h.read.norm (h.tight one) d.toInput.tiny x ⟨χ, hχ⟩⟩

end BabaiDiameter.LogLog.Fixed.Peak
