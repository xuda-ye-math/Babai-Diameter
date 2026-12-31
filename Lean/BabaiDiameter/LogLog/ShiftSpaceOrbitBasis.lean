import BabaiDiameter.LogLog.ShiftSpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Restrict to the power at which all characters have order dividing a chosen prime. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open Module Module.End

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E] {p n : ℕ}

theorem joint_basis [FiniteDimensional ℂ E] (Q : G →* End ℂ E)
    (comm : ∀ g k, Commute (Q g) (Q k)) (pos : 0 < p) (law : ∀ g, Q g ^ p = 1) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J ℂ E) (ψ : J → G →* ℂ),
      (∀ i t, Q t (b i) = ψ i t • b i) ∧ ∀ i t, ψ i t ^ p = 1 := by
  have ss (g : G) : (Q g).IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr pos.ne')).squarefree
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, law, sub_self]
  let S := {x : E | ∃ φ : G → ℂ, ∀ g, Q g x = φ g • x}
  have hs : ⊤ ≤ Submodule.span ℂ S := by
    rw [← iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      Q (fun g k _ => comm g k) (fun g => iSup_maxGenEigenspace_eq_top (Q g))]
    apply iSup_le
    intro φ x hx
    apply Submodule.subset_span
    refine ⟨φ, fun g => ?_⟩
    have hv : x ∈ (Q g).maxGenEigenspace (φ g) := (Submodule.mem_iInf _).mp hx g
    rw [(ss g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hv
    exact mem_eigenspace_iff.mp hv
  let b := Basis.ofSpan hs
  have spec (i) : ∃ φ : G → ℂ, ∀ g, Q g (b i) = φ g • b i :=
    Basis.ofSpan_subset hs (Set.mem_range_self i)
  choose φ he using spec
  have one (i) : φ i 1 = 1 := by
    apply smul_left_injective ℂ (b.ne_zero i)
    change φ i 1 • b i = (1 : ℂ) • b i
    rw [← he, map_one, one_apply_eq_self, one_smul]
  have mul (i) (s t : G) : φ i (s * t) = φ i s * φ i t := by
    apply smul_left_injective ℂ (b.ne_zero i)
    change φ i (s * t) • b i = (φ i s * φ i t) • b i
    rw [← he, map_mul, mul_apply_eq_comp, he, map_smul, he, mul_comm, mul_smul]
  refine ⟨_, FiniteDimensional.fintypeBasisIndex b, b, fun i => ⟨⟨φ i, one i⟩, mul i⟩, he, ?_⟩
  intro i t
  have eig : (Q t).HasEigenvector (φ i t) (b i) :=
    hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (he i t), b.ne_zero i⟩
  apply smul_left_injective ℂ (b.ne_zero i)
  change φ i t ^ p • b i = (1 : ℂ) • b i
  rw [← eig.pow_apply, law, one_apply_eq_self, one_smul]

theorem prime_characters [FiniteDimensional ℂ E] (R : G →* End ℂ E)
    (comm : ∀ g k, Commute (R g) (R k)) (nn : 1 < n) (law : ∀ g, R g ^ n = 1)
    (g : G) {z : ℂ} {x : E} (hz : IsPrimitiveRoot z n) (ne : x ≠ 0) (hx : R g x = z • x) :
    ∃ p d : ℕ, p.Prime ∧ p ≤ n ∧
      ∃ (J : Type) (_ : Fintype J) (b : Basis J ℂ E) (ψ : J → G →* ℂ) (j : J),
        (∀ i t, R (t ^ d) (b i) = ψ i t • b i) ∧ (∀ i t, ψ i t ^ p = 1) ∧ ψ j g ≠ 1 := by
  let p := n.minFac
  let d := n / p
  have hp : p.Prime := Nat.minFac_prime nn.ne'
  have pn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
  have dp : 0 < d := Nat.div_pos pn hp.pos
  have dn : d < n := Nat.div_lt_self (by omega) hp.one_lt
  have eq : d * p = n := Nat.div_mul_cancel (Nat.minFac_dvd _)
  let Q : G →* End ℂ E := {
    toFun := fun t => R t ^ d
    map_one' := by rw [map_one, one_pow]
    map_mul' := fun u v => by rw [map_mul, (comm u v).mul_pow] }
  have order (t) : Q t ^ p = 1 := by
    change (R t ^ d) ^ p = 1
    rw [← pow_mul, eq, law]
  obtain ⟨J, f, b, ψ, eig, tors⟩ :=
    joint_basis Q (fun u v => (comm u v).pow_pow d d) hp.pos order
  have hit : ∃ j, ψ j g ≠ 1 := by
    by_contra! trivial
    have id : Q g = 1 := b.ext fun i => by rw [eig, trivial, one_smul, one_apply_eq_self]
    have h : (R g).HasEigenvector z x :=
      hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr hx, ne⟩
    apply hz.pow_ne_one_of_pos_of_lt dp.ne' dn
    apply smul_left_injective ℂ ne
    change z ^ d • x = (1 : ℂ) • x
    rw [← h.pow_apply, one_smul]
    exact LinearMap.congr_fun id x
  obtain ⟨j, hit⟩ := hit
  exact ⟨p, d, hp, pn, J, f, b, ψ, j, fun i t => by rw [map_pow]; exact eig i t, tors, hit⟩

end BabaiDiameter.LogLog.Orbit
