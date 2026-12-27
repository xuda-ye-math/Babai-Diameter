import BabaiDiameter.Primitive.Orbit

/-! Summing the transitive bound over all orbits of a faithful soluble action. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Subgroup Real Layers
variable {G : Type*} [Group G] {H D : Subgroup G}

open MulAction
variable {Ω : Type*} [MulAction G Ω]
variable (G Ω)

theorem records_injective [FaithfulSMul G Ω] :
    Function.Injective (fun g : G => fun q : Quotient (orbitRel G Ω) =>
      (g : G ⧸ (stabilizer G q.out).normalCore)) := by
  intro a b eq
  apply inv_mul_eq_one.mp
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Ω)
  intro x
  let q : Quotient (orbitRel G Ω) := Quotient.mk _ x
  have h : x ∈ orbit G q.out := Quotient.exact (Quotient.out_eq' q).symm
  obtain ⟨g,hg⟩ := h
  have mem : a⁻¹*b ∈ (stabilizer G q.out).normalCore :=
    QuotientGroup.eq.mp (congrFun eq q)
  have fix := mem_stabilizer_iff.mp (mem g⁻¹)
  rw [inv_inv,mul_smul,mul_smul] at fix
  rw [one_smul,← hg]
  have k := congrArg (fun y : Ω => g • y) fix
  simpa only [smul_inv_smul] using k

variable [Finite G] [Finite Ω]
omit [Finite Ω] in
theorem orbit_sum [Fintype (Quotient (orbitRel G Ω))] :
    ∑ q : Quotient (orbitRel G Ω), (stabilizer G q.out).index = Nat.card Ω := by
  simp only [index_eq_card]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G Ω)).symm

theorem permutations [FaithfulSMul G Ω] [Group.IsSolvable G] [Nonempty Ω] :
    log (Nat.card G) ≤ 4*((Nat.card Ω : ℝ)-1) := by
  let Q := Quotient (orbitRel G Ω)
  let : Fintype Q := Fintype.ofFinite _
  let H (q : Q) := stabilizer G (Quotient.out q)
  have order := Nat.card_le_card_of_injective _ (records_injective G Ω)
  rw [Nat.card_pi] at order
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr order)
  rw [Nat.cast_prod,log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at le
  have t : ∑ q : Q, log (Nat.card (G ⧸ (H q).normalCore)) ≤
      ∑ q : Q, 4*(((H q).index:ℝ)-1) := by
    apply Finset.sum_le_sum
    intro q _
    rw [← index_eq_card]
    exact transitive _ _ rfl
  refine (le.trans t).trans ?_
  have n : ∑ q : Q, (H q).index = Nat.card Ω := orbit_sum G Ω
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Nat.cast_sum,n,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  have : Nonempty Q := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  have lo : 1 ≤ (Fintype.card Q:ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

end BabaiDiameter.Primitive
