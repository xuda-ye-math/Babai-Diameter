import BabaiDiameter.Layers.Sparse

/-! Small generating sets bound the order of the automorphism group. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

variable (G) [Finite G]

theorem card_log : 0 ≤ log (Nat.card G) :=
  log_nonneg (by exact_mod_cast (Nat.card_pos (α:=G)))

theorem generators : ∃ A : Finset G, Subgroup.closure (A : Set G) = ⊤ ∧
    (A.card:ℝ) ≤ 2*log (Nat.card G) := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨A,_,small,cover⟩ := sparse_cover (G:=G) le_rfl Finset.univ
  refine ⟨A,closure_of_cover (mul_nonneg (by norm_num) (card_log G)) cover ?_,small⟩
  rw [Finset.coe_univ,Subgroup.closure_univ]

theorem automorphisms : log (Nat.card (MulAut G)) ≤ 2 * log (Nat.card G)^2 := by
  obtain ⟨A,gen,small⟩ := generators G
  let f := fun σ : MulAut G => fun x : A => σ x
  have inj : Function.Injective f := by
    intro σ τ eq
    have e : σ.toMonoidHom = τ.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense gen (fun x hx => congrFun eq ⟨x,hx⟩)
    exact MulEquiv.ext (fun x => DFunLike.congr_fun e x)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=A),Fintype.card_coe] at h
  have k := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at k
  linarith only [k,mul_le_mul_of_nonneg_right small (card_log G)]


end BabaiDiameter.Layers
