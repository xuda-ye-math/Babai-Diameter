import CFSG.LieType.Chevalley.GraphFixedOrbitParameters

/-! An orbit of full diagram length has the entire extension field as its parameter space. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem iterate (σ : K →+* K) (h : ∀ c, σ c = c^q) (x : K) (n : ℕ) :
    (σ^n) x = x^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',RingHom.coe_mul,Function.comp_apply,ih,h,← pow_mul,pow_succ]

theorem full_field [Finite K] (t : TwistTag) (a : Fin t.foldedTag.rank)
    (size : (t.orbit a).card = t.order) (c : Nat.card K = q^t.order)
    (σ : K →+* K) (h : ∀ x, σ x = x^q) :
    Nat.card (orbitField t K σ a) = Nat.card K := by
  let : Fintype K := Fintype.ofFinite _
  have eq : orbitField t K σ a = ⊤ := by
    apply top_unique
    intro x _
    rw [mem_orbitField,size,iterate σ h,← c,Nat.card_eq_fintype_card,FiniteField.pow_card]
  rw [eq]
  exact Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv

end BabaiDiameter.Exceptional
