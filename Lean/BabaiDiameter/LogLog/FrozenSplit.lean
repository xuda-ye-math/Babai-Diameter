import BabaiDiameter.LogLog.FrozenPairBall

/-! Split each class by recording the images of the marked points,
relative to a representative of that class. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

def diff {G C : Type} [Group G] (T : Finset G) (c : G → C) : Set G :=
  {x | ∃ a ∈ T, ∃ b ∈ T, c a = c b ∧ a⁻¹*b = x}

theorem relative_labels {G C : Type} [Group G] {H : Subgroup G} {D : Finset H}
    {T : Finset G} {c : G → C} (eq : H.subtype '' (D : Set H) = diff T c) :
    ∃ d : G → H, (∀ x ∈ T, d x ∈ D) ∧
      ∀ a ∈ T, ∀ b ∈ T, c a = c b → (d a).val⁻¹ * (d b).val = a⁻¹*b := by
  have exists_rep (k : C) : ∃ r : G, (∃ x ∈ T, c x = k) → r ∈ T ∧ c r = k := by
    by_cases h : ∃ x ∈ T, c x = k
    · obtain ⟨x,hx,e⟩ := h
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose rep good using exists_rep
  have transport (x : G) : ∃ d : H, x ∈ T → d ∈ D ∧ d.val = (rep (c x))⁻¹*x := by
    by_cases hx : x ∈ T
    · obtain ⟨hr,er⟩ := good (c x) ⟨x,hx,rfl⟩
      have mem : (rep (c x))⁻¹*x ∈ H.subtype '' (D : Set H) := by
        rw [eq]
        exact ⟨rep (c x),hr,x,hx,er,rfl⟩
      obtain ⟨d,hd,e⟩ := mem
      exact ⟨d,fun _ => ⟨hd,e⟩⟩
    · exact ⟨1,fun e => (hx e).elim⟩
  choose d hd using transport
  refine ⟨d,fun x hx => (hd x hx).1,?_⟩
  intro a ha b hb ec
  rw [(hd a ha).2,(hd b hb).2,ec,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem split_classes {G F I : Type} [Group G] [Finite G] [Group F] [Finite F] [Fintype I] [Nonempty I]
    (V : BallSystem G) (H : Subgroup G) (D : Finset H) (short : ∀ x ∈ D, x.val ∈ V.sets 2)
    (α : H →* F) (π : H → Equiv.Perm I) (Z : ℕ) (large : 10^10 ≤ Z)
    (mul : ∀ x y : H, InWindow V Z x → InWindow V Z y → InWindow V Z (x*y) →
      π (x*y) = π x * π y)
    (central : ∀ x : H, InWindow V Z x → α x = 1 → π x = 1)
    {C : Type} (T : Finset G) (c : G → C) (eq : H.subtype '' (D : Set H) = diff T c)
    (P : Finset I) :
    ∃ v : G → (↥P → I), diff T (fun g => (c g,v g)) ⊆
      H.subtype '' {x : H | x ∈ D ∧ ∀ i ∈ P, π x i = i} := by
  have A : Compatible V Z α π := ⟨mul,central⟩
  have win {x : H} (hx : x ∈ D) : InWindow V Z x := V.mono (scale_bounds large).1 (short x hx)
  obtain ⟨d,mem,rel⟩ := relative_labels eq
  let v (g : G) (i : ↥P) := π (d g) i.val
  refine ⟨v,?_⟩
  rintro _ ⟨a,ha,b,hb,e,rfl⟩
  have ec : c a = c b := congrArg Prod.fst e
  have ev : v a = v b := congrArg Prod.snd e
  have hx : a⁻¹*b ∈ H.subtype '' (D : Set H) := by
    rw [eq]
    exact ⟨a,ha,b,hb,ec,rfl⟩
  obtain ⟨x,dx,ex⟩ := hx
  have xx : x = (d a)⁻¹ * d b := Subtype.ext (ex.trans (rel a ha b hb ec).symm)
  have wa := win (mem a ha)
  have wb := win (mem b hb)
  have wx : InWindow V Z ((d a)⁻¹ * d b) := xx ▸ win dx
  have q : π x = (π (d a))⁻¹ * π (d b) := by
    rw [xx,A.mul _ _ (show InWindow V Z (d a)⁻¹ from V.inv wa) wb wx,A.inv wa]
  refine ⟨x,⟨dx,?_⟩,ex⟩
  intro i hi
  rw [q,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]
  exact (congrFun ev ⟨i,hi⟩).symm

end BabaiDiameter.LogLog.Frozen
