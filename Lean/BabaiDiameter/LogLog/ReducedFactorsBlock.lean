import BabaiDiameter.Reduction.Nonalternating
import BabaiDiameter.Sections.Perfect

/-! Replace an alternating group by disjoint copies of the alternating group on five letters. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ReducedFactors

abbrev Five := alternatingGroup (Fin 5)

theorem order_five : Nat.card Five = 60 := by
  have t := alternating_order (n := 5) le_rfl (MulEquiv.refl Five)
  rw [show Nat.factorial 5 = 120 by decide] at t
  omega

theorem simple_five : IsSimpleGroup Five :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])

theorem noncomm_five : ¬ IsMulCommutative Five := by
  intro _
  have t := Group.is_simple_iff_prime_card.mp simple_five
  rw [order_five] at t
  exact (by decide : ¬ Nat.Prime 60) t

/-- The perfect product acts faithfully on its disjoint blocks, fixing all unused letters. -/
theorem five_blocks (n : ℕ) :
    ∃ e : (Fin (n / 5) → Five) →* alternatingGroup (Fin n), Function.Injective e := by
  let I := Fin (n / 5)
  let B := fun _ : I => Fin 5
  have c : Fintype.card (Σ i, B i) ≤ Fintype.card (Fin n) := by
    simp only [B, I, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le c
  let p := MonoidHom.piMap (fun _ : I => Five.subtype)
  have pinj : Function.Injective p := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  let a := (Equiv.Perm.viaEmbeddingHom j).comp ((Equiv.Perm.sigmaCongrRightHom B).comp p)
  have inj : Function.Injective a := (Equiv.Perm.viaEmbeddingHom_injective j).comp
    (Equiv.Perm.sigmaCongrRightHom_injective.comp pinj)
  have : IsSimpleGroup Five := simple_five
  have := Sections.product_perfect (T := fun _ : I => Five) (fun _ => noncomm_five)
  let s := Equiv.Perm.sign.comp a
  have := Group.IsPerfect.range s
  have : Subsingleton s.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  have even (x : I → Five) : a x ∈ alternatingGroup (Fin n) :=
    congrArg s.range.subtype (Subsingleton.elim (s.rangeRestrict x) 1)
  exact ⟨a.codRestrict _ even, fun _ _ h => inj (congrArg Subtype.val h)⟩

/-- A factor is retained once, or replaced by a positive number of copies of `Five`. -/
structure Block (T : Type) [Group T] where
  count : ℕ
  pos : 0 < count
  V : Type
  [grp : Group V]
  [fin : Finite V]
  [simple : IsSimpleGroup V]
  noncomm : ¬ IsMulCommutative V
  small : ¬ IsAlternatingCopy V ∨ Nat.card V ≤ 60
  emb : (Fin count → V) →* T
  inj : Function.Injective emb
  retain : ¬ IsAlternatingCopy T → count = 1 ∧ Nonempty (T ≃* V)
  bound : ∀ n : ℕ, 5 ≤ n → Nonempty (T ≃* alternatingGroup (Fin n)) → n ≤ 10 * count

theorem block_exists {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    (na : ¬ IsMulCommutative T) : Nonempty (Block T) := by
  by_cases alt : IsAlternatingCopy T
  · obtain ⟨n, hn, ⟨e⟩⟩ := alt
    obtain ⟨a, inj⟩ := five_blocks n
    have : IsSimpleGroup Five := simple_five
    refine ⟨⟨n / 5, by omega, Five, noncomm_five,
      Or.inr order_five.le, e.symm.toMonoidHom.comp a, e.symm.injective.comp inj,
      fun h => (h ⟨n, hn, ⟨e⟩⟩).elim, ?_⟩⟩
    rintro m hm ⟨f⟩
    have eq := (Nat.factorial_inj (show 1 < m by omega)).mp
      ((alternating_order hm f).symm.trans (alternating_order hn e))
    omega
  · refine ⟨⟨1, by decide, T, na, Or.inl alt,
      Pi.evalMonoidHom (fun _ : Fin 1 => T) 0, ?_, fun _ => ⟨rfl, ⟨MulEquiv.refl _⟩⟩,
      fun n hn e => (alt ⟨n, hn, e⟩).elim⟩⟩
    intro x y h
    funext i
    rw [Subsingleton.elim i 0]
    exact h

end BabaiDiameter.LogLog.ReducedFactors
