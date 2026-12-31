import BabaiDiameter.LogLog.LocalDepthTower
import BabaiDiameter.LogLog.LocalDepthNilpotent
import BabaiDiameter.LogLog.PrimePowers

/-! A nilpotent section of a finite linear group is handled one prime at
a time. Only the logarithm of the dimension enters the exponent bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.LocalDepth
open Subgroup
open scoped commutatorElement

variable {H V G K : Type*} [Group H] [Finite H] [Group G] [Group V]
  [Finite V] [Field K] {p n Z : ℕ} [hp : Fact p.Prime]

theorem section_commute (ρ : H →* Matrix (Fin n) (Fin n) K) (inj : Function.Injective ρ)
    (f : H →* G) (onto : Function.Surjective f) (dim : n ≤ 2^Z)
    (i : V →* G) (faith : Function.Injective i) (pg : IsPGroup p V)
    (x y : V) : Commute (x ^ (p ^ Z)) (y ^ (p ^ Z)) := by
  let P : Subgroup (H × V) :=
    { carrier := {z | f z.1 = i z.2}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change f x.1 = i x.2 at hx
        change f y.1 = i y.2 at hy
        rw [Set.mem_ofPred_eq,Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,hx,hy]
      inv_mem' := by
        intro x hx
        change f x.1 = i x.2 at hx
        rw [Set.mem_ofPred_eq,Prod.fst_inv,Prod.snd_inv,map_inv,map_inv,hx] }
  let a := (MonoidHom.fst H V).comp P.subtype
  let b := (MonoidHom.snd H V).comp P.subtype
  have ai : Function.Injective a := by
    intro u v h
    refine Subtype.ext (Prod.ext h (faith ?_))
    exact (show f u.val.1 = i u.val.2 from u.property).symm.trans
      ((congrArg f h).trans v.property)
  have bo : Function.Surjective b := by
    intro z
    obtain ⟨h,eq⟩ := onto (i z)
    exact ⟨⟨(h,z),eq⟩,rfl⟩
  exact prime_powers (ρ.comp a) (inj.comp ai) b bo pg
    (dim.trans (Nat.pow_le_pow_left hp.out.two_le Z)) x y

omit [Finite V] in
private theorem power_subgroup {e : ℕ} (comm : ∀ x y : V, Commute (x^e) (y^e)) :
    ∃ A : Subgroup V, A.Normal ∧ ⁅A,A⁆ = ⊥ ∧ ∀ x : V, x^e ∈ A := by
  let S := Set.range fun x : V => x^e
  let A := Subgroup.closure S
  have power (x : V) : x^e ∈ A := subset_closure (Set.mem_range_self x)
  refine ⟨A,?_,?_,power⟩
  · constructor
    intro x hx g
    have sub : A ≤ A.comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨v,rfl⟩
      change (MulAut.conj g) (v ^ e) ∈ A
      rw [map_pow]
      exact power _
    exact sub hx
  · unfold A
    rw [commutator_eq_bot_iff_le_centralizer,centralizer_closure,Subgroup.closure_le]
    rintro _ ⟨x,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,rfl⟩
    exact (comm y x).eq

variable [Finite G] {L j m : ℕ}

theorem Tower.prime (t : Tower G j L) (i : V →* G) (faith : Function.Injective i)
    (pg : IsPGroup p V) (comm : ∀ x y : V, Commute (x ^ (p ^ Z)) (y ^ (p ^ Z)))
    (room : Z*(L*j) + 1 ≤ 2^m) : Subgroup.derivedSeries V (m+1) = ⊥ := by
  obtain ⟨A,an,ab,killed⟩ := power_subgroup comm
  let q := QuotientGroup.mk' A
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective _
  have exp (y : V ⧸ A) : y ^ (p ^ Z) = 1 := by
    obtain ⟨x,rfl⟩ := onto y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (killed _)
  have bound := t.card (pow_pos hp.out.pos _) i faith q onto exp
  rw [← pow_mul] at bound
  have low := pg_depth (pg.to_quotient A) bound room
  rw [← Subgroup.map_derivedSeries_eq onto,Subgroup.map_eq_bot_iff] at low
  have sub : Subgroup.derivedSeries V m ≤ A := low.trans_eq (QuotientGroup.ker_mk' A)
  rw [Subgroup.derivedSeries_succ]
  exact bot_unique ((commutator_mono sub sub).trans ab.le)

theorem Tower.nilpotent (t : Tower G j L) (ρ : H →* Matrix (Fin n) (Fin n) K)
    (inj : Function.Injective ρ) (f : H →* G) (onto : Function.Surjective f)
    (dim : n ≤ 2^Z) {C : Subgroup G} [C.Normal] (cuts : Layers.Cuts C)
    (room : Z*(L*j) + 1 ≤ 2^m) : Layers.term C (m+1) = ⊥ := by
  have := nilpotent_of_cuts cuts
  rw [← Layers.inside,← Subgroup.map_bot C.subtype,Subgroup.map_subtype_inj]
  apply sylow_depth
  intro q hq P
  let i := C.subtype.comp P.1.subtype
  have ii : Function.Injective i := C.subtype_injective.comp P.1.subtype_injective
  exact t.prime i ii P.isPGroup (section_commute ρ inj f onto dim i ii P.isPGroup) room

end BabaiDiameter.LogLog.LocalDepth
