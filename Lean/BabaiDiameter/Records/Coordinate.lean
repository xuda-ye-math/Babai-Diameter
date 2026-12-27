import BabaiDiameter.Records.Index

/-! Encoding the action on an individual coordinate by its coset and a short inner element. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

noncomputable def representative (f : α → β) (a : α) : α :=
  (Set.rangeFactorization f a).property.choose

theorem chosen (f : α → β) (a : α) : f (representative f a) = f a :=
  (Set.rangeFactorization f a).property.choose_spec

theorem congr_rep {f : α → β} {a b : α} (e : f a = f b) :
    representative f a = representative f b := by
  have h : Set.rangeFactorization f a = Set.rangeFactorization f b := Subtype.ext e
  exact congrArg (fun t : Set.range f => t.property.choose) h

def Equal (q : G →* MulAut (∀ i, T i)) (i : ι) (x y : G) : Prop :=
  ∀ v, q (x⁻¹*y) v i = v i


theorem relative {z : G} (a : Route (q (z⁻¹*x)) i i)
    (h : ∀ v, q (z⁻¹*x) v i = q (z⁻¹*y) v i) : Equal q i x y := by
  intro v
  apply a.iso.injective
  rw [a.eval,a.eval,← MulAut.mul_apply,← map_mul,show z⁻¹*x*(x⁻¹*y) = z⁻¹*y by group,h]

variable [∀ i, Finite (T i)]

abbrev Code (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (t : ℝ) (i : ι) :=
  (G ⧸ atCoord q i) × ↥((point V q i).sets t)

theorem coordinate (i : ι) (q : G →* MulAut (∀ i, T i))
    (sn : 0 ≤ s) (le : s+s ≤ t) (sub : S ⊆ V.sets s) :
    ∃ f : S → Code V q t i, ∀ a b, f a = f b → Equal q i a.val b.val := by
  let u := fun a : S => (↑a.val : G ⧸ atCoord q i)
  let w := representative u
  have m (a : S) : (w a).val⁻¹*a.val ∈ atCoord q i := QuotientGroup.eq.mp (chosen u a)
  have e (a : S) : ∃ v, Coordinates.Inner q (Pi.evalMonoidHom T i) ((w a).val⁻¹*a.val) v := m a
  choose v h using e
  have p (a : S) : v a ∈ (point V q i).sets t :=
    Coordinates.mem.mpr ⟨_,V.mono le (V.diff sn sn (sub (w a).property) (sub a.property)),h a⟩
  refine ⟨fun a => (u a,⟨v a,p a⟩),fun a b eq => ?_⟩
  have z : w a = w b := congr_rep (congrArg Prod.fst eq)
  have l : v a = v b := congrArg (fun j : Code V q t i => j.2.val) eq
  apply relative (z:=(w a).val)
  · intro g; rw [(h a).eval]; simp
  · intro g; rw [(h a).eval,z,(h b).eval,l]

end BabaiDiameter.Records
