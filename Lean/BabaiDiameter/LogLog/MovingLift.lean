import BabaiDiameter.LogLog.Radical

/-! Polynomial bounds for the individual diameters in the socle.
For alternating groups the scale is already controlled by the order
of the original permutation group. For the other factors the degree
bound puts them inside the short-diameter window. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Moving
open Real Subgroup Layers

theorem limits (e : Estimates) :
    ∃ r : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] {A T : Type}
      [Group A] [Finite A] [MulAction A I] [FaithfulSMul A I]
      [Group T] [Finite T] [IsSimpleGroup T] {X : ℝ},
      2 ≤ X → e.C * log (2*Fintype.card I)^2 ≤ factorLimit X →
      log (Nat.card T) ≤ X → (¬ IsMulCommutative T) →
      ∀ q : A →* T, Function.Surjective q → Coordinates.Limit T (X^r) := by
  obtain ⟨a,alt⟩ := alternating_branch_uniform.{0}
  refine ⟨2*a + SocleLift.exponent,?_⟩
  intro I _ _ A T _ _ _ _ _ _ _ X large window size na q onto
  have one : 1 ≤ X := by linarith only [large]
  by_cases c : IsAlternatingCopy T
  · obtain ⟨n,hn,⟨d⟩⟩ := c
    have order : (scale (Nat.card T):ℝ) ≤ X^2 := by
      unfold scale
      nlinarith only [Nat.ceil_lt_add_one (card_log T),size,large]
    intro S gen
    have h := (Nat.cast_le (α:=ℝ)).mpr (alt T n hn d S gen)
    rw [Nat.cast_pow] at h
    apply h.trans
    apply le_trans _ (pow_le_pow_right₀ one (Nat.le_add_right (2*a) SocleLift.exponent))
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) order _
  · have deg := Sections.of_permutation I q onto
    rw [Nat.card_eq_fintype_card] at deg
    have pos : 0 < Fintype.card I := Fintype.card_pos
    have le : Fintype.card I ≤ 2 * Fintype.card I^2 := by
      have u : Fintype.card I ≤ Fintype.card I^2 := le_self_pow₀ pos (by decide)
      omega
    have low := (e.degree T na c _ pos (deg.mono le)).trans window
    intro S gen
    exact (SocleLift.small_limit large na (small_order low) S gen).trans
      (pow_le_pow_right₀ one (Nat.le_add_left _ _))

theorem lift (e : Estimates) :
    ∃ n : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] {L F : Type}
      [Group L] [Finite L] [MulAction L I] [FaithfulSMul L I]
      [Group F] [Finite F] {V : BallSystem L} {S : Finset L} {X : ℝ},
      2 ≤ X → e.C * log (2*Fintype.card I)^2 ≤ factorLimit X →
      Generating V S 1 X → ∀ φ : L →* F, Function.Surjective φ →
      Socle.Reduced F → ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets (X^n), φ y = x := by
  classical
  obtain ⟨a,base⟩ := socle_base e.degree e.large e.outer
  obtain ⟨r,bound⟩ := limits e
  refine ⟨16+7+r+a,?_⟩
  intro I _ _ L F _ _ _ _ _ _ V S X large window g φ onto red
  obtain ⟨A,_,ctl,img,_⟩ := base large g φ onto red
  obtain ⟨ι,f,T,gt,ft,st,na,⟨d⟩⟩ := red.split
  let q : A →* Socle.soc F := (φ.comp A.subtype).codRestrict _
    fun x => img.le ⟨x.val,x.property,rfl⟩
  have surq : Function.Surjective q := by
    intro z
    obtain ⟨x,hx,h⟩ := img.ge z.property
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  let p := d.symm.toMonoidHom.comp q
  have sur : Function.Surjective p := d.symm.surjective.comp surq
  let : Fintype A := Fintype.ofFinite _
  rw [one_mul] at ctl
  have gen := Retention.restrict_gen ctl (by positivity) g.size
  have size := InnerKernel.size_quotient sur gen.size
  have each (i : ι) : Coordinates.Limit (T i) (X^r) :=
    bound I large window (Socle.each_size size i) (na i) ((Pi.evalMonoidHom T i).comp p)
      ((Coordinates.onto T i).comp sur)
  have one : 1 ≤ X := by linarith only [large]
  have le : 1 ≤ X^r := one_le_pow₀ one
  have lifts := InnerKernel.image_lift gen sur (zero_le_one.trans (InnerKernel.enlarge one le))
    (Coordinates.direct na size one le each)
  have price : 40000*X^7*X^r*X^a ≤ X^(16+7+r+a) := by
    have b : 40000 ≤ X^16 :=
      (by norm_num : (40000:ℝ) ≤ 2^16).trans (pow_le_pow_left₀ (by norm_num) large _)
    rw [pow_add,pow_add,pow_add]
    gcongr
  intro x hx
  obtain ⟨y,hy,eq⟩ := lifts (d.symm ⟨x,hx⟩)
  exact ⟨y.val,V.mono price (V.mem_restrict.mp hy),
    congrArg Subtype.val (d.symm.injective eq)⟩

end BabaiDiameter.LogLog.Moving
