import BabaiDiameter.LogLog.Estimates

/-! Simultaneous socle lifts with the power-gap cost paid only for
nonalternating factors. Only the size of the quotient enters the radius. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped Classical

namespace WideLift

private theorem factors :
    ∃ c : ℕ, ∀ {T : Type} [Group T] [Finite T] [IsSimpleGroup T],
      ¬ IsMulCommutative T → ∀ {Y M : ℝ}, 2 ≤ Y → log (Nat.card T) ≤ Y →
      0 ≤ M → (¬ IsAlternatingCopy T → log (Nat.card T) ≤ M) →
      Coordinates.Limit T (Y^c*exp (gapCost*M^(7/20:ℝ))) := by
  obtain ⟨k,poly⟩ := alternating_branch_uniform.{0}
  refine ⟨2*k,?_⟩
  intro T _ _ _ na Y M lo size mn small A gen
  have b : 1 ≤ Y := by linarith only [lo]
  have logn : 0 ≤ log (Nat.card T) := log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)
  by_cases alt : IsAlternatingCopy T
  · obtain ⟨n,hn,⟨e⟩⟩ := alt
    have score : (scale (Nat.card T):ℝ) ≤ Y^2 := by
      have h := Nat.ceil_lt_add_one logn
      unfold scale
      nlinarith only [h,size,lo]
    have reach := Nat.cast_le (α := ℝ) |>.mpr (poly T n hn e _ gen)
    rw [Nat.cast_pow] at reach
    apply reach.trans
    rw [pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) score k).trans
      (le_mul_of_one_le_right (by positivity)
        (one_le_exp (mul_nonneg gapCost_pos.le (rpow_nonneg mn _))))
  · have cost := (short_diameter na gen).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow logn (small alt) (by norm_num : (0:ℝ) ≤ 7/20)) gapCost_pos.le)
    exact ((log_le_iff_le_exp (Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos gen))).mp cost).trans
      (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ b))

private theorem schreier {J F : Type} [Group J] [Finite J] [Group F]
    (φ : J →* F) (V : BallSystem J) (H : Subgroup F) {b : ℝ} (bn : 0 ≤ b)
    (lifts : ∀ y ∈ H, y ∈ (InnerKernel.image V φ).sets b) :
    ∃ S : Finset J, S ⊆ V.sets b ∧ (∀ x ∈ S, φ x ∈ H) ∧
      (∀ y ∈ H, ∃ x ∈ S, φ x = y) ∧
      Controlled V (3*b) (closure (S:Set J) ⊓ φ.ker) := by
  let S := (V.sets b).filter (fun x => φ x ∈ H)
  have short : S ⊆ V.sets b := Finset.filter_subset _ _
  have into (x : J) (hx : x ∈ S) : φ x ∈ H := (Finset.mem_filter.mp hx).2
  have onto (y : F) (hy : y ∈ H) : ∃ x ∈ S, φ x = y := by
    obtain ⟨x,hx,eq⟩ := InnerKernel.mem_image.mp (lifts y hy)
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,eq.symm ▸ hy⟩,eq⟩
  refine ⟨S,short,into,onto,?_⟩
  let L := closure (S:Set J)
  let : Fintype L := Fintype.ofFinite _
  have ctl : Controlled V b L := ⟨S,rfl,Finset.coe_subset.mpr short⟩
  have le : L ≤ H.comap φ := (closure_le _).mpr (fun _ hx => into _ hx)
  let q := (φ.comp L.subtype).codRestrict H (fun x => le x.property)
  have lift : Lifts.Lift (V.restrict L) b q := by
    intro y
    obtain ⟨x,hx,e⟩ := onto y.val y.property
    exact ⟨⟨x,subset_closure hx⟩,V.mem_restrict.mpr (short hx),Subtype.ext e⟩
  have ker : q.ker = φ.ker.subgroupOf L := by
    ext x
    change q x = 1 ↔ φ x.val = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have out := Retention.outside (lift.controlled (Sections.generate ctl bn))
  rw [ker,subgroupOf_map_subtype,inf_comm] at out
  exact out

end WideLift

theorem wide_lift (e : Estimates) :
    ∃ n : ℕ, ∀ {J F ι : Type} [Group J] [Finite J] [Group F] [Finite F] [Finite ι]
      {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
      (_na : ∀ i, ¬IsMulCommutative (T i)) (_d : (∀ i, T i) ≃* Socle.soc F)
      (_red : Socle.Reduced F) (φ : J →* F), Function.Surjective φ →
      ∀ (V : BallSystem J) (C : Finset J) (a Y M : ℝ), 0 ≤ a →
      C ⊆ V.sets a → closure (C:Set J) = ⊤ → 2 ≤ Y → log (Nat.card F) ≤ Y → 0 ≤ M →
      (∀ i, ¬IsAlternatingCopy (T i) → log (Nat.card (T i)) ≤ M) →
      let b := a*Y^n*exp (gapCost*M^(7/20:ℝ))
      ∃ S : Finset J, S ⊆ V.sets b ∧ (∀ x ∈ S, φ x ∈ Socle.soc F) ∧
        (∀ y ∈ Socle.soc F, ∃ x ∈ S, φ x = y) ∧
        Layers.Controlled V (3*b) (closure (S:Set J) ⊓ φ.ker) := by
  obtain ⟨m,base⟩ := socle_base e.degree e.large e.outer
  obtain ⟨c,factors⟩ := WideLift.factors
  refine ⟨16+7+c+m,?_⟩
  intro J F ι _ _ _ _ _ T _ _ _ na d red φ onto V C a Y M an short gen lo size mn bound b
  have y1 : 1 ≤ Y := by linarith only [lo]
  have y0 := zero_lt_one.trans_le y1
  let W := InnerKernel.image V φ
  have orig : Generating V C a (log (Nat.card J)) := ⟨le_rfl,an,short,gen⟩
  have g : Generating W (W.sets a) a Y :=
    ⟨size,an,Finset.Subset.refl _,InnerKernel.image_gen orig onto⟩
  obtain ⟨A,_,ctl,img,_⟩ := base lo g (MonoidHom.id F) (fun y => ⟨y,rfl⟩) red
  rw [Subgroup.map_id] at img
  have soc : Controlled W (a*Y^m) (Socle.soc F) := img ▸ ctl
  let : Fintype (Socle.soc F) := Fintype.ofFinite _
  have g' := Retention.restrict_gen soc (by positivity) size
  have ts : log (Nat.card (∀ i,T i)) ≤ Y := by
    rw [Nat.card_congr d.toEquiv]
    exact Retention.restrict_size _ size
  let t := Y^c*exp (gapCost*M^(7/20:ℝ))
  have t1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ y1)
    (one_le_exp (mul_nonneg gapCost_pos.le (rpow_nonneg mn _)))
  have lim (i : ι) : Coordinates.Limit (T i) t :=
    factors (na i) lo (Socle.each_size ts i) mn (bound i)
  let f := d.symm.toMonoidHom
  have onto' : Function.Surjective f := d.symm.surjective
  have lifts := InnerKernel.image_lift g' onto' (zero_le_one.trans (InnerKernel.enlarge y1 t1))
    (Coordinates.direct na ts y1 t1 lim)
  have bn : 0 ≤ b := by unfold b; positivity
  have cap : 40000*Y^7*t*(a*Y^m) ≤ b := by
    have big : (40000:ℝ) ≤ Y^16 := (show (40000:ℝ) ≤ 2^16 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) lo 16)
    calc
      _ ≤ Y^16*Y^7*t*(a*Y^m) := by
        have tp := zero_le_one.trans t1
        gcongr
      _ = _ := by unfold b t; rw [pow_add,pow_add,pow_add]; ring
  apply WideLift.schreier φ V (Socle.soc F) bn
  intro y hy
  obtain ⟨x,hx,eq⟩ := lifts (d.symm ⟨y,hy⟩)
  have eq' : x.val = y := congrArg Subtype.val (d.symm.injective eq)
  exact eq' ▸ W.mono cap (W.mem_restrict.mp hx)

end BabaiDiameter.LogLog
