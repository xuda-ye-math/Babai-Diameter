import BabaiDiameter.LogLog.RootTreeSimple

/-! A balanced tree of commutators. The word at each node remains
nontrivial in the quotient. Any predicate which holds at some leaf and
propagates through the two commutators therefore holds at the root. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Vtlean.NonVN Real
open scoped Classical commutatorElement

namespace RootTree
variable {G T : Type} [Group G] [Group T] {F : Finset G} {p : G →* T}
  {K J t : ℝ}

private def Closed (F : Finset G) (K : ℝ) (C : G → Prop) : Prop :=
  ∀ x ∈ ball F K, ∀ y ∈ ball F K, ∀ g ∈ ball F K, ∀ h ∈ ball F K,
    let v := ⁅x,g*y*g⁻¹⁆
    v ∈ ball F K → (C x ∨ C y) → C ⁅v,h*v*h⁻¹⁆

private theorem branch (tp : 0 ≤ t) (fit : 64*t ≤ K)
    (move : ∀ x y : G, p x ≠ 1 → p y ≠ 1 → ∃ g ∈ ball F t, p ⁅x,g*y*g⁻¹⁆ ≠ 1)
    {x y : G} (hx : x ∈ ball F t) (hy : y ∈ ball F t) (nx : p x ≠ 1) (ny : p y ≠ 1) :
    ∃ w ∈ ball F (64*t), p w ≠ 1 ∧ ∀ C : G → Prop, Closed F K C → (C x ∨ C y) → C w := by
  obtain ⟨g,hg,nv⟩ := move x y nx ny
  let v := ⁅x,g*y*g⁻¹⁆
  have hv : v ∈ ball F (8*t) :=
    ball_mono (by linarith : 2*t+2*(2*t+t) ≤ 8*t)
      ((wordBalls F).commutator tp (by positivity) hx ((wordBalls F).conjugate tp tp hg hy))
  obtain ⟨h,hh,nw⟩ := move v v nv nv
  have vp : 0 ≤ 8*t := by positivity
  have hw : ⁅v,h*v*h⁻¹⁆ ∈ ball F (64*t) :=
    ball_mono (by linarith : 2*(8*t)+2*(2*t+8*t) ≤ 64*t)
      ((wordBalls F).commutator vp (by positivity) hv ((wordBalls F).conjugate tp vp hh hv))
  have sub : ball F t ⊆ ball F K := ball_mono (by linarith)
  exact ⟨_,hw,nw,fun _ f => f x (sub hx) y (sub hy) g (sub hg) h (sub hh)
    (ball_mono (by linarith) hv)⟩

private theorem balanced (jp : 0 ≤ J)
    (move : ∀ x y : G, p x ≠ 1 → p y ≠ 1 → ∃ g ∈ ball F J, p ⁅x,g*y*g⁻¹⁆ ≠ 1)
    (d : ℕ) (fit : 64^d*J ≤ K) (U : Finset G) (ne : U.Nonempty)
    (num : U.card ≤ 2^d) (start : ∀ z ∈ U, z ∈ ball F J ∧ p z ≠ 1) :
    ∃ w ∈ ball F (64^d*J), p w ≠ 1 ∧
      ∀ C : G → Prop, Closed F K C → (∃ z ∈ U, C z) → C w := by
  induction d generalizing U with
  | zero =>
    obtain ⟨w,hw⟩ := ne
    rw [pow_zero] at num
    rw [pow_zero,one_mul]
    refine ⟨w,(start _ hw).1,(start _ hw).2,?_⟩
    rintro C _ ⟨z,hz,h⟩
    rwa [← Finset.card_le_one.mp num z hz w hw]
  | succ d ih =>
    rw [pow_succ',mul_assoc] at fit ⊢
    have tp : 0 ≤ 64^d*J := by positivity
    have sub : 64^d*J ≤ 64*(64^d*J) := by linarith only [tp]
    have fit' := sub.trans fit
    by_cases small : U.card ≤ 2^d
    · obtain ⟨x,hx,nx,ok⟩ := ih fit' U ne small start
      exact ⟨x,ball_mono sub hx,nx,ok⟩
    obtain ⟨S,inc,card⟩ := Finset.exists_subset_card_eq (le_of_not_ge small)
    have diff := Finset.card_sdiff_of_subset inc
    rw [pow_succ] at num
    obtain ⟨x,hx,nx,fx⟩ := ih fit' S (Finset.card_pos.mp (by rw [card]; positivity)) card.le
      (fun z hz => start z (inc hz))
    obtain ⟨y,hy,ny,fy⟩ := ih fit' (U \ S) (Finset.card_pos.mp (by omega)) (by omega)
      (fun z hz => start z (Finset.sdiff_subset hz))
    have longer : J ≤ 64^d*J :=
      le_mul_of_one_le_left jp (one_le_pow₀ (by norm_num))
    have enlarged (a b : G) (na : p a ≠ 1) (nb : p b ≠ 1) :
        ∃ g ∈ ball F (64^d*J), p ⁅a,g*b*g⁻¹⁆ ≠ 1 := by
      obtain ⟨g,hg,ng⟩ := move a b na nb
      exact ⟨g,ball_mono longer hg,ng⟩
    obtain ⟨w,hw,nw,fw⟩ := branch tp fit enlarged hx hy nx ny
    refine ⟨w,hw,nw,?_⟩
    rintro C hC ⟨z,hz,cz⟩
    apply fw C hC
    by_cases test : z ∈ S
    · exact .inl (fx _ hC ⟨z,test,cz⟩)
    exact .inr (fy _ hC ⟨z,Finset.mem_sdiff.mpr ⟨hz,test⟩,cz⟩)

private theorem radius {s : Scales} (large : 10^600 ≤ s.q) :
    64^(2*s.a.W)*(2*(s.a.Y:ℝ)) ≤ (s.P:ℝ) := by
  have eq : (s.a.Y:ℝ) = (2:ℝ)^s.a.W := by
    unfold Mark.Y envelope
    rw [Nat.cast_pow,Nat.cast_ofNat]
  have id : (64:ℝ)^(2*s.a.W) = (s.a.Y:ℝ)^12 := by
    rw [eq,pow_mul,show (64:ℝ)^2 = 2^12 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  rw [id]
  calc
    _ ≤ (s.a.Y:ℝ)^12*((s.a.Y:ℝ)*s.a.Y) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right s.Y2 s.Yp.le) (pow_nonneg s.Yp.le _)
    _ = (s.a.Y:ℝ)^14 := by ring
    _ ≤ (s.a.Y:ℝ)^20 := pow_le_pow_right₀ (by linarith only [s.Y2]) (by decide)
    _ ≤ s.P := s.Y_power (le_trans (by norm_num : ((20:ℕ):ℝ) ≤ 10^2)
      ((pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ 600)).trans (large.trans s.q_le)))

private theorem threshold (s : Scales) : log (s.a.Y:ℝ) ≤ s.B := by
  rw [s.logY,Scales.B,mul_comm s.W]
  apply mul_le_mul_of_nonneg_left _ (log_nonneg (by norm_num))
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le s.W1 (by norm_num : (1:ℝ) ≤ 5/2)

end RootTree

theorem root_tree {s : Scales} (large : 10^600 ≤ s.q)
    {G : Type} [Group G] [Finite G] [Nontrivial G] (F : Finset G) (adm : Admissible F)
    (deep : Deep s.B (⊤ : Subgroup G)) (size : log (Nat.card G) ≤ s.a.Y) :
    ∃ w ∈ ball F (s.P:ℝ), w ≠ 1 ∧ ∀ C : G → Prop,
      (∀ x ∈ ball F (s.P:ℝ), ∀ y ∈ ball F (s.P:ℝ),
        ∀ g ∈ ball F (s.P:ℝ), ∀ h ∈ ball F (s.P:ℝ),
          let v := ⁅x,g*y*g⁻¹⁆
          v ∈ ball F (s.P:ℝ) → (C x ∨ C y) → C ⁅v,h*v*h⁻¹⁆) →
      (∀ u : Fin s.a.Y → G, (∀ i, u i ∈ ball F (s.a.Y:ℝ)) → Function.Injective u →
        ∃ i j, i ≠ j ∧ C ((u i)⁻¹ * u j)) → C w := by
  obtain ⟨K,n,si,na,big⟩ := deep.simple_quotient
  let p := QuotientGroup.mk' K
  have onto : Function.Surjective p := QuotientGroup.mk'_surjective _
  have small : log (Nat.card (G ⧸ K)) ≤ s.a.Y :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Nat.card_le_card_of_surjective p onto))).trans size
  have lo : s.a.Y ≤ Nat.card (G ⧸ K) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (log_le_log_iff s.Yp (Nat.cast_pos.mpr Nat.card_pos)).mp
      ((RootTree.threshold s).trans big.le)
  obtain ⟨⟨u,short,inj⟩,move⟩ := RootTree.support F adm p onto na (Nat.cast_pos.mp s.Yp) lo small
  let I := (Finset.univ : Finset (Fin s.a.Y))
  let diff (i : Fin s.a.Y × Fin s.a.Y) := (u i.1)⁻¹ * u i.2
  let U := I.offDiag.image diff
  have ne : U.Nonempty := by
    have two : 2 ≤ s.a.Y := by exact_mod_cast s.Y2
    have count : 1 < I.card := by simpa [I] using (show 1 < s.a.Y by omega)
    obtain ⟨i,hi,j,hj,neq⟩ := Finset.one_lt_card.mp count
    exact Finset.Nonempty.image ⟨(i,j),Finset.mem_offDiag.mpr ⟨hi,hj,neq⟩⟩ diff
  have num : U.card ≤ 2^(2*s.a.W) := by
    apply Finset.card_image_le.trans
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod,Fintype.card_fin,Mark.Y,envelope,two_mul,pow_add]
  have start (z : G) (hz : z ∈ U) : z ∈ ball F (2*(s.a.Y:ℝ)) ∧ p z ≠ 1 := by
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    change (u i)⁻¹*u j ∈ ball F (2*(s.a.Y:ℝ)) ∧ p ((u i)⁻¹*u j) ≠ 1
    rw [two_mul,map_mul,map_inv]
    exact ⟨mem_ball_mul s.Yp.le s.Yp.le (mem_ball_inv (short i)) (short j),
      fun h => (Finset.mem_offDiag.mp mem).2.2 (inj (inv_mul_eq_one.mp h))⟩
  have fit := RootTree.radius large
  obtain ⟨w,hw,nw,hit⟩ := RootTree.balanced (by positivity) move _ fit U ne num start
  refine ⟨w,ball_mono fit hw,fun h => nw (by rw [h,map_one]),?_⟩
  intro C step leaf
  obtain ⟨i,j,neq,found⟩ := leaf u short (fun _ _ h => inj (congrArg p h))
  apply hit C step
  exact ⟨diff (i,j),Finset.mem_image.mpr ⟨(i,j),Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,neq⟩,rfl⟩,found⟩

end BabaiDiameter.LogLog
