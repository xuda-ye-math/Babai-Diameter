import BabaiDiameter.LogLog.OneNearRecords

/-! Either one tested conjugate has many distinct images, or differences
inside a record fibre centralize the entire normal closure being tested. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace OneNear

variable {G : Type} [Group G] {x y : G} {m : ℕ} {A B : Finset G}

def Near (A : Finset G) (m : ℕ) (x : G) (B : Finset G) : Prop :=
  ∀ (V : BallSystem G) (a b : ℝ), 0 ≤ a → 0 ≤ b → A ⊆ V.sets a → x ∈ V.sets b →
    B ⊆ V.sets (b+(2*(m:ℝ)+2)*a)

abbrev normal (z : G) := normalClosure ({z}:Set G)

theorem central (h : ∀ g : G, Commute y (g*x*g⁻¹)) :
    y ∈ centralizer (normal x : Set G) := by
  unfold normal normalClosure
  rw [centralizer_closure,mem_centralizer_iff]
  intro u hu
  obtain ⟨v,hv,eq⟩ := Group.mem_conjugatesOfSet_iff.mp hu
  rw [Set.mem_singleton_iff.mp hv] at eq
  obtain ⟨g,rfl⟩ := isConj_iff.mp eq
  exact (h g).symm.eq

theorem commute (h : ∀ g : G, Commute (g*x*g⁻¹) y) :
    normal x ≤ centralizer (normal y : Set G) := by
  apply le_centralizer_iff.mp
  exact normalClosure_le_normal (Set.singleton_subset_iff.mpr (central (fun g => (h g).symm)))

theorem difference {a b u : G} (eq : a*u*a⁻¹ = b*u*b⁻¹) : Commute (a⁻¹*b) u := by
  change a⁻¹*b*u = u*(a⁻¹*b)
  calc
    _ = a⁻¹*(b*u*b⁻¹)*b := by simp [mul_assoc]
    _ = a⁻¹*(a*u*a⁻¹)*b := by rw [eq]
    _ = _ := by simp [mul_assoc]

theorem near_conjugates {g : G} (hg : g ∈ ball A (m:ℝ)) :
    Near A m x (A.image (fun a => a*(g*x*g⁻¹)*a⁻¹)) := by
  intro V a b ap bp al sx u hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
  have sg := V.words ap (Nat.cast_nonneg m) al hg
  have st := V.conjugate ap (by positivity : 0 ≤ 2*((m:ℝ)*a)+b) (al ht)
    (V.conjugate (by positivity) bp sg sx)
  exact V.mono (le_of_eq (by ring)) st

theorem near_differences {D : Finset G} {a : G} (ha : a ∈ A) (sub : D ⊆ A) :
    Near A m x (D.image (fun b => a⁻¹*b)) := by
  intro V r t rp tp al _ u hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
  exact V.mono (by linarith only [tp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) rp] :
    r+r ≤ t+(2*(m:ℝ)+2)*r) (V.diff rp rp (al ha) (al (sub hb)))

variable {s : Scales} {V : BallSystem G}

theorem choice (mp : 1 ≤ m)
    (orb : ∀ (S : Finset G) (x : G), S ⊆ V.sets ((s.P:ℝ)^60) → x ∈ V.sets ((s.P:ℝ)^60) →
      ∃ F : Finset G, F ⊆ ball S (m:ℝ) ∧ F.card < m ∧
        ∀ y ∈ V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
          ∀ g ∈ Subgroup.closure (S:Set G), Commute y (g*x*g⁻¹))
    (adm : Admissible A) (al : A ⊆ V.sets ((s.P:ℝ)^6))
    (sx : x ∈ V.sets ((s.P:ℝ)^6)) (sy : y ∈ V.sets ((s.P:ℝ)^6))
    (nx : x ≠ 1) (ny : y ≠ 1) (comm : ∀ g : G, Commute (g*x*g⁻¹) y) :
    ∃ (B : Finset G) (z : G), z ≠ 1 ∧ z ∈ V.sets ((s.P:ℝ)^6) ∧
      log (A.card:ℝ)/(2*m:ℝ) ≤ log (B.card:ℝ) ∧ Near A m x B ∧
      (B:Set G) ⊆ centralizer (normal z:Set G) := by
  have sub := V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60))
  obtain ⟨F,words,num,test⟩ := orb A x (al.trans sub) (sub sx)
  let p (g a : G) := a*(g*x*g⁻¹)*a⁻¹
  rcases split ⟨1,adm.unit⟩ p mp num with ⟨g,hg,big⟩|⟨D,nd,da,big,eq⟩
  · refine ⟨_,y,ny,sy,big,near_conjugates (words hg),?_⟩
    rintro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact commute comm (Normal.conj_mem _ (Normal.conj_mem _
      (subset_normalClosure (Set.mem_singleton _)) g) a)
  obtain ⟨a,ha⟩ := nd
  let B := D.image (fun b => a⁻¹*b)
  have c : B.card = D.card := Finset.card_image_of_injective D (fun _ _ h => mul_left_cancel h)
  refine ⟨B,x,nx,sx,by rwa [c],near_differences (da ha) da,?_⟩
  intro u hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
  have bd : (s.P:ℝ)^6+(s.P:ℝ)^6 ≤ (s.P:ℝ)^60 := by
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 7 ≤ 60))
    linarith only [mul_le_mul_of_nonneg_right s.P_large (pow_nonneg s.Pp.le 6),
      pow_nonneg s.Pp.le 6]
  have sh := V.mono bd (V.diff (by positivity) (by positivity) (al (da ha)) (al (da hb)))
  exact central (fun g => test _ sh (fun u h => difference (eq a ha b hb u h)) g
    (adm.generates.ge (mem_top g)))

end OneNear
end BabaiDiameter.LogLog
