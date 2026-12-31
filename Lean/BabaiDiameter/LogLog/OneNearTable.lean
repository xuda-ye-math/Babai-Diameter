import BabaiDiameter.LogLog.OneNearChoice

/-! Symmetrize the selected table and add the conjugates needed by
the kernel test. The length estimate holds in every ball system. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace OneNear

variable {G : Type} [Group G] {x z : G} {m : ℕ} {A B T : Finset G} {s : Scales}

theorem size (large : 10^600 ≤ s.q) (ml : (m:ℝ) ≤ 10^501*s.W) :
    (s.P:ℝ)^6+(2*(m:ℝ)+2)*(s.P:ℝ)^6 +
      ((s.P:ℝ)^6+(2*(m:ℝ)+2)*(s.P:ℝ)^6) ≤ (s.P:ℝ)^10 := by
  have h := Sparse.word_cost large ml
  rw [pow_succ' (s.P:ℝ) 11] at h
  have small := (mul_le_mul_iff_left₀ (pow_pos s.Pp 11)).mp h
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 8 ≤ 10))
  linarith only [mul_le_mul_of_nonneg_right small (pow_nonneg s.Pp.le 6),
    pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 7),pow_nonneg s.Pp.le 7,
    mul_le_mul_of_nonneg_right s.P_large (pow_nonneg s.Pp.le 7)]

theorem certificate {V : BallSystem G} {F : Finset G}
    (al : A ⊆ V.sets ((s.P:ℝ)^6)) (sz : z ∈ V.sets ((s.P:ℝ)^6))
    (sub : F ⊆ ball A (s.W^5/10)) :
    Controlled V ((s.P:ℝ)^9) (Sparse.span z F) := by
  have w := s.Wp
  have len : 2*(s.W^5/10 * (s.P:ℝ)^6)+(s.P:ℝ)^6 ≤ (s.P:ℝ)^9 := by
    have le : 2*(s.W^5/10)+1 ≤ (s.P:ℝ) := by
      apply le_trans _ (Sparse.W_room s)
      linarith only [mul_le_mul_of_nonneg_right s.W_large (pow_nonneg w.le 5),
        one_le_pow₀ (n:=5) s.W1]
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 7 ≤ 9))
    linarith only [mul_le_mul_of_nonneg_right le (pow_nonneg s.Pp.le 6)]
  refine ⟨_,rfl,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact V.mono len (V.conjugate (by positivity) (by positivity)
    (V.words (by positivity) (by positivity) al (sub hg)) sz)

theorem central_span {F : Finset G} (comm : (T:Set G) ⊆ centralizer (normal z:Set G)) :
    Sparse.span z F ≤ centralizer (Subgroup.closure (T:Set G) : Set G) := by
  have sub : Sparse.span z F ≤ normal z := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,_,rfl⟩
    exact Normal.conj_mem _ (subset_normalClosure (Set.mem_singleton _)) g
  exact sub.trans (le_centralizer_iff.mp ((Subgroup.closure_le _).mpr comm))

variable [Finite G]

theorem table (W : ℝ) (wp : 0 ≤ W) (near : Near A m x B)
    (comm : (B:Set G) ⊆ centralizer (normal z:Set G)) :
    ∃ T : Finset G, 1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ B ⊆ T ∧
      (∀ (V : BallSystem G) (a b : ℝ), 0 ≤ a → 0 ≤ b → A ⊆ V.sets a → x ∈ V.sets b →
        T ⊆ V.sets (b+(2*(m:ℝ)+2+4*W^5)*a)) ∧
      (T:Set G) ⊆ centralizer (normal z:Set G) ∧
      ∀ u ∈ B, ∀ v ∈ B, ∀ g ∈ ball A (2*W^5), g*(u⁻¹*v)*g⁻¹ ∈ Subgroup.closure (T:Set G) := by
  let U := {t : G | t = 1 ∨ ∃ u ∈ B, ∃ g ∈ ball A (2*W^5), t = g*u*g⁻¹ ∨ t = (g*u*g⁻¹)⁻¹}
  let T := (Set.toFinite U).toFinset
  have mem (t : G) : t ∈ T ↔
      t = 1 ∨ ∃ u ∈ B, ∃ g ∈ ball A (2*W^5), t = g*u*g⁻¹ ∨ t = (g*u*g⁻¹)⁻¹ :=
    (Set.toFinite U).mem_toFinset
  have lift (u : G) (hu : u ∈ B) (g : G) (hg : g ∈ ball A (2*W^5)) :
      g*u*g⁻¹ ∈ T := (mem _).mpr (.inr ⟨u,hu,g,hg,.inl rfl⟩)
  refine ⟨T,(mem _).mpr (.inl rfl),?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases (mem _).mp ht with rfl|⟨u,hu,g,hg,rfl|rfl⟩
    · exact (mem _).mpr (.inl inv_one)
    · exact (mem _).mpr (.inr ⟨u,hu,g,hg,.inr rfl⟩)
    rw [inv_inv]
    exact lift _ hu _ hg
  · intro u hu
    simpa using lift u hu 1 (one_ball _ _)
  · intro V a b ap bp al sx t ht
    rcases (mem _).mp ht with rfl|⟨u,hu,g,hg,h⟩
    · exact V.one (by positivity)
    have c := V.conjugate (by positivity : 0 ≤ 2*W^5*a)
      (by positivity : 0 ≤ b+(2*(m:ℝ)+2)*a)
      (V.words ap (by positivity) al hg) (near V a b ap bp al sx hu)
    rw [show 2*(2*W^5*a)+(b+(2*(m:ℝ)+2)*a) = b+(2*(m:ℝ)+2+4*W^5)*a by ring] at c
    rcases h with rfl|rfl
    · exact c
    exact V.inv c
  · intro t ht
    rcases (mem _).mp ht with rfl|⟨u,hu,g,hg,h⟩
    · exact Subgroup.one_mem _
    have c := Normal.conj_mem _ (comm hu) g
    rcases h with rfl|rfl
    · exact c
    exact Subgroup.inv_mem _ c
  intro u hu v hv g hg
  have l := Subgroup.subset_closure (show g*u*g⁻¹ ∈ (T:Set G) from lift _ hu _ hg)
  have r := Subgroup.subset_closure (show g*v*g⁻¹ ∈ (T:Set G) from lift _ hv _ hg)
  change (MulAut.conj g).toMonoidHom (u⁻¹*v) ∈ Subgroup.closure (T:Set G)
  rw [map_mul,map_inv]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ l) r

end OneNear
end BabaiDiameter.LogLog
