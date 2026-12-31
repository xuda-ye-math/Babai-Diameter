import BabaiDiameter.LogLog.DepthMove
import BabaiDiameter.LogLog.DepthCompare
import BabaiDiameter.LogLog.WorldModel

/-! A weighted local permutation image for a short soluble generating set. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Blocks Vtlean.NonVN

structure Image (s : Scales) {G : Type} [Group G] (F : Finset G) (m : ℕ) where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  [ne : Nonempty I]
  σ : G → Equiv.Perm I
  law : Lifts.Exact F ((s.P:ℝ)^40) σ
  dim : (Fintype.card I:ℝ) ≤ s.P
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  inv : ∀ g ∈ closure (↑(F.image σ):Set (Equiv.Perm I)), ∀ i, w (g i) = w i
  move : ∀ g ∈ ball (F.image σ) ((s.P:ℝ)^20), g ≠ 1 →
    1/10 ≤ ∑ i, if g i = i then 0 else w i
  size : log (Nat.card (Equiv.Perm I)) ≤ (s.P:ℝ)^5
  stop : Layers.term (closure (↑(F.image σ):Set (Equiv.Perm I))) m = ⊥
  back : ∀ Z : Set G, Z ⊆ (F:Set G) → ∀ j : ℕ, (4:ℝ)^j ≤ s.P →
    Layers.term (closure (σ '' Z)) j = ⊥ →
    Layers.term (closure Z) (j+⌈10^7*s.ℓ⌉₊) = ⊥

attribute [instance] Image.ft Image.dec Image.ne

namespace Image
variable {s : Scales} {G : Type} [Group G] {F : Finset G}

theorem domain (f : Frame s) (φ : G →* f.Q)
    (short : ∀ x ∈ F, φ x ∈ f.V.sets ((s.P:ℝ)^6)) (g : G)
    (mem : g ∈ ball F ((s.P:ℝ)^300)) : φ g ∈ f.V.sets ((s.P:ℝ)^100000) := by
  have h := transport φ zero_le_one (by positivity : 0 ≤ (s.P:ℝ)^300)
    (fun x hx => subset_ball le_rfl (short x hx)) mem
  rw [one_mul] at h
  apply f.V.mono _ (f.V.words (by positivity : 0 ≤ (s.P:ℝ)^6)
    (by positivity : 0 ≤ (s.P:ℝ)^300) (Finset.Subset.refl _) h)
  rw [← pow_add]
  exact pow_le_pow_right₀ s.P1 (by decide)

theorem chart (w : World s) (f : Frame s) (a : StrongModel f) (φ : G →* f.Q)
    (inj : Function.Injective φ) (short : ∀ x ∈ F, φ x ∈ f.V.sets ((s.P:ℝ)^6)) :
    Chart (wordBalls F) 1 s.P (fun g => a.M (φ g)) ∧
      ∀ g ∈ ball F ((s.P:ℝ)^300), g ≠ 1 →
        (Fintype.card a.I:ℝ) ≤ (a.M (φ g) - 1).frobeniusNorm^2 := by
  have dim := Exclude.dim_le (Nat.one_le_cast.mpr (Nat.le_trans (by decide : 1 ≤ 2) a.two))
    (w.dimension a)
  have ne (g : G) (nz : g ≠ 1) : φ g ≠ 1 := fun eq => nz (inj (eq.trans (map_one φ).symm))
  have sub := domain f φ short
  obtain ⟨sep,move⟩ := gap_half a.model a.gap
  refine ⟨⟨s.P_large,zero_le_one,dim,?_,?_⟩,fun g hg nz => move _ (sub g hg) (ne g nz)⟩
  · rw [one_mul]
    have err : 1/(s.P:ℝ)^10000 ≤ Diagonal.tiny (s.P:ℝ) 1000 := by
      rw [Diagonal.tiny]
      exact Exclude.precision s (by decide)
    refine ⟨a.model.dimension,a.model.nonneg.trans err,one_ball _ _,fun _ => mem_ball_inv,
      fun x hx => a.model.unitary _ (sub x hx),?_,?_,?_⟩
    · rw [map_one, a.model.identity]
    · intro x hx
      rw [map_inv,a.model.adjoint _ (sub x hx)]
    · intro x hx y hy hxy
      have h := sub (x*y) hxy
      rw [map_mul] at h ⊢
      exact (a.model.approx _ (sub x hx) _ (sub y hy) h).trans err
  · rw [one_mul]
    intro x hx nz z hz
    exact (by norm_num : (1:ℝ)/20000 ≤ 1).trans (sep _ (sub x hx) (ne x nz) _ hz)

end Image

theorem graph {s : Scales} (w : World s) (f : Frame s)
    {G : Type} [Group G] [Finite G] (φ : G →* f.Q) (inj : Function.Injective φ)
    (F : Finset G) (adm : Admissible F)
    (short : ∀ x ∈ F, φ x ∈ f.V.sets ((s.P:ℝ)^6))
    {m : ℕ} (sol : Layers.term (⊤ : Subgroup G) m = ⊥) (cost : (4:ℝ)^m ≤ s.P) :
    Nonempty (Image s F m) := by
  obtain ⟨a⟩ := w.amplified f
  obtain ⟨chart,move⟩ := Image.chart w f a φ inj short
  have size : log (Nat.card G) ≤ (s.P:ℝ) :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Nat.card_le_card_of_injective φ inj))).trans
      (f.volume.trans s.X_bound)
  have gen : Layers.Generating (wordBalls F) F 1 s.P :=
    ⟨size,zero_le_one,subset_ball le_rfl,adm.generates⟩
  obtain ⟨D,n,_,two,ctl,capt⟩ := Layers.central gen ⊤ sol (chart.nn 30)
    (Length.central_fit (by linarith only [s.P_large]) zero_le_one cost)
  obtain ⟨U,u,I,d,e,σ,χ,h⟩ := Columns.setting chart D two
  let : Fintype I := Fintype.ofSurjective e h.onto
  have : Nonempty I := a.ne.map e
  have displacement (g : G) (hg : g ∈ ball F ((s.P:ℝ)^300)) (ne : g ≠ 1) :
      (Fintype.card a.I:ℝ) ≤ (Diagonal.coord U (a.M (φ g)) - 1).frobeniusNorm^2 := by
    rw [frob_coord u]
    exact move g hg ne
  obtain ⟨nn,mass,inv,moved,vol,stop⟩ := movement h displacement adm sol cost
  refine ⟨⟨I,σ,h.toSystem.toAction.exactOn gen.short,
    (Nat.cast_le.mpr (Detection.card h)).trans chart.size,
    fun i => (Blocks.dim e i:ℝ)/Fintype.card a.I,nn,mass,inv,moved,vol,stop,?_⟩⟩
  intro Z sub j jc done
  exact Depth.compare size sol cost h ctl (fun x hx => capt x hx (mem_top x)) Z sub
    (closure (σ '' Z)) subset_closure jc done

end BabaiDiameter.LogLog.Depth
