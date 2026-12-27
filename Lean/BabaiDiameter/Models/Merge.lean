import BabaiDiameter.Models.Commutators
import BabaiDiameter.Foundations.Balls
import BabaiDiameter.Foundations.Conjugates

/-! Word length and error accounting for a balanced tree of nontrivial commutators. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Finset
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {A : Finset G} {U : UnitaryAction G I} {ι : Type*} {E : ι → Matrix I I ℂ}
  {H K L R b : ℝ} {j : ℕ}

/-- A common short conjugator bound and a family of approximately invariant
idempotents. The index type need not be finite or inhabited. -/
structure MergeData (A : Finset G) (U : UnitaryAction G I) (E : ι → Matrix I I ℂ)
    (H K L : ℝ) : Prop where
  hp : 0 ≤ H
  fits : H ≤ K
  lp : 0 ≤ L
  conjugate : ∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ g ∈ ball A H, ⁅x,g*y*g⁻¹⁆ ≠ 1
  idem : ∀ i, E i * E i = E i
  contractive : ∀ i, ‖E i‖ ≤ 1
  almost : ∀ i, ∀ x ∈ ball A K, U.leak (E i) x ≤ L

noncomputable def mergeRadius (H R : ℝ) (j : ℕ) : ℝ := 4^j * (R + 2*H) - 2*H

noncomputable def mergeError (L b : ℝ) (j : ℕ) : ℝ := 4^j * (b + 8*L) - 8*L

theorem mergeRadius_mono (hp : 0 ≤ H) (rp : 0 ≤ R) : Monotone (mergeRadius H R) := by
  intro i j le
  unfold mergeRadius
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 4) le) (by positivity : 0 ≤ R + 2*H)) _

theorem mergeRadius_step (H R : ℝ) (j : ℕ) :
    4 * mergeRadius H R j + 4 * H ≤ mergeRadius H R (j+1) + (-2 * H) := by
  unfold mergeRadius
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem commutator_word {x y g : G} (hp : 0 ≤ H) (rp : 0 ≤ R)
    (hx : x ∈ ball A R) (hy : y ∈ ball A R) (hg : g ∈ ball A H) :
    ⁅x,g*y*g⁻¹⁆ ∈ ball A (4*R + 4*H) := by
  have z := (wordBalls A).conjugate hp rp hg hy
  exact ball_mono (by linarith : 2*R+2*(2*H+R) ≤ 4*R+4*H)
    ((wordBalls A).commutator rp (by positivity) hx z)

namespace MergeData
variable (h : MergeData A U E H K L)
include h

theorem merge {x y : G} (rp : 0 ≤ R) (fit : R ≤ K)
    (hx : x ∈ ball A R) (hy : y ∈ ball A R) (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ g ∈ ball A H, ⁅x,g*y*g⁻¹⁆ ≠ 1 ∧ ⁅x,g*y*g⁻¹⁆ ∈ ball A (4*R + 4*H) ∧
      ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
        U.motion (E i) ⁅x,g*y*g⁻¹⁆ ≤
          2 * U.defect (E i) x z * U.defect (E i) y w + 24*L := by
  obtain ⟨g,hg,ne⟩ := h.conjugate x y nx ny
  exact ⟨g,hg,ne,commutator_word h.hp rp hx hy hg,
    fun i z w hz hw => U.motion_merge _ x y g z w (h.idem i) (h.contractive i) hz hw
      (h.almost i _ (ball_mono fit hx)) (h.almost i _ (ball_mono fit hy))
      (h.almost i _ (ball_mono h.fits hg))⟩

theorem balanced (rp : 0 ≤ R) (bp : 0 ≤ b) (fit : mergeRadius H R j ≤ K)
    (T : Finset ι) (ne : T.Nonempty) (num : T.card ≤ 2^j)
    (start : ∀ i ∈ T, ∃ x ∈ ball A R, x ≠ 1 ∧ U.motion (E i) x ≤ b) :
    ∃ x ∈ ball A (mergeRadius H R j), x ≠ 1 ∧ ∀ i ∈ T, U.motion (E i) x ≤ mergeError L b j := by
  classical
  have lp := h.lp
  have hp := h.hp
  induction j generalizing T with
  | zero =>
    obtain ⟨i,hi⟩ := ne
    obtain ⟨x,hx,nx,close⟩ := start _ hi
    refine ⟨x,by simpa [mergeRadius] using hx,nx,?_⟩
    intro a ha
    have eq := card_le_one.mp num a ha i hi
    subst a
    simpa [mergeError] using close
  | succ j ih =>
    have mono := mergeRadius_mono hp rp (Nat.le_succ j)
    have fit' := mono.trans fit
    by_cases small : T.card ≤ 2^j
    · obtain ⟨x,hx,nx,close⟩ := ih fit' T ne small start
      refine ⟨x,ball_mono mono hx,nx,fun i hi => (close i hi).trans ?_⟩
      unfold mergeError
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ _)) (by positivity : 0 ≤ b + 8 * L)) _
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (le_of_not_ge small)
    have diff := card_sdiff_of_subset sub
    rw [pow_succ] at num
    obtain ⟨x,hx,nx,fx⟩ := ih fit' S (Finset.card_pos.mp (by rw [card]; positivity)) card.le
      (fun i hi => start i (sub hi))
    obtain ⟨y,hy,ny,fy⟩ := ih fit' (T \ S) (Finset.card_pos.mp (by omega)) (by omega)
      (fun i hi => start i (sdiff_subset hi))
    have pos : 0 ≤ mergeRadius H R j := by
      have hh := mergeRadius_mono hp rp (Nat.zero_le j)
      simpa [mergeRadius] using (le_trans (by simp [mergeRadius,rp] : 0 ≤ mergeRadius H R 0) hh)
    obtain ⟨g,_,nonzero,word,est⟩ := h.merge pos fit' hx hy nx ny
    refine ⟨_,ball_mono ((mergeRadius_step H R j).trans (by linarith)) word,nonzero,?_⟩
    intro i hi
    apply (est i 1 1 norm_one norm_one).trans
    have bound : 2 * U.defect (E i) x 1 * U.defect (E i) y 1 ≤ 4 * mergeError L b j := by
      have dx : 0 ≤ U.defect (E i) x 1 := norm_nonneg _
      have dy : 0 ≤ U.defect (E i) y 1 := norm_nonneg _
      by_cases hs : i ∈ S
      · have m := mul_le_mul_of_nonneg_left (U.defect_le (E i) y 1 (h.contractive i) norm_one) dx
        have f := fx i hs
        unfold UnitaryAction.motion at f
        linarith only [m,f]
      · have m := mul_le_mul_of_nonneg_right (U.defect_le (E i) x 1 (h.contractive i) norm_one) dy
        have f := fy i (mem_sdiff.mpr ⟨hi,hs⟩)
        unfold UnitaryAction.motion at f
        linarith only [m,f]
    apply (add_le_add_left bound (24 * L)).trans
    unfold mergeError
    rw [pow_succ]
    exact le_of_eq (by ring)

end MergeData
end BabaiDiameter
