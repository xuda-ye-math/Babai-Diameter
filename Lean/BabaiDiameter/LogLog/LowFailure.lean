import BabaiDiameter.LogLog.PowerPool

/-! Failure of the simultaneous tests supplies a large centralizer.
Double-count the commuting pairs and bound each fiber of the conjugation map
by the number of short differences centralizing the original element. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Low
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

theorem majority {G : Type} {n : ℕ} (A : Finset G) (ne : A.Nonempty)
    (P : G → Fin n → Prop)
    (many : ∀ g ∈ A, n < 2*(univ.filter (P g)).card) :
    ∃ i, A.card ≤ 2*(A.filter fun g => P g i).card := by
  by_contra! no
  have lo := sum_lt_sum_of_nonempty (s:=A) (f:=fun _ => n)
    (g:=fun g => 2*(univ.filter (P g)).card) ne many
  have hi := sum_le_sum (s:=univ) (g:=fun _ => A.card)
    (f:=fun i => 2*(A.filter fun g => P g i).card) (fun i _ => (no i).le)
  rw [sum_const,smul_eq_mul,← mul_sum] at lo
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n] at hi
  simp only [card_filter] at lo hi
  rw [sum_comm] at lo
  exact lo.not_ge hi

variable {G : Type} [Group G] {A : Finset G} {a : ℝ}

def commuters (A : Finset G) (a : ℝ) (x : G) :=
  (ball A (a+2)).filter (fun g => Commute g x)

theorem conjugate_count (ap : 0 ≤ a) (x z : G) (hz : z ∈ ball A a)
    {D : Finset G} (sub : D ⊆ A) (pass : ∀ g ∈ D, Commute x (g*z*g⁻¹)) :
    D.card ≤ (commuters A a x).card * (commuters A a z).card := by
  let p (g : G) := g*z*g⁻¹
  have inc : D.image p ⊆ commuters A a x := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    have len := (wordBalls A).conjugate zero_le_one ap (subset_ball le_rfl (sub hg)) hz
    exact mem_filter.mpr ⟨ball_mono (by linarith : (2:ℝ)*1+a ≤ a+2) len,(pass g hg).symm⟩
  have maps : Set.MapsTo p (D:Set G) (D.image p : Set G) :=
    fun _ h => mem_image_of_mem p h
  have cost (y : G) (hy : y ∈ D.image p) :
      (D.filter fun g => p g = y).card ≤ (commuters A a z).card := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    apply card_le_card_of_injOn (fun h => g⁻¹*h) _
      (fun _ _ _ _ eq => mul_left_cancel eq)
    intro h hh
    obtain ⟨hd,eq⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨?_,OneNear.difference eq.symm⟩
    exact ball_mono (by linarith : (1:ℝ)+1 ≤ a+2)
      (mem_ball_mul zero_le_one zero_le_one (mem_ball_inv (subset_ball le_rfl (sub hg)))
        (subset_ball le_rfl (sub hd)))
  rw [card_eq_sum_card_fiberwise maps]
  apply le_trans (sum_le_sum cost)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card inc)

theorem count_log (ne : A.Nonempty) (ap : 0 ≤ a) (x z : G)
    (small : A.card ≤ 2*((commuters A a x).card*(commuters A a z).card)) :
    log (A.card:ℝ) ≤ Screen.center (wordBalls A) (a+2) x + Screen.center (wordBalls A) (a+2) z + 1 := by
  have nn : 0 ≤ a+2 := by linarith
  have xp : 0 < ((commuters A a x).card:ℝ) := center_pos (wordBalls A) nn x
  have zp : 0 < ((commuters A a z).card:ℝ) := center_pos (wordBalls A) nn z
  have l := log_le_log (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_le.mpr small)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,log_mul (by norm_num) (by positivity),
    log_mul xp.ne' zp.ne'] at l
  change log (A.card:ℝ) ≤ log ((commuters A a x).card:ℝ) + log ((commuters A a z).card:ℝ) + 1
  linarith only [l,log_two_lt_d9]

theorem failure {G : Type} [Group G] [Fintype G] (A : Finset G)
    (ne : A.Nonempty) {r a : ℝ} (rp : 1 ≤ r) (ap : 0 ≤ a)
    (bad : ¬ Trace.LocalTests (wordBalls A) Trace.tests r (ball A a)) :
    ∃ z ∈ ball A (a+2), z ≠ 1 ∧ log (A.card:ℝ) ≤ 2*Screen.center (wordBalls A) (a+2) z + 1 := by
  unfold Trace.LocalTests at bad
  push Not at bad
  obtain ⟨x,hx,nx,z,hz,nz,fail⟩ := bad
  let P (g : G) (i : Fin Trace.tests) := Commute (x i) (g*z*g⁻¹)
  have many (g : G) (hg : g ∈ A) : Trace.tests < 2*(univ.filter (P g)).card := by
    let E := univ.filter fun i => ¬ P g i
    have few : (E.card:ℝ) < (Trace.tests:ℝ)/10^40 := by
      by_contra! le
      obtain ⟨i,hi,eq⟩ := fail g (subset_ball rp hg) E le
      exact (mem_filter.mp hi).2 (commutatorElement_eq_one_iff_mul_comm.mp eq)
    have count : (univ.filter (P g)).card + E.card = Trace.tests := by
      simpa only [card_univ,Fintype.card_fin] using card_filter_add_card_filter_not
        (s:=univ) (P g)
    have low : 2*E.card < Trace.tests := by
      exact_mod_cast (show 2*(E.card:ℝ) < Trace.tests by
        linarith only [few,Nat.cast_nonneg (α:=ℝ) E.card])
    omega
  obtain ⟨i,many'⟩ := majority A ne P many
  have c := conjugate_count ap (x i) z hz (filter_subset (fun g => P g i) A)
    (fun _ hg => (mem_filter.mp hg).2)
  have l := count_log ne ap (x i) z (many'.trans (Nat.mul_le_mul_left 2 c))
  have le : a ≤ a+2 := by linarith
  rcases le_total (Screen.center (wordBalls A) (a+2) (x i))
      (Screen.center (wordBalls A) (a+2) z) with t|t
  · exact ⟨z,ball_mono le hz,nz,by linarith only [l,t]⟩
  · exact ⟨x i,ball_mono le (hx i),nx i,by linarith only [l,t]⟩

end BabaiDiameter.LogLog.Low
