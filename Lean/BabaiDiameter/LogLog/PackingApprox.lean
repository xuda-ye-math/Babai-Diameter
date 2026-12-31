import BabaiDiameter.LogLog.PackingApproxWords

/-! In a derived relation the first coordinate vanishes, leaving a
permutation whose support is controlled by the accumulated defect. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical
namespace Approximation
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

theorem room {B M : ℝ} {k n : ℕ} (bp : 3 ≤ B) (le : k*2+1 ≤ n) (huge : B^n ≤ M) :
    B^k*(B^k+2) ≤ M := by
  have b : 1 ≤ B := by linarith
  have a := one_le_pow₀ (n:=k) b
  apply le_trans _ ((pow_le_pow_right₀ b le).trans huge)
  rw [pow_succ',pow_mul]
  linarith only [mul_le_mul_of_nonneg_right bp (sq_nonneg (B^k)),
    mul_le_mul_of_nonneg_right a (zero_le_one.trans a)]

theorem defect {L M n d : ℝ} (lp : 1 ≤ L) (fit : L*(L+2) ≤ M)
    (len : n ≤ L) (dn : 0 ≤ d) :
    (n+1)*(d/M)+d/M ≤ d/L := by
  have mp : 0 < M := lt_of_lt_of_le (by positivity) fit
  rw [← add_one_mul,← mul_div_assoc,div_le_div_iff₀ mp (by positivity)]
  have bound : L*(n+1+1) ≤ M := (mul_le_mul_of_nonneg_left
    (by linarith : n+1+1 ≤ L+2) (by positivity : 0 ≤ L)).trans fit
  exact (show (n+1+1)*d*L = d*(L*(n+1+1)) by ring).le.trans
    (mul_le_mul_of_nonneg_left bound dn)

theorem relation (V : BallSystem G) {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    {L M : ℝ} (lp : 1 ≤ L) (fit : L*(L+2) ≤ M)
    (p : G → Equiv.Perm I)
    (mul : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ((univ.filter fun i => p (h*g) i ≠ p h (p g i)).card:ℝ) ≤ (Fintype.card I:ℝ)/M)
    (u : G × Equiv.Perm I) (hu : u ∈ ball (paired V p) L)
    (term : u ∈ Layers.term (⊤ : Subgroup (G × Equiv.Perm I)) t) :
    distance u.2 1 ≤ (Fintype.card I:ℝ)/L := by
  have proj : u.1 = 1 := by
    have sub : (Layers.term (⊤ : Subgroup (G × Equiv.Perm I)) t).map
        (MonoidHom.fst G (Equiv.Perm I)) ≤ ⊥ := by
      rw [Layers.map]
      exact (Layers.mono le_top _).trans sol.le
    exact Subgroup.mem_bot.mp (sub ⟨u,term,rfl⟩)
  have m : L ≤ M :=
    (le_mul_of_one_le_right (zero_le_one.trans lp) (by linarith : 1 ≤ L+2)).trans fit
  obtain ⟨w,a,len,rfl⟩ := (mem_ball_iff (zero_le_one.trans lp)).mp hu
  have err := (words V p mul (lp.trans m) w a (len.trans m)).2
  rw [proj, symm] at err
  exact (triangle _ (p 1) _).trans ((add_le_add err
    (unit V p mul ((zero_le_one.trans lp).trans m))).trans
    (defect lp fit len (Nat.cast_nonneg _)))

end Approximation

theorem approximation {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) {t : ℕ} (sol : Layers.term (⊤ : Subgroup G) t = ⊥)
    {B M : ℝ} (bp : 10^30 ≤ B) (dep : (2:ℝ)^t ≤ B)
    (size : log (Fintype.card I) ≤ B) (huge : B^10000000 ≤ M)
    (p : G → Equiv.Perm I)
    (mul : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ((univ.filter fun i => p (h*g) i ≠ p h (p g i)).card:ℝ) ≤ (Fintype.card I:ℝ)/M) :
    log (((V.sets 2).image p).card:ℝ) ≤ 10^26*(Fintype.card I:ℝ) := by
  cases isEmpty_or_nonempty I with
  | inl emp =>
    have small : ((V.sets 2).image p).card ≤ 1 :=
      card_le_one.mpr (fun a _ b _ => Equiv.ext fun i => isEmptyElim i)
    exact (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast small)).trans (by positivity)
  | inr ne =>
    have fit := Approximation.room (by linarith only [bp] : 3 ≤ B)
      (by decide : 3000000*2+1 ≤ 10000000) huge
    have lp := one_le_pow₀ (n:=3000000) (by linarith only [bp] : 1 ≤ B)
    have non : (Approximation.paired V p).Nonempty :=
      (show (V.sets 2).Nonempty from ⟨1,V.one (by norm_num)⟩).image _
    have bound := permutations (MonoidHom.snd G (Equiv.Perm I))
      (Approximation.paired V p) non bp size dep (Approximation.relation V sol lp fit p mul)
    unfold Approximation.paired at bound
    rw [image_image] at bound
    exact bound

end BabaiDiameter.LogLog.Packing
