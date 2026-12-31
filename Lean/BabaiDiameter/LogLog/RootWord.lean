import BabaiDiameter.LogLog.RootWordMerge

/-! The commutator tree produces a single nonidentity word which has
small motion on every almost invariant projection of the given rank. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Vtlean.NonVN Matrix Real
open scoped Classical commutatorElement

namespace RootWord

private theorem precision {s : Scales} {r : ℕ} (lo : 100 ≤ r) (hi : (r:ℝ)^5 ≤ s.W) :
    31*(1/(s.P:ℝ)^2) ≤ (1/(r:ℝ))^2 := by
  have h : 100 ≤ (r:ℝ) := by exact_mod_cast lo
  have rp : 0 < (r:ℝ) := by linarith
  have pp := s.Pp
  have b : 100*(r:ℝ) ≤ (s.P:ℝ) := calc
    _ ≤ (r:ℝ)^2 := by nlinarith only [h,rp]
    _ ≤ (r:ℝ)^5 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ s.W := hi
    _ ≤ _ := s.W_le_P
  have bound := pow_le_pow_left₀ (by positivity) b 2
  field_simp
  nlinarith only [bound,sq_nonneg (r:ℝ)]

private theorem improve {x y v w d : ℝ} (dp : 0 < d) (ds : d ≤ 1/100)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (vp : 0 ≤ v) (xs : x ≤ 2) (ys : y ≤ 2)
    (first : v ≤ 2*x*y+d^2) (second : w ≤ 2*v*v+d^2)
    (close : x ≤ d ∨ y ≤ d) : w ≤ d := by
  have h : x*y ≤ 2*d := by
    rcases close with h|h
    · rw [mul_comm]
      exact mul_le_mul ys h xp (by norm_num)
    exact mul_le_mul xs h yp (by norm_num)
  have small : v ≤ 5*d := by nlinarith only [h,first,dp,ds]
  have sq := pow_le_pow_left₀ vp small 2
  nlinarith only [second,sq,dp,ds]

end RootWord

theorem root_word {s : Scales} (large : 10^600 ≤ s.q)
    {G : Type} [Group G] [Finite G] [Nontrivial G] (F : Finset G) (adm : Admissible F)
    (deep : Deep s.B (⊤ : Subgroup G)) (size : log (Nat.card G) ≤ s.a.Y)
    {r : ℕ} (lo : 100 ≤ r) (hi : (r:ℝ)^5 ≤ s.W)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : G → Matrix I I ℂ)
    (model : LocalModel (ball F ((s.P:ℝ)^100)) (1/(s.P:ℝ)^100) M) :
    ∃ w ∈ ball F (s.P:ℝ), w ≠ 1 ∧ ∀ E : Matrix I I ℂ,
      IsStarProjection E → E.rank ≤ 2*r →
      (∀ z ∈ ball F (s.P:ℝ), (E*M z-M z*E).opNorm ≤ 1/(s.P:ℝ)^2) →
      ((1-M w)*E).opNorm ≤ 1/(r:ℝ) := by
  obtain ⟨w,hw,nw,tree⟩ := root_tree large F adm deep size
  refine ⟨w,hw,nw,?_⟩
  intro E proj rank leak
  let P := (s.P:ℝ)
  let L := 1/P^2
  let ε := 1/P^100
  let d := 1/(r:ℝ)
  let f (z : G) := ((1-M z)*E).opNorm
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have pp : 0 < P := s.Pp
  have lp : 0 ≤ L := by unfold L; positivity
  have dp : 0 < d := by unfold d; positivity
  have ds : d ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lo)
  have prec : 31*L ≤ d^2 := RootWord.precision lo hi
  have el : ε ≤ L :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ s.P1 (by decide))
  have fit : 8*P ≤ P^100 := calc
    _ ≤ P^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by unfold P; linarith only [s.P_large]) pp.le
    _ ≤ _ := pow_le_pow_right₀ s.P1 (by decide)
  have sub : ball F P ⊆ ball F (P^100) := ball_mono ((by linarith : P ≤ 8*P).trans fit)
  have bound (x : G) (hx : x ∈ ball F P) : f x ≤ 2 := by
    apply (opNorm_mul_le_left _ proj.opNorm_le_one).trans
    apply (opNorm_sub_le _ _).trans
    linarith only [opNorm_one_le (𝕜:=ℂ) (n:=I),model.norm_le (sub hx)]
  have step (x : G) (hx : x ∈ ball F P) (y : G) (hy : y ∈ ball F P)
      (g : G) (hg : g ∈ ball F P) : f ⁅x,g*y*g⁻¹⁆ ≤ 2*f x*f y + d^2 := by
    apply (RootWord.merge model pp.le sub (ball_mono fit) proj leak hx hy hg).trans
    change 2*f x*f y + 24*L + 7*ε ≤ _
    linarith only [el,prec]
  apply tree (fun z => f z ≤ d)
  · intro x hx y hy g hg h hh v hv
    exact RootWord.improve dp ds (opNorm_nonneg _) (opNorm_nonneg _) (opNorm_nonneg _)
      (bound _ hx) (bound _ hy) (step x hx y hy g hg) (step v hv v hv h hh)
  intro u hu _
  have short (i : Fin s.a.Y) : u i ∈ ball F P := ball_mono s.Y_bound (hu i)
  obtain ⟨i,j,ne,close⟩ := RootWord.collision lo hi proj rank (fun i => M (u i))
    (fun i => model.norm_le (sub (short i)))
  have hd : (u i)⁻¹*u j ∈ ball F (P^100) :=
    ball_mono ((by linarith : P+P ≤ 8*P).trans fit)
      (mem_ball_mul pp.le pp.le (mem_ball_inv (short i)) (short j))
  refine ⟨i,j,ne,(RootWord.difference model proj (sub (short i)) (sub (short j)) hd
    (leak _ (short i)) (leak _ (short j)) close).trans ?_⟩
  have half : 1/(2*(r:ℝ)) = d/2 := by unfold d; ring
  change 1/(2*(r:ℝ)) + 2*L + ε ≤ d
  nlinarith only [half,el,prec,lp,dp,ds]

end BabaiDiameter.LogLog
