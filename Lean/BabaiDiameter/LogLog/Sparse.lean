import BabaiDiameter.LogLog.SparseInit

/-! Short tests for normal closures. Each round adds at most depth times
the orbit bound in new conjugates and doubles the reduced order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse
variable {s : Scales} {G : Type} [Group G] [Finite G]
  {V : BallSystem G} {A : Finset G} {m : ℕ}

namespace Setup

variable (h : Setup s V A m)
include h

variable {z : G} {T : Finset G}

omit [Finite G] in
theorem quotient (sz : z ∈ V.sets ((s.P:ℝ)^10)) (small : AllSmall s A z)
    {i : ℕ} (hi : i ≤ rounds s) {F : Finset G} (sub : F ⊆ ball A (s.W^5/10))
    (num : F.card ≤ rounds s + i*(depth s*m)) :
    ∃ R : Subgroup (span z F), ∃ _ : R.Normal, Group.IsSolvable R ∧
      Socle.Reduced (span z F ⧸ R) ∧ log (Nat.card (span z F ⧸ R)) ≤ s.ℓ^10*s.W^2 :=
  h.reduced _ (small F sub ((Nat.cast_le.mpr num).trans (count_fit h.large h.ml hi)))
    ((h.controlled sz sub).mono (pow_le_pow_right₀ s.P1 (by decide)))

theorem iterate (sz : z ∈ V.sets ((s.P:ℝ)^10)) (small : AllSmall s A z)
    (big : 2^rounds s ≤ T.card) (short : T ⊆ V.sets (rounds s*(s.P:ℝ)^11))
    {D : Finset G} (inc : D ⊆ ball A (rounds s:ℝ)) (num : D.card ≤ rounds s)
    (mem : (T:Set G) ⊆ span z D) (i : ℕ) (hi : i ≤ rounds s) :
    ∃ F : Finset G, F ⊆ ball A (s.W^5/10) ∧ F.card ≤ rounds s + i*(depth s*m) ∧
      (T:Set G) ⊆ span z F ∧ ∃ R : Subgroup (span z F), ∃ _ : R.Normal,
        Socle.Reduced (span z F ⧸ R) ∧ log (Nat.card (span z F ⧸ R)) ≤ s.ℓ^10*s.W^2 ∧
        2^i ≤ Nat.card (span z F ⧸ R) := by
  have base := inc.trans (ball_mono (Nat.cast_le (α:=ℝ) |>.mpr (rounds_fit s)))
  have init : (T:Set G) ⊆ stage A {z} (radius s) := by
    rw [← span_ball]
    exact mem.trans (span_mono z base)
  induction i with
  | zero =>
    have sub := base.trans (ball_mono (radius_fit s))
    have bound : D.card ≤ rounds s + 0*(depth s*m) := by simpa using num
    obtain ⟨R,n,_,red,size⟩ := h.quotient sz small hi sub bound
    exact ⟨D,sub,bound,mem,R,n,red,size,by rw [pow_zero]; exact Nat.card_pos⟩
  | succ i ih =>
    obtain ⟨F,sub,bound,p,R,n,red,size,lo⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨w,old,hw,nw,sw⟩ := collide big short init p size
    obtain ⟨H,t,c,esc⟩ := h.escape sz hw nw sw
    have inside := Finset.union_subset sub t
    have count : (F ∪ H).card ≤ rounds s + (i+1)*(depth s*m) := by
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add bound c)
    have le := span_mono z (Finset.subset_union_left (s₂:=H) (s₁:=F))
    obtain ⟨N,nN,sol,new,szN⟩ := h.quotient sz small hi inside count
    refine ⟨F ∪ H,inside,count,p.trans le,N,nN,new,szN,?_⟩
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 lo).trans (doubles le red old
      (esc _ (span_mono z Finset.subset_union_right) N nN sol))

theorem contradiction (nz : z ≠ 1) (sz : z ∈ V.sets ((s.P:ℝ)^10)) (small : AllSmall s A z) :
    False := by
  obtain ⟨F,inc,num,T,big,short,mem⟩ := h.initial nz sz small _ le_rfl
  obtain ⟨_,_,_,_,_,_,_,size,lo⟩ := h.iterate sz small big short inc num mem _ le_rfl
  exact (rounds_gt s size).not_ge lo

end Setup

end Sparse

variable {s : Scales} {e : Estimates}
    (ready : Exclude.Ready e s) (large : 10^600 ≤ s.q) (f : Frame s)
    {I : Type} [Fintype I] [DecidableEq I] {M : f.Q → Matrix I I ℂ}
    (data : Exclude.Data s f.V M)
    (ex : ∀ J : Subgroup f.Q, J.Normal →
      ((Small s.B J ∧ Controlled f.V ((s.P:ℝ)^30) J) ∨
        (∀ x ∈ J, x ∈ f.V.sets ((s.P:ℝ)^30))) → J = ⊥)
    {m : ℕ} (mp : 1 ≤ m) (ml : (m:ℝ) ≤ 10^501*s.W)
    (orb : ∀ (S : Finset f.Q) (x : f.Q), S ⊆ f.V.sets ((s.P:ℝ)^60) → x ∈ f.V.sets ((s.P:ℝ)^60) →
      ∃ F : Finset f.Q, F ⊆ ball S (m:ℝ) ∧ F.card < m ∧
        ∀ y ∈ f.V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
          ∀ g ∈ Subgroup.closure (S:Set f.Q), Commute y (g*x*g⁻¹))
    (A : Finset f.Q) (adm : Admissible A) (al : A ⊆ f.V.sets ((s.P:ℝ)^10))
include ready large data ex mp ml orb adm al

theorem sparse (z : f.Q) (nz : z ≠ 1) (sz : z ∈ f.V.sets ((s.P:ℝ)^10)) :
    ∃ F : Finset f.Q, F ⊆ ball A (s.W^5/10) ∧ (F.card:ℝ) ≤ s.W^5 ∧
      ¬ Small s.B (Subgroup.closure ((fun g => g*z*g⁻¹) '' (F:Set f.Q))) := by
  have h : Sparse.Setup s f.V A m :=
    ⟨large,⟨data.size,by positivity,al,adm.generates⟩,mp,ml,ex,orb,radical_size ready data⟩
  by_contra! no
  exact h.contradiction nz sz no

theorem kernel_test (L B : Subgroup f.Q) (_le : B ≤ L) (norm : L ≤ Subgroup.normalizer (B:Set f.Q))
    (sm : Small s.B B) {w : f.Q} (hw : w ∈ B) (sw : w ∈ f.V.sets ((s.P:ℝ)^10))
    (all : ∀ g ∈ ball A (2*s.W^5), g*w*g⁻¹ ∈ L) : w = 1 := by
  by_contra ne
  obtain ⟨F,sub,_,bad⟩ := sparse ready large f data ex mp ml orb A adm al w ne sw
  have wp := pow_nonneg s.Wp.le 5
  exact bad (Sparse.collect_small wp norm hw all
    (sub.trans (ball_mono (div_le_self wp (by norm_num)))) sm)

end BabaiDiameter.LogLog
