import BabaiDiameter.LogLog.DepthTreeSeeds

/-! Testing one sibling in a quotient, and stabilization of the bounded centralizer tests. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Real Layers
open scoped commutatorElement

namespace Tree
variable {G : Type} [Group G] {F : Finset G} {S : Set G} {P : ℝ} {m J i h : ℕ}

variable {C : Subgroup G}

theorem normal_test (T : Test F P h C) : C.Normal := by
  cases T with
  | start => infer_instance
  | further _ _ _ _ _ nk _ => exact nk

theorem sibling (T : Test F P h C) (L : Subgroup G) [L.Normal]
    (ctl : Controlled (wordBalls F) (P^10) L) :
    ∃ K : Subgroup G, Test F P (h+1) K ∧ ∀ A : Subgroup G, A ≤ K ↔ ⁅A,L⁆ ≤ C := by
  have : C.Normal := normal_test T
  let p := QuotientGroup.mk' C
  have ker : p.ker = C := QuotientGroup.ker_mk' C
  have : (L.map p).Normal := Normal.map inferInstance p (QuotientGroup.mk'_surjective C)
  let K := (centralizer (L.map p : Set _)).comap p
  have eq (x : G) : x ∈ K ↔ ∀ y ∈ L, ⁅x,y⁆ ∈ C := by
    change p x ∈ centralizer (L.map p : Set _) ↔ _
    rw [mem_centralizer_iff_commutator_eq_one']
    constructor
    · intro hx y hy
      rw [← ker, MonoidHom.mem_ker, map_commutatorElement]
      exact hx _ (show p y ∈ L.map p from ⟨y,hy,rfl⟩)
    · rintro hx _ ⟨y,hy,rfl⟩
      rw [← map_commutatorElement, ← MonoidHom.mem_ker, ker]
      exact hx y hy
  refine ⟨K, T.further L inferInstance ctl K inferInstance eq, ?_⟩
  intro A
  rw [commutator_le]
  exact ⟨fun sub x hx => (eq x).mp (sub hx), fun ok x hx => (eq x).mpr (ok x hx)⟩

def checks (F : Finset G) (S : Set G) (C : Subgroup G) (b : ℕ) (x : G) :=
  ∀ y ∈ conjugates F S b, ⁅x,y⁆ ∈ C

theorem upward {a b : ℕ} (ab : a ≤ b) :
    conjugates F S a ⊆ conjugates F S b := by
  rintro _ ⟨g,hg,x,hx,rfl⟩
  exact ⟨g,ball_mono (Nat.cast_le.mpr ab) hg,x,hx,rfl⟩

theorem stable (large : 10^10 ≤ P) (mp : 1 ≤ m) (ms : (m:ℝ) ≤ P)
    (test : Limit F P m J) (T : Test F P h C) (hj : h ≤ J)
    (short : S ⊆ (ball F (P^5) : Set G)) :
    ∃ b < m, ∀ x ∈ ball F (P^15), checks F S C b x → checks F S C (b+1) x := by
  have p : 1 ≤ P := le_trans (by exact_mod_cast mp : (1:ℝ) ≤ m) ms
  by_contra! no
  have fail (i : Fin m) : ∃ x y : G, x ∈ ball F (P^15) ∧ y ∈ conjugates F S (i.val+1) ∧
      checks F S C i.val x ∧ ⁅x,y⁆ ∉ C := by
    obtain ⟨x,hx,ok,fail⟩ := no i.val i.isLt
    unfold checks at fail
    push Not at fail
    obtain ⟨y,hy,bad⟩ := fail
    exact ⟨x,y,hx,hy,ok,bad⟩
  choose x y bad using fail
  apply test h hj C T (fun i => x i.rev) (fun i => y i.rev)
  · intro i
    obtain ⟨hx,hy,_⟩ := bad i.rev
    refine ⟨ball_mono (pow_le_pow_right₀ p (by decide : 15 ≤ 16)) hx, ?_⟩
    obtain ⟨g,hg,a,ha,eq⟩ := upward i.rev.isLt hy
    rw [← eq]
    apply ball_mono _ ((wordBalls F).conjugate (Nat.cast_nonneg _) (by positivity : 0 ≤ P^5)
      hg (short ha))
    have lo : P ≤ P^5 := by simpa using pow_le_pow_right₀ p (by decide : 1 ≤ 5)
    linarith only [lo, ms, show 0 ≤ P^5 by positivity, pow_le_pow_right₀ p (by decide : 6 ≤ 16),
      mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ P^5)]
  · exact fun i => (bad i.rev).2.2.2
  · intro i k ik
    have lt : k.rev.val < i.rev.val := Fin.rev_lt_rev.mpr ik
    exact (bad i.rev).2.2.1 _ (upward lt (bad k.rev).2.1)

theorem letter [C.Normal] {b : ℕ} {z t : G} (ok : checks F S C (b+1) z)
    (ht : t⁻¹ ∈ ball F 1) : checks F S C b (t*z*t⁻¹) := by
  rintro _ ⟨g,hg,a,ha,rfl⟩
  have mem : t⁻¹*g ∈ ball F ((b+1:ℕ):ℝ) := by
    rw [Nat.cast_succ,add_comm]
    exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) ht hg
  have good := Normal.conj_mem _ (ok _ ⟨t⁻¹*g,mem,a,ha,rfl⟩) t
  have eq (u v : G) : t*⁅u,v⁆*t⁻¹ = ⁅t*u*t⁻¹,t*v*t⁻¹⁆ :=
    map_commutatorElement (MulAut.conj t) u v
  rw [eq,show t*(t⁻¹*g*a*(t⁻¹*g)⁻¹)*t⁻¹ = g*a*g⁻¹ by group] at good
  exact good

theorem conjugate [C.Normal] (large : 10^10 ≤ P) {b : ℕ}
    (fixed : ∀ x ∈ ball F (P^15), checks F S C b x → checks F S C (b+1) x)
    {z g : G} (hz : z ∈ ball F (P^5)) (ok : checks F S C b z)
    (hg : g ∈ ball F (⌈2*P^5⌉₊:ℝ)) : checks F S C b (g*z*g⁻¹) := by
  have p : 1 ≤ P := by linarith
  have fit : 2*(⌈2*P^5⌉₊:ℝ)+P^5 ≤ P^15 := by
    linarith only [ceil_cost large, show 0 ≤ P^5 by positivity,
      pow_le_pow_right₀ p (by decide : 6 ≤ 15),
      mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ P^5)]
  obtain ⟨w,letters,len,rfl⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp hg
  clear hg
  induction w with
  | nil => simpa using ok
  | cons t w ih =>
    rw [List.forall_mem_cons] at letters
    rw [List.length_cons,Nat.cast_succ] at len
    have hl : (w.length : ℝ) ≤ (⌈2*P^5⌉₊:ℝ) := by linarith
    have small : w.prod ∈ ball F (⌈2*P^5⌉₊:ℝ) :=
      (mem_ball_iff (Nat.cast_nonneg _)).mpr ⟨w,letters.2,hl,rfl⟩
    have cost := ball_mono fit ((wordBalls F).conjugate
      (Nat.cast_nonneg _) (by positivity : 0 ≤ P^5) small hz)
    have step := fixed _ cost (ih letters.2 hl)
    have short : t⁻¹ ∈ ball F 1 := letters.1.elim
      (fun h => mem_ball_inv (subset_ball le_rfl h)) (fun h => subset_ball le_rfl h)
    simpa only [List.prod_cons,mul_inv_rev,mul_assoc] using letter step short

variable [Finite G]

theorem replace (gen : closure (F : Set G) = ⊤)
    (large : 10^10 ≤ P) (size : log (Nat.card G) ≤ P^5)
    (mp : 1 ≤ m) (ms : (m:ℝ) ≤ P) (j : (4:ℝ)^J ≤ P)
    (test : Limit F P m J) (T : Test F P h C) (hj : h ≤ J)
    (short : S ⊆ (ball F (P^5) : Set G))
    (initial : ∀ x ∈ S, checks F S C m x) :
    ⁅normalClosure S,normalClosure S⁆ ≤ C := by
  have : C.Normal := normal_test T
  obtain ⟨b,bm,fixed⟩ := stable large mp ms test T hj short
  have pairs : ⁅normalClosure S,closure S⁆ ≤ C := by
    rw [← short_normal_generation gen S size]
    apply Layers.test
    rintro _ ⟨g,hg,x,hx,rfl⟩ y hy
    have start : checks F S C b x := fun z hz => initial x hx z (upward bm.le hz)
    exact conjugate large fixed (short hx) start hg y ⟨1,one_ball _ _,y,hy,by simp⟩
  have cost : Controlled (wordBalls F) (P^10) (normalClosure S) :=
    controlled gen large size j (Nat.zero_le _) short
  obtain ⟨K,TK,iffK⟩ := sibling T (normalClosure S) cost
  have : K.Normal := normal_test TK
  rw [commutator_comm, ← iffK] at pairs
  exact (iffK _).mp (normalClosure_le_normal (fun _ hx => pairs (subset_closure hx)))

end Tree
end BabaiDiameter.LogLog.Depth
