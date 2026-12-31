import BabaiDiameter.LogLog.SocleLiftFactors

/-! Uniform short generation of the large-factor residual.
First lift the socle in any small reduced quotient. Then apply the same construction
after taking the residual quotient and dividing out its soluble radical. -/
set_option autoImplicit false

noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped commutatorElement

namespace SocleLift

def stage (a : ℕ) := 17 + 7 + exponent + a

theorem budget {Z s : ℝ} (lo : 2 ≤ Z) (sn : 0 ≤ s) (a : ℕ) :
    3 * (40000 * Z^7 * Z^exponent * (s * Z^a)) ≤ s * Z^(stage a) := by
  have c : (120000:ℝ) ≤ Z^17 :=
    (by norm_num : (120000:ℝ) ≤ 2^17).trans (pow_le_pow_left₀ (by norm_num) lo _)
  unfold stage
  rw [pow_add,pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_right c
    (show 0 ≤ Z^7 * Z^exponent * (s * Z^a) by positivity)]

theorem reduced {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{0} C) (c : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) :
    ∃ m : ℕ, ∀ {J F : Type} [Group J] [Finite J] [Group F] [Finite F]
      {V : BallSystem J} {S : Finset J} {s Z : ℝ},
      2 ≤ Z → Generating V S s Z → ∀ φ : J →* F, Function.Surjective φ →
      Socle.Reduced F → Small (factorLimit Z) (⊤ : Subgroup F) →
      (∀ D : Subgroup J, ⁅D,D⁆ = D → D ≤ φ.ker → Retention.Hold V (s*Z^m) D φ.ker) ∧
      ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets (s*Z^m), φ y = x := by
  obtain ⟨a,base⟩ := socle_base degree c outer
  refine ⟨stage a,?_⟩
  intro J F _ _ _ _ V S s Z lo g φ onto red sm
  obtain ⟨A,n,ctl,img,keep⟩ := base lo g φ onto red
  have sn := g.pos
  obtain ⟨ck,ls⟩ := lift lo g.size (by positivity) ctl φ img red sm
  have cost := budget lo sn a
  refine ⟨fun D d k => ⟨_,inferInstance,le_inf k (keep D d k),inf_le_left,ck.mono cost⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,eq⟩ := ls x hx
  exact ⟨y,V.mono ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 3)).trans cost) hy,eq⟩

def total (m : ℕ) := 4 * 10^7 + (3 + (m + 4))

theorem cost {Z s : ℝ} (lo : 2 ≤ Z) (sn : 0 ≤ s) (m : ℕ) :
    Length.stretch (Z^4) * (s*Z^m + 6*Z^4*s) ≤ s*Z^(total m) := by
  have b : 1 ≤ Z := by linarith
  have u : Z^m ≤ Z^(m+4) := pow_le_pow_right₀ b (by omega)
  have v : Z^4 ≤ Z^(m+4) := pow_le_pow_right₀ b (by omega)
  have t : (7:ℝ) ≤ Z^3 :=
    (by norm_num : (7:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) lo _)
  have w : s*Z^m + 6*Z^4*s ≤ s*(Z^3*Z^(m+4)) := by
    linarith only [mul_le_mul_of_nonneg_left u sn,mul_le_mul_of_nonneg_left v sn,
      mul_le_mul_of_nonneg_right t (show 0 ≤ s*Z^(m+4) by positivity)]
  refine (mul_le_mul_of_nonneg_left w
    (show 0 ≤ Length.stretch (Z^4) by unfold Length.stretch; positivity)).trans_eq ?_
  unfold Length.stretch total
  rw [pow_add Z (4*10^7),pow_mul Z 4,pow_add Z 3]
  ring

end SocleLift

theorem generation {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{0} C) (c : 1 ≤ C)
    (outer : Passes.OuterIndex.{0} b) :
    ∃ n : ℕ, ∀ {J : Type} [Group J] [Finite J] {V : BallSystem J} {S : Finset J} {s Z : ℝ},
      2 ≤ Z → Generating V S s Z →
      Controlled V (s*Z^n) (residual (factorLimit Z) (⊤ : Subgroup J)) ∧
      ∀ {F : Type} [Group F] [Finite F] (φ : J →* F), Function.Surjective φ →
      Socle.Reduced F → Small (factorLimit Z) (⊤ : Subgroup F) →
      ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets (s*Z^n), φ y = x := by
  obtain ⟨m,stage⟩ := SocleLift.reduced degree c outer
  refine ⟨SocleLift.total m,?_⟩
  intro J _ _ V S s Z lo g
  have b : 1 ≤ Z := by linarith
  constructor
  · let D := residual (factorLimit Z) (⊤ : Subgroup J)
    let p := QuotientGroup.mk' D
    have d : ⁅D,D⁆ = D := (deep_residual _ _).perfect
    obtain ⟨R,nR,sol,r⟩ := Socle.radical (J ⧸ D)
    let ψ := QuotientGroup.mk' R
    let φ := ψ.comp p
    have sur : Function.Surjective p := QuotientGroup.mk'_surjective D
    have onto : Function.Surjective φ := (QuotientGroup.mk'_surjective R).comp sur
    have sm := (residual_quotient (G:=J) (factorLimit Z)).onto ψ (QuotientGroup.mk'_surjective R)
    have k : φ.ker = R.comap p := by
      change (QuotientGroup.mk' R).ker.comap p = R.comap p
      rw [QuotientGroup.ker_mk']
    have u : D ≤ φ.ker := by
      rw [k]
      exact (QuotientGroup.ker_mk' D).ge.trans (ker_le_comap p R)
    have h := (stage lo g φ onto r sm).1 D d u
    rw [k] at h
    have hi : 2 ≤ log (Z^4) := by
      rw [log_pow]
      push_cast
      linarith only [Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) lo)]
    have gx : Generating V S s (Z^4) :=
      ⟨g.size.trans (le_self_pow₀ b (by decide)),g.pos,g.short,g.gen⟩
    have sn := g.pos
    obtain ⟨N,_,u,v,ctl⟩ := InnerKernel.soluble gx (InnerKernel.size_quotient sur gx.size)
      (one_le_pow₀ b) hi d h (by positivity)
    have eq : N = D := le_antisymm (v.trans (QuotientGroup.ker_mk' D).le) u
    rw [eq] at ctl
    exact ctl.mono (SocleLift.cost lo sn m)
  · intro F _ _ φ onto r sm x hx
    obtain ⟨y,hy,e⟩ := (stage lo g φ onto r sm).2 x hx
    have hm : m ≤ SocleLift.total m := by unfold SocleLift.total; omega
    exact ⟨y,V.mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b hm) g.pos) hy,e⟩

end BabaiDiameter.LogLog
