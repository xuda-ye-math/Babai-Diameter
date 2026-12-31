import BabaiDiameter.LogLog.PrimePowersEigenspace

/-! Powers in a representation over an algebraically closed field.
The kernel of a twisting character acts on each eigenspace. Passing to that
kernel costs precisely the factor in the dimension estimate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.PrimePowers
open Module Module.End Subgroup

universe u v w

variable {G : Type u} {V : Type v} {K : Type w}
  [Group G] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {p : ℕ} [hp : Fact p.Prime]

theorem char_power (ρ : G →* End K V) (pg : IsPGroup p G) (hp0 : (p : K) = 0)
    {s : ℕ} (dim : finrank K V ≤ p ^ s) (x : G) : ρ (x ^ (p ^ s)) = 1 := by
  nontriviality V
  have : CharP (End K V) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap K (End K V)) hp0)
  obtain ⟨k,hk⟩ := isPGroup_iff_pow_pow_eq_one.mp pg x
  have nil : (ρ x - 1) ^ (p ^ k) = 0 := by
    rw [sub_pow_char_pow_of_commute p k (Commute.one_right _),← map_pow,hk,map_one,one_pow,sub_self]
  have eq : (ρ x - 1) ^ (p ^ s) = 0 := by
    rw [← LinearMap.ker_eq_top,ker_pow_eq_ker_pow_finrank_of_le dim]
    exact top_unique ((LinearMap.ker_eq_top.mpr nil).ge.trans (ker_pow_le_ker_pow_finrank _ _))
  rwa [sub_pow_char_pow_of_commute p s (Commute.one_right _),← map_pow,one_pow,sub_eq_zero] at eq

omit [FiniteDimensional K V] hp in
theorem semisimple (ρ : G →* End K V) (pg : IsPGroup p G) (hp0 : (p : K) ≠ 0)
    (x : G) : (ρ x).IsSemisimple := by
  obtain ⟨k,hk⟩ := isPGroup_iff_pow_pow_eq_one.mp pg x
  have nz : ((p^k:ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp0
  apply isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.mpr nz).squarefree
  rw [map_sub,map_pow,Polynomial.aeval_X,map_one,← map_pow,hk,map_one,sub_self]

theorem twist_order [Finite G] {χ : G →* Kˣ} (pg : IsPGroup p G) :
    ∃ b : ℕ, Nat.card χ.range = p ^ b ∧ ∀ g : G, g ^ (p ^ b) ∈ χ.ker := by
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp (pg.of_surjective _ χ.rangeRestrict_surjective)
  refine ⟨b,hb,fun g => ?_⟩
  rw [MonoidHom.mem_ker, map_pow,← hb]
  exact congrArg Subtype.val (pow_card_eq_one' (x:=χ.rangeRestrict g))

private theorem exponent_split {d b s : ℕ} (hd : 0 < d)
    (hdim : p ^ b * d ≤ p ^ s) : b ≤ s ∧ d ≤ p ^ (s - b) := by
  have hbs := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    ((Nat.le_mul_of_pos_right _ hd).trans hdim)
  refine ⟨hbs,Nat.le_of_mul_le_mul_left ?_ (pow_pos hp.out.pos b)⟩
  rw [← pow_add,Nat.add_sub_of_le hbs]
  exact hdim

omit [FiniteDimensional K V] in
private theorem restrict_commute {ρ : G →* End K V} {x : G} {χ : G →* Kˣ}
    (tw : ∀ g v, ρ x (ρ g v) = (χ g : K) • ρ g (ρ x v)) {μ : K}
    {a c : χ.ker} (comm : Commute (eigen_restriction ρ tw μ a) (eigen_restriction ρ tw μ c)) :
    (ρ x).eigenspace μ ≤ LinearMap.eqLocus (ρ a.val * ρ c.val) (ρ c.val * ρ a.val) := by
  intro v hv
  exact congrArg Subtype.val (LinearMap.congr_fun comm.eq (⟨v,hv⟩ : (ρ x).eigenspace μ))

private theorem split_induction [IsAlgClosed K] (hp0 : (p : K) ≠ 0)
    (n : ℕ) : ∀ {H : Type u} [Group H] [Finite H] {W : Type v} [AddCommGroup W]
      [Module K W] [FiniteDimensional K W] (σ : H →* End K W), IsPGroup p H →
      ∀ s : ℕ, finrank K W = n → n ≤ p ^ s → ∀ a c : H,
      Commute (σ (a ^ (p ^ s))) (σ (c ^ (p ^ s))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H gh fh W aw mw fw σ pg s hd hs a c
    rcases subsingleton_or_nontrivial W with trivial | active
    · exact Subsingleton.elim _ _
    by_cases all : scalar σ = ⊤
    · exact commute_of_scalar σ (by rw [all]; trivial) _
    obtain ⟨x,χ,out,tw⟩ := projective_twist σ pg all
    obtain ⟨b,hb,ker⟩ := twist_order (χ:=χ) pg
    apply LinearMap.eqLocus_eq_top.mp
    apply top_unique
    rw [← (semisimple σ pg hp0 x).iSup_eigenspace_eq_top]
    apply iSup_le
    intro μ
    by_cases bot : (σ x).eigenspace μ = ⊥
    · rw [bot]; exact bot_le
    have nz := eigen_ne σ bot
    have less := (Submodule.finrank_lt (eigen_proper σ out nz)).trans_eq hd
    have bound := (eigen_rank σ tw nz).trans (hd.le.trans hs)
    rw [hb] at bound
    obtain ⟨hbs,small⟩ := exponent_split
      (finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr bot)) bound
    let lift (g : H) : χ.ker := ⟨g ^ (p ^ b),ker g⟩
    have agree := ih _ less (eigen_restriction σ tw μ) (pg.to_subgroup _) (s-b) rfl
      small (lift a) (lift c)
    have eq (g : H) : (↑(lift g ^ (p ^ (s-b))) : H) = g ^ (p ^ s) := by
      change (g ^ (p ^ b)) ^ (p ^ (s-b)) = g ^ (p ^ s)
      rw [← pow_mul,← pow_add,Nat.add_sub_of_le hbs]
    have sub := restrict_commute tw agree
    rw [eq,eq] at sub
    exact sub

theorem powers_commute [Finite G] [IsAlgClosed K] (ρ : G →* End K V)
    (pg : IsPGroup p G) {s : ℕ} (dim : finrank K V ≤ p ^ s) (x y : G) :
    Commute (ρ (x ^ (p ^ s))) (ρ (y ^ (p ^ s))) := by
  by_cases h : (p : K) = 0
  · rw [char_power ρ pg h dim x]
    exact Commute.one_left _
  exact split_induction h _ ρ pg s rfl dim x y

end BabaiDiameter.LogLog.PrimePowers
