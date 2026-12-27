import BabaiDiameter.RankMetric.Transport
import BabaiDiameter.ClassSize.Extend

/-! Separation of the identity and an operator far from one conjugate. -/
set_option autoImplicit false
namespace BabaiDiameter.RankMetric
open Module ClassSize
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  {ρ : H →* (V ≃ₗ[K] V)} {A : End K V} {R : ℝ}

def line (A : End K V) (a b : K) := a • (1 : End K V) + b • A

def Apart (A : End K V) (R : ℝ) : Prop :=
  ∀ a b : K, (a,b) ≠ 0 → 4*R ≤ rk (line A a b)

theorem pair_rank [FiniteDimensional K V] (fit : 4*R ≤ finrank K V)
    {g : H} (far : 8*R ≤ rk (twist ρ g A - A)) : Apart A R := by
  intro a b ne
  by_cases z : b = 0
  · have na : a ≠ 0 := fun h => ne (by rw [h,z]; rfl)
    rwa [line,z,zero_smul,add_zero,scale _ na,identity]
  have bd := sub (twist ρ g (line A a b)) (line A a b)
  rw [rk_twist,line,twist_sum,twist_scale,twist_one,twist_scale,add_sub_add_left_eq_sub,
    ← smul_sub,scale _ z] at bd
  unfold line
  linarith only [bd,far]

theorem Apart.equal (sep : Apart A R) {a b c d : K}
    (lt : rk (line A a b - line A c d) < 4*R) : a = c ∧ b = d := by
  have e : line A a b - line A c d = line A (a-c) (b-d) := by
    rw [line,line,line,sub_smul,sub_smul]
    abel
  rw [e] at lt
  have he : (a-c,b-d) = 0 := by_contra fun no => lt.not_ge (sep _ _ no)
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst he),sub_eq_zero.mp (congrArg Prod.snd he)⟩

theorem outside (sep : Apart A R) (pos : 0 ≤ R)
    {B : End K V} (miss : ∀ a b, R ≤ rk (B-line A a b))
    (p : K × K × K) (nz : p ≠ 0) : R ≤ rk (combination A B p) := by
  obtain ⟨a,b,c⟩ := p
  change R ≤ rk (line A a b + c • B)
  by_cases z : c = 0
  · rw [z,zero_smul,add_zero]
    refine le_trans (by linarith only [pos] : R ≤ 4*R) (sep _ _ ?_)
    intro he
    have ha : a = 0 := congrArg Prod.fst he
    have hb : b = 0 := congrArg Prod.snd he
    exact nz (by rw [ha,hb,z]; rfl)
  have eq : line A a b + c • B = c • (B - line A (-a/c) (-b/c)) := by
    rw [line,line,smul_sub,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ z,
      mul_div_cancel₀ _ z,neg_smul,neg_smul]
    abel
  rw [eq,scale _ z]
  exact miss _ _

end BabaiDiameter.RankMetric
