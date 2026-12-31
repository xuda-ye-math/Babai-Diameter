import BabaiDiameter.LogLog.WeightedIndex
import BabaiDiameter.Expenses.Degree

/-! On a primitive orbit, a visible factor has a proper subgroup of index at most
the orbit size if the kernel fixes a point. The complementary factors together
cost at most the logarithm of the orbit size. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Weighted
open Real Sharing Sections Subgroup
open scoped Classical commutatorElement

theorem linear {d : ℕ} (lo : 2 ≤ d) : log d ≤ 2 * log d ^ 2 := by
  have b := Length.two lo
  nlinarith only [b]

theorem single {C : ℝ} (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    {H : Type} [Group H] [Finite H] [IsSimpleGroup H] (na : ¬ IsMulCommutative H)
    (reduced : ¬ IsAlternatingCopy H ∨ Nat.card H ≤ 60)
    {d : ℕ} (lo : 2 ≤ d) (rep : Degree H d) :
    log (Nat.card H) ≤ 12 * C * log d ^ 2 := by
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast lo
  have cp : log d ^ 2 ≤ C * log d ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ch
  rcases reduced with other|small
  · have h := degree H na other d (by omega) (rep.mono (by nlinarith))
    have k : log (2*d) ≤ 2 * log d := by
      rw [log_mul (by norm_num) (by positivity)]
      linarith only [log_le_log (by norm_num) d2]
    have b := pow_le_pow_left₀ (log_nonneg (by linarith only [d2])) k 2
    linarith only [h,mul_le_mul_of_nonneg_left b (zero_le_one.trans ch),cp,sq_nonneg (log d)]
  · have t : (Nat.card H:ℝ) ≤ (d:ℝ)^6 :=
      (Nat.cast_le.mpr small).trans ((by norm_num : ((60:ℕ):ℝ) ≤ 2^6).trans
        (pow_le_pow_left₀ (by norm_num) d2 _))
    have h := log_le_log (Nat.cast_pos.mpr Nat.card_pos) t
    rw [log_pow] at h
    push_cast at h
    linarith only [h,linear lo,cp]

variable {G ι : Type} [Group G] [Finite G] [Finite ι] {T : ι → Type}
  [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {δ : G →* (∀ i, T i)} [δ.range.Normal] {A D : Subgroup G} {i : ι}
  (na : ∀ i, ¬ IsMulCommutative (T i))
include na

omit [Finite ι] in
theorem visible_degree (inside : δ.ker ≤ A) (hi : i ∈ live δ A.normalCore) :
    Degree (T i) A.index := by
  let D := (factor T i).comap δ
  let q := (Pi.evalMonoidHom T i).comp (δ.comp D.subtype)
  let H := A.subgroupOf D
  have onto : Function.Surjective q := by
    obtain ⟨x,nx⟩ := (live_iff.mp hi).1
    intro z
    obtain ⟨y,hy⟩ := coordinate (N:=δ.range) (na i) (show δ x ∈ δ.range from ⟨_,rfl⟩) nx z
    have dy : y ∈ D := Subgroup.mem_comap.mpr (by rw [hy]; exact inject_mem (Set.mem_singleton i) z)
    exact ⟨⟨y,dy⟩,show δ y i = z by rw [hy,Pi.mulSingle_eq_same]⟩
  have ker : q.ker ≤ H := by
    intro x hx
    apply inside
    apply MonoidHom.mem_ker.mpr
    exact eval_injective i x.property (Subgroup.one_mem _) ((MonoidHom.mem_ker.mp hx).trans
      (map_one (Pi.evalMonoidHom T i)).symm)
  have nt : H.map q ≠ ⊤ := by
    intro eq
    apply factor_out na hi
    apply Subgroup.subgroupOf_eq_top.mp
    exact (comap_map_eq_self ker).symm.trans (by rw [eq,comap_top])
  apply (of_index _ nt).mono
  rw [index_map,q.range_eq_top_of_surjective onto,index_top,mul_one,sup_eq_left.mpr ker]
  exact relative A D

theorem complement (inside : δ.ker ≤ A) (gen : A ⊔ (factor T i).comap δ = ⊤) :
    weightSum T (live δ A.normalCore \ {i}) ≤ log A.index := by
  let S := live δ A.normalCore \ {i}
  let D := rest δ i
  let q := (project T S).comp (δ.comp D.subtype)
  have onto : Function.Surjective q := by
    intro z
    have sub : S ⊆ support δ.range := fun _ h => h.1.1
    obtain ⟨y,hy⟩ := lifts (δ:=δ) na sub z
    have dy : y ∈ D := MonoidHom.mem_ker.mpr (show δ y i = 1 by
      rw [hy]; exact extend_outside z (fun h => h.2 (Set.mem_singleton i)))
    exact ⟨⟨y,dy⟩,show project T S (δ y) = z by rw [hy,project_extend]⟩
  have le : A.subgroupOf D ≤ q.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    exact funext fun j => (live_iff.mp j.property.1).2 x.val (commutes inside gen hx x.2)
  rw [weightSum_product]
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr ((by_index q onto le).trans (relative A D)))

theorem abelian [D.Normal] (nt : A ≠ ⊤) (gen : A ⊔ D = ⊤) (ab : ⁅D,D⁆ ≤ A) :
    weightSum T (live δ A.normalCore) ≤ 4 * log A.index^2 := by
  let B := D.map (QuotientGroup.mk' A.normalCore)
  have inc : log (Nat.card B) ≤ log A.index :=
    log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Primitive.regular gen ab))
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Primitive.records gen))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at le
  apply (order (δ:=δ) na _).trans
  rw [index_eq_card A.normalCore]
  linarith only [le,Layers.automorphisms B,pow_le_pow_left₀ (Layers.card_log B) inc 2,
    linear (Primitive.two_index nt)]

end BabaiDiameter.LogLog.Weighted
