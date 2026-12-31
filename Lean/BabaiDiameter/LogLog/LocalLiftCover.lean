import BabaiDiameter.Width.CentralCover

/-! Recover full support from local volume and entrywise mixing. Center
corrections in the short lifts disappear before applying the volume bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup Width
open scoped commutatorElement

namespace LocalLift

variable {G : Type*} [Group G] [Fintype G] {μ : Law G} {a Y : ℝ}

/-- When the ambient group is much larger than the support, an upper
bound on each mass suffices to contradict normalization. -/
theorem full_of_small_support (mix : Mix μ a) (small : (μ.support.card:ℝ) * (2*a) < 1) :
    ∀ x, x ∈ μ.support := by
  classical
  apply mix.full
  by_contra! h
  have each (x : G) : μ.mass x ≤ 2*a := by
    have e := mix.entrywise (UnitaryRep.ofMulAction G G) x 1
    rw [regular,regular,mass_unif,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e
    linarith only [h,(le_abs_self _).trans e]
  have le := Finset.sum_le_sum (s:=μ.support) (fun x _ => each x)
  rw [Law.sum_support_mass,Finset.sum_const,nsmul_eq_mul] at le
  exact small.not_ge le

omit [Group G] [Fintype G] in
theorem mixing_time (size : log (μ.support.card:ℝ) ≤ Y) :
    (μ.support.card:ℝ) * (2 * (1/8:ℝ) ^ (⌈2*Y⌉₊+2)) < 1 := by
  have p : 0 < (μ.support.card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr μ.support_nonempty)
  rw [← mul_assoc,one_div,inv_pow,← div_eq_mul_inv,
    div_lt_iff₀ (by positivity),one_mul,
    ← log_lt_log_iff (by positivity) (by positivity),
    log_mul p.ne' (by norm_num),log_pow,Nat.cast_add,Nat.cast_ofNat]
  have le : log 2 ≤ log 8 := log_le_log (by norm_num) (by norm_num)
  have low := Vtlean.NonVN.half_le_log_two.trans le
  linarith only [le,low,size,Nat.le_ceil (2*Y),
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) ⌈2*Y⌉₊)]

theorem length_cost {s : ℝ} (sn : 0 ≤ s) (large : 100 ≤ Y) :
    ((⌈2*Y⌉₊+2:ℕ):ℝ) * (4*(2*s+2*s)) ≤ s*Y^2 := by
  have c := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*Y)
  have q : ((⌈2*Y⌉₊+2:ℕ):ℝ) * 16 ≤ Y^2 := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [c,large,sq_nonneg (Y-100)]
  linarith only [mul_le_mul_of_nonneg_left q sn]

end LocalLift

theorem local_central_cover {H P : Type*} [Group H] [Group P] [Finite H]
    {V : BallSystem H} {q : H →* P} (D : Subgroup H) [Group.IsPerfect D]
    {s Y : ℝ} (sn : 0 ≤ s) (large : 100 ≤ Y) (vol : log ((V.sets (s*Y^2)).card : ℝ) ≤ Y)
    (c : q.ker ≤ Subgroup.center H) (lift : ∀ x : D, ∃ u ∈ V.sets s, q u = q x.val) :
    ∀ x ∈ D, x ∈ V.sets (s*Y^2) := by
  let _ : Fintype D := Fintype.ofFinite _
  let μ := bracket (unif D) (unif D)
  let m := ⌈2*Y⌉₊+2
  have path : Through V (MonoidHom.id H) D.subtype ⊤ (2*s+2*s) μ := by
    intro z hz
    obtain ⟨x,_,hy⟩ := Law.mem_support_bind.mp hz
    obtain ⟨y,_,rfl⟩ := Law.mem_support_map.mp hy
    obtain ⟨u,hu,ex⟩ := lift x
    obtain ⟨v,hv,ey⟩ := lift y
    refine ⟨⁅u,v⁆,V.commutator sn sn hu hv,Subgroup.mem_top _,?_⟩
    exact (Width.replace c ex ey).symm
  have b := path.product path (by positivity) (by positivity)
  have d : Through V (MonoidHom.id H) D.subtype ⊤ (4*(2*s+2*s)) (four μ) :=
    (b.product b (by positivity) (by positivity)).mono (by linarith)
  have run := (d.run (by positivity) m).mono (LocalLift.length_cost sn large)
  let ν := Mixing.run (four μ) m
  have inc (x : D) (hx : x ∈ ν.support) : x.val ∈ V.sets (s*Y^2) := by
    obtain ⟨z,hz,_,h⟩ := run x hx
    exact (show z = x.val from h) ▸ hz
  have bound : ν.support.card ≤ (V.sets (s*Y^2)).card :=
    Finset.card_le_card_of_injOn D.subtype (fun x hx => inc x hx) D.subtype_injective.injOn
  have size : log (ν.support.card:ℝ) ≤ Y :=
    (log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ν.support_nonempty))
      (Nat.cast_le.mpr bound)).trans vol
  have mix : Mix ν ((1/8:ℝ)^m) :=
    (mix_uniform (G:=D) (by norm_num : (0:ℝ) ≤ 1/8)).refresh.run m
  have full := LocalLift.full_of_small_support mix (LocalLift.mixing_time size)
  exact fun x hx => inc ⟨x,hx⟩ (full _)

end BabaiDiameter.LogLog
