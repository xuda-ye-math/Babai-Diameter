import BabaiDiameter.LogLog.LocalVisibleProduct
import BabaiDiameter.LogLog.SocleAut
import BabaiDiameter.LogLog.FrameGeneration

/-! An automorphism bound for a quotient by a soluble kernel.
The visibility estimate applies on the inverse image of the full socle. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup
variable {G I F : Type} [Group G] [Finite G] [Group F] [Finite F]
  [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ} {Y b : ℝ}

theorem radical_bound {s : ℝ} (e : Estimates) (m : Blocks.Chart V s Y M)
    (vol : log (Nat.card G) ≤ Y) (gap : Detection.Lower V s Y M b)
    (φ : G →* F) (_onto : Function.Surjective φ) (red : Socle.Reduced F)
    [Group.IsSolvable φ.ker] (short : ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets s, φ y = x)
    (cost : (4:ℝ)^Length.total (log (Nat.card G)) ≤ Y) :
    ∃ H : ℝ, 0 ≤ H ∧ H*b ≤ 30000*e.C*Fintype.card I*log (2*Fintype.card I)^2 ∧
      log (Nat.card F) ≤ log (Nat.card (MulAut F)) ∧
      log (Nat.card (MulAut F)) ≤ (1+3*(e.b:ℝ))*1000*H*log (2+H) := by
  obtain ⟨ι,f,T,g,ft,st,na,⟨d⟩⟩ := red.split
  let D := (Socle.soc F).comap φ
  let : Fintype D := Fintype.ofFinite _
  let U := V.restrict D
  let q := d.symm.toMonoidHom.comp (φ.subgroupComap (Socle.soc F))
  have lifts (z : ∀ i, T i) : ∃ x ∈ U.sets s, q x = z := by
    obtain ⟨y,hy,h⟩ := short (d z) (d z).property
    have sub : y ∈ D := mem_comap.mpr (h.symm ▸ (d z).property)
    refine ⟨⟨y,sub⟩,V.mem_restrict.mpr hy,?_⟩
    exact (congrArg d.symm (show φ.subgroupComap (Socle.soc F) ⟨y,sub⟩ = d z from
      Subtype.ext h)).trans (d.symm_apply_apply _)
  have bound : log ((U.sets (s*Y^50)).card:ℝ) ≤ Y := by
    have c := Finset.card_le_univ (U.sets (s*Y^50))
    rw [← Nat.card_eq_fintype_card] at c
    exact (log_le_log (Nat.cast_pos.mpr (U.positive (m.nn 50)))
      (Nat.cast_le.mpr (c.trans D.card_le_card_group))).trans vol
  have stop : Layers.term q.ker (Length.total (log (Nat.card G))) = ⊥ := by
    have eq : q.ker = φ.ker.subgroupOf D := by
      unfold q
      rw [MonoidHom.ker_comp_of_injective _ _ d.symm.injective]
      ext x
      rw [MonoidHom.mem_ker,mem_subgroupOf,MonoidHom.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [eq,← map_eq_bot_iff_of_injective _ D.subtype_injective,Layers.map,
      subgroupOf_map_subtype]
    exact bot_unique ((Layers.mono inf_le_left _).trans (Length.end_subgroup le_rfl φ.ker).le)
  have done := bot_unique ((Layers.mono
    (inf_le_right (a:=Subgroup.closure (U.sets s:Set D)) (b:=q.ker)) _).trans stop.le)
  obtain ⟨H,nn,_,size,_,visible⟩ := visible_product e.degree e.large na (m.restrict D)
    bound _ (Finset.Subset.refl _) lifts done cost
  obtain ⟨lo,hi⟩ := socle_aut e.outer na red d
  refine ⟨H,nn,visible b (gap.restrict D),lo,hi.trans ?_⟩
  rw [← Nat.card_congr d.toEquiv]
  have pos : 0 ≤ log ((Nat.card ι).factorial) := log_nonneg (by
    exact_mod_cast Nat.factorial_pos (Nat.card ι))
  linarith only [mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 1+3*(e.b:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) e.b) pos]

namespace Scales
variable (s : Scales)

theorem radical_weight {C d H : ℝ} (ec : C ≤ s.q) (one : 1 ≤ d) (dg : d ≤ 10^5*b)
    (dim : log (2*d) ≤ s.q^2*s.W) (h : H*b ≤ 30000*C*d*log (2*d)^2) :
    H ≤ s.ℓ^4*s.W^2 := by
  have bp : 0 < b := by linarith only [one,dg]
  have lp := s.ℓp
  have hn : 0 ≤ log (2*d) := log_nonneg (by linarith only [one])
  have le := dim.trans (mul_le_mul_of_nonneg_right s.q2 s.Wp.le)
  apply (mul_le_mul_iff_left₀ bp).mp
  calc
    H*b ≤ 30000*C*d*log (2*d)^2 := h
    _ ≤ 30000*s.ℓ*(10^5*b)*(s.ℓ*s.W)^2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ec.trans s.q_le) (by norm_num))
        dg (zero_le_one.trans one) (by positivity)) (pow_le_pow_left₀ hn le 2)
        (sq_nonneg _) (by positivity)
    _ = (30000*10^5)*(s.ℓ^3*s.W^2*b) := by ring
    _ ≤ s.ℓ*(s.ℓ^3*s.W^2*b) :=
      mul_le_mul_of_nonneg_right (by linarith only [s.ℓ_large]) (by positivity)
    _ = s.ℓ^4*s.W^2*b := by ring

theorem radical_order {u : ℕ} {H : ℝ} (eb : (u:ℝ) ≤ s.q) (hn : 0 ≤ H)
    (bound : H ≤ s.ℓ^4*s.W^2) : (1+3*(u:ℝ))*1000*H*log (2+H) ≤ s.B := by
  have coeff : (1+3*(u:ℝ))*1000 ≤ s.ℓ^2 := by
    nlinarith only [eb.trans s.q_le,s.ℓ_large]
  have width : 2+H ≤ s.W^3 := by
    have le : s.ℓ^4+2 ≤ s.W := by
      apply le_trans _ (s.ℓpow (n:=5) (by decide))
      linarith only [one_le_pow₀ (n:=4) s.ℓ1,
        mul_le_mul_of_nonneg_right s.ℓ_large (pow_nonneg s.ℓp.le 4)]
    linarith only [bound,one_le_pow₀ (n:=2) s.W1,mul_le_mul_of_nonneg_right le (sq_nonneg s.W)]
  have size : log (2+H) ≤ s.ℓ^2 := by
    apply (log_le_log (by positivity) width).trans
    rw [log_pow,s.logW]
    push_cast
    nlinarith only [s.ℓ_large]
  have room : s.ℓ^8 ≤ log 2*s.W^(1/2:ℝ) := by
    have high := rpow_le_rpow (pow_nonneg s.ℓp.le 18) (s.ℓpow (n:=18) (by decide))
      (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← rpow_natCast_mul s.ℓp.le,show ((18:ℕ):ℝ)*(1/2) = ↑(9:ℕ) by norm_num,
      rpow_natCast] at high
    have lo : 1 ≤ log 2*s.ℓ := by
      linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le s.ℓp.le,s.ℓ_large]
    apply le_trans _ (mul_le_mul_of_nonneg_left high (log_nonneg (by norm_num)))
    linarith only [mul_le_mul_of_nonneg_right lo (pow_nonneg s.ℓp.le 8)]
  calc
    _ ≤ s.ℓ^2*(s.ℓ^4*s.W^2)*s.ℓ^2 :=
      mul_le_mul (mul_le_mul coeff bound hn (sq_nonneg _)) size
        (log_nonneg (by linarith only [hn])) (by positivity)
    _ = s.ℓ^8*s.W^2 := by ring
    _ ≤ log 2*s.W^(1/2:ℝ)*s.W^2 := mul_le_mul_of_nonneg_right room (sq_nonneg _)
    _ = s.B := by
      rw [B,show (5/2:ℝ) = 1/2+↑(2:ℕ) by norm_num,rpow_add s.Wp,rpow_natCast,mul_assoc]

end Scales

theorem radical_small {s : Scales} {t : ℝ} [Nonempty I] (e : Estimates)
    (ec : e.C ≤ s.q) (eb : (e.b:ℝ) ≤ s.q) (m : Blocks.Chart V t Y M)
    (vol : log (Nat.card G) ≤ Y) (gap : Detection.Lower V t Y M b)
    (φ : G →* F) (onto : Function.Surjective φ) (red : Socle.Reduced F)
    [Group.IsSolvable φ.ker] (short : ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets t, φ y = x)
    (cost : (4:ℝ)^Length.total (log (Nat.card G)) ≤ Y) (dg : (Fintype.card I:ℝ) ≤ 10^5*b)
    (dim : log (2*Fintype.card I:ℝ) ≤ s.q^2*s.W) :
    log (Nat.card (MulAut F)) ≤ s.B ∧ Small s.B (⊤ : Subgroup F) := by
  obtain ⟨H,nn,w,lo,hi⟩ := radical_bound e m vol gap φ onto red short cost
  have size := s.radical_weight ec (Nat.one_le_cast.mpr Fintype.card_pos) dg dim w
  have bound := hi.trans (s.radical_order eb nn size)
  exact ⟨bound,small_order (lo.trans bound)⟩

end BabaiDiameter.LogLog
