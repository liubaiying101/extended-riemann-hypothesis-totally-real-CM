module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspCharKer
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspDualSum
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Proper-Coset Support of Level-`N₂` Theta-Null Cusp Limits (`ThetaCuspSupport`)

Proves `exists_properCoset_rmExtNull_cusp_limit`: for EVERY `δ ∈ GL2Plus F`, if
`L_ev : RMLevelIndex (P.t cl) ep.e N₂ → ℂ` is the limit of
`slash (2 * 2^g) δ (fun τ ↦ rmExtNullCoords ep τ (Sum.inr (Sum.inl s)))` along `atImInfty`,
then `{s | L_ev s ≠ 0}` is contained in a single proper coset `s₀ + H` (`H < ⊤`).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspSupportEv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma cuspEvGaussSum_mul_conj_eq (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    let I := cuspEvPeriodInt ep ac
    let J := cuspEvBaseInt ep ac
    let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspEvPeriodInt_ne_bot ep ac)
    let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
    let _ : Finite (J ⧸ I.submoduleOf J) :=
      Finite.of_injective (fun x : J ⧸ I.submoduleOf J ↦ (Submodule.Quotient.mk x.out.1 : 𝓞 F ⧸ I))
        fun x y h ↦ by
          rw [← Quotient.out_eq x, ← Quotient.out_eq y]
          exact (Submodule.Quotient.eq (I.submoduleOf J)).mpr ((Submodule.Quotient.eq I).mp h)
    let _ : Fintype (J ⧸ I.submoduleOf J) := Fintype.ofFinite _
    cuspEvGaussSum ep ac s * starRingEnd ℂ (cuspEvGaussSum ep ac s) =
      (Fintype.card (𝓞 F ⧸ I) : ℂ) *
        ∑ k : J ⧸ I.submoduleOf J, Q0_ev ep ac k.out.1 * chi_ev ep ac s k.out.1 := by
  intro I J _ _ _ _
  let α := rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  let β := rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  have hconj (m : 𝓞 F) : starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β m) =
      Complex.exp (-(Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (4 * (realEmb w ep.e : ℂ)) * ((realEmb w ((m : F) + α) : ℂ) ^ 2 * (realEmb w ac : ℂ) +
          2 * (realEmb w ((m : F) + α) : ℂ) * (realEmb w β : ℂ)))) := by
    unfold cuspCosetPhase; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_sum, map_add, map_pow,
      Complex.ofReal_ofNat, map_ofNat, Nat.cast_ofNat]; ring
  have hdiff (v k : 𝓞 F) :
      cuspCosetPhase ep.e 4 ac α β (v + k) * starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β v) =
        (Q0_ev ep ac k * chi_ev ep ac s k) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k : F) : ℂ) *
              (realEmb w ac : ℂ) * (realEmb w (v : F) : ℂ)) := by
    rw [hconj]; unfold cuspCosetPhase Q0_ev chi_ev
    simp only [← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_ofNat, Nat.cast_ofNat, Finset.mul_sum,
      mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, Complex.ofReal_add]; dsimp only [α, β]; ring
  have hout_eq (x : 𝓞 F ⧸ I) : (Submodule.Quotient.mk x.out : 𝓞 F ⧸ I) = x := Quotient.out_eq x
  have hsub_add : ∀ a b : 𝓞 F ⧸ I, (a + b).out - (a.out + b.out) ∈ I := fun a b ↦
    (Submodule.Quotient.eq I).mp <| by
      rw [Submodule.Quotient.mk_add, hout_eq a, hout_eq b, hout_eq (a + b)]
  have hunfold : cuspEvGaussSum ep ac s * starRingEnd ℂ (cuspEvGaussSum ep ac s) =
      ∑ v : 𝓞 F ⧸ I, ∑ u : 𝓞 F ⧸ I,
        cuspCosetPhase ep.e 4 ac α β u.out * starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β v.out) := by
    unfold cuspEvGaussSum; simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hre : (∑ v : 𝓞 F ⧸ I, ∑ u : 𝓞 F ⧸ I,
        cuspCosetPhase ep.e 4 ac α β u.out * starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β v.out)) =
      ∑ k : 𝓞 F ⧸ I, (Q0_ev ep ac k.out * chi_ev ep ac s k.out) * ∑ v : 𝓞 F ⧸ I,
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k.out : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v.out : F) : ℂ)) := by
    have hshift : ∀ v : 𝓞 F ⧸ I, (∑ u : 𝓞 F ⧸ I,
          cuspCosetPhase ep.e 4 ac α β u.out * starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β v.out)) =
        ∑ k : 𝓞 F ⧸ I,
          cuspCosetPhase ep.e 4 ac α β (v.out + k.out) *
            starRingEnd ℂ (cuspCosetPhase ep.e 4 ac α β v.out) := fun v ↦ by
      refine (Fintype.sum_equiv (Equiv.addLeft v) _ _ fun k ↦ ?_).symm
      rw [show (Equiv.addLeft v) k = v + k from rfl]
      congr 1
      rw [show (v + k).out = (v.out + k.out) + ((v + k).out - (v.out + k.out)) by ring,
        cuspCosetPhase_ev_add_period ep ac s _ (hsub_add v k)]
    simp_rw [hshift, hdiff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  rw [hunfold, hre]
  have hinner (k : 𝓞 F ⧸ I) :
      (∑ v : 𝓞 F ⧸ I, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k.out : F) : ℂ) *
          (realEmb w ac : ℂ) * (realEmb w (v.out : F) : ℂ))) =
      if k.out ∈ J then (Fintype.card (𝓞 F ⧸ I) : ℂ) else 0 := by
    let g : (𝓞 F ⧸ I) → ℂ := fun v ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k.out : F) : ℂ) *
        (realEmb w ac : ℂ) * (realEmb w (v.out : F) : ℂ))
    have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hg_period (v₁ v₂ : 𝓞 F) (hz : v₁ - v₂ ∈ I) :
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k.out : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v₁ : F) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k.out : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v₂ : F) : ℂ)) := by
      have hz' : ((v₁ - v₂ : 𝓞 F) : F) ∈ (cuspEvPeriodUnit ep ac : FractionalIdeal (𝓞 F)⁰ F) := hz
      rw [cuspEvPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
      obtain ⟨j, hj, hj_eq⟩ := hz'
      have hkj : (k.out : F) * ((2 * (extEvenLevel F 𝔫 : F) * (cuspEvDenom ep).1) * ((4 : F) * ep.e * ac * j)) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hkm : ((k.out : F) * (2 * (extEvenLevel F 𝔫 : F) * (cuspEvDenom ep).1)) ∈
            (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k.out * (2 * (extEvenLevel F 𝔫 : 𝓞 F) * (cuspEvDenom ep).1),
            by simp [map_mul, map_ofNat, map_natCast]⟩
        have hjd := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
          (FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, rfl⟩)
        have hm := FractionalIdeal.mul_mem_mul hkm hjd
        rw [one_mul] at hm; convert hm using 1; push_cast; ring
      have h1 := exp_pi_I_two_trace_eq_one' hkj
      symm; rw [← mul_one (Complex.exp _), ← h1, ← Complex.exp_add]; congr 1
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hv : (realEmb w (v₁ : F) : ℂ) = (realEmb w (v₂ : F) : ℂ) +
          2 * (extEvenLevel F 𝔫 : ℂ) * (realEmb w ((cuspEvDenom ep).1 : F) : ℂ) * (realEmb w j : ℂ) := by
        have hsub : (v₁ : F) = (v₂ : F) + 2 * (extEvenLevel F 𝔫 : F) * ((cuspEvDenom ep).1 : F) * j := by
          rw [show (v₁ : F) = (v₂ : F) + ((v₁ - v₂ : 𝓞 F) : F) by push_cast; ring, hj_eq]
        rw [hsub]; simp only [map_add, map_mul, map_ofNat, map_natCast, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      rw [hv]
      simp only [map_mul, map_ofNat, map_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      ring
    have hg_add (x y : 𝓞 F ⧸ I) : g (x + y) = g x * g y := by
      dsimp only [g]
      rw [hg_period (x + y).out (x.out + y.out) (hsub_add x y), ← Complex.exp_add]; congr 1
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, Complex.ofReal_add]; ring
    rw [show (∑ v : 𝓞 F ⧸ I, _) = ∑ v : 𝓞 F ⧸ I, g v from rfl, finset_sum_char_eq_ev g hg_add]
    have hall : (∀ v : 𝓞 F ⧸ I, g v = 1) ↔ k.out ∈ J := by
      rw [mem_cuspEvBaseInt_iff_forall_exp_eq_one]; constructor
      · intro h v; have hv := h (Submodule.Quotient.mk v)
        have hv0 : (Submodule.Quotient.mk v : 𝓞 F ⧸ I).out - v ∈ I :=
          (Submodule.Quotient.eq I).mp (hout_eq _)
        exact (hg_period _ v hv0).symm.trans hv
      · intro h v; exact h v.out
    split_ifs <;> simp_all
  simp_rw [hinner]
  let eqvJ : (J ⧸ I.submoduleOf J) ≃ {k : 𝓞 F ⧸ I // k.out ∈ J} :=
    Equiv.ofBijective (fun q ↦ ⟨Submodule.Quotient.mk q.out.1, by
      have hsub : (Submodule.Quotient.mk q.out.1 : 𝓞 F ⧸ I).out - q.out.1 ∈ I :=
        (Submodule.Quotient.eq I).mp (hout_eq _)
      simpa using J.add_mem q.out.2 (cuspEvPeriodInt_le_base ep ac hsub)⟩)
      ⟨fun a b h ↦ by
        rw [← Quotient.out_eq a, ← Quotient.out_eq b]
        change Submodule.Quotient.mk a.out = Submodule.Quotient.mk b.out
        rw [Submodule.Quotient.eq]
        exact (Submodule.Quotient.eq I).mp (congrArg Subtype.val h),
       fun ⟨k, hk⟩ ↦ ⟨Submodule.Quotient.mk ⟨k.out, hk⟩, Subtype.ext <| by
        have hsub : (Submodule.Quotient.mk ⟨k.out, hk⟩ : J ⧸ I.submoduleOf J).out.1 - k.out ∈ I :=
          (Submodule.Quotient.eq (I.submoduleOf J)).mp (Quotient.out_eq _)
        exact ((Submodule.Quotient.eq I).mpr hsub).trans (hout_eq k)⟩⟩
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hswap : (∑ k ∈ (Finset.univ : Finset (𝓞 F ⧸ I)).filter (fun k ↦ k.out ∈ J),
        Q0_ev ep ac k.out * chi_ev ep ac s k.out * (Fintype.card (𝓞 F ⧸ I) : ℂ)) =
      (Fintype.card (𝓞 F ⧸ I) : ℂ) * ∑ k : {k : 𝓞 F ⧸ I // k.out ∈ J},
        Q0_ev ep ac k.1.out * chi_ev ep ac s k.1.out := by
    rw [← Finset.sum_mul, mul_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_subtype (Finset.univ.filter (fun k : 𝓞 F ⧸ I ↦ k.out ∈ J))
      (fun _ ↦ by simp) (fun k ↦ (Fintype.card (𝓞 F ⧸ I) : ℂ) *
        (Q0_ev ep ac k.out * chi_ev ep ac s k.out))
  rw [hswap]; congr 1
  refine Fintype.sum_equiv eqvJ.symm _ _ fun k ↦ ?_
  have h1 : (eqvJ (eqvJ.symm k)).1 = k.1 := congrArg Subtype.val (eqvJ.apply_symm_apply k)
  have hsub : k.1.out - (eqvJ.symm k).out.1 ∈ I := by
    have hq : Submodule.Quotient.mk (eqvJ.symm k).out.1 = k.1 := h1
    exact (Submodule.Quotient.eq I).mp ((hout_eq k.1).trans hq.symm)
  rw [show k.1.out = (eqvJ.symm k).out.1 + (k.1.out - (eqvJ.symm k).out.1) by ring,
    Q0_mul_chi_ev_period ep ac s _ hsub]

private lemma cuspEvGaussSum_ne_zero_imp_all_eq_one (ep : ExtParams P 𝔫 cl) (ac : F)
    (t : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (ht : cuspEvGaussSum ep ac t ≠ 0) :
    ∀ k ∈ cuspEvBaseInt ep ac, Q0_ev ep ac k * chi_ev ep ac t k = 1 := fun k hk ↦ by
  let I := cuspEvPeriodInt ep ac; let J := cuspEvBaseInt ep ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspEvPeriodInt_ne_bot ep ac)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let _ : Finite (J ⧸ I.submoduleOf J) :=
    Finite.of_injective (fun x : J ⧸ I.submoduleOf J ↦ (Submodule.Quotient.mk x.out.1 : 𝓞 F ⧸ I))
      fun x y h ↦ by
        rw [← Quotient.out_eq x, ← Quotient.out_eq y]
        exact (Submodule.Quotient.eq (I.submoduleOf J)).mpr ((Submodule.Quotient.eq I).mp h)
  let _ : Fintype (J ⧸ I.submoduleOf J) := Fintype.ofFinite _
  have hnorm : cuspEvGaussSum ep ac t * starRingEnd ℂ (cuspEvGaussSum ep ac t) =
      (Fintype.card (𝓞 F ⧸ I) : ℂ) *
        ∑ q : J ⧸ I.submoduleOf J, Q0_ev ep ac q.out.1 * chi_ev ep ac t q.out.1 := by
    convert cuspEvGaussSum_mul_conj_eq ep ac t
  have hsum_ne : (∑ q : J ⧸ I.submoduleOf J, Q0_ev ep ac q.out.1 * chi_ev ep ac t q.out.1) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnorm
    exact ht (mul_eq_zero.mp hnorm |>.elim id (fun h ↦ (starRingEnd ℂ).injective (by simpa using h)))
  let f : (J ⧸ I.submoduleOf J) → ℂ := fun q ↦ Q0_ev ep ac q.out.1 * chi_ev ep ac t q.out.1
  have hf_add (q₁ q₂ : J ⧸ I.submoduleOf J) : f (q₁ + q₂) = f q₁ * f q₂ := by
    dsimp only [f]
    have hq_mk : (Submodule.Quotient.mk ⟨q₁.out.1 + q₂.out.1, J.add_mem q₁.out.2 q₂.out.2⟩ :
          J ⧸ I.submoduleOf J) = q₁ + q₂ := by
      change Submodule.Quotient.mk (q₁.out + q₂.out) = q₁ + q₂
      rw [Submodule.Quotient.mk_add]
      exact congrArg₂ (· + ·) (Quotient.out_eq q₁) (Quotient.out_eq q₂)
    have hsub : (q₁ + q₂).out.1 - (q₁.out.1 + q₂.out.1) ∈ I :=
      (Submodule.Quotient.eq (I.submoduleOf J)).mp ((Quotient.out_eq (q₁ + q₂)).trans hq_mk.symm)
    rw [show (q₁ + q₂).out.1 = (q₁.out.1 + q₂.out.1) + ((q₁ + q₂).out.1 - (q₁.out.1 + q₂.out.1)) by ring,
      Q0_mul_chi_ev_period ep ac t _ hsub]
    exact Q0_mul_chi_ev_add ep ac t q₁.out.2 q₂.out.2
  have hall_q : ∀ q : J ⧸ I.submoduleOf J, f q = 1 := by
    by_contra hn
    have he := finset_sum_char_eq_ev f hf_add
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)] at he
    exact hsum_ne he
  have hsub : (Submodule.Quotient.mk ⟨k, hk⟩ : J ⧸ I.submoduleOf J).out.1 - k ∈ I :=
    (Submodule.Quotient.eq (I.submoduleOf J)).mp (Quotient.out_eq _)
  have heq := hall_q (Submodule.Quotient.mk ⟨k, hk⟩)
  dsimp only [f] at heq
  rwa [show (Submodule.Quotient.mk ⟨k, hk⟩ : J ⧸ I.submoduleOf J).out.1 =
      k + ((Submodule.Quotient.mk ⟨k, hk⟩ : J ⧸ I.submoduleOf J).out.1 - k) by ring,
    Q0_mul_chi_ev_period ep ac t k hsub] at heq

/-- For ANY `δ ∈ GL2Plus F`, the limit ray `L_ev` of `rmExtNullCoords ep · (Sum.inr (Sum.inl s))`
under `slash (2 * 2^g) δ` along `atImInfty` is supported on a single proper coset `s₀ + H`. -/
theorem exists_properCoset_rmExtNull_cusp_limit (ep : ExtParams P 𝔫 cl)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F)
    {L_ev : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) → ℂ}
    (hL : ∀ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫),
      Tendsto (slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) δ
        (fun τ ↦ rmExtNullCoords ep τ (Sum.inr (Sum.inl s)))) (atImInfty (F := F)) (𝓝 (L_ev s))) :
    ∃ (s₀ : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
      (H : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))),
      H < ⊤ ∧ ∀ s, s - s₀ ∉ H → L_ev s = 0 := by
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  let g := Module.finrank ℚ F
  have hpow_eq (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (τ : HilbertHalfSpace F) :
      slash (((2 * 2 ^ g : ℕ) : ℤ)) δ (fun τ' ↦ rmExtNullCoords ep τ' (Sum.inr (Sum.inl s))) τ =
        (slash 2 δ (fun τ' ↦ rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
          (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ' ^ 4) τ) ^ (2 ^ g) := by
    have hfun : (fun τ' ↦ rmExtNullCoords ep τ' (Sum.inr (Sum.inl s))) =
        fun τ' ↦ (rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
          (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ' ^ 4) ^ (2 ^ g) := by
      ext τ'; dsimp only [g, rmExtNullCoords]; rw [← pow_mul, mul_comm (4 : ℕ) (2 ^ Module.finrank ℚ F)]
    have hw : ((2 * 2 ^ g : ℕ) : ℤ) = (2 ^ g : ℕ) * (2 : ℤ) := by push_cast; ring
    rw [hfun, hw, slash_pow]
  by_cases hc : δ 1 0 = 0
  · refine ⟨0, (AddMonoidHom.fst (RMThetaIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
        (RMDualIndex1 (P.t cl) ep.e (extEvenLevel F 𝔫))).ker, ?_, fun s hs ↦ ?_⟩
    · obtain ⟨s₁, hs₁⟩ := rmLevelIndex_fst_nontrivial ep
      refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
      have hmem : s₁ ∈ (AddMonoidHom.fst (RMThetaIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
          (RMDualIndex1 (P.t cl) ep.e (extEvenLevel F 𝔫))).ker := by rw [htop]; trivial
      exact hs₁ (AddMonoidHom.mem_ker.mp hmem)
    · have hs1 : s.1 ≠ 0 := fun h0 ↦ hs (by simpa [AddSubgroup.mem_prod, AddSubgroup.mem_bot] using h0)
      have hpow_fun : slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) δ
            (fun τ ↦ rmExtNullCoords ep τ (Sum.inr (Sum.inl s))) =
          fun τ ↦ (slash 2 δ (fun τ' ↦ rmThetaAb ep.e 4
            (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
            (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ' ^ 4) τ) ^ (2 ^ g) :=
        funext (hpow_eq s)
      have h0 : Tendsto (slash (((2 * 2 ^ g : ℕ) : ℤ)) δ
          (fun τ ↦ rmExtNullCoords ep τ (Sum.inr (Sum.inl s)))) atImInfty (𝓝 0) := by
        rw [show g = Module.finrank ℚ F from rfl, hpow_fun]
        simpa using (tendsto_slash_rmThetaAb4_ev_cZero_zero ep hδ hc hs1).pow (2 ^ g)
      exact tendsto_nhds_unique (hL s) h0
  · obtain ⟨C_δ, hC_ne, hlim⟩ := tendsto_slash_rmThetaAb4_ev_cNeZero ep hδ hc
    let ac := δ 0 0 / δ 1 0
    let H : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :=
      { carrier := {s | ∀ k ∈ cuspEvBaseInt ep ac, chi_ev ep ac s k = 1}
        zero_mem' := fun k _ ↦ by simp [chi_ev, rmLevelU0, rmLevelU1]
        add_mem' := fun ha hb k hk ↦ by rw [chi_ev_add_s ep ac _ _ hk, ha k hk, hb k hk, mul_one]
        neg_mem' := fun {s} hs k hk ↦ by
          have h0 : chi_ev ep ac (s + -s) k = 1 := by simp [chi_ev, rmLevelU0, rmLevelU1]
          rw [chi_ev_add_s ep ac s (-s) hk, hs k hk, one_mul] at h0; exact h0 }
    have hH : H < ⊤ := cuspEvCharKer_lt_top ep ac
    have hL_eq (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
        L_ev s = (C_δ * cuspEvGaussSum ep ac s ^ 4) ^ (2 ^ g) :=
      tendsto_nhds_unique (hL s) (by
        have hpow_fun : slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) δ
              (fun τ ↦ rmExtNullCoords ep τ (Sum.inr (Sum.inl s))) =
            fun τ ↦ (slash 2 δ (fun τ' ↦ rmThetaAb ep.e 4
              (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
              (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ' ^ 4) τ) ^ (2 ^ g) :=
          funext (hpow_eq s)
        rw [hpow_fun]; exact (hlim s).pow (2 ^ g))
    by_cases h_ex : ∃ s₀, cuspEvGaussSum ep ac s₀ ≠ 0
    · obtain ⟨s₀, hs₀⟩ := h_ex
      refine ⟨s₀, H, hH, fun s hs ↦ ?_⟩
      rw [hL_eq s]; by_contra hne
      have hGs : cuspEvGaussSum ep ac s ≠ 0 := fun h0 ↦ hne (by simp [h0, zero_pow (pow_ne_zero g two_ne_zero)])
      apply hs; intro k hk
      have h1 := cuspEvGaussSum_ne_zero_imp_all_eq_one ep ac s hGs k hk
      have h2 := cuspEvGaussSum_ne_zero_imp_all_eq_one ep ac s₀ hs₀ k hk
      have hQne : Q0_ev ep ac k ≠ 0 := Complex.exp_ne_zero _
      have hchi_eq : chi_ev ep ac s k = chi_ev ep ac s₀ k := mul_left_cancel₀ hQne (h1.trans h2.symm)
      have hadd := chi_ev_add_s ep ac (s - s₀) s₀ hk
      rw [sub_add_cancel, hchi_eq] at hadd
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hadd.symm.trans (one_mul _).symm)
    · push Not at h_ex
      exact ⟨0, H, hH, fun s _ ↦ by rw [hL_eq s, h_ex s, zero_pow (by norm_num), mul_zero, zero_pow (pow_ne_zero g two_ne_zero)]⟩

end CuspSupportEv
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
