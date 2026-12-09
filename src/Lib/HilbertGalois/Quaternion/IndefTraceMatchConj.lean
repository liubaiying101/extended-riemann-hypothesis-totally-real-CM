module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchOrbital
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCharProj
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma indefConjTerm_conj_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) {δ₁ δ₂ : D.Carrierˣ}
    (hδ₁ : IsIndefElliptic D τ₀ δ₁)
    (hconj : ConjClasses.mk (QuotientGroup.mk δ₂ : D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) =
      ConjClasses.mk (QuotientGroup.mk δ₁)) :
    indefConjTerm D τ₀ e k 𝔫 φ δ₂ = indefConjTerm D τ₀ e k 𝔫 φ δ₁ := by
  let K := D.K1Quat e 𝔫
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hconj
  obtain ⟨gq, hgq⟩ := hconj; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
  let z : D.Carrierˣ := δ₁⁻¹ * (g * δ₂ * g⁻¹)
  have hz : z ∈ D.centerUnitsIn K :=
    QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq.symm)
  have hgd : g * δ₂ * g⁻¹ = δ₁ * z := by simp [z]
  have hznrd := finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K (isCompact_K1Quat' D e 𝔫) hz.2
  have hnrd : finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) = finIdeleNorm (D.adelicNrd (D.diagEmb δ₁)) := by
    have hconj_n : finIdeleNorm (D.adelicNrd (D.diagEmb (g * δ₂ * g⁻¹))) =
        finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) := by
      simp only [map_mul, map_inv, finIdeleNorm_mul]
      rw [mul_comm (finIdeleNorm _), mul_assoc, ← finIdeleNorm_mul, mul_inv_cancel, finIdeleNorm_one, mul_one]
    have h1 := congrArg (fun x ↦ finIdeleNorm (D.adelicNrd (D.diagEmb x))) hgd
    rwa [hconj_n, map_mul, map_mul, finIdeleNorm_mul, hznrd, mul_one] at h1
  have htrd_g : D.trd (g * δ₂ * g⁻¹).val = D.trd δ₂.val := by
    have htr_c (x y : D.Carrier) : D.trd (x * y) = D.trd (y * x) := by simp [QuatAlg.trd, quatTrd]; ring
    change D.trd (g.val * δ₂.val * g.inv) = _; rw [htr_c (g.val * δ₂.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hnrd_g : D.nrd (g * δ₂ * g⁻¹).val = D.nrd δ₂.val := by
    change D.nrd (g.val * δ₂.val * g.inv) = _
    rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ₂.val), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
  have htr_rep : LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ₂) =
      LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) (δ₁ * z)) := by
    have h1 : D.indefWeightRep τ₀ (QuatWeight.parallel k) g *
        D.indefWeightRep τ₀ (QuatWeight.parallel k) δ₂ *
        D.indefWeightRep τ₀ (QuatWeight.parallel k) g⁻¹ =
        D.indefWeightRep τ₀ (QuatWeight.parallel k) (δ₁ * z) := by
      simpa [map_mul] using congrArg (D.indefWeightRep τ₀ (QuatWeight.parallel k)) hgd
    rw [← h1, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hδ₁z_ell : IsIndefElliptic D τ₀ (δ₁ * z) := by
    obtain ⟨a, ha⟩ := hz.1
    rw [← ha]
    dsimp [IsIndefElliptic]
    rw [show D.trd (δ₁.val * (D.centerUnitsHom a).val) = (a : F) * D.trd δ₁.val by
        change D.trd (δ₁.val * algebraMap F D.Carrier a.val) = _; rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        simp [QuatAlg.trd, quatTrd],
      show D.nrd (δ₁.val * (D.centerUnitsHom a).val) = (a : F) ^ 2 * D.nrd δ₁.val by
        change D.nrd (δ₁.val * algebraMap F D.Carrier a.val) = _; rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by
          simp [QuatAlg.nrd, quatNrd, sq]]; ring,
      map_mul, map_mul, map_pow, mul_pow]
    have hc : 0 < (realEmb τ₀ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero (realEmb τ₀)).mpr a.ne_zero)
    have h4 : 0 < 4 * realEmb τ₀ (D.nrd δ₁.val) - (realEmb τ₀ (D.trd δ₁.val)) ^ 2 := sub_pos.mpr hδ₁
    linarith [mul_pos hc h4]
  have harch_eq :
      (((finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) * realEmb τ₀ (D.nrd δ₂.val)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
        (ellOrbital1D k (indefEllAngle D τ₀ δ₂) + ellOrbital1D k (-indefEllAngle D τ₀ δ₂)) *
        LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ₂) =
      (((finIdeleNorm (D.adelicNrd (D.diagEmb δ₁)) * realEmb τ₀ (D.nrd δ₁.val)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
        (ellOrbital1D k (indefEllAngle D τ₀ δ₁) + ellOrbital1D k (-indefEllAngle D τ₀ δ₁)) *
        LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ₁) := by
    have hδ₂_ang : indefEllAngle D τ₀ δ₂ = indefEllAngle D τ₀ (δ₁ * z) := by
      simp only [indefEllAngle, ← htrd_g, ← hnrd_g, hgd]
    have hδ₂_nrd : realEmb τ₀ (D.nrd δ₂.val) = realEmb τ₀ (D.nrd (δ₁ * z).val) := by rw [← hgd, hnrd_g]
    have hδ₂_fn : finIdeleNorm (D.adelicNrd (D.diagEmb δ₂)) = finIdeleNorm (D.adelicNrd (D.diagEmb (δ₁ * z))) := by
      rw [hnrd, map_mul, map_mul, finIdeleNorm_mul, hznrd, mul_one]
    rw [hδ₂_ang, hδ₂_nrd, hδ₂_fn, htr_rep]
    have hnc₁ : δ₁ ∉ D.centerUnits := fun ⟨a, ha⟩ ↦ by
      rw [← ha] at hδ₁
      have h1 : D.trd (D.centerUnitsHom a).val = 2 * (a : F) := by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]
      have h2 : D.nrd (D.centerUnitsHom a).val = (a : F) ^ 2 := by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
      dsimp [IsIndefElliptic] at hδ₁; rw [h1, h2, map_mul, map_ofNat, map_pow] at hδ₁
      linarith [sq_nonneg (realEmb τ₀ (a : F))]
    have hN₁ : D.nrd δ₁.val ≠ 0 := fun h0 ↦ one_ne_zero (by
      have h1 := congrArg (fun u : D.Carrierˣ ↦ D.nrd u.val) (mul_inv_cancel δ₁)
      simp only [Units.val_mul, Units.val_one, map_mul, map_one, h0, zero_mul] at h1; exact h1.symm)
    let γ₁ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' !![0, -D.nrd δ₁.val; 1, D.trd δ₁.val]
      (by simpa [Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hN₁)
    have hγ₁_tr : Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F) = D.trd δ₁.val := by simp [γ₁, Matrix.trace_fin_two]
    have hγ₁_det : (γ₁.det : F) = D.nrd δ₁.val := by simp [γ₁, Matrix.det_fin_two]
    have hγ₁_ell : IsTotallyImaginaryElliptic γ₁ := fun τ ↦ by
      rw [hγ₁_tr, hγ₁_det]; by_cases hτ : τ = τ₀
      · subst hτ; exact hδ₁
      · let x : D.Carrier := ⟨0, δ₁.val.imI, δ₁.val.imJ, δ₁.val.imK⟩
        have hdiff : 4 * realEmb τ (D.nrd δ₁.val) - (realEmb τ (D.trd δ₁.val)) ^ 2 = 4 * realEmb τ (D.nrd x) := by
          simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
        have hram := hcurve.2 τ hτ
        have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hram
        have ha' : 0 < -realEmb τ D.a := neg_pos.mpr (lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha))
        have hb' : 0 < -realEmb τ D.b := neg_pos.mpr (lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb))
        have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg (neg_pos.mp ha') (neg_pos.mp hb')
        have hre : realEmb τ (D.nrd x) = (realEmb τ x.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 +
            (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.imK) ^ 2 := by
          simp [QuatAlg.nrd, quatNrd]; ring
        have hnn : 0 ≤ realEmb τ (D.nrd x) := by rw [hre]; positivity
        refine lt_of_sub_pos (lt_of_le_of_ne (by rw [hdiff]; positivity) (Ne.symm fun h0 ↦ hnc₁ ?_))
        have hx0 : x = 0 := by
          rw [hdiff] at h0; have h0' : realEmb τ (D.nrd x) = 0 := by linarith
          rw [hre] at h0'
          have t0 := sq_nonneg (realEmb τ x.re); have t1 := mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI))
          have t2 := mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)); have t3 := mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))
          ext <;> apply (realEmb τ).injective <;>
            simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero] <;>
            [exact sq_eq_zero_iff.mp (by linarith); exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha'.ne');
             exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb'.ne'); exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hab'.ne')]
        have himI : δ₁.val.imI = 0 := congrArg QuaternionAlgebra.imI hx0
        have himJ : δ₁.val.imJ = 0 := congrArg QuaternionAlgebra.imJ hx0
        have himK : δ₁.val.imK = 0 := congrArg QuaternionAlgebra.imK hx0
        exact ⟨Units.mk0 δ₁.val.re (fun h ↦ δ₁.ne_zero (QuaternionAlgebra.ext h himI himJ himK)),
          Units.ext <| QuaternionAlgebra.ext rfl (by simp [QuatAlg.centerUnitsHom]; exact himI.symm)
            (by simp [QuatAlg.centerUnitsHom]; exact himJ.symm)
            (by simp [QuatAlg.centerUnitsHom]; exact himK.symm)⟩
    obtain ⟨a, ha_eq⟩ := hz.1
    obtain ⟨ε, rfl, hεK⟩ := exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn 𝔫
      ((adelicSplitIso_centerUnitsIn_iff D e 𝔫 a).mp (ha_eq.symm ▸ hz))
    let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
    let γ₂ := Matrix.GeneralLinearGroup.scalar (Fin 2) aF * γ₁
    have hγ₂_ell : IsTotallyImaginaryElliptic γ₂ := isTotallyImaginaryElliptic_scalar_mul hγ₁_ell aF
    have htr_z : D.trd (δ₁ * z).val = Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) := by
      rw [← ha_eq]; change D.trd (δ₁.val * algebraMap F D.Carrier aF.val) = _
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have h1 : Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) = (aF : F) * D.trd δ₁.val := by
        rw [← hγ₁_tr]; simp [γ₂, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]; ring
      rw [h1]; simp [QuatAlg.trd, quatTrd]
    have hnrd_z : D.nrd (δ₁ * z).val = (γ₂.det : F) := by
      rw [← ha_eq]; change D.nrd (δ₁.val * algebraMap F D.Carrier aF.val) = _
      rw [map_mul, show D.nrd (algebraMap F D.Carrier aF.val) = (aF : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
      simp [γ₂, Matrix.GeneralLinearGroup.det_scalar, hγ₁_det, mul_comm]
    have hm1 := indef_archimedean_matching D τ₀ hcurve e hk δ₁ γ₁ hγ₁_ell hγ₁_tr.symm hγ₁_det.symm
    have hm2 := indef_archimedean_matching D τ₀ hcurve e hk (δ₁ * z) γ₂ hγ₂_ell htr_z hnrd_z
    have hang1 : indefEllAngle D τ₀ δ₁ = ellAngle γ₁ τ₀ := by
      dsimp only [indefEllAngle, ellAngle]; rw [hγ₁_tr, hγ₁_det]
    have hang2 : indefEllAngle D τ₀ (δ₁ * z) = ellAngle γ₂ τ₀ := by
      dsimp only [indefEllAngle, ellAngle]; rw [htr_z, hnrd_z]
    rw [← hang1] at hm1; rw [← hang2] at hm2; rw [hm1, hm2]
    have hplace (τ : InfinitePlace F) :
        ellOrbital1D k (ellAngle γ₂ τ) + ellOrbital1D k (-ellAngle γ₂ τ) =
          (if realEmb τ (aF : F) < 0 then (-1 : ℂ) ^ (k - 2) else 1) *
            (ellOrbital1D k (ellAngle γ₁ τ) + ellOrbital1D k (-ellAngle γ₁ τ)) := by
      have hdet_pos : 0 < realEmb τ (γ₁.det : F) := by nlinarith [hγ₁_ell τ, sq_nonneg (realEmb τ (Matrix.trace γ₁.1))]
      have hsin_ne : Real.sin (ellAngle γ₁ τ) ≠ 0 := by
        dsimp only [ellAngle]; set t := realEmb τ (Matrix.trace γ₁.1); set d := realEmb τ (γ₁.det : F)
        have hlt1 : (t / (2 * Real.sqrt d)) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hdet_pos))),
            mul_pow, Real.sq_sqrt hdet_pos.le]; linarith [hγ₁_ell τ]
        rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have htr2 : realEmb τ (Matrix.trace γ₂.1) = realEmb τ (aF : F) * realEmb τ (Matrix.trace γ₁.1) := by
        simp [γ₂, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]
      have hdet2 : realEmb τ (γ₂.det : F) = (realEmb τ (aF : F)) ^ 2 * realEmb τ (γ₁.det : F) := by
        simp [γ₂, Matrix.GeneralLinearGroup.det_scalar, sq]
      by_cases ha_neg : realEmb τ (aF : F) < 0
      · have hang : ellAngle γ₂ τ = Real.pi - ellAngle γ₁ τ := by
          simp only [ellAngle, htr2, hdet2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_neg ha_neg]
          rw [show realEmb τ (aF : F) * realEmb τ (Matrix.trace γ₁.1) /
              (2 * (-realEmb τ (aF : F) * Real.sqrt (realEmb τ (γ₁.det : F)))) =
              -(realEmb τ (Matrix.trace γ₁.1) / (2 * Real.sqrt (realEmb τ (γ₁.det : F)))) by
            field_simp [ha_neg.ne], Real.arccos_neg]
        simp only [ha_neg, ↓reduceIte]; rw [hang, ellOrbital1D_add_neg_pi_sub hk hsin_ne]
      · have ha_pos : 0 < realEmb τ (aF : F) :=
          lt_of_le_of_ne (not_lt.mp ha_neg) ((map_ne_zero _).mpr aF.ne_zero).symm
        have hang : ellAngle γ₂ τ = ellAngle γ₁ τ := by
          simp only [ellAngle, htr2, hdet2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha_pos.le]
          congr 1; field_simp [ha_pos.ne']
        simp only [ha_neg, ↓reduceIte]; rw [hang, one_mul]
    simp_rw [hplace, Finset.prod_mul_distrib]; suffices hsign :
        ∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℂ) ^ (k - 2) else 1) = 1 by
      rw [hsign, one_mul]
    have hite : ∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℂ) ^ (k - 2) else 1) =
        (∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℝ) else 1 : ℂ)) ^ (k - 2) := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun τ _ ↦ by split_ifs <;> simp
    have hprod_sgn : (∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℝ) else 1)) =
        Algebra.norm ℚ ((ε : 𝓞 F) : F) := by
      have h1 : (∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℝ) else 1) * |realEmb τ (aF : F)|) =
          ∏ τ : InfinitePlace F, realEmb τ (aF : F) := Finset.prod_congr rfl fun τ _ ↦ by
        split_ifs with h <;> [rw [abs_of_neg h]; rw [abs_of_nonneg (not_lt.mp h)]] <;> ring
      rw [Finset.prod_mul_distrib, prod_realEmb_eq_norm'] at h1
      have habs : (∏ τ : InfinitePlace F, |realEmb τ (aF : F)|) = 1 := by
        rw [← Finset.abs_prod, prod_realEmb_eq_norm']
        rcases norm_unit_eq_one_or_neg_one ε with h | h <;> simp [aF, h]
      rw [habs, mul_one] at h1; exact_mod_cast h1
    rw [hite, show (∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℝ) else 1 : ℂ)) =
        ((∏ τ : InfinitePlace F, (if realEmb τ (aF : F) < 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) by
      push_cast; exact Finset.prod_congr rfl fun τ _ ↦ by split_ifs <;> simp, hprod_sgn]
    rcases hZ ε hεK with hpos | ⟨m, hm⟩
    · rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; linarith]
    · have hev : Even (k - 2) := ⟨m - 1, by omega⟩
      rcases norm_unit_eq_one_or_neg_one ε with h1 | hm1 <;> [simp [h1]; simp [hm1, hev.neg_one_pow]]
  have hcent (t : D.Carrierˣ) : t ∈ quatProjCentralizer D K δ₂ ↔ g * t * g⁻¹ ∈ quatProjCentralizer D K δ₁ := by
    have heq : (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹ = g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹ := by
      have hdz : δ₁ = (g * δ₂ * g⁻¹) * z⁻¹ := by rw [hgd]; group
      calc (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹
          = (g * t * g⁻¹) * (g * δ₂ * g⁻¹) * (z⁻¹ * (g * t * g⁻¹)⁻¹) * z * (g * δ₂ * g⁻¹)⁻¹ := by rw [hdz]; group
        _ = g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹ := by
          rw [← quat_center_comm D (D.centerUnits.inv_mem hz.1) (g * t * g⁻¹)⁻¹]; group
    change _ ↔ (g * t * g⁻¹) * δ₁ * (g * t * g⁻¹)⁻¹ * δ₁⁻¹ ∈ D.centerUnitsIn K
    rw [heq]; exact ⟨fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h g, fun h ↦ by
      have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ h g⁻¹
      rwa [show g⁻¹ * (g * (t * δ₂ * t⁻¹ * δ₂⁻¹) * g⁻¹) * g⁻¹⁻¹ = t * δ₂ * t⁻¹ * δ₂⁻¹ by group] at h1⟩
  have hstab_dc {δa δb g' : D.Carrierˣ} {v : K} {x₁ x₂ : D.QuatAdelic}
      (hx : x₂ = D.diagEmb g' * x₁ * v.1)
      (hcent' : ∀ s, s ∈ quatProjCentralizer D K δa ↔ g' * s * g'⁻¹ ∈ quatProjCentralizer D K δb) :
      quatEllStabCard D K δa x₁ = quatEllStabCard D K δb x₂ := by
    dsimp only [quatEllStabCard]
    let S₁ := quatProjCentralizer D K δa ⊓ (K.map (MulAut.conj x₁).toMonoidHom).comap D.diagEmb
    let S₂ := quatProjCentralizer D K δb ⊓ (K.map (MulAut.conj x₂).toMonoidHom).comap D.diagEmb
    have hS (s : D.Carrierˣ) : s ∈ S₁ ↔ g' * s * g'⁻¹ ∈ S₂ :=
      ⟨fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦ ⟨(hcent' s).mp hs, ⟨v.1⁻¹ * k * v.1,
        K.mul_mem (K.mul_mem (K.inv_mem v.2) hk) v.2, by
          have hk' : x₁ * k * x₁⁻¹ = D.diagEmb s := hk_eq
          change x₂ * (v.1⁻¹ * k * v.1) * x₂⁻¹ = D.diagEmb (g' * s * g'⁻¹)
          rw [hx, map_mul, map_mul, map_inv, ← hk']; group⟩⟩,
       fun ⟨hs, ⟨k, hk, hk_eq⟩⟩ ↦ ⟨(hcent' s).mpr hs, ⟨v.1 * k * v.1⁻¹,
        K.mul_mem (K.mul_mem v.2 hk) (K.inv_mem v.2), by
          have hk' : x₂ * k * x₂⁻¹ = D.diagEmb (g' * s * g'⁻¹) := hk_eq
          change x₁ * (v.1 * k * v.1⁻¹) * x₁⁻¹ = D.diagEmb s
          calc x₁ * (v.1 * k * v.1⁻¹) * x₁⁻¹ = (D.diagEmb g')⁻¹ * (x₂ * k * x₂⁻¹) * D.diagEmb g' := by
                rw [hx]; group
            _ = D.diagEmb s := by rw [hk', map_mul, map_mul, map_inv]; group⟩⟩⟩
    let eS : S₁ ≃ S₂ := ⟨fun s ↦ ⟨g' * s.1 * g'⁻¹, (hS s.1).mp s.2⟩,
      fun s ↦ ⟨g'⁻¹ * s.1 * g', (hS (g'⁻¹ * s.1 * g')).mpr (by simp [mul_assoc])⟩,
      fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
    refine Nat.card_congr (Quotient.congr eS fun s₁ s₂ ↦ ?_)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change (s₁ : D.Carrierˣ)⁻¹ * (s₂ : D.Carrierˣ) ∈ D.centerUnitsIn K ↔
      (g' * s₁.1 * g'⁻¹)⁻¹ * (g' * s₂.1 * g'⁻¹) ∈ D.centerUnitsIn K
    rw [show (g' * s₁.1 * g'⁻¹)⁻¹ * (g' * s₂.1 * g'⁻¹) = g' * (s₁.1⁻¹ * s₂.1) * g'⁻¹ by group]
    exact ⟨fun h ↦ (D.instNormal_centerUnitsIn K).conj_mem _ h g', fun h ↦ by
      have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ h g'⁻¹
      rwa [show g'⁻¹ * (g' * (s₁.1⁻¹ * s₂.1) * g'⁻¹) * g'⁻¹⁻¹ = s₁.1⁻¹ * s₂.1 by group] at h1⟩
  have hrel_term {x₁ x₂ : D.QuatAdelic} (hx : (quatEllDoubleCosetSetoid D K δ₁).r x₁ x₂) :
      ((quatEllStabCard D K δ₁ x₁ : ℂ)⁻¹) * φ (e.toMulEquiv (x₁⁻¹ * D.diagEmb δ₁ * x₁)) =
        ((quatEllStabCard D K δ₁ x₂ : ℂ)⁻¹) * φ (e.toMulEquiv (x₂⁻¹ * D.diagEmb δ₁ * x₂)) := by
    obtain ⟨t, u, rfl⟩ := hx
    have hcent_t (s : D.Carrierˣ) : s ∈ quatProjCentralizer D K δ₁ ↔ t.1 * s * t.1⁻¹ ∈ quatProjCentralizer D K δ₁ :=
      ⟨fun hs ↦ (quatProjCentralizer D K δ₁).mul_mem ((quatProjCentralizer D K δ₁).mul_mem t.2 hs)
        ((quatProjCentralizer D K δ₁).inv_mem t.2),
       fun hs ↦ by
        have h := (quatProjCentralizer D K δ₁).mul_mem
          ((quatProjCentralizer D K δ₁).mul_mem ((quatProjCentralizer D K δ₁).inv_mem t.2) hs) t.2
        rwa [show t.1⁻¹ * (t.1 * s * t.1⁻¹) * t.1 = s by group] at h⟩
    have hstab := hstab_dc (δa := δ₁) (δb := δ₁) (g' := t.1) (v := u) (x₁ := x₁) (x₂ := D.diagEmb t.1 * x₁ * u.1)
      rfl hcent_t
    let z' : D.Carrierˣ := t.1⁻¹ * δ₁ * t.1 * δ₁⁻¹
    have hz' : z' ∈ D.centerUnitsIn K := (quatProjCentralizer D K δ₁).inv_mem t.2
    have htz' : t.1⁻¹ * δ₁ * t.1 = δ₁ * z' :=
      (show t.1⁻¹ * δ₁ * t.1 = z' * δ₁ by simp [z']).trans (quat_center_comm D hz'.1 δ₁).symm
    have hconj' : (D.diagEmb t.1 * x₁ * u.1)⁻¹ * D.diagEmb δ₁ * (D.diagEmb t.1 * x₁ * u.1) =
        u.1⁻¹ * ((x₁⁻¹ * D.diagEmb δ₁ * x₁) * (D.diagEmb z' * u.1)) := by
      calc (D.diagEmb t.1 * x₁ * u.1)⁻¹ * D.diagEmb δ₁ * (D.diagEmb t.1 * x₁ * u.1)
          = u.1⁻¹ * x₁⁻¹ * D.diagEmb (t.1⁻¹ * δ₁ * t.1) * x₁ * u.1 := by rw [map_mul, map_mul, map_inv]; group
        _ = u.1⁻¹ * (x₁⁻¹ * D.diagEmb δ₁ * (D.diagEmb z' * x₁) * u.1) := by rw [htz', map_mul]; group
        _ = u.1⁻¹ * ((x₁⁻¹ * D.diagEmb δ₁ * x₁) * (D.diagEmb z' * u.1)) := by
          rw [← quat_diagEmb_center_comm D hz'.1 x₁]; group
    rw [hstab]; congr 1
    conv_rhs => rw [hconj', map_mul, hφ.1 (e.toMulEquiv u.1⁻¹) (K.inv_mem u.2), map_mul,
      hφ.2.1 (e.toMulEquiv (D.diagEmb z' * u.1)) (K.mul_mem hz'.2 u.2)]
  let ψ : Quotient (quatEllDoubleCosetSetoid D K δ₂) ≃ Quotient (quatEllDoubleCosetSetoid D K δ₁) :=
    { toFun := Quotient.map (fun x ↦ D.diagEmb g * x) fun _ _ ⟨t, u, hxy⟩ ↦
        ⟨⟨g * t.1 * g⁻¹, (hcent t.1).mp t.2⟩, u, by rw [hxy, map_mul, map_mul, map_inv]; group⟩
      invFun := Quotient.map (fun x ↦ D.diagEmb g⁻¹ * x) fun _ _ ⟨t, u, hxy⟩ ↦
        ⟨⟨g⁻¹ * t.1 * g, (hcent (g⁻¹ * t.1 * g)).mpr (by rw [show g * (g⁻¹ * t.1 * g) * g⁻¹ = t.1 by group]; exact t.2)⟩,
         u, by rw [hxy, map_mul, map_mul, map_inv]; group⟩
      left_inv q := by induction q using Quotient.inductionOn' with | h x =>
        change Quotient.mk _ (D.diagEmb g⁻¹ * (D.diagEmb g * x)) = Quotient.mk _ x
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv q := by induction q using Quotient.inductionOn' with | h x =>
        change Quotient.mk _ (D.diagEmb g * (D.diagEmb g⁻¹ * x)) = Quotient.mk _ x
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] }
  dsimp only [indefConjTerm]; rw [harch_eq]; congr 1
  refine (tsum_congr fun q ↦ ?_).trans (Equiv.tsum_eq ψ fun q ↦
    ((quatEllStabCard D K δ₁ q.out : ℂ)⁻¹) * φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ₁ * q.out)))
  have hstab := hstab_dc (δa := δ₂) (δb := δ₁) (v := (1 : K)) (x₁ := q.out) (x₂ := D.diagEmb g * q.out) (by simp) hcent
  have heq : Quotient.mk (quatEllDoubleCosetSetoid D K δ₁) (D.diagEmb g * q.out) = ψ q := by
    (conv_rhs => rw [← Quotient.out_eq q]); rfl
  have hq : (quatEllDoubleCosetSetoid D K δ₁).r (D.diagEmb g * q.out) (ψ q).out :=
    Quotient.exact (heq.trans (Quotient.out_eq (ψ q)).symm)
  have hφ_eq : φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb δ₂ * q.out)) =
      φ (e.toMulEquiv ((D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out))) := by
    have hzc : g⁻¹ * z⁻¹ * g = z⁻¹ := by rw [quat_center_comm D (D.centerUnits.inv_mem hz.1) g⁻¹]; group
    have h1 : D.diagEmb (g⁻¹ * δ₁ * g) = D.diagEmb δ₂ * D.diagEmb z⁻¹ := by
      rw [← hzc, ← map_mul, show δ₂ * (g⁻¹ * z⁻¹ * g) = g⁻¹ * (g * δ₂ * g⁻¹ * z⁻¹) * g by group, hgd]; congr 1; group
    have h2 : (D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out) =
        (q.out⁻¹ * D.diagEmb δ₂ * q.out) * D.diagEmb z⁻¹ := by
      calc (D.diagEmb g * q.out)⁻¹ * D.diagEmb δ₁ * (D.diagEmb g * q.out)
          = q.out⁻¹ * D.diagEmb (g⁻¹ * δ₁ * g) * q.out := by rw [mul_inv_rev, map_mul, map_mul, map_inv]; group
        _ = q.out⁻¹ * D.diagEmb δ₂ * (D.diagEmb z⁻¹ * q.out) := by rw [h1]; group
        _ = (q.out⁻¹ * D.diagEmb δ₂ * q.out) * D.diagEmb z⁻¹ := by
          rw [← quat_diagEmb_center_comm D (D.centerUnits.inv_mem hz.1) q.out]; group
    conv_rhs => rw [h2, map_mul, hφ.2.1 (e.toMulEquiv (D.diagEmb z⁻¹)) (K.inv_mem hz.2)]
  rw [hstab, hφ_eq, hrel_term hq]

end Lib.HilbertGalois
