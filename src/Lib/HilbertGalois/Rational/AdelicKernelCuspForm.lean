module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
import Lib.General.NumberTheory.CoefficientRings
import Lib.HilbertGalois.Rational.KernelAllCuspsZero
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelLiftProps
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.SquareClassMatrixProps
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Analytic.Forms
import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.HilbertModularForms.Analytic.PolarizationData
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Adelic cusp-form and nebentypus membership of `kernelLiftAdelic`

* `kernelLiftAdelic_mem_CuspForms`: `kernelLiftAdelic ∈ CuspForms k (K1 𝔫')` via
  `ofComponents_mem_CuspForms`, `kernelLiftComponents_gamma_inv`, and
  `tendsto_slash_kernelLiftFun_atImInfty`.
* `diamond_kernelLiftAdelic`: diamond eigenform property `S(𝔞) F = χ'([𝔞]) • F` for all
  `𝔞 ∈ idealsPrimeTo (narrowRayModulus 𝔫')`.
* `kernelLiftAdelic_mem_CuspFormsChar`: `F ∈ CuspFormsChar k 𝔫' (liftNebentypus d 𝔫 ψ)`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

open IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum

private abbrev RQ (d : ℕ) := realQuadField d
private abbrev RQA (d : ℕ) := 𝔸ᶠ[𝓞 (realQuadField d), realQuadField d]

private lemma scalarGL_comm {F : Type*} [Field F] [NumberField F] (r : 𝔸ᶠ[𝓞 F, F]ˣ) (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    M * scalarGL r = scalarGL r * M := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  have hd : (scalarGL r : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = Matrix.diagonal fun _ ↦ (r : 𝔸ᶠ[𝓞 F, F]) := rfl
  rw [Units.val_mul, Units.val_mul, hd, Matrix.mul_diagonal, Matrix.diagonal_mul]; exact mul_comm _ _

private lemma diamond_mem_ModularForms {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : diamond 𝔫 𝔞 f ∈ ModularForms k (K1 𝔫) := by
  let y := primeToIdele 𝔫 𝔞
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_, mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩,
    fun g ↦ hf.1.2 (g * scalarGL y)⟩, fun g ↦ hf.2 (g * scalarGL y)⟩
  · simpa [diamond, rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL y)
  · change f z ((g * u) * scalarGL y) = f z (g * scalarGL y); rw [mul_assoc g u, scalarGL_comm y u, ← mul_assoc g (scalarGL y) u]
    exact mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z (g * scalarGL y)

private lemma squareClassIdele_apply_eq_one (d : ℕ) (𝔫' : (Ideal (𝓞 (RQ d)))⁰)
    (hsurj : ∀ c : NarrowClassGroup (RQ d), ∃ b, b⁻¹ ^ 2 = c) (c : NarrowClassGroup (RQ d)) {v : HeightOneSpectrum (𝓞 (RQ d))} (hv : v.asIdeal ∣ 𝔫'.1) :
    ((squareClassIdele d 𝔫' hsurj c : (RQA d)ˣ) : RQA d) v = 1 := by
  unfold squareClassIdele; split_ifs <;> [simp; exact primeToIdele_apply_eq_one 𝔫' _ hv]

private lemma conj_componentRep_one_K1 {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (𝔫' : (Ideal (𝓞 (RQ d)))⁰) (P' : PolarizationData (RQ d)) (ht1 : P'.t 1 = 1) :
    ∃ 𝔪 : (Ideal (𝓞 (RQ d)))⁰, 𝔪.1 ≤ 𝔫'.1 ∧ ∀ u ∈ K1 𝔪, (componentRep P' 1)⁻¹ * u * componentRep P' 1 ∈ K1 𝔫' := by
  have hsqrt_ne : realQuadSqrtMem d ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := RQ d) (by simpa [h0] using (Subtype.ext (realQuadSqrt_sq d) : (realQuadSqrtMem d) ^ 2 = d).symm))
  let 𝔰 : (Ideal (𝓞 (RQ d)))⁰ := ⟨Ideal.span {realQuadSqrtInt d}, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact fun h0 ↦ hsqrt_ne (congrArg (algebraMap (𝓞 (RQ d)) (RQ d)) h0))⟩
  let 𝔪 : (Ideal (𝓞 (RQ d)))⁰ := 𝔰 * 𝔫'; refine ⟨𝔪, Ideal.mul_le_right, fun u hu ↦ ?_⟩; let ϖ₁ := P'.ϖ 1
  have hϖ₁ : toFractionalIdeal ϖ₁ = (FractionalIdeal.spanSingleton (𝓞 (RQ d))⁰ (realQuadSqrtMem d)⁻¹ : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) := by
    rw [P'.toFractionalIdeal_ϖ 1, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, ht1, Units.val_one, inv_one, one_mul, realQuad_dual_one_eq hd hd8]
  have hϖ₁_inv_int : ((ϖ₁⁻¹ : (RQA d)ˣ) : RQA d) ∈ integralAdeles (𝓞 (RQ d)) (RQ d) := by
    rw [← toFractionalIdeal_le_one_iff, show (toFractionalIdeal ϖ₁⁻¹ : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) = FractionalIdeal.spanSingleton (𝓞 (RQ d))⁰ (realQuadSqrtMem d) from by
      rw [map_inv, Units.val_inv_eq_inv_val, hϖ₁, FractionalIdeal.spanSingleton_inv, inv_inv], FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff]
    exact ⟨realQuadSqrtInt d, rfl⟩
  let t_𝔫 := idealIdele (FractionalIdeal.mk0 (RQ d) 𝔫')
  have ht_𝔫 : toFractionalIdeal t_𝔫 = FractionalIdeal.mk0 (RQ d) 𝔫' := toFractionalIdeal_idealIdele _
  have ht_𝔫_int : (t_𝔫 : RQA d) ∈ integralAdeles (𝓞 (RQ d)) (RQ d) := by rw [← toFractionalIdeal_le_one_iff, ht_𝔫]; exact FractionalIdeal.coeIdeal_le_one
  let s_id : (RQA d)ˣ := Units.map (algebraMap (RQ d) (RQA d)).toMonoidHom (Units.mk0 (realQuadSqrtMem d) hsqrt_ne)
  have hs_id : toFractionalIdeal s_id = FractionalIdeal.mk0 (RQ d) 𝔰 := Units.ext <| by
    rw [show toFractionalIdeal s_id = toPrincipalIdeal (𝓞 (RQ d)) (RQ d) _ from toFractionalIdeal_unitEmbedding _, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_span_singleton]; rfl
  have hϖs_int : ((ϖ₁ * s_id : (RQA d)ˣ) : RQA d) ∈ integralAdeles (𝓞 (RQ d)) (RQ d) := by
    rw [← toFractionalIdeal_le_one_iff]; have hs_sp : (toFractionalIdeal s_id : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) = FractionalIdeal.spanSingleton (𝓞 (RQ d))⁰ (realQuadSqrtMem d) := by
      rw [hs_id, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_span_singleton]; rfl
    rw [show (toFractionalIdeal (ϖ₁ * s_id) : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) = 1 by
      simp only [map_mul, Units.val_mul, hϖ₁, hs_sp]; rw [← FractionalIdeal.spanSingleton_inv, inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hsqrt_ne)]]
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have h𝔫0 : 𝔫'.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2
  have hmat_conj : ∀ v : GL (Fin 2) (RQA d), (((componentRep P' 1)⁻¹ * v * componentRep P' 1 : GL (Fin 2) (RQA d)) : Matrix (Fin 2) (Fin 2) (RQA d)) =
      !![(v : Matrix (Fin 2) (Fin 2) (RQA d)) 0 0, ((ϖ₁⁻¹ : (RQA d)ˣ) : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 0 1; (ϖ₁ : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0, (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 1] := fun v ↦ by
    have hinv_rep : (componentRep P' 1)⁻¹ = diagGL ϖ₁⁻¹ 1 := by rw [componentRep, diagGL, diagGL, ← map_inv]; congr 1; ext i; fin_cases i <;> simp [ϖ₁]
    rw [Units.val_mul, Units.val_mul, hinv_rep, componentRep, diagGL, diagGL, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
    refine Matrix.ext fun a b ↦ ?_; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> [ (simp [ϖ₁]; rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]); simp [ϖ₁]; simp [ϖ₁, mul_comm]; simp ]
  have h10_mem : ∀ v ∈ K1 𝔪, (ϖ₁ : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0 ∈ finiteAdelicIdeal (FractionalIdeal.mk0 (RQ d) 𝔫') := fun v hv ↦ by
    obtain ⟨_, _, hvc, _⟩ := mem_level1_iff.mp hv
    have hc_fin : (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0 ∈ finiteAdelicIdeal (toFractionalIdeal (s_id * t_𝔫)) := by
      rw [map_mul, hs_id, ht_𝔫, ← map_mul]; exact coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hvc
    rw [mem_finiteAdelicIdeal_iff (s_id * t_𝔫) rfl] at hc_fin; rw [mem_finiteAdelicIdeal_iff t_𝔫 ht_𝔫]
    have hmul : ((t_𝔫⁻¹ : (RQA d)ˣ) : RQA d) * ((ϖ₁ : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0) =
        ((ϖ₁ * s_id : (RQA d)ˣ) : RQA d) * ((((s_id * t_𝔫)⁻¹ : (RQA d)ˣ) : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0) := by
      simp only [Units.val_mul, mul_inv_rev]
      calc _ = ((t_𝔫⁻¹ : (RQA d)ˣ) : RQA d) * ((ϖ₁ : RQA d) * (v : Matrix (Fin 2) (Fin 2) (RQA d)) 1 0) * ((s_id * s_id⁻¹ : (RQA d)ˣ) : RQA d) := by simp
        _ = _ := by rw [Units.val_mul]; ring
    rw [hmul]; exact mul_mem hϖs_int hc_fin
  have hconj_int : ∀ v ∈ K1 𝔪, ∀ i j : Fin 2, (((componentRep P' 1)⁻¹ * v * componentRep P' 1 : GL (Fin 2) (RQA d)) : Matrix (Fin 2) (Fin 2) (RQA d)) i j ∈ integralAdeles (𝓞 (RQ d)) (RQ d) := fun v hv i j ↦ by
    obtain ⟨hv_int, _, _⟩ := mem_level1_iff.mp hv; rw [hmat_conj v]
    fin_cases i <;> fin_cases j <;> [ exact hv_int 0 0; exact mul_mem hϖ₁_inv_int (hv_int 0 1);
      (have hf := h10_mem v hv; rw [mem_finiteAdelicIdeal_iff t_𝔫 ht_𝔫] at hf; simpa [← mul_assoc] using mul_mem ht_𝔫_int hf); exact hv_int 1 1 ]
  obtain ⟨hu_int, _, _, hud⟩ := mem_level1_iff.mp hu
  refine mem_level1_iff.mpr ⟨hconj_int u hu, fun i j ↦ by
      rw [show ((componentRep P' 1)⁻¹ * u * componentRep P' 1)⁻¹ = (componentRep P' 1)⁻¹ * u⁻¹ * componentRep P' 1 by group]; exact hconj_int u⁻¹ (inv_mem hu) i j,
    by rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]; simpa [hmat_conj u] using h10_mem u hu, ?_⟩
  rw [show (⟨_, hconj_int u hu 1 1⟩ - 1 : integralAdeles (𝓞 (RQ d)) (RQ d)) = ⟨_, hu_int 1 1⟩ - 1 from Subtype.ext (by simp [hmat_conj u])]
  exact completedIdeal_mono (RQ d) Ideal.mul_le_right hud

private lemma char_liftNebentypus_idealClass {d : ℕ} (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔮 : integralIdealsPrimeTo (narrowRayModulus (liftLevel d (dLevel d 𝔫)))) :
    (liftNebentypus d 𝔫 ψ (idealClass (narrowRayModulus (liftLevel d (dLevel d 𝔫))) 𝔮) : ℂ) = ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔮.1 : ZMod (Ideal.absNorm 𝔫.1)) := by
  have hN_d := absNorm_mem_integralIdealsPrimeTo d (dLevel d 𝔫) 𝔮.2
  have hmod : narrowRayModulus 𝔫 ∣ narrowRayModulus (dLevel d 𝔫) := Modulus.dvd_iff.mpr ⟨dvd_dLevel d 𝔫, Finset.Subset.refl _⟩
  have hN := integralIdealsPrimeTo_antitone hmod hN_d
  have hz' : Algebra.norm ℤ (Ideal.absNorm 𝔮.1 : 𝓞 ℚ) = (Ideal.absNorm 𝔮.1 : ℤ) := by
    exact_mod_cast (by rw [Algebra.coe_norm_int]; simp : ((Algebra.norm ℤ (Ideal.absNorm 𝔮.1 : 𝓞 ℚ) : ℤ) : ℚ) = (Ideal.absNorm 𝔮.1 : ℚ))
  have hnorm_span : Ideal.absNorm (Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}) = Ideal.absNorm 𝔮.1 := by rw [Ideal.absNorm_span_singleton, hz', Int.natAbs_natCast]
  rw [show liftNebentypus d 𝔫 ψ (idealClass (narrowRayModulus (liftLevel d (dLevel d 𝔫))) 𝔮) = ψ (idealClass (narrowRayModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩) by
    simp only [liftNebentypus, liftChar, MonoidHom.comp_apply, normRayClassMap_idealClass d (dLevel d 𝔫) 𝔮.1 𝔮.2 hN_d, dLevelChar, narrowClassMap]
    rw [classMap_idealClass]; congr 2; exact Subtype.ext (coe_integralIdealsPrimeToInclusion _ _)]
  have hcop : (Ideal.absNorm 𝔮.1).Coprime (Ideal.absNorm 𝔫.1) := by
    rw [← hnorm_span]; exact (isCoprimeTo_ratModulus_iff (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hN)).1).mp (narrowRayModulus_eq_ratModulus 𝔫 ▸ Modulus.mem_integralIdealsPrimeTo.mp hN)
  have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have h_coe : ((ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) = (Ideal.absNorm 𝔮.1 : ZMod (Ideal.absNorm 𝔫.1)) := by
    have aux : ∀ (𝔪 : Modulus ℚ) (h : 𝔪 = ratModulus (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫)) (J : integralIdealsPrimeTo 𝔪),
        ((h.symm.rec (motive := fun 𝔪' _ ↦ RayClassGroup 𝔪' ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ) (ratModulusEquivZMod (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫)) (idealClass 𝔪 J) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) = Ideal.absNorm (J : Ideal (𝓞 ℚ)) := by
      rintro _ rfl J; exact coe_ratModulusEquivZMod_idealClass _ _ J
    have h1 : ((ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) = Ideal.absNorm (Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}) :=
      aux (narrowRayModulus 𝔫) (narrowRayModulus_eq_ratModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩
    rwa [hnorm_span] at h1
  have heq : ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩) = hunit.unit := Units.ext h_coe
  rw [show idealClass (narrowRayModulus 𝔫) ⟨Ideal.span {(Ideal.absNorm 𝔮.1 : 𝓞 ℚ)}, hN⟩ = (ratNarrowRayEquivZMod 𝔫).symm hunit.unit by rw [← heq, MulEquiv.symm_apply_apply]]
  conv_rhs => rw [← hunit.unit_spec, ratDirichletChar, MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

private lemma norm_eq_of_sub_mem_span_nat {K : Type*} [Field K] [NumberField K] {N : ℕ} {a b : 𝓞 K}
    (h : b - a ∈ Ideal.span {(N : 𝓞 K)}) : ((Algebra.norm ℤ b : ℤ) : ZMod N) = ((Algebra.norm ℤ a : ℤ) : ZMod N) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h; have hb_eq : b = a + (N : 𝓞 K) * c := eq_add_of_sub_eq hc |>.trans (add_comm _ _)
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  have hmat : (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B b) = (Int.castRingHom (ZMod N)).mapMatrix (Algebra.leftMulMatrix B a) := by
    ext i j; simp [hb_eq, map_add, map_mul, map_natCast, Matrix.mul_apply, Matrix.natCast_apply]; rw [ZMod.natCast_self, zero_mul]
  rw [Algebra.norm_eq_matrix_det B, Algebra.norm_eq_matrix_det B]
  change (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B b).det = (Int.castRingHom (ZMod N)) (Algebra.leftMulMatrix B a).det
  rw [RingHom.map_det, RingHom.map_det, hmat]

/-- `kernelLiftAdelic` lies in `CuspForms k (K1 (liftLevel d (dLevel d 𝔫)))`. -/
theorem kernelLiftAdelic_mem_CuspForms {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    kernelLiftAdelic d k 𝔫 ψ hsurj g ∈
      CuspForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let P' := squareClassPolarization d 𝔫' hsurj; have ht1 : P'.t 1 = 1 := squareClassPolarization_t_one d 𝔫' hsurj
  refine ofComponents_mem_CuspForms P' (fun c δ hδ ↦ kernelLiftComponents_gamma_inv hd8 hk3 𝔫 ψ hsurj g c hδ) (fun c ↦ ?_) (fun c γ hγ ↦ ?_)
  · exact ((isHolomorphic_kernelLiftFun hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hg).slash (k : ℤ) (inv_mem (squareClassMatrix_spec d 𝔫' hsurj c).2.1)).smul _
  · have hγc : (squareClassMatrix d 𝔫' hsurj c)⁻¹ ∈ GL2Plus (RQ d) := inv_mem (squareClassMatrix_spec d 𝔫' hsurj c).2.1
    have hzero := tendsto_slash_kernelLiftFun_atImInfty hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 hg (mul_mem hγc hγ)
    rw [show slash (k : ℤ) γ (kernelLiftComponents d k 𝔫 ψ hsurj g c) = charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d 𝔫' hsurj c).1 •
        slash (k : ℤ) ((squareClassMatrix d 𝔫' hsurj c)⁻¹ * γ) (kernelLiftFun d k 𝔫 ψ g) by
      rw [slash_mul (k : ℤ) hγc hγ]; ext z; simp only [kernelLiftComponents, slash, Pi.smul_apply, smul_eq_mul, 𝔫']; ring]
    simpa [Pi.smul_def, smul_eq_mul] using hzero.const_smul (charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d 𝔫' hsurj c).1)

/-- Diamond eigenform property `S(𝔞) F = (liftNebentypus d 𝔫 ψ)([𝔞]) • F` for all prime-to-`𝔫'`
fractional ideals `𝔞`. -/
theorem diamond_kernelLiftAdelic {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (𝔞 : idealsPrimeTo (narrowRayModulus (liftLevel d (dLevel d 𝔫)))) :
    diamond (liftLevel d (dLevel d 𝔫)) 𝔞 (kernelLiftAdelic d k 𝔫 ψ hsurj g) =
      (liftNebentypus d 𝔫 ψ
        (rayClassMk (narrowRayModulus (liftLevel d (dLevel d 𝔫))) 𝔞) : ℂ) •
        kernelLiftAdelic d k 𝔫 ψ hsurj g := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let P' := squareClassPolarization d 𝔫' hsurj; let F := kernelLiftAdelic d k 𝔫 ψ hsurj g; let χ' := liftNebentypus d 𝔫 ψ
  have ht1 : P'.t 1 = 1 := squareClassPolarization_t_one d 𝔫' hsurj
  have hF_mod : F ∈ ModularForms (k : ℤ) (K1 𝔫') := CuspForms_le_ModularForms (k : ℤ) (K1 𝔫') (kernelLiftAdelic_mem_CuspForms hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg)
  refine component_injective P' (k : ℤ) 𝔫' (diamond_mem_ModularForms 𝔞 hF_mod) ((ModularForms (k : ℤ) (K1 𝔫')).smul_mem _ hF_mod) ?_; ext c z
  let c₁ : NarrowClassGroup (RQ d) := c * (NarrowClassGroup.mk (𝔞 : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ))⁻¹ ^ 2
  let 𝔟 := squareClassIdeal d 𝔫' hsurj c; let 𝔟₁ := squareClassIdeal d 𝔫' hsurj c₁; let x_c := squareClassIdele d 𝔫' hsurj c; let x₁ := squareClassIdele d 𝔫' hsurj c₁; let y := primeToIdele 𝔫' 𝔞
  obtain ⟨z_pr, hz_pr, hz_eq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp ((narrowClass_inv_sq_bijective hd8).injective (by
    rw [show (NarrowClassGroup.mk (FractionalIdeal.mk0 (RQ d) 𝔟₁))⁻¹ ^ 2 = c₁ by simpa [P', 𝔟₁, squareClassPolarization] using P'.mk_t c₁, map_mul, mul_inv, mul_pow,
      show (NarrowClassGroup.mk (FractionalIdeal.mk0 (RQ d) 𝔟))⁻¹ ^ 2 = c by simpa [P', 𝔟, squareClassPolarization] using P'.mk_t c] :
      (NarrowClassGroup.mk (FractionalIdeal.mk0 (RQ d) 𝔟₁))⁻¹ ^ 2 = (NarrowClassGroup.mk (FractionalIdeal.mk0 (RQ d) 𝔟 * (𝔞 : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ)))⁻¹ ^ 2))
  obtain ⟨α, hα_tp, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz_pr
  have hα_ideal : toPrincipalIdeal (𝓞 (RQ d)) (RQ d) α * FractionalIdeal.mk0 (RQ d) 𝔟₁ = FractionalIdeal.mk0 (RQ d) 𝔟 * (𝔞 : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) := by rw [mul_comm]; exact hz_eq
  let α_id : (RQA d)ˣ := Units.map (algebraMap (RQ d) (RQA d)).toMonoidHom α; let u₀ : (RQA d)ˣ := (x_c * y)⁻¹ * (α_id * x₁)
  have hu₀_int : u₀ ∈ integralUnits (𝓞 (RQ d)) (RQ d) := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, show toFractionalIdeal α_id = toPrincipalIdeal (𝓞 (RQ d)) (RQ d) α from toFractionalIdeal_unitEmbedding α,
      toFractionalIdeal_squareClassIdele, toFractionalIdeal_squareClassIdele, toFractionalIdeal_primeToIdele, hα_ideal, inv_mul_cancel]
  have hu₀_at : ∀ v : HeightOneSpectrum (𝓞 (RQ d)), v.asIdeal ∣ 𝔫'.1 → (u₀ : RQA d) v = (α_id : RQA d) v := fun v hv ↦ by
    rw [show u₀ = (x_c * y)⁻¹ * (α_id * x₁) from rfl, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply,
      squareClassIdele_apply_eq_one d 𝔫' hsurj c hv, primeToIdele_apply_eq_one 𝔫' 𝔞 hv, mul_one, inv_one, one_mul, Units.val_mul, FiniteAdeleRing.mul_apply,
      squareClassIdele_apply_eq_one d 𝔫' hsurj c₁ hv, mul_one]
  obtain ⟨𝔪, h𝔪_le, h𝔪_conj⟩ := conj_componentRep_one_K1 Fact.out hd8 𝔫' P' ht1
  obtain ⟨τ, hτ_det, u₁, hu₁, hτ_eq⟩ := exists_sl2_approx_level1 𝔪 (g := diagGL u₀ u₀⁻¹) (by simp [diagGL, TauCeti.det_diagGL])
  have hτ_mem : τ ∈ GL2Plus (RQ d) := by simp [mem_GL2Plus_iff, hτ_det]
  let w' : GL (Fin 2) (RQA d) := (componentRep P' 1)⁻¹ * u₁ * componentRep P' 1; have hw'_K1 : w' ∈ K1 𝔫' := h𝔪_conj u₁ hu₁
  let γ_c := squareClassMatrix d 𝔫' hsurj c; let γ₁ := squareClassMatrix d 𝔫' hsurj c₁
  obtain ⟨_, hγc_pos, u_c, hu_c, hgc⟩ := squareClassMatrix_spec d 𝔫' hsurj c; obtain ⟨_, hγ₁_pos, u_c₁, hu_c₁, hg₁⟩ := squareClassMatrix_spec d 𝔫' hsurj c₁
  let scα : GL (Fin 2) (RQ d) := Matrix.GeneralLinearGroup.scalar (Fin 2) α
  have hscα_pos : scα ∈ GL2Plus (RQ d) := by rw [mem_GL2Plus_iff]; simp only [scα, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, sq]; exact hα_tp.mul hα_tp
  let γ_tot : GL (Fin 2) (RQ d) := γ_c * scα * τ * γ₁⁻¹; let u_tot : GL (Fin 2) (RQA d) := u_c₁⁻¹ * w' * diagGL (u₀⁻¹ ^ 2) 1 * u_c
  have hγ_tot_pos : γ_tot ∈ GL2Plus (RQ d) := mul_mem (mul_mem (mul_mem hγc_pos hscα_pos) hτ_mem) (inv_mem hγ₁_pos)
  have hu_tot_K1 : u_tot ∈ K1 𝔫' := mul_mem (mul_mem (mul_mem (inv_mem (principalLevel_le_level1 (RQ d) 𝔫'.1 hu_c₁)) hw'_K1)
    (diagGL_mem_K1_of_mem_integralUnits 𝔫' (pow_mem (inv_mem hu₀_int) 2))) (principalLevel_le_level1 (RQ d) 𝔫'.1 hu_c)
  have hscα_eq : diagEmb scα = scalarGL α_id := Units.ext <| Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [scα, diagEmb, scalarGL, α_id, Algebra.algebraMap_eq_smul_one]
  have hdiag_split : scalarGL u₀⁻¹ = diagGL u₀ u₀⁻¹ * diagGL (u₀⁻¹ ^ 2) 1 := by
    have h1 : scalarGL u₀⁻¹ = diagGL u₀⁻¹ u₀⁻¹ := Units.ext <| Matrix.ext fun i j ↦ by
      rw [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagGL, TauCeti.diagGL_apply]; fin_cases i <;> fin_cases j <;> rfl
    rw [h1, diagGL, diagGL, diagGL, ← map_mul]; congr 1; ext i; fin_cases i <;> simp [sq]
  have hcomp_comm : componentRep P' 1 * diagGL u₀ u₀⁻¹ = diagGL u₀ u₀⁻¹ * componentRep P' 1 :=
    Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [componentRep, diagGL, TauCeti.diagGL_coe, Units.val_mul, mul_comm]
  have hdecomp : componentRep P' c * scalarGL y = diagEmb γ_tot * componentRep P' c₁ * u_tot := by
    have h1 : componentRep P' 1 * scalarGL x₁ = (diagEmb γ₁)⁻¹ * componentRep P' c₁ * u_c₁⁻¹ :=
      calc _ = (diagEmb γ₁)⁻¹ * (diagEmb γ₁ * componentRep P' 1 * scalarGL x₁ * u_c₁) * u_c₁⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← hg₁]
    have hcomm1 : componentRep P' 1 * (scalarGL α_id * scalarGL x₁ * diagGL u₀ u₀⁻¹) = diagEmb scα * (componentRep P' 1 * diagGL u₀ u₀⁻¹) * scalarGL x₁ := by
      rw [hscα_eq, mul_assoc (scalarGL α_id), ← scalarGL_comm x₁ (diagGL u₀ u₀⁻¹), ← mul_assoc (componentRep P' 1), scalarGL_comm α_id (componentRep P' 1)]; simp only [mul_assoc]
    calc componentRep P' c * scalarGL y = diagEmb γ_c * componentRep P' 1 * (scalarGL x_c * scalarGL y) * u_c := by
          dsimp only [P', γ_c, x_c]; rw [hgc, mul_assoc _ u_c, scalarGL_comm y u_c]; simp only [mul_assoc]
      _ = diagEmb γ_c * componentRep P' 1 * (scalarGL α_id * scalarGL x₁ * diagGL u₀ u₀⁻¹) * diagGL (u₀⁻¹ ^ 2) 1 * u_c := by
          rw [← map_mul scalarGL x_c y, show x_c * y = α_id * x₁ * u₀⁻¹ by simp [u₀, mul_assoc], map_mul, map_mul, hdiag_split]; simp only [mul_assoc]
      _ = diagEmb γ_c * diagEmb scα * (componentRep P' 1 * diagGL u₀ u₀⁻¹) * scalarGL x₁ * diagGL (u₀⁻¹ ^ 2) 1 * u_c := by
          rw [mul_assoc (diagEmb γ_c) (componentRep P' 1), hcomm1]; simp only [mul_assoc]
      _ = diagEmb γ_c * diagEmb scα * diagEmb τ * (componentRep P' 1 * scalarGL x₁) * w' * diagGL (u₀⁻¹ ^ 2) 1 * u_c := by
          rw [hcomp_comm, hτ_eq]
          calc _ = diagEmb γ_c * diagEmb scα * diagEmb τ * (componentRep P' 1 * (w' * scalarGL x₁)) * diagGL (u₀⁻¹ ^ 2) 1 * u_c := by
                  rw [mul_assoc (diagEmb τ) u₁, show u₁ * componentRep P' 1 = componentRep P' 1 * w' by simp [w', mul_assoc]]; simp only [mul_assoc]
            _ = _ := by rw [scalarGL_comm x₁ w']; simp only [mul_assoc]
      _ = diagEmb γ_tot * componentRep P' c₁ * u_tot := by rw [h1]; simp only [γ_tot, u_tot, map_mul, map_inv, mul_assoc]
  have hcomp_c : component P' c (diamond 𝔫' 𝔞 F) z = slash (k : ℤ) γ_tot⁻¹ (component P' c₁ F) z := apply_eq_slash_inv_component P' hF_mod hγ_tot_pos hu_tot_K1 hdecomp z
  have hcomp_inv : ∀ c', component P' c' F = kernelLiftComponents d k 𝔫 ψ hsurj g c' := fun c' ↦
    component_ofComponents P' (fun c'' δ hδ ↦ kernelLiftComponents_gamma_inv hd8 hk3 𝔫 ψ hsurj g c'' hδ) c'
  have hslash_scα : ∀ φ : HilbertHalfSpace (RQ d) → ℂ, slash (k : ℤ) scα⁻¹ φ = φ := fun φ ↦ by
    ext w; rw [slash, show scα⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ from (map_inv _ _).symm]
    have hnorm : 0 < Algebra.norm ℚ ((α⁻¹ : (RQ d)ˣ) : RQ d) := NumberField.norm_pos_of_isTotallyPositive α⁻¹.ne_zero
      (by simpa [NumberField.isTotallyPositive_iff] using fun pl hpl ↦ inv_pos.mpr (NumberField.isTotallyPositive_iff.mp hα_tp pl hpl))
    rw [automorphyFactor_scalar (k : ℤ) α⁻¹ w, ite_eq_left hnorm, one_mul, show Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ • w = w by
      ext pl; rw [HilbertModularForms.smul_apply, show toGLReal pl (Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb pl).toMonoidHom α⁻¹) from
        Units.ext <| Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [toGLReal, Matrix.scalar_apply], UpperHalfPlane.glScalar_smul]]
  have hτ_gamma0 : τ ∈ Gamma0 P' 𝔫' 1 := by
    refine ⟨hτ_mem, diagGL u₀ u₀⁻¹ * w'⁻¹, mul_mem ?_ (level1_le_level0 (RQ d) 𝔫'.1 (inv_mem hw'_K1)), ?_⟩
    · rw [mem_level0_iff]; obtain ⟨hu₀_m, hu₀_i⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu₀_int
      have hm := mem_integralAdeles.mp hu₀_m; have hi := mem_integralAdeles.mp hu₀_i
      have hdiag_inv : (diagGL u₀ u₀⁻¹)⁻¹ = diagGL u₀⁻¹ u₀ := by rw [diagGL, diagGL, ← map_inv]; congr 1; ext i; fin_cases i <;> simp
      refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ ?_, fun i j ↦ mem_integralAdeles.mpr fun v ↦ ?_,
        by convert (completedIdeal (RQ d) 𝔫'.1).zero_mem using 1; ext; simp [diagGL]⟩
      · fin_cases i <;> fin_cases j <;> simp [diagGL, zero_mem] <;> [exact hm v; simpa [Units.val_inv_eq_inv_val] using hi v]
      · rw [hdiag_inv]; fin_cases i <;> fin_cases j <;> simp [diagGL, zero_mem] <;> [simpa [Units.val_inv_eq_inv_val] using hi v; exact hm v]
    · have hconj_τ : (componentRep P' 1)⁻¹ * diagEmb τ * componentRep P' 1 = diagGL u₀ u₀⁻¹ * w'⁻¹ := by
        have hτ' : diagEmb τ = diagGL u₀ u₀⁻¹ * u₁⁻¹ := by rw [hτ_eq]; group
        calc (componentRep P' 1)⁻¹ * diagEmb τ * componentRep P' 1 = (componentRep P' 1)⁻¹ * (diagGL u₀ u₀⁻¹ * componentRep P' 1) * w'⁻¹ := by rw [hτ']; simp [w', mul_assoc]
          _ = diagGL u₀ u₀⁻¹ * w'⁻¹ := by rw [← hcomp_comm]; simp
      calc componentRep P' 1 * (diagGL u₀ u₀⁻¹ * w'⁻¹) * (componentRep P' 1)⁻¹ = componentRep P' 1 * ((componentRep P' 1)⁻¹ * diagEmb τ * componentRep P' 1) * (componentRep P' 1)⁻¹ := by rw [hconj_τ]
        _ = diagEmb τ := by simp [mul_assoc]
  have hτ_inv_gamma0 : τ⁻¹ ∈ Gamma0 P' 𝔫' 1 := inv_mem hτ_gamma0
  obtain ⟨_, _, _, _, hτ11_mem, _⟩ := (mem_Gamma0_iff P' 𝔫' 1).mp hτ_inv_gamma0; obtain ⟨δ', hδ'⟩ := (FractionalIdeal.mem_one_iff (𝓞 (RQ d))⁰).mp hτ11_mem
  have hslash_τ : slash (k : ℤ) τ⁻¹ (kernelLiftFun d k 𝔫 ψ g) = ratDirichletChar 𝔫 ψ (realQuadNorm d δ' : ZMod (Ideal.absNorm 𝔫.1)) • kernelLiftFun d k 𝔫 ψ g := by
    ext w; exact kernelLiftFun_slash_gamma0 hd8 hk3 𝔫 ψ P' ht1 hτ_inv_gamma0 δ' hδ'.symm g w
  have hlhs_eq : component P' c (diamond 𝔫' 𝔞 F) z = (charOnIdeal χ' 𝔟₁.1 * ratDirichletChar 𝔫 ψ (realQuadNorm d δ' : ZMod (Ideal.absNorm 𝔫.1))) * slash (k : ℤ) γ_c⁻¹ (kernelLiftFun d k 𝔫 ψ g) z := by
    rw [hcomp_c, hcomp_inv c₁]
    have h2 : slash (k : ℤ) γ_tot⁻¹ (slash (k : ℤ) γ₁⁻¹ (kernelLiftFun d k 𝔫 ψ g)) = slash (k : ℤ) γ_c⁻¹ (slash (k : ℤ) scα⁻¹ (slash (k : ℤ) τ⁻¹ (kernelLiftFun d k 𝔫 ψ g))) := by
      rw [← slash_mul (k : ℤ) (inv_mem hγ₁_pos) (inv_mem hγ_tot_pos), show γ₁⁻¹ * γ_tot⁻¹ = τ⁻¹ * scα⁻¹ * γ_c⁻¹ by simp only [γ_tot, mul_inv_rev, inv_inv]; group,
        slash_mul (k : ℤ) (mul_mem (inv_mem hτ_mem) (inv_mem hscα_pos)) (inv_mem hγc_pos), slash_mul (k : ℤ) (inv_mem hτ_mem) (inv_mem hscα_pos)]
    change slash (k : ℤ) γ_tot⁻¹ (charOnIdeal χ' 𝔟₁.1 • slash (k : ℤ) γ₁⁻¹ (kernelLiftFun d k 𝔫 ψ g)) z = _
    rw [← slashLinear_apply, (slashLinear (k : ℤ) γ_tot⁻¹).map_smul, slashLinear_apply, h2, hslash_τ, ← slashLinear_apply (k : ℤ) scα⁻¹, (slashLinear (k : ℤ) scα⁻¹).map_smul,
      slashLinear_apply, hslash_scα, ← slashLinear_apply (k : ℤ) γ_c⁻¹, (slashLinear (k : ℤ) γ_c⁻¹).map_smul, slashLinear_apply]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hrhs_eq : component P' c ((χ' (rayClassMk (narrowRayModulus 𝔫') 𝔞) : ℂ) • F) z = ((χ' (rayClassMk (narrowRayModulus 𝔫') 𝔞) : ℂ) * charOnIdeal χ' 𝔟.1) * slash (k : ℤ) γ_c⁻¹ (kernelLiftFun d k 𝔫 ψ g) z := by
    change (χ' (rayClassMk (narrowRayModulus 𝔫') 𝔞) : ℂ) * component P' c F z = _; rw [hcomp_inv c]; dsimp only [kernelLiftComponents, 𝔫', 𝔟, γ_c, χ']; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  change component P' c (diamond 𝔫' 𝔞 F) z = component P' c ((χ' (rayClassMk (narrowRayModulus 𝔫') 𝔞) : ℂ) • F) z; rw [hlhs_eq, hrhs_eq]; congr 1
  have h𝔟_mem := squareClassIdeal_mem_primeTo d 𝔫' hsurj c; have h𝔟₁_mem := squareClassIdeal_mem_primeTo d 𝔫' hsurj c₁
  let B_c : idealsPrimeTo (narrowRayModulus 𝔫') := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom (RQ d) (narrowRayModulus 𝔫').support ⟨𝔟.1, h𝔟_mem⟩
  let B₁ : idealsPrimeTo (narrowRayModulus 𝔫') := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom (RQ d) (narrowRayModulus 𝔫').support ⟨𝔟₁.1, h𝔟₁_mem⟩
  let I_α : idealsPrimeTo (narrowRayModulus 𝔫') := B₁⁻¹ * (B_c * 𝔞)
  have hI_α_coe : (I_α : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) = toPrincipalIdeal (𝓞 (RQ d)) (RQ d) α := by
    have hBc : (B_c : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) = FractionalIdeal.mk0 (RQ d) 𝔟 := Units.ext <| by rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
    have hB1 : (B₁ : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) = FractionalIdeal.mk0 (RQ d) 𝔟₁ := Units.ext <| by rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
    simp only [I_α, Subgroup.coe_mul, Subgroup.coe_inv, hBc, hB1]; rw [← hα_ideal, mul_left_comm, inv_mul_cancel, mul_one]
  have hχ_I_α : (χ' (rayClassMk (narrowRayModulus 𝔫') I_α) : ℂ) * charOnIdeal χ' 𝔟₁.1 = (χ' (rayClassMk (narrowRayModulus 𝔫') 𝔞) : ℂ) * charOnIdeal χ' 𝔟.1 := by
    have h1 : charOnIdeal χ' 𝔟.1 = (χ' (rayClassMk (narrowRayModulus 𝔫') B_c) : ℂ) := by dsimp only [charOnIdeal, 𝔫']; split_ifs with h <;> [rw [idealClass_apply]; exact absurd h𝔟_mem h]
    have h2 : charOnIdeal χ' 𝔟₁.1 = (χ' (rayClassMk (narrowRayModulus 𝔫') B₁) : ℂ) := by dsimp only [charOnIdeal, 𝔫']; split_ifs with h <;> [rw [idealClass_apply]; exact absurd h𝔟₁_mem h]
    have hm : rayClassMk (narrowRayModulus 𝔫') I_α * rayClassMk (narrowRayModulus 𝔫') B₁ = rayClassMk (narrowRayModulus 𝔫') 𝔞 * rayClassMk (narrowRayModulus 𝔫') B_c := by
      rw [← map_mul, ← map_mul]; congr 1; dsimp only [I_α]; rw [mul_assoc, mul_comm (B_c * 𝔞) B₁, ← mul_assoc, inv_mul_cancel, one_mul, mul_comm]
    rw [h1, h2, ← Units.val_mul, ← χ'.map_mul, ← Units.val_mul, ← χ'.map_mul, hm]
  rw [← hχ_I_α, mul_comm (χ' (rayClassMk (narrowRayModulus 𝔫') I_α) : ℂ) (charOnIdeal χ' 𝔟₁.1)]; congr 1
  obtain ⟨𝔮, h𝔮⟩ := idealClass_surjective (narrowRayModulus 𝔫') (rayClassMk (narrowRayModulus 𝔫') I_α); rw [← h𝔮, char_liftNebentypus_idealClass 𝔫 ψ 𝔮]
  have hray : TauCeti.NumberFieldArithmetic.integralIdealsAwayHom (RQ d) (narrowRayModulus 𝔫').support 𝔮 * I_α⁻¹ ∈ ray (narrowRayModulus 𝔫') := by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, ← idealClass_apply, h𝔮, mul_inv_cancel]
  obtain ⟨x, hx_congr, hx_eq⟩ := mem_ray_iff.mp hray
  have h𝔮_eq : (𝔮.1 : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) = (toPrincipalIdeal (𝓞 (RQ d)) (RQ d) (x * α) : FractionalIdeal (𝓞 (RQ d))⁰ (RQ d)) := by
    rw [← TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (narrowRayModulus 𝔫').support 𝔮]; congr 1
    calc _ = ((TauCeti.NumberFieldArithmetic.integralIdealsAwayHom (RQ d) (narrowRayModulus 𝔫').support 𝔮 * I_α⁻¹ : idealsPrimeTo (narrowRayModulus 𝔫')) : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) * (I_α : (FractionalIdeal (𝓞 (RQ d))⁰ (RQ d))ˣ) := by simp
      _ = toPrincipalIdeal (𝓞 (RQ d)) (RQ d) x * toPrincipalIdeal (𝓞 (RQ d)) (RQ d) α := by rw [← hx_eq, hI_α_coe]
      _ = _ := (map_mul _ _ _).symm
  have hα_pt : α ∈ primeToSubgroup (narrowRayModulus 𝔫') := TauCeti.NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp (hI_α_coe ▸ I_α.2)
  obtain ⟨a, b, xa, xb, ha, hb, hxab⟩ := exists_primeToSubgroup_eq_mul ⟨x * α, mul_mem (congruenceSubgroup_le_primeToSubgroup _ (mem_congruenceSubgroup.mpr hx_congr)) hα_pt⟩
  have hxb0 : (b : RQ d) ≠ 0 := fun h0 ↦ xb.1.ne_zero (by simpa [h0] using hb.symm)
  have hnorm_pos : 0 < Algebra.norm ℚ ((x * α : (RQ d)ˣ) : RQ d) := NumberField.norm_pos_of_isTotallyPositive (x * α).ne_zero ((NumberField.isTotallyPositive_iff.mpr fun w hw ↦ hx_congr.pos (w := ⟨w, hw⟩) (mem_narrowModulus_infinitePart ⟨w, hw⟩)).mul hα_tp)
  have hmul_ab : (b : RQ d) * ((x * α : (RQ d)ˣ) : RQ d) = (a : RQ d) := by simpa [ha, hb] using (congrArg (fun u : primeToSubgroup (narrowRayModulus 𝔫') ↦ ((u : (RQ d)ˣ) : RQ d)) hxab).symm
  have hq_norm : (Ideal.absNorm 𝔮.1 : ℤ) * realQuadNorm d b = realQuadNorm d a := by
    have hnb0 : (Algebra.norm ℤ b : ℚ) ≠ 0 := by rw [Algebra.coe_norm_int]; exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ (RQ d))).mpr hxb0
    have h1 : (Ideal.absNorm 𝔮.1 : ℚ) = Algebra.norm ℚ ((x * α : (RQ d)ˣ) : RQ d) := by rw [← FractionalIdeal.coeIdeal_absNorm (R := 𝓞 (RQ d)) (K := RQ d), h𝔮_eq, coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton, abs_of_pos hnorm_pos]
    have h2 : Algebra.norm ℚ ((x * α : (RQ d)ˣ) : RQ d) = (Algebra.norm ℤ a : ℚ) / (Algebra.norm ℤ b : ℚ) := eq_div_of_mul_eq hnb0 (by rw [Algebra.coe_norm_int, Algebra.coe_norm_int, ← map_mul, mul_comm _ (b : RQ d), hmul_ab])
    rw [← h1, eq_div_iff hnb0] at h2; exact_mod_cast h2
  have hsub_mem : b * δ' - a ∈ 𝔫'.1 := by
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent (narrowRayModulus 𝔫') fun v hv ↦ ?_; rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := RQ d)]
    have hdiv : ((b * δ' - a : 𝓞 (RQ d)) : RQ d) = (b : RQ d) * ((δ' : RQ d) - (α : RQ d)) + (b : RQ d) * (α : RQ d) * (1 - (x : RQ d)) := by
      have hmul' : (b : RQ d) * (α : RQ d) * (x : RQ d) = (a : RQ d) := by rw [mul_assoc, mul_comm (α : RQ d) (x : RQ d)]; exact hmul_ab
      push_cast; linear_combination hmul'
    have hval_b : v.valuation (RQ d) (b : RQ d) ≤ 1 := by rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one _
    have hval_α : v.valuation (RQ d) (α : RQ d) = 1 := mem_primeToSubgroup.mp hα_pt v hv
    have hval_1x : v.valuation (RQ d) (1 - (x : RQ d)) ≤ WithZero.exp (-((narrowRayModulus 𝔫').exponent v : ℤ)) := by rw [show (1 - (x : RQ d)) = -((x : RQ d) - 1) by ring, Valuation.map_neg]; exact hx_congr.valuation_sub_one_le hv
    have hval_δα : v.valuation (RQ d) ((δ' : RQ d) - (α : RQ d)) ≤ WithZero.exp (-((narrowRayModulus 𝔫').exponent v : ℤ)) := by
      rw [← valuedAdicCompletion_eq_valuation' v]
      have hτ_inv_eq : diagEmb τ⁻¹ = u₁ * diagGL u₀⁻¹ u₀ := by
        have h2 : (diagGL u₀ u₀⁻¹)⁻¹ = diagGL u₀⁻¹ u₀ := by rw [diagGL, diagGL, ← map_inv]; congr 1; ext i; fin_cases i <;> simp
        rw [map_inv, show (diagEmb τ)⁻¹ = u₁ * (diagEmb τ * u₁)⁻¹ by simp, ← hτ_eq, h2]
      obtain ⟨_, _, _, hu₁_d⟩ := mem_level1_iff.mp (level1_mono (RQ d) h𝔪_le hu₁)
      have hδ'_adel : algebraMap (RQ d) (RQA d) (δ' : RQ d) = (u₁ : Matrix (Fin 2) (Fin 2) (RQA d)) 1 1 * (u₀ : RQA d) := by
        have h11 := congrArg (fun g : GL (Fin 2) (RQA d) ↦ (g : Matrix (Fin 2) (Fin 2) (RQA d)) 1 1) hτ_inv_eq
        have hτ11 : (diagEmb τ⁻¹ : Matrix (Fin 2) (Fin 2) (RQA d)) 1 1 = algebraMap (RQ d) (RQA d) (δ' : RQ d) := by change algebraMap (RQ d) (RQA d) (((τ⁻¹ : GL (Fin 2) (RQ d)) : Matrix (Fin 2) (Fin 2) (RQ d)) 1 1) = _; rw [← hδ']
        rw [hτ11] at h11; simpa [diagGL, Units.val_mul, Matrix.mul_diagonal] using h11
      have hdiff_v : (((δ' : RQ d) - (α : RQ d) : RQ d) : v.adicCompletion (RQ d)) = ((u₁ : Matrix (Fin 2) (Fin 2) (RQA d)) 1 1 - 1) v * ((α : RQ d) : v.adicCompletion (RQ d)) := by
        have hα_at : (α_id : RQA d) v = ((α : RQ d) : v.adicCompletion (RQ d)) := rfl; have hα2 : (algebraMap (RQ d) (RQA d) (α : RQ d)) v = ((α : RQ d) : v.adicCompletion (RQ d)) := rfl
        change (algebraMap (RQ d) (RQA d) ((δ' : RQ d) - (α : RQ d))) v = _; rw [map_sub, FiniteAdeleRing.sub_apply, hδ'_adel, FiniteAdeleRing.mul_apply, hu₀_at v hv, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hα_at, hα2]; ring
      rw [hdiff_v, map_mul, valuedAdicCompletion_eq_valuation', hval_α, mul_one]
      simpa [Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply] using valued_le_of_mem_completedIdeal (Ideal.dvd_iff_le.mp (Modulus.pow_exponent_dvd_finitePart (narrowRayModulus 𝔫') v)) hu₁_d
    change v.valuation (RQ d) ((b * δ' - a : 𝓞 (RQ d)) : RQ d) ≤ _; rw [hdiv]; refine le_trans ((v.valuation (RQ d)).map_add _ _) (max_le ?_ ?_)
    · rw [Valuation.map_mul]; simpa using mul_le_mul' hval_b hval_δα
    · rw [Valuation.map_mul, Valuation.map_mul, hval_α, mul_one]; simpa using mul_le_mul' hval_b hval_1x
  have hnorm_mod := norm_eq_of_sub_mem_span_nat ((by rw [← liftLevel_eq_span_absNorm]; exact Ideal.dvd_iff_le.mp (liftLevel_dvd_liftLevel_dLevel d 𝔫) : 𝔫'.1 ≤ Ideal.span {(Ideal.absNorm 𝔫.1 : 𝓞 (RQ d))}) hsub_mem)
  have hcop : (Ideal.absNorm (Ideal.span {b})).Coprime (Ideal.absNorm 𝔫.1) := by
    have hmod : narrowRayModulus 𝔫 ∣ narrowRayModulus (dLevel d 𝔫) := Modulus.dvd_iff.mpr ⟨dvd_dLevel d 𝔫, Finset.Subset.refl _⟩
    have hcop_n := integralIdealsPrimeTo_antitone hmod (absNorm_mem_integralIdealsPrimeTo d (dLevel d 𝔫) (Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_span_singleton_iff.mpr ⟨xb, hb.symm⟩)))
    have h1 := (isCoprimeTo_ratModulus_iff (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hcop_n)).1).mp (narrowRayModulus_eq_ratModulus 𝔫 ▸ Modulus.mem_integralIdealsPrimeTo.mp hcop_n)
    have hz' : Algebra.norm ℤ (Ideal.absNorm (Ideal.span {b}) : 𝓞 ℚ) = (Ideal.absNorm (Ideal.span {b}) : ℤ) := by exact_mod_cast (by rw [Algebra.coe_norm_int]; simp : ((Algebra.norm ℤ (Ideal.absNorm (Ideal.span {b}) : 𝓞 ℚ) : ℤ) : ℚ) = (Ideal.absNorm (Ideal.span {b}) : ℚ))
    rwa [Ideal.absNorm_span_singleton, hz', Int.natAbs_natCast] at h1
  have hunit : IsUnit ((realQuadNorm d b : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) := by
    rw [Ideal.absNorm_span_singleton] at hcop; dsimp only [realQuadNorm]; rcases Int.natAbs_eq (Algebra.norm ℤ b) with hpos | hneg
    · rw [hpos, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
    · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime _ _).mpr hcop).neg
  have hmul_zmod : ((realQuadNorm d b : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) * ((realQuadNorm d δ' : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = ((realQuadNorm d b : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) * (Ideal.absNorm 𝔮.1 : ZMod (Ideal.absNorm 𝔫.1)) := by
    have h1 : (realQuadNorm d (b * δ') : ℤ) = realQuadNorm d b * realQuadNorm d δ' := by simp [realQuadNorm, map_mul]
    have h2 : ((realQuadNorm d a : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = ((realQuadNorm d b : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) * (Ideal.absNorm 𝔮.1 : ZMod (Ideal.absNorm 𝔫.1)) := by rw [← hq_norm]; push_cast; ring
    simpa [realQuadNorm, h1, Int.cast_mul] using hnorm_mod.trans h2
  have hres := congrArg (((hunit.unit⁻¹ : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) * ·) hmul_zmod
  have hinv_b : ((hunit.unit⁻¹ : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) * ((realQuadNorm d b : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 1 :=
    calc _ = ((hunit.unit⁻¹ : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) * (hunit.unit : ZMod (Ideal.absNorm 𝔫.1)) := by rw [hunit.unit_spec]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [← mul_assoc, hinv_b, one_mul] at hres; exact congrArg (ratDirichletChar 𝔫 ψ) hres

/-- `kernelLiftAdelic` lies in `CuspFormsChar k (liftLevel d (dLevel d 𝔫)) (liftNebentypus d 𝔫 ψ)`. -/
theorem kernelLiftAdelic_mem_CuspFormsChar {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    kernelLiftAdelic d k 𝔫 ψ hsurj g ∈
      CuspFormsChar (k : ℤ) (liftLevel d (dLevel d 𝔫)) (liftNebentypus d 𝔫 ψ) := by
  have hcusp := kernelLiftAdelic_mem_CuspForms hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg
  refine ⟨⟨hcusp.1, (Submodule.mem_iInf _).mpr fun 𝔞 ↦ ?_⟩, hcusp.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact diamond_kernelLiftAdelic hd8 hk hk3 𝔫 hdN ψ hodd hsurj hg 𝔞

end Lib.HilbertGalois.Rational
