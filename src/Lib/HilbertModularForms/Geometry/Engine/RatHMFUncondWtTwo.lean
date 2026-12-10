module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConj
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondWtTwoEis
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-! # Unconditional Clause 1 and `ℚ`-rationality of diamond operators over `ℚ` -/
@[expose] public section
noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti TauCeti.EisensteinSeries TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Unconditional Clause 1 over `ℚ` for all `P`, all `k ≥ 2`, and all `𝔫`. -/
theorem rat_integralLatticeFull_uncond (P : PolarizationData ℚ) (k : ℤ) (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩
    unfold IntegralLatticeFull
    rw [rat_formsOver_eq_default, rat_cuspFormsOver_eq_default,
      rat_qExpImage_eq_default P (le_refl _), rat_qExpImage_eq_default P (CuspForms_le_ModularForms 2 _)]
    have hcusp_le : cuspFormsOver ratDefaultPolData 2 (K1 𝔫) ℂ ≤
        formsOver ratDefaultPolData 2 (K1 𝔫) ℂ :=
      Submodule.span_mono <| Set.image_mono fun c ⟨⟨f, hhol⟩, hf, hq⟩ ↦
        ⟨⟨f, hhol⟩, CuspForms_le_ModularForms 2 _ hf, hq⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩
      have hfM : f ∈ ModularForms 2 (K1 𝔫) := hf
      change qExp ratDefaultPolData 2 f ∈ _
      let Fcl := ratAdelicToClassicalMF hfM
      obtain ⟨fE, hfE, fC, hfC, hsum⟩ := Submodule.mem_sup.mp
        (((isCompl_congruenceG2Subspace_cuspFormSubmodule
          (Gamma_le_Gamma1 (Ideal.absNorm 𝔫.1))).sup_eq_top).symm ▸ (Submodule.mem_top : Fcl ∈ ⊤))
      rw [← span_range_weightTwoForm_eq_congruenceG2Subspace] at hfE
      obtain ⟨Fc, hFc⟩ := (CuspForm.equivCuspFormSubmodule _ 2).surjective ⟨fC, hfC⟩
      rw [qExp_eq_of_classical_eq hfM Fcl fun _ ↦ rfl]
      change rat_qMap2 𝔫 Fcl ∈ _
      rw [← hsum, map_add, show fC = (Fc : ModularForm _ 2) from (congrArg Subtype.val hFc).symm]
      refine Submodule.add_mem _ ?_ (hcusp_le (rat_cuspForm_mem_cuspFormsOver2 𝔫 Fc))
      have hmemE := Submodule.mem_map_of_mem (f := rat_qMap2 𝔫) hfE
      rw [Submodule.map_span] at hmemE
      exact (Submodule.span_le.mpr <| by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact rat_weightTwoEisenstein_mem_formsOver ratDefaultPolData 𝔫 a) hmemE
    · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩
      have hfC : f ∈ CuspForms 2 (K1 𝔫) := hf
      change qExp ratDefaultPolData 2 f ∈ _
      rw [qExp_eq_of_classical_eq hfC.1
        (ratAdelicToClassicalCusp hfC : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) 2)
        fun _ ↦ rfl]
      exact rat_cuspForm_mem_cuspFormsOver2 𝔫 (ratAdelicToClassicalCusp hfC)
  · lift k to ℕ using (by omega)
    exact rat_integralLatticeFull_ge_three_uncond P (by omega) 𝔫

lemma diamond_mem_cuspForms_gen {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) : diamond 𝔫 𝔞 f ∈ CuspForms k (K1 𝔫) := by
  have hcent : ∀ h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      h * scalarGL (primeToIdele 𝔫 𝔞) = scalarGL (primeToIdele 𝔫 𝔞) * h := fun h ↦ by
    ext i j
    simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by
      simpa [diamond, rightTranslate, mul_assoc] using
        mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * scalarGL (primeToIdele 𝔫 𝔞)),
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ by
      change f z (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = _
      rw [mul_assoc, hcent u, ← mul_assoc]
      exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z _⟩,
    fun g ↦ hf.1.1.2 _⟩, fun g ↦ hf.1.2 _⟩, fun g ↦ hf.2 _⟩

/-- `TauCeti.diamondOpCusp` preserves `ℚ`-rationality of `q`-expansions for all `N ≥ 1`, `k ≥ 2`. -/
theorem rat_diamondOpCusp_rat_of_rat {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (Fcl : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hF : ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 Fcl).coeff n = r) (e : (ZMod N)ˣ) (n : ℕ) :
    ∃ r : ℚ, (qExpansion 1 (TauCeti.diamondOpCusp k e Fcl)).coeff n = r := by
  simpa [Set.mem_range, eq_comm] using
    (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ)
      ((qExpansion 1 (TauCeti.diamondOpCusp k e Fcl)).coeff n)).mpr fun σ ↦ by
      obtain ⟨G, hGq, hGd⟩ := cuspForm_exists_conj_and_diamond hk Fcl σ.toRingEquiv e
      have hGF : qExpansion 1 G = qExpansion 1 Fcl := by
        rw [hGq]
        ext m
        obtain ⟨r, hr⟩ := hF m
        simp [PowerSeries.coeff_map, hr]
      rw [CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) hGF]
        at hGd
      simpa [PowerSeries.coeff_map] using (congrArg (fun p : PowerSeries ℂ ↦ p.coeff n) hGd).symm

/-- `diamond 𝔫 𝔞 f` has `ℚ`-rational `q`-expansion whenever `f ∈ CuspForms k (K1 𝔫)` (`k ≥ 2`)
has integral `q`-expansion. -/
theorem rat_diamond_rat_uncond (P : PolarizationData ℚ) {k : ℤ} (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ}
    (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) :
    ∃ q : QExpansion ℚ ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩
  obtain ⟨c, hcf⟩ := hc
  rw [qExp_independent_of_P P ratDefaultPolData hf.1] at hcf
  rw [qExp_independent_of_P P ratDefaultPolData (diamond_mem_cuspForms_gen 𝔞 hf).1]
  lift k to ℕ using (by omega)
  obtain ⟨d, hd⟩ := rat_diamond_eq_classical_diamondOpCusp (k : ℤ) 𝔫 𝔞 hf
  let Fc := ratAdelicToClassicalCusp hf
  have hFcq : qExpansion 1 (CuspForm.toModularFormₗ Fc) = qExpansion 1 Fc := rfl
  have hFc_rat : ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 Fc).coeff n = r := fun n ↦ by
    have hp := rat_qExp_of_classical (CuspForm.toModularFormₗ Fc)
    have heq := qExp_eq_of_classical_eq hf.1 (CuspForm.toModularFormₗ Fc) fun _ ↦ rfl
    refine (eq_or_ne n 0).elim (fun h0 ↦ ⟨c.2 1, by subst h0; rw [← hFcq, ← hp.1, ← heq, ← hcf]; rfl⟩)
      fun hn ↦ ?_
    have hm0 : Ideal.span {(n : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (by simp [hn])
    have hmn := hp.2 ⟨Ideal.span {(n : 𝓞 ℚ)}, hm0⟩
    rw [show Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n from by
      rw [Ideal.absNorm_span_singleton, show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) from by simp,
        Algebra.norm_algebraMap, Rat.ringOfIntegersEquiv.toIntLinearEquiv.finrank_eq,
        Module.finrank_self, pow_one, Int.natAbs_natCast]] at hmn
    exact ⟨c.1 ⟨Ideal.span {(n : 𝓞 ℚ)}, hm0⟩, by rw [← hFcq, ← hmn, ← heq, ← hcf]; rfl⟩
  let G := TauCeti.diamondOpCusp (k : ℤ) d Fc
  have hGq : qExpansion 1 (CuspForm.toModularFormₗ G) = qExpansion 1 G := rfl
  choose r hr using rat_diamondOpCusp_rat_of_rat (by omega) Fc hFc_rat d
  have hpG := rat_qExp_of_classical (CuspForm.toModularFormₗ G)
  refine ⟨(fun 𝔪 ↦ r (Ideal.absNorm 𝔪.1), fun _ ↦ r 0), Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_)⟩
  · change ((r (Ideal.absNorm 𝔪.1) : ℚ) : ℂ) = _
    rw [hd]
    change _ = (qExp ratDefaultPolData (k : ℤ) (ratFunToAdelic (k : ℤ) 𝔫 (CuspForm.toModularFormₗ G))).coeff 𝔪
    rw [hpG.2 𝔪, hGq, hr]
  · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
    change ((r 0 : ℚ) : ℂ) = _
    rw [hd]
    change _ = (qExp ratDefaultPolData (k : ℤ) (ratFunToAdelic (k : ℤ) 𝔫 (CuspForm.toModularFormₗ G))).const 1
    rw [hpG.1, hGq, hr 0]

/-- Clause 2 over `ℚ` for all `k ≥ 2`, `𝔫`, `𝔞` reduced strictly to `p`-adic integrality (`AlgHMFData`). -/
theorem rat_diamondIntegralCuspStable_of_all_padic_uncond (P : PolarizationData ℚ) {k : ℤ}
    (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 ℚ))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ}
    (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℤ_[p] K) (ιK : K →+* ℂ) (qₚ : QExpansion ℚ ℤ_[p]),
        QExpansion.map (ιK.comp (algebraMap ℤ_[p] K)) qₚ = qExp P k (diamond 𝔫 𝔞 f)) :
    ∃ c' : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) :=
  rat_diamondIntegralCuspStable_of_all_padic P k 𝔫 𝔞 (rat_diamond_rat_uncond P hk 𝔫 𝔞 hf hc) hpadic

end Lib.HilbertModularForms.Geometry.Engine
