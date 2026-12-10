module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondWtTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ComplexAutExtend
public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatAutCHelpers
import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjBase
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Silliman.DegreeOne.RatAutCCrt
import Lib.HilbertModularForms.Silliman.DegreeOne.RatConstTermBridge
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.WeakForm

/-!
# `Aut(ℂ)` Galois Action on Modular Forms over `ℚ` (`g = 1`)

Constructs `S7AutCTransportInput p ℚ ratDefaultPolData 𝔫` for `F = ℚ` and all primes
`p` (including `p = 2`):
1. `exists_complexAut_rLoc`: any two embeddings `φ₁, φ₂ : B.RLoc →+* ℂ` (`φ₁` injective) differ by
   some `τ : ℂ ≃+* ℂ` (`τ.toRingHom.comp φ₁ = φ₂`).
2. `rat_exists_autC_form`: for every `τ : ℂ ≃+* ℂ`, `k ≥ 2`, `χ : NarrowRayClassGroup 𝔫 →* ℂˣ`, and
   `f ∈ ModularFormsChar k 𝔫 χ`, constructs `fτ ∈ ModularFormsChar k 𝔫 ((Units.map τ) ∘ χ)` with
   `qExp ratDefaultPolData k fτ = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f)`.
3. `rat_constTermMap_autC`: under `hsqf : PrimeToPSquarefreeProp ℚ p 𝔫`, for `k ≥ 2` and
   `f ∈ ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)`, `constTermMap ratDefaultPolData p k 𝔫 fτ =
   τ ∘ constTermMap ratDefaultPolData p k 𝔫 f`.
4. `s7AutCTransportInput_rat`, `rat_autC_transport_spec`, and `rat_autC_transport_hconstSec`:
   packages the `Aut(ℂ)` compatibility conditions and upgrades analytic specializations from `B.RLoc`
   to all `φ' : R' →+* ℂ` for `hqExpSec_mem` and `hconstSec`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Matrix.SpecialLinearGroup NumberField TauCeti TauCeti.GlobalNumberFields UpperHalfPlane
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AutCBridge

/-- Any two ring homomorphisms `φ₁, φ₂ : B.RLoc →+* ℂ` with `φ₁` injective are conjugate by an
automorphism `τ : ℂ ≃+* ℂ`. -/
theorem exists_complexAut_rLoc {p m : ℕ} [Fact p.Prime] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    (φ₁ φ₂ : B.RLoc →+* ℂ) (hφ₁ : Function.Injective φ₁) :
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂ := by
  have : NeZero m := ⟨hm.ne'⟩
  let ι : CycAway m m →+* B.RLoc := algebraMap (CycAway m m) B.RLoc
  have hι : Function.Injective ι :=
    IsLocalization.injective B.RLoc B.𝔭.primeCompl_le_nonZeroDivisors
  obtain ⟨τ, hτ⟩ := exists_complexAut_cycAway
    (fun {_ _ _ _ _} f₁ f₂ hinj hr ↦ exists_complexAut_extend f₁ f₂ hinj hr)
    m m (φ₁.comp ι) (φ₂.comp ι) (hφ₁.comp hι)
  refine ⟨τ, IsLocalization.ringHom_ext B.𝔭.primeCompl ?_⟩
  simpa only [RingHom.comp_assoc] using hτ

/-- Unconditional `Aut(ℂ)` lift in `ModularForms k (K1 𝔫)` over `ℚ` for all `k ≥ 2`. -/
theorem rat_exists_autC_modularForm {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (τ : ℂ ≃+* ℂ) :
    ∃ fτ ∈ ModularForms k (K1 𝔫),
      qExp ratDefaultPolData k fτ = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f) := by
  have hLat := (rat_integralLatticeFull_uncond ratDefaultPolData k hk 𝔫).1
  have hq_mem : qExp ratDefaultPolData k f ∈ formsOver ratDefaultPolData k (K1 𝔫) ℂ :=
    hLat ⟨⟨f, ModularForms_le_holomorphic k (K1 𝔫) hf⟩, hf, rfl⟩
  have hstab : ∀ q ∈ formsOver ratDefaultPolData k (K1 𝔫) ℂ,
      QExpansion.map τ.toRingHom q ∈ formsOver ratDefaultPolData k (K1 𝔫) ℂ := fun q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      rw [qexp_map_comp_rat,
        Subsingleton.elim (τ.toRingHom.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [qexp_map_smul_rat]; exact Submodule.smul_mem _ (τ a) hx
  have hsub : formsOver ratDefaultPolData k (K1 𝔫) ℂ ≤
      qExpImage ratDefaultPolData k (ModularForms k (K1 𝔫)) := by
    rw [formsOver, Submodule.span_le]; rintro _ ⟨_, hc, rfl⟩; exact hc
  exact (mem_qExpImage_iff _ _ (ModularForms_le_holomorphic k (K1 𝔫))).mp
    (hsub (hstab _ hq_mem))

/-- **A2 for `F = ℚ`:** `Aut(ℂ)` lift inside `ModularFormsChar k 𝔫 ((Units.map τ) ∘ χ)` for
`k ≥ 2`. -/
theorem rat_exists_autC_form (τ : ℂ ≃+* ℂ) {k : ℤ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn ℚ} (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    ∃ fτ ∈ ModularFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp χ),
      qExp ratDefaultPolData k fτ = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f) := by
  obtain ⟨fτ, hfτ, hq⟩ := rat_exists_autC_modularForm hk 𝔫 hf.1 τ
  set N := Ideal.absNorm 𝔫.1
  have : NeZero N := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  obtain ⟨C₀, hneC, r, H, hcop, hH0, hHq⟩ := rat_exists_shiftForm_twelve hk 𝔫
  have : NeZero C₀ := hneC
  have : NeZero (N * C₀) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne C₀)⟩
  obtain ⟨d, hτ⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N * C₀) τ
  let F₁ := ratAdelicToClassicalMF hf.1
  let F₂ := ratAdelicToClassicalMF hfτ
  have hFq := rat_qExpansion_one_eq_map_of_qExp_eq hf.1 hfτ τ hq
  refine ⟨fτ, ⟨hfτ, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hq⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  set a := ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  obtain ⟨γ₀, hγ₀⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective a
  obtain ⟨γ₁, hγ₁N, hγ₁C⟩ := exists_sl2z_crt hcop γ₀.1
  obtain ⟨γ₁', _, htw⟩ := exists_sl2z_twist d γ₁
  have hγ₁_10 : ((γ₁ 1 0 : ℤ) : ZMod N) = 0 := by
    have h := congrArg (fun X : SL(2, ZMod N) ↦ X 1 0) hγ₁N
    exact h.trans (Gamma0_mem.mp γ₀.2)
  have hγ₁_11 : ((γ₁ 1 1 : ℤ) : ZMod N) = (a : ZMod N) := by
    have h := congrArg (fun X : SL(2, ZMod N) ↦ X 1 1) hγ₁N
    exact h.trans (by simpa [Gamma0Map_apply] using congrArg Units.val hγ₀)
  obtain ⟨hγ₁'_10, hγ₁'_11⟩ := twist_mod_dvd (dvd_mul_right N C₀) htw
  rw [hγ₁_10, mul_zero] at hγ₁'_10
  rw [hγ₁_11] at hγ₁'_11
  have hγ₁'C : γ₁' ∈ Gamma1 C₀ :=
    twist_mem_Gamma1_of_map_eq_one (dvd_mul_left C₀ N) htw hγ₁C
  have hF₁_eig : ((F₁ : ℍ → ℂ) ∣[k] γ₁') = (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • F₁ := by
    have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hdia
    change ratComponentToFun ratDefaultPolData f ∣[k] γ₁' =
      (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • ratComponentToFun ratDefaultPolData f
    rw [← rat_diamond_component_eq_slash 𝔞 hf.1 hγ₁'_10 hγ₁'_11, hdia]; rfl
  have hL_γ := laurentQExpansion_slash_autC_of_shift (by ring : k + (12 * r - k) = 12 * r)
    F₁ F₂ H hH0 τ hFq (hHq τ) hτ γ₁ γ₁' (mem_Gamma1_of_map_eq_one hγ₁C) hγ₁'C htw
  have hL_1 := laurentQExpansion_slash_autC_of_shift (by ring : k + (12 * r - k) = 12 * r)
    F₁ F₂ H hH0 τ hFq (hHq τ) hτ 1 1 (one_mem _) (one_mem _) (by simp)
  rw [SlashAction.slash_one, SlashAction.slash_one] at hL_1
  set c₀ : ℂ := (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ)
  have hF₁_w : IsWeakForm (CongruenceSubgroup.Gamma (N * C₀)) k (F₁ : ℍ → ℂ) :=
    (ModularFormClass.isWeakForm (Γ := Gamma1 N) F₁).mono
      ((Gamma_le_Gamma1 (N * C₀)).trans (gamma1_le_of_dvd (dvd_mul_right N C₀)))
  have hF₂_w : IsWeakForm (CongruenceSubgroup.Gamma (N * C₀)) k (F₂ : ℍ → ℂ) :=
    (ModularFormClass.isWeakForm (Γ := Gamma1 N) F₂).mono
      ((Gamma_le_Gamma1 (N * C₀)).trans (gamma1_le_of_dvd (dvd_mul_right N C₀)))
  have hL_eig : UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₂ : ℍ → ℂ) ∣[k] γ₁) =
      UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) (τ c₀ • (F₂ : ℍ → ℂ)) := by
    rw [hL_γ, hF₁_eig,
      UpperHalfPlane.laurentQExpansion_smul
        (by simpa only [strictLevel_Gamma, SlashAction.slash_one] using
          hF₁_w.meromorphicAt_cuspFunction_slash 1),
      UpperHalfPlane.laurentQExpansion_smul
        (by simpa only [strictLevel_Gamma, SlashAction.slash_one] using
          hF₂_w.meromorphicAt_cuspFunction_slash 1),
      hL_1]
    ext n; simp [HahnSeries.mapRingHom_apply, map_mul]
  have hF₂_eig : ((F₂ : ℍ → ℂ) ∣[k] γ₁) = τ c₀ • (F₂ : ℍ → ℂ) := by
    have hsm_w : IsWeakForm (CongruenceSubgroup.Gamma (N * C₀)) k (τ c₀ • (F₂ : ℍ → ℂ)) :=
      hF₂_w.smul (τ c₀)
    exact eq_of_mdiff_of_eventuallyEq_atImInfty
      (hF₂_w.slash γ₁).mdifferentiable hsm_w.mdifferentiable <| by
        simpa using (UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff
          (Nat.cast_pos.mpr (NeZero.pos (N * C₀)))
          (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hF₂_w.slash_eq γ₁)
          (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hsm_w.slash_eq 1)
          (by simpa [strictLevel_Gamma] using hF₂_w.meromorphicAt_cuspFunction_slash γ₁)
          (by simpa [strictLevel_Gamma] using hsm_w.meromorphicAt_cuspFunction_slash 1)).mp hL_eig
  refine component_injective ratDefaultPolData k 𝔫
    (rat_diamond_mem_ModularForms 𝔞 hfτ) ((ModularForms k (K1 𝔫)).smul_mem _ hfτ)
    (funext fun c ↦ ?_)
  dsimp only
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1,
    rat_component_eq_fun_of_default, rat_component_eq_fun_of_default,
    rat_diamond_component_eq_slash 𝔞 hfτ hγ₁_10 hγ₁_11]
  funext w
  exact congrFun hF₂_eig (w Rat.infinitePlace)

/-- **A3 for `F = ℚ`:** under `hsqf : PrimeToPSquarefreeProp ℚ p 𝔫`, `constTermMap` commutes with
every `τ : ℂ ≃+* ℂ` on `ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)` for all `k ≥ 2`. -/
theorem rat_constTermMap_autC {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hsqf : PrimeToPSquarefreeProp ℚ p 𝔫) (τ : ℂ ≃+* ℂ) {k : ℤ} (hk : 2 ≤ k)
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f fτ : AdelicFn ℚ}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    (hfτ : fτ ∈ ModularForms k (K1 𝔫))
    (hq : qExp ratDefaultPolData k fτ = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f)) :
    constTermMap ratDefaultPolData p k 𝔫 fτ = τ ∘ constTermMap ratDefaultPolData p k 𝔫 f := by
  have hp : p.Prime := Fact.out
  set N := Ideal.absNorm 𝔫.1 with hN_def
  have hN_ne : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have : NeZero N := ⟨hN_ne⟩
  let pe : ℕ := p ^ N.factorization p
  let m : ℕ := N / pe
  have hpe_dvd : pe ∣ N := Nat.ordProj_dvd N p
  have hN_eq : Ideal.absNorm 𝔫.1 = pe * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hpe_pow : ∃ e : ℕ, pe = p ^ e := ⟨N.factorization p, rfl⟩
  have hcop_p : Nat.Coprime m p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hN_ne)).symm
  have hcop_pe : Nat.Coprime m pe := hcop_p.pow_right _
  have hsqf_m : Squarefree m := rat_squarefree_of_primeToPSquarefree hsqf hcop_p hN_eq
  have : NeZero pe := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero m := ⟨(Nat.pos_of_mul_pos_left
    ((hN_def.trans hN_eq) ▸ Nat.pos_of_ne_zero hN_ne)).ne'⟩
  obtain ⟨C₀, hneC, r, H, hcopC, hH0, hHq⟩ := rat_exists_shiftForm_twelve hk 𝔫
  have : NeZero C₀ := hneC
  have : NeZero (N * C₀) := ⟨mul_ne_zero hN_ne (NeZero.ne C₀)⟩
  obtain ⟨d, hτ⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N * C₀) τ
  let F₁ := ratAdelicToClassicalMF hf.1
  let F₂ := ratAdelicToClassicalMF hfτ
  have hFq := rat_qExpansion_one_eq_map_of_qExp_eq hf.1 hfτ τ hq
  refine C_pkSpace_ext_sl2zToAdelicGL hpe_pow hcop_p hN_eq
    (constTermMap_mem_C_pkSpace ratDefaultPolData p hfτ)
    (C_pkSpace_map τ.toRingHom (constTermMap_mem_C_pkSpace ratDefaultPolData p hf.1)) fun z ↦ ?_
  set A := z.rep
  have hA_unr : mkAdelicCusp 𝔫 (sl2zToAdelicGL A) ∈ CuspPUnram p 𝔫 :=
    (mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop_p hN_eq A).mpr z.hrep
  obtain ⟨A₁, hA₁N, hA₁C⟩ := exists_sl2z_crt hcopC A
  obtain ⟨A₁', _, htw⟩ := exists_sl2z_twist d A₁
  have hA₁'C : A₁' ∈ Gamma1 C₀ :=
    twist_mem_Gamma1_of_map_eq_one (dvd_mul_left C₀ N) htw hA₁C
  have hA₁A : A₁ * A⁻¹ ∈ Gamma1 N := mul_inv_mem_Gamma1_of_map_eq hA₁N
  have hF₁_A₁ : ((F₁ : ℍ → ℂ) ∣[k] A₁) = (F₁ : ℍ → ℂ) ∣[k] A := by
    have h1 : ((F₁ : ℍ → ℂ) ∣[k] (A₁ * A⁻¹)) = F₁ :=
      (_root_.ModularForm.SL_slash _ _).trans (F₁.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hA₁A))
    rw [show A₁ = (A₁ * A⁻¹) * A by group, SlashAction.slash_mul, h1]
  have hF₂_A₁ : ((F₂ : ℍ → ℂ) ∣[k] A₁) = (F₂ : ℍ → ℂ) ∣[k] A := by
    have h2 : ((F₂ : ℍ → ℂ) ∣[k] (A₁ * A⁻¹)) = F₂ :=
      (_root_.ModularForm.SL_slash _ _).trans (F₂.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hA₁A))
    rw [show A₁ = (A₁ * A⁻¹) * A by group, SlashAction.slash_mul, h2]
  have hA₁_10 : (pe : ℤ) ∣ A₁ 1 0 := by
    have hmod : ((A₁ 1 0 : ℤ) : ZMod N) = ((A 1 0 : ℤ) : ZMod N) :=
      congrArg (fun X : SL(2, ZMod N) ↦ X 1 0) hA₁N
    have hsub : (N : ℤ) ∣ A₁ 1 0 - A 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by push_cast; exact sub_eq_zero.mpr hmod)
    have hpe_sub : (pe : ℤ) ∣ A₁ 1 0 - A 1 0 :=
      (Int.natCast_dvd_natCast.mpr hpe_dvd).trans hsub
    simpa [A] using dvd_add hpe_sub z.hrep
  obtain ⟨hcN, hdN⟩ := twist_mod_dvd (dvd_mul_right N C₀) htw
  let d_pm : (ZMod (pe * m))ˣ :=
    Units.map (ZMod.ringEquivCongr hN_eq).toMonoidHom
      (Units.map (ZMod.castHom (dvd_mul_right N C₀) (ZMod N)).toMonoidHom d)
  have hc_pm : ((A₁' 1 0 : ℤ) : ZMod (pe * m)) = (d_pm : ZMod (pe * m)) * (A₁ 1 0 : ℤ) := by
    have h := congrArg (ZMod.ringEquivCongr hN_eq) hcN
    simpa [d_pm, map_mul, map_intCast] using h
  have hd_pm : ((A₁' 1 1 : ℤ) : ZMod (pe * m)) = (A₁ 1 1 : ℤ) := by
    have h := congrArg (ZMod.ringEquivCongr hN_eq) hdN
    simpa [map_intCast] using h
  obtain ⟨u, γu, h, j, hu_pe, hγu, hh, hA₁'_eq⟩ :=
    exists_gamma0_twist_eq_of_squarefree hcop_pe hsqf_m d_pm A₁ A₁' hA₁_10 hc_pm hd_pm
  obtain ⟨𝔞, h𝔞_u, h𝔞_cls⟩ := rat_classMap_pPart_eq_one_of_mod_pe hpe_pow hcop_p hN_eq u hu_pe
  have hγu_10 : ((γu 1 0 : ℤ) : ZMod N) = 0 := by
    apply (ZMod.ringEquivCongr hN_eq).injective
    have h0 := congrArg (fun X : SL(2, ZMod (pe * m)) ↦ X 1 0) hγu
    simpa [diagSL, map_intCast] using h0
  have hγu_11 : ((γu 1 1 : ℤ) : ZMod N) =
      (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ZMod N) := by
    apply (ZMod.ringEquivCongr hN_eq).injective
    have h1 := congrArg (fun X : SL(2, ZMod (pe * m)) ↦ X 1 1) hγu
    have hu1 : ((γu 1 1 : ℤ) : ZMod (pe * m)) = (u : ZMod (pe * m)) := by simpa [diagSL] using h1
    rw [map_intCast, hu1, ← h𝔞_u]; rfl
  have hF₁_γu : ((F₁ : ℍ → ℂ) ∣[k] γu) = F₁ := by
    have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, MonoidHom.comp_apply, h𝔞_cls, map_one, Units.val_one, one_smul] at hdia
    change ratComponentToFun ratDefaultPolData f ∣[k] γu = ratComponentToFun ratDefaultPolData f
    rw [← rat_diamond_component_eq_slash 𝔞 hf.1 hγu_10 hγu_11, hdia]
  have hF₁_h : ((F₁ : ℍ → ℂ) ∣[k] h) = F₁ :=
    (_root_.ModularForm.SL_slash _ _).trans
      (F₁.slash_action_eq' _ (Subgroup.mem_map_of_mem _ (hN_eq.symm ▸ hh)))
  have hF₁_A₁' : ((F₁ : ℍ → ℂ) ∣[k] A₁') = ((F₁ : ℍ → ℂ) ∣[k] A) ∣[k] (ModularGroup.T ^ j) := by
    rw [hA₁'_eq, SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul,
      hF₁_h, hF₁_γu, hF₁_A₁]
  have hL := laurentQExpansion_slash_autC_of_shift (by ring : k + (12 * r - k) = 12 * r)
    F₁ F₂ H hH0 τ hFq (hHq τ) hτ A₁ A₁' (mem_Gamma1_of_map_eq_one hA₁C) hA₁'C htw
  have hc0 : (UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₂ : ℍ → ℂ) ∣[k] A₁)).coeff 0 =
      τ ((UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₁ : ℍ → ℂ) ∣[k] A₁')).coeff 0) := by
    simpa [HahnSeries.mapRingHom_apply] using
      congrArg (fun S : LaurentSeries ℂ ↦ S.coeff 0) hL
  have ht2 : Tendsto ((F₂ : ℍ → ℂ) ∣[k] A) UpperHalfPlane.atImInfty
      (𝓝 ((UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₂ : ℍ → ℂ) ∣[k] A₁)).coeff 0)) := by
    rw [← hF₂_A₁]; exact tendsto_slash_laurent_coeff_zero (dvd_mul_right N C₀) F₂ A₁
  have ht_vadd : Tendsto (fun w : ℍ ↦ (j : ℝ) +ᵥ w)
      UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff,
      show (UpperHalfPlane.im ∘ fun w : ℍ ↦ (j : ℝ) +ᵥ w) = UpperHalfPlane.im from
        funext fun w ↦ UpperHalfPlane.vadd_im (j : ℝ) w]
    exact Filter.tendsto_comap
  have ht1_raw := (rat_tendsto_slash_rawConstTerm_adelic hf.1 A).comp ht_vadd
  have ht1_eq :
      (UpperHalfPlane.laurentQExpansion ((N * C₀ : ℕ) : ℝ) ((F₁ : ℍ → ℂ) ∣[k] A₁')).coeff 0 =
      rawConstTerm 𝔫 f (sl2zToAdelicGL A) :=
    tendsto_nhds_unique (tendsto_slash_laurent_coeff_zero (dvd_mul_right N C₀) F₁ A₁') <|
      ht1_raw.congr fun w ↦ by rw [hF₁_A₁', TauCeti.ModularForm.slash_T_zpow_apply]; rfl
  rw [rat_constTermMap_adelic_sl2z_of_tendsto hfτ A hA_unr ht2, hc0, ht1_eq,
    Function.comp_apply,
    rat_constTermMap_adelic_sl2z_of_tendsto hf.1 A hA_unr
      (rat_tendsto_slash_rawConstTerm_adelic hf.1 A)]

/-- **Unconditional `S7AutCTransportInput` for `F = ℚ`** (all primes `p`, all levels `𝔫`). -/
theorem s7AutCTransportInput_rat (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    S7AutCTransportInput p ℚ ratDefaultPolData 𝔫 where
  exists_complexAut_extend := fun {_ _ _ _ _} φ₁ φ₂ hinj hrange ↦
    exists_complexAut_extend φ₁ φ₂ hinj hrange
  exists_autC_form := fun τ {_} hk {_ _} hf ↦ rat_exists_autC_form τ hk hf
  constTermMap_autC := fun hsqf τ {_} hk _ ψ₀ {_ _} hf hfτ hq ↦
    rat_constTermMap_autC hsqf τ (by omega) ψ₀ hf hfτ hq

/-- Upgrades a canonical-`B.RLoc` analytic specialization over `R'` to ALL embeddings
`φ' : R' →+* ℂ` under `PrimeToPSquarefreeProp ℚ p 𝔫`, feeding `hqExpSec_mem` and `hconstSec`. -/
theorem rat_autC_transport_spec {p m : ℕ} [Fact p.Prime] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hsqf : PrimeToPSquarefreeProp ℚ p 𝔫)
    {k : ℤ} (hk : 2 ≤ k) {R' : Type*} [CommRing R']
    (ι : B.RLoc →+* R') (φ_can : B.RLoc →+* ℂ) (hφ_can : Function.Injective φ_can)
    (ψ₀' : NarrowRayClassGroup (pPartIdeal p 𝔫) →* R'ˣ)
    (qSec : QExpansion ℚ R') (vSec : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R')
    (hcanon : ∀ φ'_c : R' →+* ℂ, φ'_c.comp ι = φ_can →
      ∃ f₀ ∈ ModularFormsChar k 𝔫
          ((Units.map φ'_c.toMonoidHom).comp
            (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))),
        qExp ratDefaultPolData k f₀ = QExpansion.map φ'_c qSec ∧
        constTermMap ratDefaultPolData p k 𝔫 f₀ = φ'_c ∘ vSec)
    (φ' : R' →+* ℂ) :
    ∃ f ∈ ModularFormsChar k 𝔫
        ((Units.map φ'.toMonoidHom).comp
          (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))),
      qExp ratDefaultPolData k f = QExpansion.map φ' qSec ∧
      constTermMap ratDefaultPolData p k 𝔫 f = φ' ∘ vSec := by
  obtain ⟨τ, hτ⟩ := exists_complexAut_rLoc B φ_can (φ'.comp ι) hφ_can
  let φ'_c : R' →+* ℂ := τ.symm.toRingHom.comp φ'
  have hφ'_c : φ'_c.comp ι = φ_can := by
    ext x; change τ.symm (φ' (ι x)) = φ_can x
    have hx : τ (φ_can x) = φ' (ι x) := RingHom.congr_fun hτ x
    rw [← hx, τ.symm_apply_apply]
  obtain ⟨f₀, hf₀, hq₀, hc₀⟩ := hcanon φ'_c hφ'_c
  obtain ⟨fτ, hfτ, hqτ⟩ := rat_exists_autC_form τ hk hf₀
  have hχ_eq : (Units.map τ.toMonoidHom).comp ((Units.map φ'_c.toMonoidHom).comp
      (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))) =
      (Units.map φ'.toMonoidHom).comp
        (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := by
    ext g; simp [φ'_c]
  have hf₀' : f₀ ∈ ModularFormsChar k 𝔫
      (((Units.map φ'_c.toMonoidHom).comp ψ₀').comp
        (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := hf₀
  have hct := rat_constTermMap_autC hsqf τ hk _ hf₀' hfτ.1 hqτ
  refine ⟨fτ, hχ_eq ▸ hfτ, ?_, ?_⟩
  · rw [hqτ, hq₀]; ext 𝔪 <;> simp [φ'_c, QExpansion.map]
  · rw [hct, hc₀]; funext g; exact τ.apply_symm_apply _

/-- Direct `hconstSec` form: any `f ∈ ModularForms k (K1 𝔫)` with `qExp f = QExpansion.map φ' qSec`
has `constTermMap f = φ' ∘ vSec` once canonical-`B.RLoc` specializations satisfy the relation. -/
theorem rat_autC_transport_hconstSec {p m : ℕ} [Fact p.Prime] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hsqf : PrimeToPSquarefreeProp ℚ p 𝔫) {k : ℤ} (hk : 2 ≤ k) {R' : Type*} [CommRing R']
    (ι : B.RLoc →+* R') (φ_can : B.RLoc →+* ℂ) (hφ_can : Function.Injective φ_can)
    (ψ₀' : NarrowRayClassGroup (pPartIdeal p 𝔫) →* R'ˣ)
    (qSec : QExpansion ℚ R') (vSec : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R')
    (hcanon : ∀ φ'_c : R' →+* ℂ, φ'_c.comp ι = φ_can →
      ∃ f₀ ∈ ModularFormsChar k 𝔫
          ((Units.map φ'_c.toMonoidHom).comp
            (ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))),
        qExp ratDefaultPolData k f₀ = QExpansion.map φ'_c qSec ∧
        constTermMap ratDefaultPolData p k 𝔫 f₀ = φ'_c ∘ vSec)
    (φ' : R' →+* ℂ) {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫))
    (hqf : qExp ratDefaultPolData k f = QExpansion.map φ' qSec) :
    constTermMap ratDefaultPolData p k 𝔫 f = φ' ∘ vSec := by
  obtain ⟨τ, hτ⟩ := exists_complexAut_rLoc B φ_can (φ'.comp ι) hφ_can
  let φ'_c : R' →+* ℂ := τ.symm.toRingHom.comp φ'
  have hφ'_c : φ'_c.comp ι = φ_can := by
    ext x; change τ.symm (φ' (ι x)) = φ_can x
    have hx : τ (φ_can x) = φ' (ι x) := RingHom.congr_fun hτ x
    rw [← hx, τ.symm_apply_apply]
  obtain ⟨f₀, hf₀, hq₀, hc₀⟩ := hcanon φ'_c hφ'_c
  have hf₀' : f₀ ∈ ModularFormsChar k 𝔫
      (((Units.map φ'_c.toMonoidHom).comp ψ₀').comp
        (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := hf₀
  have hq : qExp ratDefaultPolData k f = QExpansion.map τ.toRingHom (qExp ratDefaultPolData k f₀) := by
    rw [hqf, hq₀]; ext 𝔪 <;> simp [φ'_c, QExpansion.map]
  rw [rat_constTermMap_autC hsqf τ hk _ hf₀' hf hq, hc₀]
  funext g; exact τ.apply_symm_apply _

end AutCBridge

end Lib.HilbertModularForms.Silliman.DegreeOne
