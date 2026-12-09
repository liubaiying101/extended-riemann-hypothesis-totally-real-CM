module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.AugIdealDensity
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PuncturedGenToClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso

/-!
# Closed-to-Generic Compatibility of Induced Cusp-Ring Automorphisms (`AutRingCompat`)

For two cusp charts `D₁, D₂ : FormalCuspChartData (F := F) O' toBase` with
`B₁ : CompletedStalkHFracBundle D₁`, `B₂ : CompletedStalkHFracBundle D₂`, and a scheme
automorphism `f : Y ⟶ Y` intertwining `D₁.section_` and `D₂.section_`:
1. `chart_constCoeff_aut_of_bundle`: `constCoeffHom O' (σ_cl x) = constCoeffHom O' x`.
2. `formalCuspRingEquivOfAut_iotaT`: `σ_gen.toRingHom.comp D₂.iotaT = D₁.iotaT.comp σ_cl.toRingHom`
   (proved by showing `D₂.T ⧸ I_aug^k` is finite over `O'`, deducing `D₂.ψ` is surjective modulo
   `I_aug^k` by Nakayama, matching on germs, and applying `I_aug(K)`-adic Hausdorffness of `D₁.TK`).
3. `puncturedGenericToClosed_comm_aut`: `τ_gen ≫ p₂ = p₁ ≫ τ_cl`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section AutRingCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

private lemma formalCuspRingEquivOfAut_of' (f : Y ⟶ Y) [IsIso f] {z₁ z₂ : Y} (hz : f z₁ = z₂)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂)
    (r : Y.presheaf.stalk z₂) :
    formalCuspRingEquivOfAut f hz e₁ e₂ (e₂ (AdicCompletion.of (maximalIdeal _) _ r)) =
      e₁ (AdicCompletion.of (maximalIdeal _) _
        ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ f.stalkMap z₁).hom r)) := by
  dsimp only [formalCuspRingEquivOfAut, RingEquiv.trans_apply]
  rw [e₂.symm_apply_apply]
  congr 1

private lemma stalkMap_comp_eqToHom' {X : Scheme.{0}} (s₁ s₂ : X ⟶ Y) (f : Y ⟶ Y)
    (h : s₁ ≫ f = s₂) (x : X) {y₁ y₂ : Y} (hy₁ : s₁ x = y₁) (hy₂ : s₂ x = y₂) (hf : f y₁ = y₂) :
    eqToHom (congrArg Y.presheaf.stalk hy₂.symm) ≫ s₂.stalkMap x =
      eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫ f.stalkMap y₁ ≫
        eqToHom (congrArg Y.presheaf.stalk hy₁.symm) ≫ s₁.stalkMap x := by
  subst h; subst hy₁; subst hf
  change eqToHom rfl ≫ (s₁ ≫ f).stalkMap x =
    eqToHom rfl ≫ f.stalkMap (s₁ x) ≫ eqToHom rfl ≫ s₁.stalkMap x
  simp only [eqToHom_refl, Category.id_comp]
  exact Scheme.Hom.stalkMap_comp s₁ f x

/-- Constant-coefficient invariance of `formalCuspRingEquivOfAut` directly from
`CompletedStalkHFracBundle` (no full `TrueCoverFormalHodgeTrivInput` required). -/
theorem chart_constCoeff_aut_of_bundle [IsLocallyNoetherian Y]
    (D₁ D₂ : FormalCuspChartData (F := F) O' toBase)
    (B₁ : CompletedStalkHFracBundle D₁) (B₂ : CompletedStalkHFracBundle D₂)
    (f : Y ⟶ Y) [IsIso f] (hsec : D₁.section_ ≫ f = D₂.section_) (hz : f D₁.c = D₂.c)
    (x : D₂.T) :
    FormalRingQ0Lat.constCoeffHom O' (formalCuspRingEquivOfAut f hz B₁.e_cl B₂.e_cl x) =
      FormalRingQ0Lat.constCoeffHom O' x := by
  let R₂ := Y.presheaf.stalk D₂.c
  let R₂_hat := AdicCompletion (maximalIdeal R₂) R₂
  let σ_T := formalCuspRingEquivOfAut f hz B₁.e_cl B₂.e_cl
  let φ₁ : R₂_hat →+* O' := (FormalRingQ0Lat.constCoeffHom O').comp (σ_T.toRingHom.comp B₂.e_cl.toRingHom)
  let φ₂ : R₂_hat →+* O' := (FormalRingQ0Lat.constCoeffHom O').comp B₂.e_cl.toRingHom
  have h_of (r : R₂) : φ₁ (AdicCompletion.of (maximalIdeal R₂) R₂ r) =
      φ₂ (AdicCompletion.of (maximalIdeal R₂) R₂ r) := by
    change FormalRingQ0Lat.constCoeffHom O' (σ_T (B₂.e_cl (AdicCompletion.of _ _ r))) =
      FormalRingQ0Lat.constCoeffHom O' (B₂.e_cl (AdicCompletion.of _ _ r))
    rw [formalCuspRingEquivOfAut_of', B₁.e_cl_of, B₂.e_cl_of]
    change D₁.evalStalkHom _ = D₂.evalStalkHom r
    rw [cuspChart_evalStalkHom_eq_sec D₁, cuspChart_evalStalkHom_eq_sec D₂]
    have hst := stalkMap_comp_eqToHom' D₁.section_ D₂.section_ f hsec (closedPoint O')
      D₁.section_closedPoint D₂.section_closedPoint hz
    exact congrArg (closedPointStalkEval O') (ConcreteCategory.congr_hom hst r).symm
  have hφ₂_comp : φ₂.comp (algebraMap R₂ R₂_hat) = D₂.evalStalkHom :=
    RingHom.ext fun r ↦ congrArg (FormalRingQ0Lat.constCoeffHom O') (B₂.e_cl_of r)
  have hφ₁_comp : φ₁.comp (algebraMap R₂ R₂_hat) = D₂.evalStalkHom :=
    (RingHom.ext h_of).trans hφ₂_comp
  have hcc : IsLocalHom (FormalRingQ0Lat.constCoeffHom (L := D₂.L) (M_hi := D₂.M_hi)
      (hL_hi := D₂.hL) (U := D₂.U) (hU := D₂.hU) (hUL := D₂.hUL) O') :=
    ⟨fun t ht ↦ (isUnit_iff_constCoeff_formalRingQ0Lat t).mpr ht⟩
  have heval_loc : IsLocalHom D₂.evalStalkHom :=
    RingHom.isLocalHom_comp (FormalRingQ0Lat.constCoeffHom O') D₂.ψ
  have _ : IsLocalHom (φ₁.comp (algebraMap R₂ R₂_hat)) := hφ₁_comp.symm ▸ heval_loc
  have _ : IsLocalHom (φ₂.comp (algebraMap R₂ R₂_hat)) := hφ₂_comp.symm ▸ heval_loc
  have heq := adicCompletion_localRingHom_ext φ₁ φ₂ h_of
  have hx := RingHom.congr_fun heq (B₂.e_cl.symm x)
  simpa only [φ₁, φ₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] using hx

private lemma exists_stalk_sub_mem_augIdeal_pow (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (B : CompletedStalkHFracBundle D)
    (x : D.T) (k : ℕ) :
    ∃ r : Y.presheaf.stalk D.c,
      x - D.ψ r ∈ (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O') ^ k := by
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  let _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have hεc (o : O') :
      FormalRingQ0Lat.constCoeffHom (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O' (FormalRingQ0Lat.constHom O' o) = o := by
    classical
    change (if PosSupport.zero D.M_hi = PosSupport.zero D.M_hi then o else 0) = o
    exact ite_eq_left rfl
  have hmax : maximalIdeal D.T ≤
      (maximalIdeal O').map (FormalRingQ0Lat.constHom O') ⊔
        RingHom.ker (FormalRingQ0Lat.constCoeffHom O') := by
    intro t ht
    have hcc : FormalRingQ0Lat.constCoeffHom O' t ∈ maximalIdeal O' := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal t).mp ht ((isUnit_iff_constCoeff_formalRingQ0Lat t).mpr hu)
    have hdiff : t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t) ∈
        RingHom.ker (FormalRingQ0Lat.constCoeffHom O') := by
      rw [RingHom.mem_ker, map_sub, hεc, sub_self]
    have hsum : t = FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t) +
        (t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t)) :=
      (add_sub_cancel _ _).symm
    rw [hsum]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hcc) hdiff
  have hmod (t : D.T) (n : ℕ) : ∃ r : Y.presheaf.stalk D.c, t - D.ψ r ∈ maximalIdeal D.T ^ n := by
    let R_c := Y.presheaf.stalk D.c
    let R_hat := AdicCompletion (maximalIdeal R_c) R_c
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (maximalIdeal R_c) R_c n (B.e_cl.symm t))
    have hker : B.e_cl.symm t - AdicCompletion.of (maximalIdeal R_c) R_c r ∈
        (maximalIdeal R_c ^ n) • (⊤ : Submodule R_c R_hat) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian (maximalIdeal R_c)),
        LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, Submodule.mkQ_apply, hr, sub_self]
    have hψ_le : (maximalIdeal R_c).map D.ψ ≤ maximalIdeal D.T :=
      Ideal.map_le_iff_le_comap.mpr fun s hs ↦
        (mem_maximalIdeal (D.ψ s)).mpr fun hu ↦
          (mem_maximalIdeal s).mp hs (D.instLocal.map_nonunit s hu)
    refine ⟨r, ?_⟩
    have heq : B.e_cl (B.e_cl.symm t - AdicCompletion.of (maximalIdeal R_c) R_c r) = t - D.ψ r := by
      rw [map_sub, B.e_cl.apply_symm_apply, B.e_cl_of]
    rw [← heq]
    refine Submodule.smul_induction_on hker (fun m hm w _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
    · have hsm : B.e_cl (m • w) = D.ψ m * B.e_cl w := by
        rw [Algebra.smul_def, map_mul]
        exact congrArg (· * B.e_cl w) (B.e_cl_of m)
      rw [hsm]
      have hm' : D.ψ m ∈ maximalIdeal D.T ^ n :=
        Ideal.pow_right_mono hψ_le n (Ideal.map_pow D.ψ (maximalIdeal R_c) n ▸
          Ideal.mem_map_of_mem D.ψ hm)
      exact Ideal.mul_mem_right _ _ hm'
    · rw [map_add]
      exact add_mem hz₁ hz₂
  exact exists_sub_mem_ker_pow_of_nakayama (baseSectionStalkHom D)
    (FormalRingQ0Lat.constHom O') (FormalRingQ0Lat.constCoeffHom O') D.ψ
    D.hϖ_compat hεc hmax hmod x k

private lemma iotaT_psi_germ_eq_genericStalkHom_germ (D : FormalCuspChartData (F := F) O' toBase)
    {U : Y.Opens} (hcU : D.c ∈ U) (hηU : D.genericPoint ∈ U) (b : Γ(Y, U)) :
    D.iotaT (D.ψ (Y.presheaf.germ U D.c hcU b)) =
      D.genericStalkHom (Y.presheaf.germ U D.genericPoint hηU b) := by
  obtain ⟨s, hs_le, hcs⟩ :=
    D.hW.exists_basicOpen_le (V := U ⊓ D.W) ⟨D.c, hcU, D.hc_mem⟩ D.hc_mem
  have hη_sp : D.genericPoint ⤳ D.c := by
    rw [← D.section_closedPoint]
    exact (genericPoint_specializes (closedPoint O')).map D.section_.continuous
  have hηs : D.genericPoint ∈ Y.basicOpen s := hη_sp.mem_open (Y.basicOpen s).isOpen hcs
  have hleU : Y.basicOpen s ≤ U := hs_le.trans inf_le_left
  have hleW : Y.basicOpen s ≤ D.W := Y.basicOpen_le s
  let resW : Γ(Y, D.W) →+* Γ(Y, Y.basicOpen s) := (Y.presheaf.map (homOfLE hleW).op).hom
  let _ : Algebra Γ(Y, D.W) Γ(Y, Y.basicOpen s) := resW.toAlgebra
  have _ : IsLocalization.Away s Γ(Y, Y.basicOpen s) := D.hW.isLocalization_basicOpen s
  let b' : Γ(Y, Y.basicOpen s) := Y.presheaf.map (homOfLE hleU).op b
  obtain ⟨⟨a, s_pow⟩, has⟩ := IsLocalization.surj (Submonoid.powers s) b'
  obtain ⟨n, hn⟩ := s_pow.2
  have hmul_b' : b' * resW (s ^ n) = resW a := by
    rw [show s ^ n = s_pow.1 from hn]
    exact has
  have hgerm_c : Y.presheaf.germ U D.c hcU b * Y.presheaf.germ D.W D.c D.hc_mem (s ^ n) =
      Y.presheaf.germ D.W D.c D.hc_mem a := by
    rw [← Y.presheaf.germ_res_apply (homOfLE hleU) D.c hcs b,
      ← Y.presheaf.germ_res_apply (homOfLE hleW) D.c hcs (s ^ n),
      ← Y.presheaf.germ_res_apply (homOfLE hleW) D.c hcs a, ← map_mul]
    exact congrArg (Y.presheaf.germ (Y.basicOpen s) D.c hcs) hmul_b'
  have hgerm_η : Y.presheaf.germ U D.genericPoint hηU b *
        Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem (s ^ n) =
      Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a := by
    rw [← Y.presheaf.germ_res_apply (homOfLE hleU) D.genericPoint hηs b,
      ← Y.presheaf.germ_res_apply (homOfLE hleW) D.genericPoint hηs (s ^ n),
      ← Y.presheaf.germ_res_apply (homOfLE hleW) D.genericPoint hηs a, ← map_mul]
    exact congrArg (Y.presheaf.germ (Y.basicOpen s) D.genericPoint hηs) hmul_b'
  have hu_s : IsUnit (D.genericChartHom (s ^ n)) := by
    have hus : IsUnit (Y.presheaf.germ D.W D.c D.hc_mem s) :=
      (Y.mem_basicOpen s D.c D.hc_mem).mp hcs
    have h1 := ((hus.pow n).map D.ψ).map D.iotaT
    rw [← map_pow, D.hψ_germ] at h1
    exact h1
  refine hu_s.mul_right_cancel ?_
  have hc_eq := congrArg (fun r ↦ D.iotaT (D.ψ r)) hgerm_c
  rw [map_mul, map_mul, D.hψ_germ, D.hψ_germ] at hc_eq
  have hη_eq := congrArg D.genericStalkHom hgerm_η
  rw [map_mul, D.genericStalkHom_germ, D.genericStalkHom_germ] at hη_eq
  exact hc_eq.trans hη_eq.symm

/-- The closed-point and generic-point induced cusp-ring automorphisms intertwine `iotaT`. -/
theorem formalCuspRingEquivOfAut_iotaT (hg : 2 ≤ Module.finrank ℚ F) [IsLocallyNoetherian Y]
    (D₁ D₂ : FormalCuspChartData (F := F) O' toBase)
    [D₁.U.FiniteIndex] [D₂.U.FiniteIndex] (hL₁_ne : D₁.L ≠ ⊥) (hL₂_ne : D₂.L ≠ ⊥)
    (B₁ : CompletedStalkHFracBundle D₁) (B₂ : CompletedStalkHFracBundle D₂)
    (f : Y ⟶ Y) [IsIso f] (hsec : D₁.section_ ≫ f = D₂.section_)
    (hz_c : f D₁.c = D₂.c) (hz_η : f D₁.genericPoint = D₂.genericPoint) :
    (formalCuspRingEquivOfAut f hz_η B₁.e_gen B₂.e_gen).toRingHom.comp D₂.iotaT =
      D₁.iotaT.comp (formalCuspRingEquivOfAut f hz_c B₁.e_cl B₂.e_cl).toRingHom := by
  let σ_cl := formalCuspRingEquivOfAut f hz_c B₁.e_cl B₂.e_cl
  let σ_gen := formalCuspRingEquivOfAut f hz_η B₁.e_gen B₂.e_gen
  let φ₁ : D₂.T →+* D₁.TK := σ_gen.toRingHom.comp D₂.iotaT
  let φ₂ : D₂.T →+* D₁.TK := D₁.iotaT.comp σ_cl.toRingHom
  have h_stalk : φ₁.comp D₂.ψ = φ₂.comp D₂.ψ := by
    let M₂ := (D₂.hW.primeIdealOf ⟨D₂.c, D₂.hc_mem⟩).asIdeal.primeCompl
    let _ : Algebra Γ(Y, D₂.W) (Y.presheaf.stalk D₂.c) :=
      (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem).hom.toAlgebra
    have _ : IsLocalization M₂ (Y.presheaf.stalk D₂.c) :=
      D₂.hW.isLocalization_stalk ⟨D₂.c, D₂.hc_mem⟩
    refine IsLocalization.ringHom_ext M₂ (RingHom.ext fun a ↦ ?_)
    change σ_gen (D₂.iotaT (D₂.ψ (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a))) =
      D₁.iotaT (σ_cl (D₂.ψ (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a)))
    have hc_pre : D₁.c ∈ f ⁻¹ᵁ D₂.W := show f D₁.c ∈ D₂.W from hz_c.symm ▸ D₂.hc_mem
    have hη_pre : D₁.genericPoint ∈ f ⁻¹ᵁ D₂.W :=
      show f D₁.genericPoint ∈ D₂.W from hz_η.symm ▸ D₂.genericPoint_mem
    have hL : σ_gen (D₂.iotaT (D₂.ψ (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a))) =
        D₁.genericStalkHom
          (Y.presheaf.germ (f ⁻¹ᵁ D₂.W) D₁.genericPoint hη_pre (f.app D₂.W a)) := by
      rw [D₂.hψ_germ, show D₂.iotaT (D₂.φ a) = D₂.genericChartHom a from rfl,
        ← D₂.genericStalkHom_germ a, ← B₂.he_gen_O, formalCuspRingEquivOfAut_of', B₁.he_gen_O]
      change D₁.genericStalkHom (f.stalkMap D₁.genericPoint
        (eqToHom (congrArg Y.presheaf.stalk hz_η.symm)
          (Y.presheaf.germ D₂.W D₂.genericPoint D₂.genericPoint_mem a))) = _
      rw [stalk_eqToHom_germ hz_η.symm D₂.genericPoint_mem a, Scheme.Hom.germ_stalkMap_apply]
    have hR : D₁.iotaT (σ_cl (D₂.ψ (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a))) =
        D₁.iotaT (D₁.ψ (Y.presheaf.germ (f ⁻¹ᵁ D₂.W) D₁.c hc_pre (f.app D₂.W a))) := by
      rw [← B₂.e_cl_of, formalCuspRingEquivOfAut_of', B₁.e_cl_of]
      change D₁.iotaT (D₁.ψ (f.stalkMap D₁.c
        (eqToHom (congrArg Y.presheaf.stalk hz_c.symm)
          (Y.presheaf.germ D₂.W D₂.c D₂.hc_mem a)))) = _
      rw [stalk_eqToHom_germ hz_c.symm D₂.hc_mem a, Scheme.Hom.germ_stalkMap_apply]
    rw [hL, hR]
    exact (iotaT_psi_germ_eq_genericStalkHom_germ D₁ hc_pre hη_pre (f.app D₂.W a)).symm
  let _ : IsLocalRing D₁.TK := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing D₂.TK := isLocalRing_formalRingQ0Lat
  let _ : IsAdicComplete (maximalIdeal D₁.TK) D₁.TK :=
    isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL₁_ne (FractionRing O')
      (hL := D₁.hL) (hU := D₁.hU) (hUL := D₁.hUL)
  have hφ₁_le : (FormalRingQ0Lat.augIdeal O').map φ₁ ≤ maximalIdeal D₁.TK := by
    refine Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have ht_TK : D₂.iotaT t ∈ maximalIdeal D₂.TK := by
      rw [maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')]
      exact (augIdeal_comap_iotaT D₂).ge ht
    have hu2 : IsUnit (D₂.iotaT t) := by
      have h := hu.map σ_gen.symm.toRingHom
      change IsUnit (σ_gen.symm (σ_gen (D₂.iotaT t))) at h
      rwa [σ_gen.symm_apply_apply] at h
    exact (mem_maximalIdeal _).mp ht_TK hu2
  have hφ₂_le : (FormalRingQ0Lat.augIdeal O').map φ₂ ≤ maximalIdeal D₁.TK := by
    refine Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_
    rw [Ideal.mem_comap, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')]
    change FormalRingQ0Lat.constCoeffHom (FractionRing O') (D₁.iotaT (σ_cl t)) = 0
    rw [constCoeffHom_iotaT, chart_constCoeff_aut_of_bundle D₁ D₂ B₁ B₂ f hsec hz_c t,
      show FormalRingQ0Lat.constCoeffHom O' t = 0 from ht, map_zero]
  refine RingHom.ext fun x ↦ IsHausdorff.eq_iff_smodEq (I := maximalIdeal D₁.TK).mpr fun k ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, hr⟩ := exists_stalk_sub_mem_augIdeal_pow hg D₂ hL₂_ne B₂ x k
  have hsub : φ₁ x - φ₂ x = φ₁ (x - D₂.ψ r) - φ₂ (x - D₂.ψ r) := by
    rw [map_sub, map_sub, show φ₁ (D₂.ψ r) = φ₂ (D₂.ψ r) from RingHom.congr_fun h_stalk r,
      sub_sub_sub_cancel_right]
  rw [hsub]
  refine sub_mem ?_ ?_
  · have h := Ideal.mem_map_of_mem φ₁ hr
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hφ₁_le k h
  · have h := Ideal.mem_map_of_mem φ₂ hr
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hφ₂_le k h

/-- The punctured-cusp base-change morphisms `puncturedGenericToClosed` commute with the
automorphism-induced punctured-cusp isomorphisms `τ_gen` and `τ_cl`. -/
theorem puncturedGenericToClosed_comm_aut (hg : 2 ≤ Module.finrank ℚ F) [IsLocallyNoetherian Y]
    (D₁ D₂ : FormalCuspChartData (F := F) O' toBase)
    [D₁.U.FiniteIndex] [D₂.U.FiniteIndex] (hL₁_ne : D₁.L ≠ ⊥) (hL₂_ne : D₂.L ≠ ⊥)
    (B₁ : CompletedStalkHFracBundle D₁) (B₂ : CompletedStalkHFracBundle D₂)
    (f : Y ⟶ Y) [IsIso f] (hsec : D₁.section_ ≫ f = D₂.section_)
    (hz_c : f D₁.c = D₂.c) (hz_η : f D₁.genericPoint = D₂.genericPoint)
    (hconst_cl : ∀ x, FormalRingQ0Lat.constCoeffHom O'
        (formalCuspRingEquivOfAut f hz_c B₁.e_cl B₂.e_cl x) =
      FormalRingQ0Lat.constCoeffHom O' x)
    (hconst_gen : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing O')
        (formalCuspRingEquivOfAut f hz_η B₁.e_gen B₂.e_gen x) =
      FormalRingQ0Lat.constCoeffHom (FractionRing O') x) :
    formalPuncturedCuspIsoOfRingEquiv (FractionRing O')
        (formalCuspRingEquivOfAut f hz_η B₁.e_gen B₂.e_gen) hconst_gen ≫
      puncturedGenericToClosed hg D₂ hL₂_ne =
    puncturedGenericToClosed hg D₁ hL₁_ne ≫
      formalPuncturedCuspIsoOfRingEquiv O'
        (formalCuspRingEquivOfAut f hz_c B₁.e_cl B₂.e_cl) hconst_cl := by
  rw [← cancel_mono (formalPuncturedCusp D₂.T (FormalRingQ0Lat.augIdeal O')).ι,
    Category.assoc, puncturedGenericToClosed_comp_ι hg D₂ hL₂_ne,
    ← Category.assoc, formalPuncturedCuspIsoOfRingEquiv_comp_ι, Category.assoc,
    Category.assoc, formalPuncturedCuspIsoOfRingEquiv_comp_ι,
    ← Category.assoc (puncturedGenericToClosed hg D₁ hL₁_ne),
    puncturedGenericToClosed_comp_ι hg D₁ hL₁_ne, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact formalCuspRingEquivOfAut_iotaT hg D₁ D₂ hL₁_ne hL₂_ne B₁ B₂ f hsec hz_c hz_η

end AutRingCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
