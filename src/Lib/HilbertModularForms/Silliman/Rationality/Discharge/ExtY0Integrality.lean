module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.BaseChangeProperties
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.IntegralityGeneric
public import Lib.HilbertModularForms.Geometry.Engine.GeomIrreducibleOfAlgClosed
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-!
# Flatness of `sY0Ext` and Integrality of `Y0ℂ` (`ExtY0Integrality`)

Proves:
1. `flat_sY0Ext`: `sY0Ext (C_ext_O ep) : Y0Ext_O ep ⟶ Spec (.of (O_ext ep))` is flat (via
   `flat_of_isDominant_of_valuationRing` over the Dedekind domain `O_ext ep`).
2. `isIntegral_Y0ℂ_ext`: `AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep))` (via
   `geometricallyConnected_genericFiber_of_functionField_qExp` and
   `isIntegral_pullback_of_geometricallyConnected_genericFiber`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section IntegralityY0C

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma stalk_Spec_dedekind_props (O : Type) [CommRing O] [IsDedekindDomain O]
    (y : Spec (.of O)) :
    IsDomain ((Spec (.of O)).presheaf.stalk y) ∧ ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
  let U : (Spec (.of O)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top (Spec (.of O))
  have hy : y ∈ U := trivial
  have hloc := hU.isLocalization_stalk ⟨y, hy⟩
  let R := Γ(Spec (.of O), U)
  let p := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  let eO : O ≃+* R := (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv
  let pO : Ideal O := p.comap eO.toRingHom
  have hpO : pO.IsPrime := Ideal.IsPrime.comap _
  have heq : pO.primeCompl.map eO.toRingHom = p.primeCompl := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ hx ↦ ha (by show eO.toRingHom a ∈ p; rw [hax]; exact hx),
      fun hx ↦ ⟨eO.symm x, fun h ↦ hx (by simpa [pO] using h), eO.apply_symm_apply x⟩⟩
  let _ := (Spec (.of O)).presheaf.algebra_section_stalk ⟨y, hy⟩
  let e_loc : Localization.AtPrime pO ≃+* ((Spec (.of O)).presheaf.stalk y) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pO)
      ((Spec (.of O)).presheaf.stalk y) eO heq
  have hdom_loc : IsDomain (Localization.AtPrime pO) :=
    IsLocalization.isDomain_localization pO.primeCompl_le_nonZeroDivisors
  have hval_loc : ValuationRing (Localization.AtPrime pO) := by
    by_cases hp0 : pO = ⊥
    · rw [ValuationRing.iff_dvd_total]; refine ⟨fun a b ↦ ?_⟩
      by_cases ha : a = 0
      · exact Or.inr ⟨0, by simp [ha]⟩
      · obtain ⟨⟨r, s⟩, hsr⟩ := IsLocalization.mk'_surjective pO.primeCompl a
        dsimp only at hsr
        have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hsr, h0, IsLocalization.mk'_zero])
        have hrp : r ∈ pO.primeCompl := fun hr ↦ hr0 (by simpa [hp0] using hr)
        have hu_r : IsUnit (algebraMap O (Localization.AtPrime pO) r) :=
          IsLocalization.map_units _ ⟨r, hrp⟩
        have hs_unit : IsUnit (IsLocalization.mk' (Localization.AtPrime pO) (1 : O) s) :=
          IsUnit.of_mul_eq_one (algebraMap O (Localization.AtPrime pO) s.1)
            ((IsLocalization.mk'_spec (Localization.AtPrime pO) (1 : O) s).trans (map_one _))
        exact Or.inl (by rw [← hsr, IsLocalization.mk'_eq_mul_mk'_one]; exact (hu_r.mul hs_unit).dvd)
    · have : IsDiscreteValuationRing (Localization.AtPrime pO) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hp0 _
      exact inferInstance
  exact ⟨e_loc.symm.toMulEquiv.isDomain _, by
    rw [ValuationRing.iff_dvd_total]; refine ⟨fun a b ↦ ?_⟩
    rcases (ValuationRing.iff_dvd_total.mp hval_loc).total (e_loc.symm a) (e_loc.symm b) with h | h
    · exact Or.inl (by simpa using map_dvd e_loc.toRingHom h)
    · exact Or.inr (by simpa using map_dvd e_loc.toRingHom h)⟩

private lemma phiO_apply_eq_germ (ep : ExtParams P 𝔫 cl) :
    let O := O_ext ep; let Y_O := Y0Ext_O ep; let toBase := sY0Ext (C_ext_O ep)
    let φO : O →+* Y_O.functionField :=
      (Spec.preimage (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase)).hom
    ∀ o : O, φO o = Y_O.germToFunctionField (W0_ext ep)
      ((toBase.appLE ⊤ (W0_ext ep) (by simp)).hom ((Scheme.ΓSpecIso (.of O)).inv o)) := by
  intro O Y_O toBase φO o
  have hφO_spec : Spec.map (CommRingCat.ofHom φO) = Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase :=
    Spec.map_preimage _
  have hres_g : Y_O.presheaf.map (homOfLE (le_top : W0_ext ep ≤ ⊤)).op ≫
      Y_O.germToFunctionField (W0_ext ep) = Y_O.germToFunctionField ⊤ :=
    TopCat.Presheaf.germ_res Y_O.presheaf (homOfLE le_top) (genericPoint Y_O) (genericPoint_mem_W0_ext ep)
  have hn : (Scheme.ΓSpecIso (.of O)).inv ≫ (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase).appTop =
      CommRingCat.ofHom φO ≫ (Scheme.ΓSpecIso Y_O.functionField).inv := by
    rw [← hφO_spec]; exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φO)).symm
  have h1 := congrArg (fun f : CommRingCat.of O ⟶ Y_O.functionField ↦ f o)
    (by have hn2 := congrArg (· ≫ (Scheme.ΓSpecIso Y_O.functionField).hom) hn
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hn2.symm)
  have hcomp : (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase).appTop =
      toBase.appTop ≫ (Y_O.fromSpecStalk (genericPoint Y_O)).appTop :=
    Scheme.Hom.comp_appTop _ _
  have hgerm : (Y_O.fromSpecStalk (genericPoint Y_O)).appTop ≫
      (Scheme.ΓSpecIso Y_O.functionField).hom = Y_O.germToFunctionField ⊤ := by
    have ha := Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (⊤ : Y_O.Opens))
    have h_appTop : (Y_O.fromSpecStalk (genericPoint Y_O)).appTop =
        (Y_O.fromSpecStalk (genericPoint Y_O)).app ⊤ ≫
          (Spec (Y_O.presheaf.stalk (genericPoint Y_O))).presheaf.map
            (homOfLE (Scheme.Hom.preimage_top (Y_O.fromSpecStalk (genericPoint Y_O))).ge).op := rfl
    rw [h_appTop, ha]
    have hcomb : (Y_O.presheaf.germ ⊤ (genericPoint Y_O)
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (⊤ : Y_O.Opens)) ≫
          (Scheme.ΓSpecIso (Y_O.presheaf.stalk (genericPoint Y_O))).inv ≫
          (Spec (Y_O.presheaf.stalk (genericPoint Y_O))).presheaf.map
            (homOfLE (le_top : Y_O.fromSpecStalk (genericPoint Y_O) ⁻¹ᵁ ⊤ ≤ ⊤)).op) ≫
        (Spec (Y_O.presheaf.stalk (genericPoint Y_O))).presheaf.map
          (homOfLE (Scheme.Hom.preimage_top (Y_O.fromSpecStalk (genericPoint Y_O))).ge).op =
        Y_O.presheaf.germ ⊤ (genericPoint Y_O)
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (⊤ : Y_O.Opens)) ≫
          (Scheme.ΓSpecIso (Y_O.presheaf.stalk (genericPoint Y_O))).inv := by
      simp only [Category.assoc, ← Functor.map_comp, ← op_comp]
      have hid : (homOfLE (Scheme.Hom.preimage_top (Y_O.fromSpecStalk (genericPoint Y_O))).ge) ≫
          (homOfLE (le_top : Y_O.fromSpecStalk (genericPoint Y_O) ⁻¹ᵁ ⊤ ≤ ⊤)) = 𝟙 ⊤ :=
        Subsingleton.elim _ _
      rw [hid, op_id, (Spec (Y_O.presheaf.stalk (genericPoint Y_O))).presheaf.map_id, Category.comp_id]
    rw [hcomb]
    change (Y_O.presheaf.germ ⊤ (genericPoint Y_O) _ ≫ (Scheme.ΓSpecIso Y_O.functionField).inv) ≫
      (Scheme.ΓSpecIso Y_O.functionField).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have happ : toBase.appTop ≫ Y_O.presheaf.map (homOfLE (le_top : W0_ext ep ≤ ⊤)).op =
      toBase.appLE ⊤ (W0_ext ep) (by simp) := by
    simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]; congr 2
  rw [hcomp, Category.assoc, hgerm, ← hres_g] at h1
  rw [← Category.assoc toBase.appTop (Y_O.presheaf.map _) (Y_O.germToFunctionField (W0_ext ep)),
    happ] at h1
  exact h1

/-- `sY0Ext (C_ext_O ep) : Y0Ext_O ep ⟶ Spec (.of (O_ext ep))` is flat. -/
theorem flat_sY0Ext (ep : ExtParams P 𝔫 cl) : Flat (sY0Ext (C_ext_O ep)) := by
  let O := O_ext ep; let Y_O := Y0Ext_O ep; let toBase := sY0Ext (C_ext_O ep)
  let φO : O →+* Y_O.functionField :=
    (Spec.preimage (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase)).hom
  have hφO_spec : Spec.map (CommRingCat.ofHom φO) = Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase :=
    Spec.map_preimage _
  have : IsAffineOpen (W0_ext ep) := isAffineOpen_W0_ext ep
  let : Algebra Γ(Y_O, W0_ext ep) Y_O.functionField := (Y_O.germToFunctionField (W0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ(Y_O, W0_ext ep) Y_O.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y_O (W0_ext ep) (isAffineOpen_W0_ext ep)
  have hφO_inj : Function.Injective φO := fun a b hab ↦ by
    rw [phiO_apply_eq_germ ep a, phiO_apply_eq_germ ep b] at hab
    have hab_W0 : ((toBase.appLE ⊤ (W0_ext ep) (by simp)).hom ((Scheme.ΓSpecIso (.of O)).inv a)) =
        ((toBase.appLE ⊤ (W0_ext ep) (by simp)).hom ((Scheme.ΓSpecIso (.of O)).inv b)) :=
      IsFractionRing.injective Γ(Y_O, W0_ext ep) Y_O.functionField hab
    have hq := congrArg (qO_V0_ext ep) hab_W0
    rw [show ((toBase.appLE ⊤ (W0_ext ep) (by simp))) =
      (toBase.appLE ⊤ (W0_ext ep) le_top) from rfl, qO_V0_ext_base, qO_V0_ext_base] at hq
    have hc := congrArg (fun x : Q0_ext ep ↦ x.1.coeff (PosSupport.zero (rmExtQLattice ep))) hq
    change (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then a else 0) =
      (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then b else 0) at hc
    simpa using hc
  have hdom_φ : IsDominant (Spec.map (CommRingCat.ofHom φO)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hφO_inj])⟩
  have : IsDominant (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase) := by
    rw [← hφO_spec]; exact hdom_φ
  have : IsDominant toBase := IsDominant.of_comp (Y_O.fromSpecStalk (genericPoint Y_O)) toBase
  have h1 (y : Spec (.of O)) : IsDomain ((Spec (.of O)).presheaf.stalk y) :=
    (stalk_Spec_dedekind_props O y).1
  have h2 (y : Spec (.of O)) : ValuationRing ((Spec (.of O)).presheaf.stalk y) :=
    (stalk_Spec_dedekind_props O y).2
  exact AlgebraicGeometry.Scheme.Hom.flat_of_isDominant_of_valuationRing toBase

/-- Complex base change `Y0ℂ (C_ext_O ep)` is an integral scheme. -/
theorem isIntegral_Y0ℂ_ext (ep : ExtParams P 𝔫 cl) :
    AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := by
  let O := O_ext ep; let Y_O := Y0Ext_O ep; let toBase := sY0Ext (C_ext_O ep)
  have : IsUniversallyJapanese O := isUniversallyJapanese_O_ext ep
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : IsNormalScheme Y_O := isNormalScheme_Y0Ext (C_ext_O ep)
  have : IsProper toBase := isProper_sY0Ext (C_ext_O ep)
  have : IsNormalScheme (Y0ℂ (C_ext_O ep)) :=
    (isNormalScheme_and_locallyNoetherian_Y0ℂ (hιO_ext ep) (C_ext_O ep)).1
  have : Flat toBase := flat_sY0Ext ep
  have : Flat (pullback.snd toBase (Spec.map (CommRingCat.ofHom (ιO_ext ep)))) := inferInstance
  let φO : O →+* Y_O.functionField :=
    (Spec.preimage (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase)).hom
  have hφO_spec : Spec.map (CommRingCat.ofHom φO) = Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase :=
    Spec.map_preimage _
  have : IsAffineOpen (W0_ext ep) := isAffineOpen_W0_ext ep
  let : Algebra Γ(Y_O, W0_ext ep) Y_O.functionField := (Y_O.germToFunctionField (W0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ(Y_O, W0_ext ep) Y_O.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y_O (W0_ext ep) (isAffineOpen_W0_ext ep)
  let K := FractionRing O
  have : IsDomain (FormalQSeries F (rmExtQLattice ep) K) := isDomain_formalQSeries
  let q_W0 : Γ(Y_O, W0_ext ep) →+* FractionRing (FormalQSeries F (rmExtQLattice ep) K) :=
    (algebraMap (FormalQSeries F (rmExtQLattice ep) K) _).comp
      ((TateCuspData.mapFormalQSeries (algebraMap O K)).comp
        ((FormalRingQ0 _ _ _ O).subtype.comp (qO_V0_ext ep)))
  have hmap_inj : Function.Injective (TateCuspData.mapFormalQSeries (M := rmExtQLattice ep)
      (algebraMap O K)) := fun x y hxy ↦ FormalQSeries.ext (funext fun μ ↦
    IsFractionRing.injective O K (congrArg (fun f : FormalQSeries F _ K ↦ f.coeff μ) hxy))
  have hq_W0_inj : Function.Injective q_W0 :=
    (IsFractionRing.injective (FormalQSeries F (rmExtQLattice ep) K) _).comp
      (hmap_inj.comp (Subtype.coe_injective.comp (qO_V0_ext_injective ep)))
  let qExp_Y : Y_O.functionField →+* FractionRing (FormalQSeries F (rmExtQLattice ep) K) :=
    IsFractionRing.lift hq_W0_inj
  have hqExp_O (o : O) : qExp_Y (φO o) = algebraMap (FormalQSeries F (rmExtQLattice ep) K) _
      (FormalQSeries.constHom (algebraMap O K o)) := by
    rw [phiO_apply_eq_germ ep o]; change qExp_Y (algebraMap Γ(Y_O, W0_ext ep) Y_O.functionField _) = _
    rw [IsFractionRing.lift_algebraMap hq_W0_inj]
    dsimp [q_W0]; rw [show toBase.appLE ⊤ (W0_ext ep) (by simp) =
      toBase.appLE ⊤ (W0_ext ep) le_top from rfl, qO_V0_ext_base]
    congr 1; ext ν
    change (algebraMap O K) (if ν = PosSupport.zero _ then o else 0) =
      if ν = PosSupport.zero _ then algebraMap O K o else 0
    split_ifs <;> simp
  have hφO_inj : Function.Injective φO := fun a b hab ↦ by
    have h1 := congrArg qExp_Y hab; rw [hqExp_O, hqExp_O] at h1
    have h2 : FormalQSeries.constHom (M := rmExtQLattice ep) (algebraMap O K a) =
        FormalQSeries.constHom (M := rmExtQLattice ep) (algebraMap O K b) :=
      IsFractionRing.injective (FormalQSeries F (rmExtQLattice ep) K) _ h1
    have hc := congrArg (fun f : FormalQSeries F _ K ↦ f.coeff (PosSupport.zero _)) h2
    change (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then
        algebraMap O K a else 0) =
      (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then
        algebraMap O K b else 0) at hc
    exact IsFractionRing.injective O K (by simpa using hc)
  let φK : K →+* Y_O.functionField := IsFractionRing.lift hφO_inj
  have hφK_comm : Spec.map (CommRingCat.ofHom φK) ≫ Spec.map (CommRingCat.ofHom (algebraMap O K)) =
      Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase := by
    rw [← Spec.map_comp, ← hφO_spec]; congr 1; apply CommRingCat.hom_ext; ext o
    exact IsFractionRing.lift_algebraMap hφO_inj o
  have hqExp_K (c : K) : qExp_Y (φK c) = algebraMap (FormalQSeries F (rmExtQLattice ep) K) _
      (FormalQSeries.constHom c) := by
    let φ_Q : K →+* FractionRing (FormalQSeries F (rmExtQLattice ep) K) :=
      (algebraMap (FormalQSeries F (rmExtQLattice ep) K) _).comp FormalQSeries.constHom
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    rw [map_div₀, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
      hqExp_O, hqExp_O]
    exact (map_div₀ φ_Q _ _).symm
  exact isIntegral_pullback_of_geometricallyConnected_genericFiber (ιO_ext ep) (hιO_ext ep) toBase
    (geometricallyConnected_genericFiber_of_functionField_qExp toBase (rmExtQLattice ep) φK hφK_comm
      qExp_Y hqExp_K)

end IntegralityY0C

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
