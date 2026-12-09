module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Closed-Point Stalk Evaluation and Automorphism Constant-Term Invariance

1. `closedPointStalkEval`: canonical evaluation `((Spec (.of O)).presheaf.stalk (closedPoint O)) →+* O`
   inverting `algebraMap O _`.
2. `cuspChart_evalStalkHom_eq_sec` & `cuspChart_evalStalkHom_pullback`: identifies
   `D_c.evalStalkHom` with pullback along `D_c.section_` and with `sectionAffineRingHom`.
3. `adicCompletion_localRingHom_ext` & `chart_constCoeff_aut`: proves that `constCoeffHom` of
   `formalCuspRingEquivOfAut` agrees with `constCoeffHom` whenever sections intertwine `f`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

attribute [local instance] MvPolynomial.gradedAlgebra

section ClosedPointEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical evaluation `((Spec (.of O)).presheaf.stalk (closedPoint O)) →+* O` for any local
ring `O`, inverting `algebraMap O _`. -/
def closedPointStalkEval (O : Type) [CommRing O] [IsLocalRing O] :
    (Spec (.of O)).presheaf.stalk (closedPoint O) →+* O :=
  let cp : Spec (.of O) := closedPoint O
  let evalLoc : Localization.AtPrime cp.asIdeal →+* O :=
    IsLocalization.lift (M := cp.asIdeal.primeCompl) (g := RingHom.id O) fun y ↦
      (notMem_maximalIdeal.mp (show y.1 ∉ maximalIdeal O from y.2))
  evalLoc.comp (Spec.stalkIso (.of O) cp).hom.hom

theorem closedPointStalkEval_algebraMap (O : Type) [CommRing O] [IsLocalRing O] (o : O) :
    closedPointStalkEval O
      ((Spec (.of O)).presheaf.germ ⊤ (closedPoint O) trivial
        ((Scheme.ΓSpecIso (.of O)).inv o)) = o := by
  let cp : Spec (.of O) := closedPoint O
  have hinv := ConcreteCategory.congr_hom
    (congrArg (· ≫ (Spec.stalkIso (.of O) cp).hom) (Spec.algebraMap_stalkIso_inv cp)) o
  rw [Category.assoc, (Spec.stalkIso (.of O) cp).inv_hom_id, Category.comp_id] at hinv
  have hinv' : algebraMap O (Localization.AtPrime cp.asIdeal) o =
      (Spec.stalkIso (.of O) cp).hom
        ((Spec (.of O)).presheaf.germ ⊤ cp trivial ((Scheme.ΓSpecIso (.of O)).inv o)) :=
    hinv
  dsimp only [closedPointStalkEval, RingHom.comp_apply]
  change IsLocalization.lift _
      (((Spec.stalkIso (.of O) cp).hom)
        ((Spec (.of O)).presheaf.germ ⊤ cp trivial ((Scheme.ΓSpecIso (.of O)).inv o))) = o
  rw [← hinv']
  exact IsLocalization.lift_eq _ o

private lemma specMap_comp_fromSpec_germ {O : Type} [CommRing O] {Y : Scheme.{0}}
    {U : Y.Opens} (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* O)
    (x : Spec (.of O)) (hx : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) x ∈ U)
    (a : Γ(Y, U)) :
    (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec).stalkMap x
        (Y.presheaf.germ U ((Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) x) hx a) =
      (Spec (.of O)).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
  let s : Spec (.of O) ⟶ Y := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  have hgx := Scheme.Hom.germ_stalkMap_apply s U x hx a
  change s.stalkMap x (Y.presheaf.germ U (s x) hx a) = _
  rw [hgx]
  have h1 : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec).app U = hU.fromSpec.app U ≫
      (Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) ≫
      (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage _ _ U)).op := by
    simp [Scheme.Hom.comp_app]
  have hs1 : (Spec (.of O)).presheaf.germ (s ⁻¹ᵁ U) x hx (s.app U a) =
      (Spec (.of O)).presheaf.germ (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ U) x
        hx
        ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) := by
    have ha : s.app U a = (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage _ _ U)).op
        ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) :=
      ConcreteCategory.congr_hom h1 a
    rw [ha]
    exact TopCat.Presheaf.germ_res_apply (Spec (.of O)).presheaf
      (eqToHom (Scheme.Hom.comp_preimage (Spec.map (CommRingCat.ofHom φ)) hU.fromSpec U)) x _ _
  have hs2 : ((Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U) (hU.fromSpec.app U a)) =
      (Spec (.of O)).presheaf.map
        ((TopologicalSpace.Opens.map (Spec.map (CommRingCat.ofHom φ)).base).map
          (eqToHom hU.fromSpec_preimage_self)).op
        ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
    rw [hU.fromSpec_app_self]
    have hnat := ConcreteCategory.congr_hom
      ((Spec.map (CommRingCat.ofHom φ)).naturality (eqToHom hU.fromSpec_preimage_self).op)
      ((Scheme.ΓSpecIso Γ(Y, U)).inv a)
    have htop : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso Γ(Y, U)).inv a) =
        (Scheme.ΓSpecIso (.of O)).inv (φ a) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a).symm
    change ((Spec (.of Γ(Y, U))).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
        (Spec.map (CommRingCat.ofHom φ)).app (hU.fromSpec ⁻¹ᵁ U))
        ((Scheme.ΓSpecIso Γ(Y, U)).inv a) = _
    erw [← hnat]
    exact congrArg ((Spec (.of O)).presheaf.map _) htop
  rw [hs1, hs2]
  exact TopCat.Presheaf.germ_res_apply (Spec (.of O)).presheaf _ x _ _

/-- `FormalCuspChartData.evalStalkHom` agrees with `closedPointStalkEval` along `D_c.section_`. -/
theorem cuspChart_evalStalkHom_eq_sec {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)} (D_c : FormalCuspChartData (F := F) O toBase) :
    D_c.evalStalkHom =
      (closedPointStalkEval O).comp
        ((eqToHom (congrArg Y.presheaf.stalk D_c.section_closedPoint.symm) ≫
          D_c.section_.stalkMap (closedPoint O)).hom) := by
  let : Algebra Γ(Y, D_c.W) (Y.presheaf.stalk D_c.c) :=
    Y.presheaf.algebra_section_stalk ⟨D_c.c, D_c.hc_mem⟩
  have hloc : IsLocalization (D_c.hW.primeIdealOf ⟨D_c.c, D_c.hc_mem⟩).asIdeal.primeCompl
      (Y.presheaf.stalk D_c.c) :=
    D_c.hW.isLocalization_stalk ⟨D_c.c, D_c.hc_mem⟩
  let _ := hloc
  apply IsLocalization.ringHom_ext (D_c.hW.primeIdealOf ⟨D_c.c, D_c.hc_mem⟩).asIdeal.primeCompl
  ext a
  change D_c.evalStalkHom (Y.presheaf.germ D_c.W D_c.c D_c.hc_mem a) =
    closedPointStalkEval O ((D_c.section_.stalkMap (closedPoint O))
      ((eqToHom (congrArg Y.presheaf.stalk D_c.section_closedPoint.symm))
        (Y.presheaf.germ D_c.W D_c.c D_c.hc_mem a)))
  rw [D_c.evalStalkHom_germ, stalk_eqToHom_germ D_c.section_closedPoint.symm D_c.hc_mem a]
  change D_c.evalHom a = closedPointStalkEval O
    (((Spec.map (CommRingCat.ofHom D_c.evalHom) ≫ D_c.hW.fromSpec).stalkMap (closedPoint O))
      (Y.presheaf.germ D_c.W ((Spec.map (CommRingCat.ofHom D_c.evalHom) ≫ D_c.hW.fromSpec)
        (closedPoint O)) (D_c.section_closedPoint.symm ▸ D_c.hc_mem) a))
  rw [specMap_comp_fromSpec_germ D_c.hW D_c.evalHom (closedPoint O)
      (D_c.section_closedPoint.symm ▸ D_c.hc_mem) a,
    closedPointStalkEval_algebraMap]

/-- Evaluation along `π.app V` at `D_c.c` agrees with `sectionAffineRingHom (D_c.section_ ≫ π)`. -/
theorem cuspChart_evalStalkHom_pullback {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y Y_base : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D_c : FormalCuspChartData (F := F) O toBase) (π : Y ⟶ Y_base)
    {V : Y_base.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range (D_c.section_ ≫ π).base ⊆ (V : Set Y_base))
    (hcW : D_c.c ∈ π ⁻¹ᵁ V) (a : Γ(Y_base, V)) :
    D_c.evalStalkHom (Y.presheaf.germ (π ⁻¹ᵁ V) D_c.c hcW (π.app V a)) =
      sectionAffineRingHom (D_c.section_ ≫ π) hV hsecV a := by
  rw [cuspChart_evalStalkHom_eq_sec D_c]
  change closedPointStalkEval O
    ((D_c.section_.stalkMap (closedPoint O))
      ((eqToHom (congrArg Y.presheaf.stalk D_c.section_closedPoint.symm))
        (Y.presheaf.germ (π ⁻¹ᵁ V) D_c.c hcW (π.app V a)))) = _
  rw [stalk_eqToHom_germ D_c.section_closedPoint.symm hcW (π.app V a)]
  let cp : Spec (.of O) := closedPoint O
  have h1 : (D_c.section_.stalkMap cp)
      (Y.presheaf.germ (π ⁻¹ᵁ V) (D_c.section_ cp)
        (D_c.section_closedPoint.symm ▸ hcW) (π.app V a)) =
      ((D_c.section_ ≫ π).stalkMap cp)
        (Y_base.presheaf.germ V ((D_c.section_ ≫ π) cp)
          (hsecV ⟨cp, rfl⟩) a) := by
    have h1a := Scheme.Hom.germ_stalkMap_apply D_c.section_ (π ⁻¹ᵁ V) cp
      (D_c.section_closedPoint.symm ▸ hcW) (π.app V a)
    have h1b := Scheme.Hom.germ_stalkMap_apply (D_c.section_ ≫ π) V cp
      (hsecV ⟨cp, rfl⟩) a
    have hcomp : (D_c.section_ ≫ π).app V a =
        (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage _ _ V)).op
          (D_c.section_.app (π ⁻¹ᵁ V) (π.app V a)) := by
      rw [Scheme.Hom.comp_app]; rfl
    have hgerm := TopCat.Presheaf.germ_res_apply (Spec (.of O)).presheaf
      (eqToHom (Scheme.Hom.comp_preimage D_c.section_ π V)) cp (hsecV ⟨cp, rfl⟩)
      (D_c.section_.app (π ⁻¹ᵁ V) (π.app V a))
    exact h1a.trans (hgerm.symm.trans (by rw [← hcomp]; exact h1b.symm))
  rw [h1]
  have hfac : D_c.section_ ≫ π =
      Spec.map (CommRingCat.ofHom (sectionAffineRingHom (D_c.section_ ≫ π) hV hsecV)) ≫
        hV.fromSpec :=
    (specMap_sectionAffineRingHom (D_c.section_ ≫ π) hV hsecV).symm
  let φ := sectionAffineRingHom (D_c.section_ ≫ π) hV hsecV
  have h2 : ((D_c.section_ ≫ π).stalkMap (closedPoint O))
      (Y_base.presheaf.germ V ((D_c.section_ ≫ π) (closedPoint O))
        (hsecV ⟨closedPoint O, rfl⟩) a) =
      (Spec (.of O)).presheaf.germ ⊤ (closedPoint O) trivial
        ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
    have hs : ∀ (s₁ s₂ : Spec (.of O) ⟶ Y_base) (hs : s₁ = s₂)
        (hsx : s₁ (closedPoint O) ∈ V),
        s₁.stalkMap (closedPoint O) (Y_base.presheaf.germ V (s₁ (closedPoint O)) hsx a) =
          s₂.stalkMap (closedPoint O)
            (Y_base.presheaf.germ V (s₂ (closedPoint O)) (hs ▸ hsx) a) := by
      intro s₁ s₂ hs hsx; subst hs; rfl
    rw [hs _ _ hfac (hsecV ⟨closedPoint O, rfl⟩)]
    exact specMap_comp_fromSpec_germ hV φ (closedPoint O) _ a
  rw [h2, closedPointStalkEval_algebraMap]

private lemma ideal_pow_mono_left {A : Type} [CommRing A] {I J : Ideal A} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact Ideal.mul_mono (ideal_pow_mono_left h n) h

/-- Uniqueness of local ring homs from `AdicCompletion (maximalIdeal R) R` to a Hausdorff
local ring `O` determined on `AdicCompletion.of`. -/
theorem adicCompletion_localRingHom_ext {R O : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing O] [IsLocalRing O] [IsHausdorff (maximalIdeal O) O]
    (φ₁ φ₂ : AdicCompletion (maximalIdeal R) R →+* O)
    [IsLocalHom (φ₁.comp (algebraMap R (AdicCompletion (maximalIdeal R) R)))]
    [IsLocalHom (φ₂.comp (algebraMap R (AdicCompletion (maximalIdeal R) R)))]
    (h_of : ∀ r : R, φ₁ (AdicCompletion.of (maximalIdeal R) R r) =
      φ₂ (AdicCompletion.of (maximalIdeal R) R r)) :
    φ₁ = φ₂ := by
  ext x
  refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  have hker : x - AdicCompletion.of (maximalIdeal R) R r ∈
      ((maximalIdeal R) ^ n).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
    rw [← AdicCompletion.ker_evalₐ_eq_map_pow (maximalIdeal R).fg_of_isNoetherianRing,
      RingHom.mem_ker, map_sub, ← hr, sub_eq_zero, AdicCompletion.evalₐ_of]
  have hmap (φ : AdicCompletion (maximalIdeal R) R →+* O)
      [IsLocalHom (φ.comp (algebraMap R (AdicCompletion (maximalIdeal R) R)))] :
      φ (x - AdicCompletion.of (maximalIdeal R) R r) ∈ maximalIdeal O ^ n := by
    have hle : ((maximalIdeal R) ^ n).map (φ.comp (algebraMap R _)) ≤ maximalIdeal O ^ n := by
      rw [Ideal.map_pow]
      exact ideal_pow_mono_left (Ideal.map_le_iff_le_comap.mpr fun s hs ↦ Ideal.mem_comap.mpr
        ((mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp hs (isUnit_of_map_unit (φ.comp (algebraMap R _)) s hu))) n
    exact hle (Ideal.map_map (algebraMap R _) φ ▸ Ideal.mem_map_of_mem φ hker)
  have hsub : φ₁ x - φ₂ x =
      φ₁ (x - AdicCompletion.of (maximalIdeal R) R r) -
        φ₂ (x - AdicCompletion.of (maximalIdeal R) R r) := by
    rw [map_sub, map_sub, h_of r]; ring
  rw [hsub]
  exact sub_mem (hmap φ₁) (hmap φ₂)

private lemma stalkMap_comp_eqToHom {X Y : Scheme.{0}} (s₁ s₂ : X ⟶ Y) (f : Y ⟶ Y)
    (h : s₁ ≫ f = s₂) (x : X) {y₁ y₂ : Y} (hy₁ : s₁ x = y₁) (hy₂ : s₂ x = y₂) (hf : f y₁ = y₂) :
    eqToHom (congrArg Y.presheaf.stalk hy₂.symm) ≫ s₂.stalkMap x =
      eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫ f.stalkMap y₁ ≫
        eqToHom (congrArg Y.presheaf.stalk hy₁.symm) ≫ s₁.stalkMap x := by
  subst h; subst hy₁; subst hf
  change eqToHom (rfl : Y.presheaf.stalk ((s₁ ≫ f) x) = Y.presheaf.stalk ((s₁ ≫ f) x)) ≫
      (s₁ ≫ f).stalkMap x =
    eqToHom (rfl : Y.presheaf.stalk (f (s₁ x)) = Y.presheaf.stalk (f (s₁ x))) ≫
      f.stalkMap (s₁ x) ≫
      eqToHom (rfl : Y.presheaf.stalk (s₁ x) = Y.presheaf.stalk (s₁ x)) ≫ s₁.stalkMap x
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    Category.id_comp]
  exact Scheme.Hom.stalkMap_comp s₁ f x

private lemma isLocalHom_formalRingQ0Lat_constCoeffHom
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ}
    {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (O : Type) [CommRing O] [IsLocalRing O] :
    IsLocalHom (FormalRingQ0Lat.constCoeffHom (L := L_lat) (M_hi := M_hi) (hL_hi := hL)
      (U := U_sub) (hU := hU) (hUL := hUL) O) :=
  ⟨fun f hf ↦ (isUnit_iff_constCoeff_formalRingQ0Lat f).mpr hf⟩

private lemma isLocalHom_adicCompletion_algebraMap (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsLocalHom (algebraMap R (AdicCompletion (maximalIdeal R) R)) :=
  ⟨fun r hu ↦ by
    have hu1 := hu.map (AdicCompletion.evalₐ (maximalIdeal R) 1).toRingHom
    change IsUnit (AdicCompletion.evalₐ (maximalIdeal R) 1
      (AdicCompletion.of (maximalIdeal R) R r)) at hu1
    rw [AdicCompletion.evalₐ_of] at hu1
    obtain ⟨s_q, hs_q⟩ := hu1.exists_right_inv
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s_q
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (maximalIdeal R ^ 1)),
      Ideal.Quotient.eq, pow_one] at hs_q
    have hnot : r * s ∉ maximalIdeal R := fun hm ↦ by
      have h1 : (1 : R) ∈ maximalIdeal R := by
        simpa [sub_add_cancel] using add_mem hm (neg_mem hs_q)
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact isUnit_of_mul_isUnit_left ((notMem_maximalIdeal.mp hnot))⟩

private lemma ringEquiv_isLocalHom {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun a h ↦ by simpa using h.map e.symm.toRingHom⟩

private lemma formalCuspRingEquivOfAut_of {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f]
    {z₁ z₂ : Y} (hz : f z₁ = z₂) {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂)
    (r : Y.presheaf.stalk z₂) :
    formalCuspRingEquivOfAut f hz e₁ e₂ (e₂ (AdicCompletion.of (maximalIdeal _) _ r)) =
      e₁ (AdicCompletion.of (maximalIdeal _) _
        ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ f.stalkMap z₁).hom r)) := by
  dsimp only [formalCuspRingEquivOfAut, RingEquiv.trans_apply]
  rw [e₂.symm_apply_apply]
  congr 1

private lemma isLocallyNoetherian_levelCoverTrue
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := by
  let L := levelCoverTrue U 𝔫
  have hpr : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule L.σ L.E.O')) :=
    isProper_proj_toSpecCoeff L.E.O' L.σ
  have : IsProper L.sY' := by
    rw [← L.hf_over]; exact MorphismProperty.comp_mem @IsProper _ _ inferInstance hpr
  exact LocallyOfFiniteType.isLocallyNoetherian L.sY'

private lemma chart_constCoeff_aut_aux {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase : Y ⟶ Spec (.of O)}
    (D₁ D₂ : FormalCuspChartData (F := F) O toBase)
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk D₁.c)) (Y.presheaf.stalk D₁.c) ≃+* D₁.T)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk D₂.c)) (Y.presheaf.stalk D₂.c) ≃+* D₂.T)
    (he₁ : e₁.toRingHom = formalRingQ0LatAdicLiftHom D₁.ψ)
    (he₂ : e₂.toRingHom = formalRingQ0LatAdicLiftHom D₂.ψ)
    (f : Y ⟶ Y) [IsIso f] (hsec_f : D₁.section_ ≫ f = D₂.section_)
    (hz : f D₁.c = D₂.c) (x : D₂.T) :
    FormalRingQ0Lat.constCoeffHom O (formalCuspRingEquivOfAut f hz e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom O x := by
  let R₂ := Y.presheaf.stalk D₂.c
  have : IsNoetherianRing R₂ := inferInstance
  let σ_T := formalCuspRingEquivOfAut f hz e₁ e₂
  let φ₁ : AdicCompletion (maximalIdeal R₂) R₂ →+* O :=
    (FormalRingQ0Lat.constCoeffHom O).comp (σ_T.toRingHom.comp e₂.toRingHom)
  let φ₂ : AdicCompletion (maximalIdeal R₂) R₂ →+* O :=
    (FormalRingQ0Lat.constCoeffHom O).comp e₂.toRingHom
  have : IsLocalHom (FormalRingQ0Lat.constCoeffHom (L := D₁.L) (M_hi := D₁.M_hi)
      (hL_hi := D₁.hL) (U := D₁.U) (hU := D₁.hU) (hUL := D₁.hUL) O) :=
    isLocalHom_formalRingQ0Lat_constCoeffHom O
  have : IsLocalHom (FormalRingQ0Lat.constCoeffHom (L := D₂.L) (M_hi := D₂.M_hi)
      (hL_hi := D₂.hL) (U := D₂.U) (hU := D₂.hU) (hUL := D₂.hUL) O) :=
    isLocalHom_formalRingQ0Lat_constCoeffHom O
  have : IsLocalHom σ_T.toRingHom := ringEquiv_isLocalHom σ_T
  have : IsLocalHom e₂.toRingHom := ringEquiv_isLocalHom e₂
  have : IsLocalHom (algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂)) :=
    isLocalHom_adicCompletion_algebraMap R₂
  have : IsLocalHom (φ₁.comp (algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂))) :=
    @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _
      (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance
        (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance inferInstance)) inferInstance
  have : IsLocalHom (φ₂.comp (algebraMap R₂ (AdicCompletion (maximalIdeal R₂) R₂))) :=
    @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _
      (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance inferInstance) inferInstance
  have heq : φ₁ = φ₂ := by
    refine adicCompletion_localRingHom_ext φ₁ φ₂ fun r ↦ ?_
    change FormalRingQ0Lat.constCoeffHom O (σ_T (e₂ (AdicCompletion.of (maximalIdeal R₂) R₂ r))) =
      FormalRingQ0Lat.constCoeffHom O (e₂ (AdicCompletion.of (maximalIdeal R₂) R₂ r))
    rw [formalCuspRingEquivOfAut_of]
    let r₁ : Y.presheaf.stalk D₁.c :=
      ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ f.stalkMap D₁.c).hom r)
    have hl1 : e₁ (AdicCompletion.of (maximalIdeal _) _ r₁) = D₁.ψ r₁ := by
      change e₁.toRingHom _ = _; rw [he₁, formalRingQ0LatAdicLiftHom_of]
    have hl2 : e₂ (AdicCompletion.of (maximalIdeal R₂) R₂ r) = D₂.ψ r := by
      change e₂.toRingHom _ = _; rw [he₂, formalRingQ0LatAdicLiftHom_of]
    rw [hl1, hl2]
    change D₁.evalStalkHom r₁ = D₂.evalStalkHom r
    rw [cuspChart_evalStalkHom_eq_sec D₁, cuspChart_evalStalkHom_eq_sec D₂]
    have hst := stalkMap_comp_eqToHom D₁.section_ D₂.section_ f hsec_f (closedPoint O)
      D₁.section_closedPoint D₂.section_closedPoint hz
    have happ := congrArg (fun h : Y.presheaf.stalk D₂.c ⟶
        (Spec (.of O)).presheaf.stalk (closedPoint O) ↦ h.hom r) hst
    exact congrArg (closedPointStalkEval O) happ.symm
  have hx' := congrArg (fun φ : AdicCompletion (maximalIdeal R₂) R₂ →+* O ↦ φ (e₂.symm x)) heq
  simpa only [φ₁, φ₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] using hx'

/-- `FormalRingQ0Lat.constCoeffHom` is invariant under `formalCuspRingEquivOfAut` along a section
automorphism `(OC.chart c₁).section_ ≫ (L.σY' g⁻¹) = (OC.chart c₂).section_`. -/
theorem chart_constCoeff_aut {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    {OC : TrueOrbitCuspChartInput U 𝔫 Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
    (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (g : (levelCoverTrue U 𝔫).G)
    (hsec_g : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) (x : CuspFormalRing OC c₂ (levelCoverTrue U 𝔫).E.O') :
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hsec_g) (D.e_cl c₁) (D.e_cl c₂) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x := by
  have : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  exact chart_constCoeff_aut_aux (OC.chart c₁) (OC.chart c₂) (D.e_cl c₁) (D.e_cl c₂)
    (D.he_cl_lift c₁) (D.he_cl_lift c₂) ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom hsec_g
    (cuspClosedPt_act_eq OC hsec_g) x

end ClosedPointEval

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
