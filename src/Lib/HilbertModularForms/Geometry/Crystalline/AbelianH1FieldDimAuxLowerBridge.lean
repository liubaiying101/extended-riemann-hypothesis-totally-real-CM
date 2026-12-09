module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge3
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge4
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge5
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Tangent-Space Injection Bridge for `g ≤ dim_L H¹(B, 𝒪_B)`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite DualNumber TrivSqZeroExt TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

theorem finrank_cohomology_one_ge_of_finite_mumfordKernel
    (L : Type u) [Field L] [IsAlgClosed L] (B : AbelianVariety L) (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (U₀ : B.toScheme.Opens) (hU₀ : IsAffineOpen U₀) (hne : Nonempty U₀)
    (H : Over (Spec (.of L))) [GrpObj H] («ι» : H ⟶ B.toOver) [IsMonHom «ι»] [IsClosedImmersion «ι».left] [IsFinite H.hom]
    (ℒ : InvertibleSheaf B.toScheme)
    (hker : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver), (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 ↔ ∃ a' : T ⟶ H, a' ≫ «ι» = a)
    (hinv : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver) (h : T ⟶ H), (mumfordPicardMap ℒ).app (op T) ⟨a * (h ≫ «ι»)⟩ = (mumfordPicardMap ℒ).app (op T) ⟨a⟩) :
    letI : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
    letI : Module L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) := cohomologyBaseModule L B.toScheme (SheafOfModules.unit B.toScheme.ringCatSheaf) 1
    g ≤ Module.finrank L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) := by
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : Mono «ι» := mono_over_of_mono_left «ι»; let G := finiteFlatCommGroupSchemeOfClosedSubgroup L B H «ι»
  let ιG : G.toOver ⟶ B.toOver := «ι»; have : IsMonHom ιG := ⟨IsMonHom.one_hom «ι», IsMonHom.mul_hom «ι»⟩; have : Mono ιG.left := inferInstanceAs (Mono «ι».left); have : Mono ιG := mono_over_of_mono_left ιG
  let _ : ModObj G.toOver B.toOver := subgroupActionModObj (G := G.toOver) (B := B.toOver) ιG
  have : Mono (ModObj.leftSMul G.toOver B.toOver) := mono_leftSMul_subgroupAction (G := G.toOver) (B := B.toOver) ιG
  obtain ⟨Q, π, hfinπ, hflatπ, hsurjπ, -, -, hkp, -⟩ := exists_groupActionQuotient_isTorsor (G := G) (X := B.toOver) (hasRelStableAffineCover_subgroupAction L B U₀ hU₀ hne G ιG)
  let C : QuotCtx L B := ⟨G.toOver, inferInstance, ιG, inferInstance, Q, π, hflatπ, hsurjπ, hfinπ, hkp, ℒ, hker, hinv⟩
  let q₀sec : Spec (.of L) ⟶ Q.left := B.zeroSection ≫ π.left
  have hq₀sec : q₀sec ≫ Q.hom = 𝟙 (Spec (.of L)) := by rw [Category.assoc, Over.w π, B.zeroSection_comp_toOver_hom]
  let _ : Module L (ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L))) := Module.compHom _ (residueFieldRingEquivOfSection hq₀sec).symm.toRingHom
  obtain ⟨U, hU, hq₀U, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (q₀sec (IsLocalRing.closedPoint L)))
  let _ : Algebra L Γ(Q.left, U) := ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom.toAlgebra
  let hle : ⊤ ≤ q₀sec ⁻¹ᵁ U := fun x _ ↦ by rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]; exact hq₀U
  let augRing := q₀sec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of L)).hom
  let aug : Γ(Q.left, U) →ₐ[L] L := augAlgHom Q q₀sec hq₀sec hq₀U
  let _ : Algebra Γ(Q.left, U) L := aug.toRingHom.toAlgebra
  have : IsScalarTower L Γ(Q.left, U) L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (aug.commutes r).symm)
  have : Subsingleton (LineBundleClass (dualBase L).left) := subsingleton_lineBundleClass_of_sqZero
    (TrivSqZeroExt.fstHom L L L : L[ε] →+* L) (algebraMap L L[ε]) (by ext; simp)
    (le_bot_iff.mp <| pow_two (RingHom.ker (TrivSqZeroExt.fstHom L L L : L[ε] →+* L)) ▸ Ideal.mul_le.mpr fun a ha b hb ↦ by
      have ha0 : a.fst = 0 := ha; have hb0 : b.fst = 0 := hb; rw [Ideal.mem_bot]; ext <;> simp [ha0, hb0])
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of L)))).left) := LineBundleClass.subsingleton_spec L
  obtain ⟨⟨tanDeriv, htanDeriv_inj⟩, hfac, hfrom⟩ := exists_inj_linear_derivation Q q₀sec hq₀sec hU hq₀U
  let u_der (d : Derivation L Γ(Q.left, U) L) : dualBase L ⟶ Q := Over.homMk (Spec.map (CommRingCat.ofHom (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L d).1.toRingHom) ≫ hU.fromSpec) (by rw [Category.assoc, hfrom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun r ↦ (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L d).1.commutes r)
  have hu_sec (d : Derivation L Γ(Q.left, U) L) : dualSecε L ≫ u_der d = Over.homMk q₀sec hq₀sec := Over.OverMorphism.ext <| by
    change (Spec.map _ ≫ Spec.map _) ≫ hU.fromSpec = q₀sec; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hfac]; congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp; rfl)
  have hu_scale (c : L) (d : Derivation L Γ(Q.left, U) L) :
      Over.homMk (Spec.map (CommRingCat.ofHom (dualNumberScale L c).toRingHom)) (by change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun r ↦ (dualNumberScale L c).commutes r) ≫ u_der d = u_der (c • d) := Over.OverMorphism.ext <| by
    change (Spec.map _ ≫ Spec.map _) ≫ hU.fromSpec = Spec.map _ ≫ hU.fromSpec; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3
    ext a <;> simp
  have hq₀ : (Over.homMk q₀sec hq₀sec : 𝟙_ (Over (Spec (.of L))) ⟶ Q) =
      Over.homMk ((𝟙_ (Over (Spec (.of L)))).hom ≫ B.zeroSection ≫ C.π.left)
        (by change (𝟙 (Spec (.of L)) ≫ q₀sec) ≫ Q.hom = 𝟙 (Spec (.of L)); rw [Category.id_comp, hq₀sec]) :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  let dualKer (v : ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L))) : (LineBundleClass.pullbackHom (dualNumberIncl L B.toScheme)).ker :=
    ⟨LineBundleClass.pullback (dualIso L B).hom (descendLBClass C (dualBase L) (u_der (tanDeriv v))), by
      rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, dualIncl_comp_dualIso]
      erw [← LineBundleClass.pullback_comp, descendLBClass_comp]
      rw [hu_sec, hq₀, descendLBClass_zero, LineBundleClass.pullback_one]⟩
  have hdual_add (v₁ v₂ : ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L))) : dualKer (v₁ + v₂) = dualKer v₁ * dualKer v₂ := by
    let d₁ := tanDeriv v₁; let d₂ := tanDeriv v₂
    let d12 : Γ(Q.left, U) →ₐ[L] TrivSqZeroExt L (L × L) := {
      toFun := fun a ↦ inl (aug a) + inr (d₁ a, d₂ a)
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_mul' := fun a b ↦ by apply TrivSqZeroExt.ext; exact (by simp); apply Prod.ext <;> (simp [d₁.leibniz, d₂.leibniz, Algebra.smul_def, RingHom.algebraMap_toAlgebra]; ring)
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := fun a b ↦ by apply TrivSqZeroExt.ext; exact (by simp); apply Prod.ext <;> simp
      commutes' := fun r ↦ by apply TrivSqZeroExt.ext; exact (by simp [algebraMap_eq_inl, aug.commutes]); apply Prod.ext <;> simp [algebraMap_eq_inl] }
    let u12 : dualBase2 L ⟶ Q := Over.homMk (Spec.map (CommRingCat.ofHom d12.toRingHom) ≫ hU.fromSpec) (by rw [Category.assoc, hfrom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun r ↦ d12.commutes r)
    have hu12_sec : dualSec2 L ≫ u12 = Over.homMk q₀sec hq₀sec := Over.OverMorphism.ext <| by change (Spec.map _ ≫ Spec.map _) ≫ hU.fromSpec = q₀sec; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hfac]; congr 2; exact CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [d12]; rfl)
    have hev (f : L × L →ₗ[L] L) (d : Derivation L Γ(Q.left, U) L) (hfd : ∀ a, f (d₁ a, d₂ a) = d a) : evalSqZeroOver f ≫ u12 = u_der d := Over.OverMorphism.ext <| by
      change (Spec.map _ ≫ Spec.map _) ≫ hU.fromSpec = Spec.map _ ≫ hU.fromSpec; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3; refine RingHom.ext fun a ↦ ?_; ext <;> simp [evalSqZero, d12, hfd a]; rfl
    obtain ⟨K₁₂, hK₁₂⟩ := LineBundleClass.mk_surjective (descendLBClass C (dualBase2 L) u12)
    have hK₁₂_incl : LineBundleClass.pullback (dualIncl2 L B) (LineBundleClass.mk K₁₂) = 1 := by
      rw [hK₁₂, dualIncl2, ← LineBundleClass.pullback_comp, descendLBClass_comp, hu12_sec, hq₀, descendLBClass_zero, LineBundleClass.pullback_one]
    have hsub (f : L × L →ₗ[L] L) (d : Derivation L Γ(Q.left, U) L) (hfd : ∀ a, f (d₁ a, d₂ a) = d a) :
        LineBundleClass.pullback (evalSqZeroMap B f) (LineBundleClass.mk K₁₂) = LineBundleClass.pullback (dualIso L B).hom (descendLBClass C (dualBase L) (u_der d)) := by
      rw [hK₁₂, evalSqZeroMap, ← LineBundleClass.pullback_comp, descendLBClass_comp, hev f d hfd]
    apply dualNumberPicKerToH1_injective L B.toScheme
    change dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (dualKer (v₁ + v₂))) = dualNumberPicKerToH1 L B.toScheme (Additive.ofMul (dualKer v₁ * dualKer v₂))
    rw [ofMul_mul, map_add]
    have hadd := dualNumberPicKerToH1_sqZeroAdd B K₁₂ hK₁₂_incl
    have h1 := hsub (LinearMap.fst L L L + LinearMap.snd L L L) (tanDeriv (v₁ + v₂)) (fun a ↦ by simp [d₁, d₂, map_add])
    have h2 := hsub (LinearMap.fst L L L) d₁ (fun _ ↦ rfl)
    have h3 := hsub (LinearMap.snd L L L) d₂ (fun _ ↦ rfl)
    refine Eq.trans ?_ (hadd.trans ?_)
    · congr 2; exact Subtype.ext h1.symm
    · congr 1 <;> congr 2 <;> exact Subtype.ext (by first | exact h2 | exact h3)
  let _ := dualNumberPicKerModule L B.toScheme
  let dualLin : ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L)) →ₗ[L] Additive (LineBundleClass.pullbackHom (dualNumberIncl L B.toScheme)).ker :=
    { toFun := fun v ↦ Additive.ofMul (dualKer v), map_add' := fun v₁ v₂ ↦ by rw [hdual_add v₁ v₂, ofMul_mul], map_smul' := fun c v ↦ by
        apply Additive.toMul.injective
        rw [RingHom.id_apply, dualNumberPicKerModule_smul, toMul_ofMul, toMul_ofMul, toMul_ofMul]
        apply Subtype.ext
        erw [dualNumberPicKerScale_coe]
        dsimp only [dualKer]
        rw [LineBundleClass.pullback_comp, dualScale_comp_dualIso]
        erw [← LineBundleClass.pullback_comp, descendLBClass_comp]
        rw [hu_scale]
        exact congrArg (fun d ↦ LineBundleClass.pullback (dualIso L B).hom (descendLBClass C (dualBase L) (u_der d))) (tanDeriv.map_smul c v) }
  have hdual_inj : Function.Injective dualLin := (injective_iff_map_eq_zero dualLin).2 fun v hv ↦ by
    have hv1 : descendLBClass C (dualBase L) (u_der (tanDeriv v)) = 1 := by
      have h1 := congrArg (fun x : Additive (LineBundleClass.pullbackHom (dualNumberIncl L B.toScheme)).ker ↦ LineBundleClass.pullback (dualIso L B).inv (Additive.toMul x).1) hv
      simpa [dualLin, dualKer, LineBundleClass.pullback_comp] using h1
    have hu0 := eq_zero_of_descendLBClass_eq_one C (u_der (tanDeriv v)) hv1
    have htan0 : tanDeriv v = 0 := (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L).injective <| Subtype.ext <| AlgHom.ext fun a ↦ by
      have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
      have hsp : Spec.map (CommRingCat.ofHom (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L (tanDeriv v)).1.toRingHom) =
          Spec.map (CommRingCat.ofHom (algebraMap L L[ε])) ≫ Spec.map augRing := (cancel_mono hU.fromSpec).mp <| by
        change Spec.map _ ≫ hU.fromSpec = _
        have hu0' : Spec.map (CommRingCat.ofHom (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L (tanDeriv v)).1.toRingHom) ≫ hU.fromSpec =
            (dualBase L).hom ≫ (B.zeroSection ≫ C.π.left) := hu0
        have hb : (dualBase L).hom = Spec.map (CommRingCat.ofHom (algebraMap L L[ε])) := rfl
        rw [hu0', ← Category.assoc, hb]
        change _ ≫ q₀sec = _
        rw [← hfac, Category.assoc]
      have h0 : (derivationToTrivSqZeroExtEquivLift L Γ(Q.left, U) L (tanDeriv v)).1 a = algebraMap L L[ε] (aug a) :=
        congrArg (fun φ : CommRingCat.of Γ(Q.left, U) ⟶ CommRingCat.of L[ε] ↦ φ.hom a) (Spec.map_injective (hsp.trans (Spec.map_comp augRing _).symm))
      ext <;> simp [h0, algebraMap_eq_inl]; rfl
    exact htanDeriv_inj (htan0.trans (map_zero tanDeriv).symm)
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := inferInstanceAs (IsProper B.toOver.hom)
  let _ : Module L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) := cohomologyBaseModule L B.toScheme (SheafOfModules.unit B.toScheme.ringCatSheaf) 1
  have _ : Module.Finite L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) := finite_cohomology_of_isProper L (SheafOfModules.unit B.toScheme.ringCatSheaf) 1
  exact (finrank_zariskiTangentSpace_quotient_ge L B g Q π).trans (LinearMap.finrank_le_finrank_of_injective (f := (dualNumberPicKerToH1Linear L B.toScheme).comp dualLin) ((dualNumberPicKerToH1Linear_injective L B.toScheme).comp hdual_inj))
end Lib.HilbertModularForms.Geometry.Crystalline
