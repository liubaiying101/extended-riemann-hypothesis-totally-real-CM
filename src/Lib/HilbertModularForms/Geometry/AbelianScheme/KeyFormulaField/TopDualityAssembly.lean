module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityField
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingTrivial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-!
# Link 5 Theorem 4: `H^g(A, δ_d^∨)` Bijectivity over Any Field

Proves:
1. `bijective_cohomology_dualEval_top_abelianScheme_field`: `H^g(A, δ_d^∨)` is bijective over any
   field `K` when `s : Fin d → Γ(M, ⊤)` is a `K`-basis of `H⁰(A, M)`.
2. `bijective_cohomology_dualEval_top_abelianScheme_field_of_linearIndependent`: same hypothesis
   phrased via `Module.finrank K H⁰(A, M) = d` and `LinearIndependent K`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.AlgebraicGeometry.AbelianVariety
open scoped MonObj TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

/-- **Link 5 (4): `H^g(A, δ_d^∨)` is bijective over any field when `s` is a basis of `H⁰(A, M)`.** -/
theorem bijective_cohomology_dualEval_top_abelianScheme_field (K : Type) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    (hs : letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
      Function.Bijective (fun c : Fin d → K ↦
        ∑ i, c i • (cohomologyZeroBaseLinearEquiv K A.toScheme M.obj).symm (s i))) :
    Function.Bijective (cohomologyMap (fieldKoszulDualEvalMap M s) g) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let L := AlgebraicClosure K
  let φ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let B := (A.baseChange φ).toAbelianVariety
  let p₁ : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom φ
  let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
  have hpb : IsPullback p₁ ((pullback A.toOver.hom φ) ↘ Spec (.of L))
      (A.toScheme ↘ Spec (.of K)) φ := IsPullback.of_hasPullback A.toOver.hom φ
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of K))
  have : QuasiSeparatedSpace A.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of K))
  have hsmB : SmoothOfRelativeDimension g B.toOver.hom := smooth_baseChange_field φ A g
  let ML : InvertibleSheaf B.toScheme := (InvertibleSheaf.pullback p₁).obj M
  let sL : Fin d → Γ(ML.obj, ⊤) := fieldPullbackSectionTuple p₁ M s
  have hsL : Function.Bijective (fun c : Fin d → L ↦
      ∑ i, c i • (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm (sL i)) :=
    bijective_zero_eval_baseChange hpb M s hs
  obtain ⟨eSrc, eTgt, hcomm⟩ := pullback_fieldKoszulDualEvalMap_comm p₁ M s
  suffices hL : Function.Bijective
      (cohomologyMapBaseLinear L B.toScheme (fieldKoszulDualEvalMap ML sL) g) by
    have hpbMap : Function.Bijective
        (cohomologyMapBaseLinear L B.toScheme
          ((Scheme.Modules.pullback p₁).map (fieldKoszulDualEvalMap M s)) g) := by
      have hc : cohomologyMapBaseLinear L B.toScheme
            ((Scheme.Modules.pullback p₁).map (fieldKoszulDualEvalMap M s)) g =
          (cohomologyBaseLinearEquivOfIso L eTgt.symm g).toLinearMap.comp
            ((cohomologyMapBaseLinear L B.toScheme (fieldKoszulDualEvalMap ML sL) g).comp
              (cohomologyBaseLinearEquivOfIso L eSrc g).toLinearMap) := by
        have hfac : (Scheme.Modules.pullback p₁).map (fieldKoszulDualEvalMap M s) =
            eSrc.hom ≫ fieldKoszulDualEvalMap ML sL ≫ eTgt.symm.hom := by
          rw [Iso.symm_hom, ← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          cohomologyBaseLinearEquivOfIso_apply]
        rw [hfac, cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_comp]
        rfl
      rw [hc]
      exact (cohomologyBaseLinearEquivOfIso L eTgt.symm g).bijective.comp
        (hL.comp (cohomologyBaseLinearEquivOfIso L eSrc g).bijective)
    have hnat := cohomologyMapBaseLinear_comp_cohomologyBaseChange hpb
      (fieldKoszulDualEvalMap M s) g
    rw [← cohomologyBaseChangeLinearEquiv_toLinearMap hpb M.dual.obj g,
      ← cohomologyBaseChangeLinearEquiv_toLinearMap hpb (⨁ fun _ ↦ 𝟙_ A.toScheme.Modules) g]
      at hnat
    have hbc_map : Function.Bijective
        ((cohomologyMapBaseLinear K A.toScheme (fieldKoszulDualEvalMap M s) g).baseChange L) := by
      have hcomm_fn : ∀ z,
          (cohomologyBaseChangeLinearEquiv hpb (⨁ fun _ ↦ 𝟙_ A.toScheme.Modules) g)
            ((LinearMap.baseChange L (cohomologyMapBaseLinear K A.toScheme (fieldKoszulDualEvalMap M s) g)) z) =
          (cohomologyMapBaseLinear L B.toScheme
              ((Scheme.Modules.pullback p₁).map (fieldKoszulDualEvalMap M s)) g)
            ((cohomologyBaseChangeLinearEquiv hpb M.dual.obj g) z) :=
        fun z ↦ (LinearMap.congr_fun hnat z).symm
      constructor
      · intro z₁ z₂ h
        apply (cohomologyBaseChangeLinearEquiv hpb M.dual.obj g).injective
        apply hpbMap.1
        rw [← hcomm_fn z₁, ← hcomm_fn z₂, h]
      · intro w
        obtain ⟨y, hy⟩ := hpbMap.2
          ((cohomologyBaseChangeLinearEquiv hpb (⨁ fun _ ↦ 𝟙_ A.toScheme.Modules) g) w)
        obtain ⟨z, rfl⟩ := (cohomologyBaseChangeLinearEquiv hpb M.dual.obj g).surjective y
        refine ⟨z, (cohomologyBaseChangeLinearEquiv hpb (⨁ fun _ ↦ 𝟙_ A.toScheme.Modules) g).injective ?_⟩
        rw [hcomm_fn z, hy]
    exact (bijective_cohomologyMapBaseLinear_iff (fieldKoszulDualEvalMap M s) g).mpr
      (bijective_of_bijective_baseChange
        (cohomologyMapBaseLinear K A.toScheme (fieldKoszulDualEvalMap M s) g) hbc_map)
  cases g with
  | zero =>
    have hdim : B.dim = 0 := dim_zero_of_smooth_zero B
    obtain ⟨eM⟩ := trivial_iso_of_dim_zero B hdim ML
    obtain ⟨eD⟩ := trivial_iso_of_dim_zero B hdim ML.dual
    have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
    have hfin1 : Module.finrank L (Cohomology ML.obj 0) = 1 := by
      have e0 : Cohomology ML.obj 0 ≃ₗ[L] (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) :=
        (cohomologyBaseLinearEquivOfIso L eM 0).trans
          ((cohomologyZeroBaseLinearEquiv L B.toScheme _).trans
            (unitHomEquivTopBaseLinear L B.toScheme _).symm)
      rw [(e0.trans (unitEndoEquivBase L B)).finrank_eq, Module.finrank_self]
    let evalL : (Fin d → L) →ₗ[L] Cohomology ML.obj 0 :=
      { toFun c := ∑ i, c i • (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm (sL i)
        map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' r c := by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hd1 : d = 1 := by
      have := (LinearEquiv.ofBijective evalL hsL).finrank_eq
      rwa [Module.finrank_fin_fun, hfin1] at this
    let i₀ : Fin d := ⟨0, hd1 ▸ Nat.zero_lt_one⟩
    have hs0 : sL i₀ ≠ 0 := by
      intro h0
      have hev0 : evalL (Pi.single i₀ (1 : L)) = 0 := by
        dsimp only [evalL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i₀]
        · simp [h0]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact False.elim (h (Finset.mem_univ i₀))
      have hinj : Pi.single i₀ (1 : L) = 0 := hsL.1 (hev0.trans (map_zero evalL).symm)
      have h0 : (Pi.single i₀ (1 : L) : Fin d → L) i₀ = (0 : Fin d → L) i₀ := congrFun hinj i₀
      rw [Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
    have hev_ne : fieldKoszulEv ML sL i₀ ≠ 0 := by
      intro h0
      apply hs0
      rw [← dualHomUnitEquivBaseLinear_fieldKoszulEv L B.toScheme ML sL i₀, h0, map_zero]
    have hcomp_ne : eD.inv ≫ fieldKoszulEv ML sL i₀ ≠ 0 := by
      intro h0
      exact hev_ne (by simpa using congrArg (eD.hom ≫ ·) h0)
    have : IsIso (eD.inv ≫ fieldKoszulEv ML sL i₀) :=
      isIso_of_ne_zero_unitEndo L B _ hcomp_ne
    have : IsIso (fieldKoszulEv ML sL i₀) := by
      have heq : fieldKoszulEv ML sL i₀ = eD.hom ≫ (eD.inv ≫ fieldKoszulEv ML sL i₀) := by
        simp
      rw [heq]; infer_instance
    have : IsIso (biproduct.π (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i₀) :=
      biproduct_unit_isIso_pi_of_d_eq_one hd1 i₀
    have : IsIso (fieldKoszulDualEvalMap ML sL) := by
      have hfac : fieldKoszulDualEvalMap ML sL ≫
          biproduct.π (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i₀ = fieldKoszulEv ML sL i₀ :=
        biproduct.lift_π _ i₀
      have heq : fieldKoszulDualEvalMap ML sL =
          fieldKoszulEv ML sL i₀ ≫ inv (biproduct.π (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i₀) := by
        rw [← hfac, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [heq]; infer_instance
    have heq_bij : ⇑(cohomologyMapBaseLinear L B.toScheme (fieldKoszulDualEvalMap ML sL) 0) =
        ⇑(cohomologyBaseLinearEquivOfIso L (asIso (fieldKoszulDualEvalMap ML sL)) 0) :=
      funext fun x ↦
        (cohomologyBaseLinearEquivOfIso_apply L (asIso (fieldKoszulDualEvalMap ML sL)) 0 x).symm
    rw [heq_bij]
    exact (cohomologyBaseLinearEquivOfIso L (asIso (fieldKoszulDualEvalMap ML sL)) 0).bijective
  | succ n =>
    obtain ⟨iso, hiso⟩ := exists_unitTopDualEquiv_of_abelianVariety n B
    let D : B.toScheme.Modules := ⨁ (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules)
    let eFree : D ≅ _root_.SheafOfModules.free (R := B.toScheme.ringCatSheaf) (Fin d) :=
      ((𝟙_ B.toScheme.Modules).biproductConstIsoTensorFree (Fin d)).trans
        (λ_ (_root_.SheafOfModules.free (R := B.toScheme.ringCatSheaf) (Fin d)))
    have : D.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent B.toScheme.ringCatSheaf).prop_of_iso eFree.symm inferInstance
    have : D.IsFiniteType := inferInstance
    have : Module.Finite L (Cohomology ML.dual.obj (n + 1)) :=
      finite_cohomology_top_of_abelianVariety n B ML.dual.obj
    have : Module.Finite L (Cohomology D (n + 1)) :=
      finite_cohomology_top_of_abelianVariety n B D
    apply bijective_of_dualMap_bijective
    let u := fieldKoszulDualEvalMap ML sL
    let precomp : (D ⟶ 𝟙_ B.toScheme.Modules) →ₗ[L] (ML.dual.obj ⟶ 𝟙_ B.toScheme.Modules) :=
      { toFun θ := u ≫ θ
        map_add' θ₁ θ₂ := Preadditive.comp_add _ _ _ _ _ _
        map_smul' r θ := by rw [RingHom.id_apply, baseHom_comp_left_smul] }
    have hconj : (cohomologyMapBaseLinear L B.toScheme u (n + 1)).dualMap =
        (iso ML.dual.obj).toLinearMap.comp (precomp.comp (iso D).symm.toLinearMap) := by
      ext θ x
      simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        precomp, LinearMap.coe_mk, AddHom.coe_mk]
      have hnat := hiso u ((iso D).symm θ)
      rw [LinearEquiv.apply_symm_apply] at hnat
      exact (LinearMap.congr_fun hnat x).symm
    rw [hconj]
    refine (iso ML.dual.obj).bijective.comp (LinearEquiv.bijective (iso D).symm |> fun h ↦ ?_)
    have hpre : Function.Bijective precomp := by
      let descL : (Fin d → L) →ₗ[L] (D ⟶ 𝟙_ B.toScheme.Modules) :=
        { toFun c := biproduct.desc fun i : Fin d ↦ c i • (𝟙 (𝟙_ B.toScheme.Modules))
          map_add' c₁ c₂ := by
            apply biproduct.hom_ext'; intro i
            simp only [biproduct.ι_desc, Preadditive.comp_add, Pi.add_apply, add_smul]
          map_smul' r c := by
            apply biproduct.hom_ext'; intro i
            simp only [RingHom.id_apply, biproduct.ι_desc, Pi.smul_apply, smul_eq_mul, mul_smul]
            rw [baseHom_comp_left_smul, biproduct.ι_desc] }
      let projL : (D ⟶ 𝟙_ B.toScheme.Modules) →ₗ[L] (Fin d → L) :=
        { toFun θ i := unitEndoEquivBase L B
            (biproduct.ι (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i ≫ θ)
          map_add' θ₁ θ₂ := funext fun i ↦ by
            simp only [Preadditive.comp_add, _root_.map_add, Pi.add_apply]
          map_smul' r θ := funext fun i ↦ by
            simp only [RingHom.id_apply, baseHom_comp_left_smul, _root_.map_smul, Pi.smul_apply,
              smul_eq_mul] }
      have hdescL_surj : Function.Surjective descL := fun θ ↦ by
        refine ⟨projL θ, ?_⟩
        apply biproduct.hom_ext'; intro i
        simp only [descL, projL, LinearMap.coe_mk, AddHom.coe_mk, biproduct.ι_desc]
        rw [← unitEndoEquivBase_symm_apply, LinearEquiv.symm_apply_apply]
      let ePost : (ML.dual.obj ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Cohomology ML.obj 0 :=
        (dualHomUnitEquivBaseLinear L B.toScheme ML).trans
          (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm
      have hcomp_eval : (ePost.toLinearMap.comp precomp).comp descL =
          { toFun c := ∑ i, c i • (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm (sL i)
            map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' r c := by
              simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] } := by
        refine LinearMap.ext fun c ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, precomp, descL,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hu_desc : u ≫ biproduct.desc (fun i : Fin d ↦ c i • (𝟙 (𝟙_ B.toScheme.Modules))) =
            ∑ i : Fin d, c i • fieldKoszulEv ML sL i := by
          calc u ≫ biproduct.desc (fun i ↦ c i • 𝟙 _)
              = u ≫ (𝟙 D ≫ biproduct.desc (fun i ↦ c i • 𝟙 _)) := by rw [Category.id_comp]
            _ = u ≫ ((∑ i : Fin d, biproduct.π (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i ≫
                    biproduct.ι (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i) ≫
                  biproduct.desc (fun i ↦ c i • 𝟙 _)) := by
                rw [← biproduct.total (f := fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules)]
            _ = ∑ i : Fin d, (u ≫ biproduct.π (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i) ≫
                  (biproduct.ι (fun _ : Fin d ↦ 𝟙_ B.toScheme.Modules) i ≫
                    biproduct.desc (fun i ↦ c i • 𝟙 _)) := by
                simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
            _ = ∑ i : Fin d, fieldKoszulEv ML sL i ≫ (c i • 𝟙 _) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [u, fieldKoszulDualEvalMap]
                rw [biproduct.lift_π, biproduct.ι_desc]
            _ = ∑ i : Fin d, c i • fieldKoszulEv ML sL i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [baseHom_comp_left_smul, Category.comp_id]
        rw [hu_desc, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.map_smul]
        dsimp only [ePost, LinearEquiv.trans_apply]
        rw [dualHomUnitEquivBaseLinear_fieldKoszulEv]
      have htot : Function.Bijective ((ePost.toLinearMap.comp precomp).comp descL) := by
        rw [hcomp_eval]; exact hsL
      constructor
      · intro θ₁ θ₂ h
        obtain ⟨c₁, rfl⟩ := hdescL_surj θ₁
        obtain ⟨c₂, rfl⟩ := hdescL_surj θ₂
        exact congrArg descL (htot.1 (congrArg ePost h))
      · intro w
        obtain ⟨c, hc⟩ := htot.2 (ePost w)
        exact ⟨descL c, ePost.injective hc⟩
    exact hpre.comp h

/-- Variant of `bijective_cohomology_dualEval_top_abelianScheme_field` taking `finrank = d` and
`LinearIndependent`. -/
theorem bijective_cohomology_dualEval_top_abelianScheme_field_of_linearIndependent (K : Type)
    [Field K] (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    (hdim : letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
      Module.finrank K (Cohomology M.obj 0) = d)
    (hlin : letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
      LinearIndependent K fun i : Fin d ↦
        (cohomologyZeroBaseLinearEquiv K A.toScheme M.obj).symm (s i)) :
    Function.Bijective (cohomologyMap (fieldKoszulDualEvalMap M s) g) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  refine bijective_cohomology_dualEval_top_abelianScheme_field K A g M s ?_
  let v : Fin d → Cohomology M.obj 0 := fun i ↦
    (cohomologyZeroBaseLinearEquiv K A.toScheme M.obj).symm (s i)
  let evalK : (Fin d → K) →ₗ[K] Cohomology M.obj 0 :=
    { toFun c := ∑ i, c i • v i
      map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r c := by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hinj : Function.Injective evalK := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    exact linearIndependent_iff'.mp hlin Finset.univ c hc i (Finset.mem_univ i)
  by_cases hd0 : d = 0
  · subst hd0
    let L := AlgebraicClosure K
    let φ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let B := (A.baseChange φ).toAbelianVariety
    let p₁ : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom φ
    let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
    have hpb : IsPullback p₁ ((pullback A.toOver.hom φ) ↘ Spec (.of L))
        (A.toScheme ↘ Spec (.of K)) φ := IsPullback.of_hasPullback A.toOver.hom φ
    have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
    have : CompactSpace A.toScheme :=
      QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of K))
    have : QuasiSeparatedSpace A.toScheme :=
      quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of K))
    have hsmB : SmoothOfRelativeDimension g B.toOver.hom := smooth_baseChange_field φ A g
    let ML : InvertibleSheaf B.toScheme := (InvertibleSheaf.pullback p₁).obj M
    let eM : (Scheme.Modules.pullback p₁).obj M.obj ≅ ML.obj :=
      eqToIso (InvertibleSheaf.pullback_obj_obj p₁ M).symm
    have hfinL : Module.Finite L (Cohomology ML.obj 0) := by
      cases g with
      | zero =>
        have hdimB : B.dim = 0 := dim_zero_of_smooth_zero B
        obtain ⟨eML⟩ := trivial_iso_of_dim_zero B hdimB ML
        have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
        let e0 : Cohomology ML.obj 0 ≃ₗ[L] (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) :=
          (cohomologyBaseLinearEquivOfIso L eML 0).trans
            ((cohomologyZeroBaseLinearEquiv L B.toScheme _).trans
              (unitHomEquivTopBaseLinear L B.toScheme _).symm)
        exact Module.Finite.equiv (e0.trans (unitEndoEquivBase L B)).symm
      | succ n =>
        obtain ⟨iso, _⟩ := exists_unitTopDualEquiv_of_abelianVariety n B
        have : Module.Finite L (Cohomology ML.dual.obj (n + 1)) :=
          finite_cohomology_top_of_abelianVariety n B ML.dual.obj
        have : Module.Finite L (Module.Dual L (Cohomology ML.dual.obj (n + 1))) := inferInstance
        let e0 : (ML.dual.obj ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Cohomology ML.obj 0 :=
          (dualHomUnitEquivBaseLinear L B.toScheme ML).trans
            (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm
        exact Module.Finite.equiv ((iso ML.dual.obj).symm.trans e0)
    have hrkL : Module.finrank L (Cohomology ML.obj 0) = 0 :=
      (finrank_cohomology_congr L eM 0).symm.trans
        ((finrank_cohomology_pullback_eq_of_isPullback hpb M.obj 0).trans hdim)
    have hsubL : Subsingleton (Cohomology ML.obj 0) :=
      Module.finrank_zero_iff.mp hrkL
    have hsub_pb : Subsingleton (Cohomology ((Scheme.Modules.pullback p₁).obj M.obj) 0) :=
      (subsingleton_cohomology_congr eM 0).mpr hsubL
    have : Subsingleton (Cohomology M.obj 0) :=
      (subsingleton_cohomology_pullback_iff_of_isPullback hpb M.obj 0).mp hsub_pb
    exact ⟨hinj, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hpos : 0 < Module.finrank K (Cohomology M.obj 0) := hdim ▸ Nat.pos_of_ne_zero hd0
    have : Module.Finite K (Cohomology M.obj 0) := Module.finite_of_finrank_pos hpos
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
    rw [Module.finrank_fin_fun, hdim]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
