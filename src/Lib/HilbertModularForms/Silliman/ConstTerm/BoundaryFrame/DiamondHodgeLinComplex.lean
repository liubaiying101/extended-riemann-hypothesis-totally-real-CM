module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondHodgeLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.EtaleDiamondLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondIdealReps
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoComp
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.StabilizerRigidity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases

/-!
# Complex-Analytic Compatibility of the Integral Diamond Hodge Linearization

Connects the algebraic `O_unr`-integral diamond/narrow-class Hodge linearization on `ω_{U_c}`
(`DiamondHodgeLin.lean`) with the complex-analytic diamond/slash action on `ℂ`-points
(`Analytic/HalfSpace.lean`, `Analytic/Forms.lean`, `RMEtaleDiamondComplex.lean`,
`RMEtaleDiamondDet.lean`):
1. `automorphyFactor_scalar_totPos`, `slash_scalar_totPos`, and `diamond_principal_totPos_eq_id`:
   for totally positive scalars `α`, `automorphyFactor k (diag(α, α)) z = 1` and principal
   totally-positive diamond operators `diamond 𝔫 (α)` act trivially on `ModularForms k (K1 𝔫)`.
2. `hodgeIso_of_etaleIsog_complex_of_unif`: over `Spec (.of ℂ)`, `hodgeIso_of_etaleIsog` of an
   étale endomorphism lifting to `Φ` along a uniformisation acts on `globalHodgeLine` by
   `globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)`.
3. `etaleDiamond_complex_fixedPoint_eval`: pulling back `D.toSheafLinearization.β d` to a fixed
   `ℂ`-point `x : Spec (.of ℂ) ⟶ U` acts on `hodgeLine ℂ (A.baseChange x) g` by
   `x.appTop (D.u d) * toSpecℂ ⊤ Φ.toLinearMap.det` (and its `k`-th power on `ω^{⊗ k}`).
4. `rmDiamond_complex_principal_compat`: for totally positive `α : 𝓞 F` prime to `p`, the
   normalized algebraic Hodge scalar `(Norm α)⁻¹ * det(rmIntAction α)` equals `1`, matching
   `automorphyFactor k (scalar 2 α) z = 1` for every weight `k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section AnalyticDiamondScalar

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A totally positive scalar matrix `diag(α, α) ∈ GL₂⁺(F)` has automorphy factor `1` in every
weight `k : ℤ`. -/
theorem automorphyFactor_scalar_totPos (k : ℤ) (α : Fˣ)
    (hα : NumberField.IsTotallyPositive (α : F)) (z : HilbertHalfSpace F) :
    automorphyFactor k (Matrix.GeneralLinearGroup.scalar (Fin 2) α) z = 1 := by
  rw [automorphyFactor_scalar, ite_eq_left]
  have hrat : (0 : ℝ) < (Algebra.norm ℚ (α : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm_rat]
    exact Finset.prod_pos fun w _ ↦
      NumberField.isTotallyPositive_iff.mp hα w (IsTotallyReal.isReal w)
  exact_mod_cast hrat

/-- A totally positive scalar matrix acts trivially via the weight-`k` slash operator. -/
theorem slash_scalar_totPos (k : ℤ) (α : Fˣ) (hα : NumberField.IsTotallyPositive (α : F))
    (φ : HilbertHalfSpace F → ℂ) :
    slash k (Matrix.GeneralLinearGroup.scalar (Fin 2) α) φ = φ := by
  have hpos : Matrix.GeneralLinearGroup.scalar (Fin 2) α ∈ GL2Plus F := by
    have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) α).det : F) = (α : F) ^ 2 := by
      simp [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [mem_GL2Plus_iff, hdet, NumberField.isTotallyPositive_iff]
    intro w _; simp [sq]
  ext z
  rw [slash, automorphyFactor_scalar_totPos k α hα z, one_mul]
  congr 1
  funext w
  apply UpperHalfPlane.ext
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hpos w)]
  have ha0 : (realEmb w (α : F) : ℂ) ≠ 0 := by
    exact_mod_cast (map_ne_zero (realEmb w)).mpr α.ne_zero
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.scalar, ha0]

/-- Principal totally-positive diamond operators `diamond 𝔫 𝔞` with generator `α ≡ 1 (mod 𝔫)` act
trivially on every adelic Hilbert modular form `f ∈ ModularForms k (K1 𝔫)`. -/
theorem diamond_principal_totPos_eq_id {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {α : 𝓞 F} (hα : NumberField.IsTotallyPositive (α : F)) (hα1 : α - 1 ∈ 𝔫.1)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (h𝔞 : ((𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)) :
    diamond 𝔫 𝔞 f = f := by
  have hα0 : (α : F) ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hα (Classical.arbitrary (InfinitePlace F))
      (IsTotallyReal.isReal _)
    simp [h] at this
  let α_u : Fˣ := Units.mk0 (α : F) hα0
  let x : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F α_u
  let y : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞
  have hx_id : toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
    ext1
    rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal]
    exact h𝔞.symm
  have hy_id : toFractionalIdeal y = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    toFractionalIdeal_primeToIdele 𝔫 𝔞
  have hu : y⁻¹ * x ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_id, hx_id, inv_mul_cancel]
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v
    rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hsub : (((y⁻¹ * x : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) - 1 =
          algebraMap F (v.adicCompletion F) ((α - 1 : 𝓞 F) : F) := by
        simp only [Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, y,
          primeToIdele_apply_eq_one 𝔫 𝔞 hv, inv_one, one_mul, x, unitEmbedding, α_u]
        simp [map_sub, map_one]
      have hsub_ad := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫 _).mpr
        (algebraMap_mem_completedIdeal (K := F) hα1)
      rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles] at hsub_ad
      have hv_ad := hsub_ad v
      rw [FiniteAdeleRing.mul_apply] at hv_ad
      have hcoe : ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (α - 1) : 𝔸ᶠ[𝓞 F, F]) v) =
          algebraMap F (v.adicCompletion F) ((α - 1 : 𝓞 F) : F) := by
        have h1 : (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (α - 1) : 𝔸ᶠ[𝓞 F, F]) =
            algebraMap F 𝔸ᶠ[𝓞 F, F] ((α - 1 : 𝓞 F) : F) := by
          rw [Subalgebra.coe_algebraMap]
          exact IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] (α - 1)
        exact congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) h1
      rw [hcoe] at hv_ad
      simpa only [Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.sub_apply,
        FiniteAdeleRing.one_apply, hsub] using hv_ad
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
        rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
        (mem_integralAdeles.mp (Subtype.prop _) v)
  have hK1 : scalarGL (y⁻¹ * x) ∈ K1 𝔫 := scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem
  have hpos : Matrix.GeneralLinearGroup.scalar (Fin 2) α_u ∈ GL2Plus F := by
    have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) α_u).det : F) = (α_u : F) ^ 2 := by
      simp [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [mem_GL2Plus_iff, hdet, NumberField.isTotallyPositive_iff]
    intro w _; simp [sq]
  have hdiag : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α_u) = scalarGL x := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagEmb, scalarGL, Matrix.GeneralLinearGroup.scalar, x, unitEmbedding]
  ext z g
  change f z (g * scalarGL y) = f z g
  have hmul : g * scalarGL x = (g * scalarGL y) * scalarGL (y⁻¹ * x) := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
  have h1 : f z (g * scalarGL y) = f z (g * scalarGL x) := by
    rw [hmul, mem_invariantSubmodule_iff.mp hf.1.1.2 _ hK1]
  rw [h1, scalarGL_comm, ← hdiag]
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1
    (Matrix.GeneralLinearGroup.scalar (Fin 2) α_u) hpos g) z
  rw [slash_scalar_totPos k α_u hα] at haut
  exact haut

end AnalyticDiamondScalar

section ComplexFiberCompatibility

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Over `Spec (.of ℂ)`, `hodgeIso_of_etaleIsog` of an étale endomorphism `ψ : B ⟶ B` lifting to
`Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F` along a uniformisation acts on
`globalHodgeLine (Spec (.of ℂ)) B g` by `toSpecℂ ⊤ Φ.toLinearMap.det`. -/
theorem hodgeIso_of_etaleIsog_complex_of_unif {B : AbelianScheme (Spec (.of ℂ))}
    [New.AddObj B.toOver] (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (u : New.Uniformisation B.toOver (RMComplexSpace F))
    (h0 : B.zeroSection = (u.expMap 0).left)
    (ψ : B ⟶ B) [Etale (AbelianScheme.toOverHom ψ).left]
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u.expMap z ≫ AbelianScheme.toOverHom ψ = u.expMap (Φ z)) :
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ).hom.hom =
      (globalHodgeLine (Spec (.of ℂ)) B g).obj.globalSectionsSmul
        (toSpecℂ ⊤ Φ.toLinearMap.det) := by
  let X := Spec (.of ℂ)
  let r : Γ(X, ⊤) := toSpecℂ ⊤ Φ.toLinearMap.det
  let f : globalHodgeLine X B g ⟶ globalHodgeLine X B g := (hodgeIso_of_etaleIsog X g ψ).hom
  let h : globalHodgeLine X B g ⟶ globalHodgeLine X B g :=
    ObjectProperty.homMk ((globalHodgeLine X B g).obj.globalSectionsSmul r)
  suffices hfh : f = h from congrArg (·.hom) hfh
  have hpb : (InvertibleSheaf.pullback (𝟙 X)).map f = (InvertibleSheaf.pullback (𝟙 X)).map h := by
    have := smooth_baseChange B g (𝟙 X)
    let ψ₁ : B.baseChange (𝟙 X) ⟶ B.baseChange (𝟙 X) := baseChangeMap (𝟙 X) ψ
    have : Etale (AbelianScheme.toOverHom ψ₁).left := etale_baseChangeMap (𝟙 X) ψ
    let e := abelianBaseChangeIdIso B
    have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
    have hnat : e.hom ≫ ψ = ψ₁ ≫ e.hom := by
      apply AbelianScheme.toOverHom_injective
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp]
      have he : AbelianScheme.toOverHom e.hom = (Over.pullbackId).hom.app B.toOver := by
        dsimp only [e, abelianBaseChangeIdIso]; erw [AbelianScheme.toOverHom_isoMk_hom]; rfl
      rw [he]
      exact ((Over.pullbackId).hom.naturality (AbelianScheme.toOverHom ψ)).symm
    have hEt1 : Etale (AbelianScheme.toOverHom (e.hom ≫ ψ)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hEt2 : Etale (AbelianScheme.toOverHom (ψ₁ ≫ e.hom)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hconj : (hodgeLineEtaleIso ℂ g ψ₁).hom =
        (hodgeLineEtaleIso ℂ g e.hom).inv ≫ (hodgeLineEtaleIso ℂ g ψ).hom ≫
          (hodgeLineEtaleIso ℂ g e.hom).hom := by
      have h0' : hodgeLineEtaleIso ℂ g (e.hom ≫ ψ) = hodgeLineEtaleIso ℂ g (ψ₁ ≫ e.hom) := by
        congr 1
      rw [hodgeLineEtaleIso_comp, hodgeLineEtaleIso_comp] at h0'
      have h1 := congrArg (fun k : _ ≅ _ ↦ (hodgeLineEtaleIso ℂ g e.hom).inv ≫ k.hom) h0'
      dsimp only [Iso.trans_hom] at h1
      rw [Iso.inv_hom_id_assoc] at h1
      exact h1.symm
    have hψ₁ : (hodgeLineEtaleIso ℂ g ψ₁).hom.hom =
        (hodgeLine ℂ (B.baseChange (𝟙 X)) g).obj.globalSectionsSmul r := by
      have h1 := congrArg (·.hom) hconj
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        hodgeLineEtaleIso_complex_of_unif g hg u h0 ψ Φ hΦ] at h1
      rw [Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
        ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
        ObjectProperty.FullSubcategory.id_hom, Category.id_comp] at h1
      exact h1
    apply ObjectProperty.hom_ext
    rw [hodgeIso_of_etaleIsog_pullback_spec]
    let gIso := globalHodgeLinePullbackIso X B g ℂ (𝟙 X)
    change (gIso.hom ≫ (hodgeLineEtaleIso ℂ g ψ₁).hom ≫ gIso.inv).hom = _
    simp only [ObjectProperty.FullSubcategory.comp_hom, hψ₁]
    rw [Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
      ObjectProperty.FullSubcategory.id_hom, Category.id_comp, InvertibleSheaf.pullback_map]
    simp only [h, ObjectProperty.homMk_hom, Scheme.Modules.pullback_map_globalSectionsSmul,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
    have hconj_eq : ∀ {M N : X.Modules} (heq : M = N),
        eqToHom heq ≫ N.globalSectionsSmul r ≫ eqToHom heq.symm = M.globalSectionsSmul r := by
      intro M N heq; subst heq; simp
    exact (hconj_eq (InvertibleSheaf.pullback_obj_obj (𝟙 X) (globalHodgeLine X B g))).symm
  have h1 := (InvertibleSheaf.pullbackId X).hom.naturality f
  have h2 := (InvertibleSheaf.pullbackId X).hom.naturality h
  dsimp only [Functor.id_map] at h1 h2
  rw [← cancel_epi ((InvertibleSheaf.pullbackId X).hom.app (globalHodgeLine X B g)),
    ← h1, hpb, h2]

omit [NumberField.IsTotallyReal F] in
/-- Complex fixed-point evaluation of `EtaleDiamondHodgeData.toSheafLinearization`: at any
`ℂ`-point `x : Spec (.of ℂ) ⟶ U` fixed by `(σU d⁻¹).asIso.hom` whose abelian fiber `A.baseChange x`
has uniformisation `u` lifting the induced fiber endomorphism `ψ_x` to `Φ`, the fiber Hodge
action equals multiplication by `x.appTop (D.u d) * toSpecℂ ⊤ Φ.toLinearMap.det`. -/
theorem etaleDiamond_complex_fixedPoint_eval {U : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {A : AbelianScheme U} {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (D : EtaleDiamondHodgeData σU A g) (d : G)
    (x : Spec (.of ℂ) ⟶ U) (hx : x ≫ (σU d⁻¹).asIso.hom = x)
    [New.AddObj (A.baseChange x).toOver] (hg : Fintype.card (InfinitePlace F) = g)
    (u : New.Uniformisation (A.baseChange x).toOver (RMComplexSpace F))
    (h0 : (A.baseChange x).zeroSection = (u.expMap 0).left)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : let e_x : (A.baseChange (σU d⁻¹).asIso.hom).baseChange x ≅ A.baseChange x :=
        abelianBaseChangeCompIso A (σU d⁻¹).asIso.hom x ≪≫ eqToIso (congrArg A.baseChange hx)
      let ψ_x : A.baseChange x ⟶ A.baseChange x := baseChangeMap x (D.φ d) ≫ e_x.hom
      ∀ z : RMComplexSpace F, u.expMap z ≫ AbelianScheme.toOverHom ψ_x = u.expMap (Φ z)) :
    have := smooth_baseChange A g x
    let e_x : (A.baseChange (σU d⁻¹).asIso.hom).baseChange x ≅ A.baseChange x :=
      abelianBaseChangeCompIso A (σU d⁻¹).asIso.hom x ≪≫ eqToIso (congrArg A.baseChange hx)
    let ψ_x : A.baseChange x ⟶ A.baseChange x := baseChangeMap x (D.φ d) ≫ e_x.hom
    have : Etale (AbelianScheme.toOverHom ψ_x).left := by
      have := D.etale_φ d; have := etale_baseChangeMap x (D.φ d)
      have := isIso_toOverHom_of_isIso e_x.hom
      simp only [ψ_x, AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ_x).hom.hom ≫
        (globalHodgeLine (Spec (.of ℂ)) (A.baseChange x) g).obj.globalSectionsSmul
          (x.appTop (D.u d : Γ(U, ⊤))) =
      (globalHodgeLine (Spec (.of ℂ)) (A.baseChange x) g).obj.globalSectionsSmul
        (x.appTop (D.u d : Γ(U, ⊤)) * toSpecℂ ⊤ Φ.toLinearMap.det) := by
  intro _ e_x ψ_x _
  rw [hodgeIso_of_etaleIsog_complex_of_unif g hg u h0 ψ_x Φ hΦ,
    ← Scheme.Modules.globalSectionsSmul_mul]

/-- In the RM setting (`RMDiamondIsogenyData`), for any totally positive `α : 𝓞 F` prime to `p`
and any `ℂ`-point `x : Spec (.of ℂ) ⟶ unramifiedCurve U c`, the normalized algebraic Hodge scalar
`x.appTop ((Ideal.absNorm (Ideal.span {α}))⁻¹) * toSpecℂ ⊤ (rmIntAction α).toLinearMap.det`
equals `1 = toSpecℂ ⊤ (automorphyFactor k (scalar 2 α_u) z)` for every weight `k : ℤ`. -/
theorem rmDiamond_complex_principal_compat {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (x : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    {α : 𝓞 F} (hα : NumberField.IsTotallyPositive (α : F))
    (hp : ¬ p ∣ Ideal.absNorm (Ideal.span {α}))
    (k : ℤ) (z : HilbertHalfSpace F) :
    have hα0 : (α : F) ≠ 0 := fun h ↦ by
      have := NumberField.isTotallyPositive_iff.mp hα (Classical.arbitrary (InfinitePlace F))
        (IsTotallyReal.isReal _)
      simp [h] at this
    let uα := (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α})) hp).unit⁻¹
    x.appTop (uα : Γ(unramifiedCurve U c, ⊤)) *
        toSpecℂ ⊤ (rmIntAction α).toLinearMap.det =
      toSpecℂ ⊤ (automorphyFactor k (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (α : F) hα0)) z) := by
  intro hα0 uα
  rw [automorphyFactor_scalar_totPos k (Units.mk0 (α : F) hα0) hα z, map_one,
    rmIntAction_det_eq_norm α, ← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hα]
  simp only [Int.cast_natCast, map_natCast]
  let u₀ := (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α})) hp).unit
  have hmul := congrArg (x.appTop.hom) u₀.inv_mul
  rw [map_mul, map_one, show (u₀ : Γ(unramifiedCurve U c, ⊤)) = (Ideal.absNorm (Ideal.span {α}) : ℕ)
    from IsUnit.unit_spec _, map_natCast] at hmul
  exact hmul

end ComplexFiberCompatibility

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
