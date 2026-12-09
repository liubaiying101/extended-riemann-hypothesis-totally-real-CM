module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.PointSheetEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalTransport
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Pointwise Glued Linearization & `orbitCore` Automorphy Change (`GlobalEval/OrbitCoreEquiv`)

1. `trueCoverGluedHodgeLin_point_eval`: pulls `GluedLinEval.trueCoverGluedHodgeLin_sheet_comm` to
   any complex point `x : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`.
2. `automorphyFactor_one_scalar_totPos`: `automorphyFactor 1 (scalar a) τ = 1` for every totally
   positive `a : Fˣ`.
3. `orbitCore_fiberTriv_change`: for any `α₀ ∈ orbitCore U.G 𝔫 c₀` and `τ : ℍ^F`,
   `(orbitTriv₀ U o (α₀ • τ)).hom = eqToHom _ ≫ (orbitTriv₀ U o τ).hom ≫ smul (automorphyFactor 1 α₀ τ)⁻¹`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section ScalarAndOrbitCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Product of real embeddings of any `a : F` equals its `ℚ`-norm. -/
theorem prod_realEmb_eq_norm (a : F) :
    ∏ w : InfinitePlace F, realEmb w a = (Algebra.norm ℚ a : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w a : ℝ) : ℂ) = ((Algebra.norm ℚ a : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ a), Algebra.norm_eq_prod_embeddings ℚ ℂ a,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ a) (fun σ : F →ₐ[ℚ] ℂ ↦ σ a)
        (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding
      ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      _ _ fun _ ↦ rfl
  exact_mod_cast h

/-- Product of real embeddings of a totally positive element equals its `ℚ`-norm. -/
theorem prod_realEmb_eq_norm_of_totPos {a : F} (_ha : NumberField.IsTotallyPositive a) :
    ∏ w : InfinitePlace F, realEmb w a = (Algebra.norm ℚ a : ℝ) :=
  prod_realEmb_eq_norm a

/-- Weight-1 automorphy factor of any totally positive scalar matrix is `1`. -/
theorem automorphyFactor_one_scalar_totPos (a : Fˣ) (ha : NumberField.IsTotallyPositive (a : F))
    (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (Matrix.GeneralLinearGroup.scalar (Fin 2) a) τ = 1 := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) a
  have hpos (w : InfinitePlace F) : 0 < realEmb w (a : F) :=
    NumberField.isTotallyPositive_iff.mp ha w (IsTotallyReal.isReal w)
  have hdet : detNormFactor 1 s = (∏ w : InfinitePlace F, (realEmb w (a : F) : ℂ)) := by
    have hndet : Algebra.norm ℚ (s.det : F) = (Algebra.norm ℚ (a : F)) ^ 2 := by
      rw [show (s.det : F) = (a : F) ^ 2 by
        simp [s, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin], map_pow]
    have hnorm_pos : 0 < (Algebra.norm ℚ (a : F) : ℝ) := by
      rw [← prod_realEmb_eq_norm (a : F)]; exact Finset.prod_pos fun w _ ↦ hpos w
    unfold detNormFactor
    rw [hndet, Rat.cast_pow, abs_pow, abs_of_pos hnorm_pos, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hnorm_pos.le]
    norm_num
    rw [show ((Algebra.norm ℚ (a : F) : ℚ) : ℂ) = (((Algebra.norm ℚ (a : F) : ℚ) : ℝ) : ℂ) by norm_cast,
      ← prod_realEmb_eq_norm (a : F), Complex.ofReal_prod]
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w s) (τ w) = (realEmb w (a : F) : ℂ) := by
    simp [s, toGLReal, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.scalar]
  unfold automorphyFactor
  rw [hdet]
  have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w s) (τ w)) ^ (-(1 : ℤ)) =
      (∏ w : InfinitePlace F, (realEmb w (a : F) : ℂ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [hden w, zpow_neg_one]
  rw [hprod]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun w _ ↦ Complex.ofReal_ne_zero.mpr (hpos w).ne')

theorem automorphyFactor_one_posCongrScalar {𝔫 : (Ideal (𝓞 F))⁰} {s : GL (Fin 2) F}
    (hs : s ∈ posCongrScalarSubgroup 𝔫) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 s τ = 1 := by
  rcases hs with ⟨a, rfl⟩
  have ha : NumberField.IsTotallyPositive ((a : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w _
    exact (isCongrOne_iff.mp (mem_congruenceSubgroup.mp a.2)).2 ⟨w, IsTotallyReal.isReal w⟩
      (by simp [narrowRayModulus, mem_narrowModulus_infinitePart])
  exact automorphyFactor_one_scalar_totPos (a : Fˣ) ha τ

/-- Continuous `ℂ`-linear automorphism `rmMoebiusMap v γ τ` for a unit `v : (𝓞 F)ˣ`. -/
private def rmMoebiusEquivUnit (v : (𝓞 F)ˣ) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    RMComplexSpace F ≃L[ℂ] RMComplexSpace F where
  toFun := rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ τ
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (rmMoebiusMap _ γ τ).continuous
  invFun z w := (realEmb w (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℂ) *
    UpperHalfPlane.denom (toGLReal w γ) (τ w) * z w
  left_inv z := by
    ext w
    have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    have hvv : (realEmb w (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℂ) * (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) = 1 := by
      exact_mod_cast (by rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel]; simp)
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [hne]; rw [hvv, one_mul]
  right_inv z := by
    ext w
    have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    have hvv : (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) * (realEmb w (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℂ) = 1 := by
      exact_mod_cast (by rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp)
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [hne]; rw [hvv, one_mul]
  continuous_invFun := continuous_pi fun w ↦ continuous_const.mul (continuous_apply w)

/-- **Change of `orbitTriv₀` under `α₀ ∈ orbitCore U.G 𝔫 c₀`:**
`(orbitTriv₀ U o (α₀ • τ)).hom = eqToHom _ ≫ (orbitTriv₀ U o τ).hom ≫ smul (automorphyFactor 1 α₀ τ)⁻¹`. -/
theorem orbitCore_fiberTriv_change {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫)
    {α₀ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o)}
    (hα₀ : α₀ ∈ orbitCore U.G 𝔫 (orbitBaseClass 𝔫 o)) (τ : HilbertHalfSpace F) :
    let c₀ := orbitBaseClass 𝔫 o
    (orbitTriv₀ U o ((α₀ : GL (Fin 2) F) • τ)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o))
          (yOrbAbelianComplexPt_orbitCore U.G 𝔫 c₀ hα₀ τ)) ≫
        (orbitTriv₀ U o τ).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 (α₀ : GL (Fin 2) F) τ)⁻¹)) := by
  intro c₀
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ := U.G.instFin1 c₀; let _ := U.G.instFin2 c₀
  let X := U.G.X c₀; let u₀ := orbToAbelian₀ U o; let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g u₀
  obtain ⟨s, hs, γ_c, hγ_c, hEq⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hα₀ 1
  rw [orbitRep_one, one_mul, inv_one, mul_one] at hEq; rw [orbitClass_one] at hγ_c
  have ⟨hγ_gp, v, hv_det, hv_sub⟩ := hγ_c
  have hγ_plus : γ_c ∈ GL2Plus F := hγ_gp.1
  have hs_plus : s ∈ GL2Plus F := (posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs).1
  have hsmul : (α₀ : GL (Fin 2) F) • τ = γ_c • τ := by
    rw [hEq, mul_smul, posCongrScalar_smul_eq 𝔫 hs]
  have haut_eq : automorphyFactor 1 (α₀ : GL (Fin 2) F) τ = automorphyFactor 1 γ_c τ := by
    rw [hEq, automorphyFactor_one_mul hs_plus hγ_plus, automorphyFactor_one_posCongrScalar hs, one_mul]
  have hv_norm : Algebra.norm ℤ (v : 𝓞 F) = 1 := by
    have hrM : U.G.r c₀ ∣ rmPrincipalMod P (U.G.e c₀) 1 (U.G.r c₀) (U.G.i c₀) 𝔫 c₀ :=
      ⟨2 * (U.G.r c₀) ^ (U.G.i c₀) * (U.G.r c₀ * 1) * polDegree (P.t c₀) (U.G.e c₀) * Ideal.absNorm 𝔫.1, by
        dsimp only [rmPrincipalMod]; ring⟩
    exact rmPrincipalUnitCong_unit_norm_eq_one (U.G.hr3 c₀) hrM v
      (by simpa [Geometry.Compactification.natIdeal] using hv_sub)
  have hη : X.ηU (γ_c • τ) = X.ηU τ :=
    (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P (U.G.he c₀) odd_one (U.G.hr c₀)
      (U.G.hr3 c₀) (U.G.hpad c₀) (U.G.i c₀) 𝔫 (U.G.isUnit_card_base c₀) X hγ_c τ).1
  have hexp := rmPrincipalUnitCong_eqToHom_expMap P (U.G.he c₀) odd_one (U.G.hr c₀) (U.G.hr3 c₀)
    (U.G.hpad c₀) (U.G.i c₀) 𝔫 (U.G.isUnit_card_base c₀) X hγ_c hv_det hv_sub τ hη
  have hdet_v : (rmMoebiusEquivUnit v γ_c τ).toLinearMap.det = automorphyFactor 1 γ_c τ := by
    have hmat : (rmMoebiusEquivUnit v γ_c τ).toLinearMap.det =
        (∏ w : InfinitePlace F, (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ)) *
          ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ_c) (τ w))⁻¹ := by
      let b := Pi.basisFun ℂ (InfinitePlace F)
      rw [← LinearMap.det_toMatrix b]
      have hm : LinearMap.toMatrix b b (rmMoebiusEquivUnit v γ_c τ).toLinearMap =
          Matrix.diagonal (fun w : InfinitePlace F ↦
            (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) * (UpperHalfPlane.denom (toGLReal w γ_c) (τ w))⁻¹) := by
        ext i j
        simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply,
          rmMoebiusEquivUnit, rmMoebiusMap, div_eq_mul_inv, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hm, Matrix.det_diagonal, Finset.prod_mul_distrib]
    have hv_prod : ∏ w : InfinitePlace F, (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) = 1 := by
      rw [← Complex.ofReal_prod, prod_realEmb_eq_norm ((v : (𝓞 F)ˣ) : F),
        show Algebra.norm ℚ ((v : (𝓞 F)ˣ) : F) = (Algebra.norm ℤ (v : 𝓞 F) : ℚ) from
          (Algebra.coe_norm_int (v : 𝓞 F)).symm, hv_norm]; simp
    have hdet1 : detNormFactor 1 γ_c = 1 := by
      unfold detNormFactor
      rw [hv_det, map_pow, show Algebra.norm ℚ ((v : (𝓞 F)ˣ) : F) = (Algebra.norm ℤ (v : 𝓞 F) : ℚ) from
        (Algebra.coe_norm_int (v : 𝓞 F)).symm, hv_norm]; simp
    rw [hmat, hv_prod, one_mul, automorphyFactor, hdet1, one_mul]
    refine Finset.prod_congr rfl fun w _ ↦ (zpow_neg_one _).symm
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU (γ_c • τ))
  let ψ : (rmAbelianScheme X).baseChange (X.ηU τ) ⟶ (rmAbelianScheme X).baseChange (X.ηU (γ_c • τ)) :=
    (eqToIso (congrArg (rmAbelianScheme X).baseChange hη.symm)).hom
  have hEt_ψ : Etale (AbelianScheme.toOverHom ψ).left := isIso_toOverHom_of_isIso _
  let add₁ : New.AddObj ((Over.pullback (X.ηU τ)).obj X.A_U) := New.pullbackAddObj (X.ηU τ)
  let add₂ : New.AddObj ((Over.pullback (X.ηU (γ_c • τ))).obj X.A_U) := New.pullbackAddObj (X.ηU (γ_c • τ))
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := add₁
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (γ_c • τ))).toOver := add₂
  let u₁ : New.Uniformisation ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver (RMComplexSpace F) := X.u τ
  let u₂ : New.Uniformisation ((rmAbelianScheme X).baseChange (X.ηU (γ_c • τ))).toOver (RMComplexSpace F) :=
    X.u (γ_c • τ)
  have hψ_over : AbelianScheme.toOverHom ψ = eqToHom (congrArg X.fiber hη.symm) := by
    have hgen : ∀ {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂),
        AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hq)).hom =
          eqToHom (congrArg X.fiber hq) := by intro _ _ hq; subst hq; exact AbelianScheme.toOverHom_id _
    exact hgen hη.symm
  have hdet_spec := @hodgeLineEtaleIso_complex_of_unif_two F _ _
    ((rmAbelianScheme X).baseChange (X.ηU τ)) ((rmAbelianScheme X).baseChange (X.ηU (γ_c • τ)))
    add₁ add₂ g _ _ card_infinitePlace_eq_finrank u₁ u₂
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (γ_c • τ))
    ψ hEt_ψ (rmMoebiusEquivUnit v γ_c τ) (fun z ↦ by rw [hψ_over]; exact hexp z)
  rw [hdet_v] at hdet_spec
  have hpt_c : yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_c • τ) = yOrbAbelianComplexPt U.G 𝔫 c₀ τ := by
    rw [← hsmul]; exact yOrbAbelianComplexPt_orbitCore U.G 𝔫 c₀ hα₀ τ
  have hstep : eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o)) hpt_c) ≫
        (orbitTriv₀ U o τ).hom =
      (orbitTriv₀ U o (γ_c • τ)).hom ≫ ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ))) := by
    let x₁ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ; let x₂ := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_c • τ)
    let A₀ := (rmAbelianScheme X).baseChange u₀
    have := smooth_baseChange A₀ g x₁; have := smooth_baseChange A₀ g x₂
    let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ x₁ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ))
    let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ x₂ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ_c • τ)))
    have : Etale (AbelianScheme.toOverHom (eqToIso (congrArg A₀.baseChange hpt_c)).inv).left :=
      isIso_toOverHom_of_isIso _
    have : Etale (AbelianScheme.toOverHom eA₁.inv).left := isIso_toOverHom_of_isIso _
    have : Etale (AbelianScheme.toOverHom eA₂.inv).left := isIso_toOverHom_of_isIso _
    have hsq := baseChangeComp_eqToIso_sq (rmAbelianScheme X) u₀ hpt_c hη
      (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ_c • τ))
      (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)
    have hinv_sq : eA₁.inv ≫ (eqToIso (congrArg A₀.baseChange hpt_c)).inv = ψ ≫ eA₂.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      have hψ_inv : (eqToIso (congrArg (rmAbelianScheme X).baseChange hη)).hom ≫ ψ = 𝟙 _ := by
        dsimp only [ψ]; simp
      calc (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫ eA₂.hom
          = (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫
              (eA₂.hom ≫ (eqToIso (congrArg (rmAbelianScheme X).baseChange hη)).hom) ≫ ψ := by
              rw [Category.assoc, hψ_inv, Category.comp_id]
        _ = (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫
              ((eqToIso (congrArg A₀.baseChange hpt_c)).hom ≫ eA₁.hom) ≫ ψ := by rw [← hsq]
        _ = eA₁.hom ≫ ψ := by rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have : Etale (AbelianScheme.toOverHom (eA₁.inv ≫ (eqToIso (congrArg A₀.baseChange hpt_c)).inv)).left :=
      etale_toOverHom_comp _ _
    have : Etale (AbelianScheme.toOverHom (ψ ≫ eA₂.inv)).left := etale_toOverHom_comp _ _
    have hhi : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (eqToIso (congrArg A₀.baseChange hpt_c)).inv).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom =
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫ (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ).hom := by
      have h1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₁.inv
        (eqToIso (congrArg A₀.baseChange hpt_c)).inv)
      have h2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g ψ eA₂.inv)
      dsimp only [Iso.trans_hom] at h1 h2
      rw [← h1, ← h2]
      exact congrArg Iso.hom (hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g hinv_sq)
    have hdet' : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ).hom ≫
          (globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU τ)) g).hom ≫
          (hodgeLineComplexIso u₁ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) g
            card_infinitePlace_eq_finrank).symm.hom =
        (globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU (γ_c • τ))) g).hom ≫
          (hodgeLineComplexIso u₂ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (γ_c • τ)) g
            card_infinitePlace_eq_finrank).symm.hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ))) := by
      rw [← Category.assoc, hodgeIso_of_etaleIsog_comp_specIso g ψ, Category.assoc, hdet_spec]
    have hstep_raw : eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
            (globalHodgeLine (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme A₀ g)) hpt_c) ≫
          (rmPullbackTriv X u₀ x₁ τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom =
        (rmPullbackTriv X u₀ x₂ (γ_c • τ) (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ_c • τ))).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ))) := by
      dsimp only [rmPullbackTriv, Iso.trans_hom]
      rw [reassoc_of% (globalHodgeLineBaseChangeIso_eqToHom hpt_c A₀ g), reassoc_of% hhi, hdet']
      simp only [Category.assoc]
      rfl
    exact hstep_raw
  have haut_ne : automorphyFactor 1 γ_c τ ≠ 0 := by
    have h1 := automorphyFactor_one_mul (inv_mem hγ_plus) hγ_plus τ
    rw [inv_mul_cancel, automorphyFactor_one_one] at h1
    exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hstep_inv : (orbitTriv₀ U o (γ_c • τ)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o)) hpt_c) ≫
        (orbitTriv₀ U o τ).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ)⁻¹)) := by
    have hmul := congrArg (· ≫ (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ)⁻¹)) :
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))) hstep.symm
    have hcancel : (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ))) :
            𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ)⁻¹)) = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
          (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ = 𝟙 _
      rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, inv_mul_cancel₀ haut_ne, map_one,
        Scheme.Modules.globalSectionsSmul_one]
    simp only [Category.assoc, hcancel, Category.comp_id] at hmul
    exact hmul
  rw [haut_eq]
  have hgen : ∀ {τ' : HilbertHalfSpace F} (hτ : τ' = γ_c • τ)
      (hp : yOrbAbelianComplexPt U.G 𝔫 c₀ τ' = yOrbAbelianComplexPt U.G 𝔫 c₀ τ),
      (orbitTriv₀ U o τ').hom =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o)) hp) ≫
          (orbitTriv₀ U o τ).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (automorphyFactor 1 γ_c τ)⁻¹)) := by
    intro τ' hτ hp; subst hτ; exact hstep_inv
  exact hgen hsmul (yOrbAbelianComplexPt_orbitCore U.G 𝔫 c₀ hα₀ τ)

end ScalarAndOrbitCore

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
