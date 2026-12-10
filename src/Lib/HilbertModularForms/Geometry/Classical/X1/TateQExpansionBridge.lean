module

public import Lib.HilbertModularForms.Geometry.Classical.X1.AnalyticAlgebraicYOne
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Analytic ↔ Algebraic Isomorphism and Tate/Fricke `q`-Expansion Bridge

Proves for `N ≥ 4`:
- `evY1ComplexIso`: `Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] holoY1Subalgebra N`
- `cuspDatumGamma`: cusp datum on `X(N)` at `γ • ∞` for any `γ ∈ SL(2, ℤ)`
- `dyadicMatrix_conj_T_mem_Gamma1`: width `M'` stabilizer containment at `γ_b • ∞` for `N = 2^b M'`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Limits
  Matrix.SpecialLinearGroup ModularForm OnePoint PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane WeierstrassCurve
open scoped MatrixGroups ModularForm TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Isomorphism

variable (N : ℕ) [NeZero N]

lemma isIntegrallyClosed_yOneComplexProd (hN : 4 ≤ N) :
    IsIntegrallyClosed Γ(yOneComplexProd N, ⊤) := by
  have : IsAffine (yOneComplexProd N) := isAffine_yOneComplexProd N hN
  have : IsRegular (Spec (.of ℂ)) := isRegular_Spec (.of ℂ)
  have : Smooth (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) :=
    smooth_yOneComplexProd N hN
  have : IsRegular (yOneComplexProd N) :=
    IsRegular.of_smooth (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have : IsRegularRing Γ(yOneComplexProd N, ⊤) :=
    IsRegular.component_regular ⟨⊤, isAffineOpen_top _⟩
  exact inferInstance

private lemma mem_evY1Complex_range_tateCoords (hN : 4 ≤ N) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    tateAH N hN ∈ (evY1Complex N hN).range ∧
      tateBH N hN ∈ (evY1Complex N hN).range ∧
      tateΔInvH N hN ∈ (evY1Complex N hN).range := by
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have h1 : tateToHoloAlgHom N hN (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₁) = tateAH N hN := by
    dsimp only [tateToHoloAlgHom]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change (UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)) UniversalTate.curve.a₁ = _
    have hm := congrArg WeierstrassCurve.a₁ (UniversalTate.map_lift (isUnit_tateNormalForm_Δ_holo N hN))
    simp
  have h3 : tateToHoloAlgHom N hN (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₃) = tateBH N hN := by
    dsimp only [tateToHoloAlgHom]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change (UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)) UniversalTate.curve.a₃ = _
    have hm := congrArg WeierstrassCurve.a₃ (UniversalTate.map_lift (isUnit_tateNormalForm_Δ_holo N hN))
    simp
  have hΔ : IsUnit UniversalTate.curve.Δ := by
    rw [show UniversalTate.curve = UniversalTate.polyCurve.map
        (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring) from rfl,
      WeierstrassCurve.map_Δ (W := UniversalTate.polyCurve)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨u, hu⟩ := hΔ
  have hd : tateToHoloAlgHom N hN (1 ⊗ₜ[ℤ] tateRingEquiv ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring)) =
      tateΔInvH N hN := by
    dsimp only [tateToHoloAlgHom]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    set φ : UniversalTate.Ring →+* holoY1Subalgebra N :=
      UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN)
    have hmul : φ (u : UniversalTate.Ring) * φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hφu : φ (u : UniversalTate.Ring) =
        (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ := by
      rw [hu, ← WeierstrassCurve.map_Δ (W := UniversalTate.curve) φ, UniversalTate.map_lift]
    have hinv : φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring) *
        (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ = 1 := by
      rw [mul_comm, ← hφu]; exact hmul
    have h1' : (tateΔInvH N hN) *
        (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ = 1 := by
      apply eq_of_holoY1Eval_eq N; intro z
      rw [map_mul, map_one]
      have hz1 : holoY1Eval N z (tateΔInvH N hN) =
          (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
            (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ⁻¹ := holoEval_tateΔInv hN z
      have hz2 : (holoY1Eval N z).toRingHom
            (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ =
          (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
            (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ := by
        rw [← WeierstrassCurve.map_Δ (W := WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN))
            (holoY1Eval N z).toRingHom, WeierstrassCurve.map_tateNormalForm,
          show (holoY1Eval N z).toRingHom (tateAH N hN) = _ from holoEval_tateA hN z,
          show (holoY1Eval N z).toRingHom (tateBH N hN) = _ from holoEval_tateB hN z]
      have hnz : (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
          (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ ≠ 0 :=
        (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
          (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)).ne_zero
      change holoY1Eval N z (tateΔInvH N hN) * (holoY1Eval N z).toRingHom _ = 1
      rw [hz1, hz2, inv_mul_cancel₀ hnz]
    calc φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring)
        = φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring) * 1 := (mul_one _).symm
      _ = φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring) *
            ((WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ * tateΔInvH N hN) := by
          rw [mul_comm _ (tateΔInvH N hN), h1']
      _ = (φ ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring) *
            (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ) * tateΔInvH N hN := by
          ring
      _ = tateΔInvH N hN := by rw [hinv, one_mul]
  exact ⟨⟨tateToY1ComplexAlgHom N (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₁),
      (evY1Complex_comp N hN _).trans h1⟩,
    ⟨tateToY1ComplexAlgHom N (1 ⊗ₜ[ℤ] tateRingEquiv UniversalTate.curve.a₃),
      (evY1Complex_comp N hN _).trans h3⟩,
    ⟨tateToY1ComplexAlgHom N (1 ⊗ₜ[ℤ] tateRingEquiv ((u⁻¹ : UniversalTate.Ringˣ) : UniversalTate.Ring)),
      (evY1Complex_comp N hN _).trans hd⟩⟩

private lemma j_mem_functionFieldX1 (N : ℕ) [NeZero N] :
    Subgroup.compactifiedQuotientComap
      (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction ∈ FunctionFieldX1 N :=
  fun ⟨_, ⟨γ, _, rfl⟩⟩ ↦ unop_modularFunctionAction_compactifiedQuotientComap γ _

private lemma fricke_zero_one_mem_functionFieldX1 (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N) ∈ FunctionFieldX1 N := by
  rw [← adjoin_j_fricke_zero_one_eq_functionFieldX1 N hN]
  exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)

private lemma j_and_fricke_mem_subalgebra {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (S : Subalgebra ℂ (FunctionFieldX1 N))
    (ha : (tateAH N hN : FunctionFieldX1 N) ∈ S)
    (hb : (tateBH N hN : FunctionFieldX1 N) ∈ S)
    (hd : (tateΔInvH N hN : FunctionFieldX1 N) ∈ S) :
    (⟨Subgroup.compactifiedQuotientComap
        (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction, j_mem_functionFieldX1 N⟩ : FunctionFieldX1 N) ∈ S ∧
      (⟨frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N),
        fricke_zero_one_mem_functionFieldX1 N (by omega)⟩ : FunctionFieldX1 N) ∈ S := by
  let W₀ : WeierstrassCurve S :=
    WeierstrassCurve.tateNormalForm ⟨_, ha⟩ ⟨_, hb⟩
  let valHom : S →+* MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (FunctionFieldX1 N).val.toRingHom.comp S.val.toRingHom
  have hb₂ : valHom W₀.b₂ = (WeierstrassCurve.tateNormalForm (tateAMero hN) (tateBMero hN)).b₂ := by
    rw [← WeierstrassCurve.map_b₂ (W := W₀) valHom, WeierstrassCurve.map_tateNormalForm]; rfl
  have hc₄ : valHom W₀.c₄ = (WeierstrassCurve.tateNormalForm (tateAMero hN) (tateBMero hN)).c₄ := by
    rw [← WeierstrassCurve.map_c₄ (W := W₀) valHom, WeierstrassCurve.map_tateNormalForm]; rfl
  have hc₆ : valHom W₀.c₆ = (WeierstrassCurve.tateNormalForm (tateAMero hN) (tateBMero hN)).c₆ := by
    rw [← WeierstrassCurve.map_c₆ (W := W₀) valHom, WeierstrassCurve.map_tateNormalForm]; rfl
  let elJ : S := W₀.c₄ ^ 3 * ⟨_, hd⟩
  let elF : S := algebraMap ℂ S (-(12 * (N : ℂ) ^ 2)⁻¹) * W₀.b₂ * W₀.c₄ * W₀.c₆ * ⟨_, hd⟩
  have hJ : (⟨_, j_mem_functionFieldX1 N⟩ : FunctionFieldX1 N) = elJ.1 := Subtype.ext <| by
    change _ = valHom elJ
    dsimp only [elJ]
    rw [map_mul, map_pow, hc₄, jMeromorphicFunction_eq_poly hN]; rfl
  have hF : (⟨_, fricke_zero_one_mem_functionFieldX1 N (by omega)⟩ : FunctionFieldX1 N) = elF.1 :=
    Subtype.ext <| by
      change _ = valHom elF
      have hconst : valHom (algebraMap ℂ S (-(12 * (N : ℂ) ^ 2)⁻¹)) =
          algebraMap ℂ _ (-(12 * (N : ℂ) ^ 2)⁻¹) := rfl
      dsimp only [elF]
      rw [map_mul, map_mul, map_mul, map_mul, hconst, hb₂, hc₄, hc₆,
        frickeMeromorphicFunction_zero_one_eq_poly hN]; rfl
  exact ⟨hJ ▸ elJ.2, hF ▸ elF.2⟩

theorem evY1Complex_surjective (hN : 4 ≤ N) : Function.Surjective (evY1Complex N hN) := by
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have : IsDomain Γ(yOneComplexProd N, ⊤) := isDomain_yOneComplexProd N hN
  have : IsIntegrallyClosed Γ(yOneComplexProd N, ⊤) := isIntegrallyClosed_yOneComplexProd N hN
  let ι : Γ(yOneComplexProd N, ⊤) →ₐ[ℂ] FunctionFieldX1 N :=
    (holoY1Subalgebra N).val.comp (evY1Complex N hN)
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp (evY1Complex_injective N hN)
  let R₀ : Subalgebra ℂ (FunctionFieldX1 N) := ι.range
  obtain ⟨ha, hb, hd⟩ := mem_evY1Complex_range_tateCoords N hN
  have haR : (tateAH N hN : FunctionFieldX1 N) ∈ R₀ := by
    obtain ⟨x, hx⟩ := ha; exact ⟨x, congrArg Subtype.val hx⟩
  have hbR : (tateBH N hN : FunctionFieldX1 N) ∈ R₀ := by
    obtain ⟨x, hx⟩ := hb; exact ⟨x, congrArg Subtype.val hx⟩
  have hdR : (tateΔInvH N hN : FunctionFieldX1 N) ∈ R₀ := by
    obtain ⟨x, hx⟩ := hd; exact ⟨x, congrArg Subtype.val hx⟩
  set J : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    Subgroup.compactifiedQuotientComap
      (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction
  set f₀₁ : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)
  have hJX1 : J ∈ FunctionFieldX1 N := j_mem_functionFieldX1 N
  have hfX1 : f₀₁ ∈ FunctionFieldX1 N := fricke_zero_one_mem_functionFieldX1 N (by omega)
  obtain ⟨hJR₀, hfR₀⟩ := j_and_fricke_mem_subalgebra hN R₀ haR hbR hdR
  let fracR₀ : Subfield (FunctionFieldX1 N) :=
    { carrier := {x | ∃ a ∈ R₀, ∃ b ∈ R₀, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, R₀.mul_mem ha₁ ha₂, b₁ * b₂, R₀.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by ring⟩
      one_mem' := ⟨1, R₀.one_mem, 1, R₀.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * b₂ + a₂ * b₁, R₀.add_mem (R₀.mul_mem ha₁ hb₂) (R₀.mul_mem ha₂ hb₁),
          b₁ * b₂, R₀.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, by field_simp⟩
      zero_mem' := ⟨0, R₀.zero_mem, 1, R₀.one_mem, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        exact ⟨-a, R₀.neg_mem ha, b, hb, hb0, by ring⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, R₀.zero_mem, 1, R₀.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hsub_frac : ∀ x : FunctionFieldX1 N, x ∈ fracR₀ := by
    intro x
    have hxM : (x : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
        IntermediateField.adjoin ℂ ({J, f₀₁} : Set _) := by
      rw [adjoin_j_fricke_zero_one_eq_functionFieldX1 N (by omega)]; exact x.2
    let L : IntermediateField ℂ (MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
      IntermediateField.map (FunctionFieldX1 N).val
        { fracR₀ with
          algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ _ c, R₀.algebraMap_mem c, 1, R₀.one_mem,
            one_ne_zero, by simp⟩ }
    have hL : IntermediateField.adjoin ℂ ({J, f₀₁} : Set _) ≤ L := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y (rfl | rfl)
      · exact ⟨⟨J, hJX1⟩, ⟨⟨J, hJX1⟩, hJR₀, 1, R₀.one_mem, one_ne_zero, by simp⟩, rfl⟩
      · exact ⟨⟨f₀₁, hfX1⟩, ⟨⟨f₀₁, hfX1⟩, hfR₀, 1, R₀.one_mem, one_ne_zero, by simp⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hL hxM
    have : y = x := Subtype.ext hyx
    subst this; exact hy
  intro F
  obtain ⟨fa, ⟨a, rfl⟩, fb, ⟨b, rfl⟩, _, hFab⟩ := hsub_frac F.1
  have hint_J : IsIntegral (jPolynomialSubalgebra N) (F.1 : MeromorphicFunction _) :=
    isIntegral_jPolynomialSubalgebra_iff_mem_holomorphicSubalgebra.mpr F.2
  have hJ_mem : ∀ g : jPolynomialSubalgebra N,
      ∃ r : Γ(yOneComplexProd N, ⊤), ((ι r : FunctionFieldX1 N) : MeromorphicFunction _) = g.1 := by
    intro ⟨g, hg⟩
    change g ∈ Algebra.adjoin ℂ {J} at hg
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun c ↦ ⟨algebraMap ℂ _ c, ?_⟩)
      (fun _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by simp [hr₁, hr₂]⟩)
      (fun _ _ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ * r₂, by simp [hr₁, hr₂]⟩) hg
    · simp only [Set.mem_singleton_iff] at hy; subst hy
      obtain ⟨r, hr⟩ := hJR₀
      exact ⟨r, congrArg Subtype.val hr⟩
    · simp [AlgHom.commutes]
  let jToR : jPolynomialSubalgebra N →+* Γ(yOneComplexProd N, ⊤) :=
    { toFun := fun g ↦ (hJ_mem g).choose
      map_one' := hι_inj (Subtype.ext (by rw [(hJ_mem 1).choose_spec, map_one]; rfl))
      map_mul' := fun x y ↦ hι_inj (Subtype.ext (by
        rw [(hJ_mem (x * y)).choose_spec, map_mul]
        simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, (hJ_mem _).choose_spec]))
      map_zero' := hι_inj (Subtype.ext (by rw [(hJ_mem 0).choose_spec, map_zero]; rfl))
      map_add' := fun x y ↦ hι_inj (Subtype.ext (by
        rw [(hJ_mem (x + y)).choose_spec, map_add]
        simp only [Subalgebra.coe_add, IntermediateField.coe_add, (hJ_mem _).choose_spec])) }
  obtain ⟨p, hp_monic, hp_eval⟩ := hint_J
  let x : FractionRing Γ(yOneComplexProd N, ⊤) := algebraMap _ _ a / algebraMap _ _ b
  let fracLift : FractionRing Γ(yOneComplexProd N, ⊤) →+* FunctionFieldX1 N :=
    IsFractionRing.lift hι_inj
  have hx_map : fracLift x = F.1 := by
    simp only [x, fracLift, map_div₀, IsFractionRing.lift_algebraMap, hFab]
  have hp_x : Polynomial.aeval x (p.map jToR) = 0 := by
    apply fracLift.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hx_map]
    apply Subtype.ext
    change (FunctionFieldX1 N).val.toRingHom
        (Polynomial.eval₂ (fracLift.comp ((algebraMap Γ(yOneComplexProd N, ⊤)
          (FractionRing Γ(yOneComplexProd N, ⊤))).comp jToR)) F.1 p) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : ((FunctionFieldX1 N).val.toRingHom.comp
        (fracLift.comp ((algebraMap Γ(yOneComplexProd N, ⊤)
          (FractionRing Γ(yOneComplexProd N, ⊤))).comp jToR))) =
        algebraMap (jPolynomialSubalgebra N) _ := by
      refine RingHom.ext fun g ↦ ?_
      simp only [RingHom.coe_comp, Function.comp_apply, fracLift,
        IsFractionRing.lift_algebraMap]
      exact (hJ_mem g).choose_spec
    rw [hcomp]
    change Polynomial.aeval (F.1.1 : MeromorphicFunction _) p = 0
    exact hp_eval
  have hint_x : IsIntegral Γ(yOneComplexProd N, ⊤) x :=
    ⟨p.map jToR, hp_monic.map jToR, hp_x⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_x
  refine ⟨r, Subtype.ext ?_⟩
  rw [← hx_map, ← hr]
  simp [fracLift, ι]

/-- Analytic ↔ algebraic `ℂ`-algebra isomorphism `Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] holoY1Subalgebra N`. -/
def evY1ComplexIso (hN : 4 ≤ N) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] holoY1Subalgebra N :=
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  AlgEquiv.ofBijective (evY1Complex N hN) ⟨evY1Complex_injective N hN, evY1Complex_surjective N hN⟩

/-- Induced `ℂ`-algebra isomorphism on function fields `FractionRing Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] FunctionFieldX1 N`. -/
def fracY1ComplexIso (hN : 4 ≤ N) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    FractionRing Γ(yOneComplexProd N, ⊤) ≃ₐ[ℂ] FunctionFieldX1 N :=
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have : IsDomain Γ(yOneComplexProd N, ⊤) := isDomain_yOneComplexProd N hN
  let ι : Γ(yOneComplexProd N, ⊤) →ₐ[ℂ] FunctionFieldX1 N :=
    (holoY1Subalgebra N).val.comp (evY1Complex N hN)
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp (evY1Complex_injective N hN)
  let φ : FractionRing Γ(yOneComplexProd N, ⊤) →ₐ[ℂ] FunctionFieldX1 N :=
    { toRingHom := IsFractionRing.lift hι_inj
      commutes' := fun c ↦ by
        change IsFractionRing.lift hι_inj
          (algebraMap Γ(yOneComplexProd N, ⊤) (FractionRing Γ(yOneComplexProd N, ⊤))
            (algebraMap ℂ Γ(yOneComplexProd N, ⊤) c)) = algebraMap ℂ (FunctionFieldX1 N) c
        rw [IsFractionRing.lift_algebraMap]; exact ι.commutes c }
  have hsurj : Function.Surjective φ := by
    obtain ⟨ha, hb, hd⟩ := mem_evY1Complex_range_tateCoords N hN
    have haφ : (tateAH N hN : FunctionFieldX1 N) ∈ φ.fieldRange.toSubalgebra := by
      obtain ⟨r, hr⟩ := ha
      exact ⟨algebraMap _ _ r, by
        simp only [φ, IsFractionRing.lift_algebraMap]
        exact congrArg Subtype.val hr⟩
    have hbφ : (tateBH N hN : FunctionFieldX1 N) ∈ φ.fieldRange.toSubalgebra := by
      obtain ⟨r, hr⟩ := hb
      exact ⟨algebraMap _ _ r, by
        simp only [φ, IsFractionRing.lift_algebraMap]
        exact congrArg Subtype.val hr⟩
    have hdφ : (tateΔInvH N hN : FunctionFieldX1 N) ∈ φ.fieldRange.toSubalgebra := by
      obtain ⟨r, hr⟩ := hd
      exact ⟨algebraMap _ _ r, by
        simp only [φ, IsFractionRing.lift_algebraMap]
        exact congrArg Subtype.val hr⟩
    obtain ⟨hJφ, hfφ⟩ := j_and_fricke_mem_subalgebra hN φ.fieldRange.toSubalgebra haφ hbφ hdφ
    let Kφ : IntermediateField ℂ (MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
      IntermediateField.map (FunctionFieldX1 N).val φ.fieldRange
    set J := Subgroup.compactifiedQuotientComap
      (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction
    set f₀₁ := frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)
    have hL : IntermediateField.adjoin ℂ ({J, f₀₁} : Set _) ≤ Kφ := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro y (rfl | rfl)
      · exact ⟨⟨_, j_mem_functionFieldX1 N⟩, hJφ, rfl⟩
      · exact ⟨⟨_, fricke_zero_one_mem_functionFieldX1 N (by omega)⟩, hfφ, rfl⟩
    intro x
    have hxM : (x : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈ Kφ := by
      apply hL
      rw [adjoin_j_fricke_zero_one_eq_functionFieldX1 N (by omega)]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hxM
    have : y = x := Subtype.ext hyx
    subst this; exact hy
  AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩

end Isomorphism

end Lib.HilbertModularForms.Geometry.Classical.X1
