module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.RingTheory.FittingIdeal.KaehlerDifferential
import TauCeti.RingTheory.Smooth.Regular

/-! # Smooth-Locus Criteria via Fitting Ideals of Differentials (BLR §2.2, §3.3) -/
@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence

section DiffFittingIdeal
variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- The `d`-th **differential Fitting ideal sheaf** `Fitt_d(Ω_{X/R})`. -/
def diffFittingIdeal (d : ℕ) : X.IdealSheafData :=
  (X.relativeDifferentials R).fittingIdeal
    (fun U ↦ TauCeti.AlgebraicGeometry.finite_relativeDifferentials_sections R X U) d

variable {R X}

/-- Over an affine open `U`, `diffFittingIdeal R X d` equals `Fitt_d(Ω[Γ(X, U)⁄R])`. -/
theorem diffFittingIdeal_ideal_eq_fittingIdeal_kaehler (d : ℕ) (U : X.affineOpens) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    haveI : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄R] :=
      haveI := TauCeti.AlgebraicGeometry.finite_relativeDifferentials_sections R X U
      Module.Finite.equiv (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).symm
    (diffFittingIdeal R X d).ideal U = TauCeti.fittingIdeal Γ(X, U) Ω[Γ(X, U)⁄R] d := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  have := finite_relativeDifferentials_sections R X U
  have : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄R] := .equiv (relativeDifferentialsSectionsEquiv R X U).symm
  rw [diffFittingIdeal, Scheme.Modules.fittingIdeal_ideal]; exact fittingIdeal_congr (relativeDifferentialsSectionsEquiv R X U).symm d

/-- Pullback of `diffFittingIdeal` along an open immersion over `Spec R`. -/
theorem comap_diffFittingIdeal_of_isOpenImmersion {U : Scheme.{u}} [U.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (U ↘ Spec (.of R))] (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] (d : ℕ) :
    (diffFittingIdeal R X d).comap j = diffFittingIdeal R U d := by
  have : (X.relativeDifferentials R).IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} _
  rw [diffFittingIdeal, ← Scheme.Modules.fittingIdeal_pullback j (X.relativeDifferentials R) d]
  exact Scheme.Modules.fittingIdeal_congr _ (asIso (cotangentMap R j)) d

/-- If `X` is smooth of relative dimension `d` over `Spec R`, then `diffFittingIdeal R X d = ⊤`. -/
theorem diffFittingIdeal_eq_top_of_smoothOfRelativeDimension (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] : diffFittingIdeal R X d = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, eq_bot_iff]; intro x hx
  obtain ⟨W, hxW, hW⟩ := exists_isStandardSmoothOfRelativeDimension R d (X := X) x
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
  have hA : Algebra.IsStandardSmoothOfRelativeDimension d R Γ(X, W) := hW.toAlgebra; have := hA.isStandardSmooth
  have htop : (diffFittingIdeal R X d).ideal W = ⊤ := by
    rw [diffFittingIdeal_ideal_eq_fittingIdeal_kaehler]
    rcases subsingleton_or_nontrivial Γ(X, W) with _ | _
    · exact Subsingleton.elim _ _
    · exact fittingIdeal_eq_top_iff_finrank_le.mpr (by rw [Module.finrank, hA.rank_kaehlerDifferential, Cardinal.toNat_natCast])
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxW, htop, Scheme.mem_zeroLocus_iff] at hx; exact hx 1 trivial (by simpa using hxW)

/-- On `smoothLocusOfDim R X d`, the `d`-th differential Fitting ideal sheaf has empty support. -/
theorem not_mem_support_diffFittingIdeal_of_mem_smoothLocusOfDim {d : ℕ} {x : X}
    (hx : x ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d) :
    x ∉ (diffFittingIdeal R X d).support := fun h ↦ by
  have hz : (⟨x, hx⟩ : (smoothLocusOfDim R X d).toScheme) ∈ ((diffFittingIdeal R X d).comap (smoothLocusOfDim R X d).ι).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact h
  rwa [comap_diffFittingIdeal_of_isOpenImmersion, diffFittingIdeal_eq_top_of_smoothOfRelativeDimension, Scheme.IdealSheafData.support_top] at hz

/-- The smooth locus of dimension `d` is disjoint from the support of `diffFittingIdeal R X d`. -/
theorem disjoint_smoothLocusOfDim_support_diffFittingIdeal (d : ℕ) :
    Disjoint (TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d : Set X)
      ((diffFittingIdeal R X d).support : Set X) :=
  Set.disjoint_left.mpr fun _ hx ↦ not_mem_support_diffFittingIdeal_of_mem_smoothLocusOfDim hx
end DiffFittingIdeal

section UniformBound
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Some power `π ^ c` lies in `(diffFittingIdeal R X d).ideal U` for every affine open `U`. -/
theorem exists_pow_mem_diffFittingIdeal_of_smoothOfRelativeDimension_genericFiber
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (d : ℕ) [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom]
    {π : R} (hπ : Irreducible π) :
    ∃ c : ℕ, ∀ U : X.affineOpens,
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom (π ^ c) ∈
        (diffFittingIdeal R X d).ideal U := by
  set X_K := (genericFiber R K (X ↘ Spec (.of R))).left; set g := genericFiberι R K (X ↘ Spec (.of R))
  let : X_K.Over (Spec (.of K)) := ⟨(genericFiber R K (X ↘ Spec (.of R))).hom⟩
  have : SmoothOfRelativeDimension d (X_K ↘ Spec (.of K)) := ‹_›; have := SmoothOfRelativeDimension.smooth d (X_K ↘ Spec (.of K))
  have hcomap : (diffFittingIdeal R X d).comap g = ⊤ := by
    have : (X.relativeDifferentials R).IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} _
    rw [diffFittingIdeal, ← Scheme.Modules.fittingIdeal_pullback g (X.relativeDifferentials R) d,
      Scheme.Modules.fittingIdeal_congr _ (relativeDifferentialsBaseChangeIso (S := K) (isPullback_genericFiber R K _)) d]
    exact diffFittingIdeal_eq_top_of_smoothOfRelativeDimension d
  have hrad (U : X.affineOpens) : ∃ c, ((X.baseRingToStructurePresheaf R).app (op U.val)).hom π ^ c ∈
      (diffFittingIdeal R X d).ideal U := by
    suffices ((X.baseRingToStructurePresheaf R).app (op U.val)).hom π ∈ ((diffFittingIdeal R X d).ideal U).radical from this
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro p ⟨hle, hp⟩
    let φ : R →+* Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom; let y : Spec Γ(X, U) := ⟨p, hp⟩
    have hne : p.comap φ ≠ ⊥ := fun hbot ↦ by
      have hxs : U.property.fromSpec y ∈ (diffFittingIdeal R X d).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U.property.range_fromSpec.subset ⟨y, rfl⟩)]
        exact (U.property.fromSpec_image_zeroLocus _).subset ⟨y, fun _ ha ↦ hle ha, rfl⟩ |>.1
      obtain ⟨z, hz⟩ : U.property.fromSpec y ∈ Set.range g := by
        rw [range_genericFiberι, genericPoint_eq_bot_of_affine]; apply PrimeSpectrum.ext
        change ((U.property.fromSpec ≫ (X ↘ Spec (.of R))) y).asIdeal = ⊥
        rw [(X ↘ Spec (.of R)).fromSpec_toSpec U.property, Scheme.Hom.algebraMap_sections,
          CommRingCat.ofHom_hom, ← Scheme.baseRingToStructurePresheaf_app_eq_appLE]; exact hbot
      have hzs : z ∈ ((diffFittingIdeal R X d).comap g).support := by
        rw [Scheme.IdealSheafData.support_comap]; change g z ∈ (diffFittingIdeal R X d).support; rwa [hz]
      rwa [hcomap, Scheme.IdealSheafData.support_top] at hzs
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n, _, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr0 hπ
    exact (hp.comap φ).mem_of_pow_mem n (hu ▸ Ideal.mul_mem_right _ _ hr)
  choose cU hcU using hrad; have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.val : Set X))
    (fun U ↦ U.val.isOpen) (by rw [← TopologicalSpace.Opens.coe_iSup, iSup_affineOpens_eq_top]; rfl)
  let J : X.IdealSheafData :=
    { ideal V := Ideal.span {((X.baseRingToStructurePresheaf R).app (op V.val)).hom (π ^ s.sup cU)}
      map_ideal_basicOpen V f := by
        rw [Ideal.map_span, Set.image_singleton]; congr 2
        exact ((X.baseRingToStructurePresheaf R).naturality_apply (homOfLE (X.basicOpen_le f)).op _).symm }
  have hle : J ≤ diffFittingIdeal R X d := Scheme.IdealSheafData.le_of_iSup_eq_top (fun V : s ↦ V.val)
    (by rw [eq_top_iff]; intro x _; obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x)); exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hVs⟩, hxV⟩)
    fun V ↦ by rw [Ideal.span_singleton_le_iff_mem, map_pow, ← Nat.add_sub_of_le (Finset.le_sup V.property), pow_add]; exact Ideal.mul_mem_right _ _ (hcU V.val)
  exact ⟨s.sup cU, fun U ↦ (Ideal.span_singleton_le_iff_mem _).mp (hle U)⟩
end UniformBound

section JacobianCriterion
open Algebra IsLocalization
open scoped TensorProduct
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma exists_coord_det_notMem_of_not_minorsIdeal_le
    {A F ι : Type*} [CommRing A] [AddCommGroup F] [Module A F] [Fintype ι]
    (b : Module.Basis ι A F) (N : Submodule A F) (I : Ideal A) (p : ℕ) (h : ¬ N.minorsIdeal p ≤ I) :
    ∃ (σ : Fin p → ι) (v : Fin p → F), Function.Injective σ ∧ (∀ i, v i ∈ N) ∧
      (Matrix.of fun i j ↦ b.coord (σ j) (v i)).det ∉ I := by
  by_contra! hall; refine h (Submodule.minorsIdeal_le_iff.mpr fun f v hv ↦ ?_)
  have hmem (j : Fin p) : f j ∈ Submodule.span A (Set.range b.coord) := by
    rw [show f j = ∑ k : ι, f j (b k) • b.coord k from b.ext fun k ↦ by simp]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← Matrix.det_transpose]; refine det_mem_of_mem_span (fun i ↦ LinearMap.applyₗ (R := A) (v i)) hmem fun w hw ↦ ?_
  choose σ hσ using hw
  rw [show (Matrix.of fun j i ↦ (LinearMap.applyₗ (R := A) (v i)) (w j)) =
    (Matrix.of fun i j ↦ b.coord (σ j) (v i)).transpose by ext j i; simp [← hσ], Matrix.det_transpose]
  by_cases hσ' : Function.Injective σ
  · exact hall σ v hσ' hv
  · obtain ⟨_, _, hjeq, hjne⟩ := Function.not_injective_iff.mp hσ'; rw [Matrix.det_zero_of_column_eq hjne (by intro i; simp [hjeq])]; exact I.zero_mem

private lemma ringKrullDim_eq_finrank_kaehler_of_section
    {S : Type u} [CommRing S] [Algebra R S] [IsRegularLocalRing S] [FormallySmooth R S]
    [Module.Finite S Ω[S⁄R]] (s : S →ₐ[R] FractionRing R) (hs : Function.Surjective s) :
    ringKrullDim S = (Module.finrank S Ω[S⁄R] : ℕ) := by
  have : Module.Free S Ω[S⁄R] := Module.free_of_flat_of_isLocalRing
  let eK : ResidueField S ≃ₐ[R] FractionRing R :=
    (Ideal.quotientEquivAlgOfEq R (ker_eq_maximalIdeal s.toRingHom hs).symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs)
  have : FormallySmooth R (ResidueField S) := .of_equiv eK.symm; have : FormallyUnramified R (ResidueField S) := .of_equiv eK.symm
  have hsurj : Function.Surjective (algebraMap S (ResidueField S)) := residue_surjective
  have hker' : maximalIdeal S = RingHom.ker (algebraMap S (ResidueField S)) := by rw [ResidueField.algebraMap_eq, ker_residue]
  let f : CotangentSpace S →ₗ[ResidueField S] ResidueField S ⊗[S] Ω[S⁄R] :=
    ((KaehlerDifferential.kerCotangentToTensor R S (ResidueField S)).comp
      (Ideal.Cotangent.equivOfEq _ _ hker').toLinearMap).extendScalarsOfSurjective hsurj
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance, (LinearEquiv.ofBijective f
    ⟨((FormallySmooth.kerCotangentToTensor_injective_iff hsurj).mpr inferInstance).comp (Ideal.Cotangent.equivOfEq _ _ hker').injective,
      fun y ↦ let ⟨z, hz⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R S (ResidueField S) hsurj y).mp (Subsingleton.elim _ _)
        ⟨(Ideal.Cotangent.equivOfEq _ _ hker').symm z, by
          change KaehlerDifferential.kerCotangentToTensor R S (ResidueField S) _ = _
          rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hz]⟩⟩).finrank_eq, Module.finrank_baseChange]

/-- **Affine Jacobian smoothness criterion along a section**. -/
theorem isSmoothAt_of_fittingIdeal_not_le_of_section
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    (a : A →ₐ[R] R) (d : ℕ)
    (hgen :
      letI pK : Ideal A := RingHom.ker ((algebraMap R (FractionRing R)).comp a.toRingHom)
      haveI : pK.IsPrime := RingHom.ker_isPrime _
      Algebra.IsSmoothAt R pK ∧
        Module.finrank (Localization.AtPrime pK) Ω[Localization.AtPrime pK⁄R] = d)
    (hfit : ¬ TauCeti.fittingIdeal A Ω[A⁄R] d ≤
      RingHom.ker ((IsLocalRing.residue R).comp a.toRingHom)) :
    letI q : Ideal A := RingHom.ker ((IsLocalRing.residue R).comp a.toRingHom)
    haveI : q.IsPrime := RingHom.ker_isPrime _
    Algebra.IsSmoothAt R q := by
  let q : Ideal A := RingHom.ker ((residue R).comp a.toRingHom); let pK : Ideal A := RingHom.ker ((algebraMap R (FractionRing R)).comp a.toRingHom)
  have : q.IsPrime := RingHom.ker_isPrime _; have : pK.IsPrime := RingHom.ker_isPrime _
  have hpKq : pK ≤ q := fun x hx ↦ by
    have : a x = 0 := (IsFractionRing.injective R (FractionRing R)) (by simpa [pK] using hx); simp [q, this]
  obtain ⟨hsm_pK, hfin_pK⟩ := hgen
  have : IsSmoothAt R pK := hsm_pK; have : Nontrivial A := a.toRingHom.domain_nontrivial
  have hfin_pK' : Module.finrank (Localization.AtPrime pK) Ω[Localization.AtPrime pK⁄R] = d := hfin_pK
  have : Module.Finite (Localization.AtPrime pK) Ω[Localization.AtPrime pK⁄R] :=
    .equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.AtPrime pK))
  have : Module.Free (Localization.AtPrime pK) Ω[Localization.AtPrime pK⁄R] := Module.free_of_flat_of_isLocalRing
  let P := Presentation.ofFinitePresentation R A; let n := Presentation.ofFinitePresentationVars R A
  have hdn : d ≤ n := not_lt.mp fun hlt ↦ bot_ne_top <| (fittingIdeal_eq_bot_of_lt_finrank (hfin_pK'.symm ▸ hlt)).symm.trans <| by
    rw [(KaehlerDifferential.isBaseChange_of_formallyEtale R A (Localization.AtPrime pK)).fittingIdeal_eq_map,
      P.toGenerators.fittingIdeal_kaehlerDifferential_eq_top (by simp [n]), Ideal.map_top]
  obtain ⟨σ, v, hσ, hv, hdet⟩ := exists_coord_det_notMem_of_not_minorsIdeal_le P.cotangentSpaceBasis _ q (n - d) (by
    have : Module.Finite A P.toExtension.CotangentSpace := .of_basis P.cotangentSpaceBasis
    rwa [← show Module.finrank A P.toExtension.CotangentSpace = n by rw [Module.finrank_eq_card_basis P.cotangentSpaceBasis, Fintype.card_fin],
      ← fittingIdeal_eq_minorsIdeal_ker P.toExtension.toKaehler_surjective d])
  choose f hf hfv using fun i ↦ show ∃ f, ∃ hf : f ∈ P.ker, P.toExtension.cotangentComplex (.mk ⟨f, hf⟩) = v i by
    obtain ⟨c, hc⟩ := (LinearMap.exact_iff.mp P.toExtension.exact_cotangentComplex_toKaehler) ▸ hv i
    obtain ⟨⟨f, hf⟩, rfl⟩ := Extension.Cotangent.mk_surjective c; exact ⟨f, hf, hc⟩
  let J : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range f); let Q := MvPolynomial (Fin n) R ⧸ J
  let P₀ : PreSubmersivePresentation R Q (Fin n) (Fin (n - d)) := PreSubmersivePresentation.naive σ hσ
  let πQA : Q →ₐ[R] A := Ideal.Quotient.liftₐ J (MvPolynomial.aeval P.val) fun x hx ↦
    (P.ker_eq_ker_aeval_val ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr hf)) hx
  have hπQA_surj : Function.Surjective πQA := fun x ↦ ⟨Ideal.Quotient.mk J (P.σ x), P.aeval_val_σ x⟩
  let δ : Q := P₀.jacobian
  have hπδ : πQA δ ∉ q := by
    rwa [show πQA δ = (Matrix.of fun i j ↦ P.cotangentSpaceBasis.coord (σ j) (v i)).det by
      rw [show δ = algebraMap _ Q P₀.jacobiMatrix.det from P₀.jacobian_eq_jacobiMatrix_det]
      change MvPolynomial.aeval P.val P₀.jacobiMatrix.det = _; rw [AlgHom.map_det, ← Matrix.det_transpose]; congr 1; ext i j
      rw [Matrix.transpose_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, PreSubmersivePresentation.jacobiMatrix_naive,
        Matrix.of_apply, ← hfv i, Extension.cotangentComplex_mk, Module.Basis.coord_apply, P.cotangentSpaceBasis_repr_one_tmul]]
  let B := Localization.Away δ
  let PB : SubmersivePresentation R B (Unit ⊕ Fin n) (Unit ⊕ Fin (n - d)) :=
    { toPreSubmersivePresentation := (PreSubmersivePresentation.localizationAway B δ).comp P₀
      jacobian_isUnit := by rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def, IsUnit.mul_iff]; exact ⟨Away.algebraMap_isUnit δ, Away.algebraMap_isUnit δ⟩ }
  have hB_std_d : IsStandardSmoothOfRelativeDimension d R B := PB.isStandardSmoothOfRelativeDimension (by
    rw [show PB.dimension = _ from PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension .., Presentation.dimension, Presentation.dimension]; simp [Nat.sub_sub_self hdn])
  have : IsStandardSmooth R B := hB_std_d.isStandardSmooth; have : IsRegularRing B := IsRegularRing.of_smooth (R := R)
  let ψ : B →ₐ[R] Localization.AtPrime q := liftAlgHom (M := Submonoid.powers δ) (f := (IsScalarTower.toAlgHom R A _).comp πQA) (by
    rintro ⟨_, k, rfl⟩; rw [map_pow]; exact (map_units _ (⟨πQA δ, hπδ⟩ : q.primeCompl)).pow k)
  have hψ_eq (w : Q) : ψ (algebraMap Q B w) = algebraMap A _ (πQA w) := lift_eq (M := Submonoid.powers δ) _ w
  let qB : Ideal B := (maximalIdeal (Localization.AtPrime q)).comap ψ.toRingHom
  have : qB.IsPrime := (maximalIdeal.isMaximal _).isPrime.comap _; let S := Localization.AtPrime qB
  have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization qB; have : FormallySmooth R S := .comp R B S
  let φ : S →ₐ[R] Localization.AtPrime q := liftAlgHom (M := qB.primeCompl) (f := ψ) fun ⟨_, ht⟩ ↦ notMem_maximalIdeal.mp ht
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := exists_mk'_eq q.primeCompl z; obtain ⟨x', rfl⟩ := hπQA_surj x; obtain ⟨s', rfl⟩ := hπQA_surj s
    have hsB : algebraMap Q B s' ∉ qB := by change ψ (algebraMap Q B s') ∉ maximalIdeal _; rw [notMem_maximalIdeal, hψ_eq]; exact map_units _ (⟨πQA s', hs⟩ : q.primeCompl)
    refine ⟨mk' S (algebraMap Q B x') (⟨_, hsB⟩ : qB.primeCompl), ?_⟩; rw [liftAlgHom_apply, lift_mk'_spec]; simp [hψ_eq]
  let τA : Localization.AtPrime q →ₐ[R] Localization.AtPrime pK := liftAlgHom (M := q.primeCompl) (f := IsScalarTower.toAlgHom R A _) fun ⟨s, hs⟩ ↦ map_units (M := pK.primeCompl) _ ⟨s, fun h ↦ hs (hpKq h)⟩
  let pS : Ideal S := (maximalIdeal (Localization.AtPrime pK)).comap (τA.comp φ).toRingHom
  have : pS.IsPrime := (maximalIdeal.isMaximal _).isPrime.comap _; have : IsRegularLocalRing (Localization.AtPrime pS) := IsRegularRing.isRegularLocalRing_localization pS
  let φK : Localization.AtPrime pS →ₐ[R] Localization.AtPrime pK := liftAlgHom (M := pS.primeCompl) (f := τA.comp φ) fun ⟨_, ht⟩ ↦ notMem_maximalIdeal.mp ht
  have hφK_surj : Function.Surjective φK := fun z ↦ by
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := exists_mk'_eq pK.primeCompl z
    obtain ⟨x', hx'⟩ := hφ_surj (algebraMap A _ x); obtain ⟨s', hs'⟩ := hφ_surj (algebraMap A _ s)
    have hτs : τA (algebraMap A _ s) = algebraMap A _ s := lift_eq _ s; have hτx : τA (algebraMap A _ x) = algebraMap A _ x := lift_eq _ x
    have hsS : s' ∉ pS := by change τA (φ s') ∉ maximalIdeal _; rw [hs', hτs, notMem_maximalIdeal]; exact map_units _ (⟨s, hs⟩ : pK.primeCompl)
    refine ⟨mk' (Localization.AtPrime pS) x' (⟨_, hsS⟩ : pS.primeCompl), ?_⟩
    rw [liftAlgHom_apply, lift_mk'_spec]; change τA (φ x') = τA (φ s') * _; rw [hx', hs', hτx, hτs]; exact (mk'_spec' (Localization.AtPrime pK) x ⟨s, hs⟩).symm
  let sA : Localization.AtPrime pK →ₐ[R] FractionRing R := liftAlgHom (M := pK.primeCompl) (f := (IsScalarTower.toAlgHom R R (FractionRing R)).comp a) fun ⟨_, ht⟩ ↦ IsUnit.mk0 _ (by simpa [pK] using ht)
  have hsA_surj : Function.Surjective sA := fun c ↦ by
    obtain ⟨r, ⟨t, ht⟩, rfl⟩ := exists_mk'_eq (nonZeroDivisors R) c
    refine ⟨mk' (Localization.AtPrime pK) (algebraMap R A r) (⟨algebraMap R A t, by simpa [pK] using (IsFractionRing.injective R (FractionRing R)).ne (nonZeroDivisors.ne_zero ht)⟩ : pK.primeCompl), ?_⟩
    rw [liftAlgHom_apply, lift_mk'_spec]
    change algebraMap R (FractionRing R) (a (algebraMap R A r)) = algebraMap R (FractionRing R) (a (algebraMap R A t)) * mk' (FractionRing R) r ⟨t, ht⟩
    rw [a.commutes, a.commutes, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]; exact (mk'_spec' (FractionRing R) r ⟨t, ht⟩).symm
  have hdim_A : ringKrullDim (Localization.AtPrime pK) = (d : WithBot ℕ∞) := by
    have := isRegularLocalRing_localization_of_isSmoothAt (R := R) pK; rw [ringKrullDim_eq_finrank_kaehler_of_section sA hsA_surj, hfin_pK']
  have hdim_B : ringKrullDim (Localization.AtPrime pS) = (d : WithBot ℕ∞) := by
    have : Nontrivial B := (algebraMap B S).domain_nontrivial; let e₁ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B S
    have : Module.Free S Ω[S⁄R] := .of_equiv e₁; have : Module.Finite S Ω[S⁄R] := .equiv e₁
    let e₂ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S (Localization.AtPrime pS)
    have : FormallySmooth R (Localization.AtPrime pS) := .comp R S _; have : Module.Finite (Localization.AtPrime pS) Ω[Localization.AtPrime pS⁄R] := .equiv e₂
    rw [ringKrullDim_eq_finrank_kaehler_of_section (sA.comp φK) (hsA_surj.comp hφK_surj), ← e₂.finrank_eq,
      Module.finrank_baseChange, ← e₁.finrank_eq, Module.finrank_baseChange, Module.finrank, hB_std_d.rank_kaehlerDifferential, Cardinal.toNat_natCast]
  have hφK_inj : Function.Injective φK := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by_contra fun hx0 ↦ by
    let fQ : (Localization.AtPrime pS ⧸ Ideal.span {x}) →+* Localization.AtPrime pK :=
      Ideal.Quotient.lift _ φK.toRingHom fun y hy ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy; simp [hx]
    have hle := (add_le_add (ringKrullDim_le_of_surjective fQ fun y ↦
      let ⟨z, hz⟩ := hφK_surj y; ⟨Ideal.Quotient.mk _ z, hz⟩) (le_refl 1)).trans
      (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0))
    rw [hdim_A, hdim_B] at hle; exact absurd hle (by norm_cast; omega)
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    IsLocalization.injective (Localization.AtPrime pS) pS.primeCompl_le_nonZeroDivisors <| hφK_inj <| by
      have h1 : φK (algebraMap S _ x) = τA (φ x) := lift_eq _ x; simp [h1, hx]
  exact FormallySmooth.of_equiv (AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

/-- **Global section smoothness criterion** (BLR §3.3 Lemma 2). -/
theorem mem_smoothLocusOfDim_of_section_not_mem_support_diffFittingIdeal
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)
    (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hgen : a (genericPoint (Spec (.of R))) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d)
    (hfit : a (closedPoint R) ∉ (diffFittingIdeal R X d).support) :
    a (closedPoint R) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d := by
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (a (closedPoint R)))
  let U' : X.affineOpens := ⟨U, hU⟩
  have hspec (y : Spec (.of R)) : Specializes y (closedPoint R) := by
    let y' : PrimeSpectrum R := y; exact specializes_iff_mem_closure.mpr (show (closedPoint R : PrimeSpectrum R) ∈ closure ({y'} : Set (PrimeSpectrum R)) by
      rw [PrimeSpectrum.closure_singleton]; exact fun r hr ↦ le_maximalIdeal_of_isPrime y'.asIdeal hr)
  have hrange : Set.range a ⊆ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; rintro _ ⟨y, rfl⟩; exact ((hspec y).map a.continuous).mem_open U.isOpen hsU
  have hηU : a (genericPoint (Spec (.of R))) ∈ U := hU.range_fromSpec.subset (hrange ⟨_, rfl⟩)
  let : Algebra R Γ(X, U') := ((X.baseRingToStructurePresheaf R).app (op U'.val)).hom.toAlgebra
  have := isOver_fromSpec R X U'; have : a.IsOver (Spec (.of R)) := ⟨by rw [ha, specOverSpec_over]; simp⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_spec_map_comp_eq_of_range_subset (R := R) hU.fromSpec a hrange
  have hprime (y) (hyU : a y ∈ U) : hU.primeIdealOf ⟨a y, hyU⟩ = Spec.map (CommRingCat.ofHom φ.toRingHom) y :=
    hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hφ])
  let pK : Ideal Γ(X, U') := RingHom.ker ((algebraMap R (FractionRing R)).comp φ.toRingHom)
  have : pK.IsPrime := RingHom.ker_isPrime _; have := finitePresentation_sections_of_locallyOfFinitePresentation R X U'
  have hq_eq : (hU.primeIdealOf ⟨a (closedPoint R), hsU⟩).asIdeal = RingHom.ker ((residue R).comp φ.toRingHom) := by
    rw [hprime _ hsU]; ext x; exact (residue_eq_zero_iff (φ x)).symm
  have hpK_eq : (hU.primeIdealOf ⟨a (genericPoint (Spec (.of R))), hηU⟩).asIdeal = pK := by
    rw [hprime _ hηU, genericPoint_eq_bot_of_affine]; ext x; change φ x ∈ (⊥ : Ideal R) ↔ _; simp [pK]
  have hsm_pK : IsSmoothAt R pK := by
    have hsm := ((X ↘ Spec (.of R)).mem_smoothLocus_iff_isSmoothAt (U := U') hηU).mp (smoothLocusOfDim_le_smoothLocus R X d hgen)
    rw [← Scheme.baseRingToStructurePresheaf_app_eq_appLE] at hsm; convert hsm using 1; exact hpK_eq.symm
  have hfin_pK : Module.finrank (Localization.AtPrime pK) Ω[Localization.AtPrime pK⁄R] = d := by
    let uη : U := ⟨a (genericPoint (Spec (.of R))), hηU⟩
    let : Algebra Γ(X, U') (X.presheaf.stalk uη.1) := TopCat.Presheaf.algebra_section_stalk _ uη
    have : IsScalarTower R Γ(X, U') (X.presheaf.stalk uη.1) := Scheme.isScalarTower_base_section_stalk R X uη
    have : IsLocalization.AtPrime (X.presheaf.stalk uη.1) pK := by convert hU.isLocalization_stalk uη using 1; exact hpK_eq.symm
    let V := smoothLocusOfDim R X d; let xη : V.toScheme := ⟨uη.1, hgen⟩
    let e₁ : X.presheaf.stalk uη.1 ≃ₐ[R] V.toScheme.presheaf.stalk xη :=
      AlgEquiv.ofRingEquiv (f := (asIso (V.ι.stalkMap xη)).commRingCatIsoToRingEquiv) (V.ι.stalkMap_algebraMap R xη)
    let e : V.toScheme.presheaf.stalk xη ≃ₐ[R] Localization.AtPrime pK :=
      e₁.symm.trans ((algEquiv pK.primeCompl (Localization.AtPrime pK) (X.presheaf.stalk uη.1)).symm.restrictScalars R)
    let : Algebra (V.toScheme.presheaf.stalk xη) (Localization.AtPrime pK) := e.toRingHom.toAlgebra
    have : IsScalarTower R (V.toScheme.presheaf.stalk xη) (Localization.AtPrime pK) := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
    have : FormallyEtale (V.toScheme.presheaf.stalk xη) (Localization.AtPrime pK) :=
      .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl : V.toScheme.presheaf.stalk xη ≃ₐ[V.toScheme.presheaf.stalk xη] Localization.AtPrime pK)
    rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (V.toScheme.presheaf.stalk xη) (Localization.AtPrime pK)).finrank_eq,
      Module.finrank_baseChange, finrank_kaehlerDifferential_stalk R V.toScheme d xη]
  have hfit_q : ¬ fittingIdeal Γ(X, U') Ω[Γ(X, U')⁄R] d ≤ RingHom.ker ((residue R).comp φ.toRingHom) := fun hle ↦ by
    apply hfit; rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hsU]
    have hmem : a (closedPoint R) = hU.fromSpec (hU.primeIdealOf ⟨a (closedPoint R), hsU⟩) := (hU.fromSpec_primeIdealOf ⟨a (closedPoint R), hsU⟩).symm
    rw [hmem]; refine (hU.fromSpec_image_zeroLocus _).subset ⟨_, fun x hx ↦ hq_eq ▸ hle (by rwa [← diffFittingIdeal_ideal_eq_fittingIdeal_kaehler]), rfl⟩ |>.1
  have hsm_q := isSmoothAt_of_fittingIdeal_not_le_of_section φ d ⟨hsm_pK, hfin_pK⟩ hfit_q
  have hsm_s : a (closedPoint R) ∈ (X ↘ Spec (.of R)).smoothLocus := by
    have hiff := (X ↘ Spec (.of R)).mem_smoothLocus_iff_isSmoothAt (U := U') hsU
    rw [← Scheme.baseRingToStructurePresheaf_app_eq_appLE] at hiff; exact hiff.mpr (by convert hsm_q using 1)
  set n := (FiniteLocallyFreeSheaf.relativeDifferentials R (X ↘ Spec (.of R)).smoothLocus).rank ⟨a (closedPoint R), hsm_s⟩
  have hsn : a (closedPoint R) ∈ smoothLocusOfDim R X n := mem_smoothLocusOfDim_iff.mpr ⟨hsm_s, rfl⟩
  exact (by_contra fun hne ↦ (disjoint_smoothLocusOfDim R X hne).le_bot ⟨hgen, ((hspec _).map a.continuous).mem_open (smoothLocusOfDim R X n).isOpen hsn⟩ : d = n) ▸ hsn

/-- Equivalence characterization of smoothness at `a(s)` when `X_K` is smooth of dim `d` at `a_K`. -/
theorem mem_smoothLocusOfDim_iff_not_mem_support_diffFittingIdeal_of_section
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)
    (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hgen : a (genericPoint (Spec (.of R))) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d) :
    a (closedPoint R) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d ↔
      a (closedPoint R) ∉ (diffFittingIdeal R X d).support :=
  ⟨not_mem_support_diffFittingIdeal_of_mem_smoothLocusOfDim,
    mem_smoothLocusOfDim_of_section_not_mem_support_diffFittingIdeal X d a ha hgen⟩
end JacobianCriterion
end Lib.AlgebraicGeometry.Neron.Existence
