module

public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Lib.AlgebraicGeometry.Neron.Existence.DenseRatPoints
import Lib.AlgebraicGeometry.Neron.Existence.FiberwiseSections
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Proper Model with Uniform Bounded Denominators over a Henselian DVR

Constructs a single proper `R`-model `Y ⟶ Spec R` of a Chow modification of an abelian variety
`A / K` (`K = Frac R`, `R` a henselian DVR), together with an ideal sheaf `I_Z` cutting out the
boundary `cl_Y(Y_K \ p⁻¹(U))`, finitely many `K`-point translates `a : Fin r → A(K)` covering `A`,
and a uniform exponent `c : ℕ` such that every `K`-point `x ∈ A(K)` has some `i : Fin r` for which
`x - a_i` lands in `U(K)` and its proper lift `s : Spec R ⟶ Y` satisfies `𝔪_R^c ≤ I_Z.comap s`.

Blowing up `I_Z ⊔ fY^*(𝔪_R^c)` once in `BoundedCover.lean` then separates `s` from the boundary,
producing a single bounded open subscheme `𝒳 ⊆ ℬ` of a proper `R`-scheme `ℬ` covering `A(K)` via
translates.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- The ideal sheaf on `Spec R` corresponding to `𝔪_R^c`. -/
def maximalIdealPowSheaf (R : Type u) [CommRing R] [IsLocalRing R] (c : ℕ) :
    (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.equivOfIsAffine.symm
    ((maximalIdeal R ^ c).map (Scheme.ΓSpecIso (.of R)).inv.hom)

/-- The open complement of an ideal sheaf's support, typed as `Y.Opens`. -/
abbrev supportCompl {Y : Scheme.{u}} (I : Y.IdealSheafData) : Y.Opens := I.support.compl

/-- A proper `R`-model `Y` of a Chow modification of `A`, with boundary ideal `I_Z`, finite
translate cover `a : Fin r → A(K)`, and uniform vanishing bound `c : ℕ`. -/
structure ProperBoundedCoverData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  Y : Scheme.{u}
  fY : Y ⟶ Spec (.of R)
  proper_fY : IsProper fY
  U : A.toScheme.Opens
  nonempty_U : Nonempty U
  I_Z : Y.IdealSheafData
  openIso : TauCeti.genericFiber R K ((supportCompl I_Z).ι ≫ fY) ≅ Over.mk (U.ι ≫ A.toOver.hom)
  r : ℕ
  a : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
  cover : (⨆ i : Fin r, (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ U) = ⊤
  c : ℕ
  bounded_lift : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
    ∃ (i : Fin r) (s : Spec (.of R) ⟶ Y),
      s ≫ fY = 𝟙 (Spec (.of R)) ∧
      maximalIdealPowSheaf R c ≤ I_Z.comap s ∧
      ∃ sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K ((supportCompl I_Z).ι ≫ fY)).left,
        sK ≫ TauCeti.genericFiberι R K ((supportCompl I_Z).ι ≫ fY) ≫ (supportCompl I_Z).ι =
          Spec.algebraMap R K ≫ s ∧
        sK ≫ openIso.hom.left ≫ U.ι =
          x.left ≫ (TauCeti.leftTranslation (a i)).inv.left

private lemma isProper_pi_over {S : Scheme.{u}} {r : ℕ} {X : Fin r → Over S}
    (hX : ∀ i, IsProper (X i).hom) : IsProper (∏ᶜ X).hom := by
  let P : ObjectProperty (Over S) := fun A ↦ IsProper A.hom
  have : P.IsClosedUnderIsomorphisms := ⟨fun {A B} e hA ↦ by
    have : IsProper A.hom := hA; change IsProper B.hom; rw [← Over.w e.inv]; infer_instance⟩
  have : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := ⟨fun {F} ⟨hF⟩ ↦ by
    let T : Over S := Over.mk (𝟙 S)
    have hTT : IsTerminal T := IsTerminal.ofUniqueHom (fun Y ↦ Over.homMk Y.hom (by simp [T])) fun Y m ↦ by ext1; simpa [T] using Over.w m
    have hTF : IsTerminal F := IsTerminal.ofUniqueHom
      (fun Y ↦ hF.isLimit.lift ⟨Y, { app := fun ⟨j⟩ ↦ j.elim, naturality := fun ⟨j⟩ ↦ j.elim }⟩) fun Y m ↦ hF.isLimit.hom_ext fun ⟨j⟩ ↦ j.elim
    exact P.prop_of_iso (hTF.uniqueUpToIso hTT).symm (show P T from show IsProper (𝟙 S) from inferInstance)⟩
  have : P.IsClosedUnderBinaryProducts := P.isClosedUnderBinaryProducts_of_exists_isLimit fun A B hA hB ↦ by
    have : IsProper A.hom := hA; have : IsProper B.hom := hB; refine ⟨_, ⟨limit.isLimit (pair A B)⟩, ?_⟩
    change IsProper (A ⨯ B).hom; rw [← Over.w (prod.fst : A ⨯ B ⟶ A), ← Over.prodLeftIsoPullback_hom_fst]; infer_instance
  have : P.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact P.prop_product hX

private lemma exists_iSup_eq_of_valuationRing {O : Type u} [CommRing O] [IsDomain O]
    [ValuationRing O] {r : ℕ} (hr : 0 < r) (J : Fin r → Ideal O) : ∃ i₀ : Fin r, (⨆ i, J i) = J i₀ := by
  have htot := ValuationRing.iff_ideal_total.mp (inferInstance : ValuationRing O)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'; clear hr
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨i₁, hi₁⟩ := ih (fun i ↦ J i.succ)
    have hsup : (⨆ i : Fin (n + 2), J i) = J 0 ⊔ ⨆ i : Fin (n + 1), J i.succ := le_antisymm
      (iSup_le fun i ↦ Fin.cases (motive := fun j ↦ J j ≤ _) le_sup_left (fun j ↦ (le_iSup (fun m ↦ J m.succ) j).trans le_sup_right) i)
      (sup_le (le_iSup _ 0) (iSup_le fun j ↦ le_iSup _ j.succ))
    rw [hsup, hi₁]; exact (htot.total (J 0) (J i₁.succ)).elim (fun h ↦ ⟨i₁.succ, sup_eq_right.mpr h⟩) (fun h ↦ ⟨0, sup_eq_left.mpr h⟩)

private lemma ideal_pow_le_of_map_localHom {R O : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing O] [IsDomain O] (φ : R →+* O) [IsLocalHom φ]
    (hφ : Function.Injective φ) {J : Ideal R} {c : ℕ} (hc : (maximalIdeal R ^ c).map φ ≤ J.map φ) :
    maximalIdeal R ^ c ≤ J := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmc : maximalIdeal R ^ c = Ideal.span {π ^ c} := by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmem : φ (π ^ c) ∈ J.map φ := hc (Ideal.mem_map_of_mem _ (hmc ▸ Ideal.subset_span rfl))
  by_cases hJ : J = ⊥
  · rw [hJ, Ideal.map_bot, Ideal.mem_bot] at hmem; exact False.elim (pow_ne_zero c hπ.ne_zero (hφ (hmem.trans (map_zero φ).symm)))
  · obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hπ
    rw [hk, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem; obtain ⟨u, hu⟩ := hmem
    rcases le_or_gt k c with hkc | hck
    · rw [hmc, hk, Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.mem_span_singleton.mpr (pow_dvd_pow π hkc)
    · have hπ0 : φ π ≠ 0 := fun h0 ↦ hπ.ne_zero (hφ (h0.trans (map_zero φ).symm))
      have h1 := mul_left_cancel₀ (pow_ne_zero c hπ0) (by rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hck.le, ← map_pow, ← map_pow, hu] :
        φ π ^ c * 1 = φ π ^ c * (φ π ^ (k - c) * u))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hck).ne'; rw [hm, pow_succ', mul_assoc] at h1
      exact False.elim (hπ.not_isUnit ((isUnit_map_iff φ π).mp (isUnit_iff_exists_inv.mpr ⟨_, h1.symm⟩)))

private lemma exists_pow_le_of_support_le {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {M : Scheme.{u}} [CompactSpace M] (fM : M ⟶ Spec (.of R))
    (J : M.IdealSheafData) (hsupp : J.support ≤ ((maximalIdealPowSheaf R 1).comap fM).support) :
    ∃ c : ℕ, (maximalIdealPowSheaf R c).comap fM ≤ J := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let t : Γ(M, ⊤) := fM.appTop ((Scheme.ΓSpecIso (.of R)).inv π)
  have hI_eq (n : ℕ) : (maximalIdealPowSheaf R n).comap fM = Scheme.IdealSheafData.ofIdealTop (Ideal.span {t ^ n}) := by
    rw [maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply, Scheme.IdealSheafData.comap_ofIdealTop,
      hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]; simp [t]
  have hrad : (maximalIdealPowSheaf R 1).comap fM ≤ J.radical := ((maximalIdealPowSheaf R 1).comap fM).le_radical.trans
    (Scheme.IdealSheafData.vanishingIdeal_support.symm ▸ (Scheme.IdealSheafData.vanishingIdeal_antimono hsupp).trans_eq Scheme.IdealSheafData.vanishingIdeal_support)
  choose k hk using fun V : M.affineOpens ↦ Ideal.mem_radical_iff.mp <| hrad V <| by
    rw [hI_eq 1, Scheme.IdealSheafData.ofIdealTop_ideal, pow_one, Ideal.map_span, Set.image_singleton]; exact Ideal.subset_span rfl
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun V : M.affineOpens ↦ (V.val : Set M)) (fun V ↦ V.val.isOpen) fun x _ ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ := M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩
  refine ⟨s.sup k, ?_⟩; rw [hI_eq (s.sup k), Scheme.IdealSheafData.le_def]; intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
  change M.presheaf.map U.val.leTop.op (t ^ s.sup k) ∈ J.ideal U; rw [map_pow]
  set a := (M.presheaf.map U.val.leTop.op t) ^ s.sup k
  let K : Ideal Γ(M, U) := (J.ideal U).colon (Ideal.span {a})
  suffices K = ⊤ by simpa [K, Submodule.mem_colon_singleton] using (this ▸ Submodule.mem_top : (1 : Γ(M, U)) ∈ K)
  by_contra hK; obtain ⟨m, hm, hmK⟩ := Ideal.exists_le_maximal K hK; let p : Spec (.of Γ(M, U)) := ⟨m, hm.isPrime⟩
  have hxp : U.property.fromSpec p ∈ U.val := U.property.range_fromSpec.subset ⟨p, rfl⟩
  obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (U.property.fromSpec p)))
  obtain ⟨g, hgx, hgUV⟩ := U.property.exists_basicOpen_le (V := U.val ⊓ V.val) ⟨U.property.fromSpec p, hxp, hxV⟩ hxp
  have hWU : (M.affineBasicOpen g).val ≤ U.val := M.basicOpen_le g; have hWV : (M.affineBasicOpen g).val ≤ V.val := hgx.trans inf_le_right
  have haW : M.presheaf.map (homOfLE hWU).op a ∈ (J.ideal U).map (M.presheaf.map (homOfLE hWU).op).hom := by
    erw [J.map_ideal hWU, show M.presheaf.map (homOfLE hWU).op a = M.presheaf.map (homOfLE hWV).op ((M.presheaf.map V.val.leTop.op t) ^ s.sup k)
      from by simp [a, ← map_pow, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl, ← J.map_ideal hWV]
    exact Ideal.mem_map_of_mem _ (by rw [← Nat.sub_add_cancel (Finset.le_sup hVs), pow_add]; exact Ideal.mul_mem_left _ _ (hk V))
  let : Algebra Γ(M, U) Γ(M, M.affineBasicOpen g) := (M.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(M, M.affineBasicOpen g) := U.property.isLocalization_of_eq_basicOpen _ _ rfl
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers g) _ _ _).mp haW
  have hgnK : g ^ n ∈ K := Submodule.mem_colon.mpr fun y hy ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [smul_eq_mul, ← mul_assoc]; exact Ideal.mul_mem_right _ _ hn
  have hgnotm : p ∈ U.property.fromSpec ⁻¹ᵁ M.basicOpen g := hgUV
  rw [U.property.fromSpec_preimage_basicOpen g] at hgnotm; exact hgnotm (hm.isPrime.mem_of_pow_mem n (hmK hgnK))

/-- Every abelian variety over the fraction field `K` of a henselian DVR `R` admits
`ProperBoundedCoverData R K A`. -/
theorem exists_properBoundedCoverData (R K : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (ProperBoundedCoverData R K A) := by
  have : IsNoetherian A.toScheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType A.toOver.hom
  obtain ⟨YK, p, σ, hσ, i, hpi, hpmod, -, hiimm, _⟩ :=
    TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents A.toOver.hom NoetherianSpace.finite_irreducibleComponents
  let : Finite σ := hσ; let : IsImmersion i := hiimm
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra; let : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ K) := MvPolynomial.gradedAlgebra
  let PR := Proj (MvPolynomial.homogeneousSubmodule σ R); let PK := Proj (MvPolynomial.homogeneousSubmodule σ K)
  let fPR : PR ⟶ Spec (.of R) := Proj.toSpecCoeff _; let fPK : PK ⟶ Spec (.of K) := Proj.toSpecCoeff _
  have : IsProper fPR := Scheme.IsProjectiveOver.isProper R
  have : IsProper i := by have : IsProper (pullback.lift p i hpi ≫ pullback.snd A.toOver.hom fPK) := inferInstance; rwa [pullback.lift_snd] at this
  have : IsClosedImmersion i := IsClosedImmersion.of_isPreimmersion _ i.isClosedMap.isClosed_range
  obtain ⟨U, hUdense, -, hpUiso⟩ := hpmod.exists_isIso_morphismRestrict; have hUne : Nonempty U := hUdense.nonempty.to_subtype
  let gHom : MvPolynomial.homogeneousSubmodule σ R →+*ᵍ MvPolynomial.homogeneousSubmodule σ K :=
    { toRingHom := MvPolynomial.map (algebraMap R K), map_mem := fun hp ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map _) }
  have hgR : ∀ r : R, gHom (algebraMap R (MvPolynomial σ R) r) = algebraMap R (MvPolynomial σ K) r := fun r ↦ by simp [gHom, MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply R K (MvPolynomial σ K)]
  have hgBC : IsBaseChange K (AlgHom.mk gHom.toRingHom hgR).toLinearMap := IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv R K).toLinearEquiv fun p ↦ by simp [gHom]
  have hPR_pb := Proj.isPullback_map_of_isBaseChange _ gHom hgR hgBC; let jPK : PK ⟶ PR := Proj.map gHom (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ gHom hgR hgBC)
  have : IsOpenImmersion jPK := MorphismProperty.of_isPullback hPR_pb.flip inferInstance; let φY : YK ⟶ PR := i ≫ jPK
  have : CompactSpace YK := QuasiCompact.compactSpace_of_compactSpace (p ≫ A.toOver.hom); have : CompactSpace PR := QuasiCompact.compactSpace_of_compactSpace fPR
  have : QuasiSeparatedSpace PR := quasiSeparatedSpace_of_quasiSeparated fPR; have : QuasiCompact φY := (quasiCompact_iff_compactSpace _).mpr inferInstance
  let Y : Scheme.{u} := φY.image; let fY : Y ⟶ Spec (.of R) := φY.imageι ≫ fPR; have hproper_Y : IsProper fY := inferInstance
  let toGenY : YK ⟶ (TauCeti.genericFiber R K fY).left := pullback.lift φY.toImage (p ≫ A.toOver.hom) (by
    change (i ≫ jPK).toImage ≫ (i ≫ jPK).imageι ≫ fPR = (p ≫ A.toOver.hom) ≫ Spec.algebraMap R K
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, hPR_pb.w, ← Category.assoc, hpi])
  let genToPK : (TauCeti.genericFiber R K fY).left ⟶ PK :=
    hPR_pb.lift (TauCeti.genericFiberι R K fY ≫ φY.imageι) (TauCeti.genericFiber R K fY).hom
      (by rw [Category.assoc, show φY.imageι ≫ fPR = fY from rfl, TauCeti.genericFiberι_toBase])
  have hgenToPK : toGenY ≫ genToPK = i := hPR_pb.hom_ext
    (by rw [Category.assoc, hPR_pb.lift_fst, ← Category.assoc, show toGenY ≫ TauCeti.genericFiberι R K fY = φY.toImage from pullback.lift_fst _ _ _, Scheme.Hom.toImage_imageι])
    (by rw [Category.assoc, hPR_pb.lift_snd, TauCeti.genericFiber_hom]; dsimp only [toGenY]; exact (pullback.lift_snd _ _ _).trans hpi)
  have : IsClosedImmersion genToPK := MorphismProperty.of_isPullback ((TauCeti.isPullback_genericFiber R K fY).of_bot' hPR_pb) inferInstance
  have : IsClosedImmersion toGenY := by have : IsClosedImmersion (toGenY ≫ genToPK) := hgenToPK ▸ inferInstance; exact IsClosedImmersion.of_comp_isClosedImmersion _ genToPK
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace fY; have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated fY
  have : QuasiCompact φY.toImage := (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : IsIso toGenY := by
    have hpb : IsPullback toGenY (𝟙 YK) (TauCeti.genericFiberι R K fY) φY.toImage :=
      ⟨⟨by simp [toGenY, TauCeti.genericFiberι]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
        (fun s ↦ (cancel_mono (TauCeti.genericFiberι R K fY)).mp (by rw [Category.assoc, show toGenY ≫ TauCeti.genericFiberι R K fY = φY.toImage from pullback.lift_fst _ _ _, ← s.condition]))
        (fun _ ↦ Category.comp_id _) (fun _ _ _ hm ↦ by simpa using hm)⟩⟩
    refine IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (le_antisymm (Scheme.IdealSheafData.le_def.mpr fun V ↦ ?_) bot_le)
    rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion φY.toImage toGenY (𝟙 YK) (TauCeti.genericFiberι R K fY) hpb V, φY.toImage.ker_eq_bot]
    exact (Ideal.comap_bot_of_injective _ (ConcreteCategory.bijective_of_isIso _).1).le
  let jKY : YK ⟶ Y := φY.toImage; have hjKY_eq : jKY = toGenY ≫ TauCeti.genericFiberι R K fY := (pullback.lift_fst _ _ _).symm
  have : IsOpenImmersion jKY := by rw [hjKY_eq]; infer_instance
  have hjKY_pb : IsPullback jKY (p ≫ A.toOver.hom) fY (Spec.algebraMap R K) :=
    (TauCeti.isPullback_genericFiber R K fY).of_iso (asIso toGenY).symm (.refl _) (.refl _) (.refl _)
      (by simp [hjKY_eq]) (by simp [toGenY]) (by simp) (by simp)
  let Z : Closeds Y := ⟨closure (jKY '' (p ⁻¹ᵁ U : Set YK)ᶜ), isClosed_closure⟩; let I_Z : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hpre_IZ : jKY ⁻¹ᵁ supportCompl I_Z = p ⁻¹ᵁ U := Opens.ext <| by
    change jKY ⁻¹' (Z : Set Y)ᶜ = (p ⁻¹ᵁ U : Set YK); rw [Set.preimage_compl]; dsimp only [Z]
    rw [Closeds.coe_mk, ← jKY.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, (p ⁻¹ᵁ U).isOpen.isClosed_compl.closure_eq, compl_compl]
  let jU : (p ⁻¹ᵁ U).toScheme ⟶ (supportCompl I_Z).toScheme := (YK.isoOfEq hpre_IZ.symm).hom ≫ (jKY ∣_ supportCompl I_Z); have : IsOpenImmersion jU := inferInstance
  have hjU_ι : jU ≫ (supportCompl I_Z).ι = (p ⁻¹ᵁ U).ι ≫ jKY := by dsimp only [jU]; rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hpb_open : IsPullback jU ((p ⁻¹ᵁ U).ι ≫ p ≫ A.toOver.hom) ((supportCompl I_Z).ι ≫ fY) (Spec.algebraMap R K) :=
    (IsOpenImmersion.isPullback jU (p ⁻¹ᵁ U).ι (supportCompl I_Z).ι jKY hjU_ι.symm (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hpre_IZ])).paste_vert hjKY_pb
  let openIso : TauCeti.genericFiber R K ((supportCompl I_Z).ι ≫ fY) ≅ Over.mk (U.ι ≫ A.toOver.hom) :=
    Over.isoMk (hpb_open.isoPullback.symm ≪≫ asIso (p ∣_ U)) (by
      simp only [Iso.trans_hom, Iso.symm_hom, Over.mk_hom, Category.assoc]; rw [asIso_hom, morphismRestrict_ι_assoc, hpb_open.isoPullback_inv_snd]; rfl)
  have hopenIso_inv : openIso.inv.left ≫ TauCeti.genericFiberι R K ((supportCompl I_Z).ι ≫ fY) ≫ (supportCompl I_Z).ι = inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι ≫ jKY := by
    dsimp only [openIso]; simp only [Over.isoMk_inv_left, Iso.trans_inv, Iso.symm_inv, asIso_inv, Category.assoc]; rw [IsPullback.isoPullback_hom_fst_assoc, hjU_ι]
  obtain ⟨r, a, hcover⟩ := exists_finite_translate_cover A (denseRange_ratPoints_abelianVariety R A) U hUdense.nonempty
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; have hmem : A.zeroPoint ∈ (⊤ : A.toScheme.Opens) := trivial; rw [← hcover] at hmem; exact Fin.elim0 (Opens.mem_iSup.mp hmem).choose
  let i0 : Fin r := ⟨0, hr_pos⟩; let YOver : Over (Spec (.of R)) := Over.mk fY; let P : Over (Spec (.of R)) := ∏ᶜ (fun _ : Fin r ↦ YOver)
  have hproper_P : IsProper P.hom := isProper_pi_over fun _ ↦ hproper_Y; have : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  let W : A.toScheme.Opens := ⨅ i : Fin r, (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ U
  have hW_ne : (W : Set A.toScheme).Nonempty := by
    have hinter : ∀ (n : ℕ) (V : Fin n → A.toScheme.Opens), (∀ i, (V i : Set A.toScheme).Nonempty) → ((⨅ i, V i : A.toScheme.Opens) : Set A.toScheme).Nonempty := fun n ↦ by
      induction n with
      | zero => intro _ _; exact ⟨A.zeroPoint, by simp⟩
      | succ n ih =>
        intro V hV; obtain ⟨x₁, hx₁⟩ := hV 0; obtain ⟨x₂, hx₂⟩ := ih (fun j ↦ V j.succ) (fun j ↦ hV j.succ); rw [Opens.coe_iInf] at hx₂ ⊢
        obtain ⟨x, _, hx1, hx2⟩ := PreirreducibleSpace.isPreirreducible_univ (X := A.toScheme) (V 0 : Set A.toScheme)
          (⋂ j : Fin n, (V j.succ : Set A.toScheme)) (V 0).isOpen (isOpen_iInter_of_finite fun j ↦ (V j.succ).isOpen) ⟨x₁, trivial, hx₁⟩ ⟨x₂, trivial, hx₂⟩
        exact ⟨x, Set.mem_iInter.mpr (Fin.cases hx1 fun j ↦ Set.mem_iInter.mp hx2 j)⟩
    refine hinter r _ fun i ↦ ?_; obtain ⟨u, hu⟩ := hUne; refine ⟨(TauCeti.leftTranslation (a i)).hom.left u, ?_⟩
    change (TauCeti.leftTranslation (a i)).inv.left ((TauCeti.leftTranslation (a i)).hom.left u) ∈ U; rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]; exact hu
  have hW_dense : Dense (W : Set A.toScheme) := W.isOpen.dense hW_ne; have : Nonempty W.toScheme := hW_ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι; have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  let w_i (i : Fin r) : W.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (W.ι ≫ (TauCeti.leftTranslation (a i)).inv.left)
    fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨_, iInf_le (fun j ↦ (TauCeti.leftTranslation (a j)).inv.left ⁻¹ᵁ U) i x.2⟩, rfl⟩
  have hw_i (i : Fin r) : w_i i ≫ U.ι = W.ι ≫ (TauCeti.leftTranslation (a i)).inv.left := IsOpenImmersion.lift_fac _ _ _
  let φ_comp (i : Fin r) : W.toScheme ⟶ Y := w_i i ≫ inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι ≫ jKY
  have hφ_comp (i : Fin r) : φ_comp i ≫ fY = W.ι ≫ A.toOver.hom ≫ Spec.algebraMap R K := by
    dsimp only [φ_comp]; simp only [Category.assoc, hjKY_pb.w]; rw [← Category.assoc (p ⁻¹ᵁ U).ι p,
      ← morphismRestrict_ι, ← Category.assoc (inv (p ∣_ U)), IsIso.inv_hom_id_assoc, ← Category.assoc, hw_i, Category.assoc, Over.w_assoc]
  let φOver : Over.mk (W.ι ≫ A.toOver.hom ≫ Spec.algebraMap R K) ⟶ P := Pi.lift fun i ↦ Over.homMk (φ_comp i) (hφ_comp i); let φ : W.toScheme ⟶ P.left := φOver.left
  have : QuasiSeparatedSpace P.left := quasiSeparatedSpace_of_quasiSeparated P.hom; have : QuasiCompact φ := (quasiCompact_iff_compactSpace _).mpr inferInstance
  let ℳ : Scheme.{u} := φ.image; let ι_ℳ : ℳ ⟶ P.left := φ.imageι; let toℳ : W.toScheme ⟶ ℳ := φ.toImage; let f_ℳ : ℳ ⟶ Spec (.of R) := ι_ℳ ≫ P.hom
  have hproper_ℳ : IsProper f_ℳ := inferInstance; have : CompactSpace ℳ := QuasiCompact.compactSpace_of_compactSpace f_ℳ; have : IsIntegral ℳ := Scheme.Hom.isIntegral_image φ
  let ℳ_K := (TauCeti.genericFiber R K f_ℳ).left; let ι_ℳK := TauCeti.genericFiberι R K f_ℳ
  have : IsOpenImmersion ι_ℳK := TauCeti.isOpenImmersion_genericFiberι R K f_ℳ; have : IsReduced ℳ_K := isReduced_of_isOpenImmersion ι_ℳK
  have : IsProper (TauCeti.genericFiber R K f_ℳ).hom := by rw [TauCeti.genericFiber_hom]; infer_instance
  let toℳ_K : W.toScheme ⟶ ℳ_K := pullback.lift toℳ (W.ι ≫ A.toOver.hom) (by have hw : φ ≫ P.hom = W.ι ≫ A.toOver.hom ≫ Spec.algebraMap R K := Over.w φOver; dsimp; rw [← Category.assoc, φ.toImage_imageι, hw, Category.assoc])
  have htoℳ_K : toℳ_K ≫ ι_ℳK = toℳ := pullback.lift_fst _ _ _
  have : IsDominant toℳ_K := ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun V hV hxV ↦ by
    obtain ⟨_, ⟨v, hvV, hveq⟩, ⟨w, hweq⟩⟩ := toℳ.denseRange.inter_open_nonempty (ι_ℳK '' V) (ι_ℳK.isOpenEmbedding.isOpenMap V hV) ⟨ι_ℳK x, x, hxV, rfl⟩
    exact ⟨toℳ_K w, (by convert hvV; exact ι_ℳK.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, htoℳ_K, hweq, ← hveq])), ⟨w, rfl⟩⟩)⟩
  let πP (i : Fin r) : P.left ⟶ Y := (Pi.π (fun _ : Fin r ↦ YOver) i).left
  have hπP (i : Fin r) : πP i ≫ fY = P.hom := Over.w (Pi.π (fun _ : Fin r ↦ YOver) i)
  let πK (i : Fin r) : ℳ_K ⟶ YK := hjKY_pb.lift (ι_ℳK ≫ ι_ℳ ≫ πP i) (TauCeti.genericFiber R K f_ℳ).hom (by
    rw [Category.assoc, Category.assoc, hπP, show ι_ℳ ≫ P.hom = f_ℳ from rfl, TauCeti.genericFiberι_toBase])
  have hπK_jKY (i : Fin r) : πK i ≫ jKY = ι_ℳK ≫ ι_ℳ ≫ πP i := hjKY_pb.lift_fst _ _ _
  have hπK_hom (i : Fin r) : πK i ≫ p ≫ A.toOver.hom = (TauCeti.genericFiber R K f_ℳ).hom := hjKY_pb.lift_snd _ _ _
  let q (i : Fin r) : ℳ_K ⟶ A.toScheme := πK i ≫ p ≫ (TauCeti.leftTranslation (a i)).hom.left
  have hq_over (i : Fin r) : q i ≫ A.toOver.hom = (TauCeti.genericFiber R K f_ℳ).hom := by dsimp only [q]; rw [Category.assoc, Category.assoc, Over.w, hπK_hom]
  have htoℳ_q (i : Fin r) : toℳ_K ≫ q i = W.ι := by
    have h1 : toℳ_K ≫ πK i = w_i i ≫ inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι := by
      rw [← cancel_mono jKY, Category.assoc, hπK_jKY, Category.assoc, ← Category.assoc toℳ_K, htoℳ_K, ← Category.assoc toℳ,
        Scheme.Hom.toImage_imageι, show φ ≫ πP i = (φOver ≫ Pi.π (fun _ : Fin r ↦ YOver) i).left from rfl, Pi.lift_comp_π]; rfl
    dsimp only [q]; rw [← Category.assoc, h1]; simp only [Category.assoc, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc, hw_i, Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  have hq_eq (i : Fin r) : q i = q i0 := ext_of_isDominant_of_isSeparated A.toOver.hom ((hq_over i).trans (hq_over i0).symm) toℳ_K ((htoℳ_q i).trans (htoℳ_q i0).symm)
  have : IsProper (q i0) := by have : IsProper (q i0 ≫ A.toOver.hom) := hq_over i0 ▸ inferInstance; exact IsProper.of_comp (q i0) A.toOver.hom
  have hq0_surj : Function.Surjective (q i0) := fun y ↦ by
    have hcl : Set.univ ⊆ closure (Set.range (q i0)) := by
      rw [← hW_dense.closure_eq]; exact closure_mono fun w hw ↦ ⟨toℳ_K (⟨w, hw⟩ : W.toScheme), by change (toℳ_K ≫ q i0) (⟨w, hw⟩ : W.toScheme) = w; rw [htoℳ_q]; rfl⟩
    exact Set.mem_range.mp ((q i0).isClosedMap.isClosed_range.closure_eq ▸ hcl (Set.mem_univ y))
  let J : ℳ.IdealSheafData := ⨆ i : Fin r, I_Z.comap (ι_ℳ ≫ πP i)
  have hJ_supp : J.support ≤ ((maximalIdealPowSheaf R 1).comap f_ℳ).support := fun x hx ↦ by
    rw [Scheme.IdealSheafData.support_comap]
    have hx_not_gen : x ∉ Set.range ι_ℳK := by
      rintro ⟨m, rfl⟩; have hm_cov : q i0 m ∈ (⊤ : A.toScheme.Opens) := trivial; rw [← hcover] at hm_cov; obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm_cov
      have hp_mem : p (πK i m) ∈ U := by
        change (TauCeti.leftTranslation (a i)).inv.left (q i0 m) ∈ U at hi; rw [← hq_eq i] at hi
        change (πK i ≫ p ≫ (TauCeti.leftTranslation (a i)).hom.left ≫ (TauCeti.leftTranslation (a i)).inv.left) m ∈ U at hi
        rwa [← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id] at hi
      rw [Scheme.IdealSheafData.support_iSup] at hx; have hxi := (Closeds.mem_iInf.mp hx) i; rw [Scheme.IdealSheafData.support_comap] at hxi
      exact (by change πK i m ∈ jKY ⁻¹ᵁ supportCompl I_Z; rwa [hpre_IZ] : jKY (πK i m) ∈ supportCompl I_Z)
        ((by rw [← Scheme.Hom.comp_apply, ← hπK_jKY, Scheme.Hom.comp_apply] : (ι_ℳ ≫ πP i) (ι_ℳK m) = jKY (πK i m)) ▸ hxi)
    have hfx : f_ℳ x = closedPoint R := by
      rcases eq_closedPoint_or_mem_opensRange_specAlgebraMap R K (f_ℳ x) with h | ⟨y, hy⟩
      · exact h
      · exact False.elim (hx_not_gen (by rw [TauCeti.range_genericFiberι, Set.mem_preimage, Set.mem_singleton_iff, ← hy, genericPoint_spec_eq_specAlgebraMap R K, Subsingleton.elim y (closedPoint K)]))
    change f_ℳ x ∈ (maximalIdealPowSheaf R 1).support
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (Set.mem_univ _), hfx, maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      Spec_zeroLocus, Scheme.IdealSheafData.ofIdealTop_ideal, show (homOfLE _ : (⟨⊤, isAffineOpen_top _⟩ : (Spec (.of R)).affineOpens).val ⟶ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    intro r hr; change r ∈ ((maximalIdeal R ^ 1).map (Scheme.ΓSpecIso (.of R)).inv.hom).comap (Scheme.ΓSpecIso (.of R)).inv.hom at hr
    rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv), pow_one] at hr; exact hr
  obtain ⟨c, hc⟩ := exists_pow_le_of_support_le f_ℳ J hJ_supp; refine ⟨⟨Y, fY, hproper_Y, U, hUne, I_Z, openIso, r, a, hcover, c, fun x ↦ ?_⟩⟩
  have hx_sec : x.left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) := by simp [Over.tensorUnit_hom]
  obtain ⟨m, hqm⟩ := hq0_surj (x.left (closedPoint K))
  let L := ℳ_K.residueField m; let mL : Spec L ⟶ ℳ_K := ℳ_K.fromSpecResidueField m; let ptL : Spec L := closedPoint (L : Type u); let gLK : Spec L ⟶ Spec (.of K) := mL ≫ (TauCeti.genericFiber R K f_ℳ).hom
  have hmL_q : mL ≫ q i0 = gLK ≫ x.left := by
    rw [show gLK = (mL ≫ q i0) ≫ A.toOver.hom from by rw [Category.assoc, hq_over]]
    refine (TauCeti.AlgebraicGeometry.eq_comp_comp_iff_of_section hx_sec (mL ≫ q i0) ptL).mpr ?_
    change q i0 (mL ptL) = x.left (((mL ≫ q i0) ≫ A.toOver.hom) ptL); dsimp only [mL]; rw [Scheme.fromSpecResidueField_apply, hqm]; congr 1; exact Subsingleton.elim (α := Spec (.of K)) _ _
  let φ_KL : K →+* L := (Spec.preimage gLK).hom; have hgLK_eq : Spec.map (Spec.preimage gLK) = gLK := Spec.map_preimage gLK
  let φ_RL : R →+* L := φ_KL.comp (algebraMap R K); have hφ_RL_inj : Function.Injective φ_RL := φ_KL.injective.comp (IsFractionRing.injective R K)
  let eR : R ≃+* φ_RL.range := RingEquiv.ofBijective φ_RL.rangeRestrict ⟨fun _ _ h ↦ hφ_RL_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have : IsLocalRing φ_RL.range := eR.isLocalRing; obtain ⟨O_L, hO_L⟩ := ({ toSubring := φ_RL.range, isLocalRing := eR.isLocalRing } : LocalSubring L).exists_le_valuationSubring
  let ψ_ROL : R →+* O_L := φ_RL.codRestrict O_L.toSubring fun r ↦ hO_L.1 ⟨r, rfl⟩; have hψ_inj : Function.Injective ψ_ROL := fun _ _ hr ↦ hφ_RL_inj (congrArg Subtype.val hr)
  have heR_loc : IsLocalHom eR.toRingHom := ⟨fun _ h ↦ by simpa using h.map eR.symm.toRingHom⟩
  have : IsLocalHom ψ_ROL := by rw [show ψ_ROL = (Subring.inclusion hO_L.1).comp eR.toRingHom from by ext; rfl]; exact @RingHom.isLocalHom_comp _ _ _ _ _ _ (Subring.inclusion hO_L.1) eR.toRingHom hO_L.2 heR_loc
  let sOL : Spec (.of O_L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom ψ_ROL); let sL : Spec L ⟶ Spec (.of O_L) := Spec.map (show CommRingCat.of O_L ⟶ L from CommRingCat.ofHom (algebraMap O_L L))
  have hg_comm : (mL ≫ ι_ℳK) ≫ f_ℳ = sL ≫ sOL := by rw [Category.assoc, TauCeti.genericFiberι_toBase, ← Category.assoc, show mL ≫ (TauCeti.genericFiber R K f_ℳ).hom = gLK from rfl, ← hgLK_eq, ← Spec.map_comp, ← Spec.map_comp]; congr 1
  let sqℳ : ValuativeCommSq f_ℳ := { R := O_L, K := L, i₁ := mL ≫ ι_ℳK, i₂ := sOL, commSq := ⟨hg_comm⟩ }
  obtain ⟨m_tilde, hm_tilde_gen, hm_tilde_base⟩ := ((UniversallyClosed.eq_valuativeCriterion.le _ _ f_ℳ inferInstance).1 sqℳ).exists_lift
  dsimp only [sqℳ] at hm_tilde_gen hm_tilde_base; have hsL_gen : sL ≫ m_tilde = mL ≫ ι_ℳK := hm_tilde_gen
  have hc_OL : (maximalIdealPowSheaf R c).comap (m_tilde ≫ f_ℳ) ≤ ⨆ i : Fin r, I_Z.comap (m_tilde ≫ ι_ℳ ≫ πP i) := by
    refine ((Scheme.IdealSheafData.comap_mono m_tilde hc).trans' (by rw [Scheme.IdealSheafData.comap_comp])).trans_eq ?_
    dsimp only [J]; rw [(Scheme.IdealSheafData.map_gc m_tilde).l_iSup]; congr 1; ext i; rw [← Scheme.IdealSheafData.comap_comp]
  let J_OL : Fin r → Ideal O_L := fun i ↦ ((I_Z.comap (m_tilde ≫ ι_ℳ ≫ πP i)).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of O_L)).inv.hom
  obtain ⟨i, hi_sup⟩ := exists_iSup_eq_of_valuationRing hr_pos J_OL
  have hc_i : (maximalIdealPowSheaf R c).comap (m_tilde ≫ f_ℳ) ≤ I_Z.comap (m_tilde ≫ ι_ℳ ≫ πP i) := by
    apply Scheme.IdealSheafData.le_of_isAffine; have htop := hc_OL ⟨⊤, isAffineOpen_top _⟩; rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply] at htop
    have hmap := congrArg (Ideal.map (Scheme.ΓSpecIso (.of O_L)).inv.hom) hi_sup; rw [Ideal.map_iSup] at hmap
    simp only [J_OL, Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O_L)).inv).2] at hmap; exact htop.trans_eq hmap
  have hmL_not_IZ : (mL ≫ πK i ≫ jKY) ptL ∉ (I_Z.support : Set Y) := fun hmem ↦ by
    have hmem'' := Scheme.IdealSheafData.gc.monotone_l (Scheme.IdealSheafData.comap_mono sL hc_i) <| by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]; change ((sL ≫ m_tilde) ≫ ι_ℳ ≫ πP i) ptL ∈ I_Z.support
      rw [hsL_gen, Category.assoc, ← hπK_jKY, ← Category.assoc mL]; exact hmem
    dsimp only at hmem''; rw [hm_tilde_base, ← Scheme.IdealSheafData.comap_comp, ← hg_comm, Category.assoc, TauCeti.genericFiberι_toBase, ← Category.assoc, show mL ≫ (TauCeti.genericFiber R K f_ℳ).hom = gLK from rfl, Scheme.IdealSheafData.support_comap] at hmem''
    change (gLK ≫ Spec.algebraMap R K) ptL ∈ (maximalIdealPowSheaf R c).support at hmem''
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) (Set.mem_univ _), maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      Spec_zeroLocus, Scheme.IdealSheafData.ofIdealTop_ideal, show (homOfLE _ : (⟨⊤, isAffineOpen_top _⟩ : (Spec (.of R)).affineOpens).val ⟶ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at hmem''
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hbot : ((gLK ≫ Spec.algebraMap R K) ptL).asIdeal = ⊥ := by
      rw [← hgLK_eq, ← Spec.map_comp, Spec.map_apply]; change Ideal.comap φ_RL ptL.asIdeal = ⊥; rw [show ptL.asIdeal = maximalIdeal L from rfl, maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hφ_RL_inj]
    exact pow_ne_zero c hπ.ne_zero (Ideal.mem_bot.mp (hbot ▸ hmem'' (Ideal.mem_map_of_mem _ (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]; exact Ideal.subset_span rfl))))
  have hmπ_mem : πK i m ∈ p ⁻¹ᵁ U := by
    rw [← hpre_IZ]; change jKY (πK i m) ∉ (I_Z.support : Set Y)
    have heq : (mL ≫ πK i ≫ jKY) ptL = jKY (πK i m) := by change jKY (πK i (mL ptL)) = jKY (πK i m); dsimp only [mL]; rw [Scheme.fromSpecResidueField_apply]
    exact heq ▸ hmL_not_IZ
  have hcomm_p : πK i ≫ p = q i0 ≫ (TauCeti.leftTranslation (a i)).inv.left := by rw [← hq_eq i]; dsimp only [q]; rw [Category.assoc, Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]
  have hxU_pt : (x.left ≫ (TauCeti.leftTranslation (a i)).inv.left) (closedPoint K) ∈ U := by
    have h1 : (mL ≫ πK i ≫ p) ptL = (x.left ≫ (TauCeti.leftTranslation (a i)).inv.left) (closedPoint K) := by
      rw [hcomm_p, ← Category.assoc, hmL_q, Category.assoc]; change (x.left ≫ (TauCeti.leftTranslation (a i)).inv.left) (gLK ptL) = _; exact congrArg _ (Subsingleton.elim _ _)
    rw [← h1]; change p (πK i (mL ptL)) ∈ U; dsimp only [mL]; rw [Scheme.fromSpecResidueField_apply]; exact hmπ_mem
  let uK : Spec (.of K) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (x.left ≫ (TauCeti.leftTranslation (a i)).inv.left) fun _ ⟨z, hz⟩ ↦ hz ▸ Subsingleton.elim z (closedPoint K) ▸ ⟨⟨_, hxU_pt⟩, rfl⟩
  have huK : uK ≫ U.ι = x.left ≫ (TauCeti.leftTranslation (a i)).inv.left := IsOpenImmersion.lift_fac _ _ _
  let sK : Spec (.of K) ⟶ (TauCeti.genericFiber R K ((supportCompl I_Z).ι ≫ fY)).left := uK ≫ openIso.inv.left
  have hsK_open : sK ≫ openIso.hom.left ≫ U.ι = x.left ≫ (TauCeti.leftTranslation (a i)).inv.left := by
    dsimp only [sK]; rw [Category.assoc, ← Category.assoc openIso.inv.left, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp, huK]
  let yK : Spec (.of K) ⟶ Y := sK ≫ TauCeti.genericFiberι R K ((supportCompl I_Z).ι ≫ fY) ≫ (supportCompl I_Z).ι
  have hyK_base : yK ≫ fY = Spec.algebraMap R K := by
    simp only [yK, sK, Category.assoc]; rw [TauCeti.genericFiberι_toBase, ← Category.assoc openIso.inv.left, Over.w openIso.inv]
    dsimp only [Over.mk_hom]; simp only [← Category.assoc, huK]; rw [Category.assoc, Category.assoc, Over.w_assoc (TauCeti.leftTranslation (a i)).inv, ← Category.assoc, hx_sec, Category.id_comp]
  let sqY : ValuativeCommSq fY := { R := R, K := K, i₁ := yK, i₂ := 𝟙 (Spec (.of R)), commSq := ⟨by simpa using hyK_base⟩ }
  obtain ⟨s', hs_gen, hs_base⟩ := ((UniversallyClosed.eq_valuativeCriterion.le _ _ fY inferInstance).1 sqY).exists_lift; let s : Spec (.of R) ⟶ Y := s'; dsimp only [sqY] at hs_gen hs_base
  have hL_eq : sOL ≫ s = m_tilde ≫ ι_ℳ ≫ πP i := by
    let vL : Spec L ⟶ (p ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (p ⁻¹ᵁ U).ι (mL ≫ πK i) fun _ ⟨z, hz⟩ ↦ hz ▸ by
      rw [Subsingleton.elim z ptL]; change (πK i) (mL ptL) ∈ _; dsimp only [mL]; rw [Scheme.fromSpecResidueField_apply]; exact ⟨⟨πK i m, hmπ_mem⟩, rfl⟩
    have hvL : vL ≫ (p ⁻¹ᵁ U).ι = mL ≫ πK i := IsOpenImmersion.lift_fac _ _ _
    have hvL_eq : vL = gLK ≫ uK ≫ inv (p ∣_ U) := by
      rw [← cancel_mono (p ∣_ U), ← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc vL, hvL, Category.assoc, hcomm_p, ← Category.assoc, hmL_q]
      simp only [Category.assoc]; rw [IsIso.inv_hom_id_assoc, huK]
    have hgen_OL : sL ≫ (sOL ≫ s) = sL ≫ (m_tilde ≫ ι_ℳ ≫ πP i) := by
      rw [← Category.assoc, show sL ≫ sOL = Spec.map (Spec.preimage gLK) ≫ Spec.algebraMap R K from by rw [← Spec.map_comp, ← Spec.map_comp]; congr 1,
        Category.assoc, hgLK_eq, Category.assoc, hs_gen, ← Category.assoc sL, hsL_gen, Category.assoc, ← hπK_jKY]
      simp only [← Category.assoc, ← hvL]; simp only [Category.assoc, hvL_eq, yK, sK, hopenIso_inv]; rfl
    have h_tilde_P : (m_tilde ≫ ι_ℳ) ≫ P.hom = sOL := by rw [Category.assoc]; exact hm_tilde_base
    let sqYL : ValuativeCommSq fY := { R := O_L, K := L, i₁ := sL ≫ m_tilde ≫ ι_ℳ ≫ πP i, i₂ := sOL, commSq := ⟨by simp only [Category.assoc, hπP]; simp only [← Category.assoc, h_tilde_P]; rfl⟩ }
    have : Subsingleton sqYL.commSq.LiftStruct := IsSeparated.valuativeCriterion fY sqYL
    exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := sqYL.commSq.LiftStruct)
      ⟨sOL ≫ s, hgen_OL, by rw [Category.assoc, hs_base, Category.comp_id]⟩
      ⟨m_tilde ≫ ι_ℳ ≫ πP i, rfl, by simp only [Category.assoc, hπP]; rw [← Category.assoc m_tilde, h_tilde_P]⟩)
  have hcomap_le : (maximalIdealPowSheaf R c).comap sOL ≤ (I_Z.comap s).comap sOL := by rw [← Scheme.IdealSheafData.comap_comp, hL_eq]; (conv_lhs => rw [← hm_tilde_base]); exact hc_i
  let J_R : Ideal R := ((I_Z.comap s).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of R)).inv.hom
  have hI_s : I_Z.comap s = Scheme.IdealSheafData.ofIdealTop (J_R.map (Scheme.ΓSpecIso (.of R)).inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine; simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [show (homOfLE _ : (⟨⊤, isAffineOpen_top _⟩ : (Spec (.of R)).affineOpens).val ⟶ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id, Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2]
  have hmap_le : (maximalIdeal R ^ c).map ψ_ROL ≤ J_R.map ψ_ROL := by
    rw [maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply, hI_s, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv] at hcomap_le
    have htop := hcomap_le ⟨⊤, isAffineOpen_top _⟩; simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at htop
    have hbij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O_L)).inv; exact (Ideal.comap_map_of_bijective _ hbij).symm.trans_le ((Ideal.comap_mono htop).trans_eq (Ideal.comap_map_of_bijective _ hbij))
  exact ⟨i, s, hs_base, by rw [maximalIdealPowSheaf, Scheme.IdealSheafData.equivOfIsAffine_symm_apply, hI_s]; exact (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of R))).symm.toOrderIso.monotone (Ideal.map_mono (ideal_pow_le_of_map_localHom ψ_ROL hψ_inj hmap_le)), sK, hs_gen.symm, hsK_open⟩

end Lib.AlgebraicGeometry.Neron.Existence
