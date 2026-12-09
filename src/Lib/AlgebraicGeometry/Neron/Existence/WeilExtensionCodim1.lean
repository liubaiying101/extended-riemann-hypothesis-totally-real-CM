module

public import Lib.AlgebraicGeometry.Neron.Existence.SDense
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.Henselian.Strict
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Codimension-1 Extension of Rational Maps over a Strictly Henselian DVR (BLR §4.3–4.4)

Establishes the codimension-1 half of Weil's extension theorem over a strictly henselian discrete
valuation ring `R`:
- for any smooth `R`-scheme `Y` and any generic point `η` of the special fibre `Y_s` (a maximal
  point of `Y_s` under generization), the stalk `𝒪_{Y, η}` is a discrete valuation ring;
- given a proper `R`-scheme `X` whose smooth locus `W = X_sm` captures all `R`-sections
  (`X(R) = W(R)`), any generic-fibre morphism `g_K : Y_K ⟶ X_K` from a smooth `R`-scheme `Y`
  extends to an `R`-morphism on an `S`-dense open `U ⊆ Y` containing `Y_K` and every generic
  point of `Y_s` (hence having complement of codimension `≥ 2` in `Y`), landing in `W`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section StalkDVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- A point `y` of `Y ⟶ Spec R` is a **generic point of the special fibre** if it lies over the
closed point of `Spec R` and has no strict generization over the closed point. -/
def IsGenericPointOfSpecialFiber {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) (y : Y) : Prop :=
  f y = closedPoint R ∧ ∀ z : Y, z ⤳ y → f z = closedPoint R → z = y

private theorem apply_fromSpec_eq_closedPoint_iff {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    {U : Y.Opens} (hU : IsAffineOpen U) {π : R} (hπ : Irreducible π) (p : Spec Γ(Y, U)) :
    f (hU.fromSpec p) = closedPoint R ↔
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)) π ∈ p.asIdeal := by
  have heq : (f (hU.fromSpec p)).asIdeal =
      p.asIdeal.comap ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)).hom := by
    rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU
      (by simp), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  refine ⟨fun h ↦ by
      have hm : π ∈ (f (hU.fromSpec p)).asIdeal := by
        rw [h]; change π ∈ maximalIdeal R; rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      rwa [heq] at hm,
    fun h ↦ PrimeSpectrum.ext (le_antisymm (le_maximalIdeal (f _).isPrime.ne_top) (by
      change maximalIdeal R ≤ (f (hU.fromSpec p)).asIdeal
      rw [hπ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff, heq]; exact h))⟩

/-- At any point of a smooth `R`-scheme over a DVR `R`, the stalk is an integral domain
(being a regular local ring). -/
theorem isDomain_stalk_of_smooth_dvr {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Smooth f] (y : Y) :
    IsDomain (Y.presheaf.stalk y) := by
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f y; infer_instance

/-- At a generic point `η` of the special fibre of a smooth `R`-scheme `Y`, the stalk
`𝒪_{Y, η}` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [Smooth f] {η : Y} (hη : IsGenericPointOfSpecialFiber f η) :
    haveI : IsDomain (Y.presheaf.stalk η) := isDomain_stalk_of_smooth_dvr f η
    IsDiscreteValuationRing (Y.presheaf.stalk η) := by
  have : IsRegularLocalRing (Y.presheaf.stalk η) := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f η
  refine TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr ?_
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := η) trivial
  let A := Y.presheaf.stalk η; let pη := hU.primeIdealOf ⟨η, hηU⟩
  let φ : CommRingCat.of R ⟶ Γ(Y, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)
  let : Algebra Γ(Y, U) A := TopCat.Presheaf.algebra_section_stalk _ ⟨η, hηU⟩
  have : IsLocalization.AtPrime A pη.asIdeal := hU.isLocalization_stalk ⟨η, hηU⟩
  let x : A := Y.presheaf.germ U η hηU (φ π); have hηs : hU.fromSpec pη = η := hU.fromSpec_primeIdealOf _
  have hx_mem : x ∈ maximalIdeal A := (IsLocalization.AtPrime.map_eq_maximalIdeal pη.asIdeal A) ▸
    Ideal.mem_map_of_mem _ ((apply_fromSpec_eq_closedPoint_iff f hU hπ _).mp (hηs.symm ▸ hη.1))
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff pη.asIdeal.primeCompl A (φ π)).mp h0
    have hreg : IsSMulRegular Γ(Y, U) (φ π) := f.isSMulRegular_appLE (isAffineOpen_top _) hU (by simp)
      (Scheme.isSMulRegular_ΓSpecIso_inv (IsSMulRegular.of_ne_zero hπ.ne_zero))
    exact hs ((hreg (by simpa [smul_eq_mul, mul_comm] using hs0) : s = 0) ▸ zero_mem _)
  have hdim_step := TauCeti.ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    (R := A) (x := x) (fun p hp hxp ↦ hx_ne (by rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp; simpa [hp] using hxp))
    (by rwa [ringJacobson_eq_maximalIdeal])
  have hq_uniq (q : PrimeSpectrum (A ⧸ Ideal.span {x})) :
      q.asIdeal = (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {x})) := by
    let qA : Ideal A := q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {x})); have hqA_p : qA.IsPrime := Ideal.comap_isPrime _ _
    let qU : Spec Γ(Y, U) := ⟨qA.comap (Y.presheaf.germ U η hηU).hom, inferInstance⟩
    have hqU_le : qU.asIdeal ≤ pη.asIdeal := fun r hr ↦ by_contra fun hrp ↦
      le_maximalIdeal hqA_p.ne_top hr (IsLocalization.map_units (M := pη.asIdeal.primeCompl) A ⟨r, hrp⟩)
    have hqU_eq : qU = pη := hU.fromSpec.isOpenEmbedding.injective <|
      (hη.2 _ (hηs ▸ ((PrimeSpectrum.le_iff_specializes qU _).mp hqU_le).map hU.fromSpec.continuous)
        ((apply_fromSpec_eq_closedPoint_iff f hU hπ qU).mpr (show Ideal.Quotient.mk (Ideal.span {x}) x ∈ q.asIdeal by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)]; exact zero_mem _))).trans hηs.symm
    rw [← (le_antisymm (le_maximalIdeal hqA_p.ne_top) (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pη.asIdeal, Ideal.map_le_iff_le_comap]
        exact (congrArg PrimeSpectrum.asIdeal hqU_eq).ge) : qA = maximalIdeal A),
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have : Subsingleton (PrimeSpectrum (A ⧸ Ideal.span {x})) := ⟨fun a b ↦ PrimeSpectrum.ext ((hq_uniq a).trans (hq_uniq b).symm)⟩
  have : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
    (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hx_mem))
  simpa [show ringKrullDim (A ⧸ Ideal.span {x}) = 0 from Order.krullDim_eq_zero] using hdim_step.symm

/-- Every point of the special fibre of a smooth `R`-scheme `Y` is a specialization of a generic
point of the special fibre. -/
theorem exists_isGenericPointOfSpecialFiber_specializes {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [Smooth f] {y : Y} (hy : f y = closedPoint R) :
    ∃ η : Y, IsGenericPointOfSpecialFiber f η ∧ η ⤳ y := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  have hys : hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) = y := hU.fromSpec_primeIdealOf _
  obtain ⟨q, hq, hq_le⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr
    ((apply_fromSpec_eq_closedPoint_iff f hU hπ _).mp (hys.symm ▸ hy)))
  let q' : Spec Γ(Y, U) := ⟨q, hq.1.1⟩
  refine ⟨hU.fromSpec q', ⟨(apply_fromSpec_eq_closedPoint_iff f hU hπ q').mpr
    (hq.1.2 (Ideal.mem_span_singleton_self _)), fun z hz hfz ↦ ?_⟩,
    hys ▸ ((PrimeSpectrum.le_iff_specializes q' _).mp hq_le).map hU.fromSpec.continuous⟩
  let pz : Spec Γ(Y, U) := hU.primeIdealOf ⟨z, hz.mem_open U.isOpen (hU.range_fromSpec.le ⟨q', rfl⟩)⟩
  have hz_eq : hU.fromSpec pz = z := hU.fromSpec_primeIdealOf _
  have hpz_le : pz.asIdeal ≤ q := (PrimeSpectrum.le_iff_specializes pz q').mpr
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (hz_eq.symm ▸ hz))
  have hpeq : pz = q' := PrimeSpectrum.ext (le_antisymm hpz_le (hq.2 ⟨pz.isPrime,
    (Ideal.span_singleton_le_iff_mem _).mpr ((apply_fromSpec_eq_closedPoint_iff f hU hπ pz).mp
      (hz_eq.symm ▸ hfz))⟩ hpz_le))
  rw [← hz_eq, hpeq]

/-- An open subscheme `U ⊆ Y` of a smooth `R`-scheme containing `Y_K` and every generic point of
the special fibre `Y_s` is `S`-dense over `Spec R`. -/
theorem isSDense_of_contains_genericFiber_and_specialFiber_generics {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [Smooth f] (U : Y.Opens)
    (hK : ∀ y : Y, f y ≠ closedPoint R → y ∈ U)
    (hs : ∀ η : Y, IsGenericPointOfSpecialFiber f η → η ∈ U) : IsSDense f U := by
  rw [IsSDense.iff_dense_subspace]; intro s
  by_cases hsc : s = closedPoint R
  · subst hsc; rw [dense_iff_inter_open]; rintro V hV ⟨⟨y, hy⟩, hyV⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨η, hη, hηy⟩ := exists_isGenericPointOfSpecialFiber_specializes f hy
    exact ⟨⟨η, hη.1⟩, hηy.mem_open hO hyV, hs η hη⟩
  · convert dense_univ; ext ⟨y, hy⟩
    simpa only [Set.mem_preimage, SetLike.mem_coe, Set.mem_univ, iff_true] using
      hK y (by rw [Set.mem_preimage, Set.mem_singleton_iff] at hy; exact hy.symm ▸ hsc)

end StalkDVR

section Codim1Helpers
open TauCeti
private theorem exists_open_isIntegral_mem {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [∀ z : Z, IsDomain (Z.presheaf.stalk z)] (z : Z) : ∃ V : Z.Opens, z ∈ V ∧ IsIntegral V.toScheme := by
  obtain ⟨V, hzV, hV, hinj⟩ := Z.exists_germ_injective z
  have : IsDomain Γ(Z, V) := hinj.isDomain (Z.presheaf.germ V z hzV).hom
  have : IsAffine V.toScheme := hV; have : Nonempty V.toScheme := ⟨⟨z, hzV⟩⟩
  have : IsDomain Γ(V.toScheme, ⊤) := (Scheme.restrictFunctorΓ.app (Opposite.op V)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain Γ(Z, V)
  exact ⟨V, hzV, isIntegral_of_isAffine_of_isDomain V.toScheme⟩
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
private abbrev gFMap {A B : Scheme.{u}} {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)}
    (u : A ⟶ B) (hu : u ≫ fB = fA) : (genericFiber R K fA).left ⟶ (genericFiber R K fB).left :=
  ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk u hu : Over.mk fA ⟶ Over.mk fB)).left
private theorem gFMap_fst {A B : Scheme.{u}} {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)}
    (u : A ⟶ B) (hu : u ≫ fB = fA) : gFMap (K := K) u hu ≫ genericFiberι R K fB = genericFiberι R K fA ≫ u :=
  pullback.lift_fst _ _ _
private theorem gFMap_toBase {X Y A : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)}
    {fA : A ⟶ Spec (.of R)} (gK : genericFiber R K fY ⟶ genericFiber R K fX) (u : A ⟶ Y) (hu : u ≫ fY = fA) :
    gFMap (K := K) u hu ≫ gK.left ≫ genericFiberι R K fX ≫ fX = genericFiberι R K fA ≫ fA := by
  have h1 : gK.left ≫ (genericFiber R K fX).hom = (genericFiber R K fY).hom := Over.w gK
  have h2 : gFMap (K := K) u hu ≫ (genericFiber R K fY).hom = (genericFiber R K fA).hom := Over.w _
  rw [genericFiberι_toBase, reassoc_of% h1, reassoc_of% h2, ← genericFiberι_toBase]
private theorem pbK_eq_iff {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of R)) (fY : Y ⟶ Spec (.of R))
    (gK : genericFiber R K fY ⟶ genericFiber R K fX) {U : Y.Opens} (h : U.toScheme ⟶ X) (hh : h ≫ fX = U.ι ≫ fY) :
    (Over.pullback (Spec.algebraMap R K)).map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ fY) ⟶ Over.mk fY) ≫ gK =
      (Over.pullback (Spec.algebraMap R K)).map (Over.homMk h hh : Over.mk (U.ι ≫ fY) ⟶ Over.mk fX) ↔
    gFMap (K := K) U.ι rfl ≫ gK.left ≫ genericFiberι R K fX = genericFiberι R K (U.ι ≫ fY) ≫ h := by
  refine ⟨fun heq ↦ by
      simpa [genericFiberι] using congrArg (· ≫ genericFiberι R K fX) (congrArg Over.Hom.left heq),
    fun heq ↦ ?_⟩
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · simpa [genericFiberι] using heq
  · simpa using (Over.w ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk U.ι rfl :
      Over.mk (U.ι ≫ fY) ⟶ Over.mk fY) ≫ gK)).trans (Over.w ((Over.pullback (Spec.algebraMap R K)).map
      (Over.homMk h hh : Over.mk (U.ι ≫ fY) ⟶ Over.mk fX))).symm
private theorem compat_comp {X Y A B : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)}
    {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)} (gK : genericFiber R K fY ⟶ genericFiber R K fX)
    {u : A ⟶ B} {v : B ⟶ Y} {w : A ⟶ Y} {h : B ⟶ X} (hu : u ≫ fB = fA) (hv : v ≫ fY = fB)
    (hw : w ≫ fY = fA) (huv : u ≫ v = w)
    (hc : gFMap (K := K) v hv ≫ gK.left ≫ genericFiberι R K fX = genericFiberι R K fB ≫ h) :
    gFMap (K := K) w hw ≫ gK.left ≫ genericFiberι R K fX = genericFiberι R K fA ≫ u ≫ h := by
  have heq : (Over.homMk w hw : Over.mk fA ⟶ Over.mk fY) =
      (Over.homMk u hu : Over.mk fA ⟶ Over.mk fB) ≫ (Over.homMk v hv : Over.mk fB ⟶ Over.mk fY) :=
    Over.OverMorphism.ext huv.symm
  dsimp only [gFMap] at hc ⊢
  rw [heq, Functor.map_comp, Over.comp_left, Category.assoc, hc, ← Category.assoc, gFMap_fst, Category.assoc]
end Codim1Helpers

section Codim1Extension
open TauCeti

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Extension at a generic point of the special fibre**: let `X` be proper over a strictly
henselian DVR `R` with an open `W ⊆ X` capturing all `R`-sections (`X(R) = W(R)`). Then for any
smooth `R`-scheme `Y`, any generic-fibre morphism `gK : Y_K ⟶ X_K`, and any generic point `η`
of `Y_s`, there exists an open neighbourhood `U` of `η` and an `R`-morphism `gU : U ⟶ W`
compatible with `gK` over `Spec K`. -/
theorem exists_open_extension_at_specialFiber_generic
    {X : Scheme.{u}} (fX : X ⟶ Spec (.of R)) [IsProper fX]
    (W : X.Opens) (hW : ∀ x : Spec (.of R) ⟶ X, x ≫ fX = 𝟙 _ → x (closedPoint R) ∈ W)
    {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) [Smooth fY]
    (gK : (Over.pullback (Spec.algebraMap R K)).obj (Over.mk fY) ⟶
      (Over.pullback (Spec.algebraMap R K)).obj (Over.mk fX))
    {η : Y} (hη : IsGenericPointOfSpecialFiber fY η) :
    ∃ (U : Y.Opens) (_ : η ∈ U) (gU : U.toScheme ⟶ W.toScheme)
      (hgU : gU ≫ W.ι ≫ fX = U.ι ≫ fY),
      (Over.pullback (Spec.algebraMap R K)).map (Over.homMk (U.ι : U.toScheme ⟶ Y) rfl :
          Over.mk (U.ι ≫ fY) ⟶ Over.mk fY) ≫ gK =
        (Over.pullback (Spec.algebraMap R K)).map (Over.homMk (gU ≫ W.ι) (by
          rw [Category.assoc]; exact hgU) : Over.mk (U.ι ≫ fY) ⟶ Over.mk fX) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
  have : ∀ y : Y, IsDomain (Y.presheaf.stalk y) := isDomain_stalk_of_smooth_dvr fY
  obtain ⟨V₀, hηV₀, hV₀_int⟩ := exists_open_isIntegral_mem η
  let fV₀ : V₀.toScheme ⟶ Spec (.of R) := V₀.ι ≫ fY; let η₀ : V₀.toScheme := ⟨η, hηV₀⟩
  have hη₀ : IsGenericPointOfSpecialFiber fV₀ η₀ :=
    ⟨hη.1, fun z hz hfz ↦ V₀.ι.isOpenEmbedding.injective (hη.2 _ (hz.map V₀.ι.continuous) hfz)⟩
  have : IsDomain (V₀.toScheme.presheaf.stalk η₀) := isDomain_stalk_of_smooth_dvr fV₀ η₀
  have : IsDiscreteValuationRing (V₀.toScheme.presheaf.stalk η₀) :=
    isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber fV₀ hη₀
  let ξ₀ : V₀.toScheme := genericPoint V₀.toScheme; let K₀ := V₀.toScheme.functionField; let cp : Spec K₀ := closedPoint K₀
  have hcp (p : Spec K₀) : p = cp := Subsingleton.elim (α := PrimeSpectrum K₀) p cp
  have hcp_val : V₀.toScheme.fromSpecStalk ξ₀ cp = ξ₀ := V₀.toScheme.fromSpecStalk_closedPoint
  have hξ₀_ne : fV₀ ξ₀ ≠ closedPoint R := fun h ↦ by
    have hnd : ¬ IsField (V₀.toScheme.presheaf.stalk η₀) := fun hf ↦
      IsDiscreteValuationRing.not_a_field _ (isField_iff_maximalIdeal_eq.mp hf)
    rw [← hη₀.2 ξ₀ (genericPoint_specializes η₀) h] at hnd; exact hnd (Field.toIsField _)
  let liftK {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of R)) (u : Spec K₀ ⟶ Z) (hu : fZ (u cp) ≠ closedPoint R) :
      Spec K₀ ⟶ (genericFiber R K fZ).left :=
    have : IsOpenImmersion (genericFiberι R K fZ) := isOpenImmersion_genericFiberι R K fZ
    IsOpenImmersion.lift (genericFiberι R K fZ) u fun _ ⟨p, hp⟩ ↦ by
      rw [← hp, range_genericFiberι_of_isDiscreteValuationRing, Set.mem_ofPred_eq, hcp p]; exact hu
  let liftξ := liftK fV₀ (V₀.toScheme.fromSpecStalk ξ₀) (hcp_val.symm ▸ hξ₀_ne)
  have hliftξ : liftξ ≫ genericFiberι R K fV₀ = V₀.toScheme.fromSpecStalk ξ₀ := IsOpenImmersion.lift_fac ..
  let φ : Spec K₀ ⟶ X := liftξ ≫ gFMap (K := K) V₀.ι rfl ≫ gK.left ≫ genericFiberι R K fX
  let sq : ValuativeCommSq fX :=
    { R := V₀.toScheme.presheaf.stalk η₀, K := K₀, domain := inferInstance, valuationRing := inferInstance
      i₁ := φ, i₂ := V₀.toScheme.fromSpecStalk η₀ ≫ fV₀
      commSq := ⟨by
        have hφ : φ ≫ fX = V₀.toScheme.fromSpecStalk ξ₀ ≫ fV₀ := by
          simp only [φ, Category.assoc]; rw [gFMap_toBase (fA := fV₀) gK V₀.ι rfl, reassoc_of% hliftξ]
        rw [hφ, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes η₀)]; rfl⟩ }
  obtain ⟨l, hl₁, hl₂⟩ := ((UniversallyClosed.eq_valuativeCriterion.le _ _ fX inferInstance).1 sq).exists_lift
  obtain ⟨U₁, hη₀U₁, hU₁, hl_spread, hhU₁⟩ := spread_out_of_isGermInjective' fV₀ fX l hl₂
  let fU₁ : U₁.toScheme ⟶ Spec (.of R) := U₁.ι ≫ fV₀
  have hcompat₁ : gFMap (K := K) (fA := fU₁) (U₁.ι ≫ V₀.ι) (Category.assoc _ _ _) ≫
      gK.left ≫ genericFiberι R K fX = genericFiberι R K fU₁ ≫ hU₁ := by
    have hξ₀U₁ : ξ₀ ∈ U₁ := (genericPoint_specializes η₀).mem_open U₁.isOpen hη₀U₁
    have : IsOpenImmersion (genericFiberι R K fU₁) := isOpenImmersion_genericFiberι R K _
    have : Nonempty U₁.toScheme := ⟨⟨η₀, hη₀U₁⟩⟩; have : IsIntegral U₁.toScheme := isIntegral_of_isOpenImmersion U₁.ι
    have : IsReduced (genericFiber R K fU₁).left := isReduced_of_isOpenImmersion (genericFiberι R K fU₁)
    let j := liftK fU₁ (U₁.fromSpecStalkOfMem ξ₀ hξ₀U₁) (by
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Scheme.Hom.comp_apply, hcp_val]; exact hξ₀_ne)
    have hj_fac : j ≫ genericFiberι R K fU₁ = U₁.fromSpecStalkOfMem ξ₀ hξ₀U₁ := IsOpenImmersion.lift_fac ..
    have : IsDominant j := ⟨by
      rw [DenseRange, dense_iff_inter_open]; rintro O hO ⟨x, hxO⟩; let m := genericFiberι R K fU₁ ≫ U₁.ι
      obtain ⟨y, hyO, hyξ⟩ := (genericPoint_specializes (m x)).mem_open (m.isOpenEmbedding.isOpenMap _ hO) ⟨x, hxO, rfl⟩
      refine ⟨y, hyO, ⟨cp, m.isOpenEmbedding.injective ?_⟩⟩
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, hj_fac, Scheme.Opens.fromSpecStalkOfMem_ι, hcp_val]; exact hyξ.symm⟩
    refine ext_of_isDominant_of_isSeparated fX (by
      simp only [Category.assoc, hhU₁]; exact gFMap_toBase (fA := fU₁) gK _ (Category.assoc _ _ _)) j ?_
    have hj_rhs : j ≫ genericFiberι R K fU₁ ≫ hU₁ = φ := by
      rw [reassoc_of% hj_fac, ← Scheme.Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem_assoc U₁
        (genericPoint_specializes η₀) hη₀U₁, ← hl_spread]; exact hl₁
    have hj_lhs : j ≫ gFMap (K := K) (fA := fU₁) (U₁.ι ≫ V₀.ι) (Category.assoc _ _ _) =
        liftξ ≫ gFMap (K := K) (fA := fV₀) V₀.ι rfl := by
      have : IsOpenImmersion (genericFiberι R K fY) := isOpenImmersion_genericFiberι R K fY
      rw [← cancel_mono (genericFiberι R K fY), Category.assoc, Category.assoc, gFMap_fst (fA := fU₁) (fB := fY) _ _,
        gFMap_fst (fA := fV₀) (fB := fY) V₀.ι rfl, ← Category.assoc, hj_fac, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
        ← Category.assoc, hliftξ]
    rw [hj_rhs, reassoc_of% hj_lhs]
  have hηW : hU₁ ⟨η₀, hη₀U₁⟩ ∈ W := by
    let U₁s := (specialFiber R fU₁).left; let sf := specialFiberι R fU₁
    have : Smooth (specialFiber R fU₁).hom := by rw [specialFiber_hom]; infer_instance
    have : IsLocallyNoetherian U₁s := LocallyOfFiniteType.isLocallyNoetherian (specialFiber R fU₁).hom
    have : ∀ x : U₁s, IsDomain (U₁s.presheaf.stalk x) := fun x ↦ by
      have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (specialFiber R fU₁).hom x; infer_instance
    obtain ⟨ηs, hηs⟩ : (⟨η₀, hη₀U₁⟩ : U₁.toScheme) ∈ Set.range sf := by rw [range_specialFiberι]; exact hη.1
    obtain ⟨Os, hηsOs, hOs_int⟩ := exists_open_isIntegral_mem ηs
    have hgen_eq : genericPoint Os.toScheme = ⟨ηs, hηsOs⟩ := by
      have : IsClosedImmersion sf := isClosedImmersion_specialFiberι R fU₁; let g := Os.ι ≫ sf ≫ U₁.ι ≫ V₀.ι
      have hgn : g ⟨ηs, hηsOs⟩ = η := by change V₀.ι (U₁.ι (sf ηs)) = η; rw [hηs]; rfl
      have hge : g (genericPoint Os.toScheme) = η := hη.2 _
        (hgn ▸ (genericPoint_specializes (α := Os.toScheme) ⟨ηs, hηsOs⟩).map g.continuous)
        (by have hm : sf (Os.ι (genericPoint Os.toScheme)) ∈ Set.range sf := ⟨_, rfl⟩; rwa [range_specialFiberι] at hm)
      have h1 := hge.trans hgn.symm; simp only [g, Scheme.Hom.comp_apply] at h1
      exact Os.ι.isOpenEmbedding.injective (sf.isClosedEmbedding.injective (U₁.ι.isOpenEmbedding.injective (V₀.ι.isOpenEmbedding.injective h1)))
    obtain ⟨x, hxOs, s, hs1, hs2⟩ := (dense_specialFiber_sections_of_smooth fU₁).inter_open_nonempty Os Os.isOpen ⟨ηs, hηsOs⟩
    have hsp := (genericPoint_specializes (α := Os.toScheme) ⟨x, hxOs⟩).map Os.ι.continuous
    rw [hgen_eq] at hsp; let cR : Spec (.of R) := closedPoint R
    exact (((hηs ▸ hs2 ▸ hsp.map sf.continuous) : (⟨η₀, hη₀U₁⟩ : U₁.toScheme) ⤳ s cR).map hU₁.continuous).mem_open
      W.isOpen ((Scheme.Hom.comp_apply s hU₁ cR) ▸ hW (s ≫ hU₁) (by rw [Category.assoc, hhU₁, hs1]))
  let fop : U₁.toScheme ⟶ Y := U₁.ι ≫ V₀.ι; let U : Y.Opens := fop ''ᵁ (hU₁ ⁻¹ᵁ W)
  let uW : U.toScheme ⟶ U₁.toScheme := (fop.isoImage (hU₁ ⁻¹ᵁ W)).inv ≫ (hU₁ ⁻¹ᵁ W).ι
  have huW : uW ≫ fop = U.ι := by rw [Category.assoc, Scheme.Hom.isoImage_inv_ι]
  have huWf : uW ≫ fU₁ = U.ι ≫ fY := by simpa [fU₁, fop, fV₀, Category.assoc] using congrArg (· ≫ fY) huW
  let gU : U.toScheme ⟶ W.toScheme := (fop.isoImage (hU₁ ⁻¹ᵁ W)).inv ≫ (hU₁ ∣_ W)
  have hgU_ι : gU ≫ W.ι = uW ≫ hU₁ := by rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
  refine ⟨U, ⟨⟨η₀, hη₀U₁⟩, hηW, rfl⟩, gU, by rw [← Category.assoc, hgU_ι, Category.assoc, hhU₁, huWf],
    (pbK_eq_iff fX fY gK _ _).mpr ?_⟩
  rw [hgU_ι]; exact compat_comp gK huWf (Category.assoc _ _ _) rfl huW hcompat₁

/-- **Global codimension-1 extension**: under the hypotheses of
`exists_open_extension_at_specialFiber_generic`, `gK` extends to an `S`-partial map
`Y ⤏_S W` whose domain contains `Y_K` and every generic point of `Y_s` (hence every point of
codimension `≤ 1` in `Y`). -/
theorem exists_sPartialMap_codim1_of_proper_model
    {X : Scheme.{u}} (fX : X ⟶ Spec (.of R)) [IsProper fX]
    (W : X.Opens) (hW : ∀ x : Spec (.of R) ⟶ X, x ≫ fX = 𝟙 _ → x (closedPoint R) ∈ W)
    (hWK : ∀ x : X, fX x ≠ closedPoint R → x ∈ W)
    {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) [Smooth fY]
    (gK : (Over.pullback (Spec.algebraMap R K)).obj (Over.mk fY) ⟶
      (Over.pullback (Spec.algebraMap R K)).obj (Over.mk fX)) :
    ∃ φ : SPartialMap (Over.mk fY) (Over.mk (W.ι ≫ fX)),
      (∀ y : Y, fY y ≠ closedPoint R → y ∈ φ.domain) ∧
      (∀ η : Y, IsGenericPointOfSpecialFiber fY η → η ∈ φ.domain) ∧
      (Over.pullback (Spec.algebraMap R K)).map (Over.homMk φ.domain.ι rfl :
          Over.mk (φ.domain.ι ≫ fY) ⟶ Over.mk fY) ≫ gK =
        (Over.pullback (Spec.algebraMap R K)).map (Over.homMk (φ.hom ≫ W.ι) (by
          rw [Category.assoc]; exact φ.over) : Over.mk (φ.domain.ι ≫ fY) ⟶ Over.mk fX) := by
  have : IsOpenImmersion (genericFiberι R K fY) := isOpenImmersion_genericFiberι R K fY
  let UK : Y.Opens := (genericFiberι R K fY).opensRange; let eK := (genericFiberι R K fY).isoOpensRange
  let hK := IsOpenImmersion.lift W.ι (eK.inv ≫ gK.left ≫ genericFiberι R K fX) fun _ ⟨u, hu⟩ ↦ by
    rw [← hu, Scheme.Opens.range_ι]; apply hWK
    have hm : genericFiberι R K fX (gK.left (eK.inv u)) ∈ Set.range (genericFiberι R K fX) := ⟨_, rfl⟩
    rw [range_genericFiberι_of_isDiscreteValuationRing] at hm; simpa [Scheme.Hom.comp_apply] using hm
  have hhK_ι : hK ≫ W.ι = eK.inv ≫ gK.left ≫ genericFiberι R K fX := IsOpenImmersion.lift_fac ..
  have hhK : hK ≫ W.ι ≫ fX = UK.ι ≫ fY := by
    have hw : gK.left ≫ (genericFiber R K fX).hom = (genericFiber R K fY).hom := Over.w gK
    rw [← Category.assoc, hhK_ι, Category.assoc, Category.assoc, genericFiberι_toBase,
      reassoc_of% hw, ← genericFiberι_toBase, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  have hcompatK : gFMap (K := K) (fB := fY) UK.ι rfl ≫ gK.left ≫ genericFiberι R K fX =
      genericFiberι R K (UK.ι ≫ fY) ≫ hK ≫ W.ι := by
    have he : gFMap (K := K) (fB := fY) UK.ι rfl = genericFiberι R K (UK.ι ≫ fY) ≫ eK.inv := by
      rw [← cancel_mono (genericFiberι R K fY), gFMap_fst (fB := fY) UK.ι rfl, Category.assoc,
        Scheme.Hom.isoOpensRange_inv_comp]
    rw [hhK_ι, he, Category.assoc]
  let I := Option { η : Y // IsGenericPointOfSpecialFiber fY η }
  choose U_η hη_mem h_η hh_η hcompat_η using fun p : { η : Y // IsGenericPointOfSpecialFiber fY η } ↦
    exists_open_extension_at_specialFiber_generic fX W hW fY gK p.2
  let U : I → Y.Opens := Option.rec UK U_η; let h : (i : I) → (U i).toScheme ⟶ W.toScheme := Option.rec hK h_η
  have hh : ∀ i, h i ≫ W.ι ≫ fX = (U i).ι ≫ fY := Option.rec hhK hh_η
  have hcompat : ∀ i, gFMap (K := K) (fB := fY) (U i).ι rfl ≫ gK.left ≫ genericFiberι R K fX =
      genericFiberι R K ((U i).ι ≫ fY) ≫ h i ≫ W.ι := by
    rintro (_ | p); exact hcompatK; exact (pbK_eq_iff fX fY gK _ _).mp (hcompat_η p)
  let D : Y.Opens := ⨆ i, U i
  have hD_K : ∀ y : Y, fY y ≠ closedPoint R → y ∈ D := fun y hy ↦ Opens.mem_iSup.mpr ⟨none, by
    change y ∈ Set.range (genericFiberι R K fY); rwa [range_genericFiberι_of_isDiscreteValuationRing]⟩
  have hD_s : ∀ η : Y, IsGenericPointOfSpecialFiber fY η → η ∈ D := fun η hη ↦ Opens.mem_iSup.mpr ⟨some ⟨η, hη⟩, hη_mem _⟩
  let 𝒰 : D.toScheme.OpenCover :=
    { I₀ := I, X i := (U i).toScheme, f i := Y.homOfLE (le_iSup U i)
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨fun x ↦ by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property; exact ⟨i, ⟨x.val, hi⟩, Subtype.ext (by simp)⟩, inferInstance⟩ }
  let hom : D.toScheme ⟶ W.toScheme := 𝒰.glueMorphisms h fun i j ↦ by
    have hpb := isPullback_opens_inf_le (le_iSup U i) (le_iSup U j)
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_snd_assoc,
      ← cancel_mono W.ι, Category.assoc, Category.assoc]
    refine ext_of_genericFiberι_eq R K (IsFractionRing.injective R K)
      ((U i ⊓ U j).ι ≫ fY) fX (by simp only [Category.assoc, hh, Scheme.homOfLE_ι_assoc]) ?_
    exact (compat_comp gK (u := Y.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) (h := h i ≫ W.ι) (by simp) rfl rfl (by simp) (hcompat i)).symm.trans
      (compat_comp gK (u := Y.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (h := h j ≫ W.ι) (by simp) rfl rfl (by simp) (hcompat j))
  have hover : hom ≫ W.ι ≫ fX = D.ι ≫ fY := 𝒰.hom_ext _ _ fun i ↦ by
    dsimp only [hom]; rw [𝒰.ι_glueMorphisms_assoc, hh i]; simp [𝒰]
  refine ⟨⟨D, isSDense_of_contains_genericFiber_and_specialFiber_generics fY D hD_K hD_s,
    hom, hover⟩, hD_K, hD_s, (pbK_eq_iff fX fY gK _ _).mpr ?_⟩
  dsimp only; let m : (genericFiber R K (D.ι ≫ fY)).left ⟶ UK.toScheme := gFMap (K := K) (fB := fY) D.ι rfl ≫ eK.hom
  have hm : m ≫ Y.homOfLE (le_iSup U none) = genericFiberι R K (D.ι ≫ fY) := by
    rw [← cancel_mono D.ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, gFMap_fst (fB := fY) D.ι rfl]
  rw [← hm, Category.assoc, reassoc_of% (show Y.homOfLE (le_iSup U none) ≫ hom = hK from
    𝒰.ι_glueMorphisms h _ none), hhK_ι]; simp [m]

end Codim1Extension

end Lib.AlgebraicGeometry.Neron.Existence
