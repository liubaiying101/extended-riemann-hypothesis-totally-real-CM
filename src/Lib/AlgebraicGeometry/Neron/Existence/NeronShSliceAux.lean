module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLaw
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Auxiliary Special-Fibre Product Helpers

Internal helpers for `NeronShSlice`:
- `exists_affine_isIntegral_mem_of_smooth`: affine integral open around a generic point of a
  smooth scheme over a field.
- `irreducibleSpace_pullback_specialFiber`: irreducibility of `Os ×_k S.X_s`.
- `specialFiberProdIso`: isomorphism `(Y ×_R X)_s ≅ Y_s ×_k X_s`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

lemma irreducibleComponents_eq_singleton_univ {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] : irreducibleComponents X = {Set.univ} := by
  ext Z; simp only [Set.mem_singleton_iff]
  have hU : IsIrreducible (Set.univ : Set X) := @IrreducibleSpace.isIrreducible_univ X _ _
  exact ⟨fun hZ ↦ Set.Subset.antisymm (Set.subset_univ Z) (hZ.2 hU (Set.subset_univ Z)),
    fun h ↦ h ▸ ⟨hU, fun _ _ _ ↦ Set.subset_univ _⟩⟩

section SliceAux

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

lemma exists_affine_isIntegral_mem_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]
    {x : X} (hx : ∀ y : X, y ⤳ x → y = x) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral U.toScheme := by
  classical
  let i := X.affineCover.idx x
  let V : X.Opens := (X.affineCover.f i).opensRange
  have hxV : x ∈ V := X.affineCover.covers x
  have hV : IsAffineOpen V := AlgebraicGeometry.isAffineOpen_opensRange (X.affineCover.f i)
  let _ : IsAffine V.toScheme := hV
  let B := Γ(V.toScheme, ⊤)
  have hred_V : IsReduced V.toScheme := (V.ι ≫ f).isReduced_of_smooth
  let φ : CommRingCat.of k ⟶ CommRingCat.of B :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ f).appTop
  have hft : RingHom.FiniteType (V.ι ≫ f).appTop.hom :=
    HasRingHomProperty.appTop @LocallyOfFiniteType (V.ι ≫ f) inferInstance
  have hφ_ft : RingHom.FiniteType φ.hom :=
    RingHom.FiniteType.comp hft (RingHom.FiniteType.of_surjective _
      ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective))
  algebraize [φ.hom]
  have : Algebra.FiniteType k B := hφ_ft
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let p : PrimeSpectrum B := V.toScheme.isoSpec.hom ⟨x, hxV⟩
  have hpx : (V.toScheme.isoSpec.inv ≫ V.ι) p = x := by
    rw [Scheme.Hom.comp_apply]
    change V.ι ((V.toScheme.isoSpec.hom ≫ V.toScheme.isoSpec.inv) ⟨x, hxV⟩) = x
    rw [Iso.hom_inv_id]; rfl
  have hp_min : p.asIdeal ∈ minimalPrimes B := by
    refine ⟨⟨p.isPrime, bot_le⟩, fun q hq hqp ↦ ?_⟩
    let q' : PrimeSpectrum B := ⟨q, hq.1⟩
    have hsp : (V.toScheme.isoSpec.inv ≫ V.ι) q' ⤳ x := by
      have hsp0 : q' ⤳ p := (PrimeSpectrum.le_iff_specializes q' p).mp hqp
      exact hpx ▸ hsp0.map (V.toScheme.isoSpec.inv ≫ V.ι).continuous
    have heq := hx _ hsp
    have heq' : q' = p := (V.toScheme.isoSpec.inv ≫ V.ι).isOpenEmbedding.injective (heq.trans hpx.symm)
    exact (congrArg PrimeSpectrum.asIdeal heq').symm.le
  let S_other := minimalPrimes B \ {p.asIdeal}
  have hS_fin : S_other.Finite :=
    (minimalPrimes.finite_of_isNoetherianRing B).subset Set.sdiff_subset
  have hex : ∀ q ∈ S_other, ∃ a : B, a ∈ q ∧ a ∉ p.asIdeal := by
    intro q hq
    by_contra hsub
    push Not at hsub
    exact hq.2 (le_antisymm hsub (hp_min.2 ⟨hq.1.1.1, bot_le⟩ hsub))
  choose a ha_mem ha_nmem using hex
  let h : B := ∏ q ∈ hS_fin.toFinset, if hq : q ∈ S_other then a q hq else 1
  have hh_nmem : h ∉ p.asIdeal := by
    intro hh
    obtain ⟨q, hq, hq_mem⟩ := p.isPrime.prod_mem_iff.mp hh
    have hqS : q ∈ S_other := hS_fin.mem_toFinset.mp hq
    simp only [hqS, ↓reduceDIte] at hq_mem
    exact ha_nmem q hqS hq_mem
  let D : V.toScheme.Opens := V.toScheme.basicOpen h
  have hD_eq : D = V.toScheme.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen h :=
    (Scheme.map_PrimeSpectrum_basicOpen_of_affine V.toScheme h).symm
  have hD_aff : IsAffineOpen D := (isAffineOpen_top V.toScheme).basicOpen h
  let _ : IsAffine D.toScheme := hD_aff
  let j : D.toScheme ⟶ X := D.ι ≫ V.ι
  have : IsOpenImmersion j := inferInstance
  let U : X.Opens := j.opensRange
  let xV : V.toScheme := ⟨x, hxV⟩
  have hxD_mem : xV ∈ D := by rw [hD_eq]; exact hh_nmem
  let xD : D.toScheme := ⟨xV, hxD_mem⟩
  have hxD_gen : ∀ q : D.toScheme, xD ⤳ q := by
    intro q
    let q' : PrimeSpectrum B := V.toScheme.isoSpec.hom q.1
    have hq_prime : q'.asIdeal.IsPrime := q'.isPrime
    obtain ⟨m, hm_min, hm_le⟩ := Ideal.exists_minimalPrimes_le (J := q'.asIdeal) bot_le
    have hq_nmem : h ∉ q'.asIdeal := by
      let q1 : V.toScheme := q.1
      have hq' : q1 ∈ D := q.2
      rw [hD_eq] at hq'
      exact hq'
    have hm_eq : m = p.asIdeal := by
      by_contra hne
      have hmS : m ∈ S_other := ⟨hm_min, hne⟩
      have hh_m : h ∈ m := Ideal.mem_of_dvd m
        (Finset.dvd_prod_of_mem _ (hS_fin.mem_toFinset.mpr hmS))
        (by simp only [hmS, ↓reduceDIte]; exact ha_mem m hmS)
      exact hq_nmem (hm_le hh_m)
    have hle : p.asIdeal ≤ q'.asIdeal := hm_eq ▸ hm_le
    have hsp0 : p ⤳ q' := (PrimeSpectrum.le_iff_specializes p q').mp hle
    have hspV : xV ⤳ q.1 := by
      simpa [p, q', xV] using
        ((Scheme.homeoOfIso V.toScheme.isoSpec).isEmbedding.specializes_iff).mp hsp0
    exact D.ι.isOpenEmbedding.isEmbedding.specializes_iff.mp hspV
  have : IrreducibleSpace D.toScheme :=
    { isPreirreducible_univ := fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ ↦
        ⟨xD, trivial, (hxD_gen a).mem_open hu ha, (hxD_gen b).mem_open hv hb⟩
      toNonempty := ⟨xD⟩ }
  have : IsReduced D.toScheme := isReduced_of_isOpenImmersion D.ι
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion j.isoOpensRange.symm.hom
  have : IrreducibleSpace U.toScheme :=
    (Scheme.homeoOfIso j.isoOpensRange).irreducibleSpace_iff.mp inferInstance
  refine ⟨U, ⟨xD, rfl⟩, AlgebraicGeometry.isAffineOpen_opensRange j,
    isIntegral_of_irreducibleSpace_of_isReduced U.toScheme⟩

lemma irreducibleSpace_pullback_specialFiber (S : StrictLawModelData R K A)
    {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) {Os : (TauCeti.specialFiber R fY).left.Opens}
    (hOs_aff : IsAffineOpen Os) (hOs_int : IsIntegral Os.toScheme)
    (hne : Nonempty
      (pullback (Os.ι ≫ (TauCeti.specialFiber R fY).hom)
        (TauCeti.specialFiber R S.X.hom).hom : Scheme.{u})) :
    IrreducibleSpace
      (pullback (Os.ι ≫ (TauCeti.specialFiber R fY).hom)
        (TauCeti.specialFiber R S.X.hom).hom : Scheme.{u}) := by
  let k := ResidueField R
  have : IsSepClosed k := TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  let Xs := (TauCeti.specialFiber R S.X.hom).left
  let fYs : Os.toScheme ⟶ Spec (.of k) := Os.ι ≫ (TauCeti.specialFiber R fY).hom
  let fXs : Xs ⟶ Spec (.of k) := (TauCeti.specialFiber R S.X.hom).hom
  have : IsAffine Os.toScheme := hOs_aff
  let φ : CommRingCat.of k ⟶ Γ(Os.toScheme, ⊤) :=
    Spec.preimage (Os.toScheme.isoSpec.inv ≫ fYs)
  algebraize [φ.hom]
  have : IsDomain Γ(Os.toScheme, ⊤) :=
    (AlgebraicGeometry.affine_isIntegral_iff Γ(Os.toScheme, ⊤)).mp
      (isIntegral_of_isOpenImmersion Os.toScheme.isoSpec.inv)
  have : IrreducibleSpace (PrimeSpectrum Γ(Os.toScheme, ⊤)) := inferInstance
  have heOs_inv : Os.toScheme.isoSpec.inv ≫ fYs = Spec.map φ :=
    (Spec.map_preimage _).symm
  let P_Os : Scheme.{u} := pullback fYs fXs
  have hpb : IsPullback (pullback.snd fYs fXs) (pullback.fst fYs fXs ≫ Os.toScheme.isoSpec.hom)
      fXs (Spec.map φ) :=
    (IsPullback.of_hasPullback fYs fXs).flip.of_iso
      (Iso.refl P_Os) (Iso.refl Xs) Os.toScheme.isoSpec (Iso.refl (Spec (.of k)))
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Category.id_comp])
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Category.comp_id, ← heOs_inv, Iso.hom_inv_id_assoc])
  have hbij := TauCeti.AlgebraicGeometry.bijOn_preimage_irreducibleComponents_of_isSepClosed
    (K := k) (M := Γ(Os.toScheme, ⊤)) hpb
  have huniv : (Set.univ : Set P_Os) ∈ irreducibleComponents P_Os := by
    have : IrreducibleSpace Xs := S.irreducible_specialFiber
    have hmem : (Set.univ : Set Xs) ∈ irreducibleComponents Xs := by
      rw [irreducibleComponents_eq_singleton_univ]; rfl
    exact Set.preimage_univ ▸ hbij.mapsTo hmem
  exact @IrreducibleSpace.mk P_Os _ ⟨huniv.1.isPreirreducible⟩ hne

def specialFiberProdIso {Y X : Scheme.{u}} (fY : Y ⟶ Spec (.of R))
    (fX : X ⟶ Spec (.of R)) :
    (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).left ≅
      pullback (TauCeti.specialFiber R fY).hom (TauCeti.specialFiber R fX).hom :=
  let P := pullback fY fX
  let Ps := (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).left
  let Ys := (TauCeti.specialFiber R fY).left
  let Xs := (TauCeti.specialFiber R fX).left
  let sfP : Ps ⟶ P := TauCeti.specialFiberι R _
  let sfY : Ys ⟶ Y := TauCeti.specialFiberι R fY
  let sfX : Xs ⟶ X := TauCeti.specialFiberι R fX
  let pY : Ps ⟶ Ys := pullback.lift (sfP ≫ pullback.fst fY fX)
    (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom
    (by rw [Category.assoc]; exact TauCeti.specialFiberι_toBase R _)
  let pX : Ps ⟶ Xs := pullback.lift (sfP ≫ pullback.snd fY fX)
    (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom
    (by
      rw [Category.assoc]
      change sfP ≫ pullback.snd fY fX ≫ fX = _
      rw [← pullback.condition, ← Category.assoc, Category.assoc sfP]
      exact TauCeti.specialFiberι_toBase R _)
  have hpY_hom : pY ≫ (TauCeti.specialFiber R fY).hom =
      (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom := by
    change pY ≫ pullback.snd _ _ = pullback.snd _ _
    exact pullback.lift_snd _ _ _
  have hpX_hom : pX ≫ (TauCeti.specialFiber R fX).hom =
      (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom := by
    change pX ≫ pullback.snd _ _ = pullback.snd _ _
    exact pullback.lift_snd _ _ _
  let hom : Ps ⟶ pullback (TauCeti.specialFiber R fY).hom (TauCeti.specialFiber R fX).hom :=
    pullback.lift pY pX (hpY_hom.trans hpX_hom.symm)
  let Q := pullback (TauCeti.specialFiber R fY).hom (TauCeti.specialFiber R fX).hom
  let qP : Q ⟶ P := pullback.lift (pullback.fst _ _ ≫ sfY) (pullback.snd _ _ ≫ sfX) (by
    rw [Category.assoc, Category.assoc, TauCeti.specialFiberι_toBase,
      TauCeti.specialFiberι_toBase, pullback.condition_assoc])
  let inv : Q ⟶ Ps := pullback.lift qP (pullback.fst _ _ ≫ (TauCeti.specialFiber R fY).hom) (by
    change qP ≫ pullback.fst fY fX ≫ fY = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, TauCeti.specialFiberι_toBase]
    rfl)
  have hinv_sfP : inv ≫ sfP = qP := pullback.lift_fst _ _ _
  have hinv_hom : inv ≫ (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom =
      pullback.fst _ _ ≫ (TauCeti.specialFiber R fY).hom := pullback.lift_snd _ _ _
  have hhom_pY : hom ≫ pullback.fst _ _ = pY := pullback.lift_fst _ _ _
  have hhom_pX : hom ≫ pullback.snd _ _ = pX := pullback.lift_snd _ _ _
  have hpY_sfY : pY ≫ sfY = sfP ≫ pullback.fst fY fX := pullback.lift_fst _ _ _
  have hpX_sfX : pX ≫ sfX = sfP ≫ pullback.snd fY fX := pullback.lift_fst _ _ _
  { hom := hom, inv := inv
    hom_inv_id := by
      apply pullback.hom_ext
      · change hom ≫ inv ≫ sfP = 𝟙 Ps ≫ sfP
        rw [hinv_sfP, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc hom, hhom_pY, hpY_sfY]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc hom, hhom_pX, hpX_sfX]
      · change hom ≫ inv ≫ (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom =
            𝟙 Ps ≫ (TauCeti.specialFiber R (pullback.fst fY fX ≫ fY)).hom
        rw [hinv_hom, ← Category.assoc hom, hhom_pY, hpY_hom, Category.id_comp]
    inv_hom_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, hhom_pY, Category.id_comp]
        apply pullback.hom_ext
        · change inv ≫ pY ≫ sfY = pullback.fst _ _ ≫ sfY
          rw [hpY_sfY, ← Category.assoc inv, hinv_sfP, pullback.lift_fst]
        · change inv ≫ pY ≫ (TauCeti.specialFiber R fY).hom =
              pullback.fst _ _ ≫ (TauCeti.specialFiber R fY).hom
          rw [hpY_hom, hinv_hom]
      · rw [Category.assoc, hhom_pX, Category.id_comp]
        apply pullback.hom_ext
        · change inv ≫ pX ≫ sfX = pullback.snd _ _ ≫ sfX
          rw [hpX_sfX, ← Category.assoc inv, hinv_sfP, pullback.lift_snd]
        · change inv ≫ pX ≫ (TauCeti.specialFiber R fX).hom =
              pullback.snd _ _ ≫ (TauCeti.specialFiber R fX).hom
          rw [hpX_hom, hinv_hom, pullback.condition] }

end SliceAux

end Lib.AlgebraicGeometry.Neron.Existence
