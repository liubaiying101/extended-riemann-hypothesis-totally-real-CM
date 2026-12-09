module

public import Lib.AlgebraicGeometry.Neron.Existence.SmoothLocusCriteria
import TauCeti.RingTheory.DiscreteValuationRing.Length

/-!
# Néron Defect of Sections over a Discrete Valuation Ring (BLR §3.3)

For a scheme `X` locally of finite presentation over a DVR `R` and a section `a : Spec R ⟶ X`,
defines the **Néron defect ideal** `neronDefectIdeal R X d a : Ideal R` as the pullback of the
`d`-th differential Fitting ideal sheaf `diffFittingIdeal R X d` along `a`, and the **Néron
defect** `neronDefect R X d a : ℕ∞ := Module.length R (R ⧸ neronDefectIdeal R X d a)`.

Proves (BLR §3.3 Lemmas 2–4):
- `neronDefect R X d a = 0 ↔ a (closedPoint R) ∈ smoothLocusOfDim R X d` when `a_K` lies in
  `smoothLocusOfDim R X d`;
- finiteness `neronDefect R X d a ≠ ⊤` whenever `a_K ∈ smoothLocusOfDim R X d`, and a uniform
  finite upper bound `c : ℕ` across all sections when `X` is quasi-compact with smooth generic
  fibre of relative dimension `d`;
- affine computation `neronDefectIdeal R X d a = Fitt_d(R ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])` on any
  affine open `U` containing `a (closedPoint R)`, and invariance under morphisms that are
  isomorphisms near `a (closedPoint R)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section Definition

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- The **Néron defect ideal** of a section `a : Spec R ⟶ X` at relative dimension `d`: the
ideal of `R` obtained by pulling back `diffFittingIdeal R X d` along `a`. -/
def neronDefectIdeal (d : ℕ) (a : Spec (.of R) ⟶ X) : Ideal R :=
  (((diffFittingIdeal R X d).comap a).ideal ⟨⊤, isAffineOpen_top _⟩).map
    (Scheme.ΓSpecIso (.of R)).hom.hom

/-- The **Néron defect** `δ(a) ∈ ℕ∞` (BLR §3.3 Def. 1): the `R`-length of
`R ⧸ neronDefectIdeal R X d a`. -/
def neronDefect (d : ℕ) (a : Spec (.of R) ⟶ X) : ℕ∞ :=
  Module.length R (R ⧸ neronDefectIdeal R X d a)

end Definition

section BasicProperties

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- The Néron defect vanishes iff the defect ideal is `⊤`. -/
theorem neronDefect_eq_zero_iff (d : ℕ) (a : Spec (.of R) ⟶ X) :
    neronDefect R X d a = 0 ↔ neronDefectIdeal R X d a = ⊤ := by
  let _ := ‹IsDomain R›; let _ := ‹IsDiscreteValuationRing R›
  rw [neronDefect, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]

/-- The defect ideal is `⊤` iff the closed point of `a` avoids the support of
`diffFittingIdeal R X d`. -/
theorem neronDefectIdeal_eq_top_iff_not_mem_support (d : ℕ) (a : Spec (.of R) ⟶ X) :
    neronDefectIdeal R X d a = ⊤ ↔ a (closedPoint R) ∉ (diffFittingIdeal R X d).support := by
  let _ := ‹IsDomain R›; let _ := ‹IsDiscreteValuationRing R›
  let I := (diffFittingIdeal R X d).comap a
  have h1 : neronDefectIdeal R X d a = ⊤ ↔ I.ideal ⟨⊤, isAffineOpen_top _⟩ = ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [neronDefectIdeal, I, h, Ideal.map_top]⟩
    have := congrArg (Ideal.map (Scheme.ΓSpecIso (.of R)).inv.hom) h
    rwa [neronDefectIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
      CommRingCat.hom_id, Ideal.map_id, Ideal.map_top] at this
  have h2 : I.ideal ⟨⊤, isAffineOpen_top _⟩ = ⊤ ↔ I = ⊤ :=
    ⟨fun h ↦ Scheme.IdealSheafData.ext_of_isAffine (by simpa using h), fun h ↦ by simp [h]⟩
  have h3 : I = ⊤ ↔ closedPoint R ∉ I.support := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    refine ⟨fun h ↦ by rw [h]; exact Set.notMem_empty _, fun h ↦ eq_bot_iff.mpr fun y hy ↦ ?_⟩
    exact absurd (I.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy)
      (specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint y))) h
  exact (h1.trans (h2.trans h3)).trans (by rw [Scheme.IdealSheafData.support_comap]; rfl)

/-- **Smoothness criterion via Néron defect** (BLR §3.3 Lemma 2): when `a_K` lies in
`smoothLocusOfDim R X d`, the closed point `a(s)` lies in `smoothLocusOfDim R X d` iff
`neronDefect R X d a = 0`. -/
theorem neronDefect_eq_zero_iff_mem_smoothLocusOfDim (d : ℕ)
    (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    (hgen : a (genericPoint (Spec (.of R))) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d) :
    neronDefect R X d a = 0 ↔
      a (closedPoint R) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d := by
  rw [neronDefect_eq_zero_iff, neronDefectIdeal_eq_top_iff_not_mem_support,
    ← mem_smoothLocusOfDim_iff_not_mem_support_diffFittingIdeal_of_section X d a ha hgen]

/-- On any affine open `U` of `X` containing `a (closedPoint R)`, the section `a` factors
through `U` and its defect ideal is the image of `(diffFittingIdeal R X d).ideal U` under the
resulting ring map `Γ(X, U) → R`. -/
theorem neronDefectIdeal_eq_map_affine (d : ℕ) (a : Spec (.of R) ⟶ X)
    {U : X.affineOpens} (hU : a (closedPoint R) ∈ U.val) :
    neronDefectIdeal R X d a =
      ((diffFittingIdeal R X d).ideal U).map
        ((a.appLE U.val ⊤ (fun x _ ↦
          ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.val.isOpen hU)) ≫
            (Scheme.ΓSpecIso (.of R)).hom).hom := by
  let _ := ‹IsDomain R›; let _ := ‹IsDiscreteValuationRing R›
  have hmem : (⊤ : (Spec (.of R)).Opens) ≤ a ⁻¹ᵁ U.val := fun x _ ↦
    ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.val.isOpen hU
  let a' : Spec (.of R) ⟶ U.val.toScheme :=
    IsOpenImmersion.lift U.val.ι a fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Scheme.Opens.range_ι]
      exact hmem trivial
  have ha' : a' ≫ U.val.ι = a := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine U.val.toScheme := U.property
  let J := (diffFittingIdeal R X d).comap U.val.ι
  have hJ : J = Scheme.IdealSheafData.ofIdealTop (J.ideal ⟨⊤, isAffineOpen_top _⟩) :=
    (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply J).symm
  have hJtop : J.ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((diffFittingIdeal R X d).ideal U).map U.val.topIso.inv.hom := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
    change ((diffFittingIdeal R X d).ideal ⟨U.val.ι ''ᵁ ⊤, _⟩).comap (RingHom.id _) = _
    rw [Ideal.comap_id]
    refine ((diffFittingIdeal R X d).map_ideal (U := ⟨U.val.ι ''ᵁ ⊤, _⟩) (V := U)
      U.val.ι_image_top.le).symm.trans ?_
    congr 2
  have htop : ((diffFittingIdeal R X d).comap a).ideal ⟨⊤, isAffineOpen_top _⟩ =
      ((diffFittingIdeal R X d).ideal U).map (U.val.topIso.inv ≫ a'.appLE ⊤ ⊤ le_top).hom := by
    rw [← ha', Scheme.IdealSheafData.comap_comp]
    change (J.comap a').ideal ⟨⊤, isAffineOpen_top _⟩ = _
    conv_lhs => rw [hJ, Scheme.IdealSheafData.comap_ofIdealTop]
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp]
    change (J.ideal ⟨⊤, isAffineOpen_top _⟩).map (a'.appLE ⊤ ⊤ le_top).hom = _
    rw [hJtop, Ideal.map_map, ← CommRingCat.hom_comp]
  have happ : U.val.topIso.inv ≫ a'.appLE ⊤ ⊤ le_top = a.appLE U.val ⊤ hmem := by
    have h1 : U.val.ι.appLE U.val ⊤ (by simp) = U.val.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 2
    rw [← h1]
    refine (Scheme.Hom.appLE_comp_appLE a' U.val.ι U.val ⊤ ⊤ (by simp) le_top).trans ?_
    rw [Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.Hom.congr_app ha' U.val, Category.assoc,
      ← Functor.map_comp, ← op_comp]
    congr 3
  rw [neronDefectIdeal, htop, happ, Ideal.map_map, ← CommRingCat.hom_comp]

/-- Over an affine open `U` containing `a (closedPoint R)`, the defect ideal equals
`Fitt_d(R ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])`. -/
theorem neronDefectIdeal_eq_fittingIdeal_baseChange (d : ℕ) (a : Spec (.of R) ⟶ X)
    (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)))
    {U : X.affineOpens} (hU : a (closedPoint R) ∈ U.val) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
    letI φ : Γ(X, U) →+* R :=
      ((a.appLE U.val ⊤ (fun x _ ↦
        ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.val.isOpen hU)) ≫
          (Scheme.ΓSpecIso (.of R)).hom).hom
    letI : Algebra Γ(X, U) R := φ.toAlgebra
    haveI : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄R] :=
      haveI := TauCeti.AlgebraicGeometry.finite_relativeDifferentials_sections R X U
      Module.Finite.equiv (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).symm
    neronDefectIdeal R X d a = TauCeti.fittingIdeal R (TensorProduct Γ(X, U) R Ω[Γ(X, U)⁄R]) d := by
  let _ := ha
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let φ : Γ(X, U) →+* R :=
    ((a.appLE U.val ⊤ (fun x _ ↦
      ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.val.isOpen hU)) ≫
        (Scheme.ΓSpecIso (.of R)).hom).hom
  let : Algebra Γ(X, U) R := φ.toAlgebra
  have := TauCeti.AlgebraicGeometry.finite_relativeDifferentials_sections R X U
  have : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄R] :=
    .equiv (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U).symm
  rw [neronDefectIdeal_eq_map_affine d a hU, diffFittingIdeal_ideal_eq_fittingIdeal_kaehler,
    TauCeti.fittingIdeal_baseChange]
  rfl

/-- If `π ^ c ∈ neronDefectIdeal R X d a` for a uniformizer `π`, then `neronDefect R X d a ≤ c`. -/
theorem neronDefect_le_of_pow_mem_ideal (d : ℕ) (a : Spec (.of R) ⟶ X)
    {π : R} (hπ : Irreducible π) {c : ℕ} (hc : π ^ c ∈ neronDefectIdeal R X d a) :
    neronDefect R X d a ≤ c :=
  IsDiscreteValuationRing.length_quotient_le_of_pow_mul_mem hπ isUnit_one (by simpa using hc)

/-- The Néron defect of a section whose generic point lies in `smoothLocusOfDim R X d` is finite
(equivalently, `neronDefectIdeal R X d a ≠ ⊥`). -/
theorem neronDefect_ne_top_of_mem_smoothLocusOfDim_genericPoint (d : ℕ)
    (a : Spec (.of R) ⟶ X)
    (hgen : a (genericPoint (Spec (.of R))) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d) :
    neronDefect R X d a ≠ ⊤ := by
  have hnot := not_mem_support_diffFittingIdeal_of_mem_smoothLocusOfDim hgen
  have hne : neronDefectIdeal R X d a ≠ ⊥ := fun hbot ↦ by
    have htop : ((diffFittingIdeal R X d).comap a).ideal ⟨⊤, isAffineOpen_top _⟩ = ⊥ := by
      have := congrArg (Ideal.map (Scheme.ΓSpecIso (.of R)).inv.hom) hbot
      rwa [neronDefectIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
        CommRingCat.hom_id, Ideal.map_id, Ideal.map_bot] at this
    have hbot' : (diffFittingIdeal R X d).comap a = ⊥ :=
      Scheme.IdealSheafData.ext_of_isAffine (by simpa using htop)
    have hmem : genericPoint (Spec (.of R)) ∈ ((diffFittingIdeal R X d).comap a).support := by
      rw [hbot', Scheme.IdealSheafData.support_bot]; trivial
    rw [Scheme.IdealSheafData.support_comap] at hmem
    exact hnot hmem
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hπ
  have hle := neronDefect_le_of_pow_mem_ideal d a hπ (hn ▸ Ideal.subset_span rfl)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle

/-- **Uniform defect bound** (BLR §3.3): on a quasi-compact `R`-scheme `X` locally of finite
presentation with generic fibre smooth of relative dimension `d`, there is a finite bound
`c : ℕ` on `neronDefect R X d a` valid for every section `a : Spec R ⟶ X`. -/
theorem exists_forall_neronDefect_le {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [QuasiCompact (X ↘ Spec (.of R))] (d : ℕ)
    [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] :
    ∃ c : ℕ, ∀ (a : Spec (.of R) ⟶ X), a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) →
      neronDefect R X d a ≤ c := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨c, hc⟩ :=
    exists_pow_mem_diffFittingIdeal_of_smoothOfRelativeDimension_genericFiber X d hπ (K := K)
  refine ⟨c, fun a ha ↦ ?_⟩
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (a (closedPoint R))))
  have hmem : (⊤ : (Spec (.of R)).Opens) ≤ a ⁻¹ᵁ U.val := fun x _ ↦
    ((IsLocalRing.specializes_closedPoint x).map a.continuous).mem_open U.val.isOpen hU
  refine neronDefect_le_of_pow_mem_ideal d a hπ ?_
  rw [neronDefectIdeal_eq_map_affine d a hU]
  have hcomp : ((X.baseRingToStructurePresheaf R).app (op U.val) ≫
      a.appLE U.val ⊤ hmem ≫ (Scheme.ΓSpecIso (.of R)).hom) = 𝟙 (CommRingCat.of R) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
    have happ : (X ↘ Spec (.of R)).appLE ⊤ U.val le_top ≫ a.appLE U.val ⊤ hmem =
        (a ≫ (X ↘ Spec (.of R))).appLE ⊤ ⊤ (by simp) :=
      Scheme.Hom.appLE_comp_appLE a (X ↘ Spec (.of R)) ⊤ U.val ⊤ le_top hmem
    rw [← Category.assoc ((X ↘ Spec (.of R)).appLE ⊤ U.val le_top), happ, ha]
    simp [Scheme.Hom.appLE]
  have hπc : π ^ c = ((a.appLE U.val ⊤ hmem ≫ (Scheme.ΓSpecIso (.of R)).hom).hom)
      (((X.baseRingToStructurePresheaf R).app (op U.val)).hom (π ^ c)) :=
    (ConcreteCategory.congr_hom hcomp (π ^ c)).symm
  rw [hπc]
  exact Ideal.mem_map_of_mem _ (hc U)

/-- The Néron defect is invariant under pulling back along an open immersion over `Spec R`. -/
theorem neronDefect_comp_isOpenImmersion {U : Scheme.{u}} [U.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (U ↘ Spec (.of R))] (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] (d : ℕ) (a : Spec (.of R) ⟶ U) :
    neronDefect R X d (a ≫ j) = neronDefect R U d a := by
  let _ := ‹IsDomain R›; let _ := ‹IsDiscreteValuationRing R›
  have h : (diffFittingIdeal R X d).comap (a ≫ j) = (diffFittingIdeal R U d).comap a := by
    rw [Scheme.IdealSheafData.comap_comp, comap_diffFittingIdeal_of_isOpenImmersion]
  have hid : neronDefectIdeal R X d (a ≫ j) = neronDefectIdeal R U d a := by
    dsimp only [neronDefectIdeal]
    rw [h]
  exact congrArg (fun I : Ideal R ↦ Module.length R (R ⧸ I)) hid

/-- If `g : X' ⟶ X` over `Spec R` is an isomorphism over an open `W ⊆ X` containing
`a (closedPoint R)`, then any lifted section `a' : Spec R ⟶ X'` with `a' ≫ g = a` has the
same Néron defect as `a`. -/
theorem neronDefect_eq_of_isIso_morphismRestrict {X' : Scheme.{u}} [X'.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X' ↘ Spec (.of R))] (g : X' ⟶ X) [g.IsOver (Spec (.of R))]
    (W : X.Opens) [IsIso (g ∣_ W)] (d : ℕ) (a' : Spec (.of R) ⟶ X')
    (hW : g (a' (closedPoint R)) ∈ W) :
    neronDefect R X' d a' = neronDefect R X d (a' ≫ g) := by
  let _ := ‹IsDomain R›; let _ := ‹IsDiscreteValuationRing R›
  let W' : X'.Opens := g ⁻¹ᵁ W
  have hmem : (⊤ : (Spec (.of R)).Opens) ≤ a' ⁻¹ᵁ W' := fun x _ ↦
    ((IsLocalRing.specializes_closedPoint x).map a'.continuous).mem_open W'.isOpen hW
  let a₀ : Spec (.of R) ⟶ W'.toScheme :=
    IsOpenImmersion.lift W'.ι a' fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Scheme.Opens.range_ι]
      exact hmem trivial
  have ha₀ : a₀ ≫ W'.ι = a' := IsOpenImmersion.lift_fac _ _ _
  have : LocallyOfFinitePresentation (W'.toScheme ↘ Spec (.of R)) :=
    MorphismProperty.comp_mem _ W'.ι (X' ↘ Spec (.of R)) inferInstance inferInstance
  have : LocallyOfFinitePresentation (W.toScheme ↘ Spec (.of R)) :=
    MorphismProperty.comp_mem _ W.ι (X ↘ Spec (.of R)) inferInstance inferInstance
  have : (g ∣_ W).IsOver (Spec (.of R)) := ⟨by
    change (g ∣_ W) ≫ W.ι ≫ (X ↘ Spec (.of R)) = W'.ι ≫ (X' ↘ Spec (.of R))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over]⟩
  rw [← ha₀, neronDefect_comp_isOpenImmersion W'.ι d a₀, Category.assoc,
    ← morphismRestrict_ι, ← Category.assoc,
    neronDefect_comp_isOpenImmersion W.ι d (a₀ ≫ (g ∣_ W)),
    neronDefect_comp_isOpenImmersion (g ∣_ W) d a₀]

end BasicProperties

end Lib.AlgebraicGeometry.Neron.Existence
