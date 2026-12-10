module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.RingTheory.StrictHenselization.Local
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.StrictHenselization.Henselian

/-!
# DVR and Strict-Henselization Setup for Néron Model Existence

Collects the base-ring and scheme-level primitives over a (strictly) henselian discrete valuation
ring used throughout the BLR construction of Néron models:
- strict henselianity (`TauCeti.IsStrictlyHenselianLocalRing`) of
  `TauCeti.StrictHenselization.algebra V Ω` for any local ring `V` and any algebraically closed
  target field `Ω` (without requiring the residue field of `V` to be perfect);
- DVR `Spec.algebraMap R K` open-immersion, localization-away-from-uniformizer, and fibre
  identifications;
- scheme-level smooth Hensel lifting over any henselian local ring (`BLR §2.3/5`), and density
  of section reductions in the special fibre over a strictly henselian local ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Polynomial

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. Strict henselization of a local ring / DVR into an algebraically closed field -/

/-- The canonical map from a local ring to the algebraic closure of its residue field is local. -/
theorem isLocalHom_algebraMap_algebraicClosure_residueField (V : Type u) [CommRing V]
    [IsLocalRing V] :
    letI : Algebra V (AlgebraicClosure (ResidueField V)) :=
      Algebra.compHom (AlgebraicClosure (ResidueField V)) (algebraMap V (ResidueField V))
    IsLocalHom (algebraMap V (AlgebraicClosure (ResidueField V))) := by
  let : Algebra V (AlgebraicClosure (ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (ResidueField V)) (algebraMap V (ResidueField V))
  refine ⟨fun x hx ↦ by_contra fun hnu ↦ hx.ne_zero ?_⟩
  have hres : algebraMap V (ResidueField V) x = 0 := by
    rw [ResidueField.algebraMap_eq, ← RingHom.mem_ker, ker_residue, mem_maximalIdeal]
    exact hnu
  change algebraMap (ResidueField V) (AlgebraicClosure (ResidueField V))
    (algebraMap V (ResidueField V) x) = 0
  rw [hres, map_zero]

/-- For any local ring `V` and algebraically closed field `Ω` with a local `V`-algebra structure,
the residue field of `TauCeti.StrictHenselization.algebra V Ω` is separably closed. -/
theorem isSepClosed_residueField_strictHenselization (V Ω : Type u) [CommRing V] [IsLocalRing V]
    [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)] :
    IsSepClosed (ResidueField (TauCeti.StrictHenselization.algebra V Ω)) := by
  classical
  let S := TauCeti.StrictHenselization.algebra V Ω
  refine IsSepClosed.of_exists_root (ResidueField S) fun p hp_monic hp_irr hp_sep ↦ ?_
  let ι : ResidueField S →+* Ω :=
    Ideal.Quotient.lift (maximalIdeal S) (TauCeti.StrictHenselization.toTarget V Ω).toRingHom
      fun x hx ↦ RingHom.mem_ker.mp
        ((TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal V Ω).symm ▸ hx)
  have hdeg : (p.map ι).degree ≠ 0 := by
    rw [degree_map_eq_of_injective ι.injective]
    exact hp_irr.degree_pos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (p.map ι) hdeg
  obtain ⟨u, v, huv⟩ := hp_sep.map (f := ι)
  have hderiv : (p.map ι).derivative.eval α ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval α) huv
    rw [eval_add, eval_mul, eval_mul, hα.eq_zero, h0, mul_zero, mul_zero, zero_add, eval_one] at h1
    exact zero_ne_one h1
  obtain ⟨f, hf_map, -, hf_monic⟩ :=
    lifts_and_natDegree_eq_and_monic (map_surjective (residue S) residue_surjective p) hp_monic
  have hf_toTarget : f.map (TauCeti.StrictHenselization.toTarget V Ω).toRingHom = p.map ι := by
    have hcomp : (TauCeti.StrictHenselization.toTarget V Ω).toRingHom = ι.comp (residue S) := by
      ext x
      rfl
    rw [hcomp, ← Polynomial.map_map, hf_map]
  obtain ⟨B, b, hb⟩ := TauCeti.StrictHenselization.exists_stage_family V Ω
    (fun j : Fin f.natDegree ↦ f.coeff j)
  let g : Polynomial B.obj.left := TauCeti.Polynomial.monicOfCoeff b
  have hg : g.Monic := TauCeti.Polynomial.monic_monicOfCoeff b
  have hgf : g.map (TauCeti.StrictHenselization.stage V Ω B).toRingHom = f := by
    simpa only [g, TauCeti.Polynomial.map_monicOfCoeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, hb] using TauCeti.Polynomial.monicOfCoeff_coeff hf_monic rfl
  have hread (q : Polynomial B.obj.left) :
      (q.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩).down =
        ((q.map (TauCeti.StrictHenselization.stage V Ω B).toRingHom).map
          (TauCeti.StrictHenselization.toTarget V Ω).toRingHom).eval α := by
    have hpt : (ULift.ringEquiv (R := Ω)).toRingHom.comp B.obj.hom.hom.toRingHom =
        (TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp
          (TauCeti.StrictHenselization.stage V Ω B).toRingHom := by
      ext x
      exact ((TauCeti.StrictHenselization.toTarget_stage_apply V Ω B x).trans
        (TauCeti.StrictHenselization.Neighbourhood.point_apply B x)).symm
    change (ULift.ringEquiv (R := Ω)).toRingHom (q.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩) = _
    rw [Polynomial.hom_eval₂, hpt, ← Polynomial.eval₂_map, Polynomial.eval_map]
    rfl
  have hroot : g.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩ = 0 := by
    apply ULift.ext
    rw [hread, hgf, hf_toTarget]
    exact hα
  have hunit : IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩) := by
    have hdown : IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩).down := by
      rw [hread, ← derivative_map, hgf, ← derivative_map, hf_toTarget]
      exact isUnit_iff_ne_zero.mpr hderiv
    exact (MulEquiv.isUnit_map (ULift.ringEquiv (R := Ω))).mp hdown
  obtain ⟨C, φ, c, hc, _⟩ :=
    B.exists_refinement_isRoot V Ω g hg ⟨α⟩ hroot hunit
  refine ⟨residue S (TauCeti.StrictHenselization.stage V Ω C c), ?_⟩
  have hφ : (TauCeti.StrictHenselization.stage V Ω C).toRingHom.comp φ.hom.left.hom.toRingHom =
      (TauCeti.StrictHenselization.stage V Ω B).toRingHom := by
    ext y
    exact TauCeti.StrictHenselization.stage_hom_apply V Ω φ y
  have hfroot : f.IsRoot (TauCeti.StrictHenselization.stage V Ω C c) := by
    have h := hc.map (TauCeti.StrictHenselization.stage V Ω C).toRingHom
    rw [Polynomial.map_map, hφ, hgf] at h
    exact h
  rw [← hf_map, eval_map, eval₂_at_apply, hfroot, map_zero]

/-- For any local ring `V` and algebraically closed field `Ω` with a local `V`-algebra structure,
`TauCeti.StrictHenselization.algebra V Ω` is a strictly henselian local ring. -/
theorem isStrictlyHenselianLocalRing_strictHenselization (V Ω : Type u) [CommRing V] [IsLocalRing V]
    [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)] :
    TauCeti.IsStrictlyHenselianLocalRing (TauCeti.StrictHenselization.algebra V Ω) :=
  ⟨isSepClosed_residueField_strictHenselization V Ω⟩

/-! ### 2. Discrete valuation ring scheme primitives -/

section DVR

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- For a DVR `R` with uniformizer `π`, its fraction field `K` is the localization away from `π`. -/
theorem isLocalization_away_fractionRing_of_irreducible {π : R} (hπ : Irreducible π) :
    IsLocalization.Away π K :=
  hπ.isLocalizationAway_fractionRing

/-- `Spec.algebraMap R K : Spec K ⟶ Spec R` is an open immersion for a DVR `R`. -/
instance isOpenImmersion_specAlgebraMap : IsOpenImmersion (Spec.algebraMap R K) :=
  TauCeti.isOpenImmersion_Spec_map_fractionRing R K

/-- The open range of `Spec.algebraMap R K` is the basic open of any uniformizer `π`. -/
theorem opensRange_specAlgebraMap_eq_basicOpen {π : R} (hπ : Irreducible π) :
    (Spec.algebraMap R K).opensRange = PrimeSpectrum.basicOpen π := by
  have : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range K π)

/-- A point of `Spec R` lies in the open range of `Spec K` iff it is not the closed point. -/
theorem mem_opensRange_specAlgebraMap_iff (x : Spec (.of R)) :
    x ∈ (Spec.algebraMap R K).opensRange ↔ x ≠ closedPoint R := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [opensRange_specAlgebraMap_eq_basicOpen R K hπ]
  change π ∉ x.asIdeal ↔ x ≠ closedPoint R
  rw [not_iff_not]
  refine ⟨fun hmem ↦ PrimeSpectrum.ext ?_, fun hxeq ↦ ?_⟩
  · exact le_antisymm (le_maximalIdeal x.isPrime.ne_top) (by
      change maximalIdeal R ≤ x.asIdeal
      rw [hπ.maximalIdeal_eq]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  · have hxid : x.asIdeal = maximalIdeal R := by rw [hxeq]; rfl
    rw [hxid, hπ.maximalIdeal_eq]
    exact Ideal.subset_span rfl

/-- Every point of `Spec R` is either the closed point or lies in the image of `Spec K`. -/
theorem eq_closedPoint_or_mem_opensRange_specAlgebraMap (x : Spec (.of R)) :
    x = closedPoint R ∨ x ∈ (Spec.algebraMap R K).opensRange := by
  rw [mem_opensRange_specAlgebraMap_iff]
  exact eq_or_ne x (closedPoint R)

/-- The generic point of `Spec R` is the image of the unique point of `Spec K`. -/
theorem genericPoint_spec_eq_specAlgebraMap :
    genericPoint (Spec (.of R)) = Spec.algebraMap R K (closedPoint K) := by
  have _ := IsDiscreteValuationRing.not_a_field R
  apply PrimeSpectrum.ext
  rw [show (genericPoint (Spec (.of R))).asIdeal = ⊥ from
    congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R))]
  change ⊥ = Ideal.comap (algebraMap R K) (closedPoint K).asIdeal
  rw [show (closedPoint K).asIdeal = maximalIdeal K from rfl, maximalIdeal_eq_bot,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]

end DVR

/-! ### 3. Scheme-level smooth Hensel lifting (BLR §2.3/5) -/

section HenselLift

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

/-- **Scheme-level smooth Hensel lifting** (BLR §2.3/5): over a henselian local ring `R`, any
residue-field point of a smooth `R`-scheme lifts to an `R`-section. -/
theorem exists_section_of_smooth_of_henselianLocalRing {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Smooth f]
    (s₀ : Spec (.of (ResidueField R)) ⟶ X)
    (hs₀ : s₀ ≫ f = Spec.algebraMap R (ResidueField R)) :
    ∃ s : Spec (.of R) ⟶ X,
      s ≫ f = 𝟙 (Spec (.of R)) ∧
      Spec.algebraMap R (ResidueField R) ≫ s = s₀ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := s₀ (closedPoint (ResidueField R))) (U := ⊤) trivial
  have he₀ : (⊤ : (Spec (.of (ResidueField R))).Opens) ≤ s₀ ⁻¹ᵁ U := fun y _ ↦
    Subsingleton.elim y (closedPoint (ResidueField R)) ▸ hxU
  have hfU : U ≤ f ⁻¹ᵁ ⊤ := by simp
  let φ : CommRingCat.of R ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U hfU
  let : Algebra R Γ(X, U) := φ.hom.toAlgebra
  have hφ_sm : φ.hom.Smooth :=
    (RingHom.Smooth.respectsIso.cancel_left_isIso _ _).mpr
      (f.smooth_appLE (isAffineOpen_top _) hU hfU)
  have : Algebra.Smooth R Γ(X, U) := RingHom.smooth_algebraMap.mp hφ_sm
  let ψ₀ : Γ(X, U) ⟶ CommRingCat.of (ResidueField R) :=
    s₀.appLE U ⊤ he₀ ≫ (Scheme.ΓSpecIso (.of (ResidueField R))).hom
  have hφψ : φ ≫ ψ₀ = CommRingCat.ofHom (algebraMap R (ResidueField R)) := by
    calc φ ≫ ψ₀
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫ (f.appLE ⊤ U hfU ≫ s₀.appLE U ⊤ he₀) ≫
            (Scheme.ΓSpecIso (.of (ResidueField R))).hom := by
          simp only [φ, ψ₀, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))).appTop ≫
            (Scheme.ΓSpecIso (.of (ResidueField R))).hom := by
          have hcomp : f.appLE ⊤ U hfU ≫ s₀.appLE U ⊤ he₀ =
              (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))).appTop := by
            rw [Scheme.Hom.appLE_comp_appLE s₀ f ⊤ U ⊤ hfU he₀]
            dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
            have h0 : s₀ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) := hs₀
            rw [Scheme.Hom.congr_app h0 ⊤, Category.assoc, ← Functor.map_comp, ← op_comp]
            rfl
          rw [hcomp]
      _ = CommRingCat.ofHom (algebraMap R (ResidueField R)) := by
          rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let ψ : Γ(X, U) →ₐ[R] ResidueField R :=
    { ψ₀.hom with
      commutes' := fun r ↦ ConcreteCategory.congr_hom hφψ r }
  obtain ⟨σ, hσ⟩ := TauCeti.HenselianLocalRing.comp_surjective_of_smooth ψ
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ hU.fromSpec, ?_, ?_⟩
  · calc Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ hU.fromSpec ≫ f
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (f.appLE ⊤ U hfU) ≫
            (isAffineOpen_top (Spec (.of R))).fromSpec := by
          rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU hfU]
      _ = Spec.map (φ ≫ CommRingCat.ofHom σ.toRingHom) := by
          rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
            ← Spec.map_comp, Category.assoc]
      _ = 𝟙 (Spec (.of R)) := by
          have hid : φ ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 (CommRingCat.of R) := by
            ext r
            exact σ.commutes r
          rw [hid, Spec.map_id]
  · have hσψ : CommRingCat.ofHom σ.toRingHom ≫
        CommRingCat.ofHom (algebraMap R (ResidueField R)) = ψ₀ := by
      ext x
      exact AlgHom.congr_fun hσ x
    calc Spec.algebraMap R (ResidueField R) ≫
          (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ hU.fromSpec)
      _ = Spec.map (s₀.appLE U ⊤ he₀ ≫ (Scheme.ΓSpecIso (.of (ResidueField R))).hom) ≫
            hU.fromSpec := by
          rw [← Category.assoc, ← Spec.map_comp, hσψ]
      _ = Spec.map (Scheme.ΓSpecIso (.of (ResidueField R))).hom ≫
            (Spec.map (s₀.appLE U ⊤ he₀) ≫ hU.fromSpec) := by
          rw [Spec.map_comp, Category.assoc]
      _ = Spec.map (Scheme.ΓSpecIso (.of (ResidueField R))).hom ≫
            (isAffineOpen_top (Spec (.of (ResidueField R)))).fromSpec ≫ s₀ := by
          rw [IsAffineOpen.SpecMap_appLE_fromSpec s₀ hU (isAffineOpen_top _) he₀]
      _ = s₀ := by
          rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc,
            Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- Smooth Hensel lifting localized to the smooth locus: a residue-field point landing in
`f.smoothLocus` lifts to an `R`-section. -/
theorem exists_section_of_mem_smoothLocus_of_henselianLocalRing {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    (s₀ : Spec (.of (ResidueField R)) ⟶ X)
    (hs₀ : s₀ ≫ f = Spec.algebraMap R (ResidueField R))
    (hsm : s₀ (closedPoint (ResidueField R)) ∈ f.smoothLocus) :
    ∃ s : Spec (.of R) ⟶ X,
      s ≫ f = 𝟙 (Spec (.of R)) ∧
      Spec.algebraMap R (ResidueField R) ≫ s = s₀ := by
  let s₀' : Spec (.of (ResidueField R)) ⟶ f.smoothLocus.toScheme :=
    IsOpenImmersion.lift f.smoothLocus.ι s₀ fun _ ⟨y, hy⟩ ↦ by
      rw [← hy, Subsingleton.elim y (closedPoint (ResidueField R)), Scheme.Opens.range_ι]
      exact hsm
  have hs₀' : s₀' ≫ f.smoothLocus.ι = s₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨s', hs'1, hs'2⟩ := exists_section_of_smooth_of_henselianLocalRing (f.smoothLocus.ι ≫ f) s₀'
    (by rw [← Category.assoc, hs₀', hs₀])
  refine ⟨s' ≫ f.smoothLocus.ι, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, hs'2, hs₀']

end HenselLift

section StrictlyHenselian

/-- Over a strictly henselian local ring `R`, reductions of `R`-sections of a smooth `R`-scheme
are dense in its special fibre. -/
theorem dense_specialFiber_sections_of_smooth {R : Type u} [CommRing R]
    [TauCeti.IsStrictlyHenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f] :
    Dense { x : (TauCeti.specialFiber R f).left |
      ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 (Spec (.of R)) ∧
        TauCeti.specialFiberι R f x = s (closedPoint R) } := by
  have : HenselianLocalRing R := inferInstance
  have : IsSepClosed (ResidueField R) :=
    TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  have : Smooth (TauCeti.specialFiber R f).hom := by
    rw [TauCeti.specialFiber_hom]
    infer_instance
  have hd : DenseRange fun t : {t : Spec (.of (ResidueField R)) ⟶
      (TauCeti.specialFiber R f).left // t ≫ (TauCeti.specialFiber R f).hom = 𝟙 _} ↦
      t.val default :=
    Scheme.Hom.denseRange_rationalSections (TauCeti.specialFiber R f).hom
  refine hd.mono ?_
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  dsimp only
  let s₀ : Spec (.of (ResidueField R)) ⟶ X := t ≫ TauCeti.specialFiberι R f
  have hs₀ : s₀ ≫ f = Spec.algebraMap R (ResidueField R) := by
    rw [Category.assoc, TauCeti.specialFiberι_toBase, ← Category.assoc, ht, Category.id_comp]
  obtain ⟨s, hs1, hs2⟩ := exists_section_of_smooth_of_henselianLocalRing f s₀ hs₀
  refine ⟨s, hs1, ?_⟩
  have hdef : (default : Spec (.of (ResidueField R))) = closedPoint (ResidueField R) :=
    Subsingleton.elim _ _
  have hpt : Spec.algebraMap R (ResidueField R) default = closedPoint R := by
    apply PrimeSpectrum.ext
    rw [hdef]
    change Ideal.comap (algebraMap R (ResidueField R)) (closedPoint (ResidueField R)).asIdeal =
      (closedPoint R).asIdeal
    rw [show (closedPoint (ResidueField R)).asIdeal = maximalIdeal (ResidueField R) from rfl,
      show (closedPoint R).asIdeal = maximalIdeal R from rfl,
      maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]
  calc TauCeti.specialFiberι R f (t default)
    _ = s₀ default := (Scheme.Hom.comp_apply t (TauCeti.specialFiberι R f) default).symm
    _ = (Spec.algebraMap R (ResidueField R) ≫ s) default := by rw [hs2]
    _ = s (Spec.algebraMap R (ResidueField R) default) := Scheme.Hom.comp_apply _ _ _
    _ = s (closedPoint R) := by rw [hpt]

end StrictlyHenselian

end Lib.AlgebraicGeometry.Neron.Existence
