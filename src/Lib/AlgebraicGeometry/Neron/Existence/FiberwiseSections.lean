module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
public import TauCeti.RingTheory.Henselian.Strict
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Finite Translate Covers and Fibrewise-Dense `R`-Sections

1. `exists_finite_translate_cover`: finitely many `K`-point translates of any nonempty open cover
   an abelian variety `A / K` with Zariski-dense `K`-points.
2. `exists_section_mem_open_of_smooth_of_isStrictlyHenselianDVR`: on a smooth scheme over a strictly
   henselian DVR `R` with nonempty special fibre and irreducible generic fibre, `R`-sections meet
   every nonempty open of both fibres.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 2. Finite translate cover of an abelian variety -/

section TranslateCover

variable {K : Type u} [Field K]

/-- Given a nonempty open `U` of an abelian variety `A` over `K` whose `K`-rational points are
Zariski dense, finitely many `K`-point translates of `U` cover `A`. -/
theorem exists_finite_translate_cover (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (hDense : DenseRange fun a : { a : Spec (.of K) ⟶ A.toScheme // a ≫ A.toOver.hom = 𝟙 (Spec (.of K)) } ↦
      a.val (closedPoint K))
    (U : A.toScheme.Opens) (hU : (U : Set A.toScheme).Nonempty) :
    ∃ (r : ℕ) (a : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)),
      (⨆ i : Fin r, (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ U) = ⊤ := by
  have hcov : ∀ x : A.toScheme, ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      x ∈ (TauCeti.leftTranslation a).inv.left ⁻¹ᵁ U := by
    intro x
    let L := A.toScheme.residueField x; let mx := A.toScheme.fromSpecResidueField x
    let g : Spec (.of L) ⟶ Spec (.of K) := mx ≫ A.toOver.hom
    have : Surjective g := ⟨fun _ ↦ ⟨closedPoint L, Subsingleton.elim _ _⟩⟩
    let F := Over.pullback g; let A_L : Over (Spec (.of L)) := F.obj A.toOver
    let : GrpObj A_L := Functor.grpObjObj
    let p : A_L.left ⟶ A.toScheme := Limits.pullback.fst A.toOver.hom g
    have : UniversallyOpen p := inferInstanceAs (UniversallyOpen (Limits.pullback.fst A.toOver.hom g))
    have : Surjective p := inferInstanceAs (Surjective (Limits.pullback.fst A.toOver.hom g))
    let x_L : 𝟙_ (Over (Spec (.of L))) ⟶ A_L :=
      Over.homMk (Limits.pullback.lift mx (𝟙 _) (by simp [g])) (by dsimp [A_L, F]; exact Limits.pullback.lift_snd _ _ _)
    let rt : A_L ⟶ A_L := 𝟙 A_L * (toUnit A_L ≫ x_L)
    have : IsIso rt := ⟨⟨𝟙 A_L * (toUnit A_L ≫ x_L⁻¹), by simp [rt, MonObj.comp_mul, GrpObj.comp_inv],
      by simp [rt, MonObj.comp_mul, GrpObj.comp_inv]⟩⟩
    let φ : A_L ⟶ A_L := ι[A_L] ≫ rt; let O : A_L.left.Opens := φ.left ⁻¹ᵁ (p ⁻¹ᵁ U)
    have hO_ne : (O : Set A_L.left).Nonempty := by
      obtain ⟨u, hu⟩ := hU; obtain ⟨u', hu'⟩ := p.surjective u; refine ⟨(inv φ).left u', ?_⟩
      change φ.left ((inv φ).left u') ∈ p ⁻¹ᵁ U
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsIso.inv_hom_id, Over.id_left]; change p u' ∈ U; rwa [hu']
    obtain ⟨w, ⟨z, hzO, hzp⟩, ⟨a, ha_w⟩⟩ := hDense.inter_open_nonempty (p '' (O : Set A_L.left))
      (p.isOpenMap _ O.isOpen) (hO_ne.image p)
    let aOver : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk a.val (by simpa [Over.tensorUnit_hom] using a.property)
    let a_L : 𝟙_ (Over (Spec (.of L))) ⟶ A_L :=
      Over.homMk (Limits.pullback.lift (g ≫ a.val) (𝟙 _) (by simp [a.property])) (by dsimp [A_L, F]; exact Limits.pullback.lift_snd _ _ _)
    have hfib : (p ⁻¹' {a.val (closedPoint K)}).Subsingleton := by
      let e : Limits.pullback p a.val ≅ Spec (.of L) :=
        Limits.pullbackSymmetry p a.val ≪≫ Limits.pullbackRightPullbackFstIso A.toOver.hom g a.val ≪≫
          Limits.pullback.congrHom a.property rfl ≪≫ asIso (Limits.pullback.snd (𝟙 _) g)
      have : Subsingleton (Limits.pullback p a.val : Scheme.{u}) := e.hom.homeomorph.injective.subsingleton
      rw [show a.val (closedPoint K) = a.val (default : Spec (.of K)) from congrArg a.val (Subsingleton.elim _ _),
        ← Set.range_unique, ← Scheme.Pullback.range_fst]; exact Set.subsingleton_range _
    have ha_eq : a_L.left (closedPoint L : Spec (.of L)) = z := hfib (by
      rw [Set.mem_preimage, Set.mem_singleton_iff, show p (a_L.left (closedPoint L : Spec (.of L))) =
          (a_L.left ≫ p) (closedPoint L : Spec (.of L)) from (Scheme.Hom.comp_apply _ _ _).symm,
        show a_L.left ≫ p = g ≫ a.val from Limits.pullback.lift_fst _ _ _,
        Scheme.Hom.comp_apply g a.val (closedPoint L : Spec (.of L))]
      exact congrArg a.val (Subsingleton.elim _ _)) (hzp.trans ha_w.symm)
    have hcomp_eq : (a_L ≫ φ).left ≫ p = mx ≫ (TauCeti.leftTranslation aOver).inv.left := by
      have haφ : a_L ≫ φ = a_L⁻¹ * x_L := by
        rw [show φ = ι[A_L] ≫ rt from rfl, ← Category.assoc, ← Hom.inv_def,
          show rt = 𝟙 A_L * (toUnit A_L ≫ x_L) from rfl, MonObj.comp_mul]; simp
      have hw : ∀ q : 𝟙_ (Over (Spec (.of L))) ⟶ A_L, (q.left ≫ p) ≫ A.toOver.hom = g := fun q ↦ by
        dsimp only [p]
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
          show Limits.pullback.snd A.toOver.hom g = A_L.hom from rfl, Over.w q]
        simp
      have hmul : (a_L⁻¹ * x_L).left ≫ p = Limits.pullback.lift (a_L⁻¹.left ≫ p) (x_L.left ≫ p)
          ((hw a_L⁻¹).trans (hw x_L).symm) ≫ μ[A.toOver].left := by
        have hμ : (μ[A_L] : A_L ⊗ A_L ⟶ A_L) = Functor.LaxMonoidal.μ F A.toOver A.toOver ≫ F.map μ[A.toOver] := rfl
        rw [Hom.mul_def, hμ, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
          show (F.map μ[A.toOver]).left ≫ p = Limits.pullback.fst (A.toOver ⊗ A.toOver).hom g ≫ μ[A.toOver].left by
            simp [F, p, Over.pullback_map_left],
          ← Category.assoc _ (Limits.pullback.fst (A.toOver ⊗ A.toOver).hom g), ← Category.assoc]
        congr 1; apply Limits.pullback.hom_ext
        · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst, ← Over.fst_left,
            ← Category.assoc, ← Over.comp_left, lift_fst, Limits.pullback.lift_fst]
        · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd, ← Over.snd_left,
            ← Category.assoc, ← Over.comp_left, lift_snd, Limits.pullback.lift_snd]
      have hinv : a_L⁻¹.left ≫ p = g ≫ aOver⁻¹.left := by
        have ha_inv_left : a_L⁻¹.left = a_L.left ≫ (F.map ι[A.toOver]).left := by rw [Hom.inv_def, Over.comp_left]; rfl
        rw [ha_inv_left, Category.assoc, show (F.map ι[A.toOver]).left ≫ p = p ≫ ι[A.toOver].left by
          simp [F, p, Over.pullback_map_left], ← Category.assoc,
          show a_L.left ≫ p = g ≫ a.val from Limits.pullback.lift_fst _ _ _, Category.assoc]
        rfl
      have hmx_over : mx ≫ (TauCeti.leftTranslation aOver⁻¹).hom.left =
          ((Over.homMk mx rfl : Over.mk g ⟶ A.toOver) ≫ (TauCeti.leftTranslation aOver⁻¹).hom).left := rfl
      rw [haφ, hmul, TauCeti.leftTranslation_inv, hmx_over, TauCeti.comp_leftTranslation_hom, Hom.mul_def, Over.comp_left]
      congr 1; apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, ← Over.fst_left, ← Over.comp_left, lift_fst, hinv, Over.comp_left,
          show (toUnit (Over.mk g)).left = g by simp]
      · rw [Limits.pullback.lift_snd, ← Over.snd_left, ← Over.comp_left, lift_snd]; exact Limits.pullback.lift_fst _ _ _
    refine ⟨aOver, ?_⟩; change (TauCeti.leftTranslation aOver).inv.left x ∈ U
    let ptL : Spec (.of L) := closedPoint L
    rw [← Scheme.fromSpecResidueField_apply x ptL]
    change (mx ≫ (TauCeti.leftTranslation aOver).inv.left) ptL ∈ U
    rw [← hcomp_eq, Scheme.Hom.comp_apply, Over.comp_left, Scheme.Hom.comp_apply, ha_eq]
    exact hzO
  choose a ha using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((TauCeti.leftTranslation (a x)).inv.left ⁻¹ᵁ U : Set A.toScheme))
    (fun x ↦ ((TauCeti.leftTranslation (a x)).inv.left ⁻¹ᵁ U).isOpen) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, ha x⟩
  refine ⟨t.card, fun i ↦ a (t.equivFin.symm i).val, Opens.ext ?_⟩
  rw [Opens.coe_iSup, Opens.coe_top, Set.eq_univ_iff_forall]
  intro x; obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

end TranslateCover

/-! ### 3. Fibrewise-dense `R`-sections on smooth models over strictly henselian DVRs -/

section FiberwiseSections

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- On a smooth scheme `X` over a strictly henselian DVR `R` with nonempty special fibre and
irreducible generic fibre, every nonempty open of every fibre of `X ⟶ Spec R` (both special and
generic) contains the image of an `R`-section `Spec R ⟶ X`. -/
theorem exists_section_mem_open_of_smooth_of_isStrictlyHenselianDVR {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Smooth f]
    (hs : ∃ x₀ : X, f x₀ = closedPoint R)
    [IrreducibleSpace (TauCeti.genericFiber R K f).left]
    (s : Spec (.of R)) (U : X.Opens) (hU : ∃ x ∈ U, f x = s) :
    ∃ a : Spec (.of R) ⟶ X, a ≫ f = 𝟙 (Spec (.of R)) ∧ a s ∈ U := by
  classical
  rcases eq_closedPoint_or_mem_opensRange_specAlgebraMap R K s with rfl | hs_gen
  · obtain ⟨x, hxU, hfx⟩ := hU
    have hx_range : x ∈ Set.range (TauCeti.specialFiberι R f) := by
      rw [TauCeti.specialFiberι, Scheme.Pullback.range_fst, Set.mem_preimage, hfx]
      refine ⟨closedPoint (ResidueField R), PrimeSpectrum.ext ?_⟩
      change Ideal.comap (algebraMap R (ResidueField R)) (closedPoint (ResidueField R)).asIdeal = (closedPoint R).asIdeal
      rw [show (closedPoint (ResidueField R)).asIdeal = maximalIdeal (ResidueField R) from rfl,
        show (closedPoint R).asIdeal = maximalIdeal R from rfl, maximalIdeal_eq_bot,
        ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]
    obtain ⟨y, hy⟩ := hx_range
    obtain ⟨y', hy'U, a, ha, ha_eq⟩ := (dense_specialFiber_sections_of_smooth f).inter_open_nonempty
      (TauCeti.specialFiberι R f ⁻¹ᵁ U) (TauCeti.specialFiberι R f ⁻¹ᵁ U).isOpen
      ⟨y, show TauCeti.specialFiberι R f y ∈ U from hy ▸ hxU⟩
    exact ⟨a, ha, ha_eq ▸ hy'U⟩
  · obtain ⟨x₀, hx₀⟩ := hs
    have : IsNoetherianRing R := inferInstance; have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have hst : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := fun x ↦ by
      have : IsRegularLocalRing R := inferInstance; have : IsRegularRing R := inferInstance
      have : ∀ y : Spec (.of R), IsRegularLocalRing ((Spec (.of R)).presheaf.stalk y) := fun _ ↦ inferInstance
      exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f x
    let C : X.Opens := ⟨irreducibleComponent x₀,
      TauCeti.AlgebraicGeometry.isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
        (fun x ↦ have := hst x; inferInstance) (irreducibleComponent_mem_irreducibleComponents (x := x₀))⟩
    obtain ⟨V, hV, hx₀V, hVC⟩ := exists_isAffineOpen_mem_and_subset (x := x₀) (U := C) mem_irreducibleComponent
    have : Nonempty V := ⟨⟨x₀, hx₀V⟩⟩
    let jVC : V.toScheme ⟶ C.toScheme := IsOpenImmersion.lift C.ι V.ι (fun _ ⟨v, hv⟩ ↦ by subst hv; exact ⟨⟨v.1, hVC v.property⟩, rfl⟩)
    have hjVC : jVC ≫ C.ι = V.ι := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (jVC ≫ C.ι) := hjVC ▸ inferInstance; have : IsOpenImmersion jVC := IsOpenImmersion.of_comp jVC C.ι
    have : IsIntegral C.toScheme := by
      have : IrreducibleSpace C.toScheme :=
        { isPreirreducible_univ := fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ ↦ by
            obtain ⟨_, _, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hyeq⟩⟩ := (isIrreducible_irreducibleComponent (x := x₀)).isPreirreducible
              (Subtype.val '' u) (Subtype.val '' v) (C.isOpen.isOpenMap_subtypeVal u hu)
              (C.isOpen.isOpenMap_subtypeVal v hv) ⟨a.1, a.2, a, ha, rfl⟩ ⟨b.1, b.2, b, hb, rfl⟩
            exact ⟨y₁, trivial, hy₁, (Subtype.ext hyeq) ▸ hy₂⟩
          toNonempty := ⟨⟨x₀, mem_irreducibleComponent⟩⟩ }
      have : ∀ x : C.toScheme, IsRegularLocalRing (C.toScheme.presheaf.stalk x) := fun x ↦
        (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion C.ι x).mp (hst _)
      have : ∀ x : C.toScheme, IsReduced (C.toScheme.presheaf.stalk x) := fun x ↦ have := this x; inferInstance
      have : IsReduced C.toScheme := isReduced_of_isReduced_stalk C.toScheme
      exact isIntegral_of_irreducibleSpace_of_isReduced C.toScheme
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion jVC
    have : IsDomain Γ(X, V) := (AlgebraicGeometry.affine_isIntegral_iff Γ(X, V)).mp (isIntegral_of_isOpenImmersion hV.isoSpec.inv)
    have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    have hs_gen_pt : s = genericPoint (Spec (.of R)) := by
      obtain ⟨y, hy⟩ := hs_gen
      rw [← hy, Subsingleton.elim y (closedPoint K : Spec (.of K)), genericPoint_spec_eq_specAlgebraMap R K]
    have hUV_ne : ∃ z ∈ U ⊓ V, f z = s := by
      obtain ⟨xu, hxu, hfxu⟩ := hU
      have hxv : V.ι (genericPoint V.toScheme) ∈ V := (genericPoint V.toScheme).property
      have hfxv : f (V.ι (genericPoint V.toScheme)) = s := by
        obtain ⟨gen, hgen, hfgen⟩ := Flat.generalizingMap (V.ι ≫ f)
          (genericPoint_specializes ((V.ι ≫ f) (genericPoint V.toScheme)))
        rw [hs_gen_pt, ← Scheme.Hom.comp_apply, ← hfgen, (hgen.antisymm (genericPoint_specializes gen)).eq]
      have hmem_range : ∀ w, f w = s → w ∈ Set.range (TauCeti.genericFiberι R K f) := fun w hfw ↦ by
        rw [TauCeti.range_genericFiberι, Set.mem_preimage, Set.mem_singleton_iff, hfw, hs_gen_pt]
      obtain ⟨yu, hyu⟩ := hmem_range xu hfxu; obtain ⟨yv, hyv⟩ := hmem_range _ hfxv
      obtain ⟨y, _, hyu', hyv'⟩ := PreirreducibleSpace.isPreirreducible_univ
        (TauCeti.genericFiberι R K f ⁻¹ᵁ U : Set (TauCeti.genericFiber R K f).left)
        (TauCeti.genericFiberι R K f ⁻¹ᵁ V : Set (TauCeti.genericFiber R K f).left)
        (TauCeti.genericFiberι R K f ⁻¹ᵁ U).isOpen (TauCeti.genericFiberι R K f ⁻¹ᵁ V).isOpen
        ⟨yu, trivial, show TauCeti.genericFiberι R K f yu ∈ U from hyu ▸ hxu⟩
        ⟨yv, trivial, show TauCeti.genericFiberι R K f yv ∈ V from hyv ▸ hxv⟩
      exact ⟨TauCeti.genericFiberι R K f y, ⟨hyu', hyv'⟩,
        hs_gen_pt.symm ▸ Set.mem_singleton_iff.mp (Set.mem_preimage.mp
          (TauCeti.range_genericFiberι R K f ▸ Set.mem_range_self y))⟩
    obtain ⟨z, ⟨hzU, hzV⟩, _⟩ := hUV_ne
    obtain ⟨h, hhUV, hzh⟩ := hV.exists_basicOpen_le (V := U ⊓ V) ⟨z, hzU, hzV⟩ hzV
    have hh0 : h ≠ 0 := fun h0 ↦ by rw [h0, Scheme.basicOpen_zero] at hzh; exact hzh
    let φ : CommRingCat.of R ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V le_top
    let : Algebra R Γ(X, V) := φ.hom.toAlgebra
    have : Algebra.Smooth R Γ(X, V) := RingHom.smooth_algebraMap.mp
      ((RingHom.Smooth.respectsIso.cancel_left_isIso _ _).mpr (f.smooth_appLE (isAffineOpen_top _) hV le_top))
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hV_comp : hV.fromSpec ≫ f = Spec.map φ := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    have hπ_nonunit : ¬ IsUnit (φ.hom π) := by
      let p₀ : Spec Γ(X, V) := hV.primeIdealOf ⟨x₀, hx₀V⟩
      have hp_spec : Spec.map φ p₀ = (closedPoint R : Spec (.of R)) := by
        rw [← hV_comp, Scheme.Hom.comp_apply,
          show hV.fromSpec p₀ = x₀ from hV.fromSpec_primeIdealOf _, hx₀]
      have hp_mem : φ.hom π ∈ p₀.asIdeal := by
        change π ∈ (Spec.map φ p₀).asIdeal
        rw [hp_spec, show (closedPoint R).asIdeal = maximalIdeal R from rfl, hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      exact fun hu ↦ p₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp_mem hu)
    have hinf : (⨅ n : ℕ, Ideal.span {φ.hom π} ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isDomain _ fun htop ↦ hπ_nonunit (Ideal.span_singleton_eq_top.mp htop)
    have hex : ∃ m : ℕ, h ∉ Ideal.span {φ.hom π} ^ m := by
      by_contra hall; push Not at hall; exact hh0 (Ideal.mem_bot.mp (hinf ▸ Ideal.mem_iInf.mpr hall))
    have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦ Nat.find_spec hex (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
    have hm_mem : h ∈ Ideal.span {φ.hom π} ^ (Nat.find hex - 1) := by
      have := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos); push Not at this; exact this
    have hm_eq : Nat.find hex = (Nat.find hex - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hm_nmem : h ∉ Ideal.span {φ.hom π} ^ ((Nat.find hex - 1) + 1) := hm_eq ▸ Nat.find_spec hex
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm_mem
    obtain ⟨h₀, hh_eq⟩ := hm_mem
    have hh₀_nmem : h₀ ∉ Ideal.span {φ.hom π} := fun hmem ↦ by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      refine hm_nmem (Ideal.span_singleton_pow (φ.hom π) ((Nat.find hex - 1) + 1) ▸
        Ideal.mem_span_singleton.mpr ⟨r, ?_⟩)
      conv_lhs => rw [hh_eq, hr]
      rw [pow_succ']; ring
    let Q := Γ(X, V) ⧸ Ideal.span {φ.hom π}
    let ψQ : ResidueField R →+* Q := Ideal.Quotient.lift (maximalIdeal R)
      ((Ideal.Quotient.mk _).comp φ.hom) fun r hr ↦ by
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr; obtain ⟨t, rfl⟩ := hr
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))]
    let : Algebra (ResidueField R) Q := ψQ.toAlgebra
    have : IsScalarTower R (ResidueField R) Q := .of_algebraMap_eq fun _ ↦ rfl
    have hker : ∀ b ∈ Ideal.span {φ.hom π},
        (Algebra.TensorProduct.includeRight.restrictScalars R :
          Γ(X, V) →ₐ[R] ResidueField R ⊗[R] Γ(X, V)) b = 0 := fun b hb ↦ by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hπ0 : algebraMap R (ResidueField R) π = 0 := by
        rw [ResidueField.algebraMap_eq, residue_eq_zero_iff, hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      simp only [AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply]
      change 1 ⊗ₜ[R] (π • t) = 0
      rw [← TensorProduct.smul_tmul]
      show (π • (1 : ResidueField R)) ⊗ₜ[R] t = 0
      rw [Algebra.smul_def, mul_one, hπ0, TensorProduct.zero_tmul]
    have hinc (x : Γ(X, V)) :
        Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.includeRight.restrictScalars R) hker
          (Ideal.Quotient.mkₐ R _ x) = 1 ⊗ₜ[R] x := rfl
    let eQ_R : ResidueField R ⊗[R] Γ(X, V) ≃ₐ[R] Q := AlgEquiv.ofAlgHom
      (Algebra.TensorProduct.lift ((Algebra.ofId (ResidueField R) Q).restrictScalars R)
        (Ideal.Quotient.mkₐ R _) fun _ _ ↦ .all _ _)
      (Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.includeRight.restrictScalars R) hker)
      (by apply Ideal.Quotient.algHom_ext; apply AlgHom.ext; intro b
          simp only [AlgHom.comp_apply, hinc, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl)
      (by apply Algebra.TensorProduct.ext'; intro r b; obtain ⟨r, rfl⟩ := residue_surjective r
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
            AlgHom.coe_restrictScalars', Algebra.ofId_apply]
          rw [show algebraMap (ResidueField R) Q (residue R r) = algebraMap R Q r from rfl,
            ← Algebra.smul_def, map_smul, hinc, TensorProduct.smul_tmul']
          show (r • (1 : ResidueField R)) ⊗ₜ[R] b = (residue R r) ⊗ₜ[R] b
          rw [Algebra.smul_def, mul_one, ← ResidueField.algebraMap_eq])
    let eQ : ResidueField R ⊗[R] Γ(X, V) ≃ₐ[ResidueField R] Q :=
      { toRingEquiv := eQ_R.toRingEquiv
        commutes' := fun r ↦ by
          obtain ⟨r, rfl⟩ := residue_surjective r
          rw [show residue R r = algebraMap R (ResidueField R) r from by rw [ResidueField.algebraMap_eq],
            ← IsScalarTower.algebraMap_apply R (ResidueField R) (ResidueField R ⊗[R] Γ(X, V)),
            ← IsScalarTower.algebraMap_apply R (ResidueField R) Q]
          exact eQ_R.commutes r }
    have : Algebra.Smooth (ResidueField R) Q := .of_equiv eQ
    have : IsRegularRing Q := TauCeti.IsRegularRing.of_smooth (R := ResidueField R) (S := Q)
    have hQ_red : IsReduced Q := ⟨fun x hx ↦ by_contra fun hx0 ↦ by
      let ann : Ideal Q :=
        { carrier := { y : Q | y * x = 0 }
          zero_mem' := zero_mul x
          add_mem' := fun ha hb ↦ by change _ * x = 0 at ha hb ⊢; rw [add_mul, ha, hb, zero_add]
          smul_mem' := fun c _ ha ↦ by change _ * x = 0 at ha ⊢; change (c * _) * x = 0; rw [mul_assoc, ha, mul_zero] }
      have hann_ne : ann ≠ ⊤ := fun htop ↦ by
        have h1 : (1 : Q) ∈ ann := htop ▸ Submodule.mem_top
        exact hx0 (by simpa [ann] using h1)
      obtain ⟨q, hq_max, hqx⟩ := Ideal.exists_le_maximal ann hann_ne
      have : q.IsPrime := hq_max.isPrime
      have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
      obtain ⟨s, hsx⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) x).mp
        ((hx.map (algebraMap Q (Localization.AtPrime q))).eq_zero)
      exact s.2 (hqx hsx)⟩
    have hh₀_nrad : h₀ ∉ (Ideal.span {φ.hom π}).radical := fun ⟨k, hk⟩ ↦ hh₀_nmem
      (Ideal.Quotient.eq_zero_iff_mem.mp (IsNilpotent.eq_zero ⟨k, by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk⟩))
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hh₀_nrad; push Not at hh₀_nrad
    obtain ⟨q, ⟨hq_le, hq_prime⟩, hqh₀⟩ := hh₀_nrad; let q_pt : Spec Γ(X, V) := ⟨q, hq_prime⟩
    have hq_spec : hV.fromSpec q_pt ∈ X.basicOpen h₀ := by
      change q_pt ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen h₀
      rw [hV.fromSpec_preimage_basicOpen]; exact hqh₀
    have hq_fib : f (hV.fromSpec q_pt) = (closedPoint R : Spec (.of R)) := by
      rw [← Scheme.Hom.comp_apply, hV_comp]
      refine PrimeSpectrum.ext (Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal R) ((Spec.map φ) q_pt).isPrime.ne_top ?_).symm
      rw [hπ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hq_le (Ideal.subset_span rfl)
    let W := X.basicOpen h₀
    let w₀ : W.toScheme := ⟨hV.fromSpec q_pt, hq_spec⟩
    have hq_range : w₀ ∈ Set.range (TauCeti.specialFiberι R (W.ι ≫ f)) := by
      rw [TauCeti.specialFiberι, Scheme.Pullback.range_fst]
      refine Set.mem_preimage.mpr ?_
      rw [Scheme.Hom.comp_apply]
      change f (hV.fromSpec q_pt) ∈ _; rw [hq_fib]
      refine ⟨closedPoint (ResidueField R), PrimeSpectrum.ext ?_⟩
      change Ideal.comap (algebraMap R (ResidueField R)) (closedPoint (ResidueField R)).asIdeal = (closedPoint R).asIdeal
      rw [show (closedPoint (ResidueField R)).asIdeal = maximalIdeal (ResidueField R) from rfl,
        show (closedPoint R).asIdeal = maximalIdeal R from rfl, maximalIdeal_eq_bot,
        ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]
    obtain ⟨y, _⟩ := hq_range
    obtain ⟨_, -, a₀, ha₀, -⟩ := (dense_specialFiber_sections_of_smooth (W.ι ≫ f)).inter_open_nonempty ⊤ isOpen_univ ⟨y, trivial⟩
    let a := a₀ ≫ W.ι
    have ha_sec : a ≫ f = 𝟙 (Spec (.of R)) := by rwa [Category.assoc]
    have hasW : a s ∈ W := by change W.ι (a₀ s) ∈ W; exact (a₀ s).property
    have hasV : a s ∈ V := X.basicOpen_le h₀ hasW
    let p_a : Spec Γ(X, V) := hV.primeIdealOf ⟨a s, hasV⟩
    have hπ_nmem : φ.hom π ∉ p_a.asIdeal := by
      have hspec : Spec.map φ p_a = s := by
        rw [← hV_comp, Scheme.Hom.comp_apply,
          show hV.fromSpec p_a = a s from hV.fromSpec_primeIdealOf _,
          ← Scheme.Hom.comp_apply, ha_sec]; rfl
      change π ∉ (Spec.map φ p_a).asIdeal
      rw [hspec]
      exact (opensRange_specAlgebraMap_eq_basicOpen R K hπ ▸ hs_gen : s ∈ PrimeSpectrum.basicOpen π)
    have hh_nmem : h ∉ p_a.asIdeal := by
      rw [hh_eq]
      exact p_a.isPrime.mul_notMem
        (fun hpow ↦ hπ_nmem (p_a.isPrime.mem_of_pow_mem _ hpow))
        ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨a s, hasV⟩ h₀).mp hasW)
    exact ⟨a, ha_sec, (hhUV ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨a s, hasV⟩ h).mpr hh_nmem)).1⟩

end FiberwiseSections


end Lib.AlgebraicGeometry.Neron.Existence
