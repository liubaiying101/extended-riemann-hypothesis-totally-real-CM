module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Fibers

/-!
# Sections of the Identity Component and the Component Quotient (BLR §7.1)

For a smooth separated group scheme `G` over a DVR `R` with generic fibre identified with an
abelian variety `A` over `K = Frac R` by `eK`, we define
* `sectionSubgroup G eK`: the subgroup of `K`-points of `A` that extend to `R`-sections of `G`;
* `ComponentQuotient G eK`: the quotient of `A(K)` by it, with chosen coset representatives
  `cosetRep G eK` normalized by `cosetRep G eK 1 = 1`;
* `exists_section_of_specializes`: a `K`-point of an `R`-scheme whose image specializes to a point
  of the special fibre extends to an `R`-section (the valuative argument for DVRs).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
  IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-! ### 1. Points of `Spec R` and the valuative extension lemma -/

/-- `Spec K ⟶ Spec R` is dominant. -/
theorem isDominant_specAlgebraMap [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] :
    IsDominant (Spec.algebraMap R K) := by
  have := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
  exact ⟨(Spec.algebraMap R K).isOpenEmbedding.isOpenMap.isOpen_range.dense
    ⟨_, closedPoint K, rfl⟩⟩

/-- Every point of the spectrum of a DVR other than the generic point is the closed point. -/
theorem eq_closedPoint_of_ne_genericPoint [IsDomain R] [IsDiscreteValuationRing R]
    (p : Spec (.of R))
    (hp : p ≠ genericPoint (Spec (.of R))) : p = closedPoint R := by
  have hbot : p.asIdeal ≠ ⊥ := fun h ↦ hp (by
    rw [genericPoint_eq_bot_of_affine]; exact PrimeSpectrum.ext h)
  have : p.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal p.isPrime hbot
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal this)

/-- **Valuative extension over a DVR.** A `K`-point `z` of an `R`-scheme `X` whose image
specializes to a point over the closed point of `Spec R` extends to an `R`-section of `X`. -/
theorem exists_section_of_specializes [IsDomain R] [IsDiscreteValuationRing R]
    [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (z : Spec (.of K) ⟶ X) (hz : z ≫ f = Spec.algebraMap R K) {x : X}
    (h₁ : z (closedPoint K) ⤳ x) (h₂ : f x = closedPoint R) :
    ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ Spec.algebraMap R K ≫ s = z := by
  let e : CommRingCat.of R ≅ (Spec (.of R)).presheaf.stalk (f x) :=
    (stalkClosedPointIso (.of R)).symm ≪≫
      (Spec (.of R)).presheaf.stalkCongr (.of_eq h₂.symm)
  let α := e.hom ≫ f.stalkMap x
  have : IsLocalHom e.hom.hom := isLocalHom_of_isIso e.hom
  have : IsLocalHom α.hom := inferInstanceAs (IsLocalHom ((f.stalkMap x).hom.comp e.hom.hom))
  let β := X.presheaf.stalkSpecializes h₁ ≫ Scheme.stalkClosedPointTo z
  have hβ : Spec.map β ≫ X.fromSpecStalk x = z := by
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, β]
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  clear_value β
  have hSe : Spec.map e.hom = (Spec (.of R)).fromSpecStalk (f x) := by
    rw [Iso.trans_hom, Iso.symm_hom, Spec.map_comp, Spec_stalkClosedPointIso]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq h₂).specializes
  have hαβ : α ≫ β = CommRingCat.ofHom (algebraMap R K) := by
    refine Spec.map_inj.mp ?_
    rw [show α = e.hom ≫ f.stalkMap x from rfl, Spec.map_comp, Spec.map_comp,
      hSe, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hβ, hz]
  have hbij := bijective_rangeRestrict_comp_of_valuationRing (R := R) (K := K) α.hom β.hom
    (CommRingCat.hom_ext_iff.mp hαβ)
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of R := CommRingCat.ofHom <|
    (RingEquiv.ofBijective _ hbij).symm.toRingHom.comp β.hom.rangeRestrict
  have hαφ : α ≫ φ = 𝟙 _ := by ext x; exact (RingEquiv.ofBijective _ hbij).symm_apply_apply x
  have hφβ : φ ≫ CommRingCat.ofHom (algebraMap R K) = β :=
    hαβ ▸ CommRingCat.hom_ext (RingHom.ext fun x ↦ congr_arg Subtype.val
      ((RingEquiv.ofBijective _ hbij).apply_symm_apply (β.hom.rangeRestrict x)))
  refine ⟨Spec.map φ ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← hSe, ← Spec.map_comp,
      ← Spec.map_comp, show e.hom ≫ f.stalkMap x = α from rfl, hαφ, Spec.map_id]
  · rw [← Spec.map_comp_assoc, hφβ, hβ]

/-! ### 2. Translations -/

section Translation

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {H : C} [GrpObj H]

/-- Composition of left translations: `t_a ≫ t_b = t_{b * a}`. -/
theorem leftTranslation_hom_comp_hom (a b : 𝟙_ C ⟶ H) :
    (TauCeti.leftTranslation a).hom ≫ (TauCeti.leftTranslation b).hom =
      (TauCeti.leftTranslation (b * a)).hom := by
  rw [TauCeti.comp_leftTranslation_hom, TauCeti.leftTranslation_hom, TauCeti.leftTranslation_hom,
    MonObj.comp_mul, _root_.mul_assoc]

/-- Left translation by `1` is the identity. -/
theorem leftTranslation_one_hom : (TauCeti.leftTranslation (1 : 𝟙_ C ⟶ H)).hom = 𝟙 H := by
  simp [TauCeti.leftTranslation_hom]

end Translation

/-! ### 3. The section subgroup and the component quotient -/

variable {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (G : Over (Spec (.of R))) [GrpObj G]
  (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver)

/-- The subgroup of `K`-points of `A` which extend (through `eK`) to `R`-sections of `G`. -/
def sectionSubgroup [IsMonHom eK.hom] : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) where
  carrier := {x | ∃ s : 𝟙_ (Over (Spec (.of R))) ⟶ G,
    (Over.pullback (Spec.algebraMap R K)).map s ≫ eK.hom =
      Functor.OplaxMonoidal.η (Over.pullback (Spec.algebraMap R K)) ≫ x}
  one_mem' := ⟨1, by simp [Functor.map_one]⟩
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [Functor.map_mul, MonObj.mul_comp, hs, ht, MonObj.comp_mul]⟩
  inv_mem' := by
    rintro x ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [Functor.map_inv', GrpObj.inv_comp, hs, GrpObj.comp_inv]⟩

omit [GrpObj G] in
/-- `R`-sections of a separated `G` are determined by their generic fibres. -/
theorem section_unique [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    [IsSeparated G.hom] {s s' : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    (h : (Over.pullback (Spec.algebraMap R K)).map s =
      (Over.pullback (Spec.algebraMap R K)).map s') : s = s' := by
  have hl : pullback.fst (𝟙 (Spec (.of R))) (Spec.algebraMap R K) ≫ s.left =
      pullback.fst _ _ ≫ s'.left := by
    have := congrArg (fun g ↦ g.left ≫ pullback.fst G.hom (Spec.algebraMap R K)) h
    simpa [Over.pullback_map_left] using this
  have hfst : pullback.fst (𝟙 (Spec (.of R))) (Spec.algebraMap R K) =
      pullback.snd (𝟙 _) (Spec.algebraMap R K) ≫ Spec.algebraMap R K := by
    rw [← pullback.condition, Category.comp_id]
  rw [hfst] at hl
  have := isDominant_specAlgebraMap (R := R) (K := K)
  have : IsReduced (𝟙_ (Over (Spec (.of R)))).left := inferInstanceAs (IsReduced (Spec (.of R)))
  ext1
  exact ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w s, Over.w s']) _ hl

section Sections

variable [IsMonHom eK.hom]

/-- The `R`-section of `G` extending a point of `sectionSubgroup G eK`. -/
def sectionOf {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} (hx : x ∈ sectionSubgroup G eK) :
    𝟙_ (Over (Spec (.of R))) ⟶ G :=
  hx.choose

theorem sectionOf_spec {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hx : x ∈ sectionSubgroup G eK) :
    (Over.pullback (Spec.algebraMap R K)).map (sectionOf G eK hx) ≫ eK.hom =
      Functor.OplaxMonoidal.η (Over.pullback (Spec.algebraMap R K)) ≫ x :=
  hx.choose_spec

/-- The section extending a point is unique. -/
theorem eq_sectionOf [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    [IsSeparated G.hom] {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hx : x ∈ sectionSubgroup G eK) {s : 𝟙_ (Over (Spec (.of R))) ⟶ G}
    (hs : (Over.pullback (Spec.algebraMap R K)).map s ≫ eK.hom =
      Functor.OplaxMonoidal.η (Over.pullback (Spec.algebraMap R K)) ≫ x) :
    s = sectionOf G eK hx :=
  section_unique G ((cancel_mono eK.hom).mp (hs.trans (sectionOf_spec G eK hx).symm))

/-- The component quotient `A(K) / G(R)`. -/
abbrev ComponentQuotient : Type u :=
  (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) ⧸ sectionSubgroup G eK

open Classical in
/-- Chosen coset representatives of `ComponentQuotient G eK`, with `cosetRep G eK 1 = 1`. -/
def cosetRep (c : ComponentQuotient G eK) : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver :=
  if c = 1 then 1 else c.out

theorem cosetRep_one : cosetRep G eK 1 = 1 := by simp [cosetRep]

theorem mk_cosetRep (c : ComponentQuotient G eK) :
    (QuotientGroup.mk (cosetRep G eK c) : ComponentQuotient G eK) = c := by
  unfold cosetRep
  split_ifs with h
  · rw [h, QuotientGroup.mk_one]
  · exact QuotientGroup.out_eq' c

theorem cosetRep_inv_mul_mem_iff (c c' : ComponentQuotient G eK) :
    (cosetRep G eK c')⁻¹ * cosetRep G eK c ∈ sectionSubgroup G eK ↔ c' = c := by
  rw [← QuotientGroup.eq, mk_cosetRep, mk_cosetRep]

end Sections

/-! ### 4. Transported translations on the generic fibre of `G` -/

/-- Translation by a `K`-point `z` of `A`, transported to the generic fibre of `G` along `eK`. -/
def transOver (z : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    (Over.pullback (Spec.algebraMap R K)).obj G ⟶ (Over.pullback (Spec.algebraMap R K)).obj G :=
  eK.hom ≫ (TauCeti.leftTranslation z).hom ≫ eK.inv

omit [GrpObj G] in
theorem transOver_comp (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    transOver G eK a ≫ transOver G eK b = transOver G eK (b * a) := by
  simp only [transOver, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (TauCeti.leftTranslation a).hom, leftTranslation_hom_comp_hom]

omit [GrpObj G] in
theorem transOver_one : transOver G eK 1 = 𝟙 _ := by
  simp [transOver, leftTranslation_one_hom]

theorem transOver_eq [IsMonHom eK.hom] (z : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    transOver G eK z = (toUnit _ ≫ z ≫ eK.inv) * 𝟙 _ := by
  simp [transOver, TauCeti.leftTranslation_hom, MonObj.mul_comp, MonObj.comp_mul]

/-- The counit `G_K ⟶ G` is multiplicative on points. -/
theorem mul_left_fst {W : Over (Spec (.of K))}
    (u v : W ⟶ (Over.pullback (Spec.algebraMap R K)).obj G) :
    (u * v).left ≫ pullback.fst G.hom (Spec.algebraMap R K) =
      pullback.lift (u.left ≫ pullback.fst G.hom _) (v.left ≫ pullback.fst G.hom _)
        (by simp only [Category.assoc, pullback.condition]; rw [← Category.assoc,
          ← Category.assoc]; exact congrArg (· ≫ _) ((Over.w u).trans (Over.w v).symm)) ≫
        μ[G].left := by
  change (lift u v ≫ Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap R K)) G G ≫
    (Over.pullback (Spec.algebraMap R K)).map μ[G]).left ≫ _ = _
  simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst, pullback.lift_fst,
      ← Category.assoc, Over.lift_left, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd, pullback.lift_snd,
      ← Category.assoc, Over.lift_left, pullback.lift_snd]

end Lib.AlgebraicGeometry.Neron.Existence
