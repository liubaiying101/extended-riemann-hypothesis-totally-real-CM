module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# `S`-Dense Open Subschemes and `S`-Rational Maps (BLR §2.5)

Formalizes fibrewise-dense (`S`-dense) open subschemes, `S`-partial maps, `S`-rational maps,
domains of definition, and `S`-birational maps over an arbitrary base scheme `S`, following
Bosch–Lütkebohmert–Raynaud, *Néron Models*, §2.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. `S`-dense open subschemes -/

/-- An open subscheme `U ⊆ X` is **`S`-dense** (fibrewise dense) over `f : X ⟶ S` if for every
point `s : S`, the intersection of `U` with the fibre over `s` is dense in that fibre. -/
def IsSDense {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) : Prop :=
  ∀ s : S, Dense (f.fiberι s ⁻¹' (U : Set X))

namespace IsSDense

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

/-- An open `U` is `S`-dense iff `U ∩ f⁻¹{s}` is dense in the subspace `f⁻¹{s}` for all `s`. -/
theorem iff_dense_subspace (U : X.Opens) :
    IsSDense f U ↔ ∀ s : S, Dense ((Subtype.val : f ⁻¹' {s} → X) ⁻¹' (U : Set X)) := by
  refine forall_congr' fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.preimage (f.fiberHomeo s).symm.isOpenMap
    simpa [Set.preimage_preimage, f.fiberHomeo_apply] using this
  · exact h.preimage (f.fiberHomeo s).isOpenMap

/-- The top open `⊤` is `S`-dense. -/
theorem top (f : X ⟶ S) : IsSDense f ⊤ := fun _ ↦ by
  simp [dense_univ]

/-- `S`-density is monotone in the open subscheme. -/
theorem mono {U V : X.Opens} (hUV : U ≤ V) (hU : IsSDense f U) : IsSDense f V :=
  fun s ↦ (hU s).mono (Set.preimage_mono hUV)

/-- The intersection of two `S`-dense open subschemes is `S`-dense. -/
theorem inf {U V : X.Opens} (hU : IsSDense f U) (hV : IsSDense f V) : IsSDense f (U ⊓ V) :=
  fun s ↦ (hU s).inter_of_isOpen_left (hV s) (U.isOpen.preimage (f.fiberι s).continuous)

/-- Every `S`-dense open subscheme is dense in the total space `X`. -/
theorem dense {U : X.Opens} (hU : IsSDense f U) : Dense (U : Set X) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨x, hxW⟩
  obtain ⟨⟨y, _⟩, hyU, hyW⟩ := ((iff_dense_subspace U).mp hU (f x)).inter_open_nonempty
    _ (hW.preimage continuous_subtypeVal) ⟨⟨x, rfl⟩, hxW⟩
  exact ⟨y, hyU, hyW⟩

/-- An `S`-dense open subscheme of a reduced scheme is scheme-theoretically dominant. -/
theorem isSchemeTheoreticallyDominant [IsReduced X] {U : X.Opens} (hU : IsSDense f U) :
    IsSchemeTheoreticallyDominant U.ι :=
  have : IsDominant U.ι := ⟨by simpa [DenseRange, Scheme.Opens.range_ι] using hU.dense⟩
  .of_isDominant _

/-- Pulling back an `S`-dense open along a universally open morphism over `S` preserves
`S`-density. -/
theorem preimage_of_universallyOpen {h : Y ⟶ X} [UniversallyOpen h] (hh : h ≫ f = g)
    {U : X.Opens} (hU : IsSDense f U) : IsSDense g (h ⁻¹ᵁ U) := by
  intro s
  let hs : g.fiber s ⟶ f.fiber s :=
    pullback.lift (g.fiberι s ≫ h) (g.fiberToSpecResidueField s) (by rw [Category.assoc, hh, g.fiber_fac])
  have hsnd : hs ≫ f.fiberToSpecResidueField s = g.fiberToSpecResidueField s := pullback.lift_snd _ _ _
  have hpb : IsPullback hs (g.fiberι s) (f.fiberι s) h := by
    refine .of_right (h₁₂ := f.fiberToSpecResidueField s) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
    rw [hsnd, hh]
    exact (IsPullback.of_hasPullback g (S.fromSpecResidueField s)).flip
  have : UniversallyOpen hs := MorphismProperty.of_isPullback hpb.flip ‹_›
  have hfst : hs ≫ f.fiberι s = g.fiberι s ≫ h := pullback.lift_fst _ _ _
  have heq : g.fiberι s ⁻¹' ((h ⁻¹ᵁ U : Y.Opens) : Set Y) =
      hs ⁻¹' (f.fiberι s ⁻¹' (U : Set X)) := by
    ext x
    change h (g.fiberι s x) ∈ U ↔ f.fiberι s (hs x) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfst]
  rw [heq]
  exact (hU s).preimage hs.isOpenMap

/-- The restriction of an `S`-dense open `U` to an `S`-dense open `V` is `S`-dense in `V`. -/
theorem restrict {U V : X.Opens} (hU : IsSDense f U) :
    IsSDense (V.ι ≫ f) (V.ι ⁻¹ᵁ U) :=
  hU.preimage_of_universallyOpen rfl

/-- The image in `X` of an `S`-dense open of an `S`-dense open `V ⊆ X` is `S`-dense in `X`. -/
theorem image_of_isSDense {V : X.Opens} (hV : IsSDense f V) {W : V.toScheme.Opens}
    (hW : IsSDense (V.ι ≫ f) W) : IsSDense f (V.ι ''ᵁ W) := by
  rw [iff_dense_subspace] at hV hW ⊢
  intro s
  rw [dense_iff_inter_open]
  intro O hO ⟨x, hxO⟩
  obtain ⟨⟨z, hz_fib⟩, hzO, hzV⟩ := (hV s).inter_open_nonempty O hO ⟨x, hxO⟩
  let φ : ((V.ι ≫ f) ⁻¹' {s} : Set V.toScheme) → (f ⁻¹' {s} : Set X) := fun y ↦ ⟨y.1.1, y.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (continuous_subtypeVal.comp (continuous_subtypeVal (X := V.toScheme))) _
  obtain ⟨⟨⟨y, hyV⟩, hy_fib⟩, hyO, hyW⟩ := (hW s).inter_open_nonempty
    (φ ⁻¹' O) (hO.preimage hφ) ⟨⟨⟨z, hzV⟩, hz_fib⟩, hzO⟩
  exact ⟨⟨y, hy_fib⟩, hyO, ⟨⟨y, hyV⟩, hyW, rfl⟩⟩

/-- For universally open morphisms `f : X ⟶ S` and `g : Y ⟶ S`, the fibre product of `S`-dense
opens `U ⊆ X` and `V ⊆ Y` is `S`-dense in `X ×_S Y`. -/
theorem pullback_inf [UniversallyOpen f] [UniversallyOpen g]
    {U : X.Opens} {V : Y.Opens} (hU : IsSDense f U) (hV : IsSDense g V) :
    IsSDense (pullback.fst f g ≫ f) (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) :=
  (hU.preimage_of_universallyOpen rfl).inf
    (hV.preimage_of_universallyOpen pullback.condition.symm)

end IsSDense

/-! ### 2. `S`-partial maps and `S`-rational maps (BLR §2.5/1–2) -/

/-- A partial `S`-morphism from `X` to `Y` defined on an `S`-dense open subscheme of `X`. -/
structure SPartialMap {S : Scheme.{u}} (X Y : Over S) where
  domain : X.left.Opens
  sDense_domain : IsSDense X.hom domain
  hom : domain.toScheme ⟶ Y.left
  over : hom ≫ Y.hom = domain.ι ≫ X.hom

namespace SPartialMap

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- Restrict an `S`-partial map to a smaller `S`-dense open. -/
def restrict (f : SPartialMap X Y) (W : X.left.Opens) (hW : IsSDense X.hom W)
    (hWf : W ≤ f.domain) : SPartialMap X Y where
  domain := W
  sDense_domain := hW
  hom := X.left.homOfLE hWf ≫ f.hom
  over := by rw [Category.assoc, f.over, Scheme.homOfLE_ι_assoc]

/-- View an actual `S`-morphism `X ⟶ Y` as an `S`-partial map defined on `⊤`. -/
def ofHom (f : X ⟶ Y) : SPartialMap X Y where
  domain := ⊤
  sDense_domain := IsSDense.top X.hom
  hom := (⊤ : X.left.Opens).ι ≫ f.left
  over := by rw [Category.assoc, Over.w]

/-- Post-composition of an `S`-partial map with an `S`-morphism. -/
def compHom (f : SPartialMap X Y) (g : Y ⟶ Z) : SPartialMap X Z where
  domain := f.domain
  sDense_domain := f.sDense_domain
  hom := f.hom ≫ g.left
  over := by rw [Category.assoc, Over.w, f.over]

/-- Two `S`-partial maps are equivalent if they agree on some `S`-dense open contained in both
domains. -/
def Equiv (f g : SPartialMap X Y) : Prop :=
  ∃ (W : X.left.Opens) (hW : IsSDense X.hom W) (hWf : W ≤ f.domain) (hWg : W ≤ g.domain),
    (f.restrict W hW hWf).hom = (g.restrict W hW hWg).hom

theorem equiv_refl (f : SPartialMap X Y) : Equiv f f :=
  ⟨f.domain, f.sDense_domain, le_rfl, le_rfl, rfl⟩

theorem equiv_symm {f g : SPartialMap X Y} (h : Equiv f g) : Equiv g f :=
  let ⟨W, hW, hWf, hWg, heq⟩ := h; ⟨W, hW, hWg, hWf, heq.symm⟩

theorem equiv_trans {f g k : SPartialMap X Y} (h₁ : Equiv f g) (h₂ : Equiv g k) :
    Equiv f k := by
  rcases h₁ with ⟨W₁, hW₁, h₁f, h₁g, heq₁⟩
  rcases h₂ with ⟨W₂, hW₂, h₂g, h₂k, heq₂⟩
  refine ⟨W₁ ⊓ W₂, hW₁.inf hW₂, inf_le_left.trans h₁f, inf_le_right.trans h₂k, ?_⟩
  simp only [restrict] at heq₁ heq₂ ⊢
  rw [← Scheme.homOfLE_homOfLE _ inf_le_left h₁f, Category.assoc, heq₁,
    Scheme.homOfLE_homOfLE_assoc _ inf_le_left h₁g,
    ← Scheme.homOfLE_homOfLE_assoc _ inf_le_right h₂g, heq₂,
    Scheme.homOfLE_homOfLE_assoc]

instance setoid (X Y : Over S) : Setoid (SPartialMap X Y) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- When `X` is reduced and `Y` is separated over `S`, equivalent `S`-partial maps agree on the
intersection of their domains. -/
theorem restrict_eq_of_equiv [IsReduced X.left] [IsSeparated Y.hom]
    {f g : SPartialMap X Y} (h : Equiv f g) :
    X.left.homOfLE (inf_le_left : f.domain ⊓ g.domain ≤ f.domain) ≫ f.hom =
      X.left.homOfLE (inf_le_right : f.domain ⊓ g.domain ≤ g.domain) ≫ g.hom := by
  rcases h with ⟨W, hW, hWf, hWg, heq⟩
  have hWfg : W ≤ f.domain ⊓ g.domain := le_inf hWf hWg
  have : IsSchemeTheoreticallyDominant (X.left.homOfLE hWfg) :=
    Opens.isSchemeTheoreticallyDominant_homOfLE
      (hW.dense.closure_eq.symm ▸ Set.subset_univ _) hWfg
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (X.left.homOfLE hWfg) Y.hom ?_ ?_
  · rw [Category.assoc, f.over, Scheme.homOfLE_ι_assoc,
      Category.assoc, g.over, Scheme.homOfLE_ι_assoc]
  · simp only [restrict] at heq
    rw [Scheme.homOfLE_homOfLE_assoc, heq, Scheme.homOfLE_homOfLE_assoc]

end SPartialMap

/-- An **`S`-rational map** from `X` to `Y` (BLR §2.5 Def. 1): an equivalence class of `S`-partial
maps defined on `S`-dense open subschemes of `X`. -/
def SRationalMap {S : Scheme.{u}} (X Y : Over S) : Type u :=
  Quotient (SPartialMap.setoid X Y)

namespace SRationalMap

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- The `S`-rational map represented by an `S`-partial map. -/
def mk (f : SPartialMap X Y) : SRationalMap X Y := Quotient.mk _ f

/-- The `S`-rational map induced by an `S`-morphism. -/
def ofHom (f : X ⟶ Y) : SRationalMap X Y := mk (SPartialMap.ofHom f)

/-- Equality criterion for `S`-rational maps. -/
theorem mk_eq_iff {f g : SPartialMap X Y} : mk f = mk g ↔ SPartialMap.Equiv f g :=
  Quotient.eq

/-- Post-composition of an `S`-rational map with an `S`-morphism. -/
def compHom (φ : SRationalMap X Y) (g : Y ⟶ Z) : SRationalMap X Z :=
  Quotient.lift (fun f ↦ mk (f.compHom g)) (by
    intro f₁ f₂ ⟨W, hW, h₁, h₂, heq⟩
    exact mk_eq_iff.mpr ⟨W, hW, h₁, h₂, by
      simp only [SPartialMap.restrict, SPartialMap.compHom] at heq ⊢
      rw [← Category.assoc, ← Category.assoc, heq]⟩) φ

/-- The **domain of definition** `dom(φ)` of an `S`-rational map `φ` (BLR §2.5/2): the union of
the domains of all `S`-partial-map representatives of `φ`. -/
def domain (φ : SRationalMap X Y) : X.left.Opens :=
  sSup { U : X.left.Opens | ∃ f : SPartialMap X Y, mk f = φ ∧ f.domain = U }

/-- The domain of definition of any `S`-rational map is `S`-dense. -/
theorem isSDense_domain (φ : SRationalMap X Y) : IsSDense X.hom φ.domain := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep φ
  exact f.sDense_domain.mono (le_sSup ⟨f, rfl, rfl⟩)

/-- Every representative's domain is contained in `φ.domain`. -/
theorem domain_le_domain {f : SPartialMap X Y} : f.domain ≤ (mk f).domain :=
  le_sSup ⟨f, rfl, rfl⟩

/-- **Maximal representative** (BLR §2.5/2): when `X` is reduced and `Y` is separated over `S`,
an `S`-rational map `φ` extends to an `S`-partial map on its full domain of definition
`φ.domain`. -/
theorem exists_maxPartialMap [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y) :
    ∃ f : SPartialMap X Y, f.domain = φ.domain ∧ mk f = φ := by
  have hle : ∀ i : { f : SPartialMap X Y // mk f = φ }, i.1.domain ≤ φ.domain :=
    fun i ↦ (domain_le_domain (f := i.1)).trans_eq (congrArg SRationalMap.domain i.2)
  let 𝒰 : φ.domain.toScheme.OpenCover :=
    { I₀ := { f : SPartialMap X Y // mk f = φ }
      X i := i.1.domain.toScheme
      f i := X.left.homOfLE (hle i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨U, ⟨f, hf, rfl⟩, hxU⟩ := Opens.mem_sSup.mp x.property
        exact ⟨⟨f, hf⟩, ⟨x.val, hxU⟩, Subtype.ext (by simp)⟩ }
  let hom : φ.domain.toScheme ⟶ Y.left := 𝒰.glueMorphisms (fun i ↦ i.1.hom) (fun i j ↦ by
    have hpb := isPullback_opens_inf_le (hle i) (hle j)
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc,
      hpb.isoPullback_hom_snd_assoc]
    exact SPartialMap.restrict_eq_of_equiv (mk_eq_iff.mp (i.2.trans j.2.symm)))
  have hover : hom ≫ Y.hom = φ.domain.ι ≫ X.hom := 𝒰.hom_ext _ _ fun i ↦ by
    dsimp [hom]
    rw [𝒰.ι_glueMorphisms_assoc, i.1.over]
    simp [𝒰]
  let fmax : SPartialMap X Y := ⟨φ.domain, φ.isSDense_domain, hom, hover⟩
  refine ⟨fmax, rfl, ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exists_rep φ
  have hg' : mk g = φ := hg
  rw [← hg', mk_eq_iff]
  refine ⟨g.domain, g.sDense_domain, (hle ⟨g, hg'⟩), le_rfl, ?_⟩
  simp only [SPartialMap.restrict, Scheme.homOfLE_rfl, Category.id_comp]
  exact 𝒰.ι_glueMorphisms _ _ ⟨g, hg'⟩

/-- The canonical maximal `S`-partial map representative of `φ`. -/
def toMaxPartialMap [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y) :
    SPartialMap X Y :=
  (exists_maxPartialMap φ).choose

/-- The domain of `φ.toMaxPartialMap` is `φ.domain`. -/
@[simp]
theorem toMaxPartialMap_domain [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y) :
    φ.toMaxPartialMap.domain = φ.domain :=
  (exists_maxPartialMap φ).choose_spec.1

/-- `φ.toMaxPartialMap` represents `φ`. -/
@[simp]
theorem mk_toMaxPartialMap [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y) :
    mk φ.toMaxPartialMap = φ :=
  (exists_maxPartialMap φ).choose_spec.2

/-- If `φ.domain = ⊤`, `φ` upgrades to a global `S`-morphism `X ⟶ Y`. -/
def toHom [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y)
    (hdom : φ.domain = ⊤) : X ⟶ Y :=
  haveI : IsIso φ.toMaxPartialMap.domain.ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _
      (by rw [Scheme.Opens.opensRange_ι, φ.toMaxPartialMap_domain, hdom])
  Over.homMk
    (inv (Scheme.Opens.ι φ.toMaxPartialMap.domain) ≫ φ.toMaxPartialMap.hom)
    (by rw [Category.assoc, φ.toMaxPartialMap.over, IsIso.inv_hom_id_assoc])

/-- `ofHom` recovers `φ` from `φ.toHom hdom`. -/
theorem ofHom_toHom [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y)
    (hdom : φ.domain = ⊤) : ofHom (φ.toHom hdom) = φ := by
  conv_rhs => rw [← mk_toMaxPartialMap φ]
  rw [ofHom, mk_eq_iff]
  refine ⟨φ.toMaxPartialMap.domain, φ.toMaxPartialMap.sDense_domain, le_top, le_rfl, ?_⟩
  simp only [SPartialMap.restrict, SPartialMap.ofHom, toHom, Over.homMk_left,
    Scheme.homOfLE_ι_assoc, Scheme.homOfLE_rfl, Category.id_comp, IsIso.hom_inv_id_assoc]

/-- `φ.domain = ⊤` iff `φ` comes from an `S`-morphism `X ⟶ Y`. -/
theorem domain_eq_top_iff [IsReduced X.left] [IsSeparated Y.hom] (φ : SRationalMap X Y) :
    φ.domain = ⊤ ↔ ∃ g : X ⟶ Y, ofHom g = φ :=
  ⟨fun h ↦ ⟨φ.toHom h, φ.ofHom_toHom h⟩, fun ⟨g, hg⟩ ↦
    top_le_iff.mp (hg ▸ domain_le_domain (f := SPartialMap.ofHom g))⟩

/-- An `S`-partial map is **`S`-dominant** if the preimage of every `S`-dense open of `Y` is
`S`-dense in `X`. -/
def IsSDominant (f : SPartialMap X Y) : Prop :=
  ∀ V : Y.left.Opens, IsSDense Y.hom V → IsSDense (f.domain.ι ≫ X.hom) (f.hom ⁻¹ᵁ V)

/-- Composition of an `S`-dominant partial map with an `S`-partial map. -/
theorem exists_compPartial (f : SPartialMap X Y) (hf : IsSDominant f) (g : SPartialMap Y Z) :
    ∃ fg : SPartialMap X Z, fg.domain = f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ g.domain) ∧
      (f.hom ⁻¹ᵁ g.domain).ι ≫ f.hom ≫ Y.hom = (f.hom ⁻¹ᵁ g.domain).ι ≫ f.domain.ι ≫ X.hom := by
  refine ⟨⟨f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ g.domain),
    f.sDense_domain.image_of_isSDense (hf g.domain g.sDense_domain),
    (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ (f.hom ∣_ g.domain) ≫ g.hom, ?_⟩,
    rfl, by rw [f.over]⟩
  rw [Category.assoc, Category.assoc, g.over, morphismRestrict_ι_assoc, f.over,
    Scheme.Hom.isoImage_inv_ι_assoc]

end SRationalMap

/-! ### 3. `S`-birational isomorphisms -/

/-- An **`S`-birational isomorphism** between `X` and `Y` over `S`: an `S`-isomorphism between
`S`-dense open subschemes `U ⊆ X` and `V ⊆ Y`. -/
structure SBirationalIso {S : Scheme.{u}} (X Y : Over S) where
  source : X.left.Opens
  sDense_source : IsSDense X.hom source
  target : Y.left.Opens
  sDense_target : IsSDense Y.hom target
  iso : source.toScheme ≅ target.toScheme
  over : iso.hom ≫ target.ι ≫ Y.hom = source.ι ≫ X.hom

namespace SBirationalIso

variable {S : Scheme.{u}} {X Y : Over S}

/-- The underlying `S`-partial map of an `S`-birational isomorphism. -/
def toPartialMap (e : SBirationalIso X Y) : SPartialMap X Y where
  domain := e.source
  sDense_domain := e.sDense_source
  hom := e.iso.hom ≫ e.target.ι
  over := by rw [Category.assoc, e.over]

/-- The inverse `S`-birational isomorphism. -/
def symm (e : SBirationalIso X Y) : SBirationalIso Y X where
  source := e.target
  sDense_source := e.sDense_target
  target := e.source
  sDense_target := e.sDense_source
  iso := e.iso.symm
  over := by rw [Iso.symm_hom, Iso.inv_comp_eq, e.over]

/-- The partial map of an `S`-birational isomorphism is `S`-dominant. -/
theorem isSDominant_toPartialMap (e : SBirationalIso X Y) :
    SRationalMap.IsSDominant e.toPartialMap := by
  intro V hV
  have : IsOpenImmersion e.toPartialMap.hom := by
    dsimp [toPartialMap]; infer_instance
  exact hV.preimage_of_universallyOpen e.toPartialMap.over

end SBirationalIso

end Lib.AlgebraicGeometry.Neron.Existence
