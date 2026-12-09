module

public import Lib.HilbertModularForms.Silliman.ConstTerm.DisjointLinearization
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitAbelianOpen
public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Invariant Dense Codimension-`≥ 2` Abelian Open on `mkExactMuNGlobalCover`

Constructs the strictly `C.σY'`-invariant dense abelian open `exactCoverAbelianOpen M 𝔫 KD` inside
`(mkExactMuNGlobalCover M 𝔫 KD).Y'`, together with its pairwise disjoint component sub-opens
`exactCoverSubOpen` and open-immersion isomorphisms `exactCoverSubOpenIso` to
`orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section ExactCoverAbelianOpen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma isOpenImmersion_sigma_ι {ι : Type} (Y : ι → Scheme.{0}) (i : ι) :
    IsOpenImmersion (Sigma.ι Y i) := inferInstance

/-- Strict `OrbitBorelGroup`-invariance of `orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o)`. -/
theorem isInvariant_orbitGaloisAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (K : OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o)).IsInvariant
      (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) K) := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ ?_
  let := isIntegral_orbitBaseScheme M 𝔫 (orbitBaseClass 𝔫 o)
  let := isIntegral_orbitTorsionScheme M 𝔫 (orbitBaseClass 𝔫 o)
  let := isDominant_orbitTorsionToBase M 𝔫 (orbitBaseClass 𝔫 o)
  exact orbitGaloisAct_preimage_abelianOpen M 𝔫 (orbitBaseClass 𝔫 o)
    (borelGaloisToFull _ _ _ _ _ g)

/-- Per-orbit scheme summand `∐ _ : OrbitQ 𝔫, orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)`. -/
abbrev exactCoverOrbitSummand (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Scheme.{0} :=
  ∐ fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)

/-- Component open immersion `orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o) ⟶ C.Y'` for `(o, q)`. -/
def exactCoverCompι (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o) ⟶ (mkExactMuNGlobalCover M 𝔫 KD).Y' :=
  Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) q ≫
    Sigma.ι (exactCoverOrbitSummand M 𝔫) o

instance instIsOpenImmersion_exactCoverCompι (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (exactCoverCompι M 𝔫 KD o q) := by
  dsimp only [exactCoverCompι]
  have h1 := isOpenImmersion_sigma_ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) q
  have h2 := isOpenImmersion_sigma_ι (exactCoverOrbitSummand M 𝔫) o
  exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2

/-- Equivariance of `exactCoverCompι` under `(mkExactMuNGlobalCover M 𝔫 KD).σY'`. -/
theorem exactCoverCompι_act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (g : (mkExactMuNGlobalCover M 𝔫 KD).G) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    exactCoverCompι M 𝔫 KD o q ≫ ((mkExactMuNGlobalCover M 𝔫 KD).σY' g).asIso.hom =
      (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o) ((g.1 o).1.1 q)).asIso.hom ≫
        exactCoverCompι M 𝔫 KD o ((g.1 o).1.2 • q) := by
  let tw (i : OrbitIndex 𝔫) :=
    twistedWreathCoprodAction (π := orbitBorelProj M 𝔫 (orbitBaseClass 𝔫 i) (KD i))
      (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 i) (KD i))
  change (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) q ≫
      Sigma.ι (exactCoverOrbitSummand M 𝔫) o) ≫
      Sigma.desc (fun i ↦ (tw i (g.1 i)).asIso.hom ≫ Sigma.ι (exactCoverOrbitSummand M 𝔫) i) =
    (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o) ((g.1 o).1.1 q)).asIso.hom ≫
      Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) ((g.1 o).1.2 • q) ≫
      Sigma.ι (exactCoverOrbitSummand M 𝔫) o
  rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, ← Category.assoc]
  change (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) q ≫
      Sigma.desc (fun q' ↦
        (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o) ((g.1 o).1.1 q')).asIso.hom ≫
        Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) ((g.1 o).1.2 • q'))) ≫
      Sigma.ι (exactCoverOrbitSummand M 𝔫) o = _
  rw [colimit.ι_desc, Cofan.mk_ι_app, Category.assoc]

/-- Component abelian open `U_{o,q} ⊆ C.Y'`. -/
def exactCoverCompOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : (mkExactMuNGlobalCover M 𝔫 KD).Y'.Opens :=
  ((orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ exactCoverCompι M 𝔫 KD o q).opensRange

/-- Strictly `C.σY'`-invariant abelian open `U_glob = ⋃_{o,q} U_{o,q}` inside
`(mkExactMuNGlobalCover M 𝔫 KD).Y'`. -/
def exactCoverAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    (mkExactMuNGlobalCover M 𝔫 KD).Y'.Opens :=
  ⨆ p : (Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫), exactCoverCompOpen M 𝔫 KD p.1 p.2

theorem exactCoverCompι_injective_pair (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    {y₁ : orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁)}
    {y₂ : orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₂)}
    (h : exactCoverCompι M 𝔫 KD o₁ q₁ y₁ = exactCoverCompι M 𝔫 KD o₂ q₂ y₂) :
    o₁ = o₂ ∧ q₁ = q₂ := by
  have h0 : Sigma.ι (exactCoverOrbitSummand M 𝔫) o₁
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁)) q₁ y₁) =
      Sigma.ι (exactCoverOrbitSummand M 𝔫) o₂
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₂)) q₂ y₂) := h
  have h1 : AlgebraicGeometry.sigmaMk (exactCoverOrbitSummand M 𝔫)
      ⟨o₁, Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁)) q₁ y₁⟩ =
      AlgebraicGeometry.sigmaMk (exactCoverOrbitSummand M 𝔫)
      ⟨o₂, Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₂)) q₂ y₂⟩ := by
    simpa using h0
  have h2 := (AlgebraicGeometry.sigmaMk (exactCoverOrbitSummand M 𝔫)).injective h1
  have ho : o₁ = o₂ := congrArg Sigma.fst h2
  subst ho
  have h2' : Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁)) q₁ y₁ =
      Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁)) q₂ y₂ :=
    eq_of_heq (Sigma.ext_iff.mp h2).2
  have h3 : AlgebraicGeometry.sigmaMk (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁))
      ⟨q₁, y₁⟩ =
      AlgebraicGeometry.sigmaMk (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁))
      ⟨q₂, y₂⟩ := by
    simpa using h2'
  have hq : q₁ = q₂ := congrArg Sigma.fst
    ((AlgebraicGeometry.sigmaMk (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o₁))).injective h3)
  exact ⟨rfl, hq⟩

theorem exactCoverCompι_surjective (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (x : (mkExactMuNGlobalCover M 𝔫 KD).Y') :
    ∃ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)),
      exactCoverCompι M 𝔫 KD o q y = x := by
  obtain ⟨⟨o, z⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk (exactCoverOrbitSummand M 𝔫)).surjective x
  obtain ⟨⟨q, y⟩, rfl⟩ :=
    (AlgebraicGeometry.sigmaMk (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o))).surjective z
  refine ⟨o, q, y, ?_⟩
  change Sigma.ι (exactCoverOrbitSummand M 𝔫) o
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) q y) = _
  simp

theorem mem_exactCoverAbelianOpen_comp (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)) :
    exactCoverCompι M 𝔫 KD o q y ∈ exactCoverAbelianOpen M 𝔫 KD ↔
      y ∈ orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o) := by
  constructor
  · intro hx
    obtain ⟨⟨o', q'⟩, ⟨⟨y', hy'⟩, heq⟩⟩ := Opens.mem_iSup.mp hx
    obtain ⟨ho, hq⟩ := exactCoverCompι_injective_pair M 𝔫 KD heq
    subst ho; subst hq
    have hy : y' = y := (exactCoverCompι M 𝔫 KD o' q').isOpenEmbedding.injective heq
    exact hy ▸ hy'
  · intro hy
    exact Opens.mem_iSup.mpr ⟨⟨o, q⟩, ⟨⟨y, hy⟩, rfl⟩⟩

theorem isInvariant_exactCoverAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    (exactCoverAbelianOpen M 𝔫 KD).IsInvariant (mkExactMuNGlobalCover M 𝔫 KD).σY' := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ SetLike.ext fun x ↦ ?_
  obtain ⟨o, q, y, rfl⟩ := exactCoverCompι_surjective M 𝔫 KD x
  change ((mkExactMuNGlobalCover M 𝔫 KD).σY' g).asIso.hom (exactCoverCompι M 𝔫 KD o q y) ∈
      exactCoverAbelianOpen M 𝔫 KD ↔
    exactCoverCompι M 𝔫 KD o q y ∈ exactCoverAbelianOpen M 𝔫 KD
  rw [← Scheme.Hom.comp_apply, exactCoverCompι_act, Scheme.Hom.comp_apply,
    mem_exactCoverAbelianOpen_comp, mem_exactCoverAbelianOpen_comp]
  exact (isInvariant_orbitGaloisAbelianOpen M 𝔫 o (KD o)).apply_mem_iff ((g.1 o).1.1 q)

theorem dense_exactCoverAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    Dense (exactCoverAbelianOpen M 𝔫 KD : Set (mkExactMuNGlobalCover M 𝔫 KD).Y') := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hxV⟩
  obtain ⟨o, q, y, rfl⟩ := exactCoverCompι_surjective M 𝔫 KD x
  let c₀ := orbitBaseClass 𝔫 o
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : AlgebraicGeometry.IsIntegral (orbitGaloisScheme M 𝔫 c₀) := isIntegral_galoisScheme _ _ _
  have hV' : IsOpen ((exactCoverCompι M 𝔫 KD o q).base ⁻¹' V) :=
    hV.preimage (exactCoverCompι M 𝔫 KD o q).continuous
  obtain ⟨u, hu⟩ := nonempty_orbitGaloisAbelianOpen M 𝔫 c₀
  obtain ⟨z, -, hzV, hzU⟩ :=
    PreirreducibleSpace.isPreirreducible_univ _ _ hV' (orbitGaloisAbelianOpen M 𝔫 c₀).isOpen
      ⟨y, trivial, hxV⟩ ⟨u, trivial, hu⟩
  exact ⟨exactCoverCompι M 𝔫 KD o q z, hzV, (mem_exactCoverAbelianOpen_comp M 𝔫 KD o q z).mpr hzU⟩

private lemma coheight_le_of_isOpenImmersion {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : Order.coheight x ≤ Order.coheight (f x) := by
  refine Order.coheight_le fun p hp ↦ ?_
  have hstrict : StrictMono f.base := by
    intro a b hab
    have hsp : f.base b ⤳ f.base a :=
      (Scheme.le_iff_specializes.mp hab.le).map f.continuous
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hge ↦ hab.ne ?_⟩
    exact f.isOpenEmbedding.injective
      (Specializes.antisymm (Scheme.le_iff_specializes.mp hge) hsp).eq
  let q : LTSeries Y := p.map f.base hstrict
  have hq : q.head = f x := congrArg f.base hp
  exact hq ▸ Order.length_le_coheight_head (p := q)

theorem two_le_coheight_exactCoverAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (hcodim : ∀ o : OrbitIndex 𝔫,
      ∀ y ∉ orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o), 2 ≤ Order.coheight y) :
    ∀ x ∉ exactCoverAbelianOpen M 𝔫 KD, 2 ≤ Order.coheight x := by
  intro x hx
  obtain ⟨o, q, y, rfl⟩ := exactCoverCompι_surjective M 𝔫 KD x
  have hy : y ∉ orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o) :=
    fun h ↦ hx ((mem_exactCoverAbelianOpen_comp M 𝔫 KD o q y).mpr h)
  exact (hcodim o y hy).trans (coheight_le_of_isOpenImmersion (exactCoverCompι M 𝔫 KD o q) y)

/-- Component open `W ⟨o, q⟩` inside `(exactCoverAbelianOpen M 𝔫 KD).toScheme`. -/
def exactCoverSubOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (exactCoverAbelianOpen M 𝔫 KD).toScheme.Opens :=
  (exactCoverAbelianOpen M 𝔫 KD).ι ⁻¹ᵁ exactCoverCompOpen M 𝔫 KD idx.1 idx.2

theorem pairwise_disjoint_exactCoverSubOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    Pairwise (Disjoint on exactCoverSubOpen M 𝔫 KD) := by
  rintro ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ hne
  change Disjoint (exactCoverSubOpen M 𝔫 KD ⟨o₁, q₁⟩) (exactCoverSubOpen M 𝔫 KD ⟨o₂, q₂⟩)
  rw [disjoint_iff]
  apply SetLike.ext; rintro ⟨x, hx⟩
  change (x ∈ exactCoverCompOpen M 𝔫 KD o₁ q₁ ∧ x ∈ exactCoverCompOpen M 𝔫 KD o₂ q₂) ↔ False
  rw [iff_false]
  rintro ⟨⟨⟨y₁, _⟩, h₁⟩, ⟨⟨y₂, _⟩, h₂⟩⟩
  obtain ⟨ho, hq⟩ := exactCoverCompι_injective_pair M 𝔫 KD (h₁.trans h₂.symm)
  exact hne (Sigma.ext ho (heq_of_eq hq))

theorem iSup_exactCoverSubOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    ⨆ idx, exactCoverSubOpen M 𝔫 KD idx = ⊤ := by
  apply top_unique; rintro ⟨x, hx⟩ _
  obtain ⟨idx, hidx⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨idx, hidx⟩

theorem exactCoverSubOpenIso_range (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    Set.range ((exactCoverSubOpen M 𝔫 KD idx).ι ≫ (exactCoverAbelianOpen M 𝔫 KD).ι).base =
      Set.range ((orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
        exactCoverCompι M 𝔫 KD idx.1 idx.2).base := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, hz⟩, hz'⟩, rfl⟩; exact hz'
  · rintro ⟨y, rfl⟩
    have hmem : ((orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
        exactCoverCompι M 𝔫 KD idx.1 idx.2) y ∈ exactCoverAbelianOpen M 𝔫 KD :=
      Opens.mem_iSup.mpr ⟨idx, ⟨y, rfl⟩⟩
    exact ⟨⟨⟨_, hmem⟩, ⟨y, rfl⟩⟩, rfl⟩

/-- Open-immersion isomorphism `(exactCoverSubOpen ... ⟨o, q⟩).toScheme ≅ (orbitGaloisAbelianOpen ...).toScheme`. -/
def exactCoverSubOpenIso (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (exactCoverSubOpen M 𝔫 KD idx).toScheme ≅
      (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    ((exactCoverSubOpen M 𝔫 KD idx).ι ≫ (exactCoverAbelianOpen M 𝔫 KD).ι)
    ((orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫ exactCoverCompι M 𝔫 KD idx.1 idx.2)
    (exactCoverSubOpenIso_range M 𝔫 KD idx)

theorem exactCoverSubOpenIso_hom_comp (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (exactCoverSubOpenIso M 𝔫 KD idx).hom ≫
        (orbitGaloisAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
        exactCoverCompι M 𝔫 KD idx.1 idx.2 =
      (exactCoverSubOpen M 𝔫 KD idx).ι ≫ (exactCoverAbelianOpen M 𝔫 KD).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (exactCoverSubOpenIso_range M 𝔫 KD idx)

end ExactCoverAbelianOpen

end Lib.HilbertModularForms.Silliman.ConstTerm
