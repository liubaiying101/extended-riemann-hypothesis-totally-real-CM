module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.YOrbOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueLevelCover
public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.Ext

/-!
# Glued Invariant Dense Codimension-`≥ 2` Abelian Open on `yTrue` and `yTrueμ`

Glues `yOrbAbelianOpenOfField` across all components `(o, q)` of `yTrueOfField M 𝔫 D`, proving
strict `yTrueActOfField`-invariance, density, boundary codimension `≥ 2` for `2 ≤ [F : ℚ]`, and
the disjoint open cover `yTrueSubOpenOfField` / `yTrueSubOpenIsoOfField`. Specialized to both
generic untwisted `T` (`yTrueAbelianOpen`, …) and twisted `L^μ` (`yTrueAbelianOpenμ`, …).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section YTrueAbelianOpenOfField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `OrbitG0` element acting on component `(o, q)` under `yTrueActOfField M 𝔫 D g`. -/
def yTrueActElem (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : TrueCoverGroup M 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) :=
  orbitCosetAlignElem M 𝔫 o ((g.1 o).1.2 • q) * (g.1 o).1.1 q * (orbitCosetAlignElem M 𝔫 o q)⁻¹

/-- Equivariance of `yTrueιOfField M 𝔫 D o q` under `yTrueActOfField M 𝔫 D g`. -/
theorem yTrueιOfField_act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (g : TrueCoverGroup M 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιOfField M 𝔫 D o q ≫ (yTrueActOfField M 𝔫 D g).asIso.hom =
      (yOrbActOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) (yTrueActElem M 𝔫 g o q)).asIso.hom ≫
        yTrueιOfField M 𝔫 D o ((g.1 o).1.2 • q) := by
  let c₀ := orbitBaseClass 𝔫 o
  let Y₀ : OrbitQ 𝔫 → Scheme.{0} := fun _ ↦ yOrbOfField M 𝔫 c₀ (D o)
  let x := g.1 o
  have h1 : yTrueιOfField M 𝔫 D o q ≫ (yTrueActOfField M 𝔫 D g).asIso.hom =
      (Sigma.ι Y₀ q ≫ (yOrbTwistedActionOfField M 𝔫 D o x).asIso.hom) ≫
        Sigma.ι (yTrueCompOfField M 𝔫 D) o := by
    change (Sigma.ι Y₀ q ≫ Sigma.ι (yTrueCompOfField M 𝔫 D) o) ≫
        Sigma.desc (fun i ↦ (yOrbTwistedActionOfField M 𝔫 D i (g.1 i)).asIso.hom ≫
          Sigma.ι (yTrueCompOfField M 𝔫 D) i) = _
    rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, ← Category.assoc]
  have h2 : Sigma.ι Y₀ q ≫ (yOrbTwistedActionOfField M 𝔫 D o x).asIso.hom =
      (yOrbActOfField M 𝔫 c₀ (D o) (yTrueActElem M 𝔫 g o q)).asIso.hom ≫
        Sigma.ι Y₀ (x.1.2 • q) := by
    change Sigma.ι Y₀ q ≫
        ((yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv ≫
          (twistedWreathCoprodAction (yOrbActOfField M 𝔫 c₀ (D o)) x).asIso.hom ≫
          (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.hom) = _
    have hinv : Sigma.ι Y₀ q ≫ (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv =
        (yOrbActOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o q)).asIso.inv ≫ Sigma.ι Y₀ q := by
      change Sigma.ι Y₀ q ≫
          Sigma.desc (fun q' ↦ (yOrbActOfField M 𝔫 c₀ (D o)
            (orbitCosetAlignElem M 𝔫 o q')).asIso.inv ≫ Sigma.ι Y₀ q') = _
      rw [colimit.ι_desc, Cofan.mk_ι_app]
    have htw : Sigma.ι Y₀ q ≫ (twistedWreathCoprodAction (yOrbActOfField M 𝔫 c₀ (D o)) x).asIso.hom =
        (yOrbActOfField M 𝔫 c₀ (D o) (x.1.1 q)).asIso.hom ≫ Sigma.ι Y₀ (x.1.2 • q) := by
      change Sigma.ι Y₀ q ≫
          Sigma.desc (fun q' ↦ (yOrbActOfField M 𝔫 c₀ (D o) (x.1.1 q')).asIso.hom ≫
            Sigma.ι Y₀ (x.1.2 • q')) = _
      rw [colimit.ι_desc, Cofan.mk_ι_app]
    have hhom : Sigma.ι Y₀ (x.1.2 • q) ≫ (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.hom =
        (yOrbActOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o (x.1.2 • q))).asIso.hom ≫
          Sigma.ι Y₀ (x.1.2 • q) := by
      change Sigma.ι Y₀ (x.1.2 • q) ≫
          Sigma.desc (fun q' ↦ (yOrbActOfField M 𝔫 c₀ (D o)
            (orbitCosetAlignElem M 𝔫 o q')).asIso.hom ≫ Sigma.ι Y₀ q') = _
      rw [colimit.ι_desc, Cofan.mk_ι_app]
    rw [← Category.assoc, hinv, Category.assoc, ← Category.assoc (Sigma.ι Y₀ q), htw,
      Category.assoc, hhom, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Sigma.ι Y₀ (x.1.2 • q)) ?_
    rw [Category.assoc]
    change yOrbActHomOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o q)⁻¹ ≫
        yOrbActHomOfField M 𝔫 c₀ (D o) (x.1.1 q) ≫
        yOrbActHomOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o (x.1.2 • q)) =
      yOrbActHomOfField M 𝔫 c₀ (D o)
        (orbitCosetAlignElem M 𝔫 o (x.1.2 • q) * x.1.1 q * (orbitCosetAlignElem M 𝔫 o q)⁻¹)
    rw [yOrbActHomOfField_mul, yOrbActHomOfField_mul]
  rw [h1, h2, Category.assoc]; rfl

theorem yTrueιOfField_injective_pair (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    {y₁ : yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)}
    {y₂ : yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₂) (D o₂)}
    (h : yTrueιOfField M 𝔫 D o₁ q₁ y₁ = yTrueιOfField M 𝔫 D o₂ q₂ y₂) :
    o₁ = o₂ ∧ q₁ = q₂ := by
  have h0 : Sigma.ι (yTrueCompOfField M 𝔫 D) o₁
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) q₁ y₁) =
      Sigma.ι (yTrueCompOfField M 𝔫 D) o₂
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₂) (D o₂)) q₂ y₂) := h
  have h1 : AlgebraicGeometry.sigmaMk (yTrueCompOfField M 𝔫 D)
      ⟨o₁, Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) q₁ y₁⟩ =
      AlgebraicGeometry.sigmaMk (yTrueCompOfField M 𝔫 D)
      ⟨o₂, Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₂) (D o₂)) q₂ y₂⟩ := by
    simpa using h0
  have h2 := (AlgebraicGeometry.sigmaMk (yTrueCompOfField M 𝔫 D)).injective h1
  have ho : o₁ = o₂ := congrArg Sigma.fst h2
  subst ho
  have h2' : Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) q₁ y₁ =
      Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) q₂ y₂ :=
    eq_of_heq (Sigma.ext_iff.mp h2).2
  have h3 : AlgebraicGeometry.sigmaMk
      (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) ⟨q₁, y₁⟩ =
      AlgebraicGeometry.sigmaMk
      (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁)) ⟨q₂, y₂⟩ := by
    simpa using h2'
  have hq : q₁ = q₂ := congrArg Sigma.fst
    ((AlgebraicGeometry.sigmaMk
      (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o₁) (D o₁))).injective h3)
  exact ⟨rfl, hq⟩

theorem yTrueιOfField_surjective (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) (x : yTrueOfField M 𝔫 D) :
    ∃ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)),
      yTrueιOfField M 𝔫 D o q y = x := by
  obtain ⟨⟨o, z⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk (yTrueCompOfField M 𝔫 D)).surjective x
  obtain ⟨⟨q, y⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk
    (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o))).surjective z
  refine ⟨o, q, y, ?_⟩
  change Sigma.ι (yTrueCompOfField M 𝔫 D) o
      (Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) q y) = _
  simp

/-- Component abelian open `U_{o, q} ⊆ yTrueOfField M 𝔫 D`. -/
def yTrueCompOpenOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : (yTrueOfField M 𝔫 D).Opens :=
  ((yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)).ι ≫
    yTrueιOfField M 𝔫 D o q).opensRange

/-- Strictly `yTrueActOfField`-invariant glued abelian open `⋃_{o, q} U_{o, q}`. -/
def yTrueAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) : (yTrueOfField M 𝔫 D).Opens :=
  ⨆ p : (Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫), yTrueCompOpenOfField M 𝔫 D p.1 p.2

theorem mem_yTrueAbelianOpenOfField_comp (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) :
    yTrueιOfField M 𝔫 D o q y ∈ yTrueAbelianOpenOfField M 𝔫 D ↔
      y ∈ yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) := by
  constructor
  · intro hx
    obtain ⟨⟨o', q'⟩, ⟨⟨y', hy'⟩, heq⟩⟩ := Opens.mem_iSup.mp hx
    obtain ⟨ho, hq⟩ := yTrueιOfField_injective_pair M 𝔫 D heq
    subst ho; subst hq
    exact (yTrueιOfField M 𝔫 D o' q').isOpenEmbedding.injective heq ▸ hy'
  · intro hy; exact Opens.mem_iSup.mpr ⟨⟨o, q⟩, ⟨⟨y, hy⟩, rfl⟩⟩

theorem isInvariant_yTrueAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    (yTrueAbelianOpenOfField M 𝔫 D).IsInvariant (yTrueActOfField M 𝔫 D) := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ SetLike.ext fun x ↦ ?_
  obtain ⟨o, q, y, rfl⟩ := yTrueιOfField_surjective M 𝔫 D x
  change (yTrueActOfField M 𝔫 D g).asIso.hom (yTrueιOfField M 𝔫 D o q y) ∈
      yTrueAbelianOpenOfField M 𝔫 D ↔
    yTrueιOfField M 𝔫 D o q y ∈ yTrueAbelianOpenOfField M 𝔫 D
  rw [← Scheme.Hom.comp_apply, yTrueιOfField_act, Scheme.Hom.comp_apply,
    mem_yTrueAbelianOpenOfField_comp, mem_yTrueAbelianOpenOfField_comp]
  exact (isInvariant_yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)).apply_mem_iff
    (yTrueActElem M 𝔫 g o q)

theorem dense_yTrueAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    Dense (yTrueAbelianOpenOfField M 𝔫 D : Set (yTrueOfField M 𝔫 D)) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hxV⟩
  obtain ⟨o, q, y, rfl⟩ := yTrueιOfField_surjective M 𝔫 D x
  let c₀ := orbitBaseClass 𝔫 o
  have : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ (D o)) :=
    isIntegral_yOrbOfField M 𝔫 c₀ (D o)
  have hV' : IsOpen ((yTrueιOfField M 𝔫 D o q).base ⁻¹' V) :=
    hV.preimage (yTrueιOfField M 𝔫 D o q).continuous
  obtain ⟨u, hu⟩ := nonempty_yOrbAbelianOpenOfField M 𝔫 c₀ (D o)
  obtain ⟨z, -, hzV, hzU⟩ := PreirreducibleSpace.isPreirreducible_univ _ _ hV'
    (yOrbAbelianOpenOfField M 𝔫 c₀ (D o)).isOpen ⟨y, trivial, hxV⟩ ⟨u, trivial, hu⟩
  exact ⟨yTrueιOfField M 𝔫 D o q z, hzV, (mem_yTrueAbelianOpenOfField_comp M 𝔫 D o q z).mpr hzU⟩

private lemma coheight_le_of_isOpenImmersion {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : Order.coheight x ≤ Order.coheight (f x) := by
  refine Order.coheight_le fun p hp ↦ ?_
  have hstrict : StrictMono f.base := by
    intro a b hab
    have hsp : f.base b ⤳ f.base a := (Scheme.le_iff_specializes.mp hab.le).map f.continuous
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hge ↦ hab.ne ?_⟩
    exact f.isOpenEmbedding.injective
      (Specializes.antisymm (Scheme.le_iff_specializes.mp hge) hsp).eq
  let q : LTSeries Y := p.map f.base hstrict
  exact (congrArg f.base hp) ▸ Order.length_le_coheight_head (p := q)

theorem two_le_coheight_yTrueAbelianOpenOfField (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    ∀ x ∉ yTrueAbelianOpenOfField M 𝔫 D, 2 ≤ Order.coheight x := by
  intro x hx
  obtain ⟨o, q, y, rfl⟩ := yTrueιOfField_surjective M 𝔫 D x
  have hy : y ∉ yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) :=
    fun h ↦ hx ((mem_yTrueAbelianOpenOfField_comp M 𝔫 D o q y).mpr h)
  exact (two_le_coheight_yOrbOfField_boundary hg M 𝔫 (orbitBaseClass 𝔫 o) (D o) hy).trans
    (coheight_le_of_isOpenImmersion (yTrueιOfField M 𝔫 D o q) y)

/-- Component open `W ⟨o, q⟩` inside `(yTrueAbelianOpenOfField M 𝔫 D).toScheme`. -/
def yTrueSubOpenOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : (yTrueAbelianOpenOfField M 𝔫 D).toScheme.Opens :=
  (yTrueAbelianOpenOfField M 𝔫 D).ι ⁻¹ᵁ yTrueCompOpenOfField M 𝔫 D idx.1 idx.2

theorem pairwise_disjoint_yTrueSubOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    Pairwise (Disjoint on yTrueSubOpenOfField M 𝔫 D) := by
  rintro ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ hne
  change Disjoint (yTrueSubOpenOfField M 𝔫 D ⟨o₁, q₁⟩) (yTrueSubOpenOfField M 𝔫 D ⟨o₂, q₂⟩)
  rw [disjoint_iff]; apply SetLike.ext; rintro ⟨x, hx⟩
  change (x ∈ yTrueCompOpenOfField M 𝔫 D o₁ q₁ ∧ x ∈ yTrueCompOpenOfField M 𝔫 D o₂ q₂) ↔ False
  rw [iff_false]; rintro ⟨⟨⟨y₁, _⟩, h₁⟩, ⟨⟨y₂, _⟩, h₂⟩⟩
  obtain ⟨ho, hq⟩ := yTrueιOfField_injective_pair M 𝔫 D (h₁.trans h₂.symm)
  exact hne (Sigma.ext ho (heq_of_eq hq))

theorem iSup_yTrueSubOpenOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    ⨆ idx, yTrueSubOpenOfField M 𝔫 D idx = ⊤ := by
  apply top_unique; rintro ⟨x, hx⟩ _
  obtain ⟨idx, hidx⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨idx, hidx⟩

theorem yTrueSubOpenIsoOfField_range (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    Set.range ((yTrueSubOpenOfField M 𝔫 D idx).ι ≫ (yTrueAbelianOpenOfField M 𝔫 D).ι).base =
      Set.range ((yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 idx.1) (D idx.1)).ι ≫
        yTrueιOfField M 𝔫 D idx.1 idx.2).base := by
  ext x; constructor
  · rintro ⟨⟨⟨z, hz⟩, hz'⟩, rfl⟩; exact hz'
  · rintro ⟨y, rfl⟩
    exact ⟨⟨⟨_, Opens.mem_iSup.mpr ⟨idx, ⟨y, rfl⟩⟩⟩, ⟨y, rfl⟩⟩, rfl⟩

/-- Open-immersion iso `(yTrueSubOpenOfField ...).toScheme ≅ (yOrbAbelianOpenOfField ...).toScheme`. -/
def yTrueSubOpenIsoOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpenOfField M 𝔫 D idx).toScheme ≅
      (yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 idx.1) (D idx.1)).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    ((yTrueSubOpenOfField M 𝔫 D idx).ι ≫ (yTrueAbelianOpenOfField M 𝔫 D).ι)
    ((yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 idx.1) (D idx.1)).ι ≫
      yTrueιOfField M 𝔫 D idx.1 idx.2)
    (yTrueSubOpenIsoOfField_range M 𝔫 D idx)

theorem yTrueSubOpenIsoOfField_hom_comp (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpenIsoOfField M 𝔫 D idx).hom ≫
        (yOrbAbelianOpenOfField M 𝔫 (orbitBaseClass 𝔫 idx.1) (D idx.1)).ι ≫
        yTrueιOfField M 𝔫 D idx.1 idx.2 =
      (yTrueSubOpenOfField M 𝔫 D idx).ι ≫ (yTrueAbelianOpenOfField M 𝔫 D).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (yTrueSubOpenIsoOfField_range M 𝔫 D idx)

end YTrueAbelianOpenOfField

section YTrueOpenSpecializations

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)

/-! ### Generic torsion family `T` (untwisted `yTrue M 𝔫 T`) -/

section UntwistedFam
variable (T : TorsFam P 𝔫)

theorem yTrueι_act (g : TrueCoverGroup M 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueι M 𝔫 T o q ≫ (yTrueAct M 𝔫 T g).asIso.hom =
      (yOrbAct M 𝔫 (orbitBaseClass 𝔫 o) T (yTrueActElem M 𝔫 g o q)).asIso.hom ≫
        yTrueι M 𝔫 T o ((g.1 o).1.2 • q) :=
  yTrueιOfField_act M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) g o q
theorem yTrueι_injective_pair {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    {y₁ : yOrb M 𝔫 (orbitBaseClass 𝔫 o₁) T} {y₂ : yOrb M 𝔫 (orbitBaseClass 𝔫 o₂) T}
    (h : yTrueι M 𝔫 T o₁ q₁ y₁ = yTrueι M 𝔫 T o₂ q₂ y₂) : o₁ = o₂ ∧ q₁ = q₂ :=
  yTrueιOfField_injective_pair M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) h
theorem yTrueι_surjective (x : yTrue M 𝔫 T) :
    ∃ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : yOrb M 𝔫 (orbitBaseClass 𝔫 o) T),
      yTrueι M 𝔫 T o q y = x :=
  yTrueιOfField_surjective M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) x
abbrev yTrueCompOpen (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : (yTrue M 𝔫 T).Opens :=
  yTrueCompOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o q
abbrev yTrueAbelianOpen : (yTrue M 𝔫 T).Opens :=
  yTrueAbelianOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
theorem mem_yTrueAbelianOpen_comp (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (y : yOrb M 𝔫 (orbitBaseClass 𝔫 o) T) :
    yTrueι M 𝔫 T o q y ∈ yTrueAbelianOpen M 𝔫 T ↔
      y ∈ yOrbAbelianOpen M 𝔫 (orbitBaseClass 𝔫 o) T :=
  mem_yTrueAbelianOpenOfField_comp M 𝔫
    (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o q y
theorem isInvariant_yTrueAbelianOpen : (yTrueAbelianOpen M 𝔫 T).IsInvariant (yTrueAct M 𝔫 T) :=
  isInvariant_yTrueAbelianOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
theorem dense_yTrueAbelianOpen : Dense (yTrueAbelianOpen M 𝔫 T : Set (yTrue M 𝔫 T)) :=
  dense_yTrueAbelianOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
theorem two_le_coheight_yTrueAbelianOpen (hg : 2 ≤ Module.finrank ℚ F) :
    ∀ x ∉ yTrueAbelianOpen M 𝔫 T, 2 ≤ Order.coheight x :=
  two_le_coheight_yTrueAbelianOpenOfField hg M 𝔫
    (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
abbrev yTrueSubOpen (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : (yTrueAbelianOpen M 𝔫 T).toScheme.Opens :=
  yTrueSubOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) idx
theorem pairwise_disjoint_yTrueSubOpen : Pairwise (Disjoint on yTrueSubOpen M 𝔫 T) :=
  pairwise_disjoint_yTrueSubOpenOfField M 𝔫
    (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
theorem iSup_yTrueSubOpen : ⨆ idx, yTrueSubOpen M 𝔫 T idx = ⊤ :=
  iSup_yTrueSubOpenOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)
theorem yTrueSubOpenIso_range (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    Set.range ((yTrueSubOpen M 𝔫 T idx).ι ≫ (yTrueAbelianOpen M 𝔫 T).ι).base =
      Set.range ((yOrbAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1) T).ι ≫
        yTrueι M 𝔫 T idx.1 idx.2).base :=
  yTrueSubOpenIsoOfField_range M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) idx
abbrev yTrueSubOpenIso (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpen M 𝔫 T idx).toScheme ≅ (yOrbAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1) T).toScheme :=
  yTrueSubOpenIsoOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) idx
theorem yTrueSubOpenIso_hom_comp (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpenIso M 𝔫 T idx).hom ≫ (yOrbAbelianOpen M 𝔫 (orbitBaseClass 𝔫 idx.1) T).ι ≫
        yTrueι M 𝔫 T idx.1 idx.2 = (yTrueSubOpen M 𝔫 T idx).ι ≫ (yTrueAbelianOpen M 𝔫 T).ι :=
  yTrueSubOpenIsoOfField_hom_comp M 𝔫
    (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) idx

end UntwistedFam

/-! ### Twisted `μ`-model `yTrueμ M 𝔫` (used by `levelCoverTrue`) -/

theorem yTrueιμ_act (g : TrueCoverGroup M 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιμ M 𝔫 o q ≫ (yTrueActμ M 𝔫 g).asIso.hom =
      (yOrbActμ M 𝔫 (orbitBaseClass 𝔫 o) (yTrueActElem M 𝔫 g o q)).asIso.hom ≫
        yTrueιμ M 𝔫 o ((g.1 o).1.2 • q) := yTrueιOfField_act M 𝔫 (orbitFieldFamμ M 𝔫) g o q
theorem yTrueιμ_injective_pair {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    {y₁ : yOrbμ M 𝔫 (orbitBaseClass 𝔫 o₁)} {y₂ : yOrbμ M 𝔫 (orbitBaseClass 𝔫 o₂)}
    (h : yTrueιμ M 𝔫 o₁ q₁ y₁ = yTrueιμ M 𝔫 o₂ q₂ y₂) : o₁ = o₂ ∧ q₁ = q₂ :=
  yTrueιOfField_injective_pair M 𝔫 (orbitFieldFamμ M 𝔫) h
theorem yTrueιμ_surjective (x : yTrueμ M 𝔫) :
    ∃ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : yOrbμ M 𝔫 (orbitBaseClass 𝔫 o)),
      yTrueιμ M 𝔫 o q y = x := yTrueιOfField_surjective M 𝔫 (orbitFieldFamμ M 𝔫) x
abbrev yTrueCompOpenμ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : (yTrueμ M 𝔫).Opens :=
  yTrueCompOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫) o q
abbrev yTrueAbelianOpenμ : (yTrueμ M 𝔫).Opens := yTrueAbelianOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫)
theorem mem_yTrueAbelianOpenμ_comp (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (y : yOrbμ M 𝔫 (orbitBaseClass 𝔫 o)) :
    yTrueιμ M 𝔫 o q y ∈ yTrueAbelianOpenμ M 𝔫 ↔ y ∈ yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o) :=
  mem_yTrueAbelianOpenOfField_comp M 𝔫 (orbitFieldFamμ M 𝔫) o q y
theorem isInvariant_yTrueAbelianOpenμ : (yTrueAbelianOpenμ M 𝔫).IsInvariant (yTrueActμ M 𝔫) :=
  isInvariant_yTrueAbelianOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫)
theorem dense_yTrueAbelianOpenμ : Dense (yTrueAbelianOpenμ M 𝔫 : Set (yTrueμ M 𝔫)) :=
  dense_yTrueAbelianOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫)
theorem two_le_coheight_yTrueAbelianOpenμ (hg : 2 ≤ Module.finrank ℚ F) :
    ∀ x ∉ yTrueAbelianOpenμ M 𝔫, 2 ≤ Order.coheight x :=
  two_le_coheight_yTrueAbelianOpenOfField hg M 𝔫 (orbitFieldFamμ M 𝔫)
abbrev yTrueSubOpenμ (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : (yTrueAbelianOpenμ M 𝔫).toScheme.Opens :=
  yTrueSubOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫) idx
theorem pairwise_disjoint_yTrueSubOpenμ : Pairwise (Disjoint on yTrueSubOpenμ M 𝔫) :=
  pairwise_disjoint_yTrueSubOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫)
theorem iSup_yTrueSubOpenμ : ⨆ idx, yTrueSubOpenμ M 𝔫 idx = ⊤ :=
  iSup_yTrueSubOpenOfField M 𝔫 (orbitFieldFamμ M 𝔫)
abbrev yTrueSubOpenIsoμ (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpenμ M 𝔫 idx).toScheme ≅ (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 idx.1)).toScheme :=
  yTrueSubOpenIsoOfField M 𝔫 (orbitFieldFamμ M 𝔫) idx
theorem yTrueSubOpenIsoμ_hom_comp (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
    (yTrueSubOpenIsoμ M 𝔫 idx).hom ≫ (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
        yTrueιμ M 𝔫 idx.1 idx.2 = (yTrueSubOpenμ M 𝔫 idx).ι ≫ (yTrueAbelianOpenμ M 𝔫).ι :=
  yTrueSubOpenIsoOfField_hom_comp M 𝔫 (orbitFieldFamμ M 𝔫) idx

end YTrueOpenSpecializations

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
