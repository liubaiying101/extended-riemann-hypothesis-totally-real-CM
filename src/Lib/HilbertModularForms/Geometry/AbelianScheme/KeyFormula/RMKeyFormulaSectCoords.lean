module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.Shimura.ThetaGroup
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Tactic.Lemma

/-!
# RM Key Formula Section Bridges: Coordinate Sections and `H0` Embedding

Bridges global sections of a `New.LineBundle X κ` with global sections of its associated
`𝒪_X`-module `lineBundleToModule L`:

* `lineBundleCoordSection`: the `j`-th coordinate global section of a linear system `L` as an
  element of `Γ(lineBundleToModule L, ⊤)`.
* `nonvanishingLocus_lineBundleCoordSection`: the nonvanishing locus of
  `lineBundleCoordSection L hL j` is `L.opens j`.
* `lineBundleH0ToSections`: for `X` over `Spec R`, the `R`-linear injective map
  `L.H0 R →ₗ[R] Γ(lineBundleToModule L, ⊤)`, sending `coordSection hL j` to
  `lineBundleCoordSection L hL j`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine New New.LineBundle New.PointFn New.Variety

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

instance instIsInvertible_lineBundleToModule {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (lineBundleToModule L) :=
  isInvertible_lineBundleToModule L

private lemma res_comp {X : Scheme.{0}} {A B C : X.Opens} (f : C ≤ B) (g : B ≤ A)
    (x : Γ(X, A)) :
    X.presheaf.map (homOfLE f).op (X.presheaf.map (homOfLE g).op x) =
      X.presheaf.map (homOfLE (f.trans g)).op x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

/-- Local basis section of `lineBundleToModule L` on `L.opens i`. -/
def lineBundleLocalGen {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ) (i : κ) :
    Γ(lineBundleToModule L, L.opens i) :=
  ⟨fun k ↦ X.presheaf.map (homOfLE (le_inf inf_le_right inf_le_left :
      L.opens i ⊓ L.opens k ≤ L.opens k ⊓ L.opens i)).op (lineBundleTransSection L k i),
    fun k l ↦ by
      simp only [res_comp]
      exact (lineBundleTransSection_trans L k l i
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) inf_le_left).symm⟩

private lemma lineBundleLocalGen_nonvanishing {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (i : κ) :
    L.opens i ≤ (lineBundleToModule L).nonvanishingLocus (lineBundleLocalGen L i) := by
  refine (Scheme.Modules.le_nonvanishingLocus_iff (lineBundleLocalGen L i) (𝟙 (L.opens i))).mpr ?_
  intro W f
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s ↦ X.presheaf.map (homOfLE (le_inf le_rfl f.le)).op (s.1 i), fun r ↦ ?_, fun s ↦ ?_⟩
  · change X.presheaf.map _ (X.presheaf.map _ r *
      X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L i i))) = r
    rw [lineBundleTransSection_self, map_one, map_one, mul_one, res_comp]
    change X.presheaf.map (𝟙 (op W)) r = r; simp
  · refine Subtype.ext <| funext fun k ↦ ?_
    change X.presheaf.map _ (X.presheaf.map _ (s.1 i)) *
      X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k i)) = s.1 k
    simp only [res_comp]
    have hs := congrArg (X.presheaf.map (homOfLE (le_inf inf_le_left
      (le_inf inf_le_right (inf_le_left.trans f.le)))).op) (s.2 k i)
    simp only [map_mul, res_comp] at hs
    rw [mul_comm, ← hs]
    change X.presheaf.map (𝟙 _) (s.1 k) = s.1 k; simp

/-- Turn a `New.LineBundle.IsSection` family into a global section of `lineBundleToModule L`. -/
def lineBundleSectionOfIsSection {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    {s : κ → PointFn X} (hs : L.IsSection s) : Γ(lineBundleToModule L, ⊤) :=
  ⟨fun i ↦ Classical.choose ((hs.1 i).mono (inf_le_right : ⊤ ⊓ L.opens i ≤ L.opens i)).exists_ofSection,
    fun i j ↦ by
    refine ofSection_injective_on fun A t ht ↦ ?_
    have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).2 |> fun h ↦ (landsIn_inf.1 h).1
    have hj : LandsIn t (L.opens j) := (landsIn_inf.1 ht).2 |> fun h ↦ (landsIn_inf.1 h).2
    have hsi := Classical.choose_spec
      ((hs.1 i).mono (inf_le_right : ⊤ ⊓ L.opens i ≤ L.opens i)).exists_ofSection
    have hsj := Classical.choose_spec
      ((hs.1 j).mono (inf_le_right : ⊤ ⊓ L.opens j ≤ L.opens j)).exists_ofSection
    simp only [map_mul, Pi.mul_apply]
    rw [ofSection_map _ _ ht, ofSection_map _ _ ht, ofSection_map _ _ ht,
      ofSection_lineBundleTransSection L i j A t (landsIn_inf.2 ⟨hi, hj⟩),
      hsi A t (landsIn_inf.2 ⟨landsIn_top, hi⟩), hsj A t (landsIn_inf.2 ⟨landsIn_top, hj⟩)]
    exact hs.2 i j A t hi hj⟩

private lemma ofSection_lineBundleSectionOfIsSection {X : Scheme.{0}} {κ : Type}
    (L : LineBundle X κ) {s : κ → PointFn X} (hs : L.IsSection s) (i : κ)
    (A : CommRingCat.{0}) (t : Spec A ⟶ X) (hi : LandsIn t (L.opens i)) :
    ofSection ((lineBundleSectionOfIsSection L hs).1 i) A t = s i A t :=
  Classical.choose_spec
    ((hs.1 i).mono (inf_le_right : ⊤ ⊓ L.opens i ≤ L.opens i)).exists_ofSection A t
    (landsIn_inf.2 ⟨landsIn_top, hi⟩)

/-- The `j`-th coordinate global section of a linear system `L` in `Γ(lineBundleToModule L, ⊤)`. -/
def lineBundleCoordSection {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (hL : L.IsLinearSystem) (j : κ) : Γ(lineBundleToModule L, ⊤) :=
  lineBundleSectionOfIsSection L (hL.isSection j)

/-- On the chart `L.opens i`, the `j`-th coordinate section is a regular multiple of the `i`-th
coordinate section by the section representing `L.transition i j`. -/
theorem lineBundleCoordSection_res_eq_smul {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (hL : L.IsLinearSystem) (i j : κ) :
    ∃ f : Γ(X, L.opens i),
      (∀ (A : CommRingCat.{0}) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
        ofSection f A t = L.transition i j A t) ∧
      (lineBundleToModule L).presheaf.map (homOfLE le_top : L.opens i ⟶ ⊤).op
          (lineBundleCoordSection L hL j) =
        f • (lineBundleToModule L).presheaf.map (homOfLE le_top : L.opens i ⟶ ⊤).op
          (lineBundleCoordSection L hL i) := by
  let M := lineBundleToModule L
  have hgen : M.presheaf.map (homOfLE le_top : L.opens i ⟶ ⊤).op
      (lineBundleCoordSection L hL i) = lineBundleLocalGen L i := by
    refine Subtype.ext <| funext fun k ↦ ofSection_injective_on fun A t ht ↦ ?_
    have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).1
    have hk : LandsIn t (L.opens k) := (landsIn_inf.1 ht).2
    change ofSection (X.presheaf.map _ ((lineBundleCoordSection L hL i).1 k)) A t =
      ofSection (X.presheaf.map _ (lineBundleTransSection L k i)) A t
    rw [ofSection_map _ _ ht, ofSection_map _ _ ht]
    dsimp only [lineBundleCoordSection]
    rw [ofSection_lineBundleSectionOfIsSection L (hL.isSection i) k A t hk,
      ofSection_lineBundleTransSection L k i A t (landsIn_inf.2 ⟨hk, hi⟩)]
  obtain ⟨f, hf⟩ := (hL.isRegularOn_transition i j).exists_ofSection
  refine ⟨f, hf, ?_⟩
  rw [hgen]
  refine Subtype.ext <| funext fun k ↦ ofSection_injective_on fun A t ht ↦ ?_
  have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).1
  have hk : LandsIn t (L.opens k) := (landsIn_inf.1 ht).2
  change ofSection (X.presheaf.map _ ((lineBundleCoordSection L hL j).1 k)) A t =
    ofSection (X.presheaf.map _ f * X.presheaf.map _ (lineBundleTransSection L k i)) A t
  simp only [map_mul, Pi.mul_apply]
  rw [ofSection_map _ _ ht, ofSection_map _ _ ht, ofSection_map _ _ ht]
  dsimp only [lineBundleCoordSection]
  rw [ofSection_lineBundleSectionOfIsSection L (hL.isSection j) k A t hk, hf A t hi,
    ofSection_lineBundleTransSection L k i A t (landsIn_inf.2 ⟨hk, hi⟩), mul_comm]
  exact (hL.isSection j).2 k i A t hk hi

/-- The nonvanishing locus of the `j`-th coordinate section of a linear system `L` is `L.opens j`. -/
theorem nonvanishingLocus_lineBundleCoordSection {X : Scheme.{0}} {κ : Type}
    (L : LineBundle X κ) (hL : L.IsLinearSystem) (j : κ) :
    (lineBundleToModule L).nonvanishingLocus (lineBundleCoordSection L hL j) = L.opens j := by
  let M := lineBundleToModule L
  let s := lineBundleCoordSection L hL j
  have hchart (i : κ) : L.opens i ⊓ M.nonvanishingLocus s = L.opens i ⊓ L.opens j := by
    obtain ⟨f, hf⟩ := (hL.isRegularOn_transition i j).exists_ofSection
    have hmul : f • lineBundleLocalGen L i = M.presheaf.map (homOfLE le_top).op s := by
      refine Subtype.ext <| funext fun k ↦ ofSection_injective_on fun A t ht ↦ ?_
      have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).1
      have hk : LandsIn t (L.opens k) := (landsIn_inf.1 ht).2
      change ofSection (X.presheaf.map _ f * X.presheaf.map _ (lineBundleTransSection L k i)) A t =
        ofSection (X.presheaf.map _ (s.1 k)) A t
      simp only [map_mul, Pi.mul_apply]
      rw [ofSection_map _ _ ht, ofSection_map _ _ ht, ofSection_map _ _ ht,
        ofSection_lineBundleTransSection L k i A t (landsIn_inf.2 ⟨hk, hi⟩), hf A t hi,
        show ofSection (s.1 k) A t = L.transition k j A t from
          ofSection_lineBundleSectionOfIsSection L (hL.isSection j) k A t hk,
        mul_comm]
      exact ((hL.isSection j).2 k i A t hk hi).symm
    rw [← Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (homOfLE le_top) s
      (lineBundleLocalGen_nonvanishing L i) hmul]
    ext x
    refine ⟨fun hx ↦ ?_, fun ⟨hxi, hxj⟩ ↦ ?_⟩
    · have hxi : x ∈ L.opens i := X.basicOpen_le f hx
      refine ⟨hxi, ?_⟩
      have hu : IsUnit (X.presheaf.germ (L.opens i) x hxi f) := (X.mem_basicOpen f x hxi).mp hx
      rw [← ofSection_fromSpecStalk hxi f, hf _ _ (landsIn_fromSpecStalk hxi)] at hu
      have hlands := ((hL.isHomogeneousCoords_transition
        (landsIn_fromSpecStalk hxi)).landsIn_iff_isUnit j).mpr hu
      simpa [landsIn_iff_mem] using hlands
    · have hlands : LandsIn (X.fromSpecStalk x) (L.opens j) := landsIn_fromSpecStalk hxj
      have hu := ((hL.isHomogeneousCoords_transition
        (landsIn_fromSpecStalk hxi)).landsIn_iff_isUnit j).mp hlands
      rw [← hf _ _ (landsIn_fromSpecStalk hxi), ofSection_fromSpecStalk hxi f] at hu
      exact (X.mem_basicOpen f x hxi).mpr hu
  ext x
  obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (L.cover.ge (TopologicalSpace.Opens.mem_top x))
  have hx := congrArg (x ∈ ·) (hchart i)
  simpa [hxi] using hx

private lemma ofSection_baseRingToGlobalSections {X : Scheme.{0}} (R : Type) [CommRing R]
    [X.Over (Spec (.of R))] (r : R) (A : CommRingCat.{0}) (t : Spec A ⟶ X) :
    ofSection (Scheme.Modules.baseRingToGlobalSections R X r) A t =
      (Scheme.Spec.preimage (t ≫ (X ↘ Spec (.of R)))).unop.hom r := by
  have hmap : Spec.map (Scheme.Spec.preimage (t ≫ (X ↘ Spec (.of R)))).unop =
      t ≫ (X ↘ Spec (.of R)) :=
    Scheme.Spec.map_preimage _
  rw [Scheme.Modules.baseRingToGlobalSections_apply, ofSection_appTop]
  conv_lhs => rw [← hmap]
  exact ofSection_ΓSpecIso_inv (B := CommRingCat.of R) _ r

/-- For a scheme `X` over `Spec R`, the `R`-linear map from `L.H0 R` to global sections
`Γ(lineBundleToModule L, ⊤)`. -/
def lineBundleH0ToSections {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    L.H0 R →ₗ[R] Γ(lineBundleToModule L, ⊤) where
  toFun s := lineBundleSectionOfIsSection L s.property.1
  map_add' s₁ s₂ := by
    refine Subtype.ext <| funext fun i ↦ ofSection_injective_on fun A t ht ↦ ?_
    have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).2
    change ofSection ((lineBundleSectionOfIsSection L (s₁ + s₂).property.1).1 i) A t =
      ofSection ((lineBundleSectionOfIsSection L s₁.property.1).1 i +
        (lineBundleSectionOfIsSection L s₂.property.1).1 i) A t
    simp only [map_add, Pi.add_apply]
    rw [ofSection_lineBundleSectionOfIsSection L (s₁ + s₂).property.1 i A t hi,
      ofSection_lineBundleSectionOfIsSection L s₁.property.1 i A t hi,
      ofSection_lineBundleSectionOfIsSection L s₂.property.1 i A t hi]
    rfl
  map_smul' r s := by
    refine Subtype.ext <| funext fun i ↦ ofSection_injective_on fun A t ht ↦ ?_
    have hi : LandsIn t (L.opens i) := (landsIn_inf.1 ht).2
    rw [RingHom.id_apply, ofSection_lineBundleSectionOfIsSection L (r • s).property.1 i A t hi]
    change (Scheme.Spec.preimage (t ≫ (X ↘ Spec (.of R)))).unop.hom r * s.val i A t =
      ofSection (X.presheaf.map (homOfLE inf_le_left).op
          (Scheme.Modules.baseRingToGlobalSections R X r) *
        (lineBundleSectionOfIsSection L s.property.1).1 i) A t
    simp only [map_mul, Pi.mul_apply]
    rw [ofSection_map _ _ ht, ofSection_baseRingToGlobalSections R r A t,
      ofSection_lineBundleSectionOfIsSection L s.property.1 i A t hi]

/-- `lineBundleH0ToSections L R` is injective. -/
theorem lineBundleH0ToSections_injective {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    Function.Injective (lineBundleH0ToSections L R) := by
  intro s₁ s₂ h
  refine Subtype.ext <| funext fun i ↦ funext fun A ↦ funext fun t ↦ ?_
  by_cases hi : LandsIn t (L.opens i)
  · have h1 := congrArg (fun x : Γ(lineBundleToModule L, ⊤) ↦ ofSection (x.1 i) A t) h
    change ofSection ((lineBundleSectionOfIsSection L s₁.property.1).1 i) A t =
      ofSection ((lineBundleSectionOfIsSection L s₂.property.1).1 i) A t at h1
    rw [ofSection_lineBundleSectionOfIsSection L s₁.property.1 i A t hi,
      ofSection_lineBundleSectionOfIsSection L s₂.property.1 i A t hi] at h1
    exact h1
  · rw [s₁.property.2 i A t hi, s₂.property.2 i A t hi]

/-- `lineBundleH0ToSections L R` sends `coordSection hL j` to `lineBundleCoordSection L hL j`. -/
theorem lineBundleH0ToSections_coordSection {X : Scheme.{0}} {κ : Type} (L : LineBundle X κ)
    (hL : L.IsLinearSystem) (R : Type) [CommRing R] [X.Over (Spec (.of R))] (j : κ) :
    lineBundleH0ToSections L R (@coordSection R _ (Over.mk (X ↘ Spec (.of R))) _ L hL j) =
      lineBundleCoordSection L hL j :=
  rfl

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
