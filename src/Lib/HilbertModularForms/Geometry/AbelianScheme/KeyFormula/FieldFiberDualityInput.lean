module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulComplex
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Link 5 Interface (`FieldFiberDualityInput`) & Top Koszul Differential Identification

Defines `koszulDualEvalMap`, proves `koszulTwistedDiff_top_iso_dualEval` and
`pullback_koszulDualEvalMap_comm`, and packages the 3-field Link 5 interface
`FieldFiberDualityInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Dual Evaluation Map `δ_d^∨ : M⁻¹ ⟶ 𝒪_X^{⊕ d}` -/

/-- Dual evaluation map `δ_d^∨ : M⁻¹ ⟶ ⨁_{Fin d} 𝒪_X` whose `i`-th component is
`koszulEv M s i`. -/
def koszulDualEvalMap {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) :
    (InvertibleSheaf.dual M).obj ⟶ ⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules) :=
  biproduct.lift fun i : Fin d ↦ koszulEv M s i

/-- Pull back a `Fin d`-tuple of global sections of `M` along `p : Y ⟶ X`. -/
def pullbackSectionTuple {X Y : Scheme.{0}} (p : Y ⟶ X) {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) : Fin d → Γ(((InvertibleSheaf.pullback p).obj M).obj, ⊤) :=
  fun i ↦ (eqToIso (InvertibleSheaf.pullback_obj_obj p M).symm).hom.app ⊤
    (p.pullbackSections M.obj ⊤ (s i))

private lemma koszulContract_whiskerRight_comm {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (n : ℕ)
    (ePair : (TauCeti.tensorPow M.dual n).obj ⊗ (TauCeti.tensorPow M n).obj ≅ 𝟙_ X.Modules)
    (a : Fin d) :
    let P := (TauCeti.tensorPow M.dual n).obj
    let N := (TauCeti.tensorPow M n).obj
    let eSrc : (M.dual.obj ⊗ P) ⊗ N ≅ M.dual.obj :=
      (α_ M.dual.obj P N) ≪≫ (Iso.refl M.dual.obj ⊗ᵢ ePair) ≪≫ ρ_ M.dual.obj
    (koszulContract M s n a ▷ N) ≫ ePair.hom = eSrc.hom ≫ koszulEv M s a := by
  intro P N eSrc
  dsimp only [koszulContract, eSrc, Iso.trans_hom, tensorIso_hom]
  rw [comp_whiskerRight, Category.assoc]
  have h1 : (λ_ P).hom ▷ N = (α_ (𝟙_ X.Modules) P N).hom ≫ (λ_ (P ⊗ N)).hom := by
    rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  change ((koszulEv M s a ▷ P) ▷ N ≫ ((λ_ P).hom ▷ N)) ≫ ePair.hom = _
  rw [h1, ← Category.assoc ((koszulEv M s a ▷ P) ▷ N), associator_naturality_left,
    Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange, Category.assoc,
    MonoidalCategory.unitors_equal, rightUnitor_naturality, ← Category.assoc]
  simp [MonoidalCategory.id_tensorHom]

private def topKIdx (d : ℕ) : KIdx d d := ⟨Finset.univ, by simp⟩

private lemma eq_topKIdx {d : ℕ} (I : KIdx d d) : I = topKIdx d := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card I.1 (by rw [Fintype.card_fin]; exact I.2)

private def codim1KIdxEquiv (n : ℕ) : Fin (n + 1) ≃ KIdx (n + 1) n where
  toFun a := ⟨Finset.univ.erase a, by simp⟩
  invFun J :=
    have hne : (Finset.univ \ J.1).Nonempty := by
      have hlt : J.1.card < (Finset.univ : Finset (Fin (n + 1))).card := by
        rw [J.2, Finset.card_univ, Fintype.card_fin]; omega
      exact Finset.sdiff_nonempty.mpr fun h ↦ by
        have := Finset.card_le_card h; omega
    hne.choose
  left_inv a := by
    have hmem : ∀ x, x ∈ (Finset.univ : Finset (Fin (n + 1))) \ Finset.univ.erase a ↔ x = a := by
      intro x; simp
    exact (hmem _).mp (by
      have hlt : (Finset.univ.erase a).card < (Finset.univ : Finset (Fin (n + 1))).card := by
        simp
      exact (Finset.sdiff_nonempty.mpr fun h ↦ by
        have := Finset.card_le_card h; omega).choose_spec)
  right_inv J := by
    apply Subtype.ext
    have hlt : J.1.card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [J.2, Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ J.1).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
      have := Finset.card_le_card h; omega
    have hx : hne.choose ∉ J.1 := (Finset.mem_sdiff.mp hne.choose_spec).2
    have hsub : J.1 ⊆ Finset.univ.erase hne.choose := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hy), Finset.mem_univ y⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [J.2])).symm

/-- **Top twisted Koszul differential = `koszulDualEvalMap`**: for `1 ≤ d`,
`koszulTwistedDiff M s (d - 1) (M^{⊗ (d - 1)})` is conjugate via canonical isomorphisms to
`koszulDualEvalMap M s : M⁻¹ ⟶ 𝒪_X^{⊕ d}`. -/
theorem koszulTwistedDiff_top_iso_dualEval {X : Scheme.{0}} {d : ℕ} (hd : 1 ≤ d)
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) :
    ∃ (eSrc : koszulTwistedObj M d (d - 1 + 1) (TauCeti.tensorPow M (d - 1)) ≅
        (InvertibleSheaf.dual M).obj)
      (eTgt : koszulTwistedObj M d (d - 1) (TauCeti.tensorPow M (d - 1)) ≅
        ⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)),
      koszulTwistedDiff M s (d - 1) (TauCeti.tensorPow M (d - 1)) ≫ eTgt.hom =
        eSrc.hom ≫ koszulDualEvalMap M s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [show n + 1 - 1 = n by omega]
  let N := TauCeti.tensorPow M n
  let P := (TauCeti.tensorPow M.dual n).obj
  let E := (InvertibleSheaf.tensorRightDualEquivalence N).inverse
  have : E.Additive := E.additive_of_preserves_binary_products
  have hPairCl : LineBundleClass.mk (TauCeti.tensorPow M.dual n ⊗ N) = 1 := by
    rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      ← LineBundleClass.inv_mk, inv_pow, inv_mul_cancel]
  obtain ⟨ePair⟩ := LineBundleClass.mk_eq_one_iff.mp hPairCl
  let eTop : (M.dual.obj ⊗ P) ⊗ N.obj ≅ M.dual.obj :=
    (α_ M.dual.obj P N.obj) ≪≫ (Iso.refl M.dual.obj ⊗ᵢ ePair) ≪≫ ρ_ M.dual.obj
  let eSing : (⨁ (fun _ : KIdx (n + 1) (n + 1) ↦ (M.dual.obj ⊗ P) ⊗ N.obj)) ≅
      (M.dual.obj ⊗ P) ⊗ N.obj :=
    { hom := biproduct.π (fun _ : KIdx (n + 1) (n + 1) ↦ (M.dual.obj ⊗ P) ⊗ N.obj) (topKIdx (n + 1))
      inv := biproduct.ι (fun _ : KIdx (n + 1) (n + 1) ↦ (M.dual.obj ⊗ P) ⊗ N.obj) (topKIdx (n + 1))
      hom_inv_id := by
        apply biproduct.hom_ext'; intro I
        rw [Category.comp_id, ← Category.assoc, eq_topKIdx I, biproduct.ι_π_self, Category.id_comp]
      inv_hom_id := biproduct.ι_π_self _ _ }
  have heObj (F : X.Modules) : E.obj F = F ⊗ N.obj := by
    dsimp only [E]; rw [InvertibleSheaf.tensorRightDualEquivalence_inverse]; rfl
  let eSrc : koszulTwistedObj M (n + 1) (n + 1) N ≅ M.dual.obj :=
    E.mapBiproduct (fun _ : KIdx (n + 1) (n + 1) ↦ M.dual.obj ⊗ P) ≪≫
      biproduct.mapIso (fun _ ↦ eqToIso (heObj (M.dual.obj ⊗ P))) ≪≫ eSing ≪≫ eTop
  let signIso (a : Fin (n + 1)) : 𝟙_ X.Modules ≅ 𝟙_ X.Modules :=
    { hom := koszulSign (Finset.univ : Finset (Fin (n + 1))) a • 𝟙 (𝟙_ X.Modules)
      inv := koszulSign (Finset.univ : Finset (Fin (n + 1))) a • 𝟙 (𝟙_ X.Modules)
      hom_inv_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
          koszulSign_mul_self, one_zsmul]
      inv_hom_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
          koszulSign_mul_self, one_zsmul] }
  let eTgt : koszulTwistedObj M (n + 1) n N ≅ ⨁ (fun _ : Fin (n + 1) ↦ 𝟙_ X.Modules) :=
    E.mapBiproduct (fun _ : KIdx (n + 1) n ↦ P) ≪≫
      biproduct.mapIso (fun _ ↦ eqToIso (heObj P)) ≪≫
      (biproduct.reindex (codim1KIdxEquiv n) (fun _ : KIdx (n + 1) n ↦ P ⊗ N.obj)).symm ≪≫
      biproduct.mapIso (fun a : Fin (n + 1) ↦ ePair ≪≫ signIso a)
  refine ⟨eSrc, eTgt, ?_⟩
  rw [← Iso.inv_comp_eq]
  apply biproduct.hom_ext; intro a
  -- Both sides are morphisms `M.dual.obj ⟶ 𝟙_ X.Modules`; compare after precomposing with `eTop.hom`.
  apply (cancel_epi eTop.hom).mp
  have h1 : eTop.hom ≫ eSrc.inv =
      (eqToIso (heObj (M.dual.obj ⊗ P))).inv ≫
        E.map (biproduct.ι (fun _ : KIdx (n + 1) (n + 1) ↦ M.dual.obj ⊗ P) (topKIdx (n + 1))) := by
    dsimp only [eSrc, eSing]
    rw [Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, ← Category.assoc eTop.hom,
      ← Category.assoc eTop.hom, eTop.hom_inv_id_assoc, biproduct.mapIso_inv,
      biproduct.ι_map, Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
  have h2 : eTgt.hom ≫ biproduct.π (fun _ : Fin (n + 1) ↦ 𝟙_ X.Modules) a =
      E.map (biproduct.π (fun _ : KIdx (n + 1) n ↦ P) (codim1KIdxEquiv n a)) ≫
        (eqToIso (heObj P)).hom ≫ ePair.hom ≫ (signIso a).hom := by
    have hreidx : (biproduct.reindex (codim1KIdxEquiv n) (fun _ : KIdx (n + 1) n ↦ P ⊗ N.obj)).inv ≫
        biproduct.π (fun _ : Fin (n + 1) ↦ P ⊗ N.obj) a =
        biproduct.π (fun _ : KIdx (n + 1) n ↦ P ⊗ N.obj) (codim1KIdxEquiv n a) := by
      simp only [biproduct.reindex]; erw [biproduct.lift_π]
    dsimp only [eTgt]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, biproduct.mapIso_hom]
    rw [biproduct.map_π, ← Category.assoc (biproduct.reindex _ _).inv]
    erw [hreidx]
    rw [← Category.assoc (biproduct.map _), biproduct.map_π,
      ← Category.assoc (E.mapBiproduct _).hom, Functor.mapBiproduct_hom]
    rw [← Category.assoc (biproduct.lift _)]
    erw [biproduct.lift_π]
    simp only [Category.assoc]
  simp only [Category.assoc]
  rw [← Category.assoc eTop.hom eSrc.inv, h1, Category.assoc, h2, koszulTwistedDiff,
    ← Category.assoc (E.map (biproduct.ι _ _)), ← Category.assoc _ (E.map (biproduct.π _ _)),
    ← E.map_comp, ← E.map_comp]
  have hcomp : (biproduct.ι (fun _ : KIdx (n + 1) (n + 1) ↦ M.dual.obj ⊗ P) (topKIdx (n + 1)) ≫
      koszulDiff M s n) ≫ biproduct.π (fun _ : KIdx (n + 1) n ↦ P) (codim1KIdxEquiv n a) =
      koszulSign (Finset.univ : Finset (Fin (n + 1))) a • koszulContract M s n a := by
    have hιπ := ι_absKoszulDiff_π
      (fun k ↦ (TauCeti.tensorPow M.dual k).obj) (koszulContract M s) n (topKIdx (n + 1))
      (codim1KIdxEquiv n a)
    change (biproduct.ι (fun _ : KIdx (n + 1) (n + 1) ↦ M.dual.obj ⊗ P) (topKIdx (n + 1)) ≫
      absKoszulDiff (fun k ↦ (TauCeti.tensorPow M.dual k).obj) (koszulContract M s) n) ≫
      biproduct.π (fun _ : KIdx (n + 1) n ↦ P) (codim1KIdxEquiv n a) = _
    rw [Category.assoc]; erw [hιπ]
    have hmem : a ∈ (topKIdx (n + 1)).1 := Finset.mem_univ a
    have huniq : ∀ b : Fin (n + 1), (topKIdx (n + 1)).1.erase b = (codim1KIdxEquiv n a).1 ↔ b = a := by
      intro b; constructor
      · intro h
        dsimp only [topKIdx, codim1KIdxEquiv] at h
        have hba : a ∉ (Finset.univ : Finset (Fin (n + 1))).erase b := by
          rw [h]; exact Finset.notMem_erase a _
        by_contra hne
        exact hba (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ a⟩)
      · rintro rfl; rfl
    rw [Finset.sum_eq_single a]
    · simp only [hmem, true_and, (huniq a).mpr rfl, ↓reduceIte]; rfl
    · intro b _ hba
      simp only [(huniq b).not.mpr hba, and_false, ↓reduceIte]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hcomp, E.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  have hEmap : (eqToIso (heObj (M.dual.obj ⊗ P))).inv ≫
      E.map (koszulContract M s n a) ≫ (eqToIso (heObj P)).hom =
      koszulContract M s n a ▷ N.obj := by
    have hgen : ∀ (F : X.Modules ⥤ X.Modules) (hF : F = tensorRight N.obj)
        (h1 : F.obj (M.dual.obj ⊗ P) = (M.dual.obj ⊗ P) ⊗ N.obj)
        (h2 : F.obj P = P ⊗ N.obj),
        (eqToIso h1).inv ≫ F.map (koszulContract M s n a) ≫ (eqToIso h2).hom =
          koszulContract M s n a ▷ N.obj := by
      rintro _ rfl _ _
      exact (Category.id_comp _).trans (Category.comp_id _)
    exact hgen E (InvertibleSheaf.tensorRightDualEquivalence_inverse N) _ _
  rw [← Category.assoc (E.map (koszulContract M s n a)), ← Category.assoc (eqToIso _).inv,
    hEmap, ← Category.assoc (koszulContract M s n a ▷ N.obj),
    koszulContract_whiskerRight_comm M s n ePair a, Category.assoc]
  dsimp only [signIso]
  rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.comp_zsmul, smul_smul,
    koszulSign_mul_self, one_zsmul, koszulDualEvalMap, biproduct.lift_π]

/-- When `s` globally generates `M` (`1 ≤ d`), `koszulDualEvalMap M s` is a monomorphism. -/
theorem mono_koszulDualEvalMap {X : Scheme.{0}} {d : ℕ} (hd : 1 ≤ d) (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) :
    Mono (koszulDualEvalMap M s) := by
  obtain ⟨eSrc, eTgt, hcomm⟩ := koszulTwistedDiff_top_iso_dualEval hd M s
  have : Mono (koszulTwistedDiff M s (d - 1) (TauCeti.tensorPow M (d - 1))) :=
    mono_koszulTwistedDiff_top hd M s hcov _
  have hfac : koszulDualEvalMap M s =
      eSrc.inv ≫ koszulTwistedDiff M s (d - 1) (TauCeti.tensorPow M (d - 1)) ≫ eTgt.hom := by
    rw [hcomm, Iso.inv_hom_id_assoc]
  rw [hfac]; exact mono_comp _ _

/-! ### 2. Pullback Compatibility of `koszulDualEvalMap` -/

private lemma pullback_unitHomEquivTop_symm {X Y : Scheme.{0}} (p : Y ⟶ X)
    (M : X.Modules) (t : Γ(M, ⊤)) :
    (Scheme.Modules.pullbackObjUnitIso p).inv ≫
        (Scheme.Modules.pullback p).map (M.unitHomEquivTop.symm t) =
      ((Scheme.Modules.pullback p).obj M).unitHomEquivTop.symm (p.pullbackSections M ⊤ t) := by
  let PM : Y.Modules := (Scheme.Modules.pullback p).obj M
  apply PM.unitHomEquivTop.injective
  erw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_apply]
  change ((Scheme.Modules.pullback p).map (M.unitHomEquivTop.symm t)).app ⊤
      ((Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤))) =
    p.pullbackSections M ⊤ t
  have h1 : (Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤)) =
      p.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤)).injective
    have hinv : (Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤
        ((Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
      congrArg (fun α : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules ↦ α.app ⊤ (1 : Γ(Y, ⊤)))
        (Scheme.Modules.pullbackObjUnitIso p).inv_hom_id
    rw [hinv]
    have hε := p.pullbackObjUnitIso_hom_app_pullbackSections_ε (U := ⊤) (1 : Γ(X, ⊤))
    simp only [Scheme.Modules.sectionsFunctor_ε, map_one] at hε
    exact hε.symm
  rw [h1]
  let σ : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm t
  have hnat : ((Scheme.Modules.pullback p).map σ).app ⊤
      (p.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) =
      p.pullbackSections M ⊤ (σ.app ⊤ (1 : Γ(X, ⊤))) :=
    p.pullbackSections_naturality (𝟙_ X.Modules) ⊤ σ (1 : Γ(X, ⊤))
  refine hnat.trans (congrArg (p.pullbackSections M ⊤) ?_)
  exact (M.unitHomEquivTop_apply σ).symm.trans (M.unitHomEquivTop.apply_symm_apply t)

/-- Pullback of `koszulDualEvalMap M s` along `p : Y ⟶ X` is conjugate via canonical isos to
`koszulDualEvalMap ((InvertibleSheaf.pullback p).obj M) (pullbackSectionTuple p M s)`. -/
theorem pullback_koszulDualEvalMap_comm {X Y : Scheme.{0}} (p : Y ⟶ X) {d : ℕ}
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) :
    let M' := (InvertibleSheaf.pullback p).obj M
    let s' := pullbackSectionTuple p M s
    ∃ (eSrc : (Scheme.Modules.pullback p).obj M.dual.obj ≅ M'.dual.obj)
      (eTgt : (Scheme.Modules.pullback p).obj (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅
        ⨁ (fun _ : Fin d ↦ 𝟙_ Y.Modules)),
      (Scheme.Modules.pullback p).map (koszulDualEvalMap M s) ≫ eTgt.hom =
        eSrc.hom ≫ koszulDualEvalMap M' s' := by
  intro M' s'
  let P := Scheme.Modules.pullback p
  have : P.Additive := P.additive_of_preserves_binary_products
  have hDualCl : LineBundleClass.mk ((InvertibleSheaf.pullback p).obj M.dual) =
      LineBundleClass.mk M'.dual := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk, LineBundleClass.inv_mk]
  obtain ⟨eDual0⟩ := LineBundleClass.mk_eq_mk_iff.mp hDualCl
  let eM : P.obj M.obj ≅ M'.obj := eqToIso (InvertibleSheaf.pullback_obj_obj p M).symm
  let eSrc : P.obj M.dual.obj ≅ M'.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p M.dual).symm ≪≫ eDual0
  let eUnit : P.obj (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules := Scheme.Modules.pullbackObjUnitIso p
  let μM : P.obj M.obj ⊗ P.obj M.dual.obj ≅ P.obj (M.obj ⊗ M.dual.obj) :=
    asIso (Functor.LaxMonoidal.μ P M.obj M.dual.obj)
  let u : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules :=
    (InvertibleSheaf.evaluationDualIso M').symm ≪≫ (eM.symm ⊗ᵢ eSrc.symm) ≪≫ μM ≪≫
      P.mapIso (InvertibleSheaf.evaluationDualIso M) ≪≫ eUnit
  let eTgt : P.obj (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅ ⨁ (fun _ : Fin d ↦ 𝟙_ Y.Modules) :=
    P.mapBiproduct (fun _ : Fin d ↦ 𝟙_ X.Modules) ≪≫ biproduct.mapIso (fun _ ↦ eUnit ≪≫ u.symm)
  refine ⟨eSrc, eTgt, ?_⟩
  apply biproduct.hom_ext; intro i
  rw [Category.assoc, Category.assoc]
  have hπ : eTgt.hom ≫ biproduct.π (fun _ : Fin d ↦ 𝟙_ Y.Modules) i =
      P.map (biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) i) ≫ eUnit.hom ≫ u.inv := by
    dsimp only [eTgt]
    rw [Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, biproduct.map_π, ← Category.assoc,
      Functor.mapBiproduct_hom]
    erw [biproduct.lift_π]; rfl
  rw [hπ, ← Category.assoc, ← P.map_comp, koszulDualEvalMap, koszulDualEvalMap,
    biproduct.lift_π, biproduct.lift_π]
  -- Prove `P.map (koszulEv M s i) ≫ eUnit.hom ≫ u.inv = eSrc.hom ≫ koszulEv M' s' i`.
  rw [koszulEv, koszulEv]
  let σ : 𝟙_ X.Modules ⟶ M.obj := M.obj.unitHomEquivTop.symm (s i)
  let σ' : 𝟙_ Y.Modules ⟶ M'.obj := M'.obj.unitHomEquivTop.symm (s' i)
  change P.map ((λ_ M.dual.obj).inv ≫ (σ ▷ M.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M).hom) ≫
      eUnit.hom ≫ u.inv =
    eSrc.hom ≫ (λ_ M'.dual.obj).inv ≫ (σ' ▷ M'.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M').hom
  rw [P.map_comp, P.map_comp, Category.assoc, Category.assoc]
  have hσ : eUnit.inv ≫ P.map σ ≫ eM.hom = σ' := by
    rw [← Category.assoc, pullback_unitHomEquivTop_symm p M.obj (s i)]
    apply M'.obj.unitHomEquivTop.injective
    erw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  have hμ1 : Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫ P.map (σ ▷ M.dual.obj) =
      (P.map σ ▷ P.obj M.dual.obj) ≫ μM.hom := by
    have hnat := Functor.LaxMonoidal.μ_natural P σ (𝟙 M.dual.obj)
    simpa only [tensorHom_id, CategoryTheory.Functor.map_id, μM, asIso_hom] using hnat.symm
  have hlu_inv : P.map (λ_ M.dual.obj).inv =
      (λ_ (P.obj M.dual.obj)).inv ≫ (eUnit.inv ▷ P.obj M.dual.obj) ≫
        Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj := by
    have hlu := Functor.LaxMonoidal.left_unitality P M.dual.obj
    have hε : Functor.LaxMonoidal.ε P = eUnit.inv := by
      have hη : Functor.OplaxMonoidal.η P = eUnit.hom := Scheme.Modules.pullback_η p
      apply (cancel_mono eUnit.hom).mp
      rw [Iso.inv_hom_id, ← hη, Functor.Monoidal.ε_η]
    rw [Iso.eq_inv_comp]
    calc (λ_ (P.obj M.dual.obj)).hom ≫ P.map (λ_ M.dual.obj).inv
        = (eUnit.inv ▷ P.obj M.dual.obj) ≫ Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫
            P.map (λ_ M.dual.obj).hom ≫ P.map (λ_ M.dual.obj).inv := by
          rw [hlu, hε, Category.assoc, Category.assoc]
      _ = (eUnit.inv ▷ P.obj M.dual.obj) ≫ Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj := by
          rw [← P.map_comp, Iso.hom_inv_id, P.map_id, Category.comp_id]
  have hev : μM.hom ≫ P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv =
      (eM.hom ⊗ₘ eSrc.hom) ≫ (InvertibleSheaf.evaluationDualIso M').hom := by
    dsimp only [u]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
    change μM.hom ≫ (P.mapIso (InvertibleSheaf.evaluationDualIso M)).hom ≫
        (P.mapIso (InvertibleSheaf.evaluationDualIso M)).inv ≫ μM.inv ≫
        (eM.symm ⊗ᵢ eSrc.symm).inv ≫ (InvertibleSheaf.evaluationDualIso M').hom = _
    rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, tensorIso_inv]; rfl
  calc P.map (λ_ M.dual.obj).inv ≫ P.map (σ ▷ M.dual.obj) ≫
        P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv
      = (λ_ (P.obj M.dual.obj)).inv ≫ (eUnit.inv ▷ P.obj M.dual.obj) ≫
          (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫ P.map (σ ▷ M.dual.obj)) ≫
          P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv := by
        rw [hlu_inv]; simp only [Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫
          ((eUnit.inv ≫ P.map σ) ▷ P.obj M.dual.obj) ≫
          (μM.hom ≫ P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv) := by
        rw [hμ1]; simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫
          ((eUnit.inv ≫ P.map σ ≫ eM.hom) ⊗ₘ eSrc.hom) ≫
          (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [hev, ← tensorHom_id, ← Category.assoc ((eUnit.inv ≫ P.map σ) ⊗ₘ _),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫ (𝟙_ Y.Modules ◁ eSrc.hom) ≫
          (σ' ▷ M'.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [hσ, tensorHom_def', Category.assoc]
    _ = eSrc.hom ≫ (λ_ M'.dual.obj).inv ≫ (σ' ▷ M'.dual.obj) ≫
          (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [← leftUnitor_inv_naturality_assoc]

/-! ### 3. Link 5 Interface (`FieldFiberDualityInput`) -/

/-- **Link 5 Field-Fiber Duality Interface:**
parameterizes the field-fiber results proved in parallel on `rc-s8a-fib` (`KeyFormulaField/*`)
for an abelian scheme `A → S` of relative dimension `g` with line bundle `M` and `d` sections `s`:
1. `H^q(A_K, M_K⁻¹) = 0` for every `q ≠ g`,
2. `dim_K H^g(A_K, 𝒪_{A_K}) = 1`,
3. `H^g(A_K, δ_d^∨) : H^g(A_K, M_K⁻¹) ⟶ H^g(A_K, 𝒪_{A_K}^{⊕ d})` is bijective. -/
structure FieldFiberDualityInput {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    {d : ℕ} (s : Fin d → Γ(M.obj, ⊤)) : Prop where
  subsingleton_dual_ne : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S) (q : ℕ), q ≠ g →
    Subsingleton (Cohomology
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M).dual.obj q)
  finrank_unit_top : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
    letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
    letI : Module K (Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) :=
      cohomologyBaseModule K (A.baseChange f).toScheme _ g
    Module.finrank K (Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) = 1
  bijective_dualEval_top : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
    let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    Function.Bijective (cohomologyMap (koszulDualEvalMap
      ((InvertibleSheaf.pullback p₁).obj M) (pullbackSectionTuple p₁ M s)) g)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
