module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AcyclicResolutionPushforward
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmple
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmpleAffine
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulAcyclic
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulComplex
public import Mathlib.Order.CompletePartialOrder
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PushforwardExact
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Truncated Twisted Koszul Cochain Complex and Acyclicity (Link 6)

Defines `koszulTruncComplex M s m k₀` (`K_{k₀} ⊗ M^{⊗ m} → ... → K_0 ⊗ M^{⊗ m} → 0`), proves
exactness in all positive degrees (`exactAt_koszulTruncComplex_succ`), and proves affine-preimage
acyclicity (`isAffinePreimageAcyclic_koszulTruncComplex`) when `k₀ < m`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ZeroObject

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma koszulTwistedDiff_comp_eqToHom {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (N : InvertibleSheaf X) {p q : ℕ} (h : p = q + 1) :
    koszulTwistedDiff M s p N ≫
      eqToHom (congrArg (fun k ↦ koszulTwistedObj M d k N) h) ≫
      koszulTwistedDiff M s q N = 0 := by
  subst h; simp only [eqToHom_refl, Category.id_comp, koszulTwistedDiff_comp]

lemma koszulTwistedDiff_eqToHom_comm {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (N : InvertibleSheaf X) {p q : ℕ} (h : p = q) :
    eqToHom (congrArg (fun k ↦ koszulTwistedObj M d (k + 1) N) h) ≫
      koszulTwistedDiff M s q N =
    koszulTwistedDiff M s p N ≫
      eqToHom (congrArg (fun k ↦ koszulTwistedObj M d k N) h) := by
  subst h; simp

/-- Object function for `koszulTruncComplex`. -/
def koszulTruncObj {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (m k₀ n : ℕ) : X.Modules :=
  if n ≤ k₀ then koszulTwistedObj M d (k₀ - n) (TauCeti.tensorPow M m) else 0

lemma koszulTruncObj_le {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) {m k₀ n : ℕ}
    (hn : n ≤ k₀) :
    koszulTruncObj (d := d) M m k₀ n = koszulTwistedObj M d (k₀ - n) (TauCeti.tensorPow M m) := by
  dsimp only [koszulTruncObj]; simp [hn]

lemma koszulTruncObj_gt {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) {m k₀ n : ℕ}
    (hn : ¬ n ≤ k₀) :
    koszulTruncObj (d := d) M m k₀ n = 0 := by
  dsimp only [koszulTruncObj]; simp [hn]

/-- Truncated twisted Koszul cochain complex `K_{k₀} ⊗ M^{⊗ m} → ... → K_0 ⊗ M^{⊗ m} → 0`
in degrees `0, 1, ..., k₀`, and `0` in degrees `> k₀`. -/
def koszulTruncComplex {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (m k₀ : ℕ) : CochainComplex X.Modules ℕ :=
  CochainComplex.of
    (koszulTruncObj (d := d) M m k₀)
    (fun n ↦
      if h : n + 1 ≤ k₀ then
        eqToHom (koszulTruncObj_le (d := d) M (Nat.le_of_succ_le h)) ≫
          eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M m))
            (show k₀ - n = (k₀ - (n + 1)) + 1 by omega)) ≫
          koszulTwistedDiff M s (k₀ - (n + 1)) (TauCeti.tensorPow M m) ≫
          eqToHom (koszulTruncObj_le (d := d) M h).symm
      else 0)
    (fun n ↦ by
      by_cases h2 : n + 2 ≤ k₀
      · have h1 : n + 1 ≤ k₀ := by omega
        simp only [h1, h2, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc]
        have hstep := koszulTwistedDiff_comp_eqToHom M s (TauCeti.tensorPow M m)
          (show k₀ - (n + 1) = (k₀ - (n + 1 + 1)) + 1 by omega)
        rw [reassoc_of% hstep, zero_comp, comp_zero]
      · simp [h2])

lemma koszulTruncComplex_X_le {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (m k₀ n : ℕ) (hn : n ≤ k₀) :
    (koszulTruncComplex M s m k₀).X n = koszulTwistedObj M d (k₀ - n) (TauCeti.tensorPow M m) :=
  koszulTruncObj_le (d := d) M hn

lemma koszulTruncComplex_d_le {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (m k₀ n : ℕ) (h : n + 1 ≤ k₀) :
    (koszulTruncComplex M s m k₀).d n (n + 1) =
      eqToHom (koszulTruncComplex_X_le M s m k₀ n (Nat.le_of_succ_le h)) ≫
      eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M m))
        (show k₀ - n = (k₀ - (n + 1)) + 1 by omega)) ≫
      koszulTwistedDiff M s (k₀ - (n + 1)) (TauCeti.tensorPow M m) ≫
      eqToHom (koszulTruncComplex_X_le M s m k₀ (n + 1) h).symm := by
  dsimp only [koszulTruncComplex]
  rw [CochainComplex.of_d]
  simp only [h, ↓reduceDIte]

lemma koszulTruncComplex_d_gt {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (m k₀ n : ℕ) (h : ¬ n + 1 ≤ k₀) :
    (koszulTruncComplex M s m k₀).d n (n + 1) = 0 := by
  dsimp only [koszulTruncComplex]
  rw [CochainComplex.of_d]
  simp only [h, ↓reduceDIte]; rfl

lemma isZero_koszulTruncComplex_X_of_gt {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (m k₀ n : ℕ) (hn : k₀ < n) :
    IsZero ((koszulTruncComplex M s m k₀).X n) := by
  change IsZero (koszulTruncObj (d := d) M m k₀ n)
  rw [koszulTruncObj_gt (d := d) M (not_le.mpr hn)]
  exact Limits.isZero_zero _

lemma exactAt_koszulTruncComplex_succ {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (m k₀ : ℕ) (n : ℕ) :
    (koszulTruncComplex M s m k₀).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  by_cases h2 : n + 2 ≤ k₀
  · have h1 : n + 1 ≤ k₀ := by omega
    have h0 : n ≤ k₀ := by omega
    let q := k₀ - (n + 2)
    have hq1 : k₀ - (n + 1) = q + 1 := by omega
    have hq0 : k₀ - n = q + 2 := by omega
    let e0 : (koszulTruncComplex M s m k₀).X n ≅
        koszulTwistedObj M d (q + 2) (TauCeti.tensorPow M m) :=
      eqToIso ((koszulTruncComplex_X_le M s m k₀ n h0).trans (by rw [hq0]))
    let e1 : (koszulTruncComplex M s m k₀).X (n + 1) ≅
        koszulTwistedObj M d (q + 1) (TauCeti.tensorPow M m) :=
      eqToIso ((koszulTruncComplex_X_le M s m k₀ (n + 1) h1).trans (by rw [hq1]))
    let e2 : (koszulTruncComplex M s m k₀).X (n + 2) ≅
        koszulTwistedObj M d q (TauCeti.tensorPow M m) :=
      eqToIso (koszulTruncComplex_X_le M s m k₀ (n + 2) h2)
    let eSC : (koszulTruncComplex M s m k₀).sc' n (n + 1) (n + 2) ≅
        ShortComplex.mk (koszulTwistedDiff M s (q + 1) (TauCeti.tensorPow M m))
          (koszulTwistedDiff M s q (TauCeti.tensorPow M m)) (koszulTwistedDiff_comp M s q _) :=
      ShortComplex.isoMk e0 e1 e2
        (by
          change e0.hom ≫ koszulTwistedDiff M s (q + 1) (TauCeti.tensorPow M m) =
            (koszulTruncComplex M s m k₀).d n (n + 1) ≫ e1.hom
          rw [koszulTruncComplex_d_le M s m k₀ n h1]
          dsimp only [e0, e1, eqToIso.hom]
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
          have hc := koszulTwistedDiff_eqToHom_comm M s (TauCeti.tensorPow M m) hq1
          rw [← hc, eqToHom_trans_assoc])
        (by
          change e1.hom ≫ koszulTwistedDiff M s q (TauCeti.tensorPow M m) =
            (koszulTruncComplex M s m k₀).d (n + 1) (n + 2) ≫ e2.hom
          rw [koszulTruncComplex_d_le M s m k₀ (n + 1) h2]
          dsimp only [e1, e2, eqToIso.hom]
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.comp_id]
          rfl)
    exact ShortComplex.exact_of_iso eSC.symm (exact_koszulTwistedDiff M s hcov q _)
  · by_cases h1 : n + 1 ≤ k₀
    · have h2_zero : (koszulTruncComplex M s m k₀).d (n + 1) (n + 2) = 0 :=
        koszulTruncComplex_d_gt M s m k₀ (n + 1) h2
      have hepi_d : Epi ((koszulTruncComplex M s m k₀).d n (n + 1)) := by
        rw [koszulTruncComplex_d_le M s m k₀ n h1]
        have hzero : k₀ - (n + 1) = 0 := by omega
        have : Epi (koszulTwistedDiff M s (k₀ - (n + 1)) (TauCeti.tensorPow M m)) := by
          rw [hzero]; exact epi_koszulTwistedDiff_zero M s hcov _
        exact epi_comp _ _
      exact (ShortComplex.exact_iff_epi _ h2_zero).mpr hepi_d
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_koszulTruncComplex_X_of_gt M s m k₀ (n + 1) (by omega))

lemma isAffinePreimageAcyclic_koszulTruncComplex_anyChar
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    {m k₀ : ℕ} (hmk : k₀ < m) (n : ℕ) :
    isAffinePreimageAcyclic A.toOver.hom ((koszulTruncComplex M s m k₀).X n) := by
  intro U q hU hq
  by_cases hn : n ≤ k₀
  · rw [koszulTruncComplex_X_le M s m k₀ n hn]
    have hpos : 0 < m - (k₀ - n) := by omega
    obtain ⟨eK⟩ := nonempty_koszulTwistedObj_tensorPow_iso M (d := d) (p := k₀ - n) (m := m) (by omega)
    have h0 : IsZero ((A.toOver.hom.higherDirectImage q).obj
        (koszulTwistedObj M d (k₀ - n) (TauCeti.tensorPow M m))) :=
      IsZero.of_iso (isZero_higherDirectImage_biproduct A.toOver.hom q _ fun _ ↦
        isZero_higherDirectImage_tensorPow_anyChar A M hpar hproj hpos hq)
        ((A.toOver.hom.higherDirectImage q).mapIso eK)
    exact subsingleton_cohomology_restrict_of_isZero_higherDirectImage A.toOver.hom _ q h0 hU
  · have hX0 : (koszulTruncComplex M s m k₀).X n = (0 : A.toScheme.Modules) :=
      koszulTruncObj_gt (d := d) M hn
    rw [hX0]
    have h0 : IsZero ((Scheme.Modules.cohomologyFunctor _ q).obj
        ((0 : A.toScheme.Modules).restrict (A.toOver.hom ⁻¹ᵁ U).ι)) :=
      (Scheme.Modules.cohomologyFunctor _ q).map_isZero
        ((Scheme.Modules.restrictFunctor (A.toOver.hom ⁻¹ᵁ U).ι).map_isZero (Limits.isZero_zero _))
    refine ⟨fun a b ↦ ?_⟩
    have hid : 𝟙 _ = (0 : _ ⟶ (Scheme.Modules.cohomologyFunctor _ q).obj
        ((0 : A.toScheme.Modules).restrict (A.toOver.hom ⁻¹ᵁ U).ι)) := h0.eq_of_src _ _
    have ha : a = 0 := ConcreteCategory.congr_hom hid a
    have hb : b = 0 := ConcreteCategory.congr_hom hid b
    rw [ha, hb]

lemma isAffinePreimageAcyclic_koszulTruncComplex
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S] (_h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    {m k₀ : ℕ} (hmk : k₀ < m) (n : ℕ) :
    isAffinePreimageAcyclic A.toOver.hom ((koszulTruncComplex M s m k₀).X n) :=
  isAffinePreimageAcyclic_koszulTruncComplex_anyChar A M hpar hproj s hmk n

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
