module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulTruncComplex
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
public import TauCeti.Algebra.Homology.Single.Kernel
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Acyclic Pushforward Cohomology of Truncated Koszul Complexes (Link 6)

1. `koszulComplexD`: `C_{(d)}^• = π_* (koszulTruncComplex M s d (d - 1))`, with
   `H^k(C_{(d)}^•) ≅ R^k π_* 𝒪_A`.
2. `koszulComplexDm1`: `C_{(d-1)}^• = π_* (koszulTruncComplex M s (d - 1) (d - 2))`, with
   `H^k(C_{(d-1)}^•) ≅ R^k π_* (cokernel (koszulDualEvalMap M s))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ZeroObject

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma exact_of_precomp {C : Type*} [Category C] [Abelian C]
    {X₀ X₁ X₂ X₃ : C} (p : X₀ ⟶ X₁) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (w : f ≫ g = 0)
    (h : (ShortComplex.mk (p ≫ f) g (by rw [Category.assoc, w, comp_zero])).Exact) :
    (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero] at h ⊢
  have hdesc : cokernel.π (p ≫ f) ≫ cokernel.desc (p ≫ f) (cokernel.π f)
      (by rw [Category.assoc, cokernel.condition, comp_zero]) = cokernel.π f :=
    cokernel.π_desc _ _ _
  rw [← hdesc, ← Category.assoc, h, zero_comp]

/-- Pushforward Koszul complex `C_{(d)}^• = π_* (K_{d-1} ⊗ M^{⊗ d} → ... → K_0 ⊗ M^{⊗ d})`. -/
abbrev koszulComplexD {S : Scheme.{0}} (A : AbelianScheme S) {d : ℕ}
    (M : InvertibleSheaf A.toScheme) (s : Fin d → Γ(M.obj, ⊤)) : CochainComplex S.Modules ℕ :=
  letI := (Scheme.Modules.pushforward A.toOver.hom).additive_of_preserves_binary_products
  ((Scheme.Modules.pushforward A.toOver.hom).mapHomologicalComplex _).obj
    (koszulTruncComplex M s d (d - 1))

/-- Pushforward Koszul complex `C_{(d-1)}^• = π_* (K_{d-2} ⊗ M^{⊗ (d-1)} → ... → K_0 ⊗ M^{⊗ (d-1)})`. -/
abbrev koszulComplexDm1 {S : Scheme.{0}} (A : AbelianScheme S) {d : ℕ}
    (M : InvertibleSheaf A.toScheme) (s : Fin d → Γ(M.obj, ⊤)) : CochainComplex S.Modules ℕ :=
  letI := (Scheme.Modules.pushforward A.toOver.hom).additive_of_preserves_binary_products
  ((Scheme.Modules.pushforward A.toOver.hom).mapHomologicalComplex _).obj
    (koszulTruncComplex M s (d - 1) (d - 2))

/-- For `d ≥ 2`, `H^k(C_{(d)}^•) ≅ R^k π_* 𝒪_A` in `S.Modules` for all `k : ℕ` (arbitrary char). -/
theorem nonempty_koszulComplexD_homology_iso_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (k : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj
        (koszulComplexD A M s) ≅
      (A.toOver.hom.higherDirectImage k).obj (𝟙_ A.toScheme.Modules)) := by
  let K := koszulTruncComplex M s d (d - 1)
  obtain ⟨eTop⟩ := nonempty_koszulTwistedObj_tensorPow_iso M (d := d) (p := d) (m := d) le_rfl
  let topIdx : KIdx d d := ⟨Finset.univ, Finset.card_fin d⟩
  let Ftop : KIdx d d → A.toScheme.Modules := fun _ ↦ (TauCeti.tensorPow M (d - d)).obj
  have hSub : Ftop topIdx = 𝟙_ A.toScheme.Modules := by
    dsimp only [Ftop]; rw [Nat.sub_self]; rfl
  let eTopSing : (⨁ Ftop) ≅ 𝟙_ A.toScheme.Modules :=
    { hom := biproduct.π Ftop topIdx ≫ eqToHom hSub
      inv := eqToHom hSub.symm ≫ biproduct.ι Ftop topIdx
      hom_inv_id := by
        apply biproduct.hom_ext'; intro I
        have hI : I = topIdx := Subtype.ext (Finset.eq_univ_of_card I.1 (by simpa using I.2))
        subst hI; simp
      inv_hom_id := by simp }
  let eUnit : 𝟙_ A.toScheme.Modules ≅ koszulTwistedObj M d d (TauCeti.tensorPow M d) :=
    eTopSing.symm ≪≫ eTop.symm
  let f₀ : 𝟙_ A.toScheme.Modules ⟶ K.X 0 :=
    eUnit.hom ≫ eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M d))
      (show d = (d - 1) + 1 by omega)) ≫
    koszulTwistedDiff M s (d - 1) (TauCeti.tensorPow M d) ≫
    eqToHom (koszulTruncComplex_X_le M s d (d - 1) 0 (Nat.zero_le _)).symm
  have hf₀d : f₀ ≫ K.d 0 1 = 0 := by
    have h1 : 1 ≤ d - 1 := by omega
    dsimp only [f₀]
    rw [koszulTruncComplex_d_le M s d (d - 1) 0 h1]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hstep := koszulTwistedDiff_comp_eqToHom M s (TauCeti.tensorPow M d)
      (show d - 1 = (d - 1 - 1) + 1 by omega)
    rw [reassoc_of% hstep, zero_comp, comp_zero, comp_zero]
  let ι : (CochainComplex.single₀ A.toScheme.Modules).obj (𝟙_ A.toScheme.Modules) ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K (𝟙_ A.toScheme.Modules)).symm ⟨f₀, hf₀d⟩
  have : QuasiIso ι := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero]
      have hι0 : ι.f 0 = f₀ := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · have h1 : 1 ≤ d - 1 := by omega
        let q := d - 2
        have hq1 : d - 1 = q + 1 := by omega
        have hq0 : d = q + 1 + 1 := by omega
        let e0 : ((CochainComplex.single₀ A.toScheme.Modules).obj (𝟙_ A.toScheme.Modules)).X 0 ≅
            koszulTwistedObj M d (q + 1 + 1) (TauCeti.tensorPow M d) :=
          eUnit ≪≫ eqToIso (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M d)) hq0)
        let e1 : K.X 0 ≅ koszulTwistedObj M d (q + 1) (TauCeti.tensorPow M d) :=
          eqToIso ((koszulTruncComplex_X_le M s d (d - 1) 0 (Nat.zero_le _)).trans
            (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M d)) (by omega)))
        let e2 : K.X 1 ≅ koszulTwistedObj M d q (TauCeti.tensorPow M d) :=
          eqToIso ((koszulTruncComplex_X_le M s d (d - 1) 1 h1).trans
            (congrArg (fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M d)) (by omega)))
        let eSC : ShortComplex.mk (ι.f 0) (K.d 0 1) (HomologicalComplex.single_f_d ι 1) ≅
            ShortComplex.mk (koszulTwistedDiff M s (q + 1) (TauCeti.tensorPow M d))
              (koszulTwistedDiff M s q (TauCeti.tensorPow M d)) (koszulTwistedDiff_comp M s q _) :=
          ShortComplex.isoMk e0 e1 e2
            (by
              change e0.hom ≫ koszulTwistedDiff M s (q + 1) _ = ι.f 0 ≫ e1.hom
              rw [hι0]; dsimp only [f₀, e0, e1, Iso.trans_hom, eqToIso.hom]
              simp only [Category.assoc, eqToHom_trans]
              have hc := koszulTwistedDiff_eqToHom_comm M s (TauCeti.tensorPow M d) hq1
              rw [← hc, eqToHom_trans_assoc])
            (by
              change e1.hom ≫ koszulTwistedDiff M s q _ = K.d 0 1 ≫ e2.hom
              rw [koszulTruncComplex_d_le M s d (d - 1) 0 h1]
              dsimp only [e1, e2, eqToIso.hom]
              simp only [Category.assoc, eqToHom_trans]
              have hc := koszulTwistedDiff_eqToHom_comm M s (TauCeti.tensorPow M d)
                (show d - 1 - 1 = q by omega)
              rw [← hc, eqToHom_trans_assoc, eqToHom_trans_assoc])
        exact ShortComplex.exact_of_iso eSC.symm (exact_koszulTwistedDiff M s hcov q _)
      · rw [hι0]; dsimp only [f₀]
        have := mono_koszulTwistedDiff_top (by omega : 1 ≤ d) M s hcov (TauCeti.tensorPow M d)
        exact mono_comp _ _
    | succ n =>
      rw [quasiIsoAt_iff_exactAt ι (n + 1) (CochainComplex.exactAt_succ_single_obj _ _)]
      exact exactAt_koszulTruncComplex_succ M s hcov d (d - 1) n
  exact ⟨(higherDirectImageIsoHomologyOfAcyclic A.toOver.hom ι
    (isAffinePreimageAcyclic_koszulTruncComplex_anyChar A M hpar hproj s (by omega)) k).symm⟩

/-- For `d ≥ 2`, `H^k(C_{(d)}^•) ≅ R^k π_* 𝒪_A` in `S.Modules` for all `k : ℕ`. -/
theorem nonempty_koszulComplexD_homology_iso {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (k : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj
        (koszulComplexD A M s) ≅
      (A.toOver.hom.higherDirectImage k).obj (𝟙_ A.toScheme.Modules)) :=
  nonempty_koszulComplexD_homology_iso_anyChar A M hpar hproj hd s hcov k

/-- For `d ≥ 3`, `H^k(C_{(d-1)}^•) ≅ R^k π_* (cokernel (koszulDualEvalMap M s))` in `S.Modules`
for all `k : ℕ` (arbitrary char). -/
theorem nonempty_koszulComplexDm1_homology_iso_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hd : 3 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (k : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj
        (koszulComplexDm1 A M s) ≅
      (A.toOver.hom.higherDirectImage k).obj (cokernel (koszulDualEvalMap M s))) := by
  let K := koszulTruncComplex M s (d - 1) (d - 2)
  let N := TauCeti.tensorPow M (d - 1)
  obtain ⟨eSrc, eTgt, hcomm⟩ := koszulTwistedDiff_top_iso_dualEval (by omega : 1 ≤ d) M s
  let eCok : cokernel (koszulDualEvalMap M s) ≅ cokernel (koszulTwistedDiff M s (d - 1) N) :=
    (cokernel.mapIso (koszulTwistedDiff M s (d - 1) N) (koszulDualEvalMap M s) eSrc eTgt
      (by simpa [N, show d - 1 + 1 = d by omega] using hcomm)).symm
  have hcomp : koszulTwistedDiff M s (d - 1) N ≫
      eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p N) (show d - 1 = (d - 2) + 1 by omega)) ≫
      koszulTwistedDiff M s (d - 2) N = 0 :=
    koszulTwistedDiff_comp_eqToHom M s N (by omega)
  let desc₀ : cokernel (koszulTwistedDiff M s (d - 1) N) ⟶ koszulTwistedObj M d (d - 2) N :=
    cokernel.desc _ (eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega)) ≫
      koszulTwistedDiff M s (d - 2) N) hcomp
  let f₀ : cokernel (koszulDualEvalMap M s) ⟶ K.X 0 :=
    eCok.hom ≫ desc₀ ≫ eqToHom (koszulTruncComplex_X_le M s (d - 1) (d - 2) 0 (Nat.zero_le _)).symm
  have hf₀d : f₀ ≫ K.d 0 1 = 0 := by
    have h1 : 1 ≤ d - 2 := by omega
    rw [← cancel_epi eCok.inv, comp_zero]
    dsimp only [f₀]
    rw [← Category.assoc eCok.inv, Iso.inv_hom_id_assoc]
    rw [← cancel_epi (cokernel.π (koszulTwistedDiff M s (d - 1) N)), comp_zero]
    dsimp only [desc₀]
    rw [← Category.assoc, ← Category.assoc, cokernel.π_desc,
      koszulTruncComplex_d_le M s (d - 1) (d - 2) 0 h1]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hstep := koszulTwistedDiff_comp_eqToHom M s N (show d - 2 = (d - 2 - 1) + 1 by omega)
    rw [reassoc_of% hstep, zero_comp, comp_zero]
  let ι : (CochainComplex.single₀ A.toScheme.Modules).obj (cokernel (koszulDualEvalMap M s)) ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K _).symm ⟨f₀, hf₀d⟩
  have : QuasiIso ι := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero]
      have hι0 : ι.f 0 = f₀ := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      have hMono_desc : Mono desc₀ := by
        have hEx := exact_koszulTwistedDiff M s hcov (d - 2) N
        have hEx' : (ShortComplex.mk (koszulTwistedDiff M s (d - 1) N)
            (eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega)) ≫
              koszulTwistedDiff M s (d - 2) N) hcomp).Exact := by
          let eA : koszulTwistedObj M d (d - 1 + 1) N ≅
              koszulTwistedObj M d ((d - 2) + 1 + 1) N :=
            eqToIso (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega))
          let eB : koszulTwistedObj M d (d - 1) N ≅
              koszulTwistedObj M d ((d - 2) + 1) N :=
            eqToIso (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega))
          let eSC : ShortComplex.mk (koszulTwistedDiff M s (d - 1) N)
              (eqToHom (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega)) ≫
                koszulTwistedDiff M s (d - 2) N) hcomp ≅
              ShortComplex.mk (koszulTwistedDiff M s ((d - 2) + 1) N)
                (koszulTwistedDiff M s (d - 2) N) (koszulTwistedDiff_comp M s (d - 2) N) :=
            ShortComplex.isoMk eA eB (Iso.refl _)
              (by
                change eA.hom ≫ koszulTwistedDiff M s ((d - 2) + 1) N =
                  koszulTwistedDiff M s (d - 1) N ≫ eB.hom
                dsimp only [eA, eB, eqToIso.hom]
                exact koszulTwistedDiff_eqToHom_comm M s N (show d - 1 = (d - 2) + 1 by omega))
              (by simp [eB])
          exact ShortComplex.exact_of_iso eSC.symm hEx
        exact hEx'.mono_cokernelDesc
      constructor
      · have h1 : 1 ≤ d - 2 := by omega
        let q := d - 3
        have hq1 : d - 2 = q + 1 := by omega
        have hEx := exact_koszulTwistedDiff M s hcov q N
        let eι : ShortComplex.mk (ι.f 0) (K.d 0 1) (HomologicalComplex.single_f_d ι 1) ≅
            ShortComplex.mk f₀ (K.d 0 1) hf₀d :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [hι0]) (by simp)
        refine ShortComplex.exact_of_iso eι.symm ?_
        refine exact_of_precomp (cokernel.π (koszulTwistedDiff M s (d - 1) N) ≫ eCok.inv)
          f₀ (K.d 0 1) hf₀d ?_
        let e0 : koszulTwistedObj M d (d - 1) N ≅ koszulTwistedObj M d (q + 1 + 1) N :=
          eqToIso (congrArg (fun p ↦ koszulTwistedObj M d p N) (show d - 1 = q + 1 + 1 by omega))
        let e1 : K.X 0 ≅ koszulTwistedObj M d (q + 1) N :=
          eqToIso ((koszulTruncComplex_X_le M s (d - 1) (d - 2) 0 (Nat.zero_le _)).trans
            (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega)))
        let e2 : K.X 1 ≅ koszulTwistedObj M d q N :=
          eqToIso ((koszulTruncComplex_X_le M s (d - 1) (d - 2) 1 h1).trans
            (congrArg (fun p ↦ koszulTwistedObj M d p N) (by omega)))
        let eSC : ShortComplex.mk
            ((cokernel.π (koszulTwistedDiff M s (d - 1) N) ≫ eCok.inv) ≫ f₀)
            (K.d 0 1) (by rw [Category.assoc, hf₀d, comp_zero]) ≅
            ShortComplex.mk (koszulTwistedDiff M s (q + 1) N) (koszulTwistedDiff M s q N)
              (koszulTwistedDiff_comp M s q N) :=
          ShortComplex.isoMk e0 e1 e2
            (by
              change e0.hom ≫ koszulTwistedDiff M s (q + 1) N =
                ((cokernel.π _ ≫ eCok.inv) ≫ f₀) ≫ e1.hom
              dsimp only [f₀, desc₀, e0, e1, eqToIso.hom]
              simp only [Category.assoc, Iso.inv_hom_id_assoc, cokernel.π_desc_assoc, eqToHom_trans]
              have hc := koszulTwistedDiff_eqToHom_comm M s N hq1
              rw [← hc, eqToHom_trans_assoc])
            (by
              change e1.hom ≫ koszulTwistedDiff M s q N = K.d 0 1 ≫ e2.hom
              rw [koszulTruncComplex_d_le M s (d - 1) (d - 2) 0 h1]
              dsimp only [e1, e2, eqToIso.hom]
              simp only [Category.assoc, eqToHom_trans]
              have hc := koszulTwistedDiff_eqToHom_comm M s N (show d - 2 - 1 = q by omega)
              rw [← hc, eqToHom_trans_assoc, eqToHom_trans_assoc])
        exact ShortComplex.exact_of_iso eSC.symm hEx
      · rw [hι0]; dsimp only [f₀]; exact mono_comp _ _
    | succ n =>
      rw [quasiIsoAt_iff_exactAt ι (n + 1) (CochainComplex.exactAt_succ_single_obj _ _)]
      exact exactAt_koszulTruncComplex_succ M s hcov (d - 1) (d - 2) n
  exact ⟨(higherDirectImageIsoHomologyOfAcyclic A.toOver.hom ι
    (isAffinePreimageAcyclic_koszulTruncComplex_anyChar A M hpar hproj s (by omega)) k).symm⟩

/-- For `d ≥ 3`, `H^k(C_{(d-1)}^•) ≅ R^k π_* (cokernel (koszulDualEvalMap M s))` in `S.Modules`
for all `k : ℕ`. -/
theorem nonempty_koszulComplexDm1_homology_iso {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hd : 3 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (k : ℕ) :
    Nonempty ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj
        (koszulComplexDm1 A M s) ≅
      (A.toOver.hom.higherDirectImage k).obj (cokernel (koszulDualEvalMap M s))) :=
  nonempty_koszulComplexDm1_homology_iso_anyChar A M hpar hproj hd s hcov k

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
