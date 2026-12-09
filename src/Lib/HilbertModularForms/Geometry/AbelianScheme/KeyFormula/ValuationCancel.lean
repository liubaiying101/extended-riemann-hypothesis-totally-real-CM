module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulBinomial
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulCohomology
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PicRat
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelCore
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactPi
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberIso
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulAcyclic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-!
# Link 6 Main Theorem: Koszul Torsion Valuation Cancellation

Instantiates `two_complex_valuation_cancel` on the two pushforward truncated Koszul complexes
`C₁ = koszulComplexDm1 A M s` and `C₂ = koszulComplexD A M s` over a locally Noetherian
integral normal scheme `S`, proving `link6_valuation_cancel`:
`E₁ * E₂^{-d} = (R^g π_* 𝒪_A)^{(-1)^{g+1} * d}` in `LineBundleClass S`, and combining with
Link 4 (`KoszulBinomial.link4_koszul_binomial_identities`) to yield `link6_topDirectImage_picRat`:
`PicRatEq (LineBundleClass.mk (topDirectImageUnit A hF)) ((LineBundleClass.mk (rigidificationLine A M)) ^ (-2 : ℤ))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped ZeroObject MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma isZero_free_pempty (S : Scheme.{0}) :
    IsZero (FiniteLocallyFreeSheaf.free S PEmpty).obj :=
  IsZero.of_iso (isZero_biproduct_of_isEmpty (fun _ : PEmpty ↦ 𝟙_ S.Modules))
    ((FiniteLocallyFreeSheaf.isBilimitFreeBicone S PEmpty).isLimit.conePointUniqueUpToIso
      (biproduct.isLimit _))

/-- **Link 6 (Exact Picard-Group Identity, arbitrary char):** on a locally Noetherian integral
normal scheme `S`, the codimension-one torsion valuations of `koszulComplexDm1` and `koszulComplexD`
cancel, yielding `E₁ * E₂^{-d} = (R^g π_* 𝒪_A)^{(-1)^{g+1} * d}` in `LineBundleClass S`. -/
theorem link6_valuation_cancel_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hF : FieldFiberDualityInput A g M s) :
    let Q : ℕ → LineBundleClass S := fun r ↦
      if hr : 0 < r then
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow_anyChar A M hpar hproj hr))
      else 1
    (∏ r ∈ Finset.Ico 1 d, (Q r) ^ ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ))) *
      (∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ))) ^
        (-(d : ℤ)) =
      (LineBundleClass.mk (topDirectImageUnit A hF)) ^ ((-1 : ℤ) ^ (g + 1) * (d : ℤ)) := by
  intro Q
  have : ConnectedSpace S := inferInstance
  have : (Scheme.Modules.pushforward A.toOver.hom).Additive :=
    (Scheme.Modules.pushforward A.toOver.hom).additive_of_preserves_binary_products
  let C₁ := koszulComplexDm1 A M s
  let C₂ := koszulComplexD A M s
  have h0₁ : ∀ k, d ≤ k → IsZero (C₁.X k) := fun k hk ↦ by
    change IsZero ((Scheme.Modules.pushforward A.toOver.hom).obj
      (koszulTruncObj (d := d) M (d - 1) (d - 2) k))
    rw [koszulTruncObj_gt (d := d) M (by omega : ¬ k ≤ d - 2)]
    exact (Scheme.Modules.pushforward A.toOver.hom).map_isZero (isZero_zero _)
  have h0₂ : ∀ k, d ≤ k → IsZero (C₂.X k) := fun k hk ↦ by
    change IsZero ((Scheme.Modules.pushforward A.toOver.hom).obj
      (koszulTruncObj (d := d) M d (d - 1) k))
    rw [koszulTruncObj_gt (d := d) M (by omega : ¬ k ≤ d - 1)]
    exact (Scheme.Modules.pushforward A.toOver.hom).map_isZero (isZero_zero _)
  let x₀ : S := genericPoint S
  let rk (r : ℕ) : ℕ :=
    if hr : 0 < r then (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x₀ else 0
  have hrk_const {r : ℕ} (hr : 0 < r) (x : S) :
      (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x = rk r := by
    simp only [rk, dite_eq_left_of_eq_true (eq_true hr)]
    exact (pushforwardTensorPow_anyChar A M hpar hproj hr).rank.isLocallyConstant.apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
  let mkTerm (m k₀ k : ℕ) (hmk : k₀ < m) : FiniteLocallyFreeSheaf S :=
    if hk : k ≤ k₀ then
      Limits.biproduct (fun _ : KIdx d (k₀ - k) ↦
        pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - (k₀ - k)))
    else FiniteLocallyFreeSheaf.free S PEmpty
  let mkRk (m k₀ k : ℕ) : ℕ :=
    if k ≤ k₀ then d.choose (k₀ - k) * rk (m - (k₀ - k)) else 0
  have hmkRk (m k₀ k : ℕ) (hmk : k₀ < m) (x : S) : (mkTerm m k₀ k hmk).rank x = mkRk m k₀ k := by
    dsimp only [mkTerm, mkRk]
    split_ifs with hk
    · rw [rank_biproduct_const _ (rk (m - (k₀ - k))) (hrk_const (by omega)) x, card_KIdx]
    · rw [FiniteLocallyFreeSheaf.rank_free_apply]; simp
  have hmkIso (m k₀ k : ℕ) (hmk : k₀ < m) :
      Nonempty (((Scheme.Modules.pushforward A.toOver.hom).obj (koszulTruncObj (d := d) M m k₀ k)) ≅
        (mkTerm m k₀ k hmk).obj) := by
    dsimp only [mkTerm]
    by_cases hk : k ≤ k₀
    · rw [dite_eq_left_of_eq_true (eq_true hk), koszulTruncObj_le (d := d) M hk]
      obtain ⟨eK⟩ := nonempty_koszulTwistedObj_tensorPow_iso M (d := d) (p := k₀ - k) (m := m) (by omega)
      let pfE := pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - (k₀ - k))
      exact ⟨(Scheme.Modules.pushforward A.toOver.hom).mapIso eK ≪≫
        (Scheme.Modules.pushforward A.toOver.hom).mapBiproduct _ ≪≫
        ((Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct (fun _ : KIdx d (k₀ - k) ↦ pfE)).symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hk), koszulTruncObj_gt (d := d) M hk]
      have hzL : IsZero ((Scheme.Modules.pushforward A.toOver.hom).obj (0 : A.toScheme.Modules)) :=
        (Scheme.Modules.pushforward A.toOver.hom).map_isZero (isZero_zero _)
      have hzR : IsZero (FiniteLocallyFreeSheaf.free S PEmpty).obj := isZero_free_pempty S
      exact ⟨IsZero.iso hzL hzR⟩
  have hmkDet (m k₀ k : ℕ) (hmk : k₀ < m) :
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det (mkTerm m k₀ k hmk)) =
        if k ≤ k₀ then (Q (m - (k₀ - k))) ^ (d.choose (k₀ - k)) else 1 := by
    dsimp only [mkTerm]
    split_ifs with hk
    · let pfE := pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - (k₀ - k))
      have h1 : LineBundleClass.mk (FiniteLocallyFreeSheaf.det (Limits.biproduct (fun _ : KIdx d (k₀ - k) ↦ pfE))) =
          ∏ _ : KIdx d (k₀ - k), LineBundleClass.mk (FiniteLocallyFreeSheaf.det pfE) :=
        det_pi (fun _ : KIdx d (k₀ - k) ↦ pfE) (fun _ ↦ rk (m - (k₀ - k)))
          (fun _ x ↦ hrk_const (by omega) x) _
          (fun x ↦ by
            rw [rank_biproduct_const _ (rk (m - (k₀ - k))) (hrk_const (by omega)) x,
              Finset.sum_const, Finset.card_univ, smul_eq_mul])
          ((Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct (fun _ : KIdx d (k₀ - k) ↦ pfE))
      rw [h1, Finset.prod_const, Finset.card_univ, card_KIdx]
      simp only [Q, dite_eq_left_of_eq_true (eq_true (by omega : 0 < m - (k₀ - k)))]
      rfl
    · exact det_free_eq_one S PEmpty
  let E₁ (k : ℕ) := mkTerm (d - 1) (d - 2) k (by omega)
  let E₂ (k : ℕ) := mkTerm d (d - 1) k (by omega)
  have eH_lt : ∀ k, k < g →
      ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₁ ≅
        Limits.biproduct (fun _ : Fin d ↦ (HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₂)) := by
    intro k hk
    have hIsoCok := isIso_higherDirectImage_cokernel_lt A M (by omega) s hcov hF hk
    let e1 := (nonempty_koszulComplexDm1_homology_iso_anyChar A M hpar hproj (by omega) s hcov k).some
    let e2 := (nonempty_koszulComplexD_homology_iso_anyChar A M hpar hproj (by omega) s hcov k).some
    exact e1 ≪≫ (asIso ((A.toOver.hom.higherDirectImage k).map (cokernel.π (koszulDualEvalMap M s)))).symm ≪≫
      (A.toOver.hom.higherDirectImage k).mapBiproduct (fun _ : Fin d ↦ 𝟙_ A.toScheme.Modules) ≪≫
      biproduct.mapIso (fun _ ↦ e2.symm)
  have hH1_ge : ∀ k, g ≤ k → k < d →
      IsZero ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₁) := by
    intro k hk _
    obtain ⟨e1⟩ := nonempty_koszulComplexDm1_homology_iso_anyChar A M hpar hproj (by omega) s hcov k
    exact IsZero.of_iso (isZero_higherDirectImage_cokernel_ge A M (by omega) s hcov hF hk) e1
  let eH2_g : (HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) g).obj C₂ ≅
      (topDirectImageUnit A hF).obj :=
    (nonempty_koszulComplexD_homology_iso_anyChar A M hpar hproj (by omega) s hcov g).some
  have hH2_gt : ∀ k, g < k → k < d →
      IsZero ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₂) := by
    intro k hk _
    obtain ⟨e2⟩ := nonempty_koszulComplexD_homology_iso_anyChar A M hpar hproj (by omega) s hcov k
    exact IsZero.of_iso (isZero_higherDirectImage_unit_of_gt A hk) e2
  have hmain := two_complex_valuation_cancel (N := d) (d := d) (g := g) (by omega) C₁ C₂ h0₁ h0₂
    E₁ E₂ (mkRk (d - 1) (d - 2)) (mkRk d (d - 1))
    (fun k x ↦ hmkRk (d - 1) (d - 2) k (by omega) x)
    (fun k x ↦ hmkRk d (d - 1) k (by omega) x)
    (fun k ↦ (hmkIso (d - 1) (d - 2) k (by omega)).some)
    (fun k ↦ (hmkIso d (d - 1) k (by omega)).some)
    (topDirectImageUnit A hF) eH_lt hH1_ge eH2_g hH2_gt
  have hE1_prod :
      ∏ k ∈ Finset.range d, (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E₁ k))) ^ ((-1 : ℤ) ^ k) =
        ∏ r ∈ Finset.Ico 1 d, (Q r) ^ ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)) := by
    rw [show d = (d - 1) + 1 by omega, Finset.prod_range_succ]
    have hlast : LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E₁ (d - 1))) = 1 := by
      dsimp only [E₁]; rw [hmkDet (d - 1) (d - 2) (d - 1) (by omega)]; simp [show ¬ d - 1 ≤ d - 2 by omega]
    rw [hlast, one_zpow, mul_one]
    refine Finset.prod_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ _ k₂ _ h ↦ by omega)
      (fun r hr ↦ ⟨r - 1, by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega,
        by simp only [Finset.mem_Ico] at hr; omega⟩)
      (fun k hk ↦ ?_)
    have hk' : k ≤ d - 2 := by simp only [Finset.mem_range] at hk; omega
    dsimp only [E₁]
    rw [hmkDet (d - 1) (d - 2) k (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hk' h), ← zpow_natCast, ← zpow_mul]
    have hsub : d - 1 - (d - 2 - k) = k + 1 := by omega
    have hch : d.choose (d - 2 - k) = d.choose (k + 1 + 1) := by
      rw [← Nat.choose_symm (by omega : k + 1 + 1 ≤ d)]; congr 1; omega
    rw [hsub, hch, Nat.add_sub_cancel, mul_comm, show d - 1 + 1 = d by omega]
  have hE2_prod :
      ∏ k ∈ Finset.range d, (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E₂ k))) ^ ((-1 : ℤ) ^ k) =
        ∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ d - 1 := by simp only [Finset.mem_range] at hk; omega
    dsimp only [E₂]
    rw [hmkDet d (d - 1) k (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hk' h), ← zpow_natCast, ← zpow_mul]
    have hsub : d - (d - 1 - k) = k + 1 := by omega
    have hch : d.choose (d - 1 - k) = d.choose (k + 1) := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ d)]; congr 1; omega
    rw [hsub, hch, mul_comm]
  rwa [hE1_prod, hE2_prod] at hmain

/-- **Link 6 (Exact Picard-Group Identity):** backward-compatible wrapper with `h2`. -/
theorem link6_valuation_cancel {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] (h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hF : FieldFiberDualityInput A g M s) :
    let Q : ℕ → LineBundleClass S := fun r ↦
      if hr : 0 < r then
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow h2 A M hpar hproj hr))
      else 1
    (∏ r ∈ Finset.Ico 1 d, (Q r) ^ ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ))) *
      (∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ))) ^
        (-(d : ℤ)) =
      (LineBundleClass.mk (topDirectImageUnit A hF)) ^ ((-1 : ℤ) ^ (g + 1) * (d : ℤ)) :=
  link6_valuation_cancel_anyChar A M hpar hproj hg hd s hcov hF

/-- **Link 6 Corollary (`Pic(S) ⊗ ℚ` top-direct-image identity, auxiliary prime `ℓ`):**
combining Link 4 (`KoszulBinomial.link4_koszul_binomial_identities`) with Link 6
(`link6_valuation_cancel_anyChar`) yields `[R^g π_* 𝒪_A] = -2 [e^* M]` in `Pic(S) ⊗ ℚ`. -/
theorem link6_topDirectImage_picRat_prime {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver] {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos))
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (hF : FieldFiberDualityInput A g M s) :
    PicRatEq (LineBundleClass.mk (topDirectImageUnit A hF))
      ((LineBundleClass.mk (rigidificationLine A M)) ^ (-2 : ℤ)) := by
  have hL6 := link6_valuation_cancel_anyChar A M hpar hproj hg hd s hcov hF
  obtain ⟨hE2, hE1⟩ := link4_koszul_binomial_identities hℓ hℓu A hg M hpar hproj (by omega) s hcov
    hfree hker
  have hP1 := (det_pushforwardTensorPowNormalized_one_eq_anyChar A M hpar hproj hfree).2
  have hcomb : PicRatEq
      ((LineBundleClass.mk (topDirectImageUnit A hF)) ^ ((-1 : ℤ) ^ (g + 1) * (d : ℤ)))
      (((LineBundleClass.mk (rigidificationLine A M)) ^ (-2 : ℤ)) ^
        ((-1 : ℤ) ^ (g + 1) * (d : ℤ))) := by
    refine (PicRatEq.of_eq hL6.symm).trans ?_
    have hmul := hE1.mul (hE2.zpow (-(d : ℤ)))
    rw [one_zpow, mul_one, hP1, ← zpow_mul] at hmul
    rw [← zpow_mul]
    exact hmul.trans (PicRatEq.of_eq (by congr 1; ring))
  have hk_ne : (-1 : ℤ) ^ (g + 1) * (d : ℤ) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact_mod_cast (show d ≠ 0 by omega)
  exact PicRatEq.of_zpow_eq hk_ne hcomb

/-- **Link 6 Corollary (`Pic(S) ⊗ ℚ` top-direct-image identity):** backward-compatible wrapper with `h2`. -/
theorem link6_topDirectImage_picRat {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] (h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver] {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow h2 A M hpar hproj Nat.one_pos))
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (2 ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (hF : FieldFiberDualityInput A g M s) :
    PicRatEq (LineBundleClass.mk (topDirectImageUnit A hF))
      ((LineBundleClass.mk (rigidificationLine A M)) ^ (-2 : ℤ)) :=
  link6_topDirectImage_picRat_prime Nat.prime_two h2 A M hpar hproj hg hd s hcov hfree hker hF

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
