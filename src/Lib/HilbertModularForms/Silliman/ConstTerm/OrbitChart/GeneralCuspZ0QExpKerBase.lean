module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpMaps
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Henselian.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Mathlib.Tactic.Ring

/-!
# Kernel Helpers & Abstract Convergence Equivalence (`GeneralCuspZ0QExpKerBase`)

Provides point/section helpers, finite-product denominator-clearing identities,
`z0QDen`/`z0PSum`/`z0FP_sum`, and the abstract kernel equivalence `z0Ker_abstract`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpKerBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma mem_basicOpen_iff_ofSection_ne {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W)
    (r : Γ(X, W)) (pt : Spec (.of ℂ) ⟶ X) (hpt : LandsIn pt W) :
    pt (closedPoint ℂ) ∈ X.basicOpen r ↔ ofSection r (.of ℂ) pt ≠ 0 := by
  have hfac : Spec.map (evalSection pt hpt) ≫ hW.fromSpec = pt := by
    dsimp only [evalSection]
    rw [Spec.map_comp, Category.assoc, hW.SpecMap_appLE_fromSpec pt (isAffineOpen_top (Spec (.of ℂ))) hpt,
      ← Category.assoc, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hpt_pi : Spec.map (evalSection pt hpt) (closedPoint ℂ) =
      hW.primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩ := by
    apply hW.fromSpec.isOpenEmbedding.injective
    change (Spec.map (evalSection pt hpt) ≫ hW.fromSpec) (closedPoint ℂ) = _
    rw [hfac, hW.fromSpec_primeIdealOf]
  have hiff : ofSection r (.of ℂ) pt = 0 ↔
      r ∈ (hW.primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩).asIdeal := by
    rw [ofSection_eq hpt, ← hpt_pi]
    change (evalSection pt hpt).hom r = 0 ↔ (evalSection pt hpt).hom r ∈ (closedPoint ℂ).asIdeal
    rw [show (closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have hmem_pi : pt (closedPoint ℂ) ∈ X.basicOpen r ↔
      r ∉ (hW.primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩).asIdeal := by
    have h_eq : pt (closedPoint ℂ) = hW.fromSpec (hW.primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩) :=
      (hW.fromSpec_primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩).symm
    rw (occs := [1]) [h_eq]
    change hW.primeIdealOf ⟨pt (closedPoint ℂ), hpt trivial⟩ ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen r ↔ _
    rw [hW.fromSpec_preimage_basicOpen]
    exact Iff.rfl
  exact hmem_pi.trans (not_congr hiff.symm)

lemma ofSection_presheaf_map {X : Scheme.{0}} {U V : X.Opens} (hUV : V ≤ U)
    (s : Γ(X, U)) (pt : Spec (.of ℂ) ⟶ X) (hpt : LandsIn pt V) :
    ofSection (X.presheaf.map (homOfLE hUV).op s) (.of ℂ) pt = ofSection s (.of ℂ) pt := by
  change ofSection (Scheme.Hom.appLE (𝟙 X) U V hUV s) (.of ℂ) pt = ofSection s (.of ℂ) pt
  erw [ofSection_appLE (𝟙 X) hUV s hpt]; rw [Category.comp_id]

lemma fin_prod_clear_denom {K : Type*} [Field K] {n : ℕ}
    (x y N₁ D₁ N₂ D₂ : Fin n → K) (hD₁ : ∀ i, D₁ i ≠ 0) (hD₂ : ∀ i, D₂ i ≠ 0)
    (hx : ∀ i, x i = N₁ i / D₁ i) (hy : ∀ i, y i = N₂ i / D₂ i) :
    (∑ i : Fin n, x i * y i) * (∏ j : Fin n, D₁ j * D₂ j) =
      ∑ i : Fin n, N₁ i * N₂ i * ∏ j ∈ Finset.univ.erase i, D₁ j * D₂ j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ D₁ j * D₂ j) (Finset.mem_univ i),
    hx i, hy i, div_mul_div_comm, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hD₁ i) (hD₂ i))]

lemma fin_prod_eval_mul {n : ℕ} (fN₁ fD₁ fN₂ fD₂ s₁ s₂ : Fin n → ℂ)
    (h₁ : ∀ i, fD₁ i * s₁ i = fN₁ i) (h₂ : ∀ i, fN₂ i = fD₂ i * s₂ i) :
    ∑ i : Fin n, fN₁ i * fN₂ i * ∏ j ∈ Finset.univ.erase i, fD₁ j * fD₂ j =
      (∏ j : Fin n, fD₁ j * fD₂ j) * ∑ i : Fin n, s₁ i * s₂ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ fD₁ j * fD₂ j) (Finset.mem_univ i)]
  have hterm : fN₁ i * fN₂ i = (fD₁ i * fD₂ i) * (s₁ i * s₂ i) := by rw [← h₁ i, h₂ i]; ring
  rw [hterm, mul_assoc, mul_comm (s₁ i * s₂ i), ← mul_assoc]

def z0QDen {M₁ M₂ M_amb : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb) (hM₂ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb)
    {O : Type} [CommRing O] {D : ℕ} (ιC : O →+* CyclotomicField D ℚ) {n : ℕ} (k_of : Fin n → ℕ)
    (N_r : FormalQSeries F M₁ (CyclotomicField D ℚ))
    (D_a : Fin n → FormalQSeries F M₁ (CyclotomicField D ℚ))
    (D_b : Fin n → FormalQSeries F M₂ O) :
    FormalQSeries F M_amb (CyclotomicField D ℚ) :=
  ∏ i : Fin n, formalQSeriesOfLe hM₁ _ (N_r ^ k_of i * D_a i) *
    formalQSeriesOfLe hM₂ _ (TateCuspData.mapFormalQSeries ιC (D_b i))

def z0PSum {M₁ M₂ M_amb : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb) (hM₂ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb)
    {O : Type} [CommRing O] {D : ℕ} (ιC : O →+* CyclotomicField D ℚ) {n : ℕ} (k_of : Fin n → ℕ)
    (N_r D_r : FormalQSeries F M₁ (CyclotomicField D ℚ))
    (N_a D_a : Fin n → FormalQSeries F M₁ (CyclotomicField D ℚ))
    (N_b D_b : Fin n → FormalQSeries F M₂ O) :
    FormalQSeries F M_amb (CyclotomicField D ℚ) :=
  ∑ i : Fin n, formalQSeriesOfLe hM₁ _ (N_a i * D_r ^ k_of i) *
    formalQSeriesOfLe hM₂ _ (TateCuspData.mapFormalQSeries ιC (N_b i)) *
    ∏ j ∈ Finset.univ.erase i, formalQSeriesOfLe hM₁ _ (N_r ^ k_of j * D_a j) *
      formalQSeriesOfLe hM₂ _ (TateCuspData.mapFormalQSeries ιC (D_b j))

def z0FP_sum {n : ℕ} (k_of : Fin n → ℕ) (fNr fDr : HilbertHalfSpace F → ℂ)
    (fNa fDa fNb fDb : Fin n → HilbertHalfSpace F → ℂ) (τ : HilbertHalfSpace F) : ℂ :=
  ∑ i : Fin n, (fNa i τ * fDr τ ^ k_of i) * fNb i τ *
    ∏ j ∈ Finset.univ.erase i, (fNr τ ^ k_of j * fDa j τ) * fDb j τ

lemma z0Ker_convergent {M₁ M₂ M_amb : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb) (hM₂ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb)
    {O : Type} [CommRing O] {D : ℕ} (ιC : O →+* CyclotomicField D ℚ)
    (ιℂ : CyclotomicField D ℚ →+* ℂ) (ιO : O →+* ℂ) (hcomp : ιℂ.comp ιC = ιO)
    {n : ℕ} (k_of : Fin n → ℕ)
    {N_r D_r : FormalQSeries F M₁ (CyclotomicField D ℚ)}
    {N_a D_a : Fin n → FormalQSeries F M₁ (CyclotomicField D ℚ)}
    {N_b D_b : Fin n → FormalQSeries F M₂ O}
    {fNr fDr : HilbertHalfSpace F → ℂ} {fNa fDa fNb fDb : Fin n → HilbertHalfSpace F → ℂ}
    (hfNr : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ N_r) fNr)
    (hfDr : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ D_r) fDr)
    (hfNa : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (N_a i)) (fNa i))
    (hfDa : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (D_a i)) (fDa i))
    (hfNb : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (N_b i)) (fNb i))
    (hfDb : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (D_b i)) (fDb i)) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (z0PSum hM₁ hM₂ ιC k_of N_r D_r N_a D_a N_b D_b))
      (z0FP_sum k_of fNr fDr fNa fDa fNb fDb) := by
  dsimp only [z0PSum, z0FP_sum]
  rw [map_sum]
  refine isConvergentQSeries_sum Finset.univ fun i _ ↦ ?_
  have hTi : TateCuspData.mapFormalQSeries ιℂ (formalQSeriesOfLe hM₁ _ (N_a i * D_r ^ k_of i) *
        formalQSeriesOfLe hM₂ _ (TateCuspData.mapFormalQSeries ιC (N_b i)) *
        ∏ j ∈ Finset.univ.erase i, formalQSeriesOfLe hM₁ _ (N_r ^ k_of j * D_a j) *
          formalQSeriesOfLe hM₂ _ (TateCuspData.mapFormalQSeries ιC (D_b j))) =
      formalQSeriesOfLe hM₁ ℂ (TateCuspData.mapFormalQSeries ιℂ (N_a i) *
        (TateCuspData.mapFormalQSeries ιℂ D_r) ^ k_of i) *
      formalQSeriesOfLe hM₂ ℂ (TateCuspData.mapFormalQSeries ιO (N_b i)) *
      ∏ j ∈ Finset.univ.erase i,
        formalQSeriesOfLe hM₁ ℂ ((TateCuspData.mapFormalQSeries ιℂ N_r) ^ k_of j *
          TateCuspData.mapFormalQSeries ιℂ (D_a j)) *
        formalQSeriesOfLe hM₂ ℂ (TateCuspData.mapFormalQSeries ιO (D_b j)) := by
    simp only [map_mul, map_pow, map_prod, mapFormalQSeries_formalQSeriesOfLe, mapFormalQSeries_comp, hcomp]
  rw [hTi]
  exact hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
    (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ (hasSum_formalQSeries_mul (hfNa i) (hfDr.pow _)))
    (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₂ (hfNb i)))
    (isConvergentQSeries_prod _ fun j _ ↦ hasSum_formalQSeries_mul
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ (hasSum_formalQSeries_mul (hfNr.pow _) (hfDa j)))
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₂ (hfDb j)))

lemma z0Ker_abstract {M₁ M₂ M_amb : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁ : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb) (hM₂ : (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_amb)
    {O : Type} [CommRing O] [IsDomain O] {D : ℕ} [NeZero D] (ιC : O →+* CyclotomicField D ℚ)
    (hιC : Function.Injective ιC) (ιℂ : CyclotomicField D ℚ →+* ℂ) (hιℂ : Function.Injective ιℂ)
    (ιO : O →+* ℂ) (hcomp : ιℂ.comp ιC = ιO) {n : ℕ} (k_of : Fin n → ℕ)
    {N_r D_r : FormalQSeries F M₁ (CyclotomicField D ℚ)} (hNr0 : N_r ≠ 0)
    {N_a D_a : Fin n → FormalQSeries F M₁ (CyclotomicField D ℚ)} (hDa0 : ∀ i, D_a i ≠ 0)
    {N_b D_b : Fin n → FormalQSeries F M₂ O} (hDb0 : ∀ i, D_b i ≠ 0)
    {fNr fDr : HilbertHalfSpace F → ℂ} {fNa fDa fNb fDb : Fin n → HilbertHalfSpace F → ℂ}
    (hfNr : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ N_r) fNr)
    (hfDr : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ D_r) fDr)
    (hfNa : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (N_a i)) (fNa i))
    (hfDa : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (D_a i)) (fDa i))
    (hfNb : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (N_b i)) (fNb i))
    (hfDb : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (D_b i)) (fDb i))
    {Z0 : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z0]
    {pt_Z0 : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ Z0)}
    (hhol : ∀ z₀ ∈ halfSpaceSet F,
      HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ pt_Z0 (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀)
    (hsep : IsSeparatingFamily pt_Z0) {W₀ : Z0.Opens} (hW₀_aff : IsAffineOpen W₀)
    (s₀ : Γ(Z0, W₀)) (τ_wit : HilbertHalfSpace F)
    [IsDomain (FormalQSeries F M_amb (CyclotomicField D ℚ))]
    (val_Z0 : FractionRing (FormalQSeries F M_amb (CyclotomicField D ℚ)))
    (hmul_alg : val_Z0 * algebraMap _ _ (z0QDen hM₁ hM₂ ιC k_of N_r D_a D_b) =
      algebraMap _ _ (z0PSum hM₁ hM₂ ιC k_of N_r D_r N_a D_a N_b D_b))
    (hpt_eval : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
      ∃ _hW : LandsIn (pt_Z0 (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₀,
        ∃ c_nz : ℂ, c_nz ≠ 0 ∧
          z0FP_sum k_of fNr fDr fNa fDa fNb fDb (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
            c_nz * ofSection s₀ (.of ℂ) (pt_Z0 (fun w ↦ UpperHalfPlane.ofComplex (z w)))) :
    val_Z0 = 0 ↔ s₀ = 0 := by
  have : IsDomain (FormalQSeries F M₁ (CyclotomicField D ℚ)) := isDomain_formalQSeries
  have hfP_c := z0Ker_convergent hM₁ hM₂ ιC ιℂ ιO hcomp k_of hfNr hfDr hfNa hfDa hfNb hfDb
  have hQden0 : z0QDen hM₁ hM₂ ιC k_of N_r D_a D_b ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero
      ((map_ne_zero_iff _ (formalQSeriesOfLe_inj hM₁ _)).mpr (mul_ne_zero (pow_ne_zero _ hNr0) (hDa0 i)))
      ((map_ne_zero_iff _ (formalQSeriesOfLe_inj hM₂ _)).mpr fun h0 ↦ hDb0 i (FormalQSeries.ext (funext fun ν ↦ by
        have hc := congrArg (fun f : FormalQSeries F M₂ (CyclotomicField D ℚ) ↦ f.coeff ν) h0
        change ιC ((D_b i).coeff ν) = 0 at hc
        exact hιC (hc.trans (map_zero ιC).symm))))
  constructor
  · intro hval
    have hP0 : z0PSum hM₁ hM₂ ιC k_of N_r D_r N_a D_a N_b D_b = 0 :=
      (IsFractionRing.injective (FormalQSeries F M_amb (CyclotomicField D ℚ)) _) (by
        rw [← hmul_alg, hval, zero_mul, map_zero])
    have hfP0 : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
        z0FP_sum k_of fNr fDr fNa fDa fNb fDb (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
      filter_upwards with z
      have hts := (hfP_c (fun w ↦ UpperHalfPlane.ofComplex (z w))).2
      rw [hP0, map_zero] at hts
      have hfun : (fun ν : PosSupport M_amb ↦ (0 : FormalQSeries F M_amb ℂ).coeff ν *
          eF ν.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))) = 0 := funext fun _ ↦ zero_mul _
      exact hts.unique (by rw [hfun]; exact hasSum_zero)
    have hsec0 : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
        ∃ _h : LandsIn (pt_Z0 (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₀,
          ofSection s₀ (.of ℂ) (pt_Z0 (fun w ↦ UpperHalfPlane.ofComplex (z w))) = 0 := by
      filter_upwards [hpt_eval, hfP0] with z ⟨hW, c_nz, hcnz_ne, hfeq⟩ hf0
      exact ⟨hW, (mul_eq_zero.mp (hfeq.symm.trans hf0)).resolve_left hcnz_ne⟩
    exact analytic_zero_on_ball_implies_vanish hhol hsep hW₀_aff s₀ hsec0
  · intro hs0
    have hfP0 : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
        z0FP_sum k_of fNr fDr fNa fDa fNb fDb (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
      filter_upwards [hpt_eval] with z ⟨hW, _, _, hfeq⟩
      rw [hfeq, hs0, ofSection_eq hW, map_zero, mul_zero]
    have hP0 : z0PSum hM₁ hM₂ ιC k_of N_r D_r N_a D_a N_b D_b = 0 :=
      formalQSeries_eq_zero_of_isConvergentQSeries_nhd hιℂ hfP_c hfP0
    have hmul0 : val_Z0 * algebraMap _ _ (z0QDen hM₁ hM₂ ιC k_of N_r D_a D_b) = 0 := by
      rw [hmul_alg, hP0, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQden0)

end Z0QExpKerBase

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
