module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Lib.AlgebraicGeometry.AbelianVariety.AmpleProjective
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjConeCover
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjFromSections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.FinitePullback
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Finite Surjective Noether Normalization Projection from an Abelian Variety to `ℙ^g`

Given an abelian variety `B` of dimension `g` over an algebraically closed field `L` and an ample
invertible sheaf `M` on `B`, constructs a finite surjective `Spec L`-morphism
`f : B.toScheme ⟶ Proj (Sym_L (Fin (g + 1) → L))` together with `a > 0` such that
`M^{⊗ a} ≅ f^* 𝒪(1)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open HomogeneousLocalization TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private lemma topologicalKrullDim_proj_fin (L : Type) [Field L] (d : ℕ) :
    topologicalKrullDim (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) = d := by
  let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
  have : SmoothOfRelativeDimension d (projToSpec L (Fin (d + 1) → L)) := by
    have h := smoothOfRelativeDimension_projToSpec L (Pi.basisFun L (Fin (d + 1)))
    simpa only [Nat.card_fin, Nat.add_sub_cancel] using h
  have : IsIntegral (Proj 𝒜) := TauCeti.SymmetricAlgebra.instIsIntegralProj L _
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (projToSpec L (Fin (d + 1) → L))

private lemma homogenize_nz {L : Type} [Field L] {d : ℕ}
    (Q : MvPolynomial {j : Fin (d + 1) // j ≠ 0} L) (hQ : Q ≠ 0) :
    let m := Q.totalDegree
    let Qhom : MvPolynomial (Fin (d + 1)) L :=
      ∑ c ∈ Q.support, MvPolynomial.C (Q.coeff c) * MvPolynomial.X 0 ^ (m - c.sum fun _ k ↦ k) *
        ∏ j : {j : Fin (d + 1) // j ≠ 0}, MvPolynomial.X j.1 ^ c j
    Qhom.IsHomogeneous m ∧ Qhom ≠ 0 := by
  intro m Qhom
  refine ⟨MvPolynomial.IsHomogeneous.sum Q.support _ m fun c hc ↦ ?_, fun h0 ↦ hQ ?_⟩
  · have hdeg_le : (c.sum fun _ k ↦ k) ≤ m := MvPolynomial.le_totalDegree hc
    have hC : (MvPolynomial.C (Q.coeff c) : MvPolynomial (Fin (d + 1)) L).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin (d + 1)) (Q.coeff c)
    have hX : (MvPolynomial.X (0 : Fin (d + 1)) ^ (m - c.sum fun _ k ↦ k) :
        MvPolynomial (Fin (d + 1)) L).IsHomogeneous (m - c.sum fun _ k ↦ k) := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X L (0 : Fin (d + 1))).pow _
    have h1 : (MvPolynomial.C (Q.coeff c) * MvPolynomial.X (0 : Fin (d + 1)) ^
        (m - c.sum fun _ k ↦ k)).IsHomogeneous (m - c.sum fun _ k ↦ k) := by
      simpa only [zero_add] using hC.mul hX
    have h2 : (∏ j : {j : Fin (d + 1) // j ≠ 0}, (MvPolynomial.X j.1 : MvPolynomial (Fin (d + 1)) L) ^ c j).IsHomogeneous
        (∑ j : {j : Fin (d + 1) // j ≠ 0}, c j) := by
      simpa only [one_mul] using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun j ↦ (MvPolynomial.X j.1 : MvPolynomial (Fin (d + 1)) L) ^ c j) (fun j ↦ c j)
        fun j _ ↦ by
          simpa only [one_mul] using (MvPolynomial.isHomogeneous_X L j.1).pow (c j)
    have hsum_deg : (m - c.sum fun _ k ↦ k) + ∑ j : {j : Fin (d + 1) // j ≠ 0}, c j = m := by
      have hc_eq : (c.sum fun _ k ↦ k) = ∑ j : {j : Fin (d + 1) // j ≠ 0}, c j :=
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      omega
    have hprod := h1.mul h2; rwa [hsum_deg] at hprod
  · let φ : Fin (d + 1) → MvPolynomial {j : Fin (d + 1) // j ≠ 0} L :=
      fun j ↦ if hj : j = 0 then 1 else MvPolynomial.X ⟨j, hj⟩
    have hev : MvPolynomial.aeval φ Qhom = Q := by
      simp only [Qhom, map_sum, map_mul, map_pow, map_prod, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        φ, ↓reduceDIte, one_pow, mul_one]
      conv_rhs => rw [MvPolynomial.as_sum Q]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [MvPolynomial.monomial_eq]
      congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
    rw [← hev, h0, map_zero]

private lemma aeval_hom_frac {L K : Type*} [Field L] [Field K] [Algebra L K] {d : ℕ}
    (Q : MvPolynomial {j : Fin (d + 1) // j ≠ 0} L) (gτ : Fin (d + 1) → K) (hg0 : gτ 0 ≠ 0) :
    let m := Q.totalDegree
    let Qhom : MvPolynomial (Fin (d + 1)) L :=
      ∑ c ∈ Q.support, MvPolynomial.C (Q.coeff c) * MvPolynomial.X 0 ^ (m - c.sum fun _ k ↦ k) *
        ∏ j : {j : Fin (d + 1) // j ≠ 0}, MvPolynomial.X j.1 ^ c j
    MvPolynomial.aeval gτ Qhom =
      gτ 0 ^ m * MvPolynomial.aeval (fun j : {j : Fin (d + 1) // j ≠ 0} ↦ gτ j.1 / gτ 0) Q := by
  intro m Qhom
  simp only [Qhom, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    map_prod]
  conv_rhs =>
    arg 2; arg 2; rw [MvPolynomial.as_sum Q]
  simp only [MvPolynomial.monomial_eq, map_sum, map_mul, map_finsuppProd, MvPolynomial.aeval_C,
    map_pow, MvPolynomial.aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hdeg_le : (c.sum fun _ k ↦ k) ≤ m := MvPolynomial.le_totalDegree hc
  have hc_eq : (c.sum fun _ k ↦ k) = ∑ j : {j : Fin (d + 1) // j ≠ 0}, c j :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  rw [show (c.prod fun a b ↦ (gτ a.1 / gτ 0) ^ b) =
      ∏ a : {j : Fin (d + 1) // j ≠ 0}, (gτ a.1 / gτ 0) ^ c a from
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm (gτ 0 ^ m), mul_assoc, ← hc_eq]
  congr 1
  have hpow : gτ 0 ^ (m - c.sum fun _ k ↦ k) * gτ 0 ^ (c.sum fun _ k ↦ k) = gτ 0 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hdeg_le]
  have hne : gτ 0 ^ (c.sum fun _ k ↦ k) ≠ 0 := pow_ne_zero _ hg0
  rw [mul_div_assoc', eq_div_iff hne, mul_right_comm, hpow]

private lemma away_inj_aux {L : Type} [Field L] {d : ℕ} {B_ring K_B : Type}
    [CommRing B_ring] [Algebra L B_ring] [Field K_B] [Algebra L K_B]
    {f0 : _root_.SymmetricAlgebra L (Fin (d + 1) → L)}
    (hf0_eq : f0 = _root_.SymmetricAlgebra.ι L (Fin (d + 1) → L) ((Pi.basisFun L (Fin (d + 1))) 0))
    (hf0_mem : f0 ∈ homogeneousSubmodule L (Fin (d + 1) → L) 1)
    (φ_alg : Away (homogeneousSubmodule L (Fin (d + 1) → L)) f0 →ₐ[L] B_ring)
    (gf_alg : B_ring →ₐ[L] K_B) (gτ : Fin (d + 1) → K_B) (hgτ0 : gτ 0 ≠ 0)
    (hΛ : ∀ (P : MvPolynomial (Fin (d + 1)) L) (n : ℕ), P.IsHomogeneous n →
      MvPolynomial.aeval gτ P = 0 → P = 0)
    (hgen : ∀ j : {j : Fin (d + 1) // j ≠ 0},
      gf_alg (φ_alg (Away.mk (homogeneousSubmodule L (Fin (d + 1) → L)) hf0_mem 1
        (projCoord L j.1) (projCoord_mem j.1))) = gτ j.1 / gτ 0) :
    Function.Injective φ_alg := by
  subst hf0_eq
  let 𝒜d := homogeneousSubmodule L (Fin (d + 1) → L)
  let eqv := (Pi.basisFun L (Fin (d + 1))).symmetricAlgebraAwayEquiv 0
  let ψ : MvPolynomial {j : Fin (d + 1) // j ≠ 0} L →ₐ[L] K_B := MvPolynomial.aeval fun j ↦ gτ j.1 / gτ 0
  have hψ_eq : (gf_alg.comp φ_alg).comp eqv.symm.toAlgHom = ψ := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X]
    rw [show (eqv.symm.toAlgHom) (MvPolynomial.X j) = eqv.symm (MvPolynomial.X j) from rfl,
      Module.Basis.symmetricAlgebraAwayEquiv_symm_X]
    rw [show awayLinearMap L ((Pi.basisFun L (Fin (d + 1))) 0) ((Pi.basisFun L (Fin (d + 1))) j.1) =
      Away.mk 𝒜d hf0_mem 1 (projCoord L j.1) (projCoord_mem j.1) by
        simp only [awayLinearMap_apply, Pi.basisFun_apply, projCoord_def]; rfl]
    exact hgen j
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro y hy; obtain ⟨Q, rfl⟩ := eqv.symm.surjective y; by_contra hQ
  have hQ' : Q ≠ 0 := fun h0 ↦ hQ (h0 ▸ map_zero eqv.symm)
  obtain ⟨hQhom, hQnz⟩ := homogenize_nz Q hQ'
  have hψ0 : ψ Q = 0 := by
    rw [← hψ_eq, AlgHom.comp_apply, AlgHom.comp_apply]
    change gf_alg (φ_alg (eqv.symm Q)) = 0
    rw [show φ_alg (eqv.symm Q) = 0 from hy, map_zero]
  exact hQnz (hΛ _ _ hQhom (by rw [aeval_hom_frac Q gτ hgτ0, hψ0, mul_zero]))

/-- **Noether normalization projection for abelian varieties:** for an abelian variety `B` over an
algebraically closed field `L` and an ample invertible sheaf `M`, there exist `a > 0` and a finite
surjective `Spec L`-morphism `f : B.toScheme ⟶ ℙ^g_L` with `g = finrank L B.TangentSpace` and
`M^{⊗ a} ≅ f^* 𝒪(1)`. -/
theorem exists_finite_surjective_proj_of_isAmple {L : Type} [Field L] [IsAlgClosed L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (M : InvertibleSheaf B.toScheme)
    (hM : (LineBundleClass.mk M).IsAmple) :
    let g := Module.finrank L B.TangentSpace
    let 𝒜 := homogeneousSubmodule L (Fin (g + 1) → L)
    ∃ (a : ℕ) (_ : 0 < a) (f : B.toScheme ⟶ Proj 𝒜),
      f.IsOver (Spec (.of L)) ∧ IsFinite f ∧ Surjective f ∧
        Nonempty ((TauCeti.tensorPow M a).obj ≅ (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜 1)) := by
  classical
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  obtain ⟨a, ha, N, i, _, _, hi_pull⟩ :=
    Lib.AlgebraicGeometry.AbelianVariety.exists_closedImmersion_proj_of_isAmple (K := L) B.toScheme M hM
  let 𝒜N := homogeneousSubmodule L (Fin (N + 1) → L)
  let La : InvertibleSheaf B.toScheme := ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜N 1), inferInstance⟩
  have he_a : Nonempty ((TauCeti.tensorPow M a).obj ≅ La.obj) := by
    rw [LineBundleClass.pullback_mk] at hi_pull
    rw [← LineBundleClass.mk_eq_mk_iff]
    exact (LineBundleClass.mk_tensorPow M a).trans hi_pull.symm
  let s (k : Fin (N + 1)) : Γ(La.obj, ⊤) :=
    i.pullbackSections (Proj.twistingSheaf 𝒜N 1) ⊤ (Proj.toTwistingSheaf 𝒜N rfl ⊤ ⟨projCoord L k, projCoord_mem k⟩)
  let V (k : Fin (N + 1)) : B.toScheme.Opens := La.obj.nonvanishingLocus (s k)
  have hV_pre (k : Fin (N + 1)) : V k = i ⁻¹ᵁ Proj.basicOpen 𝒜N (projCoord L k) := by
    have h0 := Scheme.Hom.nonvanishingLocus_pullbackSections i (Proj.toTwistingSheaf 𝒜N rfl ⊤ ⟨projCoord L k, projCoord_mem k⟩)
    have hloc := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι L _)
      (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp)) 1 ⟨projCoord L k, projCoord_mem k⟩
    exact h0.trans (congrArg (i ⁻¹ᵁ ·) (hloc.trans rfl))
  have hV_cov : ⨆ k, V k = ⊤ := by
    simp only [hV_pre, ← Scheme.Hom.preimage_iSup]
    rw [show ⨆ k, Proj.basicOpen 𝒜N (projCoord L k) = ⊤ from
      by simpa only [projCoord_def, ← Pi.basisFun_apply] using
        iSup_basicOpen_ι_eq_top L (Fin (N + 1) → L) (Pi.basisFun L _) (Pi.basisFun L _).span_eq]
    exact Scheme.Hom.preimage_top i
  have hV_le (k : Fin (N + 1)) : V k ≤ La.obj.nonvanishingLocus (La.obj.presheaf.map (V k).leTop.op (s k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
  choose c hc using fun k l ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hV_le k)
    (La.obj.presheaf.map (V k).leTop.op (s l))
  beta_reduce at hc
  have hc_self (k : Fin (N + 1)) : c k k = 1 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hV_le k) ((hc k k).trans (one_smul _ _).symm)
  let η : B.toScheme := genericPoint B.toScheme
  obtain ⟨k₀, hk₀⟩ := Opens.mem_iSup.mp (hV_cov.symm ▸ Opens.mem_top η)
  have : Nonempty (V k₀) := ⟨⟨η, hk₀⟩⟩
  let K_B := B.toScheme.functionField
  let g_vec (k : Fin (N + 1)) : K_B := B.toScheme.germToFunctionField (V k₀) (c k₀ k)
  have hg_nz : g_vec ≠ 0 := fun h0 ↦ by
    have hk0 : g_vec k₀ = 1 := by simp only [g_vec, hc_self, map_one]
    exact one_ne_zero (hk0 ▸ congrFun h0 k₀)
  obtain ⟨d, Λ, hΛ0, hΛ_norm⟩ := TauCeti.exists_isNoetherNormalization.{0} (k := L) hg_nz
  let τ (j : Fin (d + 1)) : Γ(La.obj, ⊤) :=
    ∑ k : Fin (N + 1), Scheme.Modules.baseRingToGlobalSections L B.toScheme (Λ j k) • s k
  let W (j : Fin (d + 1)) : B.toScheme.Opens := La.obj.nonvanishingLocus (τ j)
  have hW_cov : ⨆ j, W j = ⊤ :=
    cone_nonvanishing_cover B La s V (fun _ ↦ rfl) hV_cov c hc hc_self hk₀ Λ
      (by simpa only [one_smul] using hΛ_norm 1 one_ne_zero)
  obtain ⟨f, hf_over, hf_pre, hf_app, ⟨hf_pull⟩⟩ := exists_proj_of_sections (K := L) (M := La) τ hW_cov
  let 𝒜d := homogeneousSubmodule L (Fin (d + 1) → L)
  have hf_proper : IsProper f := by
    have : IsProper (f ≫ Proj 𝒜d ↘ Spec (.of L)) := by rw [hf_over.1]; exact B.isProper
    exact IsProper.of_comp f (Proj 𝒜d ↘ Spec (.of L))
  have hf_ample : (LineBundleClass.pullback f (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜d 1, inferInstance⟩)).IsAmple := by
    rw [LineBundleClass.pullback_mk, show LineBundleClass.mk ((InvertibleSheaf.pullback f).obj _) =
      LineBundleClass.mk La from LineBundleClass.mk_eq_mk_iff.mpr
        ⟨show ((InvertibleSheaf.pullback f).obj ⟨Proj.twistingSheaf 𝒜d 1, inferInstance⟩).obj ≅ La.obj from hf_pull.symm⟩,
      show LineBundleClass.mk La = (LineBundleClass.mk M) ^ a from by
        rw [← LineBundleClass.mk_tensorPow]; exact LineBundleClass.mk_eq_mk_iff.mpr (Nonempty.map Iso.symm he_a)]
    exact hM.pow ha
  have hf_fin : IsFinite f := Scheme.Hom.isFinite_of_isAmple_pullback f hf_ample
  have hη_W0 : η ∈ W 0 := by
    let r0 : Γ(B.toScheme, V k₀) :=
      ∑ k : Fin (N + 1), (B.toScheme.baseRingToStructurePresheaf L).app (.op (V k₀)) (Λ 0 k) * c k₀ k
    have hr0_ne : r0 ≠ 0 := fun h0 ↦ hΛ0 (by
      rw [← germToFunctionField_linComb (Λ 0) (c k₀)]
      exact (congrArg (B.toScheme.germToFunctionField (V k₀)) h0).trans (map_zero _))
    have hη_bas : η ∈ B.toScheme.basicOpen r0 := by
      rw [B.toScheme.mem_basicOpen r0 η hk₀, isUnit_iff_ne_zero]
      intro h0; apply hr0_ne; apply B.toScheme.germToFunctionField_injective (V k₀)
      rw [map_zero]; exact h0
    have hτ0_res : La.obj.presheaf.map (V k₀).leTop.op (τ 0) =
        r0 • La.obj.presheaf.map (V k₀).leTop.op (s k₀) :=
      linComb_res s k₀ (c k₀) (hc k₀) (Λ 0)
    rw [Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (V k₀).leTop (τ 0) (hV_le k₀) hτ0_res.symm] at hη_bas
    exact hη_bas.2
  have : Nonempty (W 0) := ⟨⟨η, hη_W0⟩⟩
  have hf_dom : IsDominant f := by
    let D0 := Proj.basicOpen 𝒜d (projCoord L 0)
    have hD0_aff : IsAffineOpen D0 := Proj.isAffineOpen_basicOpen 𝒜d _ (projCoord_mem 0) one_pos
    have hW0_pre : f ⁻¹ᵁ D0 = W 0 := hf_pre 0
    have hW0_aff : IsAffineOpen (W 0) := hW0_pre ▸ hD0_aff.preimage f
    let isoD := Proj.basicOpenIsoSpec 𝒜d (projCoord L 0) (projCoord_mem 0) one_pos
    let ι0 := Proj.awayι 𝒜d (projCoord L 0) (projCoord_mem 0) one_pos
    let g0 : (W 0).toScheme ⟶ Spec (.of (Away 𝒜d (projCoord L 0))) :=
      f.resLE D0 (W 0) hW0_pre.ge ≫ isoD.hom
    have hcomp_ι0 : (W 0).ι ≫ f = g0 ≫ ι0 := by
      rw [Category.assoc, show isoD.hom ≫ ι0 = D0.ι from by
        dsimp only [isoD, ι0]; rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc],
        Scheme.Hom.resLE_comp_ι]
    have hg0_over : g0 ≫ Spec.algebraMap L _ = (W 0).ι ≫ B.toOver.hom := by
      rw [← awayι_projCoord_projToSpec 0, ← Category.assoc, ← hcomp_ι0, Category.assoc]
      change (W 0).ι ≫ f ≫ Proj 𝒜d ↘ Spec (.of L) = (W 0).ι ≫ B.toOver.hom
      rw [hf_over.1]; rfl
    let φ : CommRingCat.of (Away 𝒜d (projCoord L 0)) ⟶ Γ(B.toScheme, W 0) :=
      (Scheme.ΓSpecIso _).inv ≫ g0.appTop ≫ (W 0).topIso.hom
    have hφ_alg : CommRingCat.ofHom (algebraMap L (Away 𝒜d (projCoord L 0))) ≫ φ =
        (B.toScheme.baseRingToStructurePresheaf L).app (.op (W 0)) := by
      have happ := congrArg (fun h ↦ (Scheme.ΓSpecIso _).inv ≫ h.appTop ≫ (W 0).topIso.hom) hg0_over
      rw [Scheme.Hom.comp_appTop, Spec.algebraMap, Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality_assoc] at happ
      refine happ.trans ?_
      have hι : (W 0).ι.appTop ≫ (W 0).topIso.hom = B.toScheme.presheaf.map (W 0).leTop.op := by
        ext x; simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
        have hm : B.toScheme.presheaf.map (homOfLE (x := (W 0).ι ''ᵁ ⊤) le_top).op ≫
            B.toScheme.presheaf.map (eqToHom (W 0).ι_image_top.symm).op =
            B.toScheme.presheaf.map (W 0).leTop.op := by rw [← Functor.map_comp]; rfl
        exact congr($hm x)
      rw [Scheme.Hom.comp_appTop, Category.assoc, hι, Scheme.baseRingToStructurePresheaf_app]
      refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        Scheme.Modules.baseRingToGlobalSections_apply]; rfl
    have hφ_eq : φ = Proj.awayToSection 𝒜d (projCoord L 0) ≫ f.appLE D0 (W 0) hW0_pre.ge := by
      dsimp only [φ, g0, isoD, D0]
      simp only [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
        Proj.basicOpenToSpec_app_top, Scheme.Hom.resLE_app_top, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hinj : Function.Injective g0.appTop := by
      have hinj_φ : Function.Injective φ := by
        let gτ : Fin (d + 1) → K_B := fun j ↦ ∑ k, Λ j k • g_vec k
        let : Algebra L Γ(B.toScheme, W 0) := ((B.toScheme.baseRingToStructurePresheaf L).app (.op (W 0))).hom.toAlgebra
        let φ_alg : Away 𝒜d (projCoord L 0) →ₐ[L] Γ(B.toScheme, W 0) :=
          { φ.hom with commutes' := fun r ↦ congrArg (fun (h : CommRingCat.of L ⟶ Γ(B.toScheme, W 0)) ↦ h r) hφ_alg }
        let gf_alg : Γ(B.toScheme, W 0) →ₐ[L] K_B :=
          { (B.toScheme.germToFunctionField (W 0)).hom with
            commutes' := fun r ↦ by
              change B.toScheme.germToFunctionField (W 0)
                ((B.toScheme.baseRingToStructurePresheaf L).app (.op (W 0)) r) = algebraMap L _ r
              rw [Scheme.baseRingToStructurePresheaf_app, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
                Scheme.baseRingToFunctionField_apply]
              simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using
                B.toScheme.presheaf.germ_res_apply (W 0).leTop η _ _ }
        refine away_inj_aux (by rw [projCoord_def, Pi.basisFun_apply]) (projCoord_mem 0) φ_alg gf_alg gτ hΛ0
          (TauCeti.isNoetherNormalization_iff.mp (by simpa only [one_smul] using hΛ_norm 1 one_ne_zero)).1
          fun j ↦ ?_
        let c0j := φ (Away.mk 𝒜d (projCoord_mem 0) 1 (projCoord L j.1) (projCoord_mem j.1))
        change gf_alg c0j = gτ j.1 / gτ 0
        have hc0j_spec : c0j • La.obj.presheaf.map (W 0).leTop.op (τ 0) =
            La.obj.presheaf.map (W 0).leTop.op (τ j.1) := by
          dsimp only [c0j]; rw [hφ_eq]; exact hf_app 0 j.1 hW0_pre
        let W0' := V k₀ ⊓ W 0
        have : Nonempty W0' := ⟨⟨η, hk₀, hη_W0⟩⟩
        let r0 : Γ(B.toScheme, V k₀) :=
          ∑ k : Fin (N + 1), (B.toScheme.baseRingToStructurePresheaf L).app (.op (V k₀)) (Λ 0 k) * c k₀ k
        let rj : Γ(B.toScheme, V k₀) :=
          ∑ k : Fin (N + 1), (B.toScheme.baseRingToStructurePresheaf L).app (.op (V k₀)) (Λ j.1 k) * c k₀ k
        have hW0'_le : W0' ≤ La.obj.nonvanishingLocus (La.obj.presheaf.map W0'.leTop.op (s k₀)) := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl inf_le_left
        have hmul_W0' : B.toScheme.presheaf.map (homOfLE (inf_le_right : W0' ≤ W 0)).op c0j *
            B.toScheme.presheaf.map (homOfLE (inf_le_left : W0' ≤ V k₀)).op r0 =
            B.toScheme.presheaf.map (homOfLE (inf_le_left : W0' ≤ V k₀)).op rj := by
          refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hW0'_le ?_
          have ha := congrArg (La.obj.presheaf.map (homOfLE (inf_le_right : W0' ≤ W 0)).op) hc0j_spec
          have hb := congrArg (La.obj.presheaf.map (homOfLE (inf_le_left : W0' ≤ V k₀)).op)
            (linComb_res s k₀ (c k₀) (hc k₀) (Λ 0))
          have hc' := congrArg (La.obj.presheaf.map (homOfLE (inf_le_left : W0' ≤ V k₀)).op)
            (linComb_res s k₀ (c k₀) (hc k₀) (Λ j.1))
          simp only [Scheme.Modules.map_smul, ← La.obj.presheaf.map_comp_apply, ← op_comp] at ha hb hc'
          have heqR : homOfLE (inf_le_right : W0' ≤ W 0) ≫ (W 0).leTop = W0'.leTop := Subsingleton.elim _ _
          have heqL : homOfLE (inf_le_left : W0' ≤ V k₀) ≫ (V k₀).leTop = W0'.leTop := Subsingleton.elim _ _
          rw [heqR] at ha
          rw [heqL] at hb hc'
          dsimp only
          rw [mul_smul, ← hb, ha, hc']
        have hmul_gf := congrArg (B.toScheme.germToFunctionField W0') hmul_W0'
        simp only [map_mul] at hmul_gf
        rw [B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_right : W0' ≤ W 0)) η _ c0j,
          B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : W0' ≤ V k₀)) η _ r0,
          B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : W0' ≤ V k₀)) η _ rj] at hmul_gf
        change B.toScheme.germToFunctionField (W 0) c0j *
          B.toScheme.germToFunctionField (V k₀) r0 = B.toScheme.germToFunctionField (V k₀) rj at hmul_gf
        rw [germToFunctionField_linComb (Λ 0) (c k₀), germToFunctionField_linComb (Λ j.1) (c k₀)] at hmul_gf
        exact eq_div_of_mul_eq hΛ0 hmul_gf
      rw [show g0.appTop = (Scheme.ΓSpecIso _).hom ≫ φ ≫ (W 0).topIso.inv by
        simp only [φ, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]]
      exact (ConcreteCategory.bijective_of_isIso (W 0).topIso.inv).injective.comp
        (hinj_φ.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective)
    have : IsDominant (Spec.map g0.appTop) := ⟨by
      change DenseRange (PrimeSpectrum.comap g0.appTop.hom)
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le⟩
    have : IsAffine (W 0).toScheme := hW0_aff
    have hg0_eq : g0 ≫ (Spec _).toSpecΓ = (W 0).toScheme.toSpecΓ ≫ Spec.map g0.appTop :=
      Scheme.toSpecΓ_naturality g0
    have : IsDominant g0 := by
      have : IsDominant ((W 0).toScheme.toSpecΓ ≫ Spec.map g0.appTop) := inferInstance
      rw [← hg0_eq] at this
      have hdom : IsDominant ((g0 ≫ (Spec _).toSpecΓ) ≫ inv (Spec _).toSpecΓ) := inferInstance
      simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hdom
    have : IsDominant ((W 0).ι ≫ f) := by
      rw [hcomp_ι0, isDominant_iff, DenseRange, dense_iff_closure_eq]
      have hD0_cl : closure (D0 : Set (Proj 𝒜d)) = Set.univ := by
        rw [← dense_iff_closure_eq, dense_iff_inter_open]
        intro U hU ⟨u, hu⟩
        have hηU := ((genericPoint_spec (Proj 𝒜d)).mem_open_set_iff hU).mpr ⟨u, Set.mem_univ _, hu⟩
        have hfη : f.base η ∈ D0 := by simpa [← hW0_pre] using hη_W0
        have hηD0 := ((genericPoint_spec (Proj 𝒜d)).mem_open_set_iff D0.isOpen).mpr ⟨f.base η, Set.mem_univ _, hfη⟩
        exact ⟨genericPoint (Proj 𝒜d), hηU, hηD0⟩
      have hcl_g0 : closure (Set.range g0.base) = Set.univ :=
        ((isDominant_iff _).mp inferInstance).closure_eq
      have hD0_sub : (D0 : Set (Proj 𝒜d)) ⊆ closure (Set.range (g0 ≫ ι0).base) := by
        have hrange : (D0 : Set (Proj 𝒜d)) = Set.range ι0.base := by
          dsimp only [D0, ι0]
          rw [← Proj.opensRange_awayι 𝒜d (projCoord L 0) (projCoord_mem 0) one_pos,
            Scheme.Hom.coe_opensRange]
        rw [hrange]
        rintro _ ⟨z, rfl⟩
        have hz' : ι0.base z ∈ ι0.base '' closure (Set.range g0.base) := ⟨z, hcl_g0 ▸ Set.mem_univ z, rfl⟩
        simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp] using
          image_closure_subset_closure_image ι0.continuous hz'
      exact Set.eq_univ_iff_forall.mpr fun y ↦
        closure_minimal hD0_sub isClosed_closure (hD0_cl.symm ▸ Set.mem_univ y)
    exact IsDominant.of_comp (W 0).ι f
  have hf_closed : IsClosedMap f := Scheme.Hom.isClosedMap f
  have hf_surj : Surjective f := surjective_of_isDominant_of_isClosed_range f hf_closed.isClosed_range
  have hd_eq : d = Module.finrank L B.TangentSpace := by
    have hdim := Scheme.Hom.topologicalKrullDim_eq_of_isClosedMap_of_surjective f hf_closed
    rw [topologicalKrullDim_proj_fin, ← B.dim_def, ← B.finrank_tangentSpace_eq_dim] at hdim
    exact_mod_cast hdim.symm
  subst hd_eq
  obtain ⟨ea⟩ := he_a; exact ⟨a, ha, f, hf_over, hf_fin, hf_surj, ⟨ea.trans hf_pull⟩⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
