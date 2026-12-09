module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Mathlib.Tactic.Lemma

/-!
# Cone-Noether-Normalization Covering Lemma on an Abelian Variety

Proves that linear forms `Λ : Fin (d + 1) → Fin (N + 1) → L` giving a Noether normalization of the
generic-point ratios of global sections `s : Fin (N + 1) → Γ(La.obj, ⊤)` produce global sections
`τ j = ∑ k, Scheme.Modules.baseRingToGlobalSections L B.toScheme (Λ j k) • s k` whose
nonvanishing loci cover `B.toScheme`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

/-- Helper showing `X` in `FractionRing (Polynomial κ)` cannot be integral over the image of `κ`. -/
lemma exists_fracPoly_not_isIntegral {L κ : Type} [Field L] [Field κ] [Algebra L κ]
    [Algebra L (FractionRing (Polynomial κ))]
    (φ : κ →ₐ[L] FractionRing (Polynomial κ))
    (hφ : (φ : κ →+* FractionRing (Polynomial κ)) =
      (algebraMap (Polynomial κ) (FractionRing (Polynomial κ))).comp Polynomial.C)
    (hX : IsIntegral φ.range (algebraMap (Polynomial κ) (FractionRing (Polynomial κ)) Polynomial.X)) :
    False := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hX
  let fC : κ →+* FractionRing (Polynomial κ) :=
    (algebraMap (Polynomial κ) (FractionRing (Polynomial κ))).comp Polynomial.C
  have hinj : Function.Injective fC :=
    (IsFractionRing.injective (Polynomial κ) (FractionRing (Polynomial κ))).comp Polynomial.C_injective
  have hmem (s : φ.range) : ∃ c : κ, fC c = s.1 := by
    obtain ⟨c, hc⟩ := s.2; exact ⟨c, by dsimp only [fC]; rw [← hφ]; exact hc⟩
  let σ : φ.range →+* κ :=
    { toFun := fun s ↦ Classical.choose (hmem s)
      map_one' := hinj (by rw [Classical.choose_spec (hmem 1), OneMemClass.coe_one, map_one])
      map_mul' := fun a b ↦ hinj (by
        rw [map_mul, Classical.choose_spec (hmem a), Classical.choose_spec (hmem b)]
        exact Classical.choose_spec (hmem (a * b)))
      map_zero' := hinj (by rw [Classical.choose_spec (hmem 0), ZeroMemClass.coe_zero, map_zero])
      map_add' := fun a b ↦ hinj (by
        rw [map_add, Classical.choose_spec (hmem a), Classical.choose_spec (hmem b)]
        exact Classical.choose_spec (hmem (a + b))) }
  have hσ_eq : fC.comp σ = φ.range.subtype := by ext s; exact Classical.choose_spec (hmem s)
  let q : Polynomial κ := p.map σ
  have hq_monic : q.Monic := hp_monic.map σ
  have hq_eval : Polynomial.eval₂ fC (algebraMap (Polynomial κ) (FractionRing (Polynomial κ)) Polynomial.X) q = 0 := by
    rw [Polynomial.eval₂_map, hσ_eq]
    exact hp_eval
  have hq_alg : algebraMap (Polynomial κ) (FractionRing (Polynomial κ)) q = 0 := by
    have hcomp : Polynomial.eval₂ fC (algebraMap (Polynomial κ) (FractionRing (Polynomial κ)) Polynomial.X) q =
        algebraMap (Polynomial κ) (FractionRing (Polynomial κ)) (Polynomial.eval₂ Polynomial.C Polynomial.X q) := by
      rw [← Polynomial.hom_eval₂]
    rw [hcomp, Polynomial.eval₂_C_X] at hq_eval
    exact hq_eval
  have hq0 : q = 0 := IsFractionRing.injective (Polynomial κ) (FractionRing (Polynomial κ)) (hq_alg.trans (map_zero _).symm)
  exact hq_monic.ne_zero hq0

/-- Restriction of an `L`-linear combination of global sections `s` to an open `V` on which `s k₀`
is a basis, expressed in terms of transition scalars `c'`. -/
lemma linComb_res {L : Type} [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    {M : X.Modules} {N : ℕ} (s : Fin (N + 1) → Γ(M, ⊤)) {V : X.Opens} (k₀ : Fin (N + 1))
    (c' : Fin (N + 1) → Γ(X, V))
    (hc' : ∀ k, c' k • M.presheaf.map V.leTop.op (s k₀) = M.presheaf.map V.leTop.op (s k))
    (μ : Fin (N + 1) → L) :
    M.presheaf.map V.leTop.op (∑ k, Scheme.Modules.baseRingToGlobalSections L X (μ k) • s k) =
      (∑ k, (X.baseRingToStructurePresheaf L).app (.op V) (μ k) * c' k) •
        M.presheaf.map V.leTop.op (s k₀) := by
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Scheme.Modules.map_smul, ← hc' k, smul_smul, Scheme.baseRingToStructurePresheaf_app]
  rfl

/-- Generic-point image of an `L`-linear combination of transition scalars. -/
lemma germToFunctionField_linComb {L : Type} [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    [IsIntegral X] {N : ℕ} {U : X.Opens} [Nonempty U] (μ : Fin (N + 1) → L)
    (c0 : Fin (N + 1) → Γ(X, U)) :
    X.germToFunctionField U (∑ k : Fin (N + 1),
        (X.baseRingToStructurePresheaf L).app (.op U) (μ k) * c0 k) =
      ∑ k : Fin (N + 1), μ k • X.germToFunctionField U (c0 k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Algebra.smul_def, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply]
  congr 1
  rw [Scheme.baseRingToStructurePresheaf_app]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using
    X.presheaf.germ_res_apply U.leTop (genericPoint X) _
      (Scheme.Modules.baseRingToGlobalSections L X (μ k))

/-- If `Λ` is a Noether normalization of the generic-point transition ratios `g_vec`, then the
nonvanishing loci of `τ j = ∑ k, baseRingToGlobalSections L B.toScheme (Λ j k) • s k` cover
`B.toScheme`. -/
theorem cone_nonvanishing_cover {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (La : InvertibleSheaf B.toScheme)
    {N d : ℕ} (s : Fin (N + 1) → Γ(La.obj, ⊤))
    (V : Fin (N + 1) → B.toScheme.Opens) (hV_eq : ∀ k, V k = La.obj.nonvanishingLocus (s k))
    (hV_cov : ⨆ k, V k = ⊤)
    (c : ∀ k _ : Fin (N + 1), Γ(B.toScheme, V k))
    (hc : ∀ k l, c k l • La.obj.presheaf.map (V k).leTop.op (s k) =
      La.obj.presheaf.map (V k).leTop.op (s l))
    (hc_self : ∀ k, c k k = 1)
    {k₀ : Fin (N + 1)} (hk₀ : genericPoint B.toScheme ∈ V k₀) [Nonempty (V k₀)]
    (Λ : Fin (d + 1) → Fin (N + 1) → L)
    (hΛ_norm : TauCeti.IsNoetherNormalization.{0} L Λ
      (fun k ↦ B.toScheme.germToFunctionField (V k₀) (c k₀ k))) :
    ⨆ j : Fin (d + 1), La.obj.nonvanishingLocus
      (∑ k : Fin (N + 1), Scheme.Modules.baseRingToGlobalSections L B.toScheme (Λ j k) • s k) = ⊤ := by
  classical
  let g_vec : Fin (N + 1) → B.toScheme.functionField :=
    fun k ↦ B.toScheme.germToFunctionField (V k₀) (c k₀ k)
  let τ (j : Fin (d + 1)) : Γ(La.obj, ⊤) :=
    ∑ k : Fin (N + 1), Scheme.Modules.baseRingToGlobalSections L B.toScheme (Λ j k) • s k
  rw [eq_top_iff]; intro x _
  by_contra hxW
  simp only [Opens.mem_iSup, not_exists] at hxW
  obtain ⟨kx, hkx⟩ := Opens.mem_iSup.mp (hV_cov.symm ▸ Opens.mem_top x)
  have : Nonempty (V kx) := ⟨⟨x, hkx⟩⟩
  let W0 := V kx ⊓ V k₀
  have hη_kx : genericPoint B.toScheme ∈ V kx :=
    ((genericPoint_spec B.toScheme).mem_open_set_iff (V kx).isOpen).mpr ⟨x, Set.mem_univ _, hkx⟩
  have hη_W0 : genericPoint B.toScheme ∈ W0 := ⟨hη_kx, hk₀⟩
  have : Nonempty W0 := ⟨⟨genericPoint B.toScheme, hη_W0⟩⟩
  have hV_le (k : Fin (N + 1)) : V k ≤ La.obj.nonvanishingLocus (La.obj.presheaf.map (V k).leTop.op (s k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map, hV_eq]; exact le_inf le_rfl le_rfl
  have hres_cx (k : Fin (N + 1)) :
      B.toScheme.presheaf.map (homOfLE (inf_le_left : W0 ≤ V kx)).op (c kx k) =
        B.toScheme.presheaf.map (homOfLE (inf_le_left : W0 ≤ V kx)).op (c kx k₀) *
          B.toScheme.presheaf.map (homOfLE (inf_le_right : W0 ≤ V k₀)).op (c k₀ k) := by
    have hW0_le : W0 ≤ La.obj.nonvanishingLocus (La.obj.presheaf.map W0.leTop.op (s k₀)) := by
      rw [Scheme.Modules.nonvanishingLocus_map, ← hV_eq k₀]; exact le_inf le_rfl inf_le_right
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hW0_le ?_
    have h1 := congrArg (La.obj.presheaf.map (homOfLE (inf_le_left : W0 ≤ V kx)).op) (hc kx k)
    have h2 := congrArg (La.obj.presheaf.map (homOfLE (inf_le_left : W0 ≤ V kx)).op) (hc kx k₀)
    have h3 := congrArg (La.obj.presheaf.map (homOfLE (inf_le_right : W0 ≤ V k₀)).op) (hc k₀ k)
    simp only [Scheme.Modules.map_smul, ← La.obj.presheaf.map_comp_apply, ← op_comp] at h1 h2 h3
    have heq_s (a : Fin (N + 1)) (haW : W0 ≤ V a) : homOfLE haW ≫ (V a).leTop = W0.leTop := Subsingleton.elim _ _
    rw [heq_s kx inf_le_left] at h1 h2
    rw [heq_s k₀ inf_le_right] at h3
    dsimp only
    conv_lhs => rw [← h2]
    rw [smul_comm, h1, ← h3, ← mul_smul]
  have hcx_fun (k : Fin (N + 1)) :
      B.toScheme.germToFunctionField (V kx) (c kx k) =
        B.toScheme.germToFunctionField (V kx) (c kx k₀) * g_vec k := by
    rw [← B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : W0 ≤ V kx)) (genericPoint B.toScheme) hη_W0 (c kx k),
      hres_cx k, map_mul,
      B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_left : W0 ≤ V kx)) (genericPoint B.toScheme) hη_W0 (c kx k₀),
      B.toScheme.presheaf.germ_res_apply (homOfLE (inf_le_right : W0 ≤ V k₀)) (genericPoint B.toScheme) hη_W0 (c k₀ k)]
  let : Algebra L Γ(B.toScheme, V kx) := ((B.toScheme.baseRingToStructurePresheaf L).app (.op (V kx))).hom.toAlgebra
  let κ := B.toScheme.residueField x
  let ev_x : Γ(B.toScheme, V kx) →ₐ[L] κ :=
    { ((B.toScheme.residue x).hom.comp (B.toScheme.presheaf.germ (V kx) x hkx).hom) with
      commutes' := fun r ↦ by
        change B.toScheme.residue x (B.toScheme.presheaf.germ (V kx) x hkx
          ((B.toScheme.baseRingToStructurePresheaf L).app (.op (V kx)) r)) = algebraMap L κ r
        rw [Scheme.baseRingToStructurePresheaf_app, Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.baseRingToStalk_apply]
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using
          congrArg (B.toScheme.residue x) (B.toScheme.presheaf.germ_res_apply (V kx).leTop x hkx _) }
  let v : Fin (N + 1) → κ := fun k ↦ ev_x (c kx k)
  have hv_cone : TauCeti.LiesOnCone L g_vec v := by
    rw [TauCeti.liesOnCone_iff]; intro P n hP hPg
    have huP : MvPolynomial.aeval (fun k ↦ B.toScheme.germToFunctionField (V kx) (c kx k)) P = 0 := by
      rw [show (fun k ↦ B.toScheme.germToFunctionField (V kx) (c kx k)) =
        B.toScheme.germToFunctionField (V kx) (c kx k₀) • g_vec from funext hcx_fun]
      exact (TauCeti.liesOnCone_iff.mp ((TauCeti.liesOnCone_refl g_vec).smul_right _)) P n hP hPg
    let gφ : Γ(B.toScheme, V kx) →ₐ[L] B.toScheme.functionField :=
      { (B.toScheme.germToFunctionField (V kx)).hom with
        commutes' := fun r ↦ by
          change B.toScheme.germToFunctionField (V kx)
            ((B.toScheme.baseRingToStructurePresheaf L).app (.op (V kx)) r) = algebraMap L _ r
          rw [Scheme.baseRingToStructurePresheaf_app, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
            Scheme.baseRingToFunctionField_apply]
          simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using
            B.toScheme.presheaf.germ_res_apply (V kx).leTop (genericPoint B.toScheme) _ _ }
    have hPc : MvPolynomial.aeval (c kx) P = 0 := by
      apply B.toScheme.germToFunctionField_injective (V kx)
      rw [map_zero]
      change gφ (MvPolynomial.aeval (c kx) P) = 0
      rw [MvPolynomial.comp_aeval_apply]
      exact huP
    rw [show MvPolynomial.aeval v P = ev_x (MvPolynomial.aeval (c kx) P) from
      (MvPolynomial.comp_aeval_apply (c kx) ev_x P).symm, hPc, map_zero]
  have hv_sum (j : Fin (d + 1)) : ∑ k, Λ j k • v k = 0 := by
    let rj : Γ(B.toScheme, V kx) :=
      ∑ k : Fin (N + 1), (B.toScheme.baseRingToStructurePresheaf L).app (.op (V kx)) (Λ j k) * c kx k
    have hτ_res : La.obj.presheaf.map (V kx).leTop.op (τ j) =
        rj • La.obj.presheaf.map (V kx).leTop.op (s kx) :=
      linComb_res s kx (c kx) (hc kx) (Λ j)
    have hnotunit : ¬ IsUnit (B.toScheme.presheaf.germ (V kx) x hkx rj) := fun hu ↦ hxW j <| by
      have hbas : x ∈ B.toScheme.basicOpen rj := (B.toScheme.mem_basicOpen rj x hkx).mpr hu
      rw [Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (V kx).leTop (τ j) (hV_le kx) hτ_res.symm] at hbas
      exact hbas.2
    have hsum_ev : ∑ k, Λ j k • v k = ev_x rj := by
      simp only [rj, map_sum, map_mul, v, Algebra.smul_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; exact (ev_x.commutes (Λ j k)).symm
    exact hsum_ev.trans ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnotunit))
  let K' := FractionRing (Polynomial κ)
  let φ_rat : κ →ₐ[L] K' := IsScalarTower.toAlgHom L κ K'
  let xK : K' := algebraMap (Polynomial κ) K' Polynomial.X
  let v' : Fin (N + 1) → K' := fun k ↦ xK • φ_rat (v k)
  have hv'_mem (j : Fin (d + 1)) : ∑ k, Λ j k • v' k ∈ φ_rat.range := by
    have h0 : ∑ k, Λ j k • v' k = 0 := by
      have hfun : (fun k ↦ Λ j k • v' k) = fun k ↦ xK * φ_rat (Λ j k • v k) := by
        ext k; simp only [v', smul_eq_mul, map_smul]; exact (mul_smul_comm _ _ _).symm
      simp only [hfun, ← Finset.mul_sum, ← map_sum, hv_sum j, map_zero, mul_zero]
    rw [h0]; exact φ_rat.range.zero_mem
  have hint := (TauCeti.isNoetherNormalization_iff.mp hΛ_norm).2 K' v'
    ((hv_cone.map φ_rat).smul_right xK) φ_rat.range hv'_mem kx
  rw [show v' kx = xK by simp [v', v, hc_self]] at hint
  exact exists_fracPoly_not_isIntegral φ_rat rfl hint

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
