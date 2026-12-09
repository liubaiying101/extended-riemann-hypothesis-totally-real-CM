module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Projective Morphisms from Generating Sections of an Invertible Sheaf

Given a scheme `X` over `Spec K` and an invertible sheaf `M` with global sections
`σ : Fin (d + 1) → Γ(M.obj, ⊤)` whose nonvanishing loci cover `X`, constructs the projective
morphism `f : X ⟶ Proj (Sym_K (Fin (d + 1) → K))` over `Spec K` such that:
1. `f ⁻¹ᵁ D₊(X_k) = M.obj.nonvanishingLocus (σ k)` for every `k : Fin (d + 1)`;
2. `f.appLE` on `D₊(X_k)` sends `X_l / X_k` to the transition scalar `c k l` (`c k l • σ k = σ l`);
3. `M.obj ≅ f^* 𝒪(1)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra HomogeneousLocalization Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private lemma res_c_eq_mul {X : Scheme.{0}} {M : InvertibleSheaf X} {N : ℕ}
    (σ : Fin (N + 1) → Γ(M.obj, ⊤)) (c : ∀ k _ : Fin (N + 1), Γ(X, M.obj.nonvanishingLocus (σ k)))
    (hc : ∀ k l, c k l • M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ k) =
      M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ l))
    {k k' l : Fin (N + 1)} {W : X.Opens}
    (hWk : W ≤ M.obj.nonvanishingLocus (σ k)) (hWk' : W ≤ M.obj.nonvanishingLocus (σ k')) :
    X.presheaf.map (homOfLE hWk).op (c k l) =
      X.presheaf.map (homOfLE hWk).op (c k k') * X.presheaf.map (homOfLE hWk').op (c k' l) := by
  have hW : W ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map W.leTop.op (σ k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hWk
  apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hW
  have hmap (a : Fin (N + 1)) (hWa : W ≤ M.obj.nonvanishingLocus (σ a)) (b : Fin (N + 1)) :
      X.presheaf.map (homOfLE hWa).op (c a b) • M.obj.presheaf.map W.leTop.op (σ a) =
        M.obj.presheaf.map W.leTop.op (σ b) := by
    have h := congrArg (M.obj.presheaf.map (homOfLE hWa).op) (hc a b)
    rw [Scheme.Modules.map_smul, ← M.obj.presheaf.map_comp_apply, ← op_comp,
      ← M.obj.presheaf.map_comp_apply, ← op_comp] at h
    simpa only [Subsingleton.elim (homOfLE hWa ≫ _) W.leTop] using h
  calc X.presheaf.map (homOfLE hWk).op (c k l) • M.obj.presheaf.map W.leTop.op (σ k)
      = M.obj.presheaf.map W.leTop.op (σ l) := hmap k hWk l
    _ = X.presheaf.map (homOfLE hWk').op (c k' l) • M.obj.presheaf.map W.leTop.op (σ k') :=
      (hmap k' hWk' l).symm
    _ = _ := by rw [← hmap k hWk k', smul_smul, mul_comm]

private lemma iso_of_local_bases {X : Scheme.{0}} (M N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {ι : Type} (V : ι → X.Opens) (hcov : ⨆ k, V k = ⊤) (σ : ι → Γ(M, ⊤)) (s_tw : ι → Γ(N, ⊤))
    (hV_M : ∀ k, M.nonvanishingLocus (σ k) = V k) (hV_N : ∀ k, N.nonvanishingLocus (s_tw k) = V k)
    (c : ∀ k _ : ι, Γ(X, V k))
    (hc : ∀ k l, c k l • M.presheaf.map (V k).leTop.op (σ k) = M.presheaf.map (V k).leTop.op (σ l))
    (htw : ∀ k l, N.presheaf.map (V k).leTop.op (s_tw l) = c k l • N.presheaf.map (V k).leTop.op (s_tw k)) :
    Nonempty (M ≅ N) := by
  let M' : SheafOfModules X.ringCatSheaf := M
  let N' : SheafOfModules X.ringCatSheaf := N
  let σk (k : ι) : M'.val.obj (op (V k)) := M.presheaf.map (V k).leTop.op (σ k)
  let sk (k : ι) : N'.val.obj (op (V k)) := N.presheaf.map (V k).leTop.op (s_tw k)
  let eM (k : ι) := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul (σk k) fun W j ↦ by
    change Function.Bijective (fun r : Γ(X, W) ↦ r • M.presheaf.map j.op (M.presheaf.map (V k).leTop.op (σ k)))
    simpa only [← M.presheaf.map_comp_apply, ← op_comp] using (Scheme.Modules.le_nonvanishingLocus_iff (σ k) (V k).leTop).mp (hV_M k).ge W j
  let eN (k : ι) := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul (sk k) fun W j ↦ by
    change Function.Bijective (fun r : Γ(X, W) ↦ r • N.presheaf.map j.op (N.presheaf.map (V k).leTop.op (s_tw k)))
    simpa only [← N.presheaf.map_comp_apply, ← op_comp] using (Scheme.Modules.le_nonvanishingLocus_iff (s_tw k) (V k).leTop).mp (hV_N k).ge W j
  let ψ_loc (k : ι) : M'.over (V k) ⟶ N'.over (V k) := (eM k).inv ≫ (eN k).hom
  have hψ_app (k : ι) {W : X.Opens} (hWk : W ≤ V k) (r : Γ(X, W)) :
      (ψ_loc k).val.app (op (Over.mk (homOfLE hWk))) (r • M.presheaf.map W.leTop.op (σ k)) =
        r • N.presheaf.map W.leTop.op (s_tw k) := by
    let Y := op (Over.mk (homOfLE hWk))
    have hM : (eM k).hom.val.app Y r = r • M.presheaf.map W.leTop.op (σ k) := by
      rw [TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app]
      change r • M.presheaf.map (homOfLE hWk).op (M.presheaf.map (V k).leTop.op (σ k)) = _
      rw [← M.presheaf.map_comp_apply, ← op_comp]; rfl
    have hN : (eN k).hom.val.app Y r = r • N.presheaf.map W.leTop.op (s_tw k) := by
      rw [TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app]
      change r • N.presheaf.map (homOfLE hWk).op (N.presheaf.map (V k).leTop.op (s_tw k)) = _
      rw [← N.presheaf.map_comp_apply, ← op_comp]; rfl
    have hid := congrArg (fun f : SheafOfModules.unit (X.ringCatSheaf.over (V k)) ⟶ _ ↦
      f.val.app Y (show (SheafOfModules.unit (X.ringCatSheaf.over (V k))).val.obj Y from r)) (eM k).hom_inv_id
    change (eM k).inv.val.app Y ((eM k).hom.val.app Y r) = r at hid
    rw [← hM]; change (eN k).hom.val.app Y ((eM k).inv.val.app Y ((eM k).hom.val.app Y r)) = _; rw [hid, hN]
  have hψ_compat : ∀ k k' (W : X.Opens) (hk : W ≤ V k) (hk' : W ≤ V k') (m : M.val.obj (op W)),
      (ψ_loc k).val.app (op (Over.mk (homOfLE hk))) m =
        (ψ_loc k').val.app (op (Over.mk (homOfLE hk'))) m := by
    intro k k' W hk hk' m
    have hWk' : W ≤ M.nonvanishingLocus (M.presheaf.map W.leTop.op (σ k')) := by
      rw [Scheme.Modules.nonvanishingLocus_map, hV_M]; exact le_inf le_rfl hk'
    obtain ⟨r, rfl⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hWk' m; dsimp only
    have h1 := congrArg (M.presheaf.map (homOfLE hk).op) (hc k k')
    have h2 := congrArg (N.presheaf.map (homOfLE hk).op) (htw k k').symm
    rw [Scheme.Modules.map_smul, ← M.presheaf.map_comp_apply, ← op_comp, ← M.presheaf.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE hk ≫ (V k).leTop) W.leTop] at h1
    rw [Scheme.Modules.map_smul, ← N.presheaf.map_comp_apply, ← op_comp, ← N.presheaf.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE hk ≫ (V k).leTop) W.leTop] at h2
    conv_lhs => rw [← h1, smul_smul, hψ_app k hk, ← smul_smul, h2]
    rw [hψ_app k' hk']
  let Ψ : M ⟶ N := SheafOfModules.glueOfOpenCover M' N' V hcov ψ_loc hψ_compat
  have : IsIso Ψ := Scheme.Modules.isIso_of_forall_exists_bijective_smul Ψ fun x ↦ by
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
    refine ⟨V k, hk, M.presheaf.map (V k).leTop.op (σ k), fun W j ↦ ?_⟩
    have hΨ_k : Ψ.app (V k) (M.presheaf.map (V k).leTop.op (σ k)) = N.presheaf.map (V k).leTop.op (s_tw k) := by
      have h2 : (ψ_loc k).val.app (op (Over.mk (homOfLE le_rfl))) (σk k) = N.presheaf.map (V k).leTop.op (s_tw k) := by
        dsimp only [σk]; simpa only [one_smul] using hψ_app k le_rfl 1
      exact (SheafOfModules.glueOfOpenCover_app M' N' V hcov ψ_loc hψ_compat k (V k) le_rfl (σk k)).trans h2
    rw [hΨ_k]; change Function.Bijective (fun r : Γ(X, W) ↦ r • N.presheaf.map j.op (N.presheaf.map (V k).leTop.op (s_tw k)))
    simpa only [← N.presheaf.map_comp_apply, ← op_comp] using (Scheme.Modules.le_nonvanishingLocus_iff (s_tw k) (V k).leTop).mp (hV_N k).ge W j
  exact ⟨asIso Ψ⟩

/-- Construct a morphism `X ⟶ ℙ^N_K` from global sections `σ : Fin (N + 1) → Γ(M.obj, ⊤)` of an
invertible sheaf `M` whose nonvanishing loci cover `X`, with `M.obj ≅ f^* 𝒪(1)` and explicit
pullback of chart ratios `X_l / X_k`. -/
theorem exists_proj_of_sections {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))]
    {M : InvertibleSheaf X} {N : ℕ} (σ : Fin (N + 1) → Γ(M.obj, ⊤))
    (hcov : ⨆ k, M.obj.nonvanishingLocus (σ k) = ⊤) :
    let 𝒜 := homogeneousSubmodule K (Fin (N + 1) → K)
    ∃ f : X ⟶ Proj 𝒜, f.IsOver (Spec (.of K)) ∧
      (∀ k : Fin (N + 1), f ⁻¹ᵁ Proj.basicOpen 𝒜 (projCoord K k) = M.obj.nonvanishingLocus (σ k)) ∧
      (∀ k l : Fin (N + 1), ∀ (hpre : f ⁻¹ᵁ Proj.basicOpen 𝒜 (projCoord K k) =
          M.obj.nonvanishingLocus (σ k)),
        f.appLE (Proj.basicOpen 𝒜 (projCoord K k)) (M.obj.nonvanishingLocus (σ k)) hpre.ge
          (Proj.awayToSection 𝒜 (projCoord K k)
            (Away.mk 𝒜 (projCoord_mem k) 1 (projCoord K l) (projCoord_mem l))) •
          M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ k) =
          M.obj.presheaf.map (M.obj.nonvanishingLocus (σ k)).leTop.op (σ l)) ∧
      Nonempty (M.obj ≅ (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜 1)) := by
  classical
  let 𝒜 := homogeneousSubmodule K (Fin (N + 1) → K)
  let V : Fin (N + 1) → X.Opens := fun k ↦ M.obj.nonvanishingLocus (σ k)
  have hVk_le (k : Fin (N + 1)) : V k ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map (V k).leTop.op (σ k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
  choose c hc using fun k l ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hVk_le k)
    (M.obj.presheaf.map (V k).leTop.op (σ l))
  beta_reduce at hc
  have hc_self (k : Fin (N + 1)) : c k k = 1 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hVk_le k) ((hc k k).trans (one_smul _ _).symm)
  let rK_top (U : X.Opens) : CommRingCat.of K ⟶ Γ(U.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (U.ι ≫ (X ↘ Spec (.of K))).appTop
  let algebraTop (U : X.Opens) : Algebra K Γ(U.toScheme, ⊤) := (rK_top U).hom.toAlgebra
  let φ (k : Fin (N + 1)) : _root_.SymmetricAlgebra K (Fin (N + 1) → K) →ₐ[K] Γ((V k).toScheme, ⊤) :=
    let _ := algebraTop (V k)
    _root_.SymmetricAlgebra.lift (Fintype.linearCombination K fun l ↦ (V k).topIso.inv (c k l))
  have hφ_coord (k l : Fin (N + 1)) : φ k (projCoord K l) = (V k).topIso.inv (c k l) := by
    let _ := algebraTop (V k); simp [φ, projCoord_def, Fintype.linearCombination_apply, Pi.single_apply]
  have hφ_irr (k : Fin (N + 1)) : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (φ k).toRingHom = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (x := projCoord K k) ?_) ?_
    · rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (projCoord_mem k) one_ne_zero]
    · change IsUnit (φ k (projCoord K k)); rw [hφ_coord, hc_self, map_one]; exact isUnit_one
  let i_loc (k : Fin (N + 1)) : (V k).toScheme ⟶ Proj 𝒜 := Proj.fromOfGlobalSections 𝒜 (φ k).toRingHom (hφ_irr k)
  let 𝒰 := X.openCoverOfIsOpenCover V hcov
  have hglue : ∀ k k', Limits.pullback.fst (𝒰.f k) (𝒰.f k') ≫ i_loc k =
      Limits.pullback.snd (𝒰.f k) (𝒰.f k') ≫ i_loc k' := by
    intro (k : Fin (N + 1)) (k' : Fin (N + 1))
    change Limits.pullback.fst (V k).ι (V k').ι ≫ i_loc k = Limits.pullback.snd (V k).ι (V k').ι ≫ i_loc k'
    let W := V k ⊓ V k'; let e := (isPullback_opens_inf (V k) (V k')).isoPullback
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc,
      (isPullback_opens_inf (V k) (V k')).isoPullback_hom_fst, (isPullback_opens_inf (V k) (V k')).isoPullback_hom_snd]
    let pL := X.homOfLE (inf_le_left : W ≤ V k); let pR := X.homOfLE (inf_le_right : W ≤ V k')
    rw [Proj.fromOfGlobalSections_naturality 𝒜 (φ k).toRingHom (hφ_irr k) pL,
      Proj.fromOfGlobalSections_naturality 𝒜 (φ k').toRingHom (hφ_irr k') pR]
    have hmul : X.presheaf.map (homOfLE (inf_le_left : W ≤ V k)).op (c k k') *
        X.presheaf.map (homOfLE (inf_le_right : W ≤ V k')).op (c k' k) = 1 := by
      rw [← res_c_eq_mul σ c hc inf_le_left inf_le_right, hc_self, map_one]
    let u : Γ(W.toScheme, ⊤)ˣ :=
      ⟨W.topIso.inv (X.presheaf.map (homOfLE (inf_le_left : W ≤ V k)).op (c k k')),
       W.topIso.inv (X.presheaf.map (homOfLE (inf_le_right : W ≤ V k')).op (c k' k)),
       by rw [← map_mul, hmul, map_one], by rw [mul_comm, ← map_mul, hmul, map_one]⟩
    let _ := algebraTop W
    let mkφ (b : Fin (N + 1)) (hb : W ≤ V b) : _root_.SymmetricAlgebra K (Fin (N + 1) → K) →ₐ[K] Γ(W.toScheme, ⊤) :=
      { ((X.homOfLE hb).appTop.hom.comp (φ b).toRingHom) with
        commutes' r := by
          change (X.homOfLE hb).appTop (φ b (algebraMap K _ r)) = (rK_top W).hom r
          have hrK : rK_top W = rK_top (V b) ≫ (X.homOfLE hb).appTop := by
            change (Scheme.ΓSpecIso _).inv ≫ (W.ι ≫ _).appTop =
              ((Scheme.ΓSpecIso _).inv ≫ ((V b).ι ≫ _).appTop) ≫ (X.homOfLE hb).appTop
            rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.homOfLE_ι]
          let _ := algebraTop (V b); rw [(φ b).commutes, hrK]; rfl }
    have hres_eq (b : Fin (N + 1)) (hb : W ≤ V b) (r : Γ(X, V b)) :
        (X.homOfLE hb).appTop ((V b).topIso.inv r) = W.topIso.inv (X.presheaf.map (homOfLE hb).op r) := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
      exact ((X.presheaf.map_comp_apply _ _ r).symm.trans
        (congrArg (fun f : W.ι ''ᵁ ⊤ ⟶ V b ↦ X.presheaf.map f.op r) (Subsingleton.elim _ _))).trans
        (X.presheaf.map_comp_apply _ _ r)
    have hscale_ι (m : Fin (N + 1) → K) :
        mkφ k inf_le_left (_root_.SymmetricAlgebra.ι K _ m) = u.val * mkφ k' inf_le_right (_root_.SymmetricAlgebra.ι K _ m) := by
      have hm : m = ∑ l : Fin (N + 1), m l • Pi.single l (1 : K) := by
        simpa using ((Pi.basisFun K (Fin (N + 1))).sum_repr m).symm
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      simp only [map_sum, map_smul]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm u.val]; congr 1; rw [← projCoord_def]
      change (X.homOfLE inf_le_left).appTop (φ k (projCoord K l)) = u.val * (X.homOfLE inf_le_right).appTop (φ k' (projCoord K l))
      rw [hφ_coord, hφ_coord, hres_eq k inf_le_left, hres_eq k' inf_le_right]
      change _ = W.topIso.inv _ * W.topIso.inv _; rw [← map_mul, ← res_c_eq_mul σ c hc inf_le_left inf_le_right]
    exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒜
      (pR.appTop.hom.comp (φ k').toRingHom) (pL.appTop.hom.comp (φ k).toRingHom) u
      (fun d a ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq (mkφ k' inf_le_right) (mkφ k inf_le_left) u.val hscale_ι ha)
      (by rw [← Ideal.map_map, hφ_irr k', Ideal.map_top])
  let i : X ⟶ Proj 𝒜 := 𝒰.glueMorphisms i_loc hglue
  have hi_loc (k : Fin (N + 1)) : (V k).ι ≫ i = i_loc k := 𝒰.ι_glueMorphisms i_loc hglue k
  have hi_over : i.IsOver (Spec (.of K)) := ⟨by
    refine 𝒰.hom_ext _ _ fun (k : Fin (N + 1)) ↦ ?_
    change (V k).ι ≫ i ≫ projToSpec K _ = (V k).ι ≫ (X ↘ Spec (.of K))
    rw [← Category.assoc, hi_loc k, projToSpec_def, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero,
      Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap K (𝒜 0)) ≫ CommRingCat.ofHom ((φ k).toRingHom.comp (algebraMap (𝒜 0) _)) = rK_top (V k) :=
      CommRingCat.hom_ext <| by
        ext r; let _ := algebraTop (V k); change (φ k) (algebraMap K _ r) = (rK_top (V k)).hom r; exact (φ k).commutes r
    rw [hcomp, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]⟩
  have hpre (k : Fin (N + 1)) : i ⁻¹ᵁ Proj.basicOpen 𝒜 (projCoord K k) = V k := by
    ext x; obtain ⟨k', hk'⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
    have h1 : x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (projCoord K k) ↔ x ∈ (V k').ι ''ᵁ (i_loc k' ⁻¹ᵁ Proj.basicOpen 𝒜 (projCoord K k)) := by
      rw [← hi_loc k', Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact ⟨fun hx ↦ ⟨hk', hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    simp only [SetLike.mem_coe] at h1 ⊢
    rw [h1, Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 (φ k').toRingHom (hφ_irr k') one_pos (projCoord_mem k)]
    change x ∈ (V k').ι ''ᵁ (V k').toScheme.basicOpen ((φ k') (projCoord K k)) ↔ _
    rw [hφ_coord, Scheme.Opens.ι_image_basicOpen_topIso_inv,
      Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (V k').leTop (σ k) (hVk_le k') (hc k' k)]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hk', hx⟩⟩
  have hu (k : Fin (N + 1)) : IsUnit (φ k (projCoord K k)) := by rw [hφ_coord, hc_self, map_one]; exact isUnit_one
  have hu_one (k : Fin (N + 1)) : (hu k).unit = 1 := Units.ext <| by change φ k (projCoord K k) = 1; rw [hφ_coord, hc_self, map_one]
  have hchart (k : Fin (N + 1)) : i.resLE (Proj.basicOpen 𝒜 (projCoord K k)) (V k) (hpre k).ge ≫
      (Proj.basicOpenIsoSpec 𝒜 (projCoord K k) (projCoord_mem k) one_pos).hom =
      (V k).toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k))) := by
    rw [← cancel_mono (Proj.basicOpenIsoSpec 𝒜 (projCoord K k) (projCoord_mem k) one_pos).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← cancel_mono (Proj.basicOpen 𝒜 (projCoord K k)).ι, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι, hi_loc k, Proj.basicOpenIsoSpec_inv_ι]
    exact Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (φ k).toRingHom (hφ_irr k) one_pos (projCoord_mem k) (hu k)
  have happLE (k l : Fin (N + 1)) :
      i.appLE (Proj.basicOpen 𝒜 (projCoord K k)) (V k) (hpre k).ge
        (Proj.awayToSection 𝒜 (projCoord K k) (Away.mk 𝒜 (projCoord_mem k) 1 (projCoord K l) (projCoord_mem l))) = c k l := by
    have happ := congrArg Scheme.Hom.appTop (hchart k)
    simp only [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top, Scheme.Hom.resLE_app_top, Category.assoc] at happ
    have hrhs : (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k)))).appTop ≫ (V k).toScheme.toSpecΓ.appTop =
        (Scheme.ΓSpecIso (.of (Away 𝒜 (projCoord K k)))).hom ≫ CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k)) := by simp
    have happ' := congrArg (fun f ↦ (Scheme.ΓSpecIso _).inv ≫ f) (happ.trans hrhs)
    simp only [Iso.inv_hom_id_assoc] at happ'
    have hval := congrArg (fun f ↦ f (Away.mk 𝒜 (projCoord_mem k) 1 (projCoord K l) (projCoord_mem l))) happ'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hval
    rw [Away.lift_mk, pow_one, hu_one, inv_one, Units.val_one, mul_one] at hval
    exact (ConcreteCategory.bijective_of_isIso (V k).topIso.inv).injective (hval.trans (hφ_coord k l))
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 1) :=
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf K _ 1
  let N_mod : X.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 1)
  let s_tw (k : Fin (N + 1)) : Γ(N_mod, ⊤) :=
    i.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨projCoord K k, projCoord_mem k⟩)
  have hV_N (k : Fin (N + 1)) : N_mod.nonvanishingLocus (s_tw k) = V k := by
    have h0 := Scheme.Hom.nonvanishingLocus_pullbackSections i (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨projCoord K k, projCoord_mem k⟩)
    have hloc := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι K _)
      (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) 1 ⟨projCoord K k, projCoord_mem k⟩
    rw [show ((Proj.twistingSheaf 𝒜 ↑(1 : ℕ)).nonvanishingLocus _) = Proj.basicOpen 𝒜 (projCoord K k) from hloc.trans rfl, hpre k] at h0
    exact h0
  have htw_rel (k l : Fin (N + 1)) :
      N_mod.presheaf.map (V k).leTop.op (s_tw l) = c k l • N_mod.presheaf.map (V k).leTop.op (s_tw k) := by
    let D_k := Proj.basicOpen 𝒜 (projCoord K k)
    have hmap (a : Fin (N + 1)) : N_mod.presheaf.map (V k).leTop.op (s_tw a) =
        i.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) D_k (V k) (hpre k).ge
          ((Proj.twistingSheaf 𝒜 1).presheaf.map D_k.leTop.op (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨projCoord K a, projCoord_mem a⟩)) := by
      have h1 : N_mod.presheaf.map (V k).leTop.op (s_tw a) =
          i.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ (V k) (le_top.trans (Scheme.Hom.preimage_top i).ge)
            (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨projCoord K a, projCoord_mem a⟩) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply]; rfl
      exact h1.trans (i.pullbackSectionsLE_map (Proj.twistingSheaf 𝒜 1) ⊤ (V k)
        (le_top.trans (Scheme.Hom.preimage_top i).ge) (homOfLE le_top : D_k ⟶ ⊤) (hpre k).ge
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨projCoord K a, projCoord_mem a⟩)).symm
    rw [hmap l, hmap k, Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf,
      Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜) 1 ⟨projCoord K l, projCoord_mem l⟩ (projCoord_mem k),
      Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (𝒜 := 𝒜) (projCoord K k) (projCoord_mem k) D_k le_rfl,
      map_smulₛₗ, happLE k l]; rfl
  refine ⟨i, hi_over, hpre, fun k l hpre' ↦ ?_, iso_of_local_bases M.obj N_mod V hcov σ s_tw (fun _ ↦ rfl) hV_N c hc htw_rel⟩
  rw [happLE k l]; exact hc k l

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
