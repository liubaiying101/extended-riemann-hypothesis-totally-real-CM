module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverRing
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.General.Geometry.SmoothnessCriterion
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Blocker B (Part 2a): Smoothness Tangent Bound & Lie-Determinant Identity

Provides the two geometric lemmas needed by `CarayolLevelCoverSmooth`:
1. `finrank_le_one_of_smoothOfRelativeDimension_one`: any smooth relative-dimension-1 scheme
   satisfies the `Module.finrank k T ≤ 1` Zariski tangent bound at every `k`-point.
2. `carayol_lieChart_det_eq_carayolLieDet`: on a reduced Carayol base with dense complex
   points, the Lie-action matrix determinant `(mE_M a).det` equals `ρ_M (carayolLieDet a)`
   in the stalk ring `B_M` (using `New.stalk_eq_zero_of_forall_factor`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SmoothTangentBound

/-- Any `SmoothOfRelativeDimension 1` morphism `M → Spec R` satisfies the `Module.finrank k T ≤ 1`
tangent bound at every `k`-point. -/
theorem finrank_le_one_of_smoothOfRelativeDimension_one {R : CommRingCat}
    {M : Over (Spec R)} [SmoothOfRelativeDimension 1 M.hom]
    {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ M.left)
    (T : ModuleCat k)
    (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ M.left)
    (hred : New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t)
    (hover : τ ≫ M.hom =
      New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ M.hom)
    (hinj : ∀ l : T,
      New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
        New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t → l = 0) :
    Module.finrank k T ≤ 1 := by
  let x : M.left := t (closedPoint (CommRingCat.of k))
  obtain ⟨⟨V, (hV : IsAffineOpen V)⟩, hxV, h_smooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top M.hom 1 x
  let B : CommRingCat := Γ(M.left, V)
  let σ : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ M.hom.appLE ⊤ V le_top
  let _ : Algebra R B := σ.hom.toAlgebra
  have hσ_smooth : σ.hom.IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right _
      (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv h_smooth
  obtain ⟨g, hg_et⟩ : ∃ g : MvPolynomial (Fin 1) R →ₐ[R] B, g.Etale :=
    hσ_smooth.toAlgebra.exists_etale_mvPolynomial
  have h_struct : hV.fromSpec ≫ M.hom = Spec.map σ := hV.fromSpec_comp_eq_SpecMap M.hom
  have ht_in : New.LandsIn t hV.fromSpec.opensRange := by
    rw [hV.opensRange_fromSpec, New.landsIn_iff_mem]; exact hxV
  have hτ_cl : τ (closedPoint (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T)))) = x := by
    have h1 : New.Variety.sqZeroReduction k (Module.Dual k T) (closedPoint (CommRingCat.of k)) =
        closedPoint (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) := PrimeSpectrum.ext <| by
      change Ideal.comap (TrivSqZeroExt.fstHom k k (Module.Dual k T)).toRingHom (maximalIdeal k) =
        maximalIdeal (TrivSqZeroExt k (Module.Dual k T))
      ext a
      rw [Ideal.mem_comap, maximalIdeal_eq_bot, Ideal.mem_bot, mem_maximalIdeal, mem_nonunits_iff,
        TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not]; rfl
    rw [← h1]
    exact congrArg (fun f : Spec (CommRingCat.of k) ⟶ M.left ↦ f (closedPoint (CommRingCat.of k))) hred
  have hτ_in : New.LandsIn τ hV.fromSpec.opensRange := by
    rw [hV.opensRange_fromSpec, New.landsIn_iff_mem]; exact hτ_cl.symm ▸ hxV
  obtain ⟨α_t, hα_t⟩ := New.landsIn_opensRange.1 ht_in
  obtain ⟨α_τ, hα_τ⟩ := New.landsIn_opensRange.1 hτ_in
  have hfst : α_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Module.Dual k T)).toRingHom = α_t := by
    apply Spec.map_injective
    apply (cancel_mono hV.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, hα_τ, hα_t]; exact hred
  have hbase : σ ≫ α_τ =
      (σ ≫ α_t) ≫ CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) := by
    apply Spec.map_injective
    simp only [Spec.map_comp, ← h_struct, ← Category.assoc, hα_τ, hα_t]
    simpa [New.specMap, Category.assoc] using hover
  let ev0 : T →ₗ[k] k := (α_τ.hom (g (MvPolynomial.X 0))).snd
  have hev0_inj : Function.Injective ev0 := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    apply hinj l
    let ψ_l : CommRingCat.of (TrivSqZeroExt k (Module.Dual k T)) ⟶
        CommRingCat.of (TrivSqZeroExt k k) :=
      CommRingCat.ofHom (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom
    let θ : B →+* TrivSqZeroExt k k := (α_τ ≫ ψ_l).hom
    let _ : Algebra (MvPolynomial (Fin 1) R) B := g.toRingHom.toAlgebra
    have _ : Algebra.FormallyUnramified (MvPolynomial (Fin 1) R) B := by
      have : Algebra.Etale (MvPolynomial (Fin 1) R) B := hg_et
      infer_instance
    have hθ_snd : ∀ p : MvPolynomial (Fin 1) R, (θ (algebraMap (MvPolynomial (Fin 1) R) B p)).snd = 0 := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        change (ψ_l.hom (α_τ.hom (g (algebraMap R (MvPolynomial (Fin 1) R) r)))).snd = 0
        rw [g.commutes]
        have hr : α_τ.hom (σ.hom r) = TrivSqZeroExt.inl (α_t.hom (σ.hom r)) := by
          have := congrArg (fun f : R ⟶ _ ↦ f.hom r) hbase
          simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
        change (ψ_l.hom (α_τ.hom (σ.hom r))).snd = 0
        rw [hr]; simp [ψ_l]
      | add p q hp hq =>
        rw [map_add, map_add, TrivSqZeroExt.snd_add, hp, hq, add_zero]
      | mul_X p i hp =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hX : (θ (algebraMap (MvPolynomial (Fin 1) R) B (MvPolynomial.X 0))).snd = 0 := by
          change (ψ_l.hom (α_τ.hom (g (MvPolynomial.X 0)))).snd = 0
          simpa [ψ_l, ev0] using hl
        rw [map_mul, map_mul, TrivSqZeroExt.snd_mul, hp, hX]
        simp
    have hθ_eq := New.Variety.eq_inl_comp_fst_of_formallyUnramified θ hθ_snd
    have hring : α_τ ≫ ψ_l = α_t ≫ CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) := by
      apply CommRingCat.hom_ext
      refine hθ_eq.trans (RingHom.ext fun b ↦ ?_)
      have hb : (α_τ.hom b).fst = α_t.hom b := congrArg (fun f : B ⟶ _ ↦ f.hom b) hfst
      exact TrivSqZeroExt.ext (by simpa [θ, ψ_l, TrivSqZeroExt.algebraMap_eq_inl] using hb)
        (by simp [TrivSqZeroExt.algebraMap_eq_inl])
    have hspec := congrArg (fun f : B ⟶ _ ↦ Spec.map f ≫ hV.fromSpec) hring
    simpa [New.specMap, Spec.map_comp, Category.assoc, hα_τ, hα_t, ψ_l] using hspec
  have hle := LinearMap.finrank_le_finrank_of_injective hev0_inj
  simpa using hle

end SmoothTangentBound

section LieDetIdentity

/-- Determinant of the complex matrix representing `carayolCMActionFun` at any `z ∈ ℍ` equals
`cmEmbAt F d τ₀ (carayolLieDet a)`. -/
theorem det_carayolCMAction_eq_carayolLieDet {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (τ₀ : InfinitePlace F) (z : UpperHalfPlane)
    (a : 𝓞 (cmCompositum F d))
    (M_C : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) ℂ)
    (D_C : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ))
    (hD_C : ∀ v, D_C (carayolCMActionFun τ₀ (fun _ ↦ -1) d z a v) = M_C *ᵥ D_C v) :
    M_C.det = cmEmbAt F d τ₀ (carayolLieDet (F := F) a : cmCompositum F d) := by
  let L_op : carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F :=
    { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z a
      map_add' := fun u v ↦ by ext τ' p q; simp [carayolCMActionFun_apply_eq, mul_add]
      map_smul' := fun r' u ↦ by ext τ' p q; simp [carayolCMActionFun_apply_eq]; ring_nf }
  have hconj : (D_C : carayolTangentSpace F →ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ)) ∘ₗ
      L_op ∘ₗ (D_C.symm : (Fin (carayolAbelianDim F) → ℂ) →ₗ[ℂ] carayolTangentSpace F) =
      M_C.mulVecLin := LinearMap.ext fun v ↦ funext fun i ↦ by
    obtain ⟨w, rfl⟩ := D_C.surjective v
    simpa [L_op] using congrFun (hD_C w) i
  have hdet_eq : M_C.det = LinearMap.det L_op := by
    rw [← LinearMap.det_toLin', show Matrix.toLin' M_C = M_C.mulVecLin from rfl, ← hconj,
      LinearMap.det_conj]
  let e_idx : carayolTangentSpace F ≃ₗ[ℂ] ((InfinitePlace F × Fin 2 × Fin 2) → ℂ) :=
    { toFun := fun v p ↦ v p.1 p.2.1 p.2.2
      invFun := fun f τ i j ↦ f (τ, i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let w_diag : (InfinitePlace F × Fin 2 × Fin 2) → ℂ := fun p ↦
    if p.1 = τ₀ then (if p.2.2 = 0 then cmEmbAt F d τ₀ (a : cmCompositum F d)
      else star (cmEmbAt F d τ₀ (a : cmCompositum F d)))
    else star (cmEmbAt F d p.1 (a : cmCompositum F d))
  have hdiag : (e_idx : carayolTangentSpace F →ₗ[ℂ] _) ∘ₗ L_op ∘ₗ
      (e_idx.symm : _ →ₗ[ℂ] carayolTangentSpace F) = (Matrix.diagonal w_diag).mulVecLin :=
    LinearMap.ext fun f ↦ funext fun p ↦ by
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z a (e_idx.symm f) p.1 p.2.1 p.2.2 =
        (Matrix.diagonal w_diag *ᵥ f) p
      rw [carayolCMActionFun_apply_eq, Matrix.mulVec_diagonal]; rfl
  have hdet_L : LinearMap.det L_op = ∏ p : InfinitePlace F × Fin 2 × Fin 2, w_diag p := by
    rw [← LinearMap.det_conj L_op e_idx, hdiag,
      show (Matrix.diagonal w_diag).mulVecLin = Matrix.toLin' (Matrix.diagonal w_diag) from rfl,
      LinearMap.det_toLin', Matrix.det_diagonal]
  rw [hdet_eq, hdet_L, cmEmbAt_carayolLieDet τ₀ a]
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  congr 1
  · simp [w_diag, Fintype.prod_prod_type, Fin.prod_univ_two]; ring
  · refine Finset.prod_congr rfl fun τ hτ ↦ ?_
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    simp [w_diag, hne]

/-- On a reduced base scheme `M` over `carayolGoodLocRing` carrying a `CarayolThetaFamily X` and
a dense family of complex points with uniformizations, the Lie-action determinant `(mE_M a).det`
in any stalk `B_M` equals `ρ_M (carayolLieDet a)`. -/
theorem carayol_lieChart_det_eq_carayolLieDet {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    [AlgebraicGeometry.IsReduced M.left]
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {ι : Type} [Finite ι] {η_i : ι → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_dense : New.IsDenseFamily η_i)
    (hη_over_i : ∀ i, η_i i ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (z_i : ι → UpperHalfPlane)
    {L_i : ι → Submodule ℤ (carayolTangentSpace F)} [∀ i, New.IsFullRankLattice (L_i i)]
    (e_i : ∀ i, carayolTangentSpace F →+ (Over.mk (η_i i) ⟶ X.total))
    (he_ker_i : ∀ i u, e_i i u = 0 ↔ u ∈ L_i i)
    (he_smul_i : ∀ i c u, c • e_i i u = e_i i (carayolCMActionFun τ₀ (fun _ ↦ -1) d (z_i i) c u))
    (he_hol_i : ∀ i, New.HolomorphicAt (fun w ↦ (e_i i w).left) 0)
    (x₀_pt : M.left) {V_M : X.total.left.Opens}
    {z_M : Fin (carayolAbelianDim F) → Γ(X.total.left, V_M)}
    {mE_M : 𝓞 (cmCompositum F d) →
      Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) (M.left.presheaf.stalk x₀_pt)}
    (hmE_lie : ∀ {C : CommRingCat} {t : Spec C ⟶ M.left} {φ : M.left.presheaf.stalk x₀_pt ⟶ C},
      Spec.map φ ≫ M.left.fromSpecStalk x₀_pt = t →
      New.IsLieChart X.total t V_M z_M fun a ↦ (mE_M a).map φ)
    (a : 𝓞 (cmCompositum F d)) :
    let ρ_M : 𝓞 (cmCompositum F d) →+* M.left.presheaf.stalk x₀_pt :=
      (Spec.preimage (M.left.fromSpecStalk x₀_pt ≫ M.hom)).hom.comp
        (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))
    (mE_M a).det = ρ_M (carayolLieDet (F := F) a) := by
  intro ρ_M
  let E := cmCompositum F d
  let s_M := M.left.fromSpecStalk x₀_pt
  apply sub_eq_zero.mp
  apply New.stalk_eq_zero_of_forall_factor hη_dense
  intro i ψ hψ
  change ψ.hom ((mE_M a).det - ρ_M (carayolLieDet (F := F) a)) = 0
  rw [map_sub, RingHom.map_det]
  have hρC : ψ.hom (ρ_M (carayolLieDet (F := F) a)) =
      cmEmbAt F d τ₀ (carayolLieDet (F := F) a : E) := by
    have hcomp : ψ.hom.comp ρ_M =
        (Spec.preimage ((Spec.map ψ ≫ s_M) ≫ M.hom)).hom.comp
          (algebraMap (𝓞 E) (carayolGoodLocRing D d S_bad r N_T hw)) := by
      ext c; simp [ρ_M, s_M, Category.assoc]; rfl
    have h1 := RingHom.congr_fun hcomp (carayolLieDet (F := F) a)
    rw [hψ, hη_over_i i] at h1
    exact h1.trans (by simp [Spec.preimage_map]; rfl)
  obtain ⟨u_C, hu_exp, -⟩ := carayol_exists_uniformisation X (η_i i) (e_i i) (he_ker_i i) (he_hol_i i)
  let Fcm_C (c : 𝓞 E) : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
    LinearMap.toContinuousLinearMap
      { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d (z_i i) c
        map_add' := fun u v ↦ by ext τ' p q; simp [carayolCMActionFun_apply_eq, mul_add]
        map_smul' := fun r' u ↦ by ext τ' p q; simp [carayolCMActionFun_apply_eq]; ring_nf }
  have hF_C (c : 𝓞 E) (w : carayolTangentSpace F) : u_C.expMap (Fcm_C c w) = c • u_C.expMap w := by
    let xC_obj : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := η_i i
    let ptEq := xC_obj.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    have h_exp (v : carayolTangentSpace F) : ptEq (u_C.expMap v) = e_i i v := by
      have hv := DFunLike.congr_fun hu_exp v
      change u_C.expMap v = ptEq.symm (e_i i v) at hv
      erw [hv, ptEq.apply_symm_apply]
    apply ptEq.injective
    rw [h_exp (Fcm_C c w), map_smul, h_exp w]
    exact (he_smul_i i c w).symm
  obtain ⟨D_C, hD_C⟩ := carayol_chartLinearEquiv u_C hF_C (hmE_lie hψ)
  change ((mE_M a).map ψ.hom).det - ψ.hom (ρ_M (carayolLieDet (F := F) a)) = 0
  rw [hρC, det_carayolCMAction_eq_carayolLieDet τ₀ (z_i i) a ((mE_M a).map ψ.hom) D_C (hD_C a),
    sub_self]

end LieDetIdentity

end Lib.HilbertGalois.Carayol
