module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaRealMixed
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Global ideal lattice `latD D I`, covolume, and dual lattice

Constructs the product lattice `latI m I = sigmaLat (I^{m+m})` and its `D.A`-image `latD D I` in
`LatReal F m`, proves `ZLattice.covolume (latD D I) = (ZLattice.covolume (idealLattice F I)) ^ (m + m)`,
and characterizes `ZLattice.dual (latD D I)` via `D.G_GL⁻¹` and the trace dual `I^∨`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding
open scoped Classical Matrix nonZeroDivisors NumberField RealInnerProductSpace

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Basis of `EuclideanSpace ℝ (InfinitePlace F)` induced by `fractionalIdealLatticeBasis F I`. -/
def realIdealBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Basis (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) ℝ
      (EuclideanSpace ℝ (InfinitePlace F)) :=
  (fractionalIdealLatticeBasis F I).map realMixedEquiv.symm.toLinearEquiv

theorem realIdealBasis_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (j : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    realIdealBasis I j =
      WithLp.toLp 2 (fun w : InfinitePlace F ↦ realEmb w (basisOfFractionalIdeal F I j)) := by
  apply realMixedEquiv.injective
  rw [realMixedEquiv_sigma, realIdealBasis, Basis.map_apply]
  change realMixedEquiv (realMixedEquiv.symm (fractionalIdealLatticeBasis F I j)) = _
  rw [realMixedEquiv.apply_symm_apply, fractionalIdealLatticeBasis_apply]

/-- Product basis of `LatReal F m` indexed by `Fin (m + m) × ChooseBasisIndex ℤ I`. -/
def basisLatI (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Basis (Fin (m + m) × Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) ℝ (LatReal F m) :=
  let e1 : (Fin (m + m) → EuclideanSpace ℝ (InfinitePlace F)) ≃ₗ[ℝ] LatReal F m :=
    { toFun := fun f ↦ WithLp.toLp 2 fun q ↦ f q.2 q.1
      invFun := fun u k ↦ WithLp.toLp 2 fun w ↦ u (w, k)
      map_add' := fun _ _ ↦ by ext q; rfl
      map_smul' := fun _ _ ↦ by ext q; rfl
      left_inv := fun _ ↦ by ext k w; rfl
      right_inv := fun _ ↦ by ext q; rfl }
  ((Pi.basis fun _ : Fin (m + m) ↦ realIdealBasis I).reindex (Equiv.sigmaEquivProd _ _)).map e1

theorem basisLatI_apply (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (k : Fin (m + m)) (j : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    basisLatI m I (k, j) =
      sigmaLat (Function.update 0 k (basisOfFractionalIdeal F I j)) := by
  ext q
  simp only [basisLatI, Basis.map_apply, Basis.coe_reindex, Function.comp_apply,
    Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, LinearEquiv.coe_mk]
  change (Pi.single (M := fun _ : Fin (m + m) ↦ EuclideanSpace ℝ (InfinitePlace F))
    k (realIdealBasis I j) q.2) q.1 = _
  rw [Pi.single_apply, realIdealBasis_apply]
  by_cases hqk : q.2 = k
  · subst hqk; simp [sigmaLat_apply]
  · simp [sigmaLat_apply, hqk]

/-- The `ℤ`-lattice `sigmaLat (I^{m+m})` in `LatReal F m`. -/
def latI (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ (LatReal F m) :=
  Submodule.span ℤ (Set.range (basisLatI m I))

instance (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : DiscreteTopology (latI m I) := by
  unfold latI; infer_instance

instance (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : IsZLattice ℝ (latI m I) := by
  unfold latI; infer_instance

theorem mem_latI_iff (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : LatReal F m) :
    u ∈ latI m I ↔
      ∃ x : Fin (m + m) → F, (∀ i, x i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧ sigmaLat x = u := by
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  constructor
  · intro hu
    rw [latI, Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, rfl⟩ := hu
    refine ⟨fun i ↦ ∑ j : ι, (c (i, j) : ℤ) • basisOfFractionalIdeal F I j, fun i ↦ ?_, ?_⟩
    · exact Submodule.sum_mem _ fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul F]
        exact (I : Submodule (𝓞 F) F).smul_mem (c (i, j) : 𝓞 F)
          ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩))
    · rw [Finsupp.sum_fintype c (fun i a ↦ a • basisLatI m I i) (fun _ ↦ zero_smul ℤ _)]
      ext q
      rw [sigmaLat_apply, Fintype.sum_prod_type]
      simp_rw [piLp_sum_apply, PiLp.smul_apply, zsmul_eq_mul]
      dsimp only [ι]
      simp_rw [basisLatI_apply, sigmaLat_apply]
      rw [Finset.sum_eq_single q.2
        (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [map_sum, map_mul, map_intCast, Function.update_self]
  · rintro ⟨x, hx, rfl⟩
    have hx_coeff (i : Fin (m + m)) :
        ∃ c : ι → ℤ, ∑ j : ι, (c j : ℤ) • basisOfFractionalIdeal F I j = x i := by
      have := (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr (hx i)
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at this
      obtain ⟨c, hc⟩ := this
      refine ⟨fun j ↦ c j, ?_⟩
      rw [← hc]
      exact (Finsupp.sum_fintype c (fun j a ↦ a • basisOfFractionalIdeal F I j)
        (fun _ ↦ zero_smul ℤ _)).symm
    choose c hc using hx_coeff
    have heq : sigmaLat x = ∑ p : Fin (m + m) × ι, (c p.1 p.2 : ℤ) • basisLatI m I p := by
      ext q
      rw [Fintype.sum_prod_type, piLp_sum_apply]
      simp_rw [piLp_sum_apply, PiLp.smul_apply, zsmul_eq_mul]
      dsimp only [ι]
      simp_rw [basisLatI_apply, sigmaLat_apply]
      rw [Finset.sum_eq_single q.2
        (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [← hc q.2, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Function.update_self, zsmul_eq_mul, map_mul, map_intCast]
    rw [heq, latI]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The `D.A`-transformed full lattice `A_CLE D (latI m I)` in `LatReal F m`. -/
def latD {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule ℤ (LatReal F m) :=
  ZLattice.comap ℝ (latI m I) (A_CLE D).symm.toLinearMap

instance {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    DiscreteTopology (latD D I) := by
  unfold latD; infer_instance

instance {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsZLattice ℝ (latD D I) := by
  unfold latD; infer_instance

theorem mem_latD_iff {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (u : LatReal F m) :
    u ∈ latD D I ↔
      ∃ x : Fin (m + m) → F, (∀ i, x i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧ toLat D x = u := by
  rw [latD, ZLattice.mem_comap]
  change (A_CLE D).symm u ∈ latI m I ↔ _
  rw [mem_latI_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [toLat, h, (A_CLE D).apply_symm_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp [toLat]⟩

/-! ### Covolume and dual of `latD` -/

theorem covolume_realIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (realIdealBasis I))) =
      ZLattice.covolume (E := mixedSpace F) (idealLattice F I) := by
  have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range (realIdealBasis I))) ^ 2 =
      ZLattice.covolume (E := mixedSpace F) (idealLattice F I) ^ 2 := by
    let e := (euclidean.toMixed F).symm
    let bM := (fractionalIdealLatticeBasis F I).map e.toLinearEquiv
    have hspanM : Submodule.span ℤ (Set.range bM) =
        ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap := by
      ext y
      simp only [ZLattice.mem_comap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        ← span_idealLatticeBasis, bM, Basis.coe_map]
      constructor
      · intro hy
        have hy' := Submodule.apply_mem_span_image_of_mem_span
          ((euclidean.toMixed F).toLinearMap.restrictScalars ℤ) hy
        simpa [Set.range_comp, e] using hy'
      · intro hy
        have hy' := Submodule.apply_mem_span_image_of_mem_span
          (e.toLinearMap.restrictScalars ℤ) hy
        simpa [Set.range_comp, e] using hy'
    have hcovM : ZLattice.covolume (Submodule.span ℤ (Set.range bM)) =
        ZLattice.covolume (E := mixedSpace F) (idealLattice F I) := by
      rw [hspanM, ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed F)]
    rw [ZLattice.covolume_span_sq_eq_det_gram, ← hcovM, ZLattice.covolume_span_sq_eq_det_gram]
    congr 1
    ext i j
    simp only [Matrix.gram_apply, realIdealBasis, Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, bM]
    rw [← realMixedEquiv_inner, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    nth_rw 1 [← (euclidean.toMixed F).apply_symm_apply ((fractionalIdealLatticeBasis F I) i),
      ← (euclidean.toMixed F).apply_symm_apply ((fractionalIdealLatticeBasis F I) j)]
    exact mixedInner_toMixed F _ _
  exact (pow_left_inj₀ (ZLattice.covolume_nonneg _ _) (ZLattice.covolume_nonneg _ _)
    two_ne_zero).mp hsq

theorem covolume_latD {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ZLattice.covolume (latD D I) =
      (ZLattice.covolume (E := mixedSpace F) (idealLattice F I)) ^ (m + m) := by
  have hdet_symm : ((A_CLE D).symm : LatReal F m →L[ℝ] LatReal F m).toLinearMap.det = 1 := by
    have hcomp : ((A_CLE D).symm : LatReal F m →L[ℝ] LatReal F m).toLinearMap.comp
        (A_CLE D).toLinearMap = LinearMap.id := by
      ext u; simp
    have hmul : (((A_CLE D).symm : LatReal F m →L[ℝ] LatReal F m).toLinearMap.comp
        (A_CLE D).toLinearMap).det = 1 := by rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, A_CLE_det, mul_one] at hmul
    exact hmul
  rw [latD, ZLattice.covolume_comap_continuousLinearEquiv (latI m I) (A_CLE D).symm
    MeasureTheory.volume,
    show |(LinearMap.det ((A_CLE D).symm : LatReal F m →ₗ[ℝ] LatReal F m))| = 1 from by
      simpa using congrArg abs hdet_symm,
    inv_one, one_mul]
  rw [← covolume_realIdeal I]
  apply (pow_left_inj₀ (ZLattice.covolume_nonneg _ _)
    (pow_nonneg (ZLattice.covolume_nonneg _ _) (m + m)) two_ne_zero).mp
  rw [latI, ZLattice.covolume_span_sq_eq_det_gram, ← pow_mul, mul_comm (m + m) 2, pow_mul,
    ZLattice.covolume_span_sq_eq_det_gram]
  let M0 : Matrix _ _ ℝ :=
    Matrix.blockDiagonal (fun _ : Fin (m + m) ↦ Matrix.gram ℝ (realIdealBasis I))
  have hgram : Matrix.gram ℝ (basisLatI m I) = M0.submatrix Prod.swap Prod.swap := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    simp only [Matrix.gram_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply, M0]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PiLp.inner_apply, Fintype.sum_prod_type,
        Finset.sum_comm]
      simp_rw [basisLatI_apply, sigmaLat_apply, realIdealBasis_apply]
      rw [Finset.sum_eq_single k₁
        (fun k _ hkk ↦ Finset.sum_eq_zero fun w _ ↦ by
          simp [Function.update, hkk])
        (fun h ↦ absurd (Finset.mem_univ _) h), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [RCLike.inner_apply, Function.update]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [basisLatI_apply, sigmaLat_apply, Function.update, RCLike.inner_apply, conj_trivial]
      by_cases h1 : i = k₁
      · subst h1; simp [hk]
      · simp [h1]
  rw [hgram]
  change (M0.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem mem_dual_latD_iff {m p : ℕ} (D : ThetaLatticeData m p F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : LatReal F m) :
    y ∈ ZLattice.dual (latD D I) ↔
      ∃ u : Fin (m + m) → F,
        (∀ i, u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧
        toLat D ((D.G_GL⁻¹).map (Int.castRingHom F) *ᵥ u) = y := by
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let GinvF : Matrix (Fin (m + m)) (Fin (m + m)) F :=
    ((D.G_GL⁻¹ : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ).map (Int.castRingHom F)
  have hGinvF : ((D.G_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin (m + m)) (Fin (m + m)) F) =
      GinvF := rfl
  have hmul_G : D.G.map (Int.castRingHom F) * GinvF = 1 := by
    change (D.G_GL : Matrix (Fin (m + m)) (Fin (m + m)) ℤ).map (Int.castRingHom F) *
        ((D.G_GL⁻¹ : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ).map
          (Int.castRingHom F) = 1
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _)
  constructor
  · intro hy
    let b := basisOfFractionalIdeal F I
    have hb_mem (j : ι) : b j ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
      (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩)
    have hlat (i : Fin (m + m)) (j : ι) : toLat D (Function.update 0 i (b j)) ∈ latD D I :=
      (mem_latD_iff D I _).mpr ⟨_, fun k ↦ by
        by_cases hk : k = i
        · subst hk; simpa using hb_mem j
        · simp only [Function.update_apply, hk, ↓reduceIte]
          exact (I : FractionalIdeal (𝓞 F)⁰ F).zero_mem, rfl⟩
    choose n hn using fun (i : Fin (m + m)) (j : ι) ↦ (ZLattice.mem_dual.mp hy) _ (hlat i j)
    let uF (i : Fin (m + m)) : F :=
      ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm
        (b.constr ℚ fun j ↦ (n i j : ℚ))
    have huF_mem (i : Fin (m + m)) :
        uF i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (Units.ne_zero I)]
      intro a ha
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr ha)
      refine ⟨c.sum fun j k ↦ k * n i j, ?_⟩
      have hLHS : Algebra.traceForm ℚ F (uF i) a = ((c.sum fun j k ↦ k * n i j : ℤ) : ℚ) := by
        rw [LinearMap.BilinForm.apply_toDual_symm_apply, ← hc]
        simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Basis.constr_basis, smul_eq_mul]
      exact hLHS.symm
    refine ⟨uF, huF_mem, ?_⟩
    have hspan_top : Submodule.span ℝ (Set.range fun q : Fin (m + m) × ι ↦
        A_CLE D (basisLatI m I q)) = ⊤ := by
      have h1 : (Submodule.span ℝ (Set.range (basisLatI m I))).map (A_CLE D).toLinearMap = ⊤ := by
        rw [(basisLatI m I).span_eq, Submodule.map_top, LinearEquiv.range]
      rw [Submodule.map_span, ← Set.range_comp] at h1
      exact h1
    refine ext_inner_left ℝ fun v ↦ ?_
    have hv : v ∈ Submodule.span ℝ (Set.range fun q : Fin (m + m) × ι ↦
        A_CLE D (basisLatI m I q)) := by
      rw [hspan_top]; trivial
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨k, j⟩, rfl⟩ := hm
      dsimp only
      have hbas : A_CLE D (basisLatI m I (k, j)) = toLat D (Function.update 0 k (b j)) := by
        rw [basisLatI_apply]; rfl
      have hnkj : ⟪toLat D (Function.update 0 k (b j)), y⟫ = (n k j : ℝ) :=
        (real_inner_comm _ _).trans (hn k j)
      rw [hbas, hGinvF, inner_toLat, hnkj]
      have hB : B_mat D.G (Function.update 0 k (b j)) (GinvF *ᵥ uF) = b j * uF k := by
        have hv1 : D.G.map (Int.castRingHom F) *ᵥ (GinvF *ᵥ uF) = uF := by
          rw [Matrix.mulVec_mulVec, hmul_G, Matrix.one_mulVec]
        simp only [B_mat]
        rw [Finset.sum_eq_single k
          (fun i _ hi ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        have hku := congrFun hv1 k
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
          Int.coe_castRingHom] at hku
        rw [← hku, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [Function.update_self, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]; ring
      rw [hB, mul_comm, ← Algebra.traceForm_apply]
      change (Algebra.traceForm ℚ F (uF k) (b j) : ℝ) = (n k j : ℝ)
      rw [LinearMap.BilinForm.apply_toDual_symm_apply, Basis.constr_basis]; simp
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, inner_add_left, h1, h2]
    | smul c _ _ h1 => rw [inner_smul_left, inner_smul_left, h1]
  · rintro ⟨u, hu, rfl⟩
    rw [ZLattice.mem_dual]
    intro v hv
    rw [mem_latD_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [real_inner_comm, inner_toLat, hGinvF]
    have hB : B_mat D.G x (GinvF *ᵥ u) = ∑ i : Fin (m + m), x i * u i := by
      have hv1 : D.G.map (Int.castRingHom F) *ᵥ (GinvF *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hmul_G, Matrix.one_mulVec]
      simp only [B_mat]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiu := congrFun hv1 i
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
        Int.coe_castRingHom] at hiu
      rw [← hiu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]; ring
    rw [hB, map_sum]
    have hterm (i : Fin (m + m)) : ∃ k : ℤ, (Algebra.trace ℚ F (x i * u i) : ℝ) = k := by
      obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (Units.ne_zero I)).mp (hu i) (x i) (hx i)
      refine ⟨k, ?_⟩
      rw [Algebra.traceForm_apply, mul_comm] at hk
      exact_mod_cast hk.symm
    choose k hk using hterm
    refine ⟨∑ i : Fin (m + m), k i, ?_⟩
    simp_rw [Rat.cast_sum, hk, Int.cast_sum]

end Lib.HilbertModularForms.Silliman.ThetaGeneric
