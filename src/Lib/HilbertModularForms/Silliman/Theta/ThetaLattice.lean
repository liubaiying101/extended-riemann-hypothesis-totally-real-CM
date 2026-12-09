module

public import Lib.HilbertModularForms.Silliman.Theta.ThetaRealMixed
public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Global `E_8` ideal lattice `latE8 I`, covolume, and dual lattice

Constructs the product lattice `latI I = sigma8 (I^8)` and its `A_E8`-image `latE8 I` in
`E8Real F`, proves `ZLattice.covolume (latE8 I) = (ZLattice.covolume (idealLattice F I)) ^ 8`, and
characterizes `ZLattice.dual (latE8 I)` via `G_E8⁻¹` and the trace dual `I^∨`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding
open scoped Classical Matrix nonZeroDivisors NumberField RealInnerProductSpace

namespace Lib.HilbertModularForms.Silliman.Theta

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

/-- Product basis of `E8Real F` indexed by `Fin 8 × ChooseBasisIndex ℤ I`. -/
def basis8I (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Basis (Fin 8 × Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) ℝ (E8Real F) :=
  let e1 : (Fin 8 → EuclideanSpace ℝ (InfinitePlace F)) ≃ₗ[ℝ] E8Real F :=
    { toFun := fun f ↦ WithLp.toLp 2 fun p ↦ f p.2 p.1
      invFun := fun u k ↦ WithLp.toLp 2 fun w ↦ u (w, k)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl
      left_inv := fun _ ↦ by ext k w; rfl
      right_inv := fun _ ↦ by ext p; rfl }
  ((Pi.basis fun _ : Fin 8 ↦ realIdealBasis I).reindex (Equiv.sigmaEquivProd _ _)).map e1

theorem basis8I_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (k : Fin 8) (j : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    basis8I I (k, j) =
      sigma8 (Function.update 0 k (basisOfFractionalIdeal F I j)) := by
  ext p
  simp only [basis8I, Basis.map_apply, Basis.coe_reindex, Function.comp_apply,
    Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, LinearEquiv.coe_mk]
  change (Pi.single (M := fun _ : Fin 8 ↦ EuclideanSpace ℝ (InfinitePlace F))
    k (realIdealBasis I j) p.2) p.1 = _
  rw [Pi.single_apply, realIdealBasis_apply]
  by_cases hpk : p.2 = k
  · subst hpk; simp [sigma8_apply]
  · simp [sigma8_apply, hpk]

/-- The `ℤ`-lattice `sigma8 (I^8)` in `E8Real F`. -/
def latI (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ (E8Real F) :=
  Submodule.span ℤ (Set.range (basis8I I))

instance (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : DiscreteTopology (latI I) := by
  unfold latI; infer_instance

instance (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : IsZLattice ℝ (latI I) := by
  unfold latI; infer_instance

theorem mem_latI_iff (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : E8Real F) :
    u ∈ latI I ↔ ∃ x : Fin 8 → F, (∀ i, x i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧ sigma8 x = u := by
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
    · rw [Finsupp.sum_fintype c (fun i a ↦ a • basis8I I i) (fun _ ↦ zero_smul ℤ _)]
      ext p
      rw [sigma8_apply, Fintype.sum_prod_type]
      simp_rw [piLp_sum_apply, PiLp.smul_apply, zsmul_eq_mul]
      dsimp only [ι]
      simp_rw [basis8I_apply, sigma8_apply]
      rw [Finset.sum_eq_single p.2
        (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [map_sum, map_mul, map_intCast, Function.update_self]
  · rintro ⟨x, hx, rfl⟩
    have hx_coeff (i : Fin 8) :
        ∃ c : ι → ℤ, ∑ j : ι, (c j : ℤ) • basisOfFractionalIdeal F I j = x i := by
      have := (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr (hx i)
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at this
      obtain ⟨c, hc⟩ := this
      refine ⟨fun j ↦ c j, ?_⟩
      rw [← hc]
      exact (Finsupp.sum_fintype c (fun j a ↦ a • basisOfFractionalIdeal F I j)
        (fun _ ↦ zero_smul ℤ _)).symm
    choose c hc using hx_coeff
    have heq : sigma8 x = ∑ p : Fin 8 × ι, (c p.1 p.2 : ℤ) • basis8I I p := by
      ext q
      rw [Fintype.sum_prod_type, piLp_sum_apply]
      simp_rw [piLp_sum_apply, PiLp.smul_apply, zsmul_eq_mul]
      dsimp only [ι]
      simp_rw [basis8I_apply, sigma8_apply]
      rw [Finset.sum_eq_single q.2
        (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [← hc q.2, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Function.update_self, zsmul_eq_mul, map_mul, map_intCast]
    rw [heq, latI]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The `E_8`-transformed full lattice `AE8_CLE (latI I)` in `E8Real F`. -/
def latE8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ (E8Real F) :=
  ZLattice.comap ℝ (latI I) AE8_CLE.symm.toLinearMap

instance (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : DiscreteTopology (latE8 I) := by
  unfold latE8; infer_instance

instance (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : IsZLattice ℝ (latE8 I) := by
  unfold latE8; infer_instance

theorem mem_latE8_iff (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : E8Real F) :
    u ∈ latE8 I ↔ ∃ x : Fin 8 → F, (∀ i, x i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧ toE8 x = u := by
  rw [latE8, ZLattice.mem_comap]
  change AE8_CLE.symm u ∈ latI I ↔ _
  rw [mem_latI_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [toE8, h, AE8_CLE.apply_symm_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp [toE8]⟩

/-! ### Covolume and dual of `latE8` -/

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

theorem covolume_latE8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ZLattice.covolume (latE8 I) = (ZLattice.covolume (E := mixedSpace F) (idealLattice F I)) ^ 8 := by
  have hdet_symm : ((AE8_CLE (F := F)).symm : E8Real F →L[ℝ] E8Real F).toLinearMap.det = 1 := by
    have hcomp : ((AE8_CLE (F := F)).symm : E8Real F →L[ℝ] E8Real F).toLinearMap.comp
        (AE8_CLE (F := F)).toLinearMap = LinearMap.id := by
      ext u; simp
    have hmul : (((AE8_CLE (F := F)).symm : E8Real F →L[ℝ] E8Real F).toLinearMap.comp
        (AE8_CLE (F := F)).toLinearMap).det = 1 := by rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, AE8_CLE_det, mul_one] at hmul
    exact hmul
  rw [latE8, ZLattice.covolume_comap_continuousLinearEquiv (latI I) (AE8_CLE (F := F)).symm
    MeasureTheory.volume,
    show |(LinearMap.det ((AE8_CLE (F := F)).symm : E8Real F →ₗ[ℝ] E8Real F))| = 1 from by
      simpa using congrArg abs hdet_symm,
    inv_one, one_mul]
  have hlatI : ZLattice.covolume (latI I) =
      (ZLattice.covolume (E := mixedSpace F) (idealLattice F I)) ^ 8 := by
    rw [← covolume_realIdeal I]
    apply (pow_left_inj₀ (ZLattice.covolume_nonneg _ _)
      (pow_nonneg (ZLattice.covolume_nonneg _ _) 8) two_ne_zero).mp
    rw [latI, ZLattice.covolume_span_sq_eq_det_gram, ← pow_mul, mul_comm 8 2, pow_mul,
      ZLattice.covolume_span_sq_eq_det_gram]
    let M0 : Matrix _ _ ℝ := Matrix.blockDiagonal (fun _ : Fin 8 ↦ Matrix.gram ℝ (realIdealBasis I))
    have hgram : Matrix.gram ℝ (basis8I I) = M0.submatrix Prod.swap Prod.swap := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      simp only [Matrix.gram_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
        Matrix.blockDiagonal_apply, M0]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PiLp.inner_apply, Fintype.sum_prod_type,
          Finset.sum_comm]
        simp_rw [basis8I_apply, sigma8_apply, realIdealBasis_apply]
        rw [Finset.sum_eq_single k₁
          (fun k _ hkk ↦ Finset.sum_eq_zero fun w _ ↦ by
            simp [Function.update, hkk])
          (fun h ↦ absurd (Finset.mem_univ _) h), PiLp.inner_apply]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [RCLike.inner_apply, Function.update]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, PiLp.inner_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [basis8I_apply, sigma8_apply, Function.update, RCLike.inner_apply, conj_trivial]
        by_cases h1 : i = k₁
        · subst h1; simp [hk]
        · simp [h1]
    rw [hgram]
    change (M0.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)).det = _
    rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  exact hlatI

theorem mem_dual_latE8_iff (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (y : E8Real F) :
    y ∈ ZLattice.dual (latE8 I) ↔
      ∃ u : Fin 8 → F, (∀ i, u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) ∧
        toE8 ((G_E8_GL⁻¹).map (Int.castRingHom F) *ᵥ u) = y := by
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let GinvF : Matrix (Fin 8) (Fin 8) F :=
    ((G_E8_GL⁻¹ : GL (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom F)
  have hGinvF : ((G_E8_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin 8) (Fin 8) F) = GinvF := rfl
  have hmul_G : G_E8.map (Int.castRingHom F) * GinvF = 1 := by
    change (G_E8_GL : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom F) *
        ((G_E8_GL⁻¹ : GL (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom F) = 1
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _)
  constructor
  · intro hy
    let b := basisOfFractionalIdeal F I
    have hb_mem (j : ι) : b j ∈ (I : FractionalIdeal (𝓞 F)⁰ F) :=
      (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩)
    have hlat (i : Fin 8) (j : ι) : toE8 (Function.update 0 i (b j)) ∈ latE8 I :=
      (mem_latE8_iff I _).mpr ⟨_, fun k ↦ by
        by_cases hk : k = i
        · subst hk; simpa using hb_mem j
        · simp only [Function.update_apply, hk, ↓reduceIte]
          exact (I : FractionalIdeal (𝓞 F)⁰ F).zero_mem, rfl⟩
    choose n hn using fun (i : Fin 8) (j : ι) ↦ (ZLattice.mem_dual.mp hy) _ (hlat i j)
    let uF (i : Fin 8) : F :=
      ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm
        (b.constr ℚ fun j ↦ (n i j : ℚ))
    have huF_mem (i : Fin 8) :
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
    have hspan_top : Submodule.span ℝ (Set.range fun p : Fin 8 × ι ↦
        AE8_CLE (basis8I I p)) = ⊤ := by
      have h1 : (Submodule.span ℝ (Set.range (basis8I I))).map AE8_CLE.toLinearMap = ⊤ := by
        rw [(basis8I I).span_eq, Submodule.map_top, LinearEquiv.range]
      rw [Submodule.map_span, ← Set.range_comp] at h1
      exact h1
    refine ext_inner_left ℝ fun v ↦ ?_
    have hv : v ∈ Submodule.span ℝ (Set.range fun p : Fin 8 × ι ↦ AE8_CLE (basis8I I p)) := by
      rw [hspan_top]; trivial
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨k, j⟩, rfl⟩ := hm
      dsimp only
      have hbas : AE8_CLE (basis8I I (k, j)) = toE8 (Function.update 0 k (b j)) := by
        rw [basis8I_apply]; rfl
      have hnkj : ⟪toE8 (Function.update 0 k (b j)), y⟫ = (n k j : ℝ) :=
        (real_inner_comm _ _).trans (hn k j)
      rw [hbas, hGinvF, inner_toE8, hnkj]
      have hB : B_E8 (Function.update 0 k (b j)) (GinvF *ᵥ uF) = b j * uF k := by
        have hv1 : G_E8.map (Int.castRingHom F) *ᵥ (GinvF *ᵥ uF) = uF := by
          rw [Matrix.mulVec_mulVec, hmul_G, Matrix.one_mulVec]
        simp only [B_E8]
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
    rw [mem_latE8_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [real_inner_comm, inner_toE8, hGinvF]
    have hB : B_E8 x (GinvF *ᵥ u) = ∑ i : Fin 8, x i * u i := by
      have hv1 : G_E8.map (Int.castRingHom F) *ᵥ (GinvF *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hmul_G, Matrix.one_mulVec]
      simp only [B_E8]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiu := congrFun hv1 i
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
        Int.coe_castRingHom] at hiu
      rw [← hiu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]; ring
    rw [hB, map_sum]
    have hterm (i : Fin 8) : ∃ m : ℤ, (Algebra.trace ℚ F (x i * u i) : ℝ) = m := by
      obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (Units.ne_zero I)).mp (hu i) (x i) (hx i)
      refine ⟨m, ?_⟩
      rw [Algebra.traceForm_apply, mul_comm] at hm
      exact_mod_cast hm.symm
    choose m hm using hterm
    refine ⟨∑ i : Fin 8, m i, ?_⟩
    simp_rw [Rat.cast_sum, hm, Int.cast_sum]

end Lib.HilbertModularForms.Silliman.Theta
