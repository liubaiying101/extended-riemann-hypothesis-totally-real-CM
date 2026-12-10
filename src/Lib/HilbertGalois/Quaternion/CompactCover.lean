module

public import Lib.HilbertGalois.Quaternion.MinkowskiHelpers
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Minkowski coordinate extraction for definite quaternion adelic elements

Constructs the real lattice basis `quatRealBasis F`, radius `quatBoxRadius F`, and proves
`exists_minkowski_coord`: for any `g : D.QuatAdelic`, there exists a nonzero `v : Fin 4 → F`
such that `Φ_d(v) * g ∈ quatBoxSet D d hd` with explicit archimedean coordinate bounds.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def totallyRealMixedEquiv (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    (InfinitePlace F → ℝ) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F where
  toFun f := (fun w ↦ f w.1, 0)
  invFun x w := x.1 ⟨w, IsTotallyReal.isReal w⟩
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun w ↦ ((InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)).elim)
  map_add' _ _ := Prod.ext rfl (funext fun w ↦ ((InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)).elim)
  map_smul' _ _ := Prod.ext rfl (funext fun w ↦ ((InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)).elim)
  continuous_toFun := (continuous_pi fun w ↦ continuous_apply w.1).prodMk continuous_const
  continuous_invFun := continuous_pi fun _ ↦ (continuous_apply _).comp continuous_fst

def quatRealBasis (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    Module.Basis ((_ : Fin 4) × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (Fin 4 → InfinitePlace F → ℝ) :=
  Pi.basis (fun _ : Fin 4 ↦ (NumberField.mixedEmbedding.latticeBasis F).map (totallyRealMixedEquiv F).symm.toLinearEquiv)

def quatBoxRadius (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F] : ℝ :=
  ((MeasureTheory.volume (ZSpan.fundamentalDomain (quatRealBasis F))).toReal + 1) ^
    (1 / (Module.finrank ℝ (Fin 4 → InfinitePlace F → ℝ) : ℝ)) + 1

lemma quatBoxRadius_pos (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    0 < quatBoxRadius F := by
  dsimp [quatBoxRadius]; positivity

open scoped Pointwise in
lemma exists_minkowski_coord (D : QuatAlg F) (d : 𝓞 F) (hd : d ≠ 0) (g : D.QuatAdelic) :
    ∃ v : Fin 4 → F, v ≠ 0 ∧
      quatScaleEquiv D d hd (fun i ↦ algebraMap F (New.𝔸f F) (v i)) * g.val ∈ quatBoxSet D d hd ∧
      ∀ (i : Fin 4) (τ : InfinitePlace F),
        |realEmb τ (v i)| <
          quatBoxRadius F * (finIdeleNorm (D.adelicNrd g)) ^ (1 / (2 * (Fintype.card (InfinitePlace F) : ℝ))) := by
  classical
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  let eR := totallyRealMixedEquiv F
  let bF := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  let b4 := quatRealBasis F
  let E4 := Fin 4 → InfinitePlace F → ℝ
  let Φd := quatScaleEquiv D d hd
  let L_Ô : AddSubgroup (Fin 4 → New.𝔸f F) := (New.intVectors (New.Ô F) (Fin 4)).toAddSubgroup
  have : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E4) := inferInstance
  have : Countable (Submodule.span ℤ (Set.range b4)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b4)); infer_instance
  have hfund := ZSpan.isAddFundamentalDomain' b4 MeasureTheory.volume
  have hfin_vol : MeasureTheory.volume (ZSpan.fundamentalDomain b4) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b4).measure_lt_top
  let R : ℝ := quatBoxRadius F
  have hRpos : 0 < R := quatBoxRadius_pos F
  let n : ℕ := Fintype.card (InfinitePlace F)
  let y_f : ℝ := finIdeleNorm (D.adelicNrd g)
  have hy_pos : 0 < y_f := finIdeleNorm_pos _
  let Tg_lin : (Fin 4 → New.𝔸f F) ≃ₗ[New.𝔸f F] (Fin 4 → New.𝔸f F) :=
    { toFun c := Φd.symm (Φd c * (g⁻¹ : D.QuatAdelic).val)
      invFun c := Φd.symm (Φd c * (g : D.QuatAdelic).val)
      left_inv c := by simp [mul_assoc]
      right_inv c := by simp [mul_assoc]
      map_add' c₁ c₂ := by simp [add_mul]
      map_smul' r c := by rw [map_smul, smul_mul_assoc, map_smul]; simp only [RingHom.id_apply] }
  let M_std : Matrix (Fin 4) (Fin 4) (New.𝔸f F) := fun i j ↦
    (QuaternionAlgebra.equivTuple _ _ _ ((QuaternionAlgebra.equivTuple _ _ _).symm (Pi.single j 1) * (g⁻¹ : D.QuatAdelic).val)) i
  have hM_det : M_std.det = ((D.adelicNrd g⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) ^ 2 := by
    rw [Matrix.det_succ_row_zero (n := 3)]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
    simp [M_std, QuaternionAlgebra.equivTuple, QuatAlg.adelicNrd, quatNrd, Pi.single_apply]; ring
  let D_mat : Matrix (Fin 4) (Fin 4) (New.𝔸f F) := Matrix.diagonal ![1, (d : New.𝔸f F), (d : New.𝔸f F), (d : New.𝔸f F) ^ 2]
  let D_inv : Matrix (Fin 4) (Fin 4) (New.𝔸f F) := Matrix.diagonal ![1, algebraMap F (New.𝔸f F) (d : F)⁻¹,
    algebraMap F (New.𝔸f F) (d : F)⁻¹, algebraMap F (New.𝔸f F) ((d : F) ^ 2)⁻¹]
  have h1 : algebraMap F (New.𝔸f F) (d : F)⁻¹ * (d : New.𝔸f F) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hdF, map_one]
  have h2 : algebraMap F (New.𝔸f F) ((d : F) ^ 2)⁻¹ * (d : New.𝔸f F) ^ 2 = 1 := by
    rw [← map_pow (algebraMap F (New.𝔸f F)), ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hdF), map_one]
  have hD_inv : D_inv * D_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D_inv, D_mat, h1, h2]
  let Tg_mat : Matrix (Fin 4) (Fin 4) (New.𝔸f F) := fun i j ↦ Tg_lin (Pi.single j 1) i
  let Tg_inv : Matrix (Fin 4) (Fin 4) (New.𝔸f F) := fun i j ↦ Tg_lin.symm (Pi.single j 1) i
  have hmulVec (L : (Fin 4 → New.𝔸f F) ≃ₗ[New.𝔸f F] (Fin 4 → New.𝔸f F)) (v : Fin 4 → New.𝔸f F) :
      Matrix.mulVec (fun i j ↦ L (Pi.single j 1) i) v = L v := by
    have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : New.𝔸f F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hTg_mul1 : Tg_mat * Tg_inv = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hcol : (Tg_mat * Tg_inv).mulVec (Pi.single j 1) = Pi.single j 1 := by
      calc (Tg_mat * Tg_inv).mulVec (Pi.single j 1)
          = Tg_mat.mulVec (Tg_inv.mulVec (Pi.single j 1)) := (Matrix.mulVec_mulVec (Pi.single j 1) Tg_mat Tg_inv).symm
        _ = Pi.single j 1 := by dsimp only [Tg_mat, Tg_inv]; rw [hmulVec Tg_lin.symm, hmulVec Tg_lin]; simp
    have hcol_i := congrFun hcol i; rw [Matrix.mulVec_single_one] at hcol_i
    exact hcol_i.trans (by simp [Matrix.one_apply, Pi.single_apply])
  have hTg_mul2 : Tg_inv * Tg_mat = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hcol : (Tg_inv * Tg_mat).mulVec (Pi.single j 1) = Pi.single j 1 := by
      calc (Tg_inv * Tg_mat).mulVec (Pi.single j 1)
          = Tg_inv.mulVec (Tg_mat.mulVec (Pi.single j 1)) := (Matrix.mulVec_mulVec (Pi.single j 1) Tg_inv Tg_mat).symm
        _ = Pi.single j 1 := by dsimp only [Tg_mat, Tg_inv]; rw [hmulVec Tg_lin, hmulVec Tg_lin.symm]; simp
    have hcol_i := congrFun hcol i; rw [Matrix.mulVec_single_one] at hcol_i
    exact hcol_i.trans (by simp [Matrix.one_apply, Pi.single_apply])
  let Tg : GL (Fin 4) (New.𝔸f F) := ⟨Tg_mat, Tg_inv, hTg_mul1, hTg_mul2⟩
  have hTg_eq : Tg.val = D_inv * M_std * D_mat := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Tg, Tg_mat, Tg_lin, Φd, quatScaleEquiv, D_inv, D_mat, M_std,
      QuaternionAlgebra.equivTuple] <;> ring
  have hTg_det : Tg.val.det = ((D.adelicNrd g⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) ^ 2 := by
    rw [hTg_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hD_inv, Matrix.det_one, one_mul, hM_det]
  have hTg_smul (v : Fin 4 → New.𝔸f F) : Tg.val.mulVec v = Tg_lin v := hmulVec Tg_lin v
  let L_Tg : AddSubgroup (Fin 4 → New.𝔸f F) :=
    @HSMul.hSMul _ _ _ (@instHSMul _ _ AddSubgroup.pointwiseMulAction.toSMul) Tg L_Ô
  have hL_Tg_mem (c : Fin 4 → New.𝔸f F) : c ∈ L_Tg ↔ Tg_lin.symm c ∈ L_Ô := by
    change (∃ y ∈ L_Ô, Tg.val.mulVec y = c) ↔ _
    exact ⟨fun ⟨y, hy, hyc⟩ ↦ by subst hyc; rw [hTg_smul]; simpa using hy,
      fun hc ↦ ⟨Tg_lin.symm c, hc, by rw [hTg_smul]; simp⟩⟩
  have hidx_eq : (L_Tg.relIndex L_Ô : ℝ) / (L_Ô.relIndex L_Tg : ℝ) = y_f ^ 2 := by
    have h1' := New.inv_distribHaarChar_eq_relIndex_div L_Ô (New.isOpen_intVectors New.isOpen_Ô)
      (isCompact_pi_infinite fun _ ↦ New.isCompact_Ô) Tg
    have h2' := New.inv_distribHaarChar_GL_eq_genIndex_det New.isOpen_Ô New.isCompact_Ô (isValuationPair_Ô F) Tg
    calc (L_Tg.relIndex L_Ô : ℝ) / (L_Ô.relIndex L_Tg : ℝ)
        = (MeasureTheory.distribHaarChar (Fin 4 → New.𝔸f F) Tg : ℝ)⁻¹ := h1'.symm
      _ = New.genIndex Tg.val.det := h2'
      _ = y_f ^ 2 := by
        rw [hTg_det, show ((D.adelicNrd g⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) ^ 2 = ((D.adelicNrd g⁻¹ ^ 2 : (New.𝔸f F)ˣ) : New.𝔸f F) by simp,
          genIndex_eq_inv_finIdeleNorm, sq, finIdeleNorm_mul, mul_inv]
        have hinv : finIdeleNorm (D.adelicNrd g⁻¹) = (finIdeleNorm (D.adelicNrd g))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← finIdeleNorm_mul, ← map_mul, inv_mul_cancel, map_one]; simp [finIdeleNorm])
        rw [hinv, inv_inv]; simp [y_f, sq]
  let ι : (Fin 4 → F) →+ (Fin 4 → New.𝔸f F) := AddMonoidHom.pi fun i ↦ (algebraMap F (New.𝔸f F)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)
  have hι_dense : DenseRange ι := DenseRange.piMap (f := fun _ : Fin 4 ↦ algebraMap F (New.𝔸f F)) fun _ ↦ New.denseRange_algebraMap_finAdele
  let embR : (Fin 4 → F) →+ E4 :=
    { toFun v i τ := realEmb τ (v i), map_zero' := by ext i τ; exact map_zero _, map_add' := by intros; ext i τ; exact map_add _ _ _ }
  have hembR_inj : Function.Injective embR := fun v₁ v₂ h ↦ by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    ext i; exact (realEmb τ₀).injective (congrFun (congrFun h i) τ₀)
  have hL₁_eq : (Submodule.span ℤ (Set.range b4)).toAddSubgroup = (L_Ô.comap ι).map embR := by
    ext u; simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_comap]
    have hb_span (f : InfinitePlace F → ℝ) :
        f ∈ Submodule.span ℤ (Set.range bF) ↔ ∃ a : 𝓞 F, (fun τ ↦ realEmb τ (a : F)) = f := by
      constructor
      · intro hf; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hf
        have hc' := congrArg eR hc
        simp only [bF, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          map_sum, map_zsmul, ContinuousLinearEquiv.apply_symm_apply] at hc'
        obtain ⟨a, ha⟩ := (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp
          ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, hc'⟩)
        have ha' := congrArg eR.symm ha; rw [eR.symm_apply_apply] at ha'
        exact ⟨a, funext fun w ↦ by
          have hwa : (NumberField.mixedEmbedding F (a : F)).1 ⟨w, IsTotallyReal.isReal w⟩ = f w := congrFun ha' w
          rwa [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] at hwa⟩
      · rintro ⟨a, rfl⟩
        have ha : eR (fun τ ↦ realEmb τ (a : F)) = NumberField.mixedEmbedding F (a : F) := by
          ext ⟨w, hw⟩
          · simp [eR, totallyRealMixedEquiv, realEmb, NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]
          · exact ((InfinitePlace.not_isReal_iff_isComplex.mpr hw) (IsTotallyReal.isReal w)).elim
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
          ((NumberField.mixedEmbedding.mem_span_latticeBasis F).mpr ⟨a, ha.symm⟩)
        have hc' := congrArg eR.symm hc; rw [eR.symm_apply_apply, map_sum] at hc'
        simp only [map_zsmul] at hc'
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, hc'⟩
    constructor
    · intro hu; obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
      have hi (i : Fin 4) : u i ∈ Submodule.span ℤ (Set.range bF) := by
        refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun j ↦ k ⟨i, j⟩, ?_⟩
        have hki := congrFun hk i
        rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i] at hki
        · simpa [b4, quatRealBasis, bF, Pi.basis_apply, Finset.sum_apply] using hki
        · intro j _ hj; simp [b4, quatRealBasis, Pi.basis_apply, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      choose a ha using fun i ↦ (hb_span (u i)).mp (hi i)
      refine ⟨fun i ↦ (a i : F), fun i ↦ ?_, by ext i τ; exact congrFun (ha i) τ⟩
      change algebraMap F (New.𝔸f F) (a i : F) ∈ New.Ô F
      exact New.coe_mem_Ô (a i)
    · rintro ⟨v, hv, rfl⟩
      choose a ha using fun i ↦ (⟨⟨v i, (New.algebraMap_mem_Ô (x := v i)).mp (hv i)⟩, rfl⟩ : ∃ a : 𝓞 F, (a : F) = v i)
      choose k hk using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).mp ((hb_span (embR v i)).mpr ⟨a i, funext fun τ ↦ by simp [embR, ha i]⟩)
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun p ↦ k p.1 p.2, ?_⟩
      ext i τ; have hki := congrFun (hk i) τ
      rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single i]
      · simpa [b4, quatRealBasis, bF, Pi.basis_apply, Finset.sum_apply] using hki
      · intro j _ hj; simp [b4, quatRealBasis, Pi.basis_apply, hj]
      · intro h; exact absurd (Finset.mem_univ i) h
  let Λ₁ := (Submodule.span ℤ (Set.range b4)).toAddSubgroup
  let Λ₂ := (L_Tg.comap ι).map embR
  have : Countable F := Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have : Countable (L_Tg.comap ι) := Subtype.countable
  have : Countable Λ₂ := Function.Surjective.countable
    (f := fun x : L_Tg.comap ι ↦ (⟨embR x.1, x.1, x.2, rfl⟩ : Λ₂)) fun ⟨_, v, hv, rfl⟩ ↦ ⟨⟨v, hv⟩, rfl⟩
  have hL_open : IsOpen (L_Ô : Set (Fin 4 → New.𝔸f F)) := New.isOpen_intVectors New.isOpen_Ô
  have hTgL_open : IsOpen (L_Tg : Set (Fin 4 → New.𝔸f F)) := (Homeomorph.smul Tg).isOpenMap _ hL_open
  have hm₁_rel : Λ₂.relIndex Λ₁ = L_Tg.relIndex L_Ô := by
    dsimp only [Λ₁]; rw [hL₁_eq, AddSubgroup.relIndex_map_map_of_injective _ _ hembR_inj]
    exact relIndex_comap_denseRange hι_dense L_Ô L_Tg hL_open hTgL_open
  have hm₂_rel : Λ₁.relIndex Λ₂ = L_Ô.relIndex L_Tg := by
    dsimp only [Λ₁]; rw [hL₁_eq, AddSubgroup.relIndex_map_map_of_injective _ _ hembR_inj]
    exact relIndex_comap_denseRange hι_dense L_Tg L_Ô hTgL_open hL_open
  have hm₁ : Λ₂.relIndex Λ₁ ≠ 0 := by
    let _ : CompactSpace L_Ô := isCompact_iff_compactSpace.mp (isCompact_pi_infinite fun _ ↦ New.isCompact_Ô)
    have hinf_sub : (L_Ô ⊓ L_Tg).addSubgroupOf L_Ô = L_Tg.addSubgroupOf L_Ô := by ext z; simp
    rw [hm₁_rel, AddSubgroup.relIndex, ← hinf_sub]
    exact AddSubgroup.index_ne_zero_iff_finite.mpr (AddSubgroup.quotient_finite_of_isOpen
      ((L_Ô ⊓ L_Tg).addSubgroupOf L_Ô) (IsOpen.preimage continuous_subtypeVal (hL_open.inter hTgL_open)))
  have hm₂ : Λ₁.relIndex Λ₂ ≠ 0 := by
    let _ : CompactSpace L_Tg := isCompact_iff_compactSpace.mp
      ((Homeomorph.smul Tg).isCompact_image.mpr (isCompact_pi_infinite fun _ ↦ New.isCompact_Ô))
    have hinf_sub : (L_Tg ⊓ L_Ô).addSubgroupOf L_Tg = L_Ô.addSubgroupOf L_Tg := by ext z; simp
    rw [hm₂_rel, AddSubgroup.relIndex, ← hinf_sub]
    exact AddSubgroup.index_ne_zero_iff_finite.mpr (AddSubgroup.quotient_finite_of_isOpen
      ((L_Tg ⊓ L_Ô).addSubgroupOf L_Tg) (IsOpen.preimage continuous_subtypeVal (hTgL_open.inter hL_open)))
  let r : ℝ := R * y_f ^ (1 / (2 * (n : ℝ)))
  have hr_pos : 0 < r := mul_pos hRpos (Real.rpow_pos_of_pos hy_pos _)
  let s : Set E4 := Set.univ.pi fun _ : Fin 4 ↦ Set.univ.pi fun _ : InfinitePlace F ↦ Set.Ioo (-r) r
  have hsymm : ∀ u ∈ s, -u ∈ s := fun u hu i _ τ _ ↦ by
    have h := hu i trivial τ trivial; simp only [Set.mem_Ioo] at h
    exact ⟨by show -r < -(u i τ); linarith, by show -(u i τ) < r; linarith⟩
  have hconv : Convex ℝ s := convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Ioo (-r) r
  have hs_open : IsOpen s := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hdim : Module.finrank ℝ E4 = 4 * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self, smul_eq_mul, mul_one]
  have hvol_s : MeasureTheory.volume s = ENNReal.ofReal ((2 * r) ^ (4 * n)) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp_rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Real.volume_Ioo, sub_neg_eq_add,
      ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm _ 4]
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain b4) * (Λ₂.relIndex Λ₁ : ENNReal) * 2 ^ Module.finrank ℝ E4 <
      MeasureTheory.volume s * (Λ₁.relIndex Λ₂ : ENNReal) := by
    have hm₂_pos : 0 < (Λ₁.relIndex Λ₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₂)
    have hrat : (Λ₂.relIndex Λ₁ : ℝ) = y_f ^ 2 * (Λ₁.relIndex Λ₂ : ℝ) := by
      rw [hm₂_rel] at hm₂_pos; rw [hm₁_rel, hm₂_rel]; exact (div_eq_iff hm₂_pos.ne').mp hidx_eq
    have hpow_r : (2 * r) ^ (4 * n) = (2 * R) ^ (4 * n) * y_f ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (y_f ^ _), ← Real.rpow_mul hy_pos.le]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [show 1 / (2 * (n : ℝ)) * ((4 * n : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hn0]; ring,
        Real.rpow_natCast]; ring
    have hR_pow : (MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal < R ^ (4 * n) := by
      have h1' : ((MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal + 1) ^ (1 / (Module.finrank ℝ E4 : ℝ)) < R := by
        dsimp [R, quatBoxRadius, b4]; linarith
      have hlt : (MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal + 1 < R ^ (4 * n) := by
        calc (MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal + 1
            = (((MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal + 1) ^ (1 / (Module.finrank ℝ E4 : ℝ))) ^ (4 * n) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hdim]
              have hpos : (4 * n : ℝ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num) Fintype.card_pos).ne'
              rw [show (1 / ((4 * n : ℕ) : ℝ)) * ((4 * n : ℕ) : ℝ) = 1 by push_cast; exact one_div_mul_cancel hpos, Real.rpow_one]
          _ < R ^ (4 * n) := pow_lt_pow_left₀ h1' (by positivity) (mul_pos (by norm_num) Fintype.card_pos).ne'
      linarith
    rw [hvol_s, hpow_r, hdim, ← ENNReal.ofReal_toReal hfin_vol.ne]
    have hLHS : ENNReal.ofReal (MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal * (Λ₂.relIndex Λ₁ : ENNReal) *
        2 ^ (4 * n) = ENNReal.ofReal ((MeasureTheory.volume (ZSpan.fundamentalDomain b4)).toReal *
        2 ^ (4 * n) * y_f ^ 2 * (Λ₁.relIndex Λ₂ : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, show (2 : ENNReal) ^ (4 * n) = ENNReal.ofReal ((2 : ℝ) ^ (4 * n)) by simp,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hrat]; congr 1; ring
    have hRHS : ENNReal.ofReal ((2 * R) ^ (4 * n) * y_f ^ 2) * (Λ₁.relIndex Λ₂ : ENNReal) =
        ENNReal.ofReal (R ^ (4 * n) * 2 ^ (4 * n) * y_f ^ 2 * (Λ₁.relIndex Λ₂ : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow]; ring
    rw [hLHS, hRHS]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      have hpos : 0 < 2 ^ (4 * n) * y_f ^ 2 * (Λ₁.relIndex Λ₂ : ℝ) := by positivity
      nlinarith)
  obtain ⟨⟨x, hxΛ₂⟩, hx0, hxs⟩ := exists_ne_zero_mem_of_finite_index hfund hm₁ hm₂ hsymm hconv hs_open hvol
  obtain ⟨v, hv_mem, hv_eq⟩ := AddSubgroup.mem_map.mp hxΛ₂
  refine ⟨v, fun h ↦ hx0 (Subtype.ext (by simp [← hv_eq, h])), ?_, fun i τ ↦ ?_⟩
  · have hEq : Φd (ι v) * g.val = Φd (Tg_lin.symm (ι v)) := by
      calc Φd (ι v) * g.val = Φd (Tg_lin (Tg_lin.symm (ι v))) * g.val := by simp
        _ = (Φd (Tg_lin.symm (ι v)) * (g⁻¹ : D.QuatAdelic).val) * g.val := by simp [Tg_lin]
        _ = Φd (Tg_lin.symm (ι v)) := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    exact ⟨Tg_lin.symm (ι v), (hL_Tg_mem (ι v)).mp hv_mem, hEq.symm⟩
  · change x ∈ s at hxs; rw [← hv_eq] at hxs
    exact abs_lt.mpr (hxs i trivial τ trivial)

end Lib.HilbertGalois
