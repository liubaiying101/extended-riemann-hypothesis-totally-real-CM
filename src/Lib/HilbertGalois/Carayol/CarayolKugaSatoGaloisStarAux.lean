module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
public import Lib.HilbertGalois.Carayol.CarayolSplitCosetAux
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Auxiliary Lemmas for Equiv-Indexed Commutativity & Opposite-Split Star Bijection

Provides:
1. `carayol_correspondenceOperator_comm_of_cover_equiv`: correspondence commutativity for an
   arbitrary cross-square bijection `σ : ι₁ × ι₂ ≃ ι₂ × ι₁`.
2. Local double-coset, `carayolScaleDetInv`, `star`-place evaluation, and `localIntGL`-preservation
   lemmas used by `carayolLevelCover_maxCompact_star_bijection`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule WithZero
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EquivComm

private lemma corresp_pull_apply' {ℓ : ℕ} [New.ThePrime ℓ] {R : CommRingCat} [Algebra R New.Ω]
    {W A B Y : Over (Spec R)} [IsProper W.hom] [IsProper A.hom] [IsProper B.hom] [IsProper Y.hom]
    {n : ℕ} {ι : Type} [Fintype ι] {πA : A ⟶ Y} {uA : ι → (A ⟶ Y)} {πB : B ⟶ Y}
    {q : W ⟶ A} {f : ι → (W ⟶ B)} (hf : ∀ i, q ≫ uA i = f i ≫ πB)
    {Op : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))}
    (hOp : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πA uA Op)
    (x : (New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)) :
    ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map (q ≫ πA).op).hom (Op x) =
      ∑ i : ι, ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map (f i ≫ πB).op).hom x := by
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n
  rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hOp_x : (H.map πA.op).hom (Op x) = ∑ i : ι, (H.map (uA i).op).hom x := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hOp x
  rw [hOp_x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp, hf i]

/-- Generalizes `carayol_correspondenceOperator_comm_of_cover` to a cross-square indexed by an
arbitrary bijection `σ : ι₁ × ι₂ ≃ ι₂ × ι₁`. -/
theorem carayol_correspondenceOperator_comm_of_cover_equiv {ℓ : ℕ} [New.ThePrime ℓ]
    {R : CommRingCat} [Algebra R New.Ω]
    {W₁ W₂ W₁₂ Y : Over (Spec R)} [IsProper W₁.hom] [IsProper W₂.hom] [IsProper W₁₂.hom] [IsProper Y.hom]
    {n : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (π₁ : W₁ ⟶ Y) (u₁ : ι₁ → (W₁ ⟶ Y)) (π₂ : W₂ ⟶ Y) (u₂ : ι₂ → (W₂ ⟶ Y)) (π₀ : W₁₂ ⟶ Y)
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₀.op).hom)
    (q₁ : W₁₂ ⟶ W₁) (q₂ : W₁₂ ⟶ W₂) (f₁ : ι₁ → (W₁₂ ⟶ W₂)) (f₂ : ι₂ → (W₁₂ ⟶ W₁))
    (hq₁ : q₁ ≫ π₁ = π₀) (hq₂ : q₂ ≫ π₂ = π₀)
    (hu₁ : ∀ i, q₁ ≫ u₁ i = f₁ i ≫ π₂) (hu₂ : ∀ j, q₂ ≫ u₂ j = f₂ j ≫ π₁)
    (σ : ι₁ × ι₂ ≃ ι₂ × ι₁) (hcross : ∀ p : ι₁ × ι₂, f₁ p.1 ≫ u₂ p.2 = f₂ (σ p).1 ≫ u₁ (σ p).2)
    {Op₁ Op₂ : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))}
    (hOp₁ : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ u₁ Op₁)
    (hOp₂ : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₂ u₂ Op₂) :
    Commute Op₁ Op₂ := by
  rw [commute_iff_eq]; ext x; apply h_inj
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n
  have hdouble {A B : Over (Spec R)} [IsProper A.hom] [IsProper B.hom]
      {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
      {πA : A ⟶ Y} {uA : ιA → (A ⟶ Y)} {πB : B ⟶ Y} {uB : ιB → (B ⟶ Y)}
      {q : W₁₂ ⟶ A} {f : ιA → (W₁₂ ⟶ B)} (hq : q ≫ πA = π₀) (hf : ∀ i, q ≫ uA i = f i ≫ πB)
      {OpA OpB : Module.End ℚ_[ℓ] (H.obj (.op Y))}
      (hA : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πA uA OpA)
      (hB : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πB uB OpB) :
      (H.map π₀.op).hom (OpA (OpB x)) = ∑ p : ιA × ιB, (H.map (f p.1 ≫ uB p.2).op).hom x := by
    rw [← hq, corresp_pull_apply' hf hA (OpB x), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB_x : (H.map πB.op).hom (OpB x) = ∑ j : ιB, (H.map (uB j).op).hom x := by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hB x
    rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hB_x, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (H.map π₀.op).hom (Op₁ (Op₂ x)) = (H.map π₀.op).hom (Op₂ (Op₁ x))
  rw [hdouble hq₁ hu₁ hOp₁ hOp₂, hdouble hq₂ hu₂ hOp₂ hOp₁]
  exact Fintype.sum_equiv σ _ _ fun p ↦ by rw [hcross p]

end EquivComm

section StarAux

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d]
  [IsCMField (cmCompositum F d)]

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_basicDoubleCoset_left_coset {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v))
    (hg : g ∈ New.basicDoubleCoset (Fin 2) v 1) :
    ∃! L : CarayolDim1Subspace v, (New.transposeGL (New.basicCosetRep L.1))⁻¹ * g ∈ New.localIntGL (Fin 2) v := by
  let K_M := New.localIntGL (Fin 2) v
  let A_L : CarayolDim1Subspace v → GL (Fin 2) (New.LocField v) := fun L ↦ New.transposeGL (New.basicCosetRep L.1)
  have ht_inv (X Y : GL (Fin 2) (New.LocField v)) :
      New.transposeGL (X⁻¹ * Y) = New.transposeGL Y * (New.transposeGL X)⁻¹ := Units.ext <| by
    simp [New.transposeGL, Matrix.transpose_mul]
  have ht_mem (Z : GL (Fin 2) (New.LocField v)) : New.transposeGL Z ∈ K_M ↔ Z ∈ K_M := by
    simp only [K_M, New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
      show (New.transposeGL Z)⁻¹ = New.transposeGL Z⁻¹ from Units.ext rfl]
    exact and_congr forall_comm forall_comm
  have hR (L : CarayolDim1Subspace v) : New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
      (New.basicCosetRep_mem_basicDoubleCoset L.1)
  have hiff (L : CarayolDim1Subspace v) : (A_L L)⁻¹ * g ∈ K_M ↔ New.residueKer (New.transposeGL g).val = L.1 := by
    rw [← ht_mem ((A_L L)⁻¹ * g), ht_inv, show New.transposeGL (A_L L) = New.basicCosetRep L.1 from
        Units.ext (Matrix.transpose_transpose _),
      New.mul_inv_mem_localIntGL_iff (New.transposeGL_mem_basicDoubleCoset.mpr hg) (hR L),
      New.residueKer_basicCosetRep]
  let L₀ : CarayolDim1Subspace v :=
    ⟨New.residueKer (New.transposeGL g).val, New.finrank_residueKer (New.transposeGL_mem_basicDoubleCoset.mpr hg)⟩
  exact ⟨L₀, (hiff L₀).mpr rfl, fun L hL ↦ Subtype.ext ((hiff L).mp hL).symm⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolScaleDetInv_mul {K : Type*} [Field K] (A B : GL (Fin 2) K) :
    carayolScaleDetInv (A * B) = carayolScaleDetInv A * carayolScaleDetInv B := Units.ext <| by
  change (A * B).val.det⁻¹ • (A * B).val = (A.val.det⁻¹ • A.val) * (B.val.det⁻¹ • B.val)
  rw [Units.val_mul, Matrix.det_mul, _root_.mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm A.val.det⁻¹]

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolScaleDetInv_inv {K : Type*} [Field K] (A : GL (Fin 2) K) :
    carayolScaleDetInv A⁻¹ = (carayolScaleDetInv A)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← carayolScaleDetInv_mul, mul_inv_cancel]
  exact Units.ext (by change (1 : Matrix (Fin 2) (Fin 2) K).det⁻¹ • 1 = 1; simp)

omit [IsCMField (cmCompositum F d)] in
private lemma singleAtE_eval_same' (u : New.FinPlace (cmCompositum F d))
    (y : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u (carayolSingleAtE D d u y).val = y.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
    (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
    (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
    (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)

omit [IsCMField (cmCompositum F d)] in
private lemma singleAtE_eval_ne' {u₁ u₂ : New.FinPlace (cmCompositum F d)} (h : u₁ ≠ u₂)
    (y : (carayolLocalAlg D (cmCompositum F d) u₂)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])

lemma carayolSplitUnitElem_evalAt_star {w₁ : New.FinPlace (cmCompositum F d)}
    (hstar₂ : star (star w₁) ≠ star w₁) (x : (D.atFinPlace ((star w₁).below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w₁ (carayolSplitUnitElem (star w₁) hstar₂ x).val.val =
      carayolLocalQuatIncl D d w₁ (star ((star_place_below_eq w₁ ▸ x : (D.atFinPlace (w₁.below F))ˣ)⁻¹).val) := by
  let E := cmCompositum F d
  have hev_gen : ∀ (w₂ : New.FinPlace E) (hs : star w₂ ≠ w₂) (y : (D.atFinPlace (w₂.below F))ˣ),
      carayolEvalAtE D E (star w₂) (carayolSplitUnitElem w₂ hs y).val.val =
        carayolLocalQuatIncl D d (star w₂)
          (((star_place_below_eq w₂).symm ▸
            (⟨star y⁻¹.val, star y.val, by rw [← star_mul, y.mul_inv, star_one],
              by rw [← star_mul, y.inv_mul, star_one]⟩ : (D.atFinPlace (w₂.below F))ˣ)).val) := by
    intro w₂ hs y
    change carayolEvalAtE D E (star w₂) (carayolSplitUnitRaw w₂ y).val = _
    dsimp only [E]
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' hs, singleAtE_eval_same', one_mul]; rfl
  have hw := hev_gen (star w₁) hstar₂ x
  have hev_congr : ∀ (a b : New.FinPlace E) (hab : a = b) (g : carayolAdelicAlg D E)
      (z : (D.atFinPlace (a.below F))ˣ),
      carayolEvalAtE D E a g = carayolLocalQuatIncl D d a z.val →
        carayolEvalAtE D E b g = carayolLocalQuatIncl D d b ((congrArg (New.FinPlace.below F) hab ▸ z).val) := by
    rintro _ _ rfl _ _ h; exact h
  have h_z := hev_congr (star (star w₁)) w₁ (star_star w₁) _ _ hw
  refine h_z.trans (congrArg (carayolLocalQuatIncl D d w₁) ?_)
  have hcast : ∀ (u₁ u₂ u₃ : New.FinPlace F) (h₂₃ : u₂ = u₃) (h₁₂ : u₁ = u₂) (h₁₃ : u₁ = u₃)
      (y : (D.atFinPlace u₁)ˣ),
      ((h₂₃ ▸ (h₁₂ ▸ (⟨star y⁻¹.val, star y.val, by rw [← star_mul, y.mul_inv, star_one],
        by rw [← star_mul, y.inv_mul, star_one]⟩ : (D.atFinPlace u₁)ˣ) : (D.atFinPlace u₂)ˣ) :
          (D.atFinPlace u₃)ˣ).val) =
        star ((h₁₃ ▸ y : (D.atFinPlace u₃)ˣ)⁻¹).val := by
    rintro _ _ _ rfl rfl h₁₃ _; rw [show h₁₃ = rfl from Subsingleton.elim _ _]
  exact hcast ((star w₁).below F) ((star (star w₁)).below F) (w₁.below F)
    (congrArg (New.FinPlace.below F) (star_star w₁)) (star_place_below_eq (star w₁)).symm (star_place_below_eq w₁) x

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_algEquiv_preserves_int_and_det {v : New.FinPlace F}
    (φ₁ φ₂' : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hKM : ∀ M : GL (Fin 2) (New.LocField v), M ∈ New.localIntGL (Fin 2) v →
      Units.map (φ₂'.symm.trans φ₁).toMonoidHom M ∈ New.localIntGL (Fin 2) v)
    (A : GL (Fin 2) (New.LocField v)) (hA : A ∈ New.basicDoubleCoset (Fin 2) v 1) :
    Units.map (φ₂'.symm.trans φ₁).toMonoidHom A ∈ New.basicDoubleCoset (Fin 2) v 1 := by
  let ψ : Matrix (Fin 2) (Fin 2) (New.LocField v) ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    φ₂'.symm.trans φ₁
  have hKM' (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) (hM : IsUnit M)
      (hMint : ∀ i j, M i j ∈ New.LocInt v) (hdet : Valued.v M.det = 1) :
      ∀ i j, ψ M i j ∈ New.LocInt v := by
    obtain ⟨u, hu⟩ := hM
    have hu_mem : u ∈ New.localIntGL (Fin 2) v :=
      (carayolLocalIntGL_iff_det u).mpr ⟨fun i j ↦ New.mem_LocInt.mp (hu ▸ hMint i j), hu ▸ hdet⟩
    intro i j; simpa [ψ, ← hu] using (hKM u hu_mem).isIntMatrix i j
  have h1 : ∀ i j, ψ (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) i j ∈ New.LocInt v := by
    intro i j; rw [map_one]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hp_mem := hKM' !![(0 : New.LocField v), 1; 1, 0] (Matrix.isUnit_iff_isUnit_det _ |>.mpr (by simp))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
  have hu_mem := hKM' !![(1 : New.LocField v), 1; 0, 1] (Matrix.isUnit_iff_isUnit_det _ |>.mpr (by simp))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
  have hl_mem := hKM' !![(1 : New.LocField v), 0; 1, 1] (Matrix.isUnit_iff_isUnit_det _ |>.mpr (by simp))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp)
  have hq_mem := hKM' !![(1 : New.LocField v), 1; 1, 0] (Matrix.isUnit_iff_isUnit_det _ |>.mpr (by simp [Matrix.det_fin_two]))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp [Matrix.det_fin_two])
  let E_mat : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (New.LocField v)
    | 0, 0 => !![1, 1; 1, 0] - !![0, 1; 1, 0]
    | 0, 1 => !![1, 1; 0, 1] - 1
    | 1, 0 => !![1, 0; 1, 1] - 1
    | 1, 1 => 1 - (!![1, 1; 1, 0] - !![0, 1; 1, 0])
  have hE_eq (i j : Fin 2) : E_mat i j = Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [E_mat]
  have hE_mem (a b i j : Fin 2) : ψ (E_mat a b) i j ∈ New.LocInt v := by
    fin_cases a <;> fin_cases b <;> simp only [E_mat, map_sub]
    · exact sub_mem (hq_mem i j) (hp_mem i j)
    · exact sub_mem (hu_mem i j) (h1 i j)
    · exact sub_mem (hl_mem i j) (h1 i j)
    · exact sub_mem (h1 i j) (sub_mem (hq_mem i j) (hp_mem i j))
  have hA_int (i j : Fin 2) : Valued.v (ψ A.val i j) ≤ 1 := by
    have hdecomp : A.val = ∑ a : Fin 2, ∑ b : Fin 2, A.val a b • E_mat a b := by
      ext r c; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE_eq]
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
    rw [hdecomp, map_sum]; simp only [Matrix.sum_apply, map_sum, Matrix.smul_apply, map_smul, smul_eq_mul]
    refine New.mem_LocInt.mp (sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_)
    exact mul_mem (New.mem_LocInt.mpr (hA.1 a b)) (hE_mem a b i j)
  have hdet_eq : (ψ A.val).det = A.val.det := by
    let q := φ₂'.symm A.val
    have hq_st : q * star q = algebraMap (New.LocField v) (D.atFinPlace v) A.val.det := by
      apply φ₂'.injective
      have hA' : φ₂' q = A.val := φ₂'.apply_symm_apply A.val
      rw [map_mul, carayol_phi_star φ₂', hA', mat2_mul_trace_sub_self A.val,
        φ₂'.commutes, Algebra.algebraMap_eq_smul_one]
    have h2 : φ₁ (q * star q) = A.val.det • 1 := by
      rw [hq_st, φ₁.commutes, Algebra.algebraMap_eq_smul_one]
    have h3 : φ₁ (q * star q) = (ψ A.val).det • 1 := by
      rw [map_mul, carayol_phi_star φ₁]; exact mat2_mul_trace_sub_self (ψ A.val)
    have h4 := congrFun (congrFun (h2.symm.trans h3) 0) 0
    simpa only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] using h4.symm
  exact carayolBasicDoubleCoset_of_det_val _ hA_int (by change Valued.v (ψ A.val).det = _; rw [hdet_eq]; exact hA.2.2)

omit [IsTotallyReal F] [Algebra F New.Ω] in
def carayolAlgEquivCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (φ : D.atFinPlace u₁ ≃ₐ[New.LocField u₁] Matrix (Fin 2) (Fin 2) (New.LocField u₁)) :
    D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂) := by
  subst h; exact φ

lemma carayol_algEquiv_KM_of_star
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b_Q : ℕ → ℤ} {N₁ m_b s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    (hsc_u : ∀ {w : New.FinPlace (cmCompositum F d)} (hs : star w ≠ w) (y : (D.atFinPlace (w.below F))ˣ),
      carayolSimilScaleVal (carayolSplitUnitElem w hs y) = 1)
    {w_a w_b : New.FinPlace (cmCompositum F d)} (hw_ab : w_b = star w_a)
    (hs_a : star w_a ≠ w_a) (hs_b : star w_b ≠ w_b)
    (φ_a : D.atFinPlace (w_a.below F) ≃ₐ[New.LocField (w_a.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w_a.below F)))
    (hφ_a : ∀ z : carayolLocalAlg D (cmCompositum F d) w_a,
      z ∈ localCarayolOrder 𝒪 d w_a ↔ ∀ i j, carayolSplitMatIso (F := F) (D := D) d w_a φ_a z i j ∈ New.LocInt w_a)
    (φ_b : D.atFinPlace (w_b.below F) ≃ₐ[New.LocField (w_b.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w_b.below F)))
    (hφ_b : ∀ z : carayolLocalAlg D (cmCompositum F d) w_b,
      z ∈ localCarayolOrder 𝒪 d w_b ↔ ∀ i j, carayolSplitMatIso (F := F) (D := D) d w_b φ_b z i j ∈ New.LocInt w_b)
    (hK_in_b : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w_b → w' ≠ star w_b →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w_b u.val.val ∈ localCarayolOrder 𝒪 d w_b →
      carayolEvalAtE D (cmCompositum F d) w_b (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w_b →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out_a : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) w_a k.val.val ∈ localCarayolOrder 𝒪 d w_a ∧
      carayolEvalAtE D (cmCompositum F d) w_a (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w_a)
    (h_below : w_b.below F = w_a.below F) (M : GL (Fin 2) (New.LocField (w_a.below F)))
    (hM : M ∈ New.localIntGL (Fin 2) (w_a.below F)) :
    Units.map ((carayolAlgEquivCast h_below φ_b).symm.trans φ_a).toMonoidHom M ∈ New.localIntGL (Fin 2) (w_a.below F) := by
  subst hw_ab
  let E := cmCompositum F d; let v := w_a.below F
  let 𝒦 := carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a
  let φ_b' : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) := carayolAlgEquivCast h_below φ_b
  let x : (D.atFinPlace v)ˣ := Units.map φ_b'.symm.toMonoidHom M
  let u := carayolSplitUnitElem w_a hs_a x
  have hu_inv : (u⁻¹ : carayolSimilAdelic D d) = carayolSplitUnitElem w_a hs_a x⁻¹ := by
    have h_eq : carayolSplitUnitElem w_a hs_a x⁻¹ * u = 1 := by
      refine Subtype.ext (Units.ext (carayolAdelicAlg_ext fun w' ↦ ?_))
      rw [Subgroup.coe_mul, Units.val_mul, map_mul, Subgroup.coe_one, Units.val_one, map_one]
      by_cases hw' : w' = w_a
      · subst hw'; rw [carayolSplitUnitElem_evalAtE_w, carayolSplitUnitElem_evalAtE_w, ← map_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      · by_cases hsw' : w' = star w_a
        · subst hsw'
          change carayolEvalAtE D (cmCompositum F d) (star w_a) (carayolSplitUnitRaw w_a x⁻¹).val *
            carayolEvalAtE D (cmCompositum F d) (star w_a) (carayolSplitUnitRaw w_a x).val = 1
          rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' hs_a, singleAtE_eval_same', one_mul]
          rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' hs_a, singleAtE_eval_same', one_mul]
          simp only [Units.coe_map]
          rw [← map_mul]
          have hcast_mul : ∀ (u₁ u₂ : New.FinPlace F) (h : u₁ = u₂) (y : (D.atFinPlace u₁)ˣ),
              ((h ▸ (⟨star (y⁻¹)⁻¹.val, star y⁻¹.val, by rw [← star_mul, y⁻¹.mul_inv, star_one],
                by rw [← star_mul, y⁻¹.inv_mul, star_one]⟩ : (D.atFinPlace u₁)ˣ) : (D.atFinPlace u₂)ˣ).val) *
              ((h ▸ (⟨star y⁻¹.val, star y.val, by rw [← star_mul, y.mul_inv, star_one],
                by rw [← star_mul, y.inv_mul, star_one]⟩ : (D.atFinPlace u₁)ˣ) : (D.atFinPlace u₂)ˣ).val) = 1 := by
            rintro _ _ rfl y; simp only [inv_inv, ← star_mul, y.inv_mul, star_one]
          change carayolLocalQuatIncl D d (star w_a) _ = 1
          rw [hcast_mul v ((star w_a).below F) (star_place_below_eq w_a).symm x, map_one]
        · rw [carayolSplitUnitElem_evalAtE_ne hs_a hw' hsw', carayolSplitUnitElem_evalAtE_ne hs_a hw' hsw', mul_one]
    exact (eq_inv_of_mul_eq_one_left h_eq).symm
  have hstar_eval (y : (D.atFinPlace v)ˣ) :
      carayolEvalAtE D E (star w_a) (carayolSplitUnitElem w_a hs_a y).val.val ∈ localCarayolOrder 𝒪 d (star w_a) ↔
        ∀ i j, (carayolScaleDetInv (Units.map φ_b'.toMonoidHom y)).val i j ∈ New.LocInt v := by
    have hev_st : carayolEvalAtE D E (star w_a) (carayolSplitUnitElem w_a hs_a y).val.val =
        carayolLocalQuatIncl D d (star w_a)
          (((star_place_below_eq w_a).symm ▸
            (⟨star y⁻¹.val, star y.val, by rw [← star_mul, y.mul_inv, star_one],
              by rw [← star_mul, y.inv_mul, star_one]⟩ : (D.atFinPlace (w_a.below F))ˣ)).val) := by
      change carayolEvalAtE D E (star w_a) (carayolSplitUnitRaw w_a y).val = _
      rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' hs_a, singleAtE_eval_same', one_mul]; rfl
    rw [hev_st, hφ_b]; refine forall₂_congr fun i j ↦ ?_
    rw [carayolSplitMatIso_localQuatIncl, Matrix.map_apply, New.mem_LocInt, New.mem_LocInt, v_carayolLocFieldIncl_of_isSplit hs_b]
    have hmat_eq : ∀ (u₁ u₂ : New.FinPlace F) (h : u₂ = u₁)
        (ψ : D.atFinPlace u₂ ≃ₐ[New.LocField u₂] Matrix (Fin 2) (Fin 2) (New.LocField u₂)) (y₀ : (D.atFinPlace u₁)ˣ),
        Valued.v (ψ ((h.symm ▸ (⟨star y₀⁻¹.val, star y₀.val, by rw [← star_mul, y₀.mul_inv, star_one],
          by rw [← star_mul, y₀.inv_mul, star_one]⟩ : (D.atFinPlace u₁)ˣ) : (D.atFinPlace u₂)ˣ).val) i j) ≤ 1 ↔
          ((carayolScaleDetInv (Units.map (carayolAlgEquivCast h ψ).toMonoidHom y₀)).val i j ∈ New.LocInt u₁) := by
      rintro _ _ rfl ψ y₀; rw [carayol_phi_star_inv ψ y₀]; rfl
    exact hmat_eq v ((star w_a).below F) h_below φ_b y
  have huK : u ∈ 𝒦 := by
    refine hK_in_b u (hsc_u hs_a x) (fun w' hw' hsw' ↦ ⟨1, 𝒦.one_mem, ?_⟩) ?_ ?_
    · rw [star_star] at hsw'; rw [carayolSplitUnitElem_evalAtE_ne hs_a hsw' hw', Subgroup.coe_one, Units.val_one, map_one]
    · rw [hstar_eval x]; intro i j
      have hMx : Units.map φ_b'.toMonoidHom x = M := Units.ext (φ_b'.apply_symm_apply M.val)
      rw [hMx]; exact ((carayolScaleDetInv_mem_localIntGL_iff M).mpr hM).isIntMatrix i j
    · rw [hu_inv, hstar_eval x⁻¹]; intro i j
      have hMx : Units.map φ_b'.toMonoidHom x⁻¹ = M⁻¹ := Units.ext (φ_b'.apply_symm_apply M⁻¹.val)
      rw [hMx, carayolScaleDetInv_inv]; exact ((carayolScaleDetInv_mem_localIntGL_iff M).mpr hM).isIntMatrix_inv i j
  have hM_out := hK_out_a u huK
  refine New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ?_, fun i j ↦ New.mem_LocInt.mpr ?_⟩
  · have h_ord := (hφ_a _).mp hM_out.1 i j
    rw [carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl, Matrix.map_apply,
      New.mem_LocInt, v_carayolLocFieldIncl_of_isSplit hs_a] at h_ord
    exact h_ord
  · have h_ord := (hφ_a _).mp hM_out.2 i j
    rw [hu_inv, carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl, Matrix.map_apply,
      New.mem_LocInt, v_carayolLocFieldIncl_of_isSplit hs_a] at h_ord
    exact h_ord

end StarAux

end Lib.HilbertGalois.Carayol
