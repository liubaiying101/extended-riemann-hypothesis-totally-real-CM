module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
public import Lib.HilbertGalois.Carayol.CarayolGPrimeIwahori
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat

/-!
# Native `G'` `U_t`/`U_t⁻` Double-Coset Bijection & Explicit Hecke Sum

Proves:
* `powKernelG'_props` & `carayolGPrimeNeat_factor`.
* `quatAdelic_ext_ut`, `evalAt_singleQuat_self`, `evalAt_singleQuat_ne`, `doubleCoset_bijection_of_cover`.
* `gPrimeUt_eq_sum`: explicit `(ResField v₁ × ResField v₁)` sum and `IsHeckeRightBalancedG'`
  for `gPrimeHeckeOp` at `carayolSimilUtElem` (`U_t` / `U_t⁻`).
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PowAndNeatFactor

lemma powKernelG'_props {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {τ₀ : InfinitePlace F} {K' : Subgroup (carayolSimilAdelic D d)}
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hb : IsHeckeRightBalancedG' K' I a h) (w : QuatWeight F) (m : ℕ) :
    IsHeckeRightBalancedG' K' (powKernelG' I a h m).1 (powKernelG' I a h m).2.1
      (powKernelG' I a h m).2.2 ∧
    gPrimeHeckeSum D τ₀ d w (powKernelG' I a h m).1 (powKernelG' I a h m).2.1
      (powKernelG' I a h m).2.2 = (gPrimeHeckeSum D τ₀ d w I a h) ^ m := by
  induction m with
  | zero =>
    refine ⟨fun u hu ↦ ⟨1, fun p _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [powKernelG']⟩⟩, ?_⟩
    ext f z g τ'; rw [gPrimeHeckeSum_apply]; dsimp only [PowIdxG', powKernelG']
    rw [Finset.sum_singleton, one_smul, mul_one, pow_zero]; rfl
  | succ m ih =>
    refine ⟨isHeckeRightBalancedG'_comp hb ih.1, ?_⟩
    dsimp only [PowIdxG', powKernelG']
    rw [← gPrimeHeckeSum_comp, ih.2]
    exact (pow_succ' _ _).symm

lemma carayolGPrimeNeat_factor {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K₀) {k : carayolSimilAdelic D d} (hk : k ∈ K₀) :
    ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
      e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
      k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) q :=
  hNeat.hK_fac k hk

end PowAndNeatFactor

section UtDoubleCosetSum

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma quatAdelic_ext_ut {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma evalAt_singleQuat_self {D : QuatAlg F} (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v _) v = _; simp)
    (by change New.singleAdele v _ v = _; simp)
    (by change New.singleAdele v _ v = _; simp) (by change New.singleAdele v _ v = _; simp)

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma evalAt_singleQuat_ne {D : QuatAlg F} {v w : New.FinPlace F} (hw : w ≠ v)
    (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v _) w = 1; simp [hw])
    (by change New.singleAdele v _ w = 0; simp [hw])
    (by change New.singleAdele v _ w = 0; simp [hw]) (by change New.singleAdele v _ w = 0; simp [hw])

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma doubleCoset_bijection_of_cover {G : Type*} [Group G] (K : Subgroup G) (g : G)
    {P : Type*} (rep : P → G)
    (hmem : ∀ p, rep p ∈ DoubleCoset.doubleCoset g (K : Set G) K)
    (hinj : Function.Injective fun p ↦ (rep p : G ⧸ K))
    (hcover : ∀ k ∈ K, ∃ p, (rep p : G ⧸ K) = ((k * g : G) : G ⧸ K)) :
    ∃ ψ : DecompQuotient K K g ≃ P,
      ∀ w : DecompQuotient K K g, (rep (ψ w) : G ⧸ K) = ((w.out : G) * g : G ⧸ K) := by
  classical
  choose ψ hψ using fun w : DecompQuotient K K g ↦ hcover w.out w.out.2
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦
    DoubleCoset.mk_out_mul_injective K K g
      ((hψ w₁).symm.trans ((congrArg (fun p ↦ (rep p : G ⧸ K)) h).trans (hψ w₂)))
  have hψ_surj : Function.Surjective ψ := fun p ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp (hmem p)
    let w : DecompQuotient K K g := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul _ (⟨k₁, hk₁⟩ : K)
    have hq : ((w.out : G) * g : G ⧸ K) = rep p := by
      rw [QuotientGroup.eq, heq, show (w.out : G) = k₁ * n by
          simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn,
        show (k₁ * (n : G) * g)⁻¹ * (k₁ * g * k₂) = (g⁻¹ * (n : G) * g)⁻¹ * k₂ by group]
      exact K.mul_mem (K.inv_mem (DoubleCoset.conj_mem_of_stabilizer g n)) hk₂
    exact ⟨w, hinj ((hψ w).trans hq)⟩
  exact ⟨Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, hψ⟩

private lemma d1_proIwahori_mem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    {M : GL (Fin 2) (New.LocField (w₁.below F))} (hM : M ∈ New.proIwahori) (hdet : M.val.det = 1) :
    carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M),
      singleQuatUnit_mem_normOne D (w₁.below F) φ₁ hdet⟩ ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀ := by
  refine ⟨hK₀_v₁ M hM hdet _, ?_⟩
  change carayolSimilLocalMatrixAt w₁ φ₁ _ ∈ New.proIwahori
  rw [carayolSimilLocalMatrixAt_d1_single w₁ φ₁ M hdet]
  have hm := (proIwahori_iff_local M).mp hM
  refine (proIwahori_iff_local _).mpr ⟨fun i j ↦ ?_, ?_, ?_, ?_⟩
  · simpa [v_carayolLocFieldIncl_of_isSplit hstar₁] using hm.1 i j
  · simpa [v_carayolLocFieldIncl_of_isSplit hstar₁] using hm.2.1
  · have h0 : (M.map (carayolLocFieldIncl d w₁)).val 0 0 - 1 = carayolLocFieldIncl d w₁ (M.val 0 0 - 1) := by
      simp [GeneralLinearGroup.map_apply]
    rw [h0, v_carayolLocFieldIncl_of_isSplit hstar₁]; exact hm.2.2.1
  · have h1 : (M.map (carayolLocFieldIncl d w₁)).val 1 1 - 1 = carayolLocFieldIncl d w₁ (M.val 1 1 - 1) := by
      simp [GeneralLinearGroup.map_apply]
    rw [h1, v_carayolLocFieldIncl_of_isSplit hstar₁]; exact hm.2.2.2

private lemma carayolSimilUt_doubleCoset_props {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (isDual : Bool) :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let g_Ut := carayolSimilUtElem w₁ φ₁ isDual
    let rep := carayolSimilUtRep w₁ φ₁ isDual
    (∀ p, rep p ∈ DoubleCoset.doubleCoset g_Ut (K' : Set (carayolSimilAdelic D d)) K') ∧
    (Function.Injective fun p ↦ (rep p : carayolSimilAdelic D d ⧸ K')) ∧
    (∀ k ∈ K', ∃ p, (rep p : carayolSimilAdelic D d ⧸ K') = ((k * g_Ut : carayolSimilAdelic D d) : _)) := by
  intro K' g_Ut rep
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  have hmem (p : New.ResField v₁ × New.ResField v₁) :
      rep p ∈ DoubleCoset.doubleCoset g_Ut (K' : Set (carayolSimilAdelic D d)) K' := by
    let b : New.LocField v₁ :=
      (localResSec v₁ p.1 : New.LocField v₁) + ϖ.val * (localResSec v₁ p.2 : New.LocField v₁)
    let M_uni := if isDual then localLowerUniGL (ϖ.val * b) else localUpperUniGL b
    have hM_det : M_uni.val.det = 1 := by
      cases isDual <;> simp [M_uni, localUpperUniGL, localLowerUniGL]
    have hb_le : Valued.v b ≤ 1 := Valued.v.map_add_le (localResSec v₁ p.1).prop
      (by rw [map_mul]; exact mul_le_one' (v_unif_lt_one v₁).le (localResSec v₁ p.2).prop)
    have hwb_lt : Valued.v (ϖ.val * b) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_unif_lt_one v₁) hb_le
    have hM_pro : M_uni ∈ New.proIwahori := by
      cases isDual
      · exact (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
          simp [M_uni, localUpperUniGL, hb_le], by simp [M_uni, localUpperUniGL],
          by simp [M_uni, localUpperUniGL], by simp [M_uni, localUpperUniGL]⟩
      · exact (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
          [simp [M_uni, localLowerUniGL]; simp [M_uni, localLowerUniGL];
           (simp only [M_uni, localLowerUniGL]; exact hwb_lt.le); simp [M_uni, localLowerUniGL]],
          by simpa [M_uni, localLowerUniGL] using hwb_lt,
          by simp [M_uni, localLowerUniGL], by simp [M_uni, localLowerUniGL]⟩
    refine DoubleCoset.mem_doubleCoset.mpr ⟨_, d1_proIwahori_mem w₁ hstar₁ φ₁ hK₀_v₁ hM_pro hM_det,
      1, K'.one_mem, ?_⟩
    rw [mul_one]; apply Subtype.ext; apply Units.ext
    dsimp only [rep, carayolSimilUtRep, g_Ut, carayolSimilUtElem, carayolD1ToSimil,
      carayolQuatInclAdelic, Subgroup.coe_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
    change carayolQuatInclRing D (cmCompositum F d) _ =
      carayolQuatInclRing D (cmCompositum F d) _ * carayolQuatInclRing D (cmCompositum F d) _
    rw [← map_mul, ← Units.val_mul, ← (D.singleQuatUnit v₁).map_mul, ← map_mul]
    congr 4; cases isDual <;> rfl
  have hinj : Function.Injective fun p ↦ (rep p : carayolSimilAdelic D d ⧸ K') := fun p₁ p₂ hq ↦ by
    have hpro : carayolSimilLocalMatrixAt w₁ φ₁ ((rep p₁)⁻¹ * rep p₂) ∈ New.proIwahori :=
      (QuotientGroup.eq.mp hq).2
    dsimp only [rep, carayolSimilUtRep] at hpro
    rw [map_mul, map_inv,
      carayolSimilLocalMatrixAt_d1_single w₁ φ₁ _ (repUtMat_det _ isDual p₁),
      carayolSimilLocalMatrixAt_d1_single w₁ φ₁ _ (repUtMat_det _ isDual p₂),
      ← (GeneralLinearGroup.map (carayolLocFieldIncl d w₁)).map_inv,
      ← (GeneralLinearGroup.map (carayolLocFieldIncl d w₁)).map_mul] at hpro
    have hm := (proIwahori_iff_local _).mp hpro
    refine localResSec_pair_inj isDual ?_
    have hdiag (a b : (New.LocField v₁)ˣ) : (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
      inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    cases isDual
    · have h01 : Valued.v (((repUtMat v₁ false p₁)⁻¹ * repUtMat v₁ false p₂).val 0 1) ≤ 1 := by
        have h := hm.1 0 1
        rwa [GeneralLinearGroup.map_apply, v_carayolLocFieldIncl_of_isSplit hstar₁] at h
      have hmat01 : ((repUtMat v₁ false p₁)⁻¹ * repUtMat v₁ false p₂).val 0 1 =
          ϖ.val⁻¹ * ϖ.val⁻¹ * (((localResSec v₁ p₂.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₂.2) -
            ((localResSec v₁ p₁.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₁.2)) := by
        rw [repUtMat, repUtMat]; simp only [Bool.false_eq_true, ↓reduceIte, _root_.mul_inv_rev,
          hdiag, Units.val_mul, localUpperUniGL]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]; ring
      rw [hmat01] at h01; exact h01
    · have h10 : Valued.v (((repUtMat v₁ true p₁)⁻¹ * repUtMat v₁ true p₂).val 1 0) < 1 := by
        have h := hm.2.1
        rwa [GeneralLinearGroup.map_apply, v_carayolLocFieldIncl_of_isSplit hstar₁] at h
      have hmat10 : ((repUtMat v₁ true p₁)⁻¹ * repUtMat v₁ true p₂).val 1 0 =
          ϖ.val⁻¹ * (((localResSec v₁ p₂.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₂.2) -
            ((localResSec v₁ p₁.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₁.2)) := by
        rw [repUtMat, repUtMat]; simp only [↓reduceIte, _root_.mul_inv_rev, hdiag,
          Units.val_mul, localLowerUniGL]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]; field_simp [ϖ.ne_zero]; ring
      rw [hmat10] at h10; exact h10
  have hcover : ∀ k ∈ K', ∃ p, (rep p : carayolSimilAdelic D d ⧸ K') =
      ((k * g_Ut : carayolSimilAdelic D d) : _) := fun k hk ↦ by
    obtain ⟨e_k, q_k, he_k, -, hk_eq⟩ := carayolGPrimeNeat_factor hNeat₀ hk.1
    let M_k := Units.map φ₁.toMonoidHom (D.evalAt v₁ q_k)
    let incl := carayolLocFieldIncl d w₁
    have hloc_k : (carayolSimilLocalMatrixAt w₁ φ₁ k).val = e_k.val w₁ • M_k.val.map incl := by
      change (carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁ k.val.val)) = _
      simp only [hk_eq, Units.val_mul, Units.coe_map, map_mul]
      have hcm_e : carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
          ((carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k.val)) = e_k.val w₁ • 1 := by
        have hce : carayolEvalAtE D (cmCompositum F d) w₁
            ((carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k.val) = ⟨e_k.val w₁, 0, 0, 0⟩ :=
          QuaternionAlgebra.ext rfl rfl rfl rfl
        rw [hce, carayolLocalAlgHomAt_smul]
      have hq_e : carayolEvalAtE D (cmCompositum F d) w₁
          (carayolQuatInclAdelic D (cmCompositum F d) q_k).val =
          carayolLocalQuatIncl D d w₁ (D.evalAt v₁ q_k).val :=
        QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F _) rfl q_k.val.re)
          (New.adeleMap_apply (algebraMap F _) rfl q_k.val.imI)
          (New.adeleMap_apply (algebraMap F _) rfl q_k.val.imJ)
          (New.adeleMap_apply (algebraMap F _) rfl q_k.val.imK)
      rw [hcm_e, hq_e, carayolLocalAlgHomAt_localQuatIncl, smul_mul_assoc, one_mul]; rfl
    have hv_ek : Valued.v (e_k.val w₁) = 1 := New.mem_idelesUnitOff.mp he_k w₁ (Set.notMem_empty w₁)
    have hpro_k := (proIwahori_iff_local (carayolSimilLocalMatrixAt w₁ φ₁ k)).mp hk.2
    have hv_entry (i j : Fin 2) : Valued.v (M_k.val i j) =
        Valued.v ((carayolSimilLocalMatrixAt w₁ φ₁ k).val i j) := by
      rw [hloc_k, Matrix.smul_apply, smul_eq_mul, map_mul, hv_ek, one_mul, Matrix.map_apply,
        v_carayolLocFieldIncl_of_isSplit hstar₁]
    have hM_int (i j : Fin 2) : Valued.v (M_k.val i j) ≤ 1 := (hv_entry i j).symm ▸ hpro_k.1 i j
    have hM_10 : Valued.v (M_k.val 1 0) < 1 := (hv_entry 1 0).symm ▸ hpro_k.2.1
    have hM_00 : Valued.v (M_k.val 0 0) = 1 :=
      (hv_entry 0 0).trans (val_unit_of_sub_lt_one_loc hpro_k.2.2.1)
    have hM_11 : Valued.v (M_k.val 1 1) = 1 :=
      (hv_entry 1 1).trans (val_unit_of_sub_lt_one_loc hpro_k.2.2.2)
    obtain ⟨p, hp_pro⟩ := utMat_cover isDual hM_int hM_10 hM_00 hM_11
    let M_ut := if isDual then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹]
    let U_mat := (repUtMat v₁ isDual p)⁻¹ * M_k * M_ut * M_k⁻¹
    have hU_det : U_mat.val.det = 1 := by
      have hMk_det : M_k.val.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse (Units.inv_mul M_k)).ne_zero
      have hinv (A : GL (Fin 2) (New.LocField v₁)) (hA : A.val.det ≠ 0) : (A⁻¹).val.det = (A.val.det)⁻¹ :=
        (mul_eq_one_iff_eq_inv₀ hA).mp <| by
          rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      have hrep_ne : (repUtMat v₁ isDual p).val.det ≠ 0 := by rw [repUtMat_det]; exact one_ne_zero
      have hMut_det : M_ut.val.det = 1 := by cases isDual <;> simp [M_ut]
      simp only [U_mat, Units.val_mul, Matrix.det_mul, hinv (repUtMat v₁ isDual p) hrep_ne,
        repUtMat_det, hMut_det, hinv M_k hMk_det]
      field_simp [hMk_det]
    let u_diff := carayolD1ToSimil d ⟨D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom U_mat),
      singleQuatUnit_mem_normOne D v₁ φ₁ hU_det⟩
    have hu_mem : u_diff ∈ K' := d1_proIwahori_mem w₁ hstar₁ φ₁ hK₀_v₁ hp_pro hU_det
    have heq_prod : (rep p)⁻¹ * (k * g_Ut) * k⁻¹ = u_diff := by
      apply Subtype.ext; apply Units.ext
      have hcomm : ∀ q : D.QuatAdelic,
          Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k *
              carayolQuatInclAdelic D (cmCompositum F d) q =
            carayolQuatInclAdelic D (cmCompositum F d) q *
              Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k :=
        fun q ↦ (cmIncl_comm_quatIncl e_k q).symm
      have hk_inv : k.val⁻¹ = (carayolQuatInclAdelic D (cmCompositum F d) q_k)⁻¹ *
          (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k)⁻¹ := by
        rw [hk_eq, _root_.mul_inv_rev]
      have h_u : (rep p)⁻¹.val * (k.val * g_Ut.val) * k.val⁻¹ =
          carayolQuatInclAdelic D (cmCompositum F d)
            ((D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (repUtMat v₁ isDual p)))⁻¹ *
            (q_k * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M_ut) * q_k⁻¹)) := by
        let q_mut := D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M_ut)
        let eU := Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_k
        let qU := carayolQuatInclAdelic D (cmCompositum F d) q_k
        let q_mU := carayolQuatInclAdelic D (cmCompositum F d) q_mut
        have hg_ut_val : g_Ut.val = q_mU := by cases isDual <;> rfl
        have hrep_val : (rep p)⁻¹.val = (carayolQuatInclAdelic D (cmCompositum F d)
            (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (repUtMat v₁ isDual p))))⁻¹ := rfl
        have hkg : k.val * g_Ut.val * k.val⁻¹ =
            carayolQuatInclAdelic D (cmCompositum F d) (q_k * q_mut * q_k⁻¹) := calc
          k.val * g_Ut.val * k.val⁻¹
              = (eU * qU) * q_mU * (qU⁻¹ * eU⁻¹) := by rw [hk_inv, hk_eq, hg_ut_val]
          _ = (eU * (qU * q_mU)) * (qU⁻¹ * eU⁻¹) := by simp only [mul_assoc]
          _ = ((qU * q_mU) * eU) * (qU⁻¹ * eU⁻¹) := by
              rw [show qU * q_mU = carayolQuatInclAdelic D (cmCompositum F d) (q_k * q_mut) from
                (map_mul _ _ _).symm, ← hcomm (q_k * q_mut)]
          _ = (qU * q_mU) * (eU * qU⁻¹) * eU⁻¹ := by simp only [mul_assoc]
          _ = (qU * q_mU) * (qU⁻¹ * eU) * eU⁻¹ := by
              rw [show qU⁻¹ = carayolQuatInclAdelic D (cmCompositum F d) q_k⁻¹ from
                (map_inv _ _).symm, ← hcomm q_k⁻¹]
          _ = (qU * q_mU * qU⁻¹) * (eU * eU⁻¹) := by simp only [mul_assoc]
          _ = carayolQuatInclAdelic D (cmCompositum F d) (q_k * q_mut * q_k⁻¹) := by
              rw [mul_inv_cancel, mul_one, ← map_inv, ← map_mul, ← map_mul]
        rw [show (rep p)⁻¹.val * (k.val * g_Ut.val) * k.val⁻¹ =
            (rep p)⁻¹.val * (k.val * g_Ut.val * k.val⁻¹) by group, hkg, hrep_val, ← map_inv, ← map_mul]
      have hq_eq : (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (repUtMat v₁ isDual p)))⁻¹ *
          (q_k * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M_ut) * q_k⁻¹) =
          D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom U_mat) := quatAdelic_ext_ut fun u ↦ by
        rcases eq_or_ne u v₁ with rfl | hu
        · simp only [map_mul, map_inv, evalAt_singleQuat_self, U_mat, M_k]
          apply Units.ext; apply φ₁.injective
          simp [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, φ₁.apply_symm_apply, mul_assoc]
        · simp only [map_mul, map_inv, evalAt_singleQuat_ne hu, inv_one, mul_one, mul_inv_cancel]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact congrArg Units.val (h_u.trans (congrArg (carayolQuatInclAdelic D (cmCompositum F d)) hq_eq))
    refine ⟨p, QuotientGroup.eq.mpr ?_⟩
    rw [show (rep p)⁻¹ * (k * g_Ut) = ((rep p)⁻¹ * (k * g_Ut) * k⁻¹) * k by group, heq_prod]
    exact K'.mul_mem hu_mem hk
  exact ⟨hmem, hinj, hcover⟩

theorem gPrimeUt_eq_sum {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    (isDual : Bool) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype (New.ResField (w₁.below F))] :
    let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
    let g_Ut := carayolSimilUtElem w₁ φ₁ isDual
    let rep := carayolSimilUtRep w₁ φ₁ isDual
    IsHeckeRightBalancedG' K' Finset.univ (fun _ ↦ (1 : ℂ)) rep ∧
    ∀ (f : UpperHalfPlane → carayolSimilAdelic D d → V),
      (∀ u ∈ K', ∀ z g, f z (g * u) = f z g) →
      ∀ z g, gPrimeHeckeOp g_Ut K' (f z) g = ∑ p : New.ResField (w₁.below F) × New.ResField (w₁.below F),
        f z (g * rep p) := by
  intro K' g_Ut rep
  have : Finite (DecompQuotient K' K' g_Ut) := finite_decompQuotient_gPrime D 𝒪 d
    (isOpen_carayolSimilProIwahoriAt w₁ φ₁ hKo) (carayolGPrimeNeatLevel_of_le inf_le_left hNeat₀) g_Ut
  let : Fintype (DecompQuotient K' K' g_Ut) := Fintype.ofFinite _
  obtain ⟨hmem, hinj, hcover⟩ := carayolSimilUt_doubleCoset_props 𝒪 w₁ hstar₁ φ₁ hNeat₀ hK₀_v₁ isDual
  obtain ⟨ψ, hψ⟩ := doubleCoset_bijection_of_cover K' g_Ut rep hmem hinj hcover
  refine ⟨fun u hu ↦ ?_, fun f hfK z g ↦ ?_⟩
  · choose σ hσ using fun p : New.ResField (w₁.below F) × New.ResField (w₁.below F) ↦
      show ∃ p', (rep p')⁻¹ * (u * rep p) ∈ K' by
        obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp (hmem p)
        obtain ⟨p', hp'⟩ := hcover _ (K'.mul_mem hu hk₁)
        refine ⟨p', QuotientGroup.eq.mp (hp'.trans ?_)⟩
        rw [QuotientGroup.eq]; dsimp only [rep, g_Ut, K'] at heq ⊢
        rw [heq, show (u * k₁ * g_Ut)⁻¹ * (u * (k₁ * g_Ut * k₂)) = k₂ by group]; exact hk₂
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp fun p₁ p₂ h12 ↦ hinj <|
      QuotientGroup.eq.mpr <| by
        rw [show (rep p₁)⁻¹ * rep p₂ = ((rep (σ p₁))⁻¹ * (u * rep p₁))⁻¹ * ((rep (σ p₁))⁻¹ * (u * rep p₂)) by group]
        exact K'.mul_mem (K'.inv_mem (hσ p₁)) (h12 ▸ hσ p₂)),
      fun p _ ↦ ⟨Finset.mem_univ _, rfl, _, hσ p, by dsimp [Equiv.ofBijective]; group⟩⟩
  · rw [gPrimeHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
    refine Fintype.sum_bijective ψ ψ.bijective _ _ fun w ↦ ?_
    have hu : (rep (ψ w))⁻¹ * ((w.out : carayolSimilAdelic D d) * g_Ut) ∈ K' := QuotientGroup.eq.mp (hψ w)
    change f z (g * ((w.out : carayolSimilAdelic D d) * g_Ut)) = f z (g * rep (ψ w))
    rw [show (w.out : carayolSimilAdelic D d) * g_Ut = rep (ψ w) * ((rep (ψ w))⁻¹ * ((w.out : _) * g_Ut)) by group,
      ← mul_assoc, hfK _ hu]

end UtDoubleCosetSum

end Lib.HilbertGalois.Carayol
