module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Auxiliary splitting elements and nonzero reduction kernel lemmas

Proves `exists_cw_and_ew` (`c_w, e_w` over `𝓞 E` splitting at `w`),
`locInt_mul_carayolSelfDualLocal`, and `carayol_arc_cw_ker_mem_sectionMap`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule IsLocalRing
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Ker0Aux

/-- Given split `w : New.FinPlace E` and `ker ρ₀_k = w.asIdeal`, constructs `c_w, e_w : 𝓞 E` with
`c_w ≠ 0`, `ρ₀_k c_w = 0`, `ρ₀_k e_w = 1`, `v_w(c_w) = v_w(ϖ_w)`, and `c_w ∣ e_w` locally at all `w' ≠ w`. -/
lemma exists_cw_and_ew {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {k : Type} [Field k] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* k) (hker_ρk : RingHom.ker ρ₀_k = w.asIdeal) :
    let E := cmCompositum F d;
    ∃ (c_w e_w : 𝓞 E),
      c_w ≠ 0 ∧ ρ₀_k c_w = 0 ∧ ρ₀_k e_w = 1 ∧
      Valued.v (algebraMap E (New.LocField w) (c_w : E)) = Valued.v (New.uniformizer w).val ∧
      ∀ w' : New.FinPlace E, w' ≠ w →
        ∃ (y z : 𝓞 E), y ∉ w'.asIdeal ∧ e_w * y = c_w * z := by
  let E := cmCompositum F d
  let vF := w.below F
  have hlt : vF.asIdeal ^ 2 < vF.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq ↦ ?_
    have h1 : vF.asIdeal * vF.asIdeal = vF.asIdeal * ⊤ := by
      rw [← Ideal.one_eq_top]; simpa [sq] using heq
    exact vF.isMaximal.ne_top (mul_left_cancel₀ vF.ne_bot h1)
  obtain ⟨π_v, hπ_mem, hπ_nmem⟩ := IsConcreteLE.exists_of_lt hlt
  have hπ_ne : π_v ≠ 0 := fun h0 ↦ hπ_nmem (by subst h0; exact Submodule.zero_mem _)
  let c_w : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) π_v
  have hc_ne : c_w ≠ 0 :=
    mt (map_eq_zero_iff (algebraMap (𝓞 F) (𝓞 E)) (FaithfulSMul.algebraMap_injective _ _)).mp hπ_ne
  have hv_π : vF.intValuation π_v = WithZero.exp (-1 : ℤ) := by
    have hle1 : vF.intValuation π_v ≤ WithZero.exp (-1 : ℤ) :=
      (vF.intValuation_le_pow_iff_mem π_v 1).mpr (by simpa using hπ_mem)
    have hnle2 : ¬ (vF.intValuation π_v ≤ WithZero.exp (-2 : ℤ)) := fun h ↦
      hπ_nmem ((vF.intValuation_le_pow_iff_mem π_v 2).mp (by simpa using h))
    have hne0 : vF.intValuation π_v ≠ 0 := vF.intValuation_ne_zero' ⟨π_v, mem_nonZeroDivisors_of_ne_zero hπ_ne⟩
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hn] at hle1 hnle2 ⊢
    have hn1 : Multiplicative.toAdd n ≤ -1 := WithZero.coe_le_coe.mp hle1
    have hn2 : ¬ (Multiplicative.toAdd n ≤ -2) := fun h ↦ hnle2 (WithZero.coe_le_coe.mpr h)
    have hm : Multiplicative.toAdd n = -1 := by omega
    rw [show n = Multiplicative.ofAdd (-1 : ℤ) from by simpa using congrArg Multiplicative.ofAdd hm]; rfl
  have hv_cw : Valued.v (algebraMap E (New.LocField w) (c_w : E)) = Valued.v (New.uniformizer w).val := by
    have hincl : carayolLocFieldIncl d w (algebraMap F (New.LocField vF) (π_v : F)) =
        algebraMap E (New.LocField w) (c_w : E) := by
      change carayolLocFieldIncl d w (algebraMap F (New.LocField (w.below F)) (π_v : F)) =
        algebraMap E (New.LocField w) (algebraMap F E (π_v : F))
      exact carayolLocFieldIncl_algebraMap d w (π_v : F)
    rw [← hincl, v_carayolLocFieldIncl_of_isSplit hstar, New.v_algebraMap_eq_intValuation, hv_π,
      New.v_uniformizer]
  have hc_w_mem : c_w ∈ w.asIdeal := by
    rw [← w.intValuation_lt_one_iff_mem, ← New.v_algebraMap_eq_intValuation c_w, hv_cw, New.v_uniformizer]
    change (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < WithZero.exp 0
    rw [WithZero.exp_lt_exp]; omega
  have hc_w_nmem2 : c_w ∉ w.asIdeal ^ 2 := fun h ↦ by
    have hle := (w.intValuation_le_pow_iff_mem c_w 2).mpr h
    rw [← New.v_algebraMap_eq_intValuation c_w, hv_cw, New.v_uniformizer] at hle
    exact (not_le.mpr (by
      change (WithZero.exp (-2 : ℤ) : WithZero (Multiplicative ℤ)) < WithZero.exp (-1 : ℤ)
      rw [WithZero.exp_lt_exp]; omega)) hle
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hc_w_mem)
  have hB_nle : ¬ B ≤ w.asIdeal := fun hle ↦ hc_w_nmem2 <| by
    have h1 : Ideal.span {c_w} ≤ w.asIdeal ^ 2 := by
      rw [hB, sq]; exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).mp h1
  have hcop_B : w.asIdeal ⊔ B = ⊤ := by
    by_contra hne
    exact hB_nle (le_sup_right.trans (w.isMaximal.eq_of_le hne le_sup_left).symm.le)
  obtain ⟨y₀, hy₀, e_w, he_w, hy_sum⟩ :=
    Submodule.mem_sup.mp (show (1 : 𝓞 E) ∈ w.asIdeal ⊔ B from hcop_B.ge Submodule.mem_top)
  refine ⟨c_w, e_w, hc_ne, (RingHom.mem_ker.mp (hker_ρk.symm ▸ hc_w_mem)), ?_, hv_cw, fun w' hw' ↦ ?_⟩
  · have hsub : 1 - e_w = y₀ := by rw [← hy_sum]; abel
    have hker : ρ₀_k (1 - e_w) = 0 := RingHom.mem_ker.mp (hker_ρk.symm ▸ hsub ▸ hy₀)
    rw [map_sub, map_one, sub_eq_zero] at hker; exact hker.symm
  · have hnw : ¬ w.asIdeal ≤ w'.asIdeal := fun hle ↦ hw' <| IsDedekindDomain.HeightOneSpectrum.ext <|
      (w.isMaximal.eq_of_le w'.isMaximal.ne_top hle).symm
    obtain ⟨y, hy_w, hy_nw'⟩ := IsConcreteLE.not_le_iff_exists.mp hnw
    have hmem_span : e_w * y ∈ Ideal.span {c_w} := by
      rw [hB, mul_comm]; exact Ideal.mul_mem_mul he_w hy_w
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem_span
    exact ⟨y, z, hy_nw', by rw [hz, mul_comm]⟩

lemma locInt_mul_carayolSelfDualLocal {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d))
    (c : New.LocInt w) {x : carayolLocalAlg D (cmCompositum F d) w}
    (hx : x ∈ carayolSelfDualLocal 𝒪 d α Q b w) :
    algebraMap (New.LocField w) (carayolLocalAlg D (cmCompositum F d) w) c.val * x ∈
      carayolSelfDualLocal 𝒪 d α Q b w := by
  rw [Algebra.commutes]
  exact carayolSelfDualLocal_mul_right 𝒪 d α Q b w hx (Subring.subset_closure (Or.inl ⟨c, rfl⟩))

lemma carayol_cw_ker_mem_sectionMap {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (hα_herm : carayolStar α.val = α.val)
    (Q : Finset ℕ) (b : ℕ → ℤ)
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    {q₁₁ : 𝒪.carrier}
    (hq11_w : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v (carayolEvalAtE D (cmCompositum F d) w
      (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₁.val))) r c -
      if r = 0 ∧ c = 0 then 1 else 0) < 1)
    {c_w e_w : 𝓞 (cmCompositum F d)} (hc_ne : c_w ≠ 0)
    (hv_cw : Valued.v (algebraMap (cmCompositum F d) (New.LocField w) (c_w : cmCompositum F d)) =
      Valued.v (New.uniformizer w).val)
    (hew_off : ∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w →
      ∃ (y z : 𝓞 (cmCompositum F d)), y ∉ w'.asIdeal ∧ e_w * y = c_w * z)
    (s_m : carayolAdelicAlg D (cmCompositum F d))
    (hc_mem : carayolCMInclAdelic D (cmCompositum F d)
      (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c_w : cmCompositum F d)) * s_m ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b) :
    let E := cmCompositum F d;
    let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b;
    let u' := carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E)) *
      (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val) * s_m);
    (QuotientAddGroup.mk u' : carayolAdelicAlg D E ⧸ ℳ) ∈
      Set.range (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w) := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  let ϖ := (New.uniformizer w).val
  let u' := carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E)) *
    (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val) * s_m)
  have hM_u' : ∀ i j : Fin 2, ϖ *
      carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (carayolCMInclAdelic D E
        (algebraMap E (New.𝔸f E) (e_w : E)) * s_m)) i j ∈ New.LocInt w := by
    have hdiv : ϖ * (algebraMap E (New.LocField w) (c_w : E))⁻¹ ∈ New.LocInt w := by
      rw [New.mem_LocInt, map_mul, map_inv₀, hv_cw, mul_inv_cancel₀
        ((Valued.v.ne_zero_iff).mpr (New.uniformizer w).ne_zero)]
    have hcm_int : ∀ i j : Fin 2, carayolSplitMatIso d w φ_v (carayolEvalAtE D E w
        (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_w : E)) * s_m)) i j ∈ New.LocInt w := by
      have hm_w := hc_mem w
      simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte] at hm_w
      exact (hφ_w _).mp hm_w
    have hew_int : algebraMap E (New.LocField w) (e_w : E) ∈ New.LocInt w :=
      New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one e_w)
    have hc_ne_loc : algebraMap E (New.LocField w) (c_w : E) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap E (New.LocField w)).injective).mpr (by exact_mod_cast hc_ne)
    have hdiag (a : 𝓞 E) (i j : Fin 2) :
        carayolSplitMatIso d w φ_v (carayolEvalAtE D E w
          (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (a : E)) * s_m)) i j =
        algebraMap E (New.LocField w) (a : E) *
          carayolSplitMatIso d w φ_v (carayolEvalAtE D E w s_m) i j := by
      rw [RingHom.map_mul, map_mul]
      have h1 : carayolEvalAtE D E w (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (a : E))) =
          algebraMap (New.LocField w) (carayolLocalAlg D E w) (algebraMap E (New.LocField w) (a : E)) :=
        QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
      rw [h1, (carayolSplitMatIso d w φ_v).commutes, Matrix.algebraMap_eq_diagonal]
      simp [Matrix.diagonal_mul]
    intro i j; rw [hdiag e_w]
    have hprod : ϖ * (algebraMap E (New.LocField w) (e_w : E) *
          carayolSplitMatIso d w φ_v (carayolEvalAtE D E w s_m) i j) =
        algebraMap E (New.LocField w) (e_w : E) *
          ((ϖ * (algebraMap E (New.LocField w) (c_w : E))⁻¹) *
            (algebraMap E (New.LocField w) (c_w : E) *
              carayolSplitMatIso d w φ_v (carayolEvalAtE D E w s_m) i j)) := by
      field_simp [hc_ne_loc]
    rw [hprod, ← hdiag c_w]; exact mul_mem hew_int (mul_mem hdiv (hcm_int i j))
  let s_e := carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E)) * s_m
  let M_u := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w s_e)
  let v_w : Fin 2 → New.ResField w := fun j ↦ IsLocalRing.residue (New.LocInt w) ⟨ϖ * M_u 0 j, hM_u' 0 j⟩
  let raw_v := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
    !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0])
  have hu'_eq : u' = carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val) * s_e := by
    dsimp only [u', s_e]
    refine carayolAdelicAlg_ext fun w' ↦ ?_
    simp only [RingHom.map_mul]
    have hce : carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E))) =
        algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (e_w : E)) :=
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
    rw [hce, ← mul_assoc, Algebra.commutes _ (carayolEvalAtE D E w' _), mul_assoc]
  have hdiff : u' - raw_v ∈ ℳ := fun w' ↦ by
    by_cases hw' : w' = w
    · rcases hw'.symm with rfl
      rw [hu'_eq]; simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_sub, RingHom.map_mul, raw_v]
      change _ ∈ localCarayolOrder 𝒪 d w
      rw [carayolEvalAtE_singleAdd_same, hφ_w, map_sub, map_mul, AlgEquiv.apply_symm_apply]
      let M_q := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val)))
      let E₀₀ : Matrix (Fin 2) (Fin 2) (New.LocField w) := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
      intro i j
      have h1 (k_i : Fin 2) : (M_q - E₀₀) i k_i * M_u k_i j ∈ New.LocInt w := by
        have hq' : ϖ⁻¹ * (M_q - E₀₀) i k_i ∈ New.LocInt w :=
          New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr (hq11_w i k_i))
        rw [show (M_q - E₀₀) i k_i * M_u k_i j = (ϖ⁻¹ * (M_q - E₀₀) i k_i) * (ϖ * M_u k_i j) by
          rw [mul_comm ϖ⁻¹, mul_assoc ((M_q - E₀₀) i k_i), ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ (New.uniformizer w).ne_zero, one_mul]]
        exact mul_mem hq' (hM_u' k_i j)
      have h2 : (E₀₀ * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j ∈ New.LocInt w := by
        fin_cases i
        · have he_row : (E₀₀ * M_u) 0 j = M_u 0 j := by simp [E₀₀, Matrix.mul_apply]
          have hres_j : IsLocalRing.residue (New.LocInt w) (⟨ϖ * M_u 0 j, hM_u' 0 j⟩ - resLift w (v_w j)) = 0 := by
            rw [map_sub, residue_resLift]; exact sub_self _
          have hdiv := New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr ((residue_locInt_eq_zero_iff w _).mp hres_j))
          have hsub_eq : (E₀₀ * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) 0 j =
              ϖ⁻¹ * (⟨ϖ * M_u 0 j, hM_u' 0 j⟩ - resLift w (v_w j)).val := by
            rw [Matrix.sub_apply, he_row]
            fin_cases j <;> simp [mul_sub, ← mul_assoc] <;> rw [inv_mul_cancel₀ (New.uniformizer w).ne_zero, one_mul]
          change (E₀₀ * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) 0 j ∈ New.LocInt w; rwa [hsub_eq]
        · simp [E₀₀, Matrix.mul_apply]; fin_cases j <;> exact zero_mem _
      have heq_mat : (M_q * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j =
          ∑ k_i : Fin 2, (M_q - E₀₀) i k_i * M_u k_i j +
            (E₀₀ * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j := by
        simp [Matrix.mul_apply, sub_mul]
      change (M_q * M_u - !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j ∈ New.LocInt w
      rw [heq_mat]; exact add_mem (sum_mem fun k_i _ ↦ h1 k_i) h2
    · dsimp only [raw_v]; rw [RingHom.map_sub, carayolEvalAtE_singleAdd_ne hw', sub_zero]
      obtain ⟨y_off, z_off, hy_nmem, hyz_eq⟩ := hew_off w' hw'
      have hy_val : Valued.v (algebraMap E (New.LocField w') (y_off : E)) = 1 := by
        rw [New.v_algebraMap_eq_intValuation]
        exact le_antisymm (w'.intValuation_le_one y_off) (not_lt.mp ((w'.intValuation_lt_one_iff_mem y_off).not.mpr hy_nmem))
      have hy_inv_mem : (algebraMap E (New.LocField w') (y_off : E))⁻¹ ∈ New.LocInt w' := by
        rw [New.mem_LocInt, map_inv₀, hy_val, inv_one]
      let r_off : New.LocInt w' := ⟨algebraMap E (New.LocField w') (z_off : E) *
          (algebraMap E (New.LocField w') (y_off : E))⁻¹,
        mul_mem (New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w'.intValuation_le_one z_off)) hy_inv_mem⟩
      have hy_ne0 : algebraMap E (New.LocField w') (y_off : E) ≠ 0 :=
        (Valued.v.ne_zero_iff).mp (by rw [hy_val]; exact one_ne_zero)
      have hew_eq : algebraMap E (New.LocField w') (e_w : E) =
          r_off.val * algebraMap E (New.LocField w') (c_w : E) := by
        have hmul_y : algebraMap E (New.LocField w') (e_w : E) * algebraMap E (New.LocField w') (y_off : E) =
            algebraMap E (New.LocField w') (c_w : E) * algebraMap E (New.LocField w') (z_off : E) := by
          norm_cast; rw [← map_mul, ← map_mul, hyz_eq]
        dsimp only [r_off]
        calc algebraMap E (New.LocField w') (e_w : E)
            = (algebraMap E (New.LocField w') (e_w : E) * algebraMap E (New.LocField w') (y_off : E)) *
                (algebraMap E (New.LocField w') (y_off : E))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hy_ne0, mul_one]
          _ = (algebraMap E (New.LocField w') (z_off : E) * (algebraMap E (New.LocField w') (y_off : E))⁻¹) *
                algebraMap E (New.LocField w') (c_w : E) := by
              rw [hmul_y]; ring
      have hu'_eval : carayolEvalAtE D E w' u' =
          algebraMap (New.LocField w') (carayolLocalAlg D E w') r_off.val *
            (carayolEvalAtE D E w' (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val)) *
              carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_w : E)) * s_m)) := by
        dsimp only [u']; rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]
        have hcew : carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E))) =
            algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (e_w : E)) :=
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
        have hccw : carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_w : E))) =
            algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (c_w : E)) :=
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
        have h1 := congrArg (algebraMap (New.LocField w') (carayolLocalAlg D E w')) hew_eq
        dsimp only [r_off] at h1
        rw [map_mul, map_mul] at h1
        rw [hcew, RingHom.map_mul, hccw, h1]
        rw [mul_assoc (_ * _), ← mul_assoc (algebraMap _ _ (algebraMap E (New.LocField w') (c_w : E))),
          Algebra.commutes _ (carayolEvalAtE D E w' _)]
        simp only [mul_assoc]
      rw [hu'_eval]
      have hq_mem : carayolEvalAtE D E w' (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val)) *
          carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_w : E)) * s_m) ∈
          carayolSelfDualLocal 𝒪 d α Q b w' := by
        rw [← RingHom.map_mul]
        exact carayolSelfDualAdelicLat_left_mul_order 𝒪 hα_herm hα_unit
          (Subring.subset_closure (Or.inr ⟨q₁₁.1, q₁₁.2, rfl⟩)) hc_mem w'
      exact locInt_mul_carayolSelfDualLocal 𝒪 α Q b w' r_off hq_mem
  exact ⟨v_w, (QuotientAddGroup.eq.mpr (by
    change -(u' : carayolAdelicAlg D E) + raw_v ∈ ℳ
    rw [show -(u' : carayolAdelicAlg D E) + raw_v = -(u' - raw_v) from by abel]; exact neg_mem hdiff)).symm⟩

end Ker0Aux

end Lib.HilbertGalois.Carayol
