module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors

/-!
# Morita section-map helpers

Pure adelic and `ResField w` helpers for `CarayolKugaSatoLocalEqAux`:
1. `carayolSplitSubmoduleEquiv_finrank` & `carayolSplitSubmoduleEquiv_sup_ker`
2. `carayolMoritaSectionMap_cmMul_F`
3. `carayolMoritaSectionMap_ann_raw` & `carayolMoritaSectionMap_q11_raw`
4. `diagEmb_quatMap_evalAt`
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule IsLocalRing
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SectionMapHelpers

lemma diagEmb_quatMap_evalAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (q : D.Carrier) :
    carayolEvalAtE D (cmCompositum F d) w
        (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q)) =
      carayolLocalQuatIncl D d w (quatMap (algebraMap F (New.LocField (w.below F))) q) := by
  rcases q with ⟨q0, q1, q2, q3⟩
  exact QuaternionAlgebra.ext
    (carayolLocFieldIncl_algebraMap d w q0).symm
    (carayolLocFieldIncl_algebraMap d w q1).symm
    (carayolLocFieldIncl_algebraMap d w q2).symm
    (carayolLocFieldIncl_algebraMap d w q3).symm

omit [NumberField.IsTotallyReal F] in
lemma carayolSplitSubmoduleEquiv_finrank {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_q : w.q = (w.below F).q)
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    Module.finrank (New.ResField w) (carayolSplitSubmoduleEquiv w hw_q A) =
      Module.finrank (New.ResField (w.below F)) A := by
  let u_v := w.below F
  let e_sub : carayolSplitSubmoduleEquiv w hw_q A ≃ A :=
    { toFun := fun v ↦ ⟨fun j ↦ (carayolSplitResEquiv w hw_q).symm (v.1 j), v.2⟩
      invFun := fun v ↦ ⟨fun j ↦ carayolSplitResEquiv w hw_q (v.1 j), by
        change (fun j ↦ (carayolSplitResEquiv w hw_q).symm (carayolSplitResEquiv w hw_q (v.1 j))) ∈ A
        simp [v.2]⟩
      left_inv := fun v ↦ Subtype.ext (funext fun j ↦ by simp)
      right_inv := fun v ↦ Subtype.ext (funext fun j ↦ by simp) }
  let : Fintype (New.ResField w) := Fintype.ofFinite _
  let : Fintype (New.ResField u_v) := Fintype.ofFinite _
  have hcard : Nat.card (carayolSplitSubmoduleEquiv w hw_q A) = Nat.card A := Nat.card_congr e_sub
  have h1 := Module.card_eq_pow_finrank (K := New.ResField w) (V := carayolSplitSubmoduleEquiv w hw_q A)
  have h2 := Module.card_eq_pow_finrank (K := New.ResField u_v) (V := A)
  simp only [← Nat.card_eq_fintype_card] at h1 h2
  rw [New.card_ResField w, hw_q] at h1
  rw [New.card_ResField u_v] at h2
  have hq_gt : 1 < u_v.q := by
    rw [← New.card_ResField u_v, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact Nat.pow_right_injective hq_gt (h1.symm.trans (hcard.trans h2))

omit [NumberField.IsTotallyReal F] in
lemma carayolSplitSubmoduleEquiv_sup_ker {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_q : w.q = (w.below F).q)
    (W_ker : Submodule (New.ResField w) (Fin 2 → New.ResField w))
    (A₁ A₂ W_x : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
    (hW_sub : W_x ≤ (carayolSplitSubmoduleEquiv w hw_q).symm W_ker)
    (hAW : A₁ ⊔ W_x = A₂ ⊔ W_x) :
    carayolSplitSubmoduleEquiv w hw_q A₁ ⊔ W_ker =
      carayolSplitSubmoduleEquiv w hw_q A₂ ⊔ W_ker := by
  have hequiv_sup (B₁ B₂ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
      carayolSplitSubmoduleEquiv w hw_q (B₁ ⊔ B₂) =
        carayolSplitSubmoduleEquiv w hw_q B₁ ⊔ carayolSplitSubmoduleEquiv w hw_q B₂ :=
    map_sup (carayolSplitSubmoduleEquiv w hw_q) B₁ B₂
  have hW_le : carayolSplitSubmoduleEquiv w hw_q W_x ≤ W_ker :=
    (carayolSplitSubmoduleEquiv w hw_q).apply_symm_apply W_ker ▸
      (carayolSplitSubmoduleEquiv w hw_q).monotone hW_sub
  calc carayolSplitSubmoduleEquiv w hw_q A₁ ⊔ W_ker
      = carayolSplitSubmoduleEquiv w hw_q A₁ ⊔ (carayolSplitSubmoduleEquiv w hw_q W_x ⊔ W_ker) := by
        rw [sup_eq_right.mpr hW_le]
    _ = (carayolSplitSubmoduleEquiv w hw_q A₁ ⊔ carayolSplitSubmoduleEquiv w hw_q W_x) ⊔ W_ker :=
        (sup_assoc _ _ _).symm
    _ = carayolSplitSubmoduleEquiv w hw_q (A₁ ⊔ W_x) ⊔ W_ker := by rw [← hequiv_sup]
    _ = carayolSplitSubmoduleEquiv w hw_q (A₂ ⊔ W_x) ⊔ W_ker := by rw [hAW]
    _ = (carayolSplitSubmoduleEquiv w hw_q A₂ ⊔ carayolSplitSubmoduleEquiv w hw_q W_x) ⊔ W_ker := by
        rw [hequiv_sup]
    _ = carayolSplitSubmoduleEquiv w hw_q A₂ ⊔ (carayolSplitSubmoduleEquiv w hw_q W_x ⊔ W_ker) :=
        sup_assoc _ _ _
    _ = carayolSplitSubmoduleEquiv w hw_q A₂ ⊔ W_ker := by rw [sup_eq_right.mpr hW_le]

lemma carayolMoritaSectionMap_cmMul_F {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (c : 𝓞 (cmCompositum F d)) (v_w : Fin 2 → New.ResField w) :
    let E := cmCompositum F d;
    let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b;
    let ϖ := (New.uniformizer w).val;
    let raw_v := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]);
    let c_bar : New.ResField w := IsLocalRing.residue (New.LocInt w)
      ⟨algebraMap E (New.LocField w) (c : E),
        New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one c)⟩;
    (QuotientAddGroup.mk (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E)) * raw_v) :
        carayolAdelicAlg D E ⧸ ℳ) =
      carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w (c_bar • v_w) := by
  intro E ℳ ϖ raw_v c_bar
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v (c_bar • v_w))
  apply QuotientAddGroup.eq.mpr; intro w'
  by_cases hw' : w' = w
  · rcases hw'.symm with rfl
    dsimp only [carayolMoritaSectionMapRaw]
    simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_add, RingHom.map_neg,
      RingHom.map_mul, raw_v, carayolEvalAtE_singleAdd_same]
    change _ ∈ localCarayolOrder 𝒪 d w
    rw [hφ_w, map_add, map_neg, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hcm : carayolEvalAtE D E w (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E))) =
        algebraMap (New.LocField w) (carayolLocalAlg D E w) (algebraMap E (New.LocField w) (c : E)) :=
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
    rw [hcm, (carayolSplitMatIso d w φ_v).commutes, Matrix.algebraMap_eq_diagonal]
    intro i j; fin_cases i
    · let c_int : New.LocInt w := ⟨algebraMap E (New.LocField w) (c : E),
        New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one c)⟩
      have hres0 : IsLocalRing.residue (New.LocInt w) (-(c_int * resLift w (v_w j)) + resLift w ((c_bar • v_w) j)) = 0 := by
        simp [c_bar, c_int, residue_resLift]
      have hdiv := New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr
        ((residue_locInt_eq_zero_iff w _).mp hres0))
      dsimp only
      let M_c : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        Matrix.diagonal (fun _ ↦ algebraMap E (New.LocField w) (c : E))
      have heq : (-(M_c * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) +
            !![ϖ⁻¹ * (resLift w ((c_bar • v_w) 0)).val, ϖ⁻¹ * (resLift w ((c_bar • v_w) 1)).val; 0, 0]) 0 j =
          ϖ⁻¹ * (-(c_int * resLift w (v_w j)) + resLift w ((c_bar • v_w) j)).val := by
        fin_cases j <;> simp [M_c, c_int] <;> ring
      change (-(M_c * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) +
        !![ϖ⁻¹ * (resLift w ((c_bar • v_w) 0)).val, ϖ⁻¹ * (resLift w ((c_bar • v_w) 1)).val; 0, 0]) 0 j ∈ New.LocInt w
      rwa [heq]
    · fin_cases j <;> simp
  · dsimp only [carayolMoritaSectionMapRaw]; simp [raw_v, carayolEvalAtE_singleAdd_ne hw']

lemma carayolMoritaSectionMap_ann_raw {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (v_w : Fin 2 → New.ResField w) (c : 𝓞 (cmCompositum F d)) (hc : c ∈ w.asIdeal) :
    let E := cmCompositum F d;
    let ϖ := (New.uniformizer w).val;
    let raw_v := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]);
    carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E)) * raw_v ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := fun w' ↦ by
  let E := cmCompositum F d; let ϖ := (New.uniformizer w).val
  by_cases hw' : w' = w
  · rcases hw'.symm with rfl
    simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_mul, carayolEvalAtE_singleAdd_same]
    change _ ∈ localCarayolOrder 𝒪 d w
    rw [hφ_w, map_mul, AlgEquiv.apply_symm_apply]
    have hcm : carayolEvalAtE D E w (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E))) =
        algebraMap (New.LocField w) (carayolLocalAlg D E w) (algebraMap E (New.LocField w) (c : E)) :=
      QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
    rw [hcm, (carayolSplitMatIso d w φ_v).commutes, Matrix.algebraMap_eq_diagonal]
    have hc_div : ϖ⁻¹ * algebraMap E (New.LocField w) (c : E) ∈ New.LocInt w :=
      New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr
        (by rw [New.v_algebraMap_eq_intValuation]; exact (w.intValuation_lt_one_iff_mem c).mpr hc))
    intro i j; fin_cases i
    · fin_cases j
      · convert mul_mem hc_div (resLift w (v_w 0)).2 using 1
        dsimp only; simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring
      · convert mul_mem hc_div (resLift w (v_w 1)).2 using 1
        dsimp only; simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring
    · fin_cases j <;> simp
  · simp [carayolEvalAtE_singleAdd_ne hw']

lemma carayolMoritaSectionMap_q11_raw {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    {q₁₁ : 𝒪.carrier}
    (hq₁₁ : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
      (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₁.val))) r c -
      if r = 0 ∧ c = 0 then 1 else 0) < 1)
    (v_w : Fin 2 → New.ResField w) :
    let E := cmCompositum F d;
    let ϖ := (New.uniformizer w).val;
    let raw_v := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]);
    QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val) * raw_v) =
      carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w v_w := by
  intro E ϖ raw_v; symm
  change QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w) = QuotientAddGroup.mk _
  apply QuotientAddGroup.eq.mpr; intro w'
  by_cases hw' : w' = w
  · rcases hw'.symm with rfl
    dsimp only [carayolMoritaSectionMapRaw]
    simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte, RingHom.map_add, RingHom.map_neg,
      RingHom.map_mul, raw_v, carayolEvalAtE_singleAdd_same]
    change _ ∈ localCarayolOrder 𝒪 d w
    rw [hφ_w, map_add, map_neg, map_mul, AlgEquiv.apply_symm_apply]
    let M_q := carayolSplitMatIso d w φ_v (carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) q₁₁.val)))
    let E₀₀ : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![1, 0; 0, 0]
    intro i j
    have h1 : ∀ k, (M_q - E₀₀) i k *
        (!![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] k j) ∈ New.LocInt w := fun k ↦ by
      have hqk : ϖ⁻¹ * (M_q - E₀₀) i k ∈ New.LocInt w := by
        refine New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr ?_)
        have h00 := hq₁₁ 0 0; have h01 := hq₁₁ 0 1; have h10 := hq₁₁ 1 0; have h11 := hq₁₁ 1 1
        fin_cases i <;> fin_cases k
        · simpa [E₀₀, M_q, E] using h00
        · simpa [E₀₀, M_q, E] using h01
        · simpa [E₀₀, M_q, E] using h10
        · simpa [E₀₀, M_q, E] using h11
      fin_cases k
      · have hmul : (M_q - E₀₀) i 0 * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] 0 j =
            (ϖ⁻¹ * (M_q - E₀₀) i 0) * (resLift w (v_w j)).val := by
          fin_cases j <;> simp [mul_assoc, mul_left_comm ϖ⁻¹]
        change (M_q - E₀₀) i 0 * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] 0 j ∈ New.LocInt w
        rw [hmul]; exact mul_mem hqk (resLift w (v_w j)).2
      · fin_cases j <;> simp
    have h_eq : (-!![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] +
          M_q * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j =
        ∑ k : Fin 2, (M_q - E₀₀) i k *
          !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] k j := by
      fin_cases i <;> fin_cases j <;> simp [E₀₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    change (-!![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0] +
      M_q * !![ϖ⁻¹ * (resLift w (v_w 0)).val, ϖ⁻¹ * (resLift w (v_w 1)).val; 0, 0]) i j ∈ New.LocInt w
    rw [h_eq]; exact sum_mem fun k _ ↦ h1 k
  · dsimp only [carayolMoritaSectionMapRaw]; simp [raw_v, carayolEvalAtE_singleAdd_ne hw']

end SectionMapHelpers

end Lib.HilbertGalois.Carayol
