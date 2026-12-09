module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolComplexBClassifyAux1
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Lib.HilbertGalois.Carayol.CarayolComplexBClassifyAux2
import Lib.HilbertGalois.Carayol.CarayolComplexBSignature
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-! # Classification of Complex Polarized `B`-Tori -/
@[expose] public section
noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder
namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section RealEquiv
private lemma carayolRealEmb_rat {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x y, carayolRealEmb F d e₀ (x + y) = carayolRealEmb F d e₀ x + carayolRealEmb F d e₀ y) ∧
    (∀ x y τ, carayolRealEmb F d e₀ (x * y) τ = carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ) ∧
    (∀ (q : ℚ) x, carayolRealEmb F d e₀ (q • x) = (q : ℝ) • carayolRealEmb F d e₀ x) := by
  classical refine ⟨fun x y ↦ funext fun τ ↦ ?_, fun x y τ ↦ ?_, fun q x ↦ funext fun τ ↦ ?_⟩
  · by_cases hτ : τ = τ₀; { subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.1 x y }; simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1 x y
  · by_cases hτ : τ = τ₀; { subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y }; simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y
  · have hq : q • x = (q : cmCompositum F d) • x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [Rat.smul_def]
    rw [hq]; by_cases hτ : τ = τ₀; { subst hτ; ext i j; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul, Complex.real_smul]; ring }
    ext i j; simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul, Complex.real_smul]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Builds `φ_ℝ : carayolComplexMatrix F ≃ₗ[ℝ] V` sending `carayolRealEmb F d e₀ a ↦ FB a v₀`
and intertwining left `B`-multiplication with `FB`. -/
theorem carayol_exists_real_equiv_B {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (hE_dim : Module.finrank F (cmCompositum F d) = 2)
    {V : Type} [New.FinComplexSpace V] (hV_dim : Module.finrank ℂ V = carayolAbelianDim F)
    (L : Submodule ℤ V) [New.IsFullRankLattice L] (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V))
    (v₀ : V) (hFB_surj_L : ∀ l ∈ L, ∃ b, FB b v₀ = l) :
    ∃ φ : carayolComplexMatrix F ≃ₗ[ℝ] V, (∀ a, φ (carayolRealEmb F d e₀ a) = FB a v₀) ∧
      (∀ a X, φ (fun τ ↦ carayolRealEmb F d e₀ a τ * X τ) = FB a (φ X)) := by
  classical let E := cmCompositum F d; let B := carayolAlg D E
  have hfinB : Module.finrank ℚ B = 8 * Module.finrank ℚ F := carayolAlg_finrank_rat D E hE_dim
  have : Module.Finite ℚ B := Module.finite_of_finrank_pos (by rw [hfinB]; exact mul_pos (by norm_num) Module.finrank_pos)
  let bB := Module.finBasis ℚ B; let v_emb : Fin (Module.finrank ℚ B) → carayolComplexMatrix F := fun i ↦ carayolRealEmb F d e₀ (bB i)
  have hreal := carayolRealEmb_rat hindef d e₀
  have h0 : carayolRealEmb F d e₀ 0 = 0 := by ext τ i j; by_cases hτ : τ = τ₀ <;> fin_cases i <;> fin_cases j <;> simp [carayolRealEmb, hτ, splitQuatToMat, ramQuatToMat]
  have hsum_emb (a : B) : carayolRealEmb F d e₀ a = ∑ i, (bB.repr a i : ℝ) • v_emb i := by
    conv_lhs => rw [← bB.sum_repr a]
    induction (Finset.univ : Finset (Fin (Module.finrank ℚ B))) using Finset.induction with
    | empty => simp [h0] | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hreal.1, hreal.2.2, ih]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v_emb) := by rw [← carayolRealEmb_span_top hindef 𝒪 d e₀]; refine Submodule.span_le.mpr ?_; rintro _ ⟨a, rfl⟩; rw [hsum_emb a]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfinX : Module.finrank ℝ (carayolComplexMatrix F) = 8 * Module.finrank ℚ F := by rw [← Module.finrank_mul_finrank ℝ ℂ (carayolComplexMatrix F), Complex.finrank_real_complex, carayolComplexMatrix_finrank_complex, carayolAbelianDim]; ring
  have hcard : Fintype.card (Fin (Module.finrank ℚ B)) = Module.finrank ℝ (carayolComplexMatrix F) := by rw [Fintype.card_fin, hfinB, hfinX]
  let bX := basisOfTopLeSpanOfCardEqFinrank v_emb hspan hcard; let φ_lin : carayolComplexMatrix F →ₗ[ℝ] V := bX.constr ℝ (fun i ↦ FB (bB i) v₀)
  have hFB_rat (q : ℚ) (w : V) : FB (algebraMap ℚ B q) w = (q : ℝ) • w := by
    let gQ := FB.comp (algebraMap ℚ B); have hZ (n : ℤ) (u : V) : gQ (n : ℚ) u = (n : ℝ) • u := by rw [map_intCast]; exact (Int.cast_smul_eq_zsmul ℝ n u).symm
    apply smul_right_injective V (show (q.den : ℝ) ≠ 0 by exact_mod_cast q.pos.ne'); dsimp only; change (q.den : ℝ) • gQ q w = _
    have h1 : (q.den : ℝ) • gQ q w = (gQ ((q.den : ℤ) : ℚ) * gQ q) w := by change _ = gQ ((q.den : ℤ) : ℚ) (gQ q w); rw [hZ q.den (gQ q w), Int.cast_natCast]
    have hq : ((q.den : ℤ) : ℚ) * q = ((q.num : ℤ) : ℚ) := by exact_mod_cast q.den_mul_eq_num
    rw [h1, ← map_mul, hq, hZ q.num w, smul_smul]; congr 1; exact_mod_cast q.den_mul_eq_num.symm
  have hmap (a : B) : φ_lin (carayolRealEmb F d e₀ a) = FB a v₀ := by
    have hbX (i) : bX i = v_emb i := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v_emb hspan hcard) i
    rw [hsum_emb a, map_sum]; conv_rhs => rw [← bB.sum_repr a, map_sum]; rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← hbX, Module.Basis.constr_basis, Algebra.smul_def, map_mul, mul_apply_eq_comp, hFB_rat]
  have hsurj : Function.Surjective φ_lin := LinearMap.range_eq_top.mp <| eq_top_iff.mpr <| by rw [← IsZLattice.span_top (K := ℝ) (L := L)]; refine Submodule.span_le.mpr fun l hl ↦ ?_; obtain ⟨b, rfl⟩ := hFB_surj_L l hl; exact ⟨carayolRealEmb F d e₀ b, hmap b⟩
  have hfinV : Module.finrank ℝ V = 8 * Module.finrank ℚ F := by rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex, hV_dim, carayolAbelianDim]; ring
  let φ := LinearEquiv.ofBijective φ_lin ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinX.trans hfinV.symm)).mpr hsurj, hsurj⟩
  refine ⟨φ, hmap, fun a X ↦ Submodule.span_induction (p := fun Y _ ↦ φ (fun τ ↦ carayolRealEmb F d e₀ a τ * Y τ) = FB a (φ Y)) ?_ ?_ ?_ ?_ ((carayolRealEmb_span_top hindef 𝒪 d e₀) ▸ Submodule.mem_top : X ∈ _)⟩
  · rintro _ ⟨b, rfl⟩; rw [show (fun τ ↦ carayolRealEmb F d e₀ a τ * carayolRealEmb F d e₀ b τ) = carayolRealEmb F d e₀ (a * b) from funext fun τ ↦ (hreal.2.1 a b τ).symm]; change φ_lin (carayolRealEmb F d e₀ (a * b)) = FB a (φ_lin (carayolRealEmb F d e₀ b)); rw [hmap (a * b), hmap b, map_mul, mul_apply_eq_comp]
  · rw [show (fun τ ↦ carayolRealEmb F d e₀ a τ * (0 : carayolComplexMatrix F) τ) = 0 from funext fun _ ↦ mul_zero _, map_zero, map_zero]
  · intro Y₁ Y₂ _ _ h₁ h₂; rw [show (fun τ ↦ carayolRealEmb F d e₀ a τ * (Y₁ + Y₂) τ) = (fun τ ↦ carayolRealEmb F d e₀ a τ * Y₁ τ) + (fun τ ↦ carayolRealEmb F d e₀ a τ * Y₂ τ) from funext fun _ ↦ mul_add _ _ _, map_add, h₁, h₂, φ.map_add, (FB a).map_add]
  · intro r Y _ hY; rw [show (fun τ ↦ carayolRealEmb F d e₀ a τ * (r • Y) τ) = r • (fun τ ↦ carayolRealEmb F d e₀ a τ * Y τ) from funext fun τ ↦ mul_smul_comm r (carayolRealEmb F d e₀ a τ) (Y τ), map_smul, hY, φ.map_smul, ← IsScalarTower.algebraMap_smul ℂ r (φ Y), (FB a).map_smul, IsScalarTower.algebraMap_smul]
end RealEquiv

section ComplexBlock
omit [Algebra F New.Ω] in
private lemma realEmb_ne_of_place_ne {τ₁ τ₂ : InfinitePlace F} (hne : τ₁ ≠ τ₂) : ∃ r : 𝓞 F, realEmb τ₁ r ≠ realEmb τ₂ r := by
  by_contra! hall; apply hne; apply InfinitePlace.ext; intro x
  have hF (y : F) : realEmb τ₁ y = realEmb τ₂ y := by obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) y; simp only [map_div₀, hall a, hall b]
  have he (τ : InfinitePlace F) : τ.embedding x = (realEmb τ x : ℂ) := by rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]; change ‖τ₁.embedding x‖ = ‖τ₂.embedding x‖; rw [he τ₁, he τ₂, hF x]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma csmul_dec {W : Type*} [AddCommGroup W] [Module ℂ W] (c : ℂ) (w : W) : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (Complex.I • w) := by
  have h1 : c • w = (algebraMap ℝ ℂ c.re) • w + (algebraMap ℝ ℂ c.im) • (Complex.I • w) := by change c • w = (c.re : ℂ) • w + (c.im : ℂ) • (Complex.I • w); rw [← mul_smul, ← add_smul, Complex.re_add_im]
  rw [h1, algebraMap_smul, algebraMap_smul]

/-- Classifies `J_X := φ⁻¹ ∘ (I • ·) ∘ φ` on `carayolComplexMatrix F`. -/
theorem carayol_JX_block_classify {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) {V : Type} [New.FinComplexSpace V]
    (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V)) (φ : carayolComplexMatrix F ≃ₗ[ℝ] V)
    (hφ_mul : ∀ a X, φ (fun τ ↦ carayolRealEmb F d e₀ a τ * X τ) = FB a (φ X)) (z₀ : UpperHalfPlane)
    (htrace : ∀ c : 𝓞 (cmCompositum F d), LinearMap.trace ℂ V
      (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d))).toLinearMap =
      LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c)) :
    let J_X : carayolComplexMatrix F → carayolComplexMatrix F := fun X ↦ φ.symm (Complex.I • φ X)
    (∀ (M X : carayolComplexMatrix F), J_X (fun τ ↦ M τ * X τ) = fun τ ↦ M τ * J_X X τ) ∧ (∀ τ, τ ≠ τ₀ → ∀ X, J_X X τ = -Complex.I • X τ) ∧
    ∃ K₀ : Matrix (Fin 2) (Fin 2) ℂ, K₀ * K₀ = -1 ∧ K₀.trace = 0 ∧ K₀.det = 1 ∧ ∀ X, J_X X τ₀ = X τ₀ * K₀ := by
  classical let E := cmCompositum F d; let B := carayolAlg D E
  let J_X : carayolComplexMatrix F →ₗ[ℝ] carayolComplexMatrix F := { toFun X := φ.symm (Complex.I • φ X), map_add' X Y := by simp [smul_add], map_smul' r X := by dsimp only [RingHom.id_apply]; rw [map_smul φ r X, ← algebraMap_smul ℂ r (φ X), smul_comm Complex.I, algebraMap_smul, map_smul φ.symm] }
  have hJX_sq (X : carayolComplexMatrix F) : J_X (J_X X) = -X := by simp [J_X, smul_smul, Complex.I_mul_I]
  have hJX_mul (M X : carayolComplexMatrix F) : J_X (fun τ ↦ M τ * X τ) = fun τ ↦ M τ * J_X X τ := by
    refine Submodule.span_induction (p := fun N _ ↦ J_X (fun τ ↦ N τ * X τ) = fun τ ↦ N τ * J_X X τ) ?_ ?_ ?_ ?_ ((carayolRealEmb_span_top hindef 𝒪 d e₀) ▸ Submodule.mem_top : M ∈ _)
    · rintro _ ⟨a, rfl⟩; change φ.symm (Complex.I • φ (fun τ ↦ carayolRealEmb F d e₀ a τ * X τ)) = _; rw [hφ_mul, ← (FB a).map_smul, ← φ.apply_symm_apply (Complex.I • φ X), ← hφ_mul, φ.symm_apply_apply]; rfl
    · rw [show (fun τ ↦ (0 : carayolComplexMatrix F) τ * X τ) = 0 from funext fun _ ↦ zero_mul _, map_zero]; funext _; simp
    · intro N₁ N₂ _ _ h₁ h₂; rw [show (fun τ ↦ (N₁ + N₂) τ * X τ) = (fun τ ↦ N₁ τ * X τ) + (fun τ ↦ N₂ τ * X τ) from funext fun _ ↦ add_mul _ _ _, map_add, h₁, h₂]; funext τ; simp [add_mul]
    · intro r N _ hN; rw [show (fun τ ↦ (r • N) τ * X τ) = r • (fun τ ↦ N τ * X τ) from funext fun τ ↦ smul_mul_assoc r (N τ) (X τ), map_smul, hN]; funext τ; exact (smul_mul_assoc r (N τ) (J_X X τ)).symm
  let e_blk (τ : InfinitePlace F) : carayolComplexMatrix F := fun τ' ↦ if τ' = τ then 1 else 0; let K_mat (τ : InfinitePlace F) := J_X (e_blk τ) τ
  have hJX_right (X : carayolComplexMatrix F) (τ : InfinitePlace F) : J_X X τ = X τ * K_mat τ := by
    have hsplit : X = (fun τ' ↦ X τ' * e_blk τ τ') + (fun τ' ↦ (1 - e_blk τ τ') * X τ') := by funext τ'; by_cases h : τ' = τ <;> simp [e_blk, h]
    have h1 : J_X X = (fun τ' ↦ X τ' * J_X (e_blk τ) τ') + (fun τ' ↦ (1 - e_blk τ τ') * J_X X τ') := by conv_lhs => rw [hsplit]; rw [map_add, hJX_mul, hJX_mul]
    simpa [e_blk, K_mat] using congrFun h1 τ
  have hK_sq (τ : InfinitePlace F) : K_mat τ * K_mat τ = -1 := by have h := congrFun (hJX_sq (e_blk τ)) τ; rw [hJX_right _ τ, hJX_right _ τ] at h; simpa [e_blk] using h
  let Gc : 𝓞 E →+* (V →L[ℂ] V) := FB.comp ((algebraMap E B).comp (algebraMap (𝓞 E) E)); obtain ⟨_, _, h_dims⟩ := carayol_complex_fibre_signature τ₀ d Gc z₀ htrace
  let ι (τ : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] V := { toFun M := φ (fun τ' ↦ if τ' = τ then M else 0), map_add' M₁ M₂ := by rw [← map_add]; congr 1; funext τ'; by_cases h : τ' = τ <;> simp [h], map_smul' r M := by dsimp only [RingHom.id_apply]; rw [← map_smul]; congr 1; funext τ'; by_cases h : τ' = τ <;> simp [h] }
  have hι_inj (τ : InfinitePlace F) : Function.Injective (ι τ) := fun M₁ M₂ h ↦ by simpa [ι] using congrFun (φ.injective h) τ
  have hι_I (τ : InfinitePlace F) (M : Matrix (Fin 2) (Fin 2) ℂ) : Complex.I • ι τ M = ι τ (M * K_mat τ) := by have h1 : J_X (fun τ' ↦ if τ' = τ then M else 0) = fun τ' ↦ if τ' = τ then M * K_mat τ else 0 := (by funext τ'; rw [hJX_right]; by_cases h : τ' = τ <;> simp [h]); exact φ.symm.injective (by simpa [J_X, ι] using h1)
  have hemb (c : 𝓞 E) (τ' : InfinitePlace F) : carayolRealEmb F d e₀ (algebraMap E B (c : E)) τ' = cmEmbAt F d τ' (c : E) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by change carayolRealEmb F d e₀ ⟨(c : E), 0, 0, 0⟩ τ' = _; by_cases hτ' : τ' = τ₀; { subst hτ'; simp [carayolRealEmb, splitQuatToMat] }; ext i j; fin_cases i <;> fin_cases j <;> simp [carayolRealEmb, hτ', ramQuatToMat]
  have hι_Gc (τ : InfinitePlace F) (c : 𝓞 E) (M : Matrix (Fin 2) (Fin 2) ℂ) : Gc c (ι τ M) = ι τ (cmEmbAt F d τ (c : E) • M) := by change FB (algebraMap E B (c : E)) (φ (fun τ' ↦ if τ' = τ then M else 0)) = _; rw [← hφ_mul]; apply congrArg φ; funext τ'; rw [hemb c τ']; by_cases hτ' : τ' = τ <;> simp [hτ']
  let W (τ : InfinitePlace F) : Submodule ℂ V := { carrier := Set.range (ι τ), zero_mem' := ⟨0, map_zero _⟩, add_mem' := by rintro _ _ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩; exact ⟨M₁ + M₂, by simp⟩, smul_mem' := by rintro c _ ⟨M, rfl⟩; rw [csmul_dec c (ι τ M), hι_I, ← map_smul, ← map_smul, ← map_add]; exact ⟨_, rfl⟩ }
  let P (τ : InfinitePlace F) : V →ₗ[ℂ] V := { toFun v := ι τ (φ.symm v τ), map_add' u v := by simp [map_add], map_smul' c v := by dsimp only [RingHom.id_apply]; have h1 : φ.symm (Complex.I • v) = J_X (φ.symm v) := (by simp [J_X]); have hI : ι τ (φ.symm (Complex.I • v) τ) = Complex.I • ι τ (φ.symm v τ) := (by rw [h1, hJX_right, hι_I]); rw [csmul_dec c v, csmul_dec c (ι τ _), φ.symm.map_add, Pi.add_apply, (ι τ).map_add, φ.symm.map_smul, φ.symm.map_smul, Pi.smul_apply, Pi.smul_apply, (ι τ).map_smul, (ι τ).map_smul, hI] }
  have hP_sum (v : V) : ∑ τ : InfinitePlace F, P τ v = v := φ.symm.injective <| by rw [map_sum]; funext τ'; simp only [Finset.sum_apply, P, ι, LinearMap.coe_mk, AddHom.coe_mk, φ.symm_apply_apply]; rw [Finset.sum_eq_single τ' (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb) (by simp)]; simp
  have hP_Gc (τ : InfinitePlace F) (c : 𝓞 E) (v : V) : P τ (Gc c v) = Gc c (P τ v) := by change ι τ (φ.symm (Gc c v) τ) = Gc c (ι τ (φ.symm v τ)); have h1 : φ.symm (Gc c v) τ = cmEmbAt F d τ (c : E) • φ.symm v τ := (by nth_rw 1 [← φ.apply_symm_apply v]; change φ.symm (FB (algebraMap E B (c : E)) (φ (φ.symm v))) τ = _; rw [← hφ_mul, φ.symm_apply_apply, hemb c τ, smul_mul_assoc, one_mul]); rw [h1, hι_Gc]
  have hEig_le_W (τ : InfinitePlace F) (σ : E →+* ℂ) (hσ : σ = cmEmbAt F d τ ∨ σ = (starRingEnd ℂ).comp (cmEmbAt F d τ)) : carayolEigenspace Gc σ ≤ W τ := fun v hv ↦ by
    have hP_zero (τ' : InfinitePlace F) (hτ' : τ' ≠ τ) : P τ' v = 0 := by
      by_contra hne; obtain ⟨r, hr⟩ := realEmb_ne_of_place_ne hτ'; let rE : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) r
      have h_lhs : Gc rE (P τ' v) = (realEmb τ' r : ℂ) • P τ' v := by change Gc rE (ι τ' (φ.symm v τ')) = _; rw [hι_Gc, show (rE : E) = algebraMap F E r from rfl, (cmEmbAt_spec d τ').1]; exact map_smul (ι τ') _ _
      have h_rhs : Gc rE (P τ' v) = (realEmb τ r : ℂ) • P τ' v := by have hhv : Gc rE v = σ (rE : E) • v := Module.End.mem_eigenspace_iff.mp (iInf_le (fun c' ↦ Module.End.eigenspace (Gc c').toLinearMap (σ (c' : E))) rE hv); rw [← hP_Gc, hhv, map_smul, show (rE : E) = algebraMap F E r from rfl]; rcases hσ with rfl | rfl; { rw [(cmEmbAt_spec d τ).1] }; rw [RingHom.comp_apply, (cmEmbAt_spec d τ).1, Complex.conj_ofReal]
      exact hr (Complex.ofReal_injective (smul_left_injective ℂ hne (h_lhs.symm.trans h_rhs)))
    rw [← hP_sum v, Finset.sum_eq_single τ (fun τ' _ hτ' ↦ hP_zero τ' hτ') (by simp)]; exact ⟨φ.symm v τ, rfl⟩
  have hfinM : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hW_dim (τ : InfinitePlace F) : Module.finrank ℂ (W τ) = 4 := by
    let heW : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] W τ := { toFun M := ⟨ι τ M, Set.mem_range.mpr ⟨M, rfl⟩⟩, invFun v := φ.symm v.1 τ, left_inv M := by dsimp [ι]; simp [φ.symm_apply_apply], right_inv v := Subtype.ext (by change ι τ (φ.symm v.1 τ) = v.1; obtain ⟨M, hM⟩ := Set.mem_range.mp v.2; rw [← hM]; dsimp [ι]; simp [φ.symm_apply_apply]), map_add' _ _ := Subtype.ext (map_add _ _ _), map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
    have hR := heW.finrank_eq; rw [← Module.finrank_mul_finrank ℝ ℂ (W τ), ← Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin 2) (Fin 2) ℂ), Complex.finrank_real_complex, hfinM] at hR; omega
  have hK0_sq := hK_sq τ₀; have h2p := (h_dims τ₀).1 rfl |>.1; have h2m := (h_dims τ₀).1 rfl |>.2
  have hpm_ne (s : ℝ) (hs : s = 1 ∨ s = -1) : K_mat τ₀ ≠ ((s : ℂ) * Complex.I) • 1 := fun hK ↦ by
    let σ : E →+* ℂ := if s = 1 then cmEmbAt F d τ₀ else (starRingEnd ℂ).comp (cmEmbAt F d τ₀)
    have hle : W τ₀ ≤ carayolEigenspace Gc σ := le_iInf fun c v hv ↦ by
      obtain ⟨M, rfl⟩ := Set.mem_range.mp hv; refine Module.End.mem_eigenspace_iff.mpr ?_; change Gc c (ι τ₀ M) = σ (c : E) • ι τ₀ M; let z := cmEmbAt F d τ₀ (c : E)
      have hMK : (s : ℝ) • (M * K_mat τ₀) = Complex.I • M := by rw [hK, mul_smul_comm, mul_one, ← algebraMap_smul ℂ s, smul_smul]; rcases hs with rfl | rfl <;> simp
      rw [hι_Gc, csmul_dec z M, ← hMK, smul_comm (z.im : ℝ) s]; simp only [map_add, map_smul, ← hι_I]; rcases hs with rfl | rfl <;> dsimp only [σ]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), csmul_dec z, one_smul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), RingHom.comp_apply, csmul_dec ((starRingEnd ℂ) z), Complex.conj_re, Complex.conj_im, neg_one_smul, ← neg_smul]
    have hle_dim := Submodule.finrank_mono hle; rw [hW_dim τ₀] at hle_dim; rcases hs with rfl | rfl; { rw [show σ = cmEmbAt F d τ₀ from ite_eq_left_of_eq_true _ _ (eq_true rfl), h2p] at hle_dim; omega }; rw [show σ = (starRingEnd ℂ).comp (cmEmbAt F d τ₀) from ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), h2m] at hle_dim; omega
  have hCH : K_mat τ₀ * K_mat τ₀ - (K_mat τ₀).trace • K_mat τ₀ + (K_mat τ₀).det • 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  rw [hK0_sq] at hCH
  have htr_eq : (K_mat τ₀).trace • K_mat τ₀ = ((K_mat τ₀).det - 1) • 1 := by ext i j; have h0 := congrFun (congrFun hCH i) j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, sub_smul] at h0 ⊢; linear_combination -h0
  have hK0_tr : (K_mat τ₀).trace = 0 := by_contra fun htr ↦ by
    let μ := ((K_mat τ₀).det - 1) / (K_mat τ₀).trace
    have hKμ : K_mat τ₀ = μ • 1 := by calc K_mat τ₀ = (K_mat τ₀).trace⁻¹ • ((K_mat τ₀).trace • K_mat τ₀) := by rw [smul_smul, inv_mul_cancel₀ htr, one_smul]
      _ = μ • 1 := by dsimp only [μ]; rw [htr_eq, smul_smul, div_eq_inv_mul]
    have hμ2 : μ ^ 2 = -1 := by have h1 := hKμ ▸ hK0_sq; rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at h1; simpa [sq] using congrFun (congrFun h1 0) 0
    rcases mul_eq_zero.mp (show (μ - Complex.I) * (μ + Complex.I) = 0 by ring_nf; rw [hμ2, Complex.I_sq]; ring) with h | h; { exact hpm_ne 1 (Or.inl rfl) (by rw [hKμ, sub_eq_zero.mp h]; simp) }; exact hpm_ne (-1) (Or.inr rfl) (by rw [hKμ, eq_neg_of_add_eq_zero_left h]; simp)
  have hK0_det : (K_mat τ₀).det = 1 := by rw [hK0_tr, zero_smul] at htr_eq; have h00 := congrFun (congrFun htr_eq 0) 0; simp at h00; exact eq_of_sub_eq_zero h00.symm
  refine ⟨hJX_mul, fun τ hτ X ↦ ?_, K_mat τ₀, hK0_sq, hK0_tr, hK0_det, fun X ↦ hJX_right X τ₀⟩
  let s₀ : 𝓞 E := 2 * carayolHalfInt F d - 1; have hs₀ : (s₀ : E) = sqrtNegDGen F d := carayolHalfInt_two_mul_sub_one d
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega))
  have hmem : ι τ 1 ∈ carayolEigenspace Gc ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := (Submodule.eq_of_le_of_finrank_eq (hEig_le_W τ _ (Or.inr rfl)) (by rw [(h_dims τ).2 hτ |>.2, hW_dim τ])) ▸ ⟨1, rfl⟩
  have hGc_s := Module.End.mem_eigenspace_iff.mp (iInf_le (fun c' ↦ Module.End.eigenspace (Gc c').toLinearMap (((starRingEnd ℂ).comp (cmEmbAt F d τ)) (c' : E))) s₀ hmem)
  change Gc s₀ (ι τ 1) = _ at hGc_s; rw [hι_Gc, hs₀, (cmEmbAt_spec d τ).2.1] at hGc_s
  have hGc_s' : ι τ ((Complex.I * (Real.sqrt d : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ι τ ((-Real.sqrt d : ℝ) • K_mat τ) := hGc_s.trans <| by simp only [RingHom.comp_apply, (cmEmbAt_spec d τ).2.1, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]; rw [show -(Complex.I * (Real.sqrt d : ℂ)) = (-Real.sqrt d : ℝ) • Complex.I from by rw [Complex.real_smul]; push_cast; ring, smul_assoc, hι_I, one_mul, (ι τ).map_smul]
  have hK_eq := hι_inj τ hGc_s'
  have hK_eq' : Real.sqrt d • (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Real.sqrt d • (-K_mat τ) := by have h1 : Real.sqrt d • (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := (by rw [← algebraMap_smul ℂ (Real.sqrt d), smul_smul, mul_comm]; rfl); rw [h1, hK_eq, neg_smul, ← smul_neg]
  have hK_tau : K_mat τ = -Complex.I • 1 := by have h := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hd_pos.ne' hK_eq'; simpa [neg_smul] using (congrArg (-·) h).symm
  change J_X X τ = -Complex.I • X τ; rw [hJX_right X τ, hK_tau, mul_smul_comm, mul_one, neg_smul]
end ComplexBlock

section PositivityAndUHP
omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma posDef_of_row0_trace_pos {M H : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (hH : H.PosDef)
    (hpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 then star (v j) else 0; (X₀ * M * X₀ᴴ * H).trace).re) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hM, fun v hv ↦ ?_⟩; let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 then star (v j) else 0
  have hXM : X₀ * M * X₀ᴴ = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then star v ⬝ᵥ (M *ᵥ v) else 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, Matrix.mul_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have htr := hpos v hv; dsimp only at htr; rw [hXM, show (Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then star v ⬝ᵥ (M *ᵥ v) else 0) * H).trace = (star v ⬝ᵥ (M *ᵥ v)) * H 0 0 by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]] at htr
  have hH00 := Complex.lt_def.mp (hH.dotProduct_mulVec_pos (show ![1, 0] ≠ 0 from fun h ↦ one_ne_zero (congrFun h 0)))
  have hdot : star ![1, 0] ⬝ᵥ (H *ᵥ ![1, 0]) = H 0 0 := by simp [dotProduct, mulVec, Fin.sum_univ_two]
  change (0 : ℂ).re < (star ![1, 0] ⬝ᵥ (H *ᵥ ![1, 0])).re ∧ (0 : ℂ).im = (star ![1, 0] ⬝ᵥ (H *ᵥ ![1, 0])).im at hH00; rw [hdot] at hH00; have hHim : (H 0 0).im = 0 := by simpa using hH00.2.symm
  have hv_im : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by have hst : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := (by rw [show star (star v ⬝ᵥ (M *ᵥ v)) = (star (M *ᵥ v)) ⬝ᵥ star (star v) by simp [dotProduct, mul_comm], star_mulVec, star_star, hM.eq, dotProduct_mulVec]); have him := congrArg Complex.im hst; simp only [Complex.star_def, Complex.conj_im] at him; linarith
  rw [Complex.mul_re, hHim, mul_zero, sub_zero] at htr; exact Complex.lt_def.mpr ⟨(mul_pos_iff_of_pos_right hH00.1).mp htr, hv_im.symm⟩

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_conj_sympJ0C {K₀ : Matrix (Fin 2) (Fin 2) ℂ} (hsq : K₀ * K₀ = -1) (htr : K₀.trace = 0) :
    ∃ S : GL (Fin 2) ℂ, (S⁻¹ : GL (Fin 2) ℂ).val * K₀ * S.val = sympJ0C := by
  let mkS (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then v i else (K₀ *ᵥ v) i
  have hKS (v : Fin 2 → ℂ) : K₀ * mkS v = mkS v * sympJ0C := by ext i j; fin_cases j; { simp [mkS, sympJ0C, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] }; have h2 : (K₀ *ᵥ (K₀ *ᵥ v)) i = -v i := (by rw [Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, one_mulVec]; rfl); simpa [mkS, sympJ0C, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using h2
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℂ, (mkS v).det ≠ 0 := by
    by_cases h10 : K₀ 1 0 ≠ 0; { exact ⟨![1, 0], by simpa [mkS, Matrix.det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] using h10⟩ }
    by_cases h01 : K₀ 0 1 ≠ 0; { exact ⟨![0, 1], by simpa [mkS, Matrix.det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] using neg_ne_zero.mpr h01⟩ }
    push Not at h10 h01; have h11 : K₀ 1 1 ≠ 0 := fun h ↦ by have := congrFun (congrFun hsq 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h] at this
    have h00 : K₀ 0 0 = -K₀ 1 1 := eq_neg_of_add_eq_zero_left (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
    exact ⟨![1, 1], by simp only [mkS, Matrix.det_fin_two, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two, h10, h01, h00]; simp [sub_neg_eq_add, ← two_mul, h11]⟩
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mkS v) hv; refine ⟨S, ?_⟩; rw [mul_assoc, show K₀ * S.val = S.val * sympJ0C from hKS v, ← mul_assoc]; simp

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
/-- Extracts `(g₀, w)` at `τ₀` from positivity of `(X₀ * B₀ * (X₀ K₀)^⋆ * A₀).trace.re`. -/
theorem carayol_posBeta_and_uhp_of_pos {A₀ B₀ K₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH₀ : (((-1 : ℂ) * Complex.I) • (sympJ0C * A₀)).PosDef) (hB₀_star : carayolSplitStar B₀ = B₀)
    (hK₀_sq : K₀ * K₀ = -1) (hK₀_tr : K₀.trace = 0) (hK₀_symp : K₀ * B₀ * carayolSplitStar K₀ = B₀)
    (hpos₀ : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℂ, X₀ ≠ 0 → 0 < (Complex.I * (X₀ * B₀ * carayolSplitStar (X₀ * K₀) * A₀).trace).re) :
    ∃ (g₀ : GL (Fin 2) ℂ) (w : UpperHalfPlane), B₀ = g₀.val * carayolSplitStar g₀.val ∧ (g₀⁻¹ : GL (Fin 2) ℂ).val * K₀ * g₀.val = (uhpComplexMatrix w).map (algebraMap ℝ ℂ) := by
  let H₀ := ((-1 : ℂ) * Complex.I) • (sympJ0C * A₀); have hSA : sympJ0C * A₀ = Complex.I • H₀ := by simp [H₀, smul_smul]
  have hJ0_sq : sympJ0C * sympJ0C = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hJ0H : sympJ0Cᴴ = -sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hStarJ (M : Matrix (Fin 2) (Fin 2) ℂ) : carayolSplitStar M * sympJ0C = sympJ0C * Mᴴ := by simp [carayolSplitStar, mul_assoc, hJ0_sq]
  let M₀ := B₀ * sympJ0C * K₀ᴴ
  have hM₀_eq : M₀ = -K₀ * B₀ * sympJ0C := by have h1 := congrArg (-K₀ * ·) hK₀_symp; rw [← mul_assoc (-K₀), ← mul_assoc (-K₀), neg_mul, hK₀_sq, neg_neg, one_mul] at h1; simpa [M₀, mul_assoc, hStarJ K₀] using congrArg (· * sympJ0C) h1
  have hM₀_herm : M₀.IsHermitian := by
    have hB0J : (-sympJ0C) * B₀ᴴ = -B₀ * sympJ0C := by have h := congrArg (· * sympJ0C) hB₀_star.symm; rw [hStarJ B₀] at h; simpa [neg_mul] using congrArg (-·) h.symm
    rw [Matrix.IsHermitian]; nth_rw 2 [hM₀_eq]; simp only [M₀, conjTranspose_mul, conjTranspose_conjTranspose, hJ0H, mul_assoc]; rw [hB0J, neg_mul, mul_neg, ← neg_mul]
  have hM₀_pos : M₀.PosDef := posDef_of_row0_trace_pos hM₀_herm hH₀ fun v hv ↦ by
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 then star (v j) else 0
    have hX₀ : X₀ ≠ 0 := fun h ↦ hv (funext fun j ↦ star_inj.mp (by simpa [X₀] using congrFun (congrFun h 0) j))
    have hst : carayolSplitStar (X₀ * K₀) * A₀ = (-Complex.I) • (sympJ0C * K₀ᴴ * X₀ᴴ * H₀) := by rw [carayolSplitStar_mul, mul_assoc (carayolSplitStar K₀), show carayolSplitStar X₀ * A₀ = -(sympJ0C * X₀ᴴ * (sympJ0C * A₀)) by simp [carayolSplitStar, mul_assoc], hSA]; simp [← hStarJ K₀, mul_assoc]
    have htr_eq : Complex.I * (X₀ * B₀ * carayolSplitStar (X₀ * K₀) * A₀).trace = (X₀ * M₀ * X₀ᴴ * H₀).trace := by rw [mul_assoc _ _ A₀, hst, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]; simp [M₀, mul_assoc]
    rw [← htr_eq]; exact hpos₀ X₀ hX₀
  obtain ⟨S, hS⟩ := exists_conj_sympJ0C hK₀_sq hK₀_tr
  let Sstar : GL (Fin 2) ℂ := ⟨carayolSplitStar S.val, carayolSplitStar (S⁻¹ : _).val, by rw [← carayolSplitStar_mul, Units.inv_mul, carayolSplitStar_one], by rw [← carayolSplitStar_mul, Units.mul_inv, carayolSplitStar_one]⟩
  let H : Matrix (Fin 2) (Fin 2) ℂ := (S⁻¹ : _).val * B₀ * (Sstar⁻¹ : _).val
  have hH_herm : carayolSplitStar H = H := by simp [H, Sstar, carayolSplitStar_mul, carayolSplitStar_splitStar, hB₀_star, mul_assoc]
  have hK₀_eq : K₀ = S.val * sympJ0C * (S⁻¹ : _).val := by rw [← hS]; simp [mul_assoc]
  have hJS : carayolSplitStar sympJ0C = -sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [carayolSplitStar_apply, sympJ0C]
  have hH_comm : sympJ0C * H = H * sympJ0C := by
    have h1 := hK₀_symp; rw [hK₀_eq, carayolSplitStar_mul, carayolSplitStar_mul, hJS] at h1
    have h2 : sympJ0C * H * (-sympJ0C) = H := by simpa [H, Sstar, mul_assoc, ← carayolSplitStar_mul, carayolSplitStar_one] using congrArg (fun M ↦ (S⁻¹ : _).val * M * (Sstar⁻¹ : _).val) h1
    simpa [mul_assoc, hJ0_sq] using congrArg (· * sympJ0C) h2
  have hsympJ0_sq : sympJ0 * sympJ0 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0]
  have hsympJ0_det : sympJ0.det = 1 := by simp [sympJ0, Matrix.det_fin_two]
  have hsympJ0C_map : sympJ0.map (algebraMap ℝ ℂ) = sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0, sympJ0C]
  obtain ⟨p, r, hH_pr⟩ := carayol_comm_herm_eq hsympJ0_sq hsympJ0_det (hsympJ0C_map ▸ hH_comm) hH_herm
  have hB₀_SH : B₀ = S.val * H * carayolSplitStar S.val := by simp [H, Sstar, mul_assoc, ← carayolSplitStar_mul, carayolSplitStar_one]
  have hM₀_SH : M₀ = S.val * H * S.valᴴ := by
    calc M₀ = (S.val * H * (carayolSplitStar S.val * sympJ0C)) * ((S⁻¹ : _).valᴴ * sympJ0Cᴴ * S.valᴴ) := by simp only [M₀, hK₀_eq, hB₀_SH, conjTranspose_mul, mul_assoc]
      _ = S.val * (sympJ0C * H) * ((-sympJ0C) * S.valᴴ) := by rw [hStarJ S.val, hJ0H]; simp only [mul_assoc, ← mul_assoc S.valᴴ (S⁻¹ : _).valᴴ, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, one_mul, hH_comm]
      _ = S.val * H * S.valᴴ := by rw [hH_comm]; simp only [mul_assoc]; rw [← mul_assoc sympJ0C (-sympJ0C), mul_neg, hJ0_sq, neg_neg, one_mul, ← mul_assoc]
  have hH_pos : H.PosDef := by
    let U := (S⁻¹ : GL (Fin 2) ℂ).val; have hH_M0 : H = U * M₀ * Uᴴ := by dsimp only [U]; rw [hM₀_SH]; simp only [mul_assoc]; rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one, mul_one, ← mul_assoc (S⁻¹ : _).val, Units.inv_mul, one_mul]
    have hH_h : H.IsHermitian := by rw [Matrix.IsHermitian, hH_M0, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM₀_herm.eq, ← mul_assoc]
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hH_h, fun w hw ↦ ?_⟩; let v := Uᴴ *ᵥ w
    have hv : v ≠ 0 := fun h ↦ hw <| by have := congrArg (S.valᴴ *ᵥ ·) h; rwa [Matrix.mulVec_mulVec, ← conjTranspose_mul, show U * S.val = 1 from Units.inv_mul S, conjTranspose_one, one_mulVec, mulVec_zero] at this
    rw [show star w ⬝ᵥ (H *ᵥ w) = star v ⬝ᵥ (M₀ *ᵥ v) by rw [hH_M0, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, show star w ᵥ* U = star v by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]]; exact hM₀_pos.dotProduct_mulVec_pos hv
  have hpr1 : -r < p := by have hp := (Complex.lt_def.mp (hH_pos.dotProduct_mulVec_pos (show ![1, Complex.I] ≠ 0 from fun h ↦ one_ne_zero (congrFun h 0)))).1; rw [hH_pr, hsympJ0C_map] at hp; simp [sympJ0C, dotProduct, mulVec, Fin.sum_univ_two] at hp; linarith
  have hpr2 : r < p := by have hp := (Complex.lt_def.mp (hH_pos.dotProduct_mulVec_pos (show ![1, -Complex.I] ≠ 0 from fun h ↦ one_ne_zero (congrFun h 0)))).1; rw [hH_pr, hsympJ0C_map] at hp; simp [sympJ0C, dotProduct, mulVec, Fin.sum_univ_two] at hp; linarith
  obtain ⟨g₁, hg₁⟩ := carayol_exists_sqrt_comm hsympJ0_sq hsympJ0_det hpr2 hpr1; rw [hsympJ0C_map] at hg₁ hH_pr; rw [← hH_pr] at hg₁; let g₀ : GL (Fin 2) ℂ := S * g₁
  have hB₀_g₀ : B₀ = g₀.val * carayolSplitStar g₀.val := by rw [hB₀_SH, hg₁, show g₀.val = S.val * g₁.val from rfl, carayolSplitStar_mul]; simp only [mul_assoc]
  let K' : Matrix (Fin 2) (Fin 2) ℂ := (g₀⁻¹ : _).val * K₀ * g₀.val
  have hK'_sq : K' * K' = -1 := by simp only [K', mul_assoc]; rw [← mul_assoc g₀.val (g₀⁻¹ : _).val, Units.mul_inv, one_mul, ← mul_assoc K₀, hK₀_sq]; simp
  have hK0_det : K₀.det = 1 := by rw [hK₀_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]; simp [sympJ0C, Matrix.det_fin_two]
  have hK'_det : K'.det = 1 := by rw [Matrix.det_mul, Matrix.det_mul, hK0_det, mul_one, mul_comm, ← Matrix.det_mul]; simp
  have hK'_star : K' * carayolSplitStar K' = 1 := by
    have hK₀_prod : K₀ * B₀ * carayolSplitStar K₀ = g₀.val * (K' * carayolSplitStar K') * carayolSplitStar g₀.val := by
      rw [show K₀ = g₀.val * K' * (g₀⁻¹ : _).val by simp [K', mul_assoc], hB₀_g₀, carayolSplitStar_mul, carayolSplitStar_mul]; simp only [mul_assoc]
      rw [← mul_assoc (g₀⁻¹ : _).val g₀.val, Units.inv_mul, one_mul, ← mul_assoc (carayolSplitStar g₀.val) (carayolSplitStar (g₀⁻¹ : _).val), ← carayolSplitStar_mul, Units.inv_mul, carayolSplitStar_one, one_mul]
    have h1 : g₀.val * (K' * carayolSplitStar K') * carayolSplitStar g₀.val = g₀.val * 1 * carayolSplitStar g₀.val := by rw [← hK₀_prod, hK₀_symp, hB₀_g₀, mul_one]
    simpa [mul_assoc, ← carayolSplitStar_mul, carayolSplitStar_one] using congrArg (fun M ↦ (g₀⁻¹ : _).val * M * carayolSplitStar (g₀⁻¹ : _).val) h1
  obtain ⟨w, s, hs, hK'_w⟩ := carayol_real_of_star_inv hK'_sq hK'_det hK'_star
  have hs1 : s = 1 := by
    rcases hs with rfl | rfl; { rfl }
    exfalso; have hJw : (uhpComplexMatrix w).map (algebraMap ℝ ℂ) * sympJ0C = -((uhpPosSymMatrix w).map (algebraMap ℝ ℂ)) := by ext i j; fin_cases i <;> fin_cases j <;> simp [← hsympJ0C_map, uhpComplexMatrix, sympJ0, uhpPosSymMatrix, Matrix.mul_apply, Fin.sum_univ_two, neg_div]; field_simp [Complex.ofReal_ne_zero.mpr w.im_ne_zero]; ring
    have hM_neg : M₀ = -(g₀.val * ((uhpPosSymMatrix w).map (algebraMap ℝ ℂ)) * g₀.valᴴ) := by
      rw [hM₀_eq, hB₀_g₀, show K₀ = g₀.val * K' * (g₀⁻¹ : _).val from by simp [K', mul_assoc], hK'_w, neg_smul, one_smul, show (-uhpComplexMatrix w).map (algebraMap ℝ ℂ) = -((uhpComplexMatrix w).map (algebraMap ℝ ℂ)) from by ext i j; simp]
      calc -(g₀.val * -(uhpComplexMatrix w).map (algebraMap ℝ ℂ) * (g₀⁻¹ : _).val) * (g₀.val * carayolSplitStar g₀.val) * sympJ0C
          = g₀.val * ((uhpComplexMatrix w).map (algebraMap ℝ ℂ) * ((g₀⁻¹ : _).val * g₀.val) * (carayolSplitStar g₀.val * sympJ0C)) := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = -(g₀.val * ((uhpPosSymMatrix w).map (algebraMap ℝ ℂ)) * g₀.valᴴ) := by rw [Units.inv_mul, mul_one, hStarJ g₀.val]; simp only [mul_assoc, ← mul_assoc ((uhpComplexMatrix w).map (algebraMap ℝ ℂ)) sympJ0C, hJw, neg_mul, mul_neg]
    let v : Fin 2 → ℂ := (g₀⁻¹ : _).valᴴ *ᵥ ![1, 0]
    have hv_ne : v ≠ 0 := fun h ↦ by have h1 := congrArg (g₀.valᴴ *ᵥ ·) h; rw [Matrix.mulVec_mulVec, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, one_mulVec, mulVec_zero] at h1; exact one_ne_zero (congrFun h1 0)
    have hp1 := (Complex.lt_def.mp (hM₀_pos.dotProduct_mulVec_pos hv_ne)).1; have hp2 := (Complex.lt_def.mp ((uhpPosSymMatrix_posDef w).dotProduct_mulVec_pos (show ![1, 0] ≠ 0 from fun h ↦ one_ne_zero (congrFun h 0)))).1
    have hdot : star v ⬝ᵥ (M₀ *ᵥ v) = -(star ![1, 0] ⬝ᵥ ((uhpPosSymMatrix w).map (algebraMap ℝ ℂ) *ᵥ ![1, 0])) := by
      rw [hM_neg, Matrix.neg_mulVec, dotProduct_neg]; congr 1
      calc star v ⬝ᵥ ((g₀.val * (uhpPosSymMatrix w).map (algebraMap ℝ ℂ) * g₀.valᴴ) *ᵥ v)
          = (star ![1, 0] ᵥ* ((g₀⁻¹ : _).val * g₀.val)) ⬝ᵥ ((uhpPosSymMatrix w).map (algebraMap ℝ ℂ) *ᵥ (g₀.valᴴ *ᵥ v)) := by simp only [v, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = star ![1, 0] ⬝ᵥ ((uhpPosSymMatrix w).map (algebraMap ℝ ℂ) *ᵥ ![1, 0]) := by rw [Units.inv_mul, Matrix.vecMul_one, show g₀.valᴴ *ᵥ v = ![1, 0] by dsimp only [v]; rw [Matrix.mulVec_mulVec, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, one_mulVec]]
    simp only [Complex.zero_re] at hp1 hp2; rw [hdot, Complex.neg_re] at hp1; linarith
  refine ⟨g₀, w, hB₀_g₀, ?_⟩; rw [hs1, one_smul] at hK'_w; exact hK'_w

/-- **Full complex `B`-PEL torus classification**: constructs `(β, w, g₀, Rτ, Φ)` matching
`IsCarayolPosBeta e₀ β`, `carayolBetaForm`, `carayolQuatActionFun`, and `carayolArchRiemann`. -/
theorem carayol_complex_B_classify {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    {V : Type} [New.FinComplexSpace V] (hV_dim : Module.finrank ℂ V = carayolAbelianDim F)
    (L : Submodule ℤ V) [New.IsFullRankLattice L] (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V))
    (E_V : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hE_alt : ∀ u, E_V u u = 0) (hE_J : ∀ u v, E_V (Complex.I • u) (Complex.I • v) = E_V u v)
    (hE_pos : ∀ u : V, u ≠ 0 → 0 < E_V u (Complex.I • u)) (hE_rat : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, E_V u v = n)
    (hE_ros : ∀ q u v, E_V (FB q u) v = E_V u (FB (carayolInv P.α q) v)) (v₀ : V)
    (hFB_rat : ∀ b, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • FB b v₀ ∈ L) (hFB_inj : Function.Injective (fun b : carayolAlg D (cmCompositum F d) ↦ FB b v₀))
    (hFB_surj_L : ∀ l ∈ L, ∃ b, FB b v₀ = l) (z₀ : UpperHalfPlane)
    (htrace : ∀ c : 𝓞 (cmCompositum F d), LinearMap.trace ℂ V (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d))).toLinearMap =
      LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c)) :
    ∃ (β : (carayolAlg D (cmCompositum F d))ˣ) (w : UpperHalfPlane) (g₀ : GL (Fin 2) ℂ) (Rτ : ∀ τ : InfinitePlace F, τ ≠ τ₀ → GL (Fin 2) ℂ) (Φ : V ≃L[ℂ] carayolTangentSpace F),
      carayolStar β.val = β.val ∧ IsCarayolPosBeta e₀ β ∧ splitQuatToMat F d e₀ β.val = g₀.val * carayolSplitStar g₀.val ∧
      (∀ τ (hτ : τ ≠ τ₀), ramQuatToMat F d τ β.val = (Rτ τ hτ).val * (Rτ τ hτ).valᴴ) ∧ (∀ a b, E_V (FB a v₀) (FB b v₀) = (carayolBetaForm P.α β.val a b : ℝ)) ∧
      (∀ a, Φ (FB a v₀) = fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) w (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (if h : τ' = τ₀ then g₀.val else (Rτ τ' h).val)) τ i j) ∧
      (∀ q u, Φ (FB q u) = carayolQuatActionFun d e₀ w q (Φ u)) ∧
      (∀ u v, E_V u v = carayolArchRiemann d e₀ P.α.val (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (Φ u τ))) (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (Φ v τ)))) := by
  classical obtain ⟨β, hβ_star, hE_beta⟩ := carayol_extract_rat_E_B d P L FB E_V hE_alt hE_pos hE_rat hE_ros v₀ hFB_rat hFB_inj hFB_surj_L
  obtain ⟨φ, hφ_map, hφ_mul⟩ := carayol_exists_real_equiv_B hindef 𝒪 d e₀ P.finrank_eq_two hV_dim L FB v₀ hFB_surj_L
  obtain ⟨_, hJX_ram, K₀, hK₀_sq, hK₀_tr, _, hJX_0⟩ := carayol_JX_block_classify hindef 𝒪 d e₀ FB φ hφ_mul z₀ htrace
  let A₀ := splitQuatToMat F d e₀ P.α.val; let B₀ := splitQuatToMat F d e₀ β.val
  have hss (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : carayolSplitStar (r • M) = r • carayolSplitStar M := by simp only [carayolSplitStar, Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm]
  let E_mat : carayolComplexMatrix F →ₗ[ℝ] carayolComplexMatrix F →ₗ[ℝ] ℝ :=
    { toFun X :=
        { toFun Y := 2 * (Complex.I * (Real.sqrt d : ℂ) * (X τ₀ * B₀ * carayolSplitStar (Y τ₀) * A₀).trace).re + 2 * ∑ τ ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (X τ * ramQuatToMat F d τ β.val * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re,
          map_add' Y₁ Y₂ := by simp only [Pi.add_apply, carayolSplitStar_add, Matrix.conjTranspose_add, mul_add, add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]; ring,
          map_smul' r Y := by simp only [RingHom.id_apply, Pi.smul_apply, hss, Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Finset.mul_sum]; rw [mul_add, Finset.mul_sum]; exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring) },
      map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, mul_add, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]; ring,
      map_smul' r X := LinearMap.ext fun Y ↦ by simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Finset.mul_sum]; rw [mul_add, Finset.mul_sum]; exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring) }
  have hE_eq (X Y : carayolComplexMatrix F) : E_V (φ X) (φ Y) = E_mat X Y := by
    have hE_ab (a b : carayolAlg D (cmCompositum F d)) : E_V (φ (carayolRealEmb F d e₀ a)) (φ (carayolRealEmb F d e₀ b)) = E_mat (carayolRealEmb F d e₀ a) (carayolRealEmb F d e₀ b) := by
      rw [hφ_map a, hφ_map b, hE_beta a b]; let z := a * carayolSkewElem F D d * β.val * carayolStar b * P.α.val; change ((Algebra.trace ℚ (cmCompositum F d) (quatTrd z) : ℚ) : ℝ) = _
      rw [(carayolRealEmb_injective_and_trace hindef d e₀).2 z, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀), mul_add]
      have hs0 := (splitQuatToMat_hom_and_trace (F := F) d e₀).2.2.1; have hsk0 : splitQuatToMat F d e₀ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by simp [splitQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ₀).2.1]
      have h0_eq : (carayolRealEmb F d e₀ z τ₀).trace.re = (Complex.I * (Real.sqrt d : ℂ) * (carayolRealEmb F d e₀ a τ₀ * B₀ * carayolSplitStar (carayolRealEmb F d e₀ b τ₀) * A₀).trace).re := by simp [carayolRealEmb, z, hs0, hsk0, splitQuatToMat_star, carayolSplitStar, B₀, A₀, one_mul, mul_assoc]
      have hτ_eq : ∀ τ ∈ Finset.univ.erase τ₀, (carayolRealEmb F d e₀ z τ).trace.re = (Complex.I * (Real.sqrt d : ℂ) * (carayolRealEmb F d e₀ a τ * ramQuatToMat F d τ β.val * (carayolRealEmb F d e₀ b τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re := fun τ hm ↦ by
        have hne := (Finset.mem_erase.mp hm).1; have hram_tr := (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hne)).2.2.1; have hskτ : ramQuatToMat F (D := D) d τ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ).2.1]
        simp [carayolRealEmb, hne, z, hram_tr, hskτ, ramQuatToMat_star d (hindef.2 τ hne), one_mul, mul_assoc]
      rw [h0_eq, Finset.sum_congr rfl hτ_eq]; rfl
    have hsp (Z : carayolComplexMatrix F) : Z ∈ Submodule.span ℝ (Set.range (carayolRealEmb F d e₀)) := (carayolRealEmb_span_top hindef 𝒪 d e₀) ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun X' _ ↦ E_V (φ X') (φ Y) = E_mat X' Y) ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun r _ _ h1 ↦ by simp [h1]) (hsp X)
    rintro _ ⟨a, rfl⟩; refine Submodule.span_induction (p := fun Y' _ ↦ E_V (φ (carayolRealEmb F d e₀ a)) (φ Y') = E_mat (carayolRealEmb F d e₀ a) Y') ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun r _ _ h1 ↦ by simp [h1]) (hsp Y); rintro _ ⟨b, rfl⟩; exact hE_ab a b
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega))
  have hBτ_pos : ∀ τ (hτ : τ ≠ τ₀), (ramQuatToMat F d τ β.val).PosDef := fun τ hτ ↦ posDef_of_row0_trace_pos (by rw [Matrix.IsHermitian, ← ramQuatToMat_star d (hindef.2 τ hτ), hβ_star]) (hram τ hτ) fun v hv ↦ by
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 then star (v j) else 0; have hX₀ : X₀ ≠ 0 := fun h ↦ hv (funext fun j ↦ star_inj.mp (by simpa [X₀] using congrFun (congrFun h 0) j))
    let X : carayolComplexMatrix F := fun τ' ↦ if τ' = τ then X₀ else 0; have hpos := hE_pos (φ X) (fun h ↦ hX₀ (by have h0 := φ.injective (by simpa using h); simpa [X] using congrFun h0 τ)); rw [← φ.apply_symm_apply (Complex.I • φ X), hE_eq] at hpos
    have hJXτ : φ.symm (Complex.I • φ X) τ = -Complex.I • X₀ := by simpa [X] using hJX_ram τ hτ X
    have hsum_τ : ∑ τ' ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (X τ' * ramQuatToMat F d τ' β.val * (φ.symm (Complex.I • φ X) τ')ᴴ * ramQuatToMat F d τ' P.α.val).trace).re = Real.sqrt d * (X₀ * ramQuatToMat F d τ β.val * X₀ᴴ * ((-1 : ℂ) • ramQuatToMat F d τ P.α.val)).trace.re := by
      rw [Finset.sum_eq_single τ (fun τ' _ hne ↦ by simp [X, hne]) (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩) h), show X τ = X₀ from ite_eq_left rfl, hJXτ, Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, show Complex.I * (Real.sqrt d : ℂ) * (Complex.I * (X₀ * ramQuatToMat F d τ β.val * X₀ᴴ * ramQuatToMat F d τ P.α.val).trace) = (Real.sqrt d : ℂ) * (X₀ * ramQuatToMat F d τ β.val * X₀ᴴ * ((-1 : ℂ) • ramQuatToMat F d τ P.α.val)).trace by simp; ring_nf; rw [Complex.I_sq]; ring, Complex.re_ofReal_mul]
    simp only [E_mat, LinearMap.coe_mk, AddHom.coe_mk, show X τ₀ = 0 from ite_eq_right hτ.symm, zero_mul, Matrix.trace_zero, mul_zero, Complex.zero_re, zero_add, hsum_τ] at hpos; exact pos_of_mul_pos_right (show 0 < (2 * Real.sqrt d) * (X₀ * ramQuatToMat F d τ β.val * X₀ᴴ * ((-1 : ℂ) • ramQuatToMat F d τ P.α.val)).trace.re by linarith) (mul_pos zero_lt_two hd_pos).le
  have hK₀_symp : K₀ * B₀ * carayolSplitStar K₀ = B₀ := by
    have hdiff (X₀ Y₀ : Matrix (Fin 2) (Fin 2) ℂ) : (Complex.I * (Real.sqrt d : ℂ) * (X₀ * (K₀ * B₀ * carayolSplitStar K₀ - B₀) * carayolSplitStar Y₀ * A₀).trace).re = 0 := by
      let X : carayolComplexMatrix F := fun τ ↦ if τ = τ₀ then X₀ else 0; let Y : carayolComplexMatrix F := fun τ ↦ if τ = τ₀ then Y₀ else 0
      have hJ := hE_J (φ X) (φ Y); rw [← φ.apply_symm_apply (Complex.I • φ X), ← φ.apply_symm_apply (Complex.I • φ Y), hE_eq, hE_eq] at hJ
      have hsum1 : ∑ τ ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (φ.symm (Complex.I • φ X) τ * ramQuatToMat F d τ β.val * (φ.symm (Complex.I • φ Y) τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re = 0 := Finset.sum_eq_zero fun τ hτ ↦ by have hne := (Finset.mem_erase.mp hτ).1; simp [hJX_ram τ hne X, X, hne]
      have hsum2 : ∑ τ ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (X τ * ramQuatToMat F d τ β.val * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re = 0 := Finset.sum_eq_zero fun τ hτ ↦ by simp [X, (Finset.mem_erase.mp hτ).1]
      simp only [E_mat, LinearMap.coe_mk, AddHom.coe_mk, hsum1, hsum2, mul_zero, add_zero, show φ.symm (Complex.I • φ X) τ₀ = X₀ * K₀ by simpa [X] using hJX_0 X, show φ.symm (Complex.I • φ Y) τ₀ = Y₀ * K₀ by simpa [Y] using hJX_0 Y, carayolSplitStar_mul, X, Y, ↓reduceIte] at hJ
      rw [show (X₀ * (K₀ * B₀ * carayolSplitStar K₀ - B₀) * carayolSplitStar Y₀ * A₀).trace = (X₀ * K₀ * B₀ * (carayolSplitStar K₀ * carayolSplitStar Y₀) * A₀).trace - (X₀ * B₀ * carayolSplitStar Y₀ * A₀).trace by simp [mul_sub, sub_mul, mul_assoc], mul_sub, Complex.sub_re]; linarith
    let Δ := (K₀ * B₀ * carayolSplitStar K₀ - B₀) * A₀; have htr1 (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
    have hΔ0 : Δ = 0 := by
      ext i j; apply Complex.ext
      · have h1 := hdiff (Matrix.single j i Complex.I) 1; rw [carayolSplitStar_one, mul_one, mul_assoc _ _ A₀, show (K₀ * B₀ * carayolSplitStar K₀ - B₀) * A₀ = Δ from rfl, show Matrix.single j i Complex.I = Complex.I • Matrix.single j i (1 : ℂ) from by ext a b; simp [Matrix.single_apply], smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, htr1, show Complex.I * (Real.sqrt d : ℂ) * (Complex.I * Δ i j) = ((-Real.sqrt d : ℝ) : ℂ) * Δ i j by push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.re_ofReal_mul] at h1; have hre0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hd_pos.ne'); simp only [Matrix.zero_apply, Complex.zero_re]; linarith
      · have h1 := hdiff (Matrix.single j i 1) 1; rw [carayolSplitStar_one, mul_one, mul_assoc _ _ A₀, show (K₀ * B₀ * carayolSplitStar K₀ - B₀) * A₀ = Δ from rfl, htr1, mul_comm Complex.I (Real.sqrt d : ℂ), mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re] at h1; have him0 := (mul_eq_zero.mp h1).resolve_left hd_pos.ne'; simp only [Matrix.zero_apply, Complex.zero_im]; linarith
    have hA₀_inv : A₀ * splitQuatToMat F d e₀ (P.α⁻¹ : _).val = 1 := by rw [← (splitQuatToMat_hom_and_trace d e₀).2.2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (splitQuatToMat_hom_and_trace (F := F) d e₀).1]
    have h2 := congrArg (· * splitQuatToMat F d e₀ (P.α⁻¹ : _).val) hΔ0; rwa [zero_mul, mul_assoc _ A₀, hA₀_inv, mul_one, sub_eq_zero] at h2
  have hpos₀ : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℂ, X₀ ≠ 0 → 0 < (Complex.I * (X₀ * B₀ * carayolSplitStar (X₀ * K₀) * A₀).trace).re := fun X₀ hX₀ ↦ by
    let X : carayolComplexMatrix F := fun τ ↦ if τ = τ₀ then X₀ else 0; have hpos := hE_pos (φ X) (fun h ↦ hX₀ (by have h0 := φ.injective (by simpa using h); simpa [X] using congrFun h0 τ₀)); rw [← φ.apply_symm_apply (Complex.I • φ X), hE_eq] at hpos
    have hsum0 : ∑ τ ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (X τ * ramQuatToMat F d τ β.val * (φ.symm (Complex.I • φ X) τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re = 0 := Finset.sum_eq_zero fun τ hτ ↦ by simp [X, (Finset.mem_erase.mp hτ).1]
    simp only [E_mat, LinearMap.coe_mk, AddHom.coe_mk, hsum0, mul_zero, add_zero, show φ.symm (Complex.I • φ X) τ₀ = X₀ * K₀ by simpa [X] using hJX_0 X, show X τ₀ = X₀ from ite_eq_left rfl] at hpos; rw [mul_comm Complex.I (Real.sqrt d : ℂ), mul_assoc, Complex.re_ofReal_mul] at hpos
    exact pos_of_mul_pos_right (show 0 < (2 * Real.sqrt d) * (Complex.I * (X₀ * B₀ * carayolSplitStar (X₀ * K₀) * A₀).trace).re by linarith) (mul_pos zero_lt_two hd_pos).le
  have hB₀_star : carayolSplitStar B₀ = B₀ := by simpa [B₀, carayolSplitStar, hβ_star] using (splitQuatToMat_star d e₀ β.val).symm
  obtain ⟨g₀, w, hB₀_g₀, hg₀_K⟩ := carayol_posBeta_and_uhp_of_pos h0 hB₀_star hK₀_sq hK₀_tr hK₀_symp hpos₀
  choose Rτ hRτ using fun τ (hτ : τ ≠ τ₀) ↦ exists_gl2_mul_conjTranspose_eq (hBτ_pos τ hτ); let R : InfinitePlace F → GL (Fin 2) ℂ := fun τ ↦ if h : τ = τ₀ then g₀ else Rτ τ h
  let T_R : carayolComplexMatrix F ≃ₗ[ℝ] carayolComplexMatrix F := { toFun X τ := X τ * (R τ).val, invFun Y τ := Y τ * ((R τ)⁻¹ : GL (Fin 2) ℂ).val, left_inv X := by funext τ; simp [mul_assoc], right_inv Y := by funext τ; simp [mul_assoc], map_add' X Y := by funext τ; simp [add_mul], map_smul' r X := by funext τ; simp }
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  let T_tan : carayolComplexMatrix F ≃ₗ[ℝ] carayolTangentSpace F := { toFun X τ i j := carayolTangentMap τ₀ sgn w X τ i j, invFun W τ := carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (W τ')) τ, left_inv := htw.1, right_inv W := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.1 _) τ) i) j, map_add' X Y := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.2.1 X Y) τ) i) j, map_smul' r X := by ext τ i j; exact congrFun (congrFun (congrFun (htw.2.2.2.1 r X) τ) i) j }
  let Φ_R := φ.symm.trans (T_R.trans T_tan)
  have hR_J (X : carayolComplexMatrix F) : T_R (φ.symm (Complex.I • φ X)) = carayolJ τ₀ sgn w (T_R X) := by
    funext τ; by_cases hτ : τ = τ₀; { subst hτ; have hK_mul : K₀ * g₀.val = g₀.val * (uhpComplexMatrix w).map (algebraMap ℝ ℂ) := (by simpa [mul_assoc] using congrArg (g₀.val * ·) hg₀_K); simp [T_R, R, hJX_0 X, carayolJ, sgn, mul_assoc, hK_mul] }; simp [T_R, R, hτ, hJX_ram τ hτ X, carayolJ, sgn]
  have hΦ_I (u : V) : Φ_R (Complex.I • u) = Complex.I • Φ_R u := by ext τ i j; change T_tan (T_R (φ.symm (Complex.I • u))) τ i j = _; nth_rw 1 [← φ.apply_symm_apply u]; rw [hR_J]; exact congrFun (congrFun (congrFun (htw.2.2.2.2 _) τ) i) j
  let Φ_lin : V ≃ₗ[ℂ] carayolTangentSpace F := { toFun := Φ_R, invFun := Φ_R.symm, left_inv := Φ_R.left_inv, right_inv := Φ_R.right_inv, map_add' := Φ_R.map_add', map_smul' c u := by dsimp only [RingHom.id_apply]; rw [csmul_dec c u, csmul_dec c (Φ_R u), map_add, map_smul, map_smul, hΦ_I] }
  let Φ : V ≃L[ℂ] carayolTangentSpace F := { toLinearEquiv := Φ_lin, continuous_toFun := Φ_lin.toLinearMap.continuous_of_finiteDimensional, continuous_invFun := Φ_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  refine ⟨β, w, g₀, Rτ, Φ, hβ_star, ⟨⟨g₀, hB₀_g₀⟩, hBτ_pos⟩, hB₀_g₀, fun τ hτ ↦ (hRτ τ hτ).symm, hE_beta, fun a ↦ ?_, fun q u ↦ ?_, fun u v ↦ ?_⟩
  · ext τ i j; change carayolTangentMap τ₀ sgn w (T_R (φ.symm (FB a v₀))) τ i j = _; rw [← hφ_map a, φ.symm_apply_apply]; exact congrFun (congrFun (congrFun (congrArg (carayolTangentMap τ₀ sgn w) (funext fun τ' ↦ by by_cases h : τ' = τ₀ <;> simp [T_R, R, h])) τ) i) j
  · ext τ i j; change T_tan (T_R (φ.symm (FB q u))) τ i j = _; have hq : φ.symm (FB q u) = fun τ' ↦ carayolRealEmb F d e₀ q τ' * φ.symm u τ' := by nth_rw 1 [← φ.apply_symm_apply u]; rw [← hφ_mul, φ.symm_apply_apply]
    have hinv : carayolTangentInvMap τ₀ sgn w (fun τ'' ↦ Matrix.of (Φ u τ'')) = T_R (φ.symm u) := T_tan.symm_apply_apply _; rw [hq]; change carayolTangentMap τ₀ sgn w (T_R (fun τ' ↦ carayolRealEmb F d e₀ q τ' * φ.symm u τ')) τ i j = carayolTangentMap τ₀ sgn w (fun τ' ↦ carayolRealEmb F d e₀ q τ' * carayolTangentInvMap τ₀ sgn w (fun τ'' ↦ Matrix.of (Φ u τ'')) τ') τ i j; rw [hinv]; exact congrFun (congrFun (congrFun (congrArg (carayolTangentMap τ₀ sgn w) (funext fun τ' ↦ by simp [T_R, mul_assoc])) τ) i) j
  · have hinv_u : carayolTangentInvMap τ₀ sgn w (fun τ ↦ Matrix.of (Φ u τ)) = T_R (φ.symm u) := T_tan.symm_apply_apply _; have hinv_v : carayolTangentInvMap τ₀ sgn w (fun τ ↦ Matrix.of (Φ v τ)) = T_R (φ.symm v) := T_tan.symm_apply_apply _; rw [hinv_u, hinv_v]; nth_rw 1 [← φ.apply_symm_apply u, ← φ.apply_symm_apply v]; rw [hE_eq]
    have h0_tr : (φ.symm u τ₀ * B₀ * carayolSplitStar (φ.symm v τ₀) * A₀).trace = (T_R (φ.symm u) τ₀ * carayolSplitStar (T_R (φ.symm v) τ₀) * A₀).trace := by simp [T_R, R, hB₀_g₀, carayolSplitStar_mul, mul_assoc]
    have hτ_tr : ∀ τ ∈ Finset.univ.erase τ₀, (φ.symm u τ * ramQuatToMat F d τ β.val * (φ.symm v τ)ᴴ * ramQuatToMat F d τ P.α.val).trace = (T_R (φ.symm u) τ * (T_R (φ.symm v) τ)ᴴ * ramQuatToMat F d τ P.α.val).trace := fun τ hm ↦ by have hne := (Finset.mem_erase.mp hm).1; simp [T_R, R, hne, ← hRτ τ hne, Matrix.conjTranspose_mul, mul_assoc]
    simp only [E_mat, LinearMap.coe_mk, AddHom.coe_mk, h0_tr]; rw [Finset.sum_congr rfl fun τ hm ↦ congrArg (fun z ↦ (Complex.I * (Real.sqrt d : ℂ) * z).re) (hτ_tr τ hm)]; rfl

end PositivityAndUHP

end Lib.HilbertGalois.Carayol
