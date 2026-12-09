module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.TypeStar

/-!
# Rational `B`-basis, polarization form `β`, and matrix transport

For any full-rank polarized `B`-abelian torus `(V, L, E_V, FB)` of dimension `4g`:
* `carayolRealEmb_span_top`: `carayolRealEmb F d e₀` spans `carayolComplexMatrix F` over `ℝ`,
* `carayol_riemannForm_alt_and_J`: alternating and `I`-invariance from `re_symm`,
* `carayol_extract_rat_E_B`: extracts a Hermitian unit `β ∈ Bˣ` (`carayolStar β.val = β.val`)
  identifying `E_V` on `B v₀ × B v₀` with `carayolBetaForm P.α β.val`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SpanAndRiemann

/-- The real-archimedean embedding `carayolRealEmb F d e₀ : B → carayolComplexMatrix F` spans
`carayolComplexMatrix F` over `ℝ`. -/
theorem carayolRealEmb_span_top {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Submodule.span ℝ (Set.range (carayolRealEmb F d e₀)) = ⊤ := by
  let f : CarayolSignedFrame d e₀ := carayolSignedFrameOne hindef d e₀
  let z : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let _ := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d (1 : (carayolAlg D (cmCompositum F d))ˣ)
    ∅ (fun _ ↦ 0) f z
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  let Tinv : carayolTangentSpace F →ₗ[ℝ] carayolComplexMatrix F :=
    { toFun W τ := carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W τ')) τ
      map_add' W₁ W₂ := by
        rw [← htw.1 (carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W₁ τ')) +
            carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W₂ τ'))),
          htw.2.2.1, htw.2.1, htw.2.1]; rfl
      map_smul' r W := by
        dsimp only [RingHom.id_apply]
        rw [← htw.1 (r • carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W τ'))),
          htw.2.2.2.1, htw.2.1]; rfl }
  let Rinv : carayolComplexMatrix F →ₗ[ℝ] carayolComplexMatrix F :=
    { toFun X τ := X τ * ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val
      map_add' X Y := by ext τ i j; simp [add_mul]
      map_smul' r X := by ext τ i j; simp [Complex.real_smul] }
  let L₁ := carayolBetaPeriodLattice 𝒪 d (1 : (carayolAlg D (cmCompositum F d))ˣ)
    ∅ (fun _ ↦ 0) f z
  have hL₁_span : Submodule.span ℝ (L₁ : Set (carayolTangentSpace F)) = ⊤ :=
    IsZLattice.span_top (K := ℝ) (L := L₁)
  have hL₁_sub : (L₁ : Set (carayolTangentSpace F)) ⊆
      Submodule.span ℝ (Set.range (carayolBetaPeriodMap f z)) := by
    intro u hu
    refine Submodule.span_induction (p := fun w _ ↦ w ∈ Submodule.span ℝ (Set.range (carayolBetaPeriodMap f z)))
      (by rintro _ ⟨a, _, rfl⟩; exact Submodule.subset_span ⟨a, rfl⟩) (zero_mem _)
      (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun n _ _ hx ↦ by
        simpa [← Int.cast_smul_eq_zsmul ℝ] using smul_mem _ (n : ℝ) hx) hu
  have h_tan_top : Submodule.span ℝ (Set.range (carayolBetaPeriodMap f z)) = ⊤ :=
    eq_top_iff.mpr (hL₁_span ▸ Submodule.span_le.mpr hL₁_sub)
  have hmap (a : carayolAlg D (cmCompositum F d)) :
      Rinv (Tinv (carayolBetaPeriodMap f z a)) = carayolRealEmb F d e₀ a := by
    have h_id : (fun τ' ↦ Matrix.of (carayolBetaPeriodMap f z a τ')) =
        carayolTangentMap τ₀ sgn z (fun τ' ↦ carayolRealEmb F d e₀ a τ' *
          (carayolBetaRightMat f τ').val) := rfl
    have h1 : Tinv (carayolBetaPeriodMap f z a) =
        fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val := by
      change carayolTangentInvMap τ₀ sgn z _ = _; rw [h_id, htw.1]
    ext τ i j
    simp [Rinv, h1, mul_assoc]
  rw [eq_top_iff]; intro X _
  let Y : carayolTangentSpace F := fun τ i j ↦
    carayolTangentMap τ₀ sgn z (fun τ' ↦ X τ' * (carayolBetaRightMat f τ').val) τ i j
  have hY : Y ∈ Submodule.span ℝ (Set.range (carayolBetaPeriodMap f z)) :=
    h_tan_top ▸ Submodule.mem_top
  have hXY : Rinv (Tinv Y) = X := by
    have h_id : (fun τ' ↦ Matrix.of (Y τ')) =
        carayolTangentMap τ₀ sgn z (fun τ' ↦ X τ' * (carayolBetaRightMat f τ').val) := rfl
    have h1 : Tinv Y = fun τ' ↦ X τ' * (carayolBetaRightMat f τ').val := by
      change carayolTangentInvMap τ₀ sgn z _ = _; rw [h_id, htw.1]
    ext τ i j
    simp [Rinv, h1, mul_assoc]
  rw [← hXY]
  refine Submodule.span_induction (p := fun w _ ↦ Rinv (Tinv w) ∈ Submodule.span ℝ _)
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul, map_smul]; exact smul_mem _ r ha) hY
  rintro _ ⟨a, rfl⟩
  rw [hmap a]
  exact Submodule.subset_span ⟨a, rfl⟩

/-- Any `New.RealComplexForm` with symmetric real part has alternating, `I`-invariant Riemann form. -/
theorem carayol_riemannForm_alt_and_J {V : Type*} [New.FinComplexSpace V]
    (B : New.RealComplexForm V) (hre : ∀ u v : V, (B u v).re = (B v u).re) :
    (∀ u : V, B.riemannForm u u = 0) ∧
    (∀ u v : V, B.riemannForm (Complex.I • u) (Complex.I • v) = B.riemannForm u v) := by
  refine ⟨fun u ↦ by simp, fun u v ↦ ?_⟩
  have hI (a b : V) : (B (Complex.I • a) (Complex.I • b)).im = -(B b a).im := by
    have hm1 : B (Complex.I • a) (Complex.I • b) = Complex.I * B (Complex.I • a) b :=
      (B (Complex.I • a)).map_smul Complex.I b
    have him : (B (Complex.I • a) (Complex.I • b)).im = (B (Complex.I • a) b).re := by
      simp [hm1]
    have hre1 : (B (Complex.I • a) b).re = (B b (Complex.I • a)).re := hre _ _
    have hm2 : B b (Complex.I • a) = Complex.I * B b a := (B b).map_smul Complex.I a
    have hre2 : (B b (Complex.I • a)).re = -(B b a).im := by
      simp [hm2]
    rw [him, hre1, hre2]
  simp only [New.riemannForm_def, Complex.sub_im, hI u v, hI v u]
  ring

end SpanAndRiemann

section MatrixTransport

/-- Extracts the rational Hermitian polarization unit `β ∈ Bˣ` from a `ℚ`-basis generator `v₀`. -/
theorem carayol_extract_rat_E_B {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {V : Type*} [New.FinComplexSpace V]
    (L : Submodule ℤ V) [New.IsFullRankLattice L]
    (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V))
    (E_V : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hE_alt : ∀ u, E_V u u = 0)
    (hE_pos : ∀ u : V, u ≠ 0 → 0 < E_V u (Complex.I • u))
    (hE_rat : ∀ u ∈ L, ∀ v ∈ L, ∃ n : ℤ, E_V u v = n)
    (hE_ros : ∀ q u v, E_V (FB q u) v = E_V u (FB (carayolInv P.α q) v))
    (v₀ : V)
    (hFB_rat : ∀ b, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • FB b v₀ ∈ L)
    (hFB_inj : Function.Injective (fun b : carayolAlg D (cmCompositum F d) ↦ FB b v₀))
    (hFB_surj_L : ∀ l ∈ L, ∃ b, FB b v₀ = l) :
    ∃ β : (carayolAlg D (cmCompositum F d))ˣ,
      carayolStar β.val = β.val ∧
      ∀ a b, E_V (FB a v₀) (FB b v₀) = (carayolBetaForm P.α β.val a b : ℝ) := by
  classical
  let E := cmCompositum F d; let B := carayolAlg D E
  let : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  have : IsScalarTower ℚ ℝ V :=
    ⟨fun r x w ↦ by change ((r : ℝ) * x) • w = (r : ℝ) • (x • w); rw [mul_smul]⟩
  let gQ : ℚ →+* (V →L[ℂ] V) := FB.comp (algebraMap ℚ B)
  have hFB_ratCast (q : ℚ) (w : V) : FB (algebraMap ℚ B q) w = (q : ℝ) • w := by
    change gQ q w = (q : ℝ) • w
    have hZ (n : ℤ) : gQ (n : ℚ) w = (n : ℝ) • w := by
      rw [map_intCast]; exact (Int.cast_smul_eq_zsmul ℝ n w).symm
    apply smul_right_injective V (show (q.den : ℝ) ≠ 0 by exact_mod_cast q.pos.ne')
    dsimp only
    calc (q.den : ℝ) • (gQ q w)
        = (q.den : ℤ) • (gQ q w) := by rw [← Int.cast_smul_eq_zsmul ℝ (q.den : ℤ), Int.cast_natCast]
      _ = (gQ ((q.den : ℤ) : ℚ) * gQ q) w := by rw [map_intCast]; rfl
      _ = gQ (q.num : ℚ) w := by rw [← map_mul]; simp [q.den_mul_eq_num]
      _ = (q.num : ℝ) • w := hZ q.num
      _ = ((q.den : ℝ) * (q : ℝ)) • w := by
          rw [show (q.num : ℝ) = (q.den : ℝ) * (q : ℝ) from by exact_mod_cast q.den_mul_eq_num.symm]
      _ = (q.den : ℝ) • ((q : ℝ) • w) := mul_smul _ _ _
  have hE_VQ (a b : B) : ∃ q : ℚ, E_V (FB a v₀) (FB b v₀) = q := by
    obtain ⟨n₁, hn₁, h₁⟩ := hFB_rat a; obtain ⟨n₂, hn₂, h₂⟩ := hFB_rat b
    obtain ⟨m, hm⟩ := hE_rat _ h₁ _ h₂
    refine ⟨(m : ℚ) / (n₁ * n₂ : ℕ), ?_⟩
    have h_eq : ((n₁ : ℝ) * (n₂ : ℝ)) * E_V (FB a v₀) (FB b v₀) = (m : ℝ) := by
      calc ((n₁ : ℝ) * (n₂ : ℝ)) * E_V (FB a v₀) (FB b v₀)
          = E_V ((n₁ : ℝ) • FB a v₀) ((n₂ : ℝ) • FB b v₀) := by simp [map_smul]; ring
        _ = E_V ((n₁ : ℤ) • FB a v₀) ((n₂ : ℤ) • FB b v₀) := by
            rw [← Int.cast_smul_eq_zsmul ℝ (n₁ : ℤ), ← Int.cast_smul_eq_zsmul ℝ (n₂ : ℤ),
              Int.cast_natCast, Int.cast_natCast]
        _ = (m : ℝ) := hm
    push_cast; rw [eq_div_iff (by positivity : ((n₁ : ℝ) * (n₂ : ℝ)) ≠ 0), mul_comm]; exact h_eq
  have hFB_qsmul (q : ℚ) (b : B) : FB (q • b) v₀ = (q : ℝ) • FB b v₀ := by
    rw [Algebra.smul_def, map_mul, mul_apply_eq_comp, hFB_ratCast]
  let q_val (a b : B) : ℚ := (hE_VQ a b).choose
  have hq_val (a b : B) : (q_val a b : ℝ) = E_V (FB a v₀) (FB b v₀) := (hE_VQ a b).choose_spec.symm
  let E_B : B →ₗ[ℚ] B →ₗ[ℚ] ℚ :=
    { toFun a :=
        { toFun b := q_val a b
          map_add' b₁ b₂ := Rat.cast_injective (α := ℝ) (by simp [hq_val, map_add])
          map_smul' r b := Rat.cast_injective (α := ℝ) (by simp [hq_val, hFB_qsmul, map_smul]) }
      map_add' a₁ a₂ := LinearMap.ext fun b ↦ Rat.cast_injective (α := ℝ) (by simp [hq_val, map_add])
      map_smul' r a := LinearMap.ext fun b ↦ Rat.cast_injective (α := ℝ) (by simp [hq_val, hFB_qsmul, map_smul]) }
  have : Module.Finite ℚ B := Module.finite_of_finrank_pos (by
    rw [carayolAlg_finrank_rat D E P.finrank_eq_two]; exact mul_pos (by norm_num) Module.finrank_pos)
  have hquatTrd_smul (r : ℚ) (x : B) : quatTrd (r • x) = r • quatTrd x := by
    change (2 : E) * (r • x.re) = r • ((2 : E) * x.re)
    rw [mul_smul_comm]
  let T_tr : B →ₗ[ℚ] Module.Dual ℚ B :=
    { toFun z :=
        { toFun a := Algebra.trace ℚ E (quatTrd (a * z))
          map_add' a₁ a₂ := by simp [add_mul, map_add]
          map_smul' r a := by
            change Algebra.trace ℚ E (quatTrd ((r • a) * z)) = r • Algebra.trace ℚ E (quatTrd (a * z))
            rw [smul_mul_assoc, hquatTrd_smul, map_smul] }
      map_add' z₁ z₂ := LinearMap.ext fun a ↦ by simp [mul_add, map_add]
      map_smul' r z := LinearMap.ext fun a ↦ by
        change Algebra.trace ℚ E (quatTrd (a * (r • z))) = r • Algebra.trace ℚ E (quatTrd (a * z))
        rw [mul_smul_comm, hquatTrd_smul, map_smul] }
  have hT_surj : Function.Surjective T_tr :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm : Module.finrank ℚ B = Module.finrank ℚ (Module.Dual ℚ B))).mp
      (fun z₁ z₂ h ↦ sub_eq_zero.mp <| carayolTrace_quat_nondeg fun x ↦ by
        have h0 := LinearMap.congr_fun h x; dsimp [T_tr] at h0
        rw [mul_sub, map_sub, map_sub, sub_eq_zero]; exact h0)
  obtain ⟨η, hη⟩ := hT_surj (E_B.flip 1)
  have hη_eq (a : B) : Algebra.trace ℚ E (quatTrd (a * η)) = E_B a 1 := LinearMap.congr_fun hη a
  have hinv_inv (b : B) : carayolInv P.α (carayolInv P.α b) = b := by
    have h1 : (P.α⁻¹ : Bˣ).val * P.α.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [carayolInv, carayolStar_mul (P.star_base D.a) (P.star_base D.b),
      carayolStar_inv (P.star_base D.a) (P.star_base D.b) P.α_herm, P.α_herm,
      carayolStar_involutive]
    calc (P.α⁻¹ : Bˣ).val * (P.α.val * (b * (P.α⁻¹ : Bˣ).val)) * P.α.val
        = ((P.α⁻¹ : Bˣ).val * P.α.val) * b * ((P.α⁻¹ : Bˣ).val * P.α.val) := by simp only [mul_assoc]
      _ = b := by rw [h1, one_mul, mul_one]
  have hd_ne : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega)
  have hs_ne : sqrtNegDGen F d ≠ 0 := fun h0 ↦ by
    have hsq := sqrtNegDGen_sq F d; rw [h0, zero_pow two_ne_zero] at hsq; exact hd_ne (neg_eq_zero.mp hsq.symm)
  have hsk_eq_smul : carayolSkewElem F D d = (sqrtNegDGen F d) • (1 : B) :=
    QuaternionAlgebra.ext
      (by change sqrtNegDGen F d = sqrtNegDGen F d * 1; ring)
      (by change (0 : E) = sqrtNegDGen F d * 0; ring)
      (by change (0 : E) = sqrtNegDGen F d * 0; ring)
      (by change (0 : E) = sqrtNegDGen F d * 0; ring)
  let β_val : B := (sqrtNegDGen F d)⁻¹ • (η * (P.α⁻¹ : Bˣ).val)
  have hη_fact : η * (P.α⁻¹ : Bˣ).val = carayolSkewElem F D d * β_val := by
    have hsmul : (sqrtNegDGen F d) • β_val = η * (P.α⁻¹ : Bˣ).val := by
      dsimp [β_val]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    rw [← hsmul, hsk_eq_smul, smul_mul_assoc, one_mul]
  have hEB_beta (a b : B) : E_B a b = carayolBetaForm P.α β_val a b := by
    have h_ros : E_B a b = E_B (carayolInv P.α b * a) 1 := Rat.cast_injective (α := ℝ) <| by
      change (q_val a b : ℝ) = (q_val (carayolInv P.α b * a) 1 : ℝ)
      simp only [hq_val]
      rw [map_mul, mul_apply_eq_comp, map_one, one_apply_eq_self,
        hE_ros (carayolInv P.α b) (FB a v₀) v₀, hinv_inv]
    rw [h_ros, ← hη_eq]; simp only [carayolBetaForm, carayolInv]
    rw [show (P.α⁻¹ : Bˣ).val * carayolStar b * P.α.val * a * η =
        ((P.α⁻¹ : Bˣ).val * carayolStar b * P.α.val) * (a * η) by simp only [mul_assoc],
      quatTrd_mul_comm ((P.α⁻¹ : Bˣ).val * carayolStar b * P.α.val) (a * η),
      show (a * η) * ((P.α⁻¹ : Bˣ).val * carayolStar b * P.α.val) =
        a * (η * (P.α⁻¹ : Bˣ).val) * carayolStar b * P.α.val by simp only [mul_assoc],
      hη_fact]
    simp only [mul_assoc]; rfl
  have hE_skew (u v : V) : E_V u v = -E_V v u := by
    have h := hE_alt (u + v)
    simp only [map_add, LinearMap.add_apply, hE_alt u, hE_alt v, zero_add, add_zero] at h; linarith
  have hβ_star : carayolStar β_val = β_val := by
    have hstar_tr (z : B) : Algebra.trace ℚ E (quatTrd (carayolStar z)) = Algebra.trace ℚ E (quatTrd z) := by
      rw [show quatTrd (carayolStar z) = star (quatTrd z) from by
        rcases z with ⟨_, _, _, _⟩; simp [quatTrd, carayolStar]]
      exact Algebra.trace_eq_of_algEquiv ((NumberField.IsCMField.complexConj E).restrictScalars ℚ) (quatTrd z)
    have hflip (x : B) : carayolBetaForm P.α β_val 1 x = -carayolBetaForm P.α (carayolStar β_val) x 1 := by
      rw [carayolBetaForm, carayolBetaForm, ← hstar_tr]
      have hst_sk : carayolStar (carayolSkewElem F D d) = -carayolSkewElem F D d :=
        QuaternionAlgebra.ext (by simp [carayolSkewElem, carayolStar, cmCompositum_star_sqrtNegDGen])
          (by simp [carayolSkewElem, carayolStar]) (by simp [carayolSkewElem, carayolStar])
          (by simp [carayolSkewElem, carayolStar])
      have hcomm2 : carayolStar β_val * carayolSkewElem F D d = carayolSkewElem F D d * carayolStar β_val := by
        rcases carayolStar β_val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolSkewElem] <;> ring
      have hst1 : carayolStar (1 : B) = 1 :=
        QuaternionAlgebra.ext (by simp [carayolStar]) (by simp [carayolStar])
          (by simp [carayolStar]) (by simp [carayolStar])
      have h1 : carayolStar (1 * carayolSkewElem F D d * β_val * carayolStar x * P.α.val) =
          -(P.α.val * (x * carayolSkewElem F D d * carayolStar β_val)) := by
        simp only [one_mul, carayolStar_mul (P.star_base D.a) (P.star_base D.b),
          P.α_herm, carayolStar_involutive, hst_sk, mul_neg, mul_assoc]
        rw [hcomm2]
      rw [h1, hst1, mul_one, map_neg, map_neg, quatTrd_mul_comm P.α.val _]
    have hdiff (x : B) : Algebra.trace ℚ E (quatTrd (x * (carayolSkewElem F D d * (carayolStar β_val - β_val) * P.α.val))) = 0 := by
      have hEB_skew : E_B 1 x = -E_B x 1 := Rat.cast_injective (α := ℝ) <| by
        rw [Rat.cast_neg]; change (q_val 1 x : ℝ) = -(q_val x 1 : ℝ); simp only [hq_val]; exact hE_skew _ _
      have h_eq : carayolBetaForm P.α (carayolStar β_val) x 1 = carayolBetaForm P.α β_val x 1 := by
        rw [hEB_beta, hEB_beta, hflip] at hEB_skew; linarith
      have hst1 : carayolStar (1 : B) = 1 :=
        QuaternionAlgebra.ext (by simp [carayolStar]) (by simp [carayolStar])
          (by simp [carayolStar]) (by simp [carayolStar])
      have hsub : x * (carayolSkewElem F D d * (carayolStar β_val - β_val) * P.α.val) =
          (x * carayolSkewElem F D d * carayolStar β_val * carayolStar 1 * P.α.val) -
          (x * carayolSkewElem F D d * β_val * carayolStar 1 * P.α.val) := by
        rw [hst1, mul_one, mul_one]; simp only [mul_sub, sub_mul, mul_assoc]
      rw [hsub, map_sub, map_sub, sub_eq_zero]; exact h_eq
    have h0 := congrArg (fun t ↦ ((sqrtNegDGen F d)⁻¹ • (1 : B)) * t * (P.α⁻¹ : Bˣ).val) (carayolTrace_quat_nondeg hdiff)
    have hsk_inv : ((sqrtNegDGen F d)⁻¹ • (1 : B)) * carayolSkewElem F D d = 1 := by
      rw [smul_mul_assoc, one_mul, hsk_eq_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    simp only [mul_zero, zero_mul, mul_assoc, ← mul_assoc ((sqrtNegDGen F d)⁻¹ • (1 : B)), hsk_inv, one_mul] at h0
    rw [show P.α.val * (P.α⁻¹ : Bˣ).val = 1 from by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], mul_one] at h0
    exact sub_eq_zero.mp h0
  have hβ_inj : Function.Injective (LinearMap.mulLeft ℚ β_val) := fun y₁ y₂ hy ↦ by
    rw [← sub_eq_zero]; by_contra hy0
    have hy_mul : β_val * (y₁ - y₂) = 0 := by change LinearMap.mulLeft ℚ β_val (y₁ - y₂) = 0; rw [map_sub, hy, sub_self]
    have hV0 (l : V) (hl : l ∈ L) : E_V l (FB (carayolStar (y₁ - y₂)) v₀) = 0 := by
      obtain ⟨a, ha⟩ := hFB_surj_L l hl
      have h0 : E_B a (carayolStar (y₁ - y₂)) = 0 := by
        rw [hEB_beta, carayolBetaForm, carayolStar_involutive,
          show a * carayolSkewElem F D d * β_val * (y₁ - y₂) * P.α.val =
            a * carayolSkewElem F D d * (β_val * (y₁ - y₂)) * P.α.val by simp only [mul_assoc],
          hy_mul, mul_zero, zero_mul, map_zero, map_zero]
      rw [← ha, ← hq_val]; exact_mod_cast h0
    have hV_all (u : V) : E_V u (FB (carayolStar (y₁ - y₂)) v₀) = 0 := by
      have hu : u ∈ Submodule.span ℝ (L : Set V) := (IsZLattice.span_top (K := ℝ) (L := L)) ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun z _ ↦ E_V z (FB (carayolStar (y₁ - y₂)) v₀) = 0)
        (fun l hl ↦ hV0 l hl) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hu
    have hw0 : FB (carayolStar (y₁ - y₂)) v₀ = 0 := by
      by_contra hne; have hpos := hE_pos _ hne; rw [hE_skew, hV_all] at hpos; linarith
    have hsub0 : carayolStar (y₁ - y₂) = 0 := hFB_inj (hw0.trans (by simp))
    have hst0 : carayolStar (0 : B) = 0 :=
      QuaternionAlgebra.ext (by simp [carayolStar]) (by simp [carayolStar])
        (by simp [carayolStar]) (by simp [carayolStar])
    exact hy0 (by rw [← carayolStar_involutive (y₁ - y₂), hsub0, hst0])
  obtain ⟨β_inv, hβ_inv⟩ := (LinearMap.injective_iff_surjective.mp hβ_inj) 1
  have hβ_inv' : β_val * β_inv = 1 := hβ_inv
  have hβ_invL : β_inv * β_val = 1 := sub_eq_zero.mp <| hβ_inj (by
    change β_val * (β_inv * β_val - 1) = β_val * 0; rw [mul_sub, ← mul_assoc, hβ_inv', one_mul, mul_one, sub_self, mul_zero])
  exact ⟨⟨β_val, β_inv, hβ_inv', hβ_invL⟩, hβ_star, fun a b ↦ by
    rw [← hq_val a b, show q_val a b = E_B a b from rfl, hEB_beta]⟩

end MatrixTransport

end Lib.HilbertGalois.Carayol
