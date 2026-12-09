module

public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
import Lib.HilbertGalois.Carayol.CarayolHolomorphicImmersion
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Converse Orbit Characterization for `CarayolSimilCurve`

Proves `carayol_torus_iso_implies_similCurveSetoid`: any `ℂ`-linear, `B`-equivariant
isomorphism between the complex `B`-PEL tori attached to `(z₁, g₁)` and `(z₂, g₂)` preserving
the Riemann form and `(ℳ_lev / ℳ)` level structure implies `(z₁, g₁) ∼ (z₂, g₂)` in
`CarayolSimilCurve D τ₀ hsplit d (carayolLevelStab 𝒪 d P.α Q b N₁ m)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_carayolAdelicAlg_mul_right'' {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (c : carayolAdelicAlg D E) : Continuous (fun z : carayolAdelicAlg D E ↦ z * c) := by
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have h : Continuous (e : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  let eL : carayolAdelicAlg D E ≃ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    { toEquiv := e
      map_add' := fun a b ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by funext i; fin_cases i <;> rfl }
  let f : (Fin 4 → New.𝔸f E) →ₗ[New.𝔸f E] (Fin 4 → New.𝔸f E) :=
    eL.toLinearMap.comp ((LinearMap.mulRight (New.𝔸f E) c).comp eL.symm.toLinearMap)
  have hmul : (e ∘ fun z : carayolAdelicAlg D E ↦ z * c) =
      fun p i ↦ e p 0 * f (Pi.single 0 1) i + e p 1 * f (Pi.single 1 1) i +
        e p 2 * f (Pi.single 2 1) i + e p 3 * f (Pi.single 3 1) i := by
    funext p i
    have hpc : e (p * c) = f (e p) := by simp [f, eL]
    change (e (p * c)) i = _
    rw [hpc]
    have hep : e p = ∑ j : Fin 4, e p j • Pi.single j (1 : New.𝔸f E) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hep]
    simp [map_smul, Fin.sum_univ_four, smul_eq_mul, add_assoc]
  refine continuous_induced_rng.mpr ?_
  rw [hmul]
  exact continuous_pi fun i ↦
    (((((continuous_apply 0).comp h).mul continuous_const).add
      (((continuous_apply 1).comp h).mul continuous_const)).add
      (((continuous_apply 2).comp h).mul continuous_const)).add
      (((continuous_apply 3).comp h).mul continuous_const)

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_carayolAdelicAlg_sub_const'' {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (x : carayolAdelicAlg D E) : Continuous (fun z : carayolAdelicAlg D E ↦ z - x) := by
  let e := QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have h : Continuous (e : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  have hsub : (e ∘ fun z : carayolAdelicAlg D E ↦ z - x) = fun p i ↦ e p i - e x i := by
    funext p i; fin_cases i <;> rfl
  refine continuous_induced_rng.mpr ?_
  rw [hsub]
  exact continuous_pi fun i ↦ ((continuous_apply i).comp h).sub continuous_const

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma denseRange_carayolDiagEmbE_mul'' {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (x : carayolAdelicUnits D E) :
    DenseRange (fun y : carayolAlg D E ↦ carayolDiagEmbE D E y * x.val) := by
  let _ := ‹NumberField F›
  let qSymm : (Fin 4 → New.𝔸f E) → carayolAdelicAlg D E := fun v ↦ ⟨v 0, v 1, v 2, v 3⟩
  have hq_cont : Continuous qSymm := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> [simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (0 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (1 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (2 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (3 : Fin 4)])
  have hq_surj : Function.Surjective qSymm := fun z ↦
    ⟨fun i ↦ match i with | 0 => z.re | 1 => z.imI | 2 => z.imJ | 3 => z.imK, by rcases z with ⟨_, _, _, _⟩; rfl⟩
  have h0 : DenseRange (carayolDiagEmbE D E) := by
    have h_eq : Set.range (carayolDiagEmbE D E) =
        Set.range (qSymm ∘ Pi.map fun _ : Fin 4 ↦ (algebraMap E (New.𝔸f E) : E → New.𝔸f E)) := by
      ext z; refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨⟨v 0, v 1, v 2, v 3⟩, hv ▸ by ext <;> rfl⟩⟩
      rintro ⟨y, rfl⟩; exact ⟨fun i ↦ match i with | 0 => y.re | 1 => y.imI | 2 => y.imJ | 3 => y.imK, by ext <;> rfl⟩
    change Dense (Set.range (carayolDiagEmbE D E)); rw [h_eq]
    exact hq_surj.denseRange.comp (DenseRange.piMap fun _ : Fin 4 ↦ New.denseRange_algebraMap_finAdele) hq_cont
  have hR_surj : Function.Surjective (fun z : carayolAdelicAlg D E ↦ z * x.val) := fun z ↦
    ⟨z * (x⁻¹ : _).val, by dsimp; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩
  exact hR_surj.denseRange.comp h0 (continuous_carayolAdelicAlg_mul_right'' x.val)

end Helpers

section ConverseEquiv

/-- Converse orbit characterization: a `ℂ`-linear, `B`-equivariant isomorphism between the
complex `B`-PEL tori of `(z₁, g₁)` and `(z₂, g₂)` preserving the Riemann form and
`(ℳ_lev / ℳ)` level structure implies `(z₁, g₁) ∼ (z₂, g₂)` in `CarayolSimilCurve`. -/
theorem carayol_torus_iso_implies_similCurveSetoid
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ m : ℕ) (hN₁_pos : 0 < N₁) (_hm_pos : 0 < m)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₁ • v) = 1)
    (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d) :
    let e₀ := Classical.choice hsplit
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
    let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ z₂
    (∃ (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F),
      (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ ↔
        Φ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) ∧
      (∀ q u, Φ (carayolQuatActionFun d e₀ w₁ q u) =
        carayolQuatActionFun d e₀ w₂ q (Φ u)) ∧
      (∀ u v, (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) -
          carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ v) (Φ u)).im =
        (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ u v -
          carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ v u).im) ∧
      (∀ a ∈ carayolBaseDualLat 𝒪 d P.α Q b (m * N₁),
        ∀ y₁ y₂ : carayolAlg D (cmCompositum F d),
          carayolDiagEmbE D (cmCompositum F d) y₁ * f₁.x.val -
            carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
          carayolDiagEmbE D (cmCompositum F d) y₂ * f₂.x.val -
            carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
          Φ (carayolBetaPeriodMap f₁ w₁ y₁) - carayolBetaPeriodMap f₂ w₂ y₂ ∈
            carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂)) →
    carayolSimilCurveSetoid D τ₀ hsplit d (carayolLevelStab 𝒪 d P.α Q b N₁ m) (z₁, g₁) (z₂, g₂) := by
  intro e₀ f₁ f₂ w₁ w₂ ⟨Φ, hΦ_L, hΦ_quat, hΦ_riem, hΦ_level⟩
  let E := cmCompositum F d; let B := carayolAlg D E
  obtain ⟨γ_pos, γinv, hγ_mul, hΦ_map, hγ_scale⟩ :=
    carayol_torus_iso_extract_rat hindef hsplit d P hN₁_pos g₁ g₂ w₁ w₂ Φ hΦ_L hΦ_quat hΦ_riem
  let k : carayolSimilAdelic D d := ((carayolSimilDiagEmb γ_pos) * g₁)⁻¹ * g₂
  have hg_eq : carayolSimilDiagEmb γ_pos * g₁ * k = g₂ := mul_inv_cancel_left _ _
  have hc₁_pos : 0 < carayolSimilScaleVal g₁ := carayolSimilScaleVal_pos g₁
  have hc₂_pos : 0 < carayolSimilScaleVal g₂ := carayolSimilScaleVal_pos g₂
  have hγ_inv_mul : γinv.val * γ_pos.1.val = 1 := congrArg Units.val (mul_eq_one_comm.mp hγ_mul)
  have hγ_mul_val : γ_pos.1.val * γinv.val = 1 := congrArg Units.val hγ_mul
  have hk_scale : carayolSimilScaleVal k = 1 := by
    have hk_inv : carayolSimilScaleVal ((carayolSimilDiagEmb γ_pos * g₁)⁻¹) = (carayolSimilScaleVal (carayolSimilDiagEmb γ_pos * g₁))⁻¹ := by
      have h1 : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
        mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
          (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
      have hm := carayolSimilScaleVal_mul (carayolSimilDiagEmb γ_pos * g₁)⁻¹ (carayolSimilDiagEmb γ_pos * g₁)
      rw [inv_mul_cancel, h1] at hm
      exact eq_inv_of_mul_eq_one_left hm.symm
    dsimp [k]; rw [carayolSimilScaleVal_mul, hk_inv, carayolSimilScaleVal_mul, hγ_scale]
    field_simp [hc₁_pos.ne', hc₂_pos.ne']
  let ℳ := carayolSelfDualAdelicLat 𝒪 d P.α Q b
  let ℳ_m := carayolAdelicDualLat' 𝒪 d P.α Q b N₁ m
  have hℳ_open : IsOpen (ℳ : Set (carayolAdelicAlg D E)) := (isOpen_and_commensurable_carayolSelfDual 𝒪 d P.α Q b 1).1
  have hℳ_closed : IsClosed (ℳ : Set (carayolAdelicAlg D E)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun z ↦ z - x) ⁻¹' ℳ, fun z hz hzx ↦ hx ?_, hℳ_open.preimage (continuous_carayolAdelicAlg_sub_const'' x), ?_⟩
    · have := ℳ.sub_mem hzx hz; rwa [sub_sub_cancel] at this
    · simp [ℳ.zero_mem]
  have hfx₁ : f₁.x.val = g₁.1.val := by change (1 * g₁.1).val = _; simp
  have hfx₂ : f₂.x.val = g₂.1.val := by change (1 * g₂.1).val = _; simp
  have hk_val_rel : f₁.x.val * k.1.val = carayolDiagEmbE D E γinv.val * f₂.x.val := by
    have h1 : (carayolSimilDiagEmb γ_pos).1.val * (f₁.x.val * k.1.val) = f₂.x.val := by
      rw [hfx₁, hfx₂, ← mul_assoc]; exact congrArg (fun t : carayolSimilAdelic D d ↦ t.1.val) hg_eq
    have h2 : carayolDiagEmbE D E γinv.val * (carayolSimilDiagEmb γ_pos).1.val = 1 := by
      change carayolDiagEmbE D E γinv.val * carayolDiagEmbE D E γ_pos.1.val = 1; rw [← map_mul, hγ_inv_mul, map_one]
    calc f₁.x.val * k.1.val = (carayolDiagEmbE D E γinv.val * (carayolSimilDiagEmb γ_pos).1.val) * (f₁.x.val * k.1.val) := by rw [h2, one_mul]
      _ = carayolDiagEmbE D E γinv.val * ((carayolSimilDiagEmb γ_pos).1.val * (f₁.x.val * k.1.val)) := by simp only [mul_assoc]
      _ = carayolDiagEmbE D E γinv.val * f₂.x.val := by rw [h1]
  have hkinv_val_rel : f₂.x.val * (k.1⁻¹ : carayolAdelicUnits D E).val = carayolDiagEmbE D E γ_pos.1.val * f₁.x.val := by
    have h1 : g₂ * k⁻¹ = carayolSimilDiagEmb γ_pos * g₁ := by rw [← hg_eq, mul_inv_cancel_right]
    rw [hfx₁, hfx₂]; exact congrArg (fun t : carayolSimilAdelic D d ↦ t.1.val) h1
  have hβ_inj (f : CarayolSignedFrame d e₀) (w : UpperHalfPlane) : Function.Injective (carayolBetaPeriodMap f w) :=
    carayolBetaPeriodMap_injective hindef d f w
  have hL_iff (f : CarayolSignedFrame d e₀) (w : UpperHalfPlane) (y : B) :
      carayolBetaPeriodMap f w y ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f w ↔ y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f.x := by
    rw [carayolBetaPeriodLattice]
    have hm : Submodule.span ℤ (carayolBetaPeriodMap f w '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x : Set B)) =
        Submodule.map ((carayolBetaPeriodLin' hindef d f w).restrictScalars ℤ) (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x) :=
      le_antisymm (Submodule.span_le.mpr fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩)
        (Submodule.map_le_iff_le_comap.mpr fun a ha ↦ Submodule.subset_span ⟨a, ha, rfl⟩)
    rw [hm, Submodule.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ hβ_inj f w h ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hlat_iff (y : B) : y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x ↔ y * γinv.val ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x := by
    rw [← hL_iff f₁ w₁ y, ← hL_iff f₂ w₂ (y * γinv.val), hΦ_L, hΦ_map y]
  have hlat_inv_iff (y : B) : y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x ↔ y * γ_pos.1.val ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x := by
    have h := (hlat_iff (y * γ_pos.1.val)).symm; rwa [mul_assoc, hγ_mul_val, mul_one] at h
  have hdense_stab (x : carayolAdelicUnits D E) (t : carayolAdelicAlg D E)
      (hxy : ∀ y : B, carayolDiagEmbE D E y * x.val ∈ ℳ → (carayolDiagEmbE D E y * x.val) * t ∈ ℳ) :
      ∀ u ∈ ℳ, u * t ∈ ℳ := fun u hu ↦ by
    have hmem_closure : u ∈ closure {z : carayolAdelicAlg D E | z ∈ ℳ ∧ z * t ∈ ℳ} := by
      rw [_root_.mem_closure_iff]
      intro U hU huU
      obtain ⟨y, hyU, hyM⟩ := (denseRange_carayolDiagEmbE_mul'' x).exists_mem_open (hU.inter hℳ_open) ⟨u, huU, hu⟩
      exact ⟨carayolDiagEmbE D E y * x.val, hyU, ⟨hyM, hxy y hyM⟩⟩
    have hcl : IsClosed {z : carayolAdelicAlg D E | z * t ∈ ℳ} := hℳ_closed.preimage (continuous_carayolAdelicAlg_mul_right'' t)
    have hsub : {z : carayolAdelicAlg D E | z ∈ ℳ ∧ z * t ∈ ℳ} ⊆ {z | z * t ∈ ℳ} := fun _ h ↦ h.2
    exact closure_minimal hsub hcl hmem_closure
  have hk_stab_fwd : ∀ u ∈ ℳ, u * k.1.val ∈ ℳ := hdense_stab f₁.x k.1.val fun y hy ↦ by
    rw [mul_assoc, hk_val_rel, ← mul_assoc, ← map_mul]; exact (hlat_iff y).mp hy
  have hk_stab_bwd : ∀ u ∈ ℳ, u * (k.1⁻¹ : carayolAdelicUnits D E).val ∈ ℳ := hdense_stab f₂.x (k.1⁻¹ : _).val fun y hy ↦ by
    rw [mul_assoc, hkinv_val_rel, ← mul_assoc, ← map_mul]; exact (hlat_inv_iff y).mp hy
  have hk_dual : ∀ a ∈ ℳ_m, a * k.1.val - a ∈ ℳ := fun a ha ↦ by
    let f₀ := carayolSignedFrameOne hindef d e₀
    have hf₀_x : f₀.x.val = 1 := rfl
    have hf₀_β : f₀.β.val = 1 := rfl
    have hP_1 : P.α.val * (P.α⁻¹ : _).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hm_iff : ∀ y, y ∈ carayolBaseDualLat 𝒪 d P.α Q b (m * N₁) ↔
        (m : ℤ) • y ∈ carayolFrameDualLat 𝒪 d P.α Q b N₁ f₀ := fun y ↦ by
      refine forall₂_congr fun x _ ↦ exists_congr fun k' ↦ ?_
      have hbf : carayolBetaForm P.α f₀.β.val x ((m : ℤ) • y) = (m : ℚ) * carayolForm P.α (carayolTwistSkew F D d P.α) x y := by
        have hst : carayolStar ((m : ℤ) • y) = (m : ℤ) • carayolStar y := by rcases y with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, zsmul_eq_mul]
        rw [hf₀_β, carayolBetaForm, hst, mul_one, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, zsmul_eq_mul]
        congr 1; simp only [carayolForm, carayolTwistSkew, carayolInv, mul_assoc]; rw [← mul_assoc P.α.val, hP_1, one_mul]
      rw [hbf, ← mul_assoc, mul_comm (N₁ : ℚ) (m : ℚ)]; simp [Nat.cast_mul]
    let L_m (f : CarayolSignedFrame d e₀) : Submodule ℤ B :=
      { carrier := {y | (m : ℤ) • y ∈ carayolFrameDualLat 𝒪 d P.α Q b N₁ f}
        zero_mem' := by simp
        add_mem' := @fun _ _ ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add]; exact add_mem ha hb
        smul_mem' := @fun n _ ha ↦ by rw [Set.mem_ofPred_eq, smul_comm]; exact smul_mem _ n ha }
    obtain ⟨e₀_eq, hmem₀, he₀_spec⟩ := carayolFrameLevel_equiv_adelic 𝒪 d P.α Q b N₁ m hN₁ f₀ (L_m f₀) fun _ ↦ Iff.rfl
    obtain ⟨e₁_eq, hmem₁, he₁_spec⟩ := carayolFrameLevel_equiv_adelic 𝒪 d P.α Q b N₁ m hN₁ f₁ (L_m f₁) fun _ ↦ Iff.rfl
    obtain ⟨e₂_eq, hmem₂, he₂_spec⟩ := carayolFrameLevel_equiv_adelic 𝒪 d P.α Q b N₁ m hN₁ f₂ (L_m f₂) fun _ ↦ Iff.rfl
    rcases Quotient.exists_rep (e₀_eq.symm (QuotientAddGroup.mk ⟨a, ha⟩)) with ⟨q₀, hq₀⟩
    have hq₀_eq : e₀_eq (QuotientAddGroup.mk q₀) = QuotientAddGroup.mk ⟨a, ha⟩ := by
      have := congrArg e₀_eq hq₀; rwa [e₀_eq.apply_symm_apply] at this
    have h0 := he₀_spec q₀; simp only [hf₀_x, mul_one] at h0
    rw [h0, QuotientAddGroup.eq] at hq₀_eq
    have hu₀ : a - carayolDiagEmbE D E q₀.1 ∈ ℳ := by
      simpa [sub_eq_neg_add] using (show -(carayolDiagEmbE D E q₀.1) + a ∈ ℳ from hq₀_eq)
    have hq₀_base : q₀.1 ∈ carayolBaseDualLat 𝒪 d P.α Q b (m * N₁) := (hm_iff q₀.1).mpr q₀.2
    have hq₀_ad : carayolDiagEmbE D E q₀.1 ∈ ℳ_m := by simpa [hf₀_x] using hmem₀ q₀
    rcases Quotient.exists_rep (e₁_eq.symm (QuotientAddGroup.mk ⟨carayolDiagEmbE D E q₀.1, hq₀_ad⟩)) with ⟨q₁, hq₁⟩
    have hq₁_eq : e₁_eq (QuotientAddGroup.mk q₁) = QuotientAddGroup.mk ⟨carayolDiagEmbE D E q₀.1, hq₀_ad⟩ := by
      have := congrArg e₁_eq hq₁; rwa [e₁_eq.apply_symm_apply] at this
    rw [he₁_spec q₁, QuotientAddGroup.eq] at hq₁_eq
    have hq₁_mem : carayolDiagEmbE D E q₁.1 * f₁.x.val - carayolDiagEmbE D E q₀.1 ∈ ℳ := by
      have h := ℳ.neg_mem (show -(carayolDiagEmbE D E q₁.1 * f₁.x.val) + carayolDiagEmbE D E q₀.1 ∈ ℳ from hq₁_eq)
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h
    rcases Quotient.exists_rep (e₂_eq.symm (QuotientAddGroup.mk ⟨carayolDiagEmbE D E q₀.1, hq₀_ad⟩)) with ⟨q₂, hq₂⟩
    have hq₂_eq : e₂_eq (QuotientAddGroup.mk q₂) = QuotientAddGroup.mk ⟨carayolDiagEmbE D E q₀.1, hq₀_ad⟩ := by
      have := congrArg e₂_eq hq₂; rwa [e₂_eq.apply_symm_apply] at this
    rw [he₂_spec q₂, QuotientAddGroup.eq] at hq₂_eq
    have hq₂_mem : carayolDiagEmbE D E q₂.1 * f₂.x.val - carayolDiagEmbE D E q₀.1 ∈ ℳ := by
      have h := ℳ.neg_mem (show -(carayolDiagEmbE D E q₂.1 * f₂.x.val) + carayolDiagEmbE D E q₀.1 ∈ ℳ from hq₂_eq)
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h
    have hΦ_diff := hΦ_level q₀.1 hq₀_base q₁.1 q₂.1 hq₁_mem hq₂_mem
    have hsub_map : Φ (carayolBetaPeriodMap f₁ w₁ q₁.1) - carayolBetaPeriodMap f₂ w₂ q₂.1 =
        carayolBetaPeriodMap f₂ w₂ (q₁.1 * γinv.val - q₂.1) := by
      rw [hΦ_map]; exact ((carayolBetaPeriodLin' hindef d f₂ w₂).map_sub (q₁.1 * γinv.val) q₂.1).symm
    rw [hsub_map, hL_iff f₂ w₂] at hΦ_diff
    have hdiag_diff : carayolDiagEmbE D E (q₁.1 * γinv.val - q₂.1) * f₂.x.val ∈ ℳ := hΦ_diff
    have h_calc : a * k.1.val - a = (a - carayolDiagEmbE D E q₀.1) * k.1.val - (a - carayolDiagEmbE D E q₀.1) +
        (carayolDiagEmbE D E q₀.1 - carayolDiagEmbE D E q₁.1 * f₁.x.val) * k.1.val +
        carayolDiagEmbE D E (q₁.1 * γinv.val - q₂.1) * f₂.x.val +
        (carayolDiagEmbE D E q₂.1 * f₂.x.val - carayolDiagEmbE D E q₀.1) := by
      simp only [sub_mul, map_sub, map_mul, mul_assoc]; rw [← hk_val_rel]; abel
    rw [h_calc]
    exact ℳ.add_mem (ℳ.add_mem (ℳ.add_mem (ℳ.sub_mem (hk_stab_fwd _ hu₀) hu₀)
      (hk_stab_fwd _ (by simpa [neg_sub] using ℳ.neg_mem hq₁_mem))) hdiag_diff) hq₂_mem
  let k_stab : carayolLevelStab 𝒪 d P.α Q b N₁ m :=
    ⟨k, hk_scale, fun u hu ↦ ⟨hk_stab_fwd u hu, hk_stab_bwd u hu⟩, hk_dual⟩
  have hz_eq : carayolSimilActUHP τ₀ hsplit γ_pos z₁ = z₂ := by
    obtain ⟨d₀, e, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ_pos.2
    rw [carayolSimilActUHP_eq τ₀ hsplit γ_pos hγ_eq z₁]
    let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
    have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
    have htz := carayolTangentMap_intertwines τ₀ sgn hsgn w₁
    have htz' := carayolTangentMap_intertwines τ₀ sgn hsgn w₂
    let R₁ (τ) := (carayolBetaRightMat f₁ τ).val; let R₂ (τ) := (carayolBetaRightMat f₂ τ).val
    let R₁inv (τ) := ((carayolBetaRightMat f₁ τ)⁻¹ : GL (Fin 2) ℂ).val
    let Γ : carayolComplexMatrix F := fun τ ↦ R₁inv τ * carayolRealEmb F d e₀ γinv.val τ * R₂ τ
    have hinv_add (U V : carayolComplexMatrix F) :
        carayolTangentInvMap τ₀ sgn w₁ (U + V) = carayolTangentInvMap τ₀ sgn w₁ U + carayolTangentInvMap τ₀ sgn w₁ V := by
      have h := congrArg (carayolTangentInvMap τ₀ sgn w₁) (htz.2.2.1 (carayolTangentInvMap τ₀ sgn w₁ U) (carayolTangentInvMap τ₀ sgn w₁ V))
      rw [htz.2.1, htz.2.1, htz.1] at h; exact h.symm
    have hinv_smul (r : ℝ) (U : carayolComplexMatrix F) :
        carayolTangentInvMap τ₀ sgn w₁ (r • U) = r • carayolTangentInvMap τ₀ sgn w₁ U := by
      have h := congrArg (carayolTangentInvMap τ₀ sgn w₁) (htz.2.2.2.1 r (carayolTangentInvMap τ₀ sgn w₁ U))
      rw [htz.2.1, htz.1] at h; exact h.symm
    let toFunL : carayolTangentSpace F →ₗ[ℝ] carayolTangentSpace F :=
      { toFun v τ i j := carayolTangentMap τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
        map_add' u v := by
          ext τ i j
          have hadd : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((u + v) τ'')) τ' * Γ τ') =
              (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (u τ'')) τ' * Γ τ') +
              (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') := by
            funext τ'; rw [show (fun τ'' ↦ Matrix.of ((u + v) τ'')) = (fun τ'' ↦ Matrix.of (u τ'')) + (fun τ'' ↦ Matrix.of (v τ'')) from rfl, hinv_add]; simp [add_mul]
          rw [hadd, htz'.2.2.1]; rfl
        map_smul' r v := by
          ext τ i j
          have hsm : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((r • v) τ'')) τ' * Γ τ') =
              r • (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') := by
            funext τ'; rw [show (fun τ'' ↦ Matrix.of ((r • v) τ'')) = r • (fun τ'' ↦ Matrix.of (v τ'')) from rfl, hinv_smul]; simp
          rw [hsm, htz'.2.2.2.1]; rfl }
    have hagree_L₁ : ∀ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁, toFunL u = Φ u := fun u hu ↦ by
      refine Submodule.span_induction (fun _ ⟨y, _, hy⟩ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun n _ _ ha ↦ by rw [map_zsmul, map_zsmul, ha]) hu
      subst hy
      have hm : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) τ' * Γ τ') =
          fun τ' ↦ carayolRealEmb F d e₀ (y * γinv.val) τ' * R₂ τ' := funext fun τ' ↦ by
        have hR1 : R₁ τ' * R₁inv τ' = 1 := by simp [R₁, R₁inv]
        have hre : carayolRealEmb F d e₀ y τ' * carayolRealEmb F d e₀ γinv.val τ' = carayolRealEmb F d e₀ (y * γinv.val) τ' := by
          by_cases hτ : τ' = τ₀
          · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.2.1]
          · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.2.1]
        have hb_eq : (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) =
            carayolTangentMap τ₀ sgn w₁ (fun τ'' ↦ carayolRealEmb F d e₀ y τ'' * R₁ τ'') := rfl
        rw [hb_eq, htz.1, show Γ τ' = R₁inv τ' * carayolRealEmb F d e₀ γinv.val τ' * R₂ τ' from rfl]
        simp only [← mul_assoc]; rw [mul_assoc _ (R₁ τ'), hR1, mul_one, hre]
      rw [hΦ_map y]; ext τ i j; dsimp only [toFunL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hm]; rfl
    have htoFun_eq : toFunL = Φ.toLinearMap.restrictScalars ℝ := by
      have _ := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b f₁ w₁
      exact LinearMap.ext_on (IsZLattice.span_top (L := carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁)) fun u hu ↦ hagree_L₁ u hu
    let X₀ : carayolComplexMatrix F := fun _ ↦ 1
    let v₀ : carayolTangentSpace F := fun τ i j ↦ carayolTangentMap τ₀ sgn w₁ X₀ τ i j
    have hI_lin : toFunL (Complex.I • v₀) = Complex.I • toFunL v₀ := by rw [htoFun_eq]; exact Φ.map_smul Complex.I v₀
    have hJ_comm_mat : (uhpComplexMatrix w₁).map (algebraMap ℝ ℂ) * Γ τ₀ = Γ τ₀ * (uhpComplexMatrix w₂).map (algebraMap ℝ ℂ) := by
      have hIv : (fun τ'' ↦ Matrix.of ((Complex.I • v₀) τ'')) = carayolTangentMap τ₀ sgn w₁ (carayolJ τ₀ sgn w₁ X₀) := by rw [htz.2.2.2.2]; rfl
      have hto : toFunL v₀ = fun τ i j ↦ carayolTangentMap τ₀ sgn w₂ (fun τ'' ↦ X₀ τ'' * Γ τ'') τ i j := by
        ext τ' a b; dsimp only [toFunL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [show (fun τ'' ↦ Matrix.of (v₀ τ'')) = carayolTangentMap τ₀ sgn w₁ X₀ from rfl, htz.1]
      have hI_rhs : (fun τ'' ↦ Matrix.of ((Complex.I • toFunL v₀) τ'')) =
          carayolTangentMap τ₀ sgn w₂ (carayolJ τ₀ sgn w₂ (fun τ' ↦ X₀ τ' * Γ τ')) := by
        rw [htz'.2.2.2.2]; ext τ i j; change Complex.I * toFunL v₀ τ i j = _; rw [hto]; rfl
      have hL_inv := congrArg (fun u ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (u τ'')) τ₀) hI_lin
      have hL_lhs : (fun τ'' ↦ Matrix.of (toFunL (Complex.I • v₀) τ'')) =
          carayolTangentMap τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((Complex.I • v₀) τ'')) τ' * Γ τ') := rfl
      change carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (toFunL (Complex.I • v₀) τ'')) τ₀ =
        carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of ((Complex.I • toFunL v₀) τ'')) τ₀ at hL_inv
      rw [hL_lhs, htz'.1, hIv, htz.1, hI_rhs, htz'.1] at hL_inv
      simpa [X₀, carayolJ, sgn] using hL_inv
    let fs₁ := carayolFrameShift hindef d (e₀ := e₀) g₁; let fs₂ := carayolFrameShift hindef d (e₀ := e₀) g₂
    obtain ⟨u₁, hu₁, hR₁_sp⟩ := fs₁.2.2; obtain ⟨u₂, hu₂, hR₂_sp⟩ := fs₂.2.2
    have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁
    have hs₁_ne : (Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₁_pos)).ne') hu₁_ne
    have hR₁inv_sp : R₁inv τ₀ = ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
      have hm : (R₁ τ₀) * (((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) = 1 := by
        rw [show R₁ τ₀ = _ from hR₁_sp, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
      calc R₁inv τ₀ = R₁inv τ₀ * 1 := (mul_one _).symm
        _ = (R₁inv τ₀ * R₁ τ₀) * _ := by rw [← hm, mul_assoc]
        _ = _ := by rw [show R₁inv τ₀ * R₁ τ₀ = 1 from by simp [R₁inv, R₁], one_mul]
    have hγinv_eq : γinv.val = (e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val := by
      have h1 : ((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ_pos.1.val = 1 := by
        rw [hγ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc γinv.val = (((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ_pos.1.val) * γinv.val := by rw [h1, one_mul]
        _ = _ := by rw [mul_assoc, hγ_mul_val, mul_one]
    have hd₀_mat : splitQuatToMat F d e₀ (quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) =
        ((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
      have hmap (x : D.Carrier) : splitQuatToMat F d e₀ (quatMap (algebraMap F E) x) = (e₀ (quatMap (Lib.HilbertModularForms.realEmb τ₀) x)).map (algebraMap ℝ ℂ) := by
        rcases x with ⟨x₀, x₁, x₂, x₃⟩
        have hqr : quatMap (Lib.HilbertModularForms.realEmb τ₀) ⟨x₀, x₁, x₂, x₃⟩ = Lib.HilbertModularForms.realEmb τ₀ x₀ • (1 : D.atInfPlace τ₀) +
            Lib.HilbertModularForms.realEmb τ₀ x₁ • ⟨0, 1, 0, 0⟩ + Lib.HilbertModularForms.realEmb τ₀ x₂ • ⟨0, 0, 1, 0⟩ + Lib.HilbertModularForms.realEmb τ₀ x₃ • ⟨0, 0, 0, 1⟩ := by ext <;> simp [quatMap]
        have hc (r : F) : cmEmbAt F d τ₀ (algebraMap F E r) = (Lib.HilbertModularForms.realEmb τ₀ r : ℂ) := (cmEmbAt_spec d τ₀).1 r
        rw [hqr, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        ext i j; simp [splitQuatToMat, quatMap, hc]; fin_cases i <;> fin_cases j <;> simp
      rw [← map_inv (D.toGL2Real τ₀ hsplit)]; simpa [QuatAlg.toGL2Real, e₀] using hmap (d₀⁻¹ : D.Carrierˣ).val
    have hsplit_γinv : splitQuatToMat F d e₀ γinv.val = cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val • (((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) := by
      have hsc_sp (c : E) (x : B) : splitQuatToMat F d e₀ (c • x) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ x := by
        rcases x with ⟨x₀, x₁, x₂, x₃⟩; change splitQuatToMat F d e₀ ⟨c * x₀, c * x₁, c * x₂, c * x₃⟩ = _; simp only [splitQuatToMat, map_mul, smul_add, smul_smul]
      rw [hγinv_eq, hsc_sp, hd₀_mat]
    let A : GL (Fin 2) ℝ := fs₁.1⁻¹ * (D.toGL2Real τ₀ hsplit d₀)⁻¹ * fs₂.1
    let lam0 : ℂ := ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ * cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val *
      ((Real.sqrt (carayolSimilScaleVal g₂) : ℂ) * u₂)
    have hlam0_ne : lam0 ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hs₁_ne) ((map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr (e⁻¹).ne_zero))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₂_pos)).ne') (fun h ↦ by simp [h] at hu₂))
    have hΓ_sp : Γ τ₀ = lam0 • A.val.map (algebraMap ℝ ℂ) := by
      rw [show Γ τ₀ = R₁inv τ₀ * splitQuatToMat F d e₀ γinv.val * R₂ τ₀ by simp [Γ, carayolRealEmb], hR₁inv_sp, hsplit_γinv, show R₂ τ₀ = _ from hR₂_sp]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, A, Units.val_mul, Matrix.map_mul, mul_assoc]; congr 1; ring
    have hJ_real : uhpComplexMatrix w₁ * A.val = A.val * uhpComplexMatrix w₂ := by
      rw [hΓ_sp, mul_smul_comm, smul_mul_assoc] at hJ_comm_mat
      have hℂ := smul_right_injective (M := Matrix (Fin 2) (Fin 2) ℂ) (r := lam0) hlam0_ne hJ_comm_mat
      ext i j; apply Complex.ofReal_injective; simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hℂ
    have hA_det : 0 < (A⁻¹ : GL (Fin 2) ℝ).det.val := by
      simp only [A, map_inv, map_mul, Units.val_inv_eq_inv_val, Units.val_mul, inv_pos]
      exact mul_pos (mul_pos (inv_pos.mpr fs₁.2.1) (inv_pos.mpr (carayol_toGL2Real_det_pos D τ₀ hsplit hd₀_pos))) fs₂.2.1
    have hJw₂ : uhpComplexMatrix (A⁻¹ • w₁) = uhpComplexMatrix w₂ := by
      rw [← uhpComplexMatrix_conj_eq A⁻¹ hA_det w₁]
      change (A⁻¹ : GL (Fin 2) ℝ).val * uhpComplexMatrix w₁ * A.val = uhpComplexMatrix w₂
      rw [mul_assoc, hJ_real, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hw_eq : A⁻¹ • w₁ = w₂ := uhpComplexMatrix_injective_on_uhp (A⁻¹ • w₁) w₂ hJw₂
    have hAinv : A⁻¹ = (fs₂.1⁻¹ * D.toGL2Real τ₀ hsplit d₀) * fs₁.1 := by simp only [A, _root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [hAinv, mul_smul (fs₂.1⁻¹ * D.toGL2Real τ₀ hsplit d₀) fs₁.1] at hw_eq
    have hw_eq' : fs₂.1⁻¹ • (D.toGL2Real τ₀ hsplit d₀ • z₁) = fs₂.1⁻¹ • z₂ := by
      simpa [w₁, w₂, carayolCanonZ, fs₁, fs₂, ← mul_smul] using hw_eq
    exact MulAction.injective fs₂.1⁻¹ hw_eq'
  exact ⟨γ_pos, k_stab, hz_eq, hg_eq⟩

end ConverseEquiv

end Lib.HilbertGalois.Carayol
