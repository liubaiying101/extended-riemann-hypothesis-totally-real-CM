module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic cusp-form membership and Petersson pairing of the Bergman Poincaré kernel

Round-6 shared helper skeleton:
* `poincareAdelicAdj P k 𝔫 φ c z`: adelic function reconstructed from
  `c' ↦ (w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w))` via `ofComponents`.
* `slash_conj_bergmanPoincareKernel`, `isHolomorphic_conj_bergmanPoincareKernel`,
  `tendsto_slash_conj_bergmanPoincareKernel_atImInfty`: automorphy, holomorphy (via MVT on balls),
  and cusp decay from `bergmanPoincareKernel_weighted_bound_of_fixed_z`.
* `poincareAdelicAdj_mem_cuspForms`, `poincareAdelicAdj_component`, and
  `peterssonInner_poincareAdelicAdj` (reproducing `gl2ConvOp (K1 𝔫) φ f z (componentRep P c)`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Adelic function `w ↦ conj (K_{k, φ}^{(c, c')}(z, w))` reconstructed via `ofComponents`. -/
def poincareAdelicAdj (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    AdelicFn F :=
  ofComponents P (k : ℤ) 𝔫 (fun c' w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w))

private lemma automorphyFactor_mul (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    automorphyFactor k (γ₁ * γ₂) w =
      automorphyFactor k γ₁ (γ₂ • w) * automorphyFactor k γ₂ w := by
  simpa [slash, mul_comm] using congrFun (slash_mul k hγ₁ hγ₂ (fun _ ↦ (1 : ℂ))) w

private lemma automorphyFactor_inv_mul_cancel (k : ℤ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    automorphyFactor k γ⁻¹ (γ • w) * automorphyFactor k γ w = 1 := by
  rw [← automorphyFactor_mul k (inv_mem hγ) hγ w, inv_mul_cancel]
  simp [automorphyFactor, detNormFactor]

private def bpTerm (P : PolarizationData F) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c c' : NarrowClassGroup F)
    (z : HilbertHalfSpace F) (γ : GL (Fin 2) F) (w : HilbertHalfSpace F) : ℂ :=
  φ ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c') *
    bergmanKernel F k z (γ • w) * conj (automorphyFactor (k : ℤ) γ w)

private lemma bpTerm_mul_center (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z w : HilbertHalfSpace F)
    {γ a : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (ha : a ∈ gl2CenterUnitsIn 𝔫) :
    bpTerm P k φ c c' z (γ * a) w = bpTerm P k φ c c' z γ w := by
  rcases ha with ⟨⟨α, rfl⟩, haK⟩
  have ha_smul : Matrix.GeneralLinearGroup.scalar (Fin 2) α • w = w :=
    smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])) w
  have hcomm : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * componentRep P c' =
      componentRep P c' * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) := by
    apply Units.ext; ext i j
    simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have ha_pos : Matrix.GeneralLinearGroup.scalar (Fin 2) α ∈ GL2Plus F :=
    (gl2CenterUnitsIn_le_Gamma P 𝔫 c' ⟨⟨α, rfl⟩, haK⟩).1
  simp only [bpTerm, map_mul]
  rw [show (componentRep P c)⁻¹ * (diagEmb γ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) *
      componentRep P c' = ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c') *
        diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by
    calc _ = (componentRep P c)⁻¹ * diagEmb γ * (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * componentRep P c') := by group
      _ = (componentRep P c)⁻¹ * diagEmb γ * (componentRep P c' * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) := by rw [hcomm]
      _ = _ := by group,
    hφ.2.1 _ haK, mul_smul, ha_smul, automorphyFactor_mul (k : ℤ) hγ ha_pos w, ha_smul,
    automorphyFactor_gl2CenterUnitsIn k 𝔫 hZ ⟨⟨α, rfl⟩, haK⟩ w, mul_one]

private lemma norm_automorphyFactor_mul_prodIm (k : ℕ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    ‖automorphyFactor (k : ℤ) γ w‖ * (prodIm w) ^ ((k : ℝ) / 2) =
      (prodIm (γ • w)) ^ ((k : ℝ) / 2) := by
  have hw0 : 0 ≤ prodIm w := (prod_im_pos w).le
  have hgw0 : 0 ≤ prodIm (γ • w) := (prod_im_pos (γ • w)).le
  rw [← sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hw0 _)) (Real.rpow_nonneg hgw0 _),
    mul_pow, ← Real.rpow_natCast ((prodIm w) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hw0,
    ← Real.rpow_natCast ((prodIm (γ • w)) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hgw0,
    Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast, Real.rpow_natCast]
  have hnorm : ‖((prodIm (γ • w)) ^ k : ℂ)‖ =
      ‖automorphyFactor (k : ℤ) γ w * conj (automorphyFactor (k : ℤ) γ w) *
        ((prodIm w) ^ k : ℂ)‖ := by rw [prodIm_smul_eq k hγ w]
  simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hw0, Real.norm_of_nonneg hgw0] at hnorm
  simpa [sq] using hnorm.symm

private lemma conj_bergmanKernel_mul_automorphyFactor (k : ℕ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (z w : HilbertHalfSpace F) :
    conj (bergmanKernel F k z (γ • w)) * automorphyFactor (k : ℤ) γ w =
      bergmanKernel F k w (γ⁻¹ • z) * conj (automorphyFactor (k : ℤ) γ⁻¹ z) := by
  have hsmul := bergmanKernel_smul k (inv_mem hγ) (γ • w) z; rw [inv_smul_smul] at hsmul
  calc conj (bergmanKernel F k z (γ • w)) * automorphyFactor (k : ℤ) γ w
      = bergmanKernel F k (γ • w) z * automorphyFactor (k : ℤ) γ w := by rw [bergmanKernel_conj_symm]
    _ = (bergmanKernel F k w (γ⁻¹ • z) * automorphyFactor (k : ℤ) γ⁻¹ (γ • w) *
          conj (automorphyFactor (k : ℤ) γ⁻¹ z)) * automorphyFactor (k : ℤ) γ w := by rw [← hsmul]
    _ = bergmanKernel F k w (γ⁻¹ • z) * conj (automorphyFactor (k : ℤ) γ⁻¹ z) *
          (automorphyFactor (k : ℤ) γ⁻¹ (γ • w) * automorphyFactor (k : ℤ) γ w) := by ring
    _ = bergmanKernel F k w (γ⁻¹ • z) * conj (automorphyFactor (k : ℤ) γ⁻¹ z) := by
          rw [automorphyFactor_inv_mul_cancel (k : ℤ) hγ w, mul_one]

omit [NumberField.IsTotallyReal F] in
private lemma hasFDerivAt_bergmanProd (k : ℕ) (z₀ : HilbertHalfSpace F)
    {w : InfinitePlace F → ℂ} (hw : w ∈ halfSpaceSet F) :
    ∀ s : Finset (InfinitePlace F),
      HasFDerivAt (fun x : InfinitePlace F → ℂ ↦
          ∏ τ ∈ s, ((x τ - conj (z₀ τ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)))
        ((∏ τ ∈ s, ((w τ - conj (z₀ τ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))) •
          ∑ τ ∈ s, (-(k : ℂ) / (w τ - conj (z₀ τ : ℂ))) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ) w := by
  intro s; induction s using Finset.induction_on with
  | empty => simp [hasFDerivAt_const]
  | @insert τ₀ s hτ₀ ih =>
    simp_rw [Finset.prod_insert hτ₀, Finset.sum_insert hτ₀]
    have hsub_ne : w τ₀ - conj (z₀ τ₀ : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add, UpperHalfPlane.coe_im] at him
      linarith [hw τ₀, (z₀ τ₀).im_pos]
    have hdiv_ne : (w τ₀ - conj (z₀ τ₀ : ℂ)) / (2 * Complex.I) ≠ 0 :=
      div_ne_zero hsub_ne (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ((ζ - conj (z₀ τ₀ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)))
        ((-(k : ℂ) / (w τ₀ - conj (z₀ τ₀ : ℂ))) * ((w τ₀ - conj (z₀ τ₀ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))) (w τ₀) := by
      have hu := ((hasDerivAt_id (w τ₀)).sub_const (conj (z₀ τ₀ : ℂ))).div_const (2 * Complex.I)
      refine ((hasDerivAt_zpow (-(k : ℤ)) _ (Or.inl hdiv_ne)).comp (w τ₀) hu).congr_deriv ?_
      simp only [one_div]; rw [zpow_sub₀ hdiv_ne, zpow_one, Int.cast_neg, Int.cast_natCast]
      field_simp [hsub_ne, Complex.I_ne_zero]
    have h1f : HasFDerivAt
        (fun x : InfinitePlace F → ℂ ↦ ((x τ₀ - conj (z₀ τ₀ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)))
        (((-(k : ℂ) / (w τ₀ - conj (z₀ τ₀ : ℂ))) * ((w τ₀ - conj (z₀ τ₀ : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ₀) w := by
      convert h1.comp_hasFDerivAt w (ContinuousLinearMap.proj (R := ℂ) τ₀).hasFDerivAt; rfl
    refine (h1f.mul ih).congr_fderiv ?_
    ext v; simp only [_root_.add_apply, _root_.smul_apply, sum_apply, smul_eq_mul]; ring

theorem slash_conj_bergmanPoincareKernel (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z : HilbertHalfSpace F)
    {δ : GL (Fin 2) F} (hδ : δ ∈ Gamma P 𝔫 c') :
    slash (k : ℤ) δ (fun w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w)) =
      fun w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w) := by
  let _ := hk; ext w; obtain ⟨hδ_pos, u, hu, hconj⟩ := hδ
  have hmul_rep : diagEmb δ * componentRep P c' = componentRep P c' * u := by
    have hconj' : componentRep P c' * u * (componentRep P c')⁻¹ = diagEmb δ := hconj; rw [← hconj']; group
  have : ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)).Normal :=
    Subgroup.Normal.subgroupOf (instNormal_gl2CenterUnitsIn 𝔫) _
  let δ_plus : GL2Plus F := ⟨δ, hδ_pos⟩
  let e : GL2PlusQuot 𝔫 ≃ GL2PlusQuot 𝔫 := Equiv.mulRight (QuotientGroup.mk δ_plus)
  have he_term (γ : GL2PlusQuot 𝔫) :
      automorphyFactor (k : ℤ) δ w * conj (bpTerm P k φ c c' z γ.out.1 (δ • w)) =
        conj (bpTerm P k φ c c' z (e γ).out.1 w) := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) (γ.out * δ_plus)
    have he_out : e γ = QuotientGroup.mk (γ.out * δ_plus) := by
      change γ * QuotientGroup.mk δ_plus = _; conv_lhs => rw [← QuotientGroup.out_eq' γ]
      rw [← QuotientGroup.mk_mul]
    have ha_val : (e γ).out.1 = γ.out.1 * δ * a.1.1 := by rw [he_out]; exact congrArg Subtype.val ha
    have ha2 : a.1.1 ∈ gl2CenterUnitsIn 𝔫 := a.2
    change _ = conj (bpTerm P k φ c c' z (e γ).out.1 w)
    rw [ha_val, bpTerm_mul_center P 𝔫 hZ hφ c c' z w (mul_mem γ.out.2 hδ_pos) ha2]
    simp only [bpTerm, map_mul, Complex.conj_conj, mul_smul]
    rw [show (componentRep P c)⁻¹ * (diagEmb γ.out.1 * diagEmb δ) * componentRep P c' =
        ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') * u by
      calc _ = (componentRep P c)⁻¹ * diagEmb γ.out.1 * (diagEmb δ * componentRep P c') := by group
        _ = (componentRep P c)⁻¹ * diagEmb γ.out.1 * (componentRep P c' * u) := by rw [hmul_rep]
        _ = _ := by group,
      hφ.2.1 u hu, automorphyFactor_mul (k : ℤ) γ.out.2 hδ_pos w]; ring
  change automorphyFactor (k : ℤ) δ w *
      Complex.conjCLE (∑' γ : GL2PlusQuot 𝔫, bpTerm P k φ c c' z γ.out.1 (δ • w)) =
    Complex.conjCLE (∑' γ : GL2PlusQuot 𝔫, bpTerm P k φ c c' z γ.out.1 w)
  rw [Complex.conjCLE.map_tsum, ← tsum_mul_left]
  simp_rw [show ∀ γ, automorphyFactor (k : ℤ) δ w * Complex.conjCLE (bpTerm P k φ c c' z γ.out.1 (δ • w)) =
    Complex.conjCLE (bpTerm P k φ c c' z (e γ).out.1 w) from he_term]
  rw [e.tsum_eq (fun γ ↦ Complex.conjCLE (bpTerm P k φ c c' z γ.out.1 w)), Complex.conjCLE.map_tsum]

theorem isHolomorphic_conj_bergmanPoincareKernel (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    IsHolomorphic (fun w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w)) := by
  let toH : (InfinitePlace F → ℂ) → HilbertHalfSpace F := fun w τ ↦ UpperHalfPlane.ofComplex (w τ)
  let gTerm (γ : GL2PlusQuot 𝔫) (w : InfinitePlace F → ℂ) : ℂ :=
    conj (φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c')) * conj (automorphyFactor (k : ℤ) γ.out.1⁻¹ z) *
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) *
      ∏ τ : InfinitePlace F, ((w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ))
  let g (w : InfinitePlace F → ℂ) : ℂ := ∑' γ : GL2PlusQuot 𝔫, gTerm γ w
  have hgTerm_eq (γ : GL2PlusQuot 𝔫) {w : InfinitePlace F → ℂ} (hw : w ∈ halfSpaceSet F) :
      gTerm γ w = conj (bpTerm P k φ c c' z γ.out.1 (toH w)) := by
    have hprod : ∏ τ : InfinitePlace F, ((w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) =
        ∏ τ : InfinitePlace F, bergmanFactor1D k (toH w τ) ((γ.out.1⁻¹ • z) τ) := Finset.prod_congr rfl fun τ _ ↦ by
      simp only [bergmanFactor1D, toH, UpperHalfPlane.ofComplex_apply_of_im_pos (hw τ), UpperHalfPlane.coe_mk]
    dsimp only [gTerm]; rw [bpTerm, map_mul, map_mul, Complex.conj_conj]
    conv_rhs => rw [mul_assoc, conj_bergmanKernel_mul_automorphyFactor k γ.out.2 z (toH w)]
    rw [bergmanKernel, hprod]; ring
  have hcongr : Set.EqOn (fun w : InfinitePlace F → ℂ ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z (toH w))) g (halfSpaceSet F) := fun w hw ↦ by
    change Complex.conjCLE (∑' γ : GL2PlusQuot 𝔫, bpTerm P k φ c c' z γ.out.1 (toH w)) = ∑' γ, gTerm γ w
    rw [Complex.conjCLE.map_tsum]; exact tsum_congr fun γ ↦ (hgTerm_eq γ hw).symm
  refine DifferentiableOn.congr (fun w₀ hw₀ ↦ ?_) hcongr
  let m : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun τ : InfinitePlace F ↦ (w₀ τ).im) / 2
  have hm_pos : 0 < m := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun τ _ ↦ hw₀ τ)
  have hball_im : ∀ w ∈ Metric.ball w₀ m, ∀ τ : InfinitePlace F, m < (w τ).im := fun w hw τ ↦ by
    have h2m : 2 * m ≤ (w₀ τ).im := by have := Finset.inf'_le (fun v : InfinitePlace F ↦ (w₀ v).im) (Finset.mem_univ τ); dsimp [m]; linarith
    have hdiff := (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm (w - w₀) τ).trans_lt (mem_ball_iff_norm.mp hw))
    rw [Pi.sub_apply, Complex.sub_im] at hdiff; linarith [(abs_lt.mp hdiff).1]
  have hball_sub : Metric.ball w₀ m ⊆ halfSpaceSet F := fun w hw τ ↦ hm_pos.trans (hball_im w hw τ)
  obtain ⟨C, hC_pos, hC⟩ := bergmanFactor1D_norm_le_of_hypDistSq1D k one_pos
  let w₀H : HilbertHalfSpace F := toH w₀
  let K_ball : ℝ := C ^ Fintype.card (InfinitePlace F) * (prodIm w₀H) ^ ((k : ℝ) / 2) / (m ^ Fintype.card (InfinitePlace F)) ^ ((k : ℝ) / 2)
  have hK_nn : 0 ≤ K_ball := div_nonneg (mul_nonneg (pow_nonneg hC_pos.le _) (Real.rpow_nonneg (prod_im_pos w₀H).le _)) (by positivity)
  have hball_term (γ : GL2PlusQuot 𝔫) {w : InfinitePlace F → ℂ} (hw : w ∈ Metric.ball w₀ m) : ‖gTerm γ w‖ ≤ K_ball * ‖bpTerm P k φ c c' z γ.out.1 w₀H‖ := by
    rw [hgTerm_eq γ (hball_sub hw), Complex.norm_conj]
    have hw_im (τ) : m ≤ (toH w τ).im := by dsimp [toH]; rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hball_sub hw τ), UpperHalfPlane.mk_im]; exact (hball_im w hw τ).le
    have hhyp (τ : InfinitePlace F) : hypDistSq1D ((γ.out.1 • toH w) τ) ((γ.out.1 • w₀H) τ) < 1 := by
      rw [HilbertModularForms.smul_apply, HilbertModularForms.smul_apply, hypDistSq1D_smul (toGLReal_det_pos γ.out.2 τ), hypDistSq1D]
      have hw₀_im : 2 * m ≤ (w₀H τ).im := by
        dsimp [w₀H, toH, m]; rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hw₀ τ), UpperHalfPlane.mk_im]
        linarith [Finset.inf'_le (fun v : InfinitePlace F ↦ (w₀ v).im) (Finset.mem_univ τ)]
      have hdist : ‖((toH w τ : UpperHalfPlane) : ℂ) - ((w₀H τ : UpperHalfPlane) : ℂ)‖ < m := by
        simpa [toH, w₀H, UpperHalfPlane.ofComplex_apply_of_im_pos (hball_sub hw τ), UpperHalfPlane.ofComplex_apply_of_im_pos (hw₀ τ)] using
          (norm_le_pi_norm (w - w₀) τ).trans_lt (mem_ball_iff_norm.mp hw)
      have hsq := sq_lt_sq' (by linarith [norm_nonneg ((toH w τ : ℂ) - (w₀H τ : ℂ))]) hdist
      have := hw_im τ; rw [div_lt_one (by positivity)]; nlinarith
    have hprod_le : ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (z τ) ((γ.out.1 • toH w) τ)‖ * ((γ.out.1 • toH w) τ).im ^ ((k : ℝ) / 2)) ≤
        C ^ Fintype.card (InfinitePlace F) * ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (z τ) ((γ.out.1 • w₀H) τ)‖ * ((γ.out.1 • w₀H) τ).im ^ ((k : ℝ) / 2)) := by
      refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))
        fun τ _ ↦ by simpa [mul_assoc] using hC (z τ) ((γ.out.1 • toH w) τ) ((γ.out.1 • w₀H) τ) (hhyp τ)).trans_eq ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
    have hw_prodIm : m ^ Fintype.card (InfinitePlace F) ≤ prodIm (toH w) :=
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hm_pos.le) fun τ _ ↦ hw_im τ).trans_eq' (by simp [Finset.prod_const])
    have hweight (x : HilbertHalfSpace F) : ‖bpTerm P k φ c c' z γ.out.1 x‖ * (prodIm x) ^ ((k : ℝ) / 2) =
        ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c')‖ * ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card (InfinitePlace F) *
          ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (z τ) ((γ.out.1 • x) τ)‖ * ((γ.out.1 • x) τ).im ^ ((k : ℝ) / 2)) := by
      have hrpow := prod_rpow_eq Finset.univ (fun τ ↦ ((γ.out.1 • x) τ).im) (fun τ _ ↦ (UpperHalfPlane.im_pos _).le) ((k : ℝ) / 2)
      simp only [bpTerm, norm_mul, norm_conj, mul_assoc]; rw [norm_automorphyFactor_mul_prodIm k γ.out.2 x]
      simp only [bergmanKernel, norm_mul, norm_pow, norm_prod, prodIm, hrpow, Finset.prod_mul_distrib]; ring
    have hmain : ‖bpTerm P k φ c c' z γ.out.1 (toH w)‖ * (m ^ Fintype.card (InfinitePlace F)) ^ ((k : ℝ) / 2) ≤
        C ^ Fintype.card (InfinitePlace F) * (‖bpTerm P k φ c c' z γ.out.1 w₀H‖ * (prodIm w₀H) ^ ((k : ℝ) / 2)) := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hm_pos.le _) hw_prodIm (by positivity)) (norm_nonneg _)).trans ?_
      rw [hweight (toH w), hweight w₀H]; exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos (pow_pos hm_pos _) _)] at hmain; exact hmain.trans_eq (by dsimp only [K_ball]; ring)
  let L (γ : GL2PlusQuot 𝔫) (w : InfinitePlace F → ℂ) : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    gTerm γ w • ∑ τ : InfinitePlace F, (-(k : ℂ) / (w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ
  have hL_fderiv (γ : GL2PlusQuot 𝔫) {w : InfinitePlace F → ℂ} (hw : w ∈ halfSpaceSet F) : HasFDerivAt (gTerm γ) (L γ w) w := by
    simpa only [gTerm, L, smul_smul] using (hasFDerivAt_bergmanProd k (γ.out.1⁻¹ • z) hw Finset.univ).const_mul
      (conj (φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c')) * conj (automorphyFactor (k : ℤ) γ.out.1⁻¹ z) *
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)))
  let M_L : ℝ := Fintype.card (InfinitePlace F) * ((k : ℝ) / m) * K_ball
  have hM_L_nn : 0 ≤ M_L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hm_pos.le)) hK_nn
  let u : GL2PlusQuot 𝔫 → ℝ := fun γ ↦ M_L * ‖bpTerm P k φ c c' z γ.out.1 w₀H‖
  have hu : Summable u := (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z w₀H).mul_left M_L
  have hL_bd (γ : GL2PlusQuot 𝔫) {w : InfinitePlace F → ℂ} (hw : w ∈ Metric.ball w₀ m) : ‖L γ w‖ ≤ u γ := by
    have hsum_bd : ‖∑ τ : InfinitePlace F, (-(k : ℂ) / (w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ‖ ≤ Fintype.card (InfinitePlace F) * ((k : ℝ) / m) := by
      calc _ ≤ ∑ _τ : InfinitePlace F, (k : ℝ) / m := (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      have him_ge : m ≤ ‖w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ)‖ :=
        (by have him_eq : (w τ - conj (((γ.out.1⁻¹ • z) τ : UpperHalfPlane) : ℂ)).im = (w τ).im + ((γ.out.1⁻¹ • z) τ).im := by
              simp [Complex.sub_im, Complex.conj_im]
            linarith [hball_im w hw τ, ((γ.out.1⁻¹ • z) τ).im_pos] : m ≤ _).trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
      have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) τ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v τ
      rw [norm_smul, norm_div, norm_neg, Complex.norm_natCast]
      simpa only [mul_one] using mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hm_pos him_ge) hproj (norm_nonneg _) (by positivity)
    rw [norm_smul]; exact (mul_le_mul (hball_term γ hw) hsum_bd (norm_nonneg _) (by positivity)).trans_eq (by dsimp [u, M_L]; ring)
  let g'w₀ : (InfinitePlace F → ℂ) →L[ℂ] ℂ := ∑' γ : GL2PlusQuot 𝔫, L γ w₀
  have hg'sum : Summable fun γ : GL2PlusQuot 𝔫 ↦ L γ w₀ := Summable.of_norm_bounded hu fun γ ↦ hL_bd γ (Metric.mem_ball_self hm_pos)
  let r (γ : GL2PlusQuot 𝔫) (w : InfinitePlace F → ℂ) : ℂ := gTerm γ w - gTerm γ w₀ - (L γ w₀ w - L γ w₀ w₀)
  have hr_eq (γ : GL2PlusQuot 𝔫) (w : InfinitePlace F → ℂ) : r γ w = gTerm γ w - gTerm γ w₀ - L γ w₀ (w - w₀) := by simp [r, map_sub]
  have hr_bd (γ : GL2PlusQuot 𝔫) {w : InfinitePlace F → ℂ} (hw : w ∈ Metric.ball w₀ m) : ‖r γ w‖ ≤ (2 * u γ) * ‖w - w₀‖ := by
    have hfd : ∀ ζ ∈ Metric.ball w₀ m, HasFDerivWithinAt (r γ) (L γ ζ - L γ w₀) (Metric.ball w₀ m) ζ :=
      fun ζ hζ ↦ (((hL_fderiv γ (hball_sub hζ)).sub_const _).sub ((L γ w₀).hasFDerivAt.sub_const _)).hasFDerivWithinAt
    have hnbd : ∀ ζ ∈ Metric.ball w₀ m, ‖L γ ζ - L γ w₀‖ ≤ 2 * u γ :=
      fun ζ hζ ↦ (norm_sub_le _ _).trans (by linarith [hL_bd γ hζ, hL_bd γ (Metric.mem_ball_self hm_pos)])
    simpa [r] using (convex_ball w₀ m).norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnbd (Metric.mem_ball_self hm_pos) hw
  have hdiff : HasFDerivAt g g'w₀ w₀ := by
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    have hu2 : Summable fun γ : GL2PlusQuot 𝔫 ↦ 2 * u γ := hu.mul_left 2
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu2.hasSum (ε / 2) (half_pos hε))
    have hT' : ∑' γ : (Tᶜ : Set (GL2PlusQuot 𝔫)), 2 * u γ.1 < ε / 2 := by
      have hsum_eq := hu2.sum_add_tsum_compl (s := T)
      have hnn : 0 ≤ ∑' γ : (Tᶜ : Set (GL2PlusQuot 𝔫)), 2 * u γ.1 := tsum_nonneg fun γ ↦ mul_nonneg zero_le_two (mul_nonneg hM_L_nn (norm_nonneg _))
      have hdist := hT T le_rfl; rw [Real.dist_eq, abs_of_nonpos (by linarith [hsum_eq])] at hdist; linarith [hsum_eq]
    have hfin_ev : ∀ᶠ w in 𝓝 w₀, ‖w - w₀‖⁻¹ * ‖∑ γ ∈ T, r γ w‖ < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp (hasFDerivAt_iff_tendsto.mp (HasFDerivAt.fun_sum fun γ (_ : γ ∈ T) ↦ hL_fderiv γ hw₀)))
        (ε / 2) (half_pos hε)] with w hw; simpa [hr_eq, Finset.sum_sub_distrib, sum_apply, dist_zero_right] using hw
    filter_upwards [Metric.ball_mem_nhds w₀ hm_pos, hfin_ev] with w hw hwf
    have hs1 : Summable fun γ ↦ gTerm γ w := Summable.of_norm_bounded ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z w₀H).mul_left K_ball) fun γ ↦ hball_term γ hw
    have hs0 : Summable fun γ ↦ gTerm γ w₀ := Summable.of_norm_bounded ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z w₀H).mul_left K_ball) fun γ ↦ hball_term γ (Metric.mem_ball_self hm_pos)
    have hg'app := hg'sum.hasSum.map (ContinuousLinearMap.apply ℂ ℂ (w - w₀)) (ContinuousLinearMap.continuous _)
    have hsL : Summable fun γ ↦ L γ w₀ (w - w₀) := hg'app.summable
    have hg'eq : g'w₀ (w - w₀) = ∑' γ, L γ w₀ (w - w₀) := hg'app.tsum_eq.symm
    have hsum_r : Summable fun γ ↦ r γ w := by simpa only [← hr_eq] using (hs1.sub hs0).sub hsL
    have heq_r : g w - g w₀ - g'w₀ (w - w₀) = ∑' γ, r γ w := by simp only [g, hg'eq]; simp_rw [hr_eq]; rw [← hs1.tsum_sub hs0, ← (hs1.sub hs0).tsum_sub hsL]
    have htail_div : ‖w - w₀‖⁻¹ * ‖∑' γ : (Tᶜ : Set (GL2PlusQuot 𝔫)), r γ.1 w‖ < ε / 2 := by
      by_cases hww : w = w₀
      · simp [hww, half_pos hε]
      · have hpos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww)
        have htail : ‖∑' γ : (Tᶜ : Set (GL2PlusQuot 𝔫)), r γ.1 w‖ ≤ (∑' γ : (Tᶜ : Set (GL2PlusQuot 𝔫)), 2 * u γ.1) * ‖w - w₀‖ :=
          (tsum_of_norm_bounded (((hu.mul_left 2).subtype (· ∈ (Tᶜ : Set (GL2PlusQuot 𝔫)))).mul_right ‖w - w₀‖).hasSum fun γ ↦ hr_bd γ.1 hw).trans_eq tsum_mul_right
        exact (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hpos.le)).trans_lt
          (by rw [mul_comm _ ‖w - w₀‖, inv_mul_cancel_left₀ hpos.ne']; exact hT')
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)), heq_r, ← hsum_r.sum_add_tsum_compl (s := T)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))).trans_lt <| (by rw [mul_add]; exact add_lt_add hwf htail_div : _ < ε / 2 + ε / 2).trans_eq (add_halves ε)
  exact hdiff.differentiableAt.differentiableWithinAt

theorem tendsto_slash_conj_bergmanPoincareKernel_atImInfty (P : PolarizationData F) {k : ℕ}
    (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (c c' : NarrowClassGroup F) (z : HilbertHalfSpace F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    Tendsto (slash (k : ℤ) γ (fun w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w)))
      atImInfty (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := bergmanPoincareKernel_weighted_bound_of_fixed_z P hk 𝔫 hφ c c' z
  have hle : ∀ w : HilbertHalfSpace F,
      ‖slash (k : ℤ) γ (fun w ↦ conj (bergmanPoincareKernel P k 𝔫 φ c c' z w)) w‖ ≤ M * (prodIm w) ^ (-((k : ℝ) / 2)) := fun w ↦ by
    have hsum : ‖bergmanPoincareKernel P k 𝔫 φ c c' z (γ • w)‖ ≤ _ := norm_tsum_le_tsum_norm (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z (γ • w))
    have hbd := hM (γ • w); rw [← norm_automorphyFactor_mul_prodIm k hγ w] at hbd
    have hw0 : 0 ≤ prodIm w := (prod_im_pos w).le; have hpos : 0 < (prodIm w) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (prod_im_pos w) _
    have h1 : ‖automorphyFactor (k : ℤ) γ w‖ * ‖bergmanPoincareKernel P k 𝔫 φ c c' z (γ • w)‖ * (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
      linarith [(mul_le_mul_of_nonneg_right hsum (mul_nonneg (norm_nonneg _) hpos.le)).trans hbd,
        (by ring : ‖automorphyFactor (k : ℤ) γ w‖ * ‖bergmanPoincareKernel P k 𝔫 φ c c' z (γ • w)‖ *
          (prodIm w) ^ ((k : ℝ) / 2) = ‖bergmanPoincareKernel P k 𝔫 φ c c' z (γ • w)‖ * (‖automorphyFactor (k : ℤ) γ w‖ * (prodIm w) ^ ((k : ℝ) / 2)))]
    simp only [slash, norm_mul, Complex.norm_conj]; rwa [Real.rpow_neg hw0, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have hprod_top : Tendsto (prodIm : HilbertHalfSpace F → ℝ) atImInfty atTop := by
    let τ₀ : InfinitePlace F := Classical.arbitrary _
    have him (τ : InfinitePlace F) : Tendsto (fun w : HilbertHalfSpace F ↦ (w τ).im) atImInfty atTop :=
      (Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun w : HilbertHalfSpace F ↦ fun v ↦ (w v).im) atImInfty (Filter.pi fun _ ↦ atTop))) τ
    refine tendsto_atTop_mono' atImInfty ?_ (him τ₀)
    filter_upwards [Filter.eventually_all.mpr fun τ ↦ (him τ).eventually_ge_atTop 1] with w hw
    have hprod1 := Finset.prod_le_prod₀ (s := Finset.univ.erase τ₀) (fun _ _ ↦ zero_le_one) fun τ _ ↦ hw τ
    calc (w τ₀).im = (w τ₀).im * ∏ _τ ∈ Finset.univ.erase τ₀, (1 : ℝ) := by simp
      _ ≤ (w τ₀).im * ∏ τ ∈ Finset.univ.erase τ₀, (w τ).im := mul_le_mul_of_nonneg_left hprod1 (w τ₀).im_pos.le
      _ = prodIm w := Finset.mul_prod_erase Finset.univ (fun τ ↦ (w τ).im) (Finset.mem_univ τ₀)
  exact squeeze_zero_norm hle (by simpa using (((tendsto_rpow_neg_atTop (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith : 0 < (k : ℝ) / 2)).comp hprod_top).const_mul M))

theorem poincareAdelicAdj_mem_cuspForms (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    poincareAdelicAdj P k 𝔫 φ c z ∈ CuspForms (k : ℤ) (K1 𝔫) :=
  ofComponents_mem_CuspForms P
    (fun c' _ hδ ↦ slash_conj_bergmanPoincareKernel P hk 𝔫 hZ hφ c c' z hδ)
    (fun c' ↦ isHolomorphic_conj_bergmanPoincareKernel P hk 𝔫 hφ c c' z)
    (fun c' _ hγ ↦ tendsto_slash_conj_bergmanPoincareKernel_atImInfty P hk 𝔫 hφ c c' z hγ)

theorem poincareAdelicAdj_component (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z w : HilbertHalfSpace F) :
    poincareAdelicAdj P k 𝔫 φ c z w (componentRep P c') =
      conj (bergmanPoincareKernel P k 𝔫 φ c c' z w) :=
  congrFun (component_ofComponents P
    (fun c'' _ hδ ↦ slash_conj_bergmanPoincareKernel P hk 𝔫 hZ hφ c c'' z hδ) c') w

/-- Petersson pairing of `poincareAdelicAdj` with any cusp form `f` reproduces `(T_φ f)_c(z)`. -/
theorem peterssonInner_poincareAdelicAdj (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F)
    {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫)) :
    peterssonInner (k : ℤ) 𝔫
        ⟨poincareAdelicAdj P k 𝔫 φ c z, poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c z⟩
        ⟨f, hf⟩ =
      gl2ConvOp (K1 𝔫) φ f z (componentRep P c) := by
  rw [← hilbertPetersson_eq_peterssonInner P k 𝔫 (poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c z) hf,
    hilbertPetersson, gl2ConvOp_eq_bergman_integral P hk 𝔫 hZ hφ hf c z]
  refine tsum_congr fun c' ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp_rw [poincareAdelicAdj_component P hk 𝔫 hZ hφ c c' z, Complex.conj_conj]

end Lib.HilbertGalois
