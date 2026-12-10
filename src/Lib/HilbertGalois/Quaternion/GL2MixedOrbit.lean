module

public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
public import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
import Lib.Speed

/-!
# Single-orbit vanishing for elements hyperbolic at at least one real place

Round-7 ticket:
* `integral_bergmanDiag_mixed_orbit_eq_zero`: kills the orbital integral of any integrable
  `bergmanDiag P k φ c y.out.1` with a real hyperbolic place `τ₀` via `GL2RealHypCoords`,
  `integral_quotMeasureSubgroup_eq_zero_of_prod_factor`, and `integral_hypKernel1D_eq_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private def smulUhpEquiv (h : GL (Fin 2) ℝ) : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun z := h • z
  invFun z := h⁻¹ • z
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_const_smul h
  measurable_invFun := measurable_const_smul h⁻¹

private def realHypCoordEquiv (τ₀ : InfinitePlace F) (h : GL (Fin 2) ℝ) :
    ℝ × (ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)) ≃ᵐ HilbertHalfSpace F :=
  letI : Unique {τ : InfinitePlace F // τ = τ₀} :=
    ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  let e1 : ℝ × (ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)) ≃ᵐ
      (ℝ × ℝ) × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) :=
    MeasurableEquiv.prodAssoc.symm
  let e2 : (ℝ × ℝ) × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) ≃ᵐ
      UpperHalfPlane × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) :=
    uhpUTEquiv.prodCongr (MeasurableEquiv.refl _)
  let e3 : UpperHalfPlane × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) ≃ᵐ
      UpperHalfPlane × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) :=
    (smulUhpEquiv h⁻¹).prodCongr (MeasurableEquiv.refl _)
  let e4 : UpperHalfPlane × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) ≃ᵐ
      ({τ : InfinitePlace F // τ = τ₀} → UpperHalfPlane) ×
        ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) :=
    (MeasurableEquiv.piUnique (fun _ : {τ : InfinitePlace F // τ = τ₀} ↦ UpperHalfPlane)).symm.prodCongr
      (MeasurableEquiv.refl _)
  let e5 : ({τ : InfinitePlace F // τ = τ₀} → UpperHalfPlane) ×
      ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) ≃ᵐ HilbertHalfSpace F :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ UpperHalfPlane) (· = τ₀)).symm
  e1.trans (e2.trans (e3.trans (e4.trans e5)))

private lemma measurePreserving_realHypCoordEquiv (τ₀ : InfinitePlace F) (h : GL (Fin 2) ℝ) :
    MeasurePreserving (realHypCoordEquiv (F := F) τ₀ h)
      ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).prod
          (volume : Measure ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane))))
      volume := by
  let _ : Unique {τ : InfinitePlace F // τ = τ₀} :=
    ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        ℝ × (ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)) →
        (ℝ × ℝ) × ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane))
      (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
    (MeasureTheory.volume_preserving_prodAssoc
      (α₁ := ℝ) (β₁ := ℝ) (γ₁ := {τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)).symm
  have h2 : MeasurePreserving
      (uhpUTEquiv.prodCongr (MeasurableEquiv.refl ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)))
      ((volume.prod volume).prod volume) (volume.prod volume) :=
    measurePreserving_uhpUTEquiv.prod (MeasurePreserving.id _)
  have h3 : MeasurePreserving
      ((smulUhpEquiv h⁻¹).prodCongr (MeasurableEquiv.refl ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasureTheory.measurePreserving_smul h⁻¹ volume).prod (MeasurePreserving.id _)
  have h4 : MeasurePreserving
      ((MeasurableEquiv.piUnique (fun _ : {τ : InfinitePlace F // τ = τ₀} ↦ UpperHalfPlane)).symm.prodCongr
        (MeasurableEquiv.refl ({τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasureTheory.measurePreserving_piUnique
      (fun _ : {τ : InfinitePlace F // τ = τ₀} ↦ (volume : Measure UpperHalfPlane))).symm.prod
      (MeasurePreserving.id _)
  have h5 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ UpperHalfPlane) (· = τ₀)).symm
      ((Measure.pi fun _ ↦ (volume : Measure UpperHalfPlane)).prod
        (Measure.pi fun _ ↦ (volume : Measure UpperHalfPlane)))
      (Measure.pi fun _ ↦ (volume : Measure UpperHalfPlane)) := by
    convert (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : InfinitePlace F ↦ (volume : Measure UpperHalfPlane)) (· = τ₀)).symm
  change MeasurePreserving (realHypCoordEquiv (F := F) τ₀ h) _ (Measure.pi fun _ ↦ volume)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma realHypCoordEquiv_apply (τ₀ : InfinitePlace F) (h : GL (Fin 2) ℝ)
    (u t : ℝ) (w' : {τ : InfinitePlace F // τ ≠ τ₀} → UpperHalfPlane) (τ : InfinitePlace F) :
    realHypCoordEquiv τ₀ h (u, (t, w')) τ =
      if hτ : τ = τ₀ then h⁻¹ • uhpUTEquiv (u, t) else w' ⟨τ, hτ⟩ := by
  let _ : Unique {τ : InfinitePlace F // τ = τ₀} :=
    ⟨⟨⟨τ₀, rfl⟩⟩, fun ⟨_, hτ⟩ ↦ Subtype.ext hτ⟩
  simp [realHypCoordEquiv, smulUhpEquiv]
  split_ifs <;> rfl

private lemma measurable_bergmanDiag1D (k : ℕ) (g : GL (Fin 2) ℝ) :
    Measurable (bergmanDiag1D k g) := by
  have hzpow : Measurable (fun z : ℂ ↦ z ^ (-(k : ℤ))) := by
    simp_rw [zpow_neg, zpow_natCast]
    exact (measurable_id.pow_const k).inv
  have hcoe : Measurable (fun w : UpperHalfPlane ↦ (w : ℂ)) := UpperHalfPlane.continuous_coe.measurable
  have hsmul : Measurable (fun w : UpperHalfPlane ↦ ((g • w : UpperHalfPlane) : ℂ)) :=
    hcoe.comp (measurable_const_smul g)
  have hbf : Measurable (fun w : UpperHalfPlane ↦ bergmanFactor1D k w (g • w)) :=
    hzpow.comp ((hcoe.sub (Complex.continuous_conj.measurable.comp hsmul)).div_const _)
  have hden : Measurable (fun w : UpperHalfPlane ↦ UpperHalfPlane.denom g w) := by
    change Measurable (fun w : UpperHalfPlane ↦ ((g.1 1 0 : ℝ) : ℂ) * (w : ℂ) + ((g.1 1 1 : ℝ) : ℂ))
    exact (measurable_const.mul hcoe).add measurable_const
  have him : Measurable (fun w : UpperHalfPlane ↦ ((w.im : ℝ) ^ k : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp UpperHalfPlane.continuous_im.measurable).pow_const k
  unfold bergmanDiag1D
  exact (hbf.mul (Complex.continuous_conj.measurable.comp
    (measurable_const.mul (hzpow.comp hden)))).mul him

section TotallyReal

variable [NumberField.IsTotallyReal F]

private lemma bergmanDiag_stabilizer_inv (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (y : GL2PlusQuot 𝔫)
    (s : MulAction.stabilizer (projGamma P 𝔫 c) y) (z : HilbertHalfSpace F) :
    bergmanDiag P k φ c y.out.1 (s • z) = bergmanDiag P k φ c y.out.1 z := by
  have hs_act : s • z = s.1.out.1 • z := by
    change s.1 • z = s.1.out.1 • z
    conv_lhs => rw [← QuotientGroup.out_eq' s.1]
    rfl
  have hs_y : s.1 • y = y := s.2
  have hs_y' : s.1 • (QuotientGroup.mk y.out : GL2PlusQuot 𝔫) = QuotientGroup.mk y.out := by
    rwa [QuotientGroup.out_eq' y]
  have hmk : (QuotientGroup.mk
      (⟨s.1.out.1 * y.out.1 * s.1.out.1⁻¹, by
        rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
        exact mem_GL2Plus_iff.mp y.out.2⟩ : GL2Plus F) : GL2PlusQuot 𝔫) =
      QuotientGroup.mk y.out := by
    have hact_y : s.1 • (QuotientGroup.mk y.out : GL2PlusQuot 𝔫) =
        QuotientGroup.mk ⟨s.1.out.1 * y.out.1 * s.1.out.1⁻¹, by
          rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
          exact mem_GL2Plus_iff.mp y.out.2⟩ := by
      conv_lhs => rw [← QuotientGroup.out_eq' s.1]
      rfl
    exact hact_y.symm.trans hs_y'
  have hmem : y.out.1⁻¹ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) ∈ gl2CenterUnitsIn 𝔫 :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hmk.symm)
  set a₀ : GL (Fin 2) F := y.out.1⁻¹ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹)
  have hconj_eq : s.1.out.1 * y.out.1 * s.1.out.1⁻¹ = y.out.1 * a₀ := by
    simp [a₀]
  obtain ⟨⟨α, hα⟩, ha₀K⟩ := hmem
  have hcomm : diagEmb a₀ * componentRep P c = componentRep P c * diagEmb a₀ := by
    apply Units.ext; ext i j
    simp [← hα, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
      Matrix.diagonal_mul, mul_comm]
  have harg : (componentRep P c)⁻¹ * diagEmb (y.out.1 * a₀) * componentRep P c =
      ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) * diagEmb a₀ := by
    simp only [map_mul, mul_assoc, hcomm]
  rw [hs_act, ← bergmanDiag_conj_smul P k 𝔫 hφ c s.1.out.2 y.out.2 z, hconj_eq,
    bergmanDiag, bergmanDiag, harg, hφ.2.1 (diagEmb a₀) ha₀K,
    bergmanDiagArch_mul_center 𝔫 hZ y.out.2 ⟨⟨α, hα⟩, ha₀K⟩]

/-- Any `y ∈ GL2PlusQuot 𝔫` that is hyperbolic at some real place `τ₀` and integrable modulo its
`projGamma P 𝔫 c`-stabilizer has identically zero orbital integral. -/
theorem integral_bergmanDiag_mixed_orbit_eq_zero (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (y : GL2PlusQuot 𝔫)
    (hy : ∃ τ : InfinitePlace F, IsHyperbolicAtPlace y.out.1 τ)
    (hint : Integrable (bergmanDiag P k φ c y.out.1)
      (quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y))) :
    ∫ z, bergmanDiag P k φ c y.out.1 z
      ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y)) = 0 := by
  obtain ⟨τ₀, hτ₀⟩ := hy
  let S := MulAction.stabilizer (projGamma P 𝔫 c) y
  have hM_det : 0 < ((toGLReal τ₀ y.out.1).det : ℝ) := toGLReal_det_pos y.out.2 τ₀
  have hM_hyp : 4 * ((toGLReal τ₀ y.out.1).det : ℝ) <
      (Matrix.trace ((toGLReal τ₀ y.out.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 := by
    have hdet_eq : ((toGLReal τ₀ y.out.1).det : ℝ) = realEmb τ₀ (y.out.1.det : F) := by
      simp [toGLReal, RingHom.map_det]
    have htr_eq : Matrix.trace ((toGLReal τ₀ y.out.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        realEmb τ₀ (Matrix.trace (y.out.1 : Matrix (Fin 2) (Fin 2) F)) := by
      simp [toGLReal, Matrix.trace]
    rw [hdet_eq, htr_eq]
    exact hτ₀
  obtain ⟨h, a, b, ha, hb, hh_det, hab_pos, hab_ne, hconj⟩ :=
    exists_gl2Pos_conj_diag hM_det hM_hyp
  let I₀ := {τ : InfinitePlace F // τ ≠ τ₀}
  let W := ℝ × (I₀ → UpperHalfPlane)
  let ν : Measure W := volume.prod volume
  let e : ℝ × W ≃ᵐ HilbertHalfSpace F := realHypCoordEquiv τ₀ h
  have hmp : MeasurePreserving e (volume.prod ν) volume :=
    measurePreserving_realHypCoordEquiv τ₀ h
  let smulW (s : S) (w : W) : W :=
    (Real.log ((h * toGLReal τ₀ s.1.out.1 * h⁻¹).1 0 0 /
        (h * toGLReal τ₀ s.1.out.1 * h⁻¹).1 1 1) + w.1,
      fun τ ↦ toGLReal τ.1 s.1.out.1 • w.2 τ)
  have hstab_eq : ∀ (s : S) (u : ℝ) (w : W), s • e (u, w) = e (u, smulW s w) := by
    intro s u ⟨t, w'⟩
    have hstab := (stab_diag_at_place P 𝔫 c τ₀ hab_pos hab_ne hconj s).2.2.2 u t
    have hstab' : toGLReal τ₀ s.1.out.1 • (h⁻¹ • uhpUTEquiv (u, t)) =
        h⁻¹ • uhpUTEquiv (u, Real.log ((h * toGLReal τ₀ s.1.out.1 * h⁻¹).1 0 0 /
          (h * toGLReal τ₀ s.1.out.1 * h⁻¹).1 1 1) + t) := by
      have h1 := congrArg (fun p ↦ h⁻¹ • uhpUTEquiv p) hstab
      simpa [uhpUTEquiv.apply_symm_apply] using h1
    funext τ
    have hs_act : (s • e (u, (t, w'))) τ = toGLReal τ s.1.out.1 • e (u, (t, w')) τ := by
      change (s.1 • e (u, (t, w'))) τ = _
      conv_lhs => rw [← QuotientGroup.out_eq' s.1]
      rfl
    rw [hs_act, realHypCoordEquiv_apply, realHypCoordEquiv_apply]
    by_cases hτ : τ = τ₀
    · subst hτ
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact hstab'
    · rw [dite_eq_right hτ, dite_eq_right hτ]
  have honeW : ∀ w : W, smulW 1 w = w := fun w ↦ by
    have h_eq : e (0, smulW 1 w) = e (0, w) := by
      rw [← hstab_eq 1 0 w, one_smul]
    exact (Prod.ext_iff.mp (e.injective h_eq)).2
  have hmulW : ∀ s₁ s₂ : S, ∀ w : W, smulW (s₁ * s₂) w = smulW s₁ (smulW s₂ w) :=
    fun s₁ s₂ w ↦ by
      have h_eq : e (0, smulW (s₁ * s₂) w) = e (0, smulW s₁ (smulW s₂ w)) := by
        rw [← hstab_eq (s₁ * s₂) 0 w, mul_smul, hstab_eq s₂ 0 w, hstab_eq s₁ 0 (smulW s₂ w)]
      exact (Prod.ext_iff.mp (e.injective h_eq)).2
  let _ : MulAction S W :=
    { smul := smulW
      one_smul := honeW
      mul_smul := hmulW }
  have heq : ∀ (s : S) (u : ℝ) (w : W), s • e (u, w) = e (u, s • w) := hstab_eq
  let C₁ : ℂ :=
    φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) *
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F))
  let C₂ : ℂ :=
    (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) * (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ)
  let f : HilbertHalfSpace F → ℂ := bergmanDiag P k φ c y.out.1
  let f₁ : ℝ → ℂ := hypKernel1D k (a / b)
  let f₂ : W → ℂ := fun w ↦ (C₁ * C₂) * ∏ τ : I₀, bergmanDiag1D k (toGLReal τ.1 y.out.1) (w.2 τ)
  have hf : Measurable f := by
    have heq_f : f = fun z ↦
        C₁ * ∏ τ : InfinitePlace F, bergmanDiag1D k (toGLReal τ y.out.1) (z τ) :=
      funext fun z ↦ bergmanDiag_eq_prod_1D P k φ c y.out.2 z
    rw [heq_f]
    exact measurable_const.mul (Finset.measurable_prod Finset.univ fun τ _ ↦
      (measurable_bergmanDiag1D k (toGLReal τ y.out.1)).comp (measurable_pi_apply τ))
  have hf₁ : Measurable f₁ := by
    unfold f₁ hypKernel1D
    fun_prop
  have hf₂ : Measurable f₂ :=
    measurable_const.mul (Finset.measurable_prod Finset.univ fun τ _ ↦
      (measurable_bergmanDiag1D k (toGLReal τ.1 y.out.1)).comp
        ((measurable_pi_apply τ).comp measurable_snd))
  have hfac : ∀ u w, f (e (u, w)) = f₁ u * f₂ w := fun u ⟨t, w'⟩ ↦ by
    change bergmanDiag P k φ c y.out.1 (e (u, (t, w'))) =
      f₁ u * ((C₁ * C₂) * ∏ τ : I₀, bergmanDiag1D k (toGLReal τ.1 y.out.1) (w' τ))
    rw [bergmanDiag_eq_prod_1D P k φ c y.out.2 (e (u, (t, w')))]
    have hprod_split :
        (∏ τ : InfinitePlace F, bergmanDiag1D k (toGLReal τ y.out.1) (e (u, (t, w')) τ)) =
          bergmanDiag1D k (toGLReal τ₀ y.out.1) (e (u, (t, w')) τ₀) *
            ∏ τ : I₀, bergmanDiag1D k (toGLReal τ.1 y.out.1) (w' τ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      congr 1
      refine Finset.prod_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun τ _ ↦ ⟨τ.1, Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩, rfl⟩)
        fun τ hτ ↦ ?_
      rw [realHypCoordEquiv_apply, dite_eq_right (Finset.mem_erase.mp hτ).1]
    have hτ₀_eq :
        bergmanDiag1D k (toGLReal τ₀ y.out.1) (e (u, (t, w')) τ₀) = C₂ * f₁ u := by
      rw [realHypCoordEquiv_apply, dite_eq_left rfl,
        bergmanDiag1D_conj_smul k hM_det hh_det hconj (uhpUTEquiv (u, t)),
        bergmanDiag1D_diag_eq_hypKernel1D hab_pos u t]
    rw [hprod_split, hτ₀_eq]
    change C₁ * (C₂ * f₁ u * ∏ τ : I₀, bergmanDiag1D k (toGLReal τ.1 y.out.1) (w' τ)) = _
    ring
  have hab_div_pos : 0 < a / b := by
    rcases mul_pos_iff.mp hab_pos with ⟨ha_pos, hb_pos⟩ | ⟨ha_neg, hb_neg⟩
    · exact div_pos ha_pos hb_pos
    · exact div_pos_of_neg_of_neg ha_neg hb_neg
  have hab_div_ne : a / b ≠ 1 := fun h1 ↦ hab_ne (eq_of_div_eq_one h1)
  have hzero : ∫ u : ℝ, f₁ u = 0 :=
    integral_hypKernel1D_eq_zero (by omega) hab_div_pos hab_div_ne
  exact integral_quotMeasureSubgroup_eq_zero_of_prod_factor P 𝔫 c S e hmp heq hf hint
    (bergmanDiag_stabilizer_inv P k 𝔫 hZ hφ c y) hf₁ hf₂ hfac hzero

end TotallyReal

end Lib.HilbertGalois
