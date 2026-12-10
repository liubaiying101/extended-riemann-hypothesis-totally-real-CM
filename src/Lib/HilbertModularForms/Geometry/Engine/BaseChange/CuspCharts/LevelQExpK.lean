module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreCoords
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma

/-!
# Level-`r^i r² n` Function-Field `q`-Expansion `exists_rmAugLevelQExpK` on `K(C_aug)` (`M2b`)

Constructs an injective function-field `q`-expansion homomorphism
`qExpK : K(C_aug) →+* FractionRing (RMLevelTorsionQ0Ring P he hn hr i O)`
compatible with `rmAugNullChartToFormalRingQ0` on `Γ(C0, V₀)` via the Segre projective chart
`W = (rmAugLevelSegreBundle C_aug).opens b₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open New New.LineBundle
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section LevelQExpK

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma segre_c0_section_eq {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0)
    (k₀ : RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n))
    (hW : IsAffineOpen ((rmAugLevelSegreBundle C_aug).opens
      (fun b ↦ match b with | false => k₀ | true => Sum.inl 0)))
    (π_W : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O →+*
      Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens
        (fun b ↦ match b with | false => k₀ | true => Sum.inl 0)))
    (hπ_eval : ∀ {A : CommRingCat} {t : Spec A ⟶ C_aug.scheme.left},
      LandsIn t ((rmAugLevelSegreBundle C_aug).opens
        (fun b ↦ match b with | false => k₀ | true => Sum.inl 0)) →
      ∀ P_pol, PointFn.ofSection (π_W P_pol) A t =
        MvPolynomial.eval₂Hom (CommRingCat.Hom.hom (Spec.preimage (t ≫ C_aug.scheme.hom)))
          (fun j ↦ (rmAugLevelSegreBundle C_aug).transition
            (fun b ↦ match b with | false => k₀ | true => Sum.inl 0) j A t) P_pol)
    (π₀ : MvPolynomial (RMLevelIndex P e (r * r * n) ⊕ Unit) O →+*
      Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)))
    (hπ₀_eval : ∀ {A : CommRingCat} {t : Spec A ⟶ C0.scheme.left},
      LandsIn t ((rmAugC0Bundle C0).opens (Sum.inl 0)) →
      ∀ Q, PointFn.ofSection (π₀ Q) A t =
        MvPolynomial.eval₂Hom (CommRingCat.Hom.hom (Spec.preimage (t ≫ C0.scheme.hom)))
          (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j A t) Q)
    (hW_le : (rmAugLevelSegreBundle C_aug).opens
        (fun b ↦ match b with | false => k₀ | true => Sum.inl 0) ≤
      (rmAugProjNull C_aug).left ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0))
    (Q : MvPolynomial (RMLevelIndex P e (r * r * n) ⊕ Unit) O) :
    let liftIdx : (RMLevelIndex P e (r * r * n) ⊕ Unit) →
        ((b : Bool) → RMAugLevelSegreIdx P e n r i b) :=
      fun j b ↦ match b with | false => k₀ | true => j
    (rmAugProjNull C_aug).left.appLE _ _ hW_le (π₀ Q) = π_W (MvPolynomial.rename liftIdx Q) := by
  intro liftIdx
  let b₀ : (b : Bool) → RMAugLevelSegreIdx P e n r i b :=
    fun b ↦ match b with | false => k₀ | true => Sum.inl 0
  have hagree (τ : HilbertHalfSpace F)
      (hlands : LandsIn (C_aug.point τ).left ((rmAugLevelSegreBundle C_aug).opens b₀)) :
      PointFn.ofSection ((rmAugProjNull C_aug).left.appLE _ _ hW_le (π₀ Q)) (.of ℂ)
          (C_aug.point τ).left =
        PointFn.ofSection (π_W (MvPolynomial.rename liftIdx Q)) (.of ℂ) (C_aug.point τ).left := by
    have hcoords := isHomogeneousCoords_segreFval he hn hr i C_aug τ
    have hunit0 : IsUnit (segreFval P e n r i b₀ τ) := (hcoords.landsIn_iff_isUnit b₀).mp hlands
    have hFprod_ne := left_ne_zero_of_mul hunit0.ne_zero
    have haug0_ne := right_ne_zero_of_mul hunit0.ne_zero
    have hcomp : (C_aug.point τ).left ≫ (rmAugProjNull C_aug).left = (C0.point τ).left :=
      congrArg Over.Hom.left (rmAugProjNull_comp_point C_aug τ)
    have hlands₀ : LandsIn (C0.point τ).left ((rmAugC0Bundle C0).opens (Sum.inl 0)) := by
      rw [← hcomp]; exact fun z _ ↦ hW_le (hlands trivial)
    have hbase_C0 : CommRingCat.Hom.hom (Spec.preimage ((C0.point τ).left ≫ C0.scheme.hom)) = ιO := by
      rw [Over.w (C0.point τ)]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
      rw [Spec.preimage_map]; rfl
    have hcoords₀ : (rmAugC0Bundle C0).IsHomogeneousCoords (C0.point τ).left
        (rmAugNullCoords P e n r τ) := by
      dsimp only [rmAugC0Bundle]
      rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ
    rw [show PointFn.ofSection ((rmAugProjNull C_aug).left.appLE _ _ hW_le (π₀ Q)) (.of ℂ)
          (C_aug.point τ).left = PointFn.ofSection (π₀ Q) (.of ℂ) (C0.point τ).left by
        rw [← hcomp]; exact PointFn.ofSection_appLE (rmAugProjNull C_aug).left hW_le (π₀ Q) hlands,
      hπ₀_eval hlands₀ Q, hπ_eval hlands (MvPolynomial.rename liftIdx Q), hbase_C0,
      hbase_aug_eq C_aug τ, MvPolynomial.eval₂Hom_rename]
    refine congrArg (fun g ↦ MvPolynomial.eval₂Hom ιO g Q) (funext fun j ↦ ?_)
    change (rmAugC0Bundle C0).transition (Sum.inl 0) j (.of ℂ) (C0.point τ).left =
      (rmAugLevelSegreBundle C_aug).transition b₀ (liftIdx j) (.of ℂ) (C_aug.point τ).left
    rw [hcoords₀.transition_eq_mul_inverse (Ne.isUnit haug0_ne) j,
      hcoords.transition_eq_mul_inverse hunit0 (liftIdx j)]
    dsimp only [b₀] at hFprod_ne haug0_ne
    simp only [Ring.inverse_eq_inv', segreFval, liftIdx, b₀]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ hFprod_ne]
  have h_ext := C_aug.isSeparatingFamily.pointFn_ext
    (PointFn.isRegularOn_ofSection ((rmAugProjNull C_aug).left.appLE _ _ hW_le (π₀ Q)))
    (PointFn.isRegularOn_ofSection (π_W (MvPolynomial.rename liftIdx Q)))
    hagree Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀) hW.fromSpec
    (landsIn_fromSpec hW (𝟙 _))
  rwa [← Category.id_comp hW.fromSpec, ← Spec.map_id,
    PointFn.ofSection_map_fromSpec, PointFn.ofSection_map_fromSpec] at h_ext

/-- **Main M2b `qExpK` theorem:** exists an injective function-field `q`-expansion homomorphism
`qExpK : K(C_aug) →+* FractionRing (RMLevelTorsionQ0Ring P he hn hr i O)` compatible with
`rmAugNullChartToFormalRingQ0` on `Γ(C0, V₀)`. -/
theorem exists_rmAugLevelQExpK {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ₁ : Oˣ) (hζ₁ : ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (ζ_T : Oˣ) (hζ_T : ιO ζ_T = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
    ∃ qExpK : C_aug.scheme.left.functionField →+*
        FractionRing (RMLevelTorsionQ0Ring P he hn hr i O),
      ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
        qExpK (augC0ToFuncFieldAny X C_aug b) =
          algebraMap _ _ (rmAugToTorsionQ0 P he hn hr i O
            (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 b)) := by
  intro _ _
  let N := r * r * n; let N₁ := r ^ i * N
  have _ : ∀ b : Bool, Finite (RMAugLevelSegreIdx P e n r i b) := fun b ↦ by
    cases b <;> infer_instance
  have _ : Finite ((b : Bool) → RMAugLevelSegreIdx P e n r i b) := inferInstance
  have hζ₁_pow : ζ₁ ^ Nat.card (RMLevelIndex P e N₁) = 1 := by
    apply Units.ext; apply hιO
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, hζ₁]
    dsimp only [zetaLevelTorsionComplex, N₁]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  have hζT_pow : ζ_T ^ Nat.card (RMLevelIndex P e N) = 1 := by
    apply Units.ext; apply hιO
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, hζ_T]
    dsimp only [zetaLevelComplex, N]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  obtain ⟨τ₁, hτ₁_den⟩ := exists_tau_augDenom_ne_zero P he hn hr
  choose k₀ hk₀ using fun ω : RMLevelIndex P e N₁ ↦
    exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ₁ hr1 (rmLevelLift P e N₁ τ₁ ω)
  let b₀ : (b : Bool) → RMAugLevelSegreIdx P e n r i b :=
    fun b ↦ match b with | false => k₀ | true => Sum.inl 0
  let W := (rmAugLevelSegreBundle C_aug).opens b₀
  have hex := (isProjEmbedding_rmAugLevelSegreBundle C_aug).exists_affine_chart b₀
  let hW : IsAffineOpen W := Classical.choose hex
  let hch := Classical.choose_spec hex
  let π_W := Classical.choose hch
  have hπ_W := Classical.choose_spec hch
  let num := segreNum he hn hr i hζ₁_pow hζT_pow
  have hnum_conv := isConvergentQSeries_segreNum he hn hr i hζ₁ hζ_T hζ₁_pow hζT_pow
  have hFval_b0_ne : segreFval P e n r i b₀ τ₁ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ω _ ↦
      mul_ne_zero (rmLevelTorsionScale_ne_zero P e n r i τ₁ ω) (hk₀ ω)) hτ₁_den
  have hden_ne : num b₀ ≠ 0 := fun h0 ↦ by
    have hsum0 := (hnum_conv b₀ τ₁).2
    dsimp only [num] at h0
    rw [h0, show (0 : RMLevelTorsionQ0Ring P he hn hr i O).1 = 0 from rfl, map_zero] at hsum0
    exact hFval_b0_ne (hsum0.unique (hasSum_zero_formalQSeries τ₁))
  let constQ := formalRingQ0ConstRingHom (rmLevelTorsionQLattice P he hn hr i)
    (rmLevelTorsionUnitSubgroup P e n r i) (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) O
  let algK := algebraMap (RMLevelTorsionQ0Ring P he hn hr i O)
    (FractionRing (RMLevelTorsionQ0Ring P he hn hr i O))
  let evK := MvPolynomial.eval₂Hom (algK.comp constQ) (fun α ↦ algK (num α) / algK (num b₀))
  let φ_W : Γ(C_aug.scheme.left, W) →+* FractionRing (RMLevelTorsionQ0Ring P he hn hr i O) :=
    (Ideal.Quotient.lift (RingHom.ker π_W) evK
      (fun P_pol hP ↦ segre_ker_evK hιO C_aug b₀ π_W (fun hlands ↦ hπ_W.2.2 hlands) num hnum_conv
        hden_ne P_pol hP)).comp
      (RingHom.quotientKerEquivOfSurjective hπ_W.1).symm.toRingHom
  have hφ_W_apply (P_pol : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O) :
      φ_W (π_W P_pol) = evK P_pol := by
    dsimp only [φ_W]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl
  have hφ_W_inj : Function.Injective φ_W := by
    rw [injective_iff_map_eq_zero]; intro b hb
    obtain ⟨P_pol, rfl⟩ := hπ_W.1 b
    rw [hφ_W_apply] at hb
    exact segre_evK_zero_imp_section_zero C_aug b₀ hW π_W (fun hlands ↦ hπ_W.2.2 hlands)
      num hnum_conv hden_ne P_pol hb
  have hW_ne : Nonempty W :=
    ⟨⟨(C_aug.point τ₁).left (IsLocalRing.closedPoint ℂ),
      (((isHomogeneousCoords_segreFval he hn hr i C_aug τ₁).landsIn_iff_isUnit b₀).mpr
        (Ne.isUnit hFval_b0_ne)) trivial⟩⟩
  let _ : Algebra Γ(C_aug.scheme.left, W) C_aug.scheme.left.functionField :=
    (C_aug.scheme.left.germToFunctionField W).hom.toAlgebra
  have _ : IsFractionRing Γ(C_aug.scheme.left, W) C_aug.scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen C_aug.scheme.left W hW
  refine ⟨IsFractionRing.lift hφ_W_inj, fun b ↦ ?_⟩
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have hW_le : W ≤ (rmAugProjNull C_aug).left ⁻¹ᵁ V₀ := iInf_le _ true
  have _ : Nonempty ((rmAugProjNull C_aug).left ⁻¹ᵁ V₀) := ⟨⟨hW_ne.some.1, hW_le hW_ne.some.2⟩⟩
  have hgerm_eq : augC0ToFuncFieldAny X C_aug b =
      algebraMap Γ(C_aug.scheme.left, W) C_aug.scheme.left.functionField
        ((rmAugProjNull C_aug).left.appLE V₀ W hW_le b) := by
    change C_aug.scheme.left.germToFunctionField _ ((rmAugProjNull C_aug).left.app V₀ b) =
      C_aug.scheme.left.germToFunctionField W ((rmAugProjNull C_aug).left.appLE V₀ W hW_le b)
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply C_aug.scheme.left.presheaf (homOfLE hW_le)
      (genericPoint C_aug.scheme.left) _ _).symm
  rw [hgerm_eq, IsFractionRing.lift_algebraMap]
  have hex₀ := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)
  let π₀ := Classical.choose (Classical.choose_spec hex₀)
  have hπ₀ := Classical.choose_spec (Classical.choose_spec hex₀)
  obtain ⟨Q, rfl⟩ := hπ₀.1 b
  let liftIdx (j : RMLevelIndex P e N ⊕ Unit) : (b : Bool) → RMAugLevelSegreIdx P e n r i b
    | false => k₀
    | true => j
  rw [segre_c0_section_eq C_aug k₀ hW π_W (fun hlands ↦ hπ_W.2.2 hlands)
    π₀ (fun hlands ↦ hπ₀.2.2 hlands) hW_le Q, hφ_W_apply]
  dsimp only [evK]; rw [MvPolynomial.eval₂Hom_rename]
  let constAug := formalRingQ0ConstRingHom (rmAugQLattice P he hn hr)
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O
  have hchart : rmAugToTorsionQ0 P he hn hr i O
      (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 (π₀ Q)) =
      MvPolynomial.eval₂ constQ (fun j ↦ rmAugToTorsionQ0 P he hn hr i O
        ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
          rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩) Q := by
    have h1 : (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 (π₀ Q)).1 =
        MvPolynomial.eval₂ FormalQSeries.constHom
          (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ_T) Q := by
      change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ Q) = _
      rw [affineChartQSeriesHom_apply]
    have hconst_eq : (rmAugToTorsionQ0 P he hn hr i O).comp constAug = constQ := by
      refine RingHom.ext fun o ↦ Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))
      change (formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) O
        (FormalQSeries.constHom o)).coeff ν = (FormalQSeries.constHom o).coeff ν
      dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      by_cases h0 : ν.1 = 0
      · have hνz : ν = PosSupport.zero _ := Subtype.ext h0
        have hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [h0]; exact FractionalIdeal.zero_mem _
        have hνz' : (⟨ν.1, hmem, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) =
            PosSupport.zero _ := Subtype.ext h0
        rw [dite_eq_left hmem, hνz', hνz]
        change (if (PosSupport.zero _ : PosSupport (rmAugQLattice P he hn hr)) = PosSupport.zero _ then o else 0) =
          if (PosSupport.zero _ : PosSupport (rmLevelTorsionQLattice P he hn hr i)) = PosSupport.zero _ then o else 0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
        · rw [dite_eq_left hmem]
          have hne1 : (⟨ν.1, hmem, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) ≠
              PosSupport.zero _ := fun h ↦ h0 (congrArg Subtype.val h)
          have hne2 : ν ≠ PosSupport.zero _ := fun h ↦ h0 (congrArg Subtype.val h)
          change (if (⟨ν.1, hmem, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) = PosSupport.zero _ then o else 0) =
            if ν = PosSupport.zero _ then o else 0
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
        · rw [dite_eq_right hmem]
          have hne2 : ν ≠ PosSupport.zero _ := fun h ↦ h0 (congrArg Subtype.val h)
          change 0 = if ν = PosSupport.zero _ then o else 0
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
    have hev_aug : rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 (π₀ Q) =
        MvPolynomial.eval₂ constAug
          (fun j ↦ ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
            rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩) Q := by
      apply Subtype.ext; rw [h1]
      exact (MvPolynomial.hom_eval₂ Q constAug (FormalRingQ0 _ _ _ O).subtype
        (fun j ↦ ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
          rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩)).symm
    rw [hev_aug, MvPolynomial.hom_eval₂ Q constAug (rmAugToTorsionQ0 P he hn hr i O)
      (fun j ↦ ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
        rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩), hconst_eq]
  rw [hchart, MvPolynomial.hom_eval₂ Q constQ algK
    (fun j ↦ rmAugToTorsionQ0 P he hn hr i O
      ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
        rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩)]
  have hfun : (fun α ↦ algK (num α) / algK (num b₀)) ∘ liftIdx =
      fun j ↦ algK (rmAugToTorsionQ0 P he hn hr i O
        ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
          rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩) := funext fun j ↦ by
    have hprodK_ne : algK (∏ ω : RMLevelIndex P e N₁,
        ⟨rmLevelTorsionQSeries P he hn hr i ω (k₀ ω) ζ₁,
          rmLevelTorsionQSeries_mem_formalRingQ0 P he hn hr i ω (k₀ ω) hζ₁_pow⟩) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (left_ne_zero_of_mul hden_ne)
    have hdenK_ne : algK (rmAugToTorsionQ0 P he hn hr i O
        ⟨rmAugNullNumQSeries P he hn hr (Sum.inl 0) ζ_T,
          rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (Sum.inl 0)⟩) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (right_ne_zero_of_mul hden_ne)
    have hrat_mul : rmAugToTorsionQ0 P he hn hr i O
        ⟨rmAugNullRatioQSeries P he hn hr j ζ_T,
          rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζT_pow⟩ *
        rmAugToTorsionQ0 P he hn hr i O
          ⟨rmAugNullNumQSeries P he hn hr (Sum.inl 0) ζ_T,
            rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (Sum.inl 0)⟩ =
        rmAugToTorsionQ0 P he hn hr i O
          ⟨rmAugNullNumQSeries P he hn hr j ζ_T,
            rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow j⟩ := by
      rw [← map_mul]
      exact congrArg (rmAugToTorsionQ0 P he hn hr i O)
        (Subtype.ext (rmAugNullRatioQSeries_mul_denom P he hn hr j ζ_T))
    change algK (num (liftIdx j)) / algK (num b₀) = _
    dsimp only [num, segreNum, liftIdx, b₀]
    rw [map_mul, map_mul, mul_div_mul_left _ _ hprodK_ne,
      div_eq_iff hdenK_ne, ← map_mul, hrat_mul]
  change MvPolynomial.eval₂ (algK.comp constQ) _ Q = MvPolynomial.eval₂ (algK.comp constQ) _ Q
  exact congrArg (fun g ↦ MvPolynomial.eval₂ (algK.comp constQ) g Q) hfun

end LevelQExpK

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
