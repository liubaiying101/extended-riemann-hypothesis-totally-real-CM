module

public import Lib.AlgebraicGeometry.AbelianScheme.TorsionReduction
public import Lib.AlgebraicGeometry.AbelianScheme.ValuationBridge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.Shimura.ThetaGroup
import Lib.AlgebraicGeometry.AbelianScheme.TorsionDensity
import Lib.General.Geometry.SerreTheorem
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma

/-!
# Special-Fiber Torsion Lifting Avoidant of Zero Loci

Provides `exists_torsion_lift_nonvanishing`: finds an `ℓ^n`-torsion point `x_𝒜` (`ℓ ≠ char k_v`)
whose special fiber `xbar` and translate `xbar * wbar` avoid the zero locus of `F_bar`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing Over TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.AlgebraicGeometry.AbelianScheme Lib.HilbertModularForms New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

private noncomputable def s0Iso (k : Type) [Field k] :
    Over.mk (𝟙 (Spec (.of k))) ≅ 𝟙_ (Over (Spec (.of k))) :=
  Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom])

/-- On `𝒜_{k_v}`, find a prime `ℓ ≠ char k_v` and an `ℓ^n`-torsion point `xbar` such that both
`xbar` and `xbar * wbar` lie in the nonvanishing locus of `F_bar`, then lift `xbar` to `𝒜(ℂ)`. -/
lemma exists_torsion_lift_nonvanishing
    {V' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    (𝒜 : AbelianScheme (Spec (.of V'))) {m_cov a : ℕ}
    (ℒ : New.LineBundle 𝒜.toScheme (Fin m_cov))
    (v : Valuation ℂ NNReal) (ψ' : V' →+* v.valuationSubring) [IsLocalHom ψ']
    (hMulBy : ∀ (k : Type) [Field k] (B : AbelianVariety k), MulByDegree k B)
    {q_R : (𝒜.baseChange (Spec.map (CommRingCat.ofHom ψ'))).toOver.left ⟶ 𝒜.toScheme}
    {ι_kv : (𝒜.baseChange (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue v.valuationSubring).comp ψ')))).toOver.left ⟶
      𝒜.toScheme}
    (hq_R : q_R = pullback.fst 𝒜.toOver.hom (Spec.map (CommRingCat.ofHom ψ')))
    (hι_kv : ι_kv = pullback.fst 𝒜.toOver.hom (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue v.valuationSubring).comp ψ'))))
    {res_map : (𝒜.baseChange (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue v.valuationSubring).comp ψ')))).toScheme ⟶
      (𝒜.baseChange (Spec.map (CommRingCat.ofHom ψ'))).toScheme}
    (hres_w : res_map ≫ (𝒜.baseChange (Spec.map (CommRingCat.ofHom ψ'))).toOver.hom =
      (𝒜.baseChange (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue v.valuationSubring).comp ψ')))).toOver.hom ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue v.valuationSubring)))
    (hres_fst : res_map ≫ q_R = ι_kv)
    (F_R : ((ℒ.pow a).pull q_R).H0 v.valuationSubring)
    (hF_bar_ne : pullSections (X := (𝒜.baseChange (Spec.map (CommRingCat.ofHom ψ'))).toOver)
      (X' := (𝒜.baseChange (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue v.valuationSubring).comp ψ')))).toOver)
      (M := (ℒ.pow a).pull ι_kv)
      (IsLocalRing.residue v.valuationSubring) hres_w
      (by rw [← LineBundle.pull_comp, hres_fst]) F_R ≠ 0)
    (w_𝒜 : Over.mk (Spec.map (CommRingCat.ofHom (v.valuationSubring.subtype.comp ψ'))) ⟶ 𝒜.toOver) :
    ∃ (ℓ n_tor : ℕ) (idx₀ : Fin a → Fin m_cov)
      (x_𝒜 : Over.mk (Spec.map (CommRingCat.ofHom (v.valuationSubring.subtype.comp ψ'))) ⟶ 𝒜.toOver),
      Nat.Prime ℓ ∧ (ℓ ^ n_tor : ℕ) ≠ 0 ∧ x_𝒜 ^ (ℓ ^ n_tor) = 1 ∧
      New.LandsIn (baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom ψ'))
        (extendValEquiv 𝒜 v.valuationSubring ψ' x_𝒜)).left
        (((ℒ.pow a).pull q_R).opens idx₀) ∧
      New.LandsIn (baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom ψ'))
        (extendValEquiv 𝒜 v.valuationSubring ψ' (x_𝒜 * w_𝒜))).left
        (((ℒ.pow a).pull q_R).opens idx₀) ∧
      v (F_R.val idx₀ (.of v.valuationSubring)
        (baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom ψ'))
          (extendValEquiv 𝒜 v.valuationSubring ψ' x_𝒜)).left : ℂ) = 1 ∧
      v (F_R.val idx₀ (.of v.valuationSubring)
        (baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom ψ'))
          (extendValEquiv 𝒜 v.valuationSubring ψ' (x_𝒜 * w_𝒜))).left : ℂ) = 1 := by
  let R_v := v.valuationSubring
  let k_v := ResidueField R_v
  let res_R := IsLocalRing.residue R_v
  let 𝒜_R := 𝒜.baseChange (Spec.map (CommRingCat.ofHom ψ'))
  let 𝒜_kv := 𝒜.baseChange (Spec.map (CommRingCat.ofHom (res_R.comp ψ')))
  let F_bar := pullSections (X := 𝒜_R.toOver) (X' := 𝒜_kv.toOver) (M := (ℒ.pow a).pull ι_kv)
    res_R hres_w (by rw [← LineBundle.pull_comp, hres_fst]) F_R
  have h_alg : IsAlgClosed k_v := isAlgClosed_residueField_valuationSubring ℂ R_v
  let B_kv := 𝒜_kv.toAbelianVariety
  have : IsIntegral 𝒜_kv.toScheme :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian 𝒜_kv.toOver.hom
  let η_k : 𝒜_kv.toScheme := genericPoint 𝒜_kv.toScheme
  let ζ_k : Spec (.of (𝒜_kv.toScheme.residueField η_k)) ⟶ 𝒜_kv.toScheme :=
    𝒜_kv.toScheme.fromSpecResidueField η_k
  have hdom : IsDominant ζ_k := ⟨by
    rw [DenseRange, dense_iff_closure_eq, Scheme.range_fromSpecResidueField]
    exact genericPoint_closure 𝒜_kv.toScheme⟩
  have : IsSchemeTheoreticallyDominant ζ_k := .of_isDominant ζ_k
  have : QuasiCompact (ζ_k ≫ 𝒜_kv.toOver.hom) := inferInstance
  have : QuasiCompact ζ_k := QuasiCompact.of_comp ζ_k 𝒜_kv.toOver.hom
  obtain ⟨idx₀, hζ_idx⟩ := ((ℒ.pow a).pull ι_kv).exists_landsIn ζ_k
  have hF_ζ : F_bar.val idx₀ (.of (𝒜_kv.toScheme.residueField η_k)) ζ_k ≠ 0 :=
    fun h0 ↦ hF_bar_ne (eq_zero_of_apply_eq_zero_of_dominant ζ_k hζ_idx F_bar h0)
  obtain ⟨σ₀, hσ₀⟩ := ((H0.isSection_val F_bar).1 idx₀).exists_ofSection
  let U := 𝒜_kv.toScheme.basicOpen σ₀
  have hU_le : U ≤ ((ℒ.pow a).pull ι_kv).opens idx₀ := Scheme.basicOpen_le 𝒜_kv.toScheme σ₀
  have hη_U : η_k ∈ U := by
    have h_unit : IsUnit (PointFn.ofSection σ₀ (.of (𝒜_kv.toScheme.residueField η_k)) ζ_k) := by
      rw [hσ₀ _ _ hζ_idx]; exact Ne.isUnit hF_ζ
    have h_lnd := (PointFn.landsIn_basicOpen hζ_idx σ₀).mpr h_unit
    rw [← 𝒜_kv.toScheme.fromSpecResidueField_apply η_k
      (closedPoint (𝒜_kv.toScheme.residueField η_k))]
    exact h_lnd (Set.mem_univ _)
  let w_unit : 𝟙_ (Over (Spec (.of k_v))) ⟶ 𝒜_kv.toOver :=
    baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom (res_R.comp ψ')))
      (redPointHom 𝒜 R_v ψ' w_𝒜)
  let T_w : 𝒜_kv.toOver ⟶ 𝒜_kv.toOver := (𝟙 𝒜_kv.toOver) * (toUnit 𝒜_kv.toOver ≫ w_unit)
  let T_winv : 𝒜_kv.toOver ⟶ 𝒜_kv.toOver := (𝟙 𝒜_kv.toOver) * (toUnit 𝒜_kv.toOver ≫ w_unit⁻¹)
  have hT_inv_comp : T_winv ≫ T_w = 𝟙 𝒜_kv.toOver := by
    calc T_winv ≫ T_w = (T_winv ≫ 𝟙 𝒜_kv.toOver) * (T_winv ≫ toUnit 𝒜_kv.toOver ≫ w_unit) :=
          MonObj.comp_mul _ _ _
      _ = (𝟙 𝒜_kv.toOver * (toUnit 𝒜_kv.toOver ≫ w_unit⁻¹)) * (toUnit 𝒜_kv.toOver ≫ w_unit) := by
          rw [Category.comp_id, ← Category.assoc,
            Subsingleton.elim (T_winv ≫ toUnit 𝒜_kv.toOver) (toUnit 𝒜_kv.toOver)]
      _ = 𝟙 𝒜_kv.toOver * ((toUnit 𝒜_kv.toOver ≫ w_unit⁻¹) * (toUnit 𝒜_kv.toOver ≫ w_unit)) :=
          mul_assoc _ _ _
      _ = 𝟙 𝒜_kv.toOver * (toUnit 𝒜_kv.toOver ≫ (w_unit⁻¹ * w_unit)) := by
          rw [← MonObj.comp_mul]
      _ = 𝟙 𝒜_kv.toOver := by
          rw [inv_mul_cancel, MonObj.comp_one, mul_one]
  have hUw_ne : ((U ⊓ (T_w.left ⁻¹ᵁ U) : Opens 𝒜_kv.toScheme) : Set 𝒜_kv.toScheme).Nonempty := by
    have hU_ne : (U : Set 𝒜_kv.toScheme).Nonempty := ⟨η_k, hη_U⟩
    have hT_ne : ((T_w.left ⁻¹ᵁ U : Opens 𝒜_kv.toScheme) : Set 𝒜_kv.toScheme).Nonempty := by
      refine ⟨T_winv.left η_k, ?_⟩
      change (T_winv.left ≫ T_w.left) η_k ∈ U
      rw [← Over.comp_left, hT_inv_comp]; exact hη_U
    exact nonempty_preirreducible_inter U.isOpen (T_w.left ⁻¹ᵁ U).isOpen hU_ne hT_ne
  obtain ⟨ℓ, hℓ_prime, hℓ_ne⟩ : ∃ ℓ : ℕ, Nat.Prime ℓ ∧ (ℓ : k_v) ≠ 0 := by
    by_cases h2 : (2 : k_v) = 0
    · refine ⟨3, Nat.prime_three, fun h3 ↦ ?_⟩
      have h1 : (1 : k_v) = 0 := by
        push_cast at h3 h2
        linear_combination h3 - h2
      exact one_ne_zero h1
    · exact ⟨2, Nat.prime_two, h2⟩
  obtain ⟨n_tor, xbar_B, hxbar_pow, hxbar_mem⟩ := dense_primePowerTorsion_algClosed B_kv ℓ hℓ_prime hℓ_ne
    (fun C ↦ hMulBy k_v C) (U ⊓ (T_w.left ⁻¹ᵁ U)) hUw_ne
  let xbar_pt : Over.mk (𝟙 (Spec (.of k_v))) ⟶ 𝒜_kv.toOver := xbar_B
  have hm_unit : IsUnit ((ℓ ^ n_tor : ℕ) : V') := by
    have h_k : IsUnit (((ℓ ^ n_tor : ℕ) : k_v)) := Ne.isUnit (by simp [hℓ_ne])
    have h_res : IsUnit (res_R (ψ' ((ℓ ^ n_tor : ℕ) : V'))) := by simpa using h_k
    exact isUnit_of_map_unit ψ' _ (isUnit_of_map_unit res_R _ h_res)
  let e_kv := baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom (res_R.comp ψ')))
  let e_R := baseChangePointsMulEquiv 𝒜 (Spec.map (CommRingCat.ofHom ψ'))
  let e_iso := s0Iso k_v
  let x_bar : Over.mk (Spec.map (CommRingCat.ofHom (res_R.comp ψ'))) ⟶ 𝒜.toOver :=
    e_kv.symm (e_iso.inv ≫ xbar_pt)
  have hx_bar : x_bar ^ (ℓ ^ n_tor) = 1 := by
    have h1 : (e_iso.inv ≫ xbar_pt) ^ (ℓ ^ n_tor) = (1 : 𝟙_ (Over (Spec (.of k_v))) ⟶ 𝒜_kv.toOver) := by
      have hpow (k : ℕ) : (e_iso.inv ≫ xbar_pt) ^ k = e_iso.inv ≫ xbar_pt ^ k := by
        induction k with
        | zero => exact (MonObj.comp_one (M := 𝒜_kv.toOver) e_iso.inv).symm
        | succ k ih => rw [pow_succ, pow_succ, MonObj.comp_mul, ih]
      rw [hpow, show xbar_pt ^ (ℓ ^ n_tor) = 1 from hxbar_pow, MonObj.comp_one (M := 𝒜_kv.toOver)]
    calc x_bar ^ (ℓ ^ n_tor) = e_kv.symm ((e_iso.inv ≫ xbar_pt) ^ (ℓ ^ n_tor)) := (map_pow _ _ _).symm
      _ = e_kv.symm 1 := by rw [h1]
      _ = 1 := map_one e_kv.symm
  obtain ⟨x_𝒜, hx_pow, hx_red⟩ := exists_torsion_lift 𝒜 R_v ψ' (ℓ ^ n_tor) hm_unit x_bar hx_bar
  have hpt_good (p_kv : Over.mk (𝟙 (Spec (.of k_v))) ⟶ 𝒜_kv.toOver)
      (y_𝒜 : Over.mk (Spec.map (CommRingCat.ofHom (R_v.subtype.comp ψ'))) ⟶ 𝒜.toOver)
      (hp_eq : e_kv (redPointHom 𝒜 R_v ψ' y_𝒜) = e_iso.inv ≫ p_kv)
      (hp_U : p_kv.left (closedPoint k_v) ∈ U) :
      New.LandsIn (e_R (extendValEquiv 𝒜 R_v ψ' y_𝒜)).left (((ℒ.pow a).pull q_R).opens idx₀) ∧
        v (F_R.val idx₀ (.of R_v) (e_R (extendValEquiv 𝒜 R_v ψ' y_𝒜)).left : ℂ) = 1 := by
    let P_R := e_R (extendValEquiv 𝒜 R_v ψ' y_𝒜)
    have hcomm_pt : p_kv.left ≫ res_map = Spec.map (CommRingCat.ofHom res_R) ≫ P_R.left := by
      change (p_kv.left ≫ res_map : _ ⟶ Limits.pullback 𝒜.toOver.hom (Spec.map (CommRingCat.ofHom ψ'))) =
        Spec.map (CommRingCat.ofHom res_R) ≫ P_R.left
      apply pullback.hom_ext
      · change (p_kv.left ≫ res_map) ≫ pullback.fst _ _ =
          (Spec.map (CommRingCat.ofHom res_R) ≫ P_R.left) ≫ pullback.fst _ _
        conv_lhs => rw [← hq_R, Category.assoc, hres_fst, hι_kv]
        conv_rhs => rw [← hq_R, Category.assoc, hq_R]
        have h1 : p_kv.left ≫ pullback.fst _ _ = (e_iso.inv ≫ p_kv).left ≫ pullback.fst _ _ := rfl
        have h2 : (e_iso.inv ≫ p_kv).left ≫ pullback.fst _ _ =
            (e_kv (redPointHom 𝒜 R_v ψ' y_𝒜)).left ≫ pullback.fst _ _ :=
          congrArg (fun h ↦ h.left ≫ pullback.fst _ _) hp_eq.symm
        have h3 : (e_kv (redPointHom 𝒜 R_v ψ' y_𝒜)).left ≫ pullback.fst _ _ =
            (redPointHom 𝒜 R_v ψ' y_𝒜).left := by
          let f := Spec.map (CommRingCat.ofHom (res_R.comp ψ'))
          let e : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over (Spec (.of k_v)))) :=
            Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom])
          let φ := TauCeti.GroupScheme.baseChangePointMulEquiv f (Grp.mk 𝒜.toOver) (𝟙_ _)
          rw [show (e_kv (redPointHom 𝒜 R_v ψ' y_𝒜)).left ≫ pullback.fst 𝒜.toOver.hom f =
              (φ (e_kv (redPointHom 𝒜 R_v ψ' y_𝒜))).left from
            (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _).symm]
          change (φ (φ.symm (e.inv ≫ redPointHom 𝒜 R_v ψ' y_𝒜))).left = _
          rw [φ.apply_symm_apply]; simp [e, Over.comp_left]
        have h4 : P_R.left ≫ pullback.fst _ _ = (extendValEquiv 𝒜 R_v ψ' y_𝒜).left := by
          let f := Spec.map (CommRingCat.ofHom ψ')
          let e : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over (Spec (.of R_v)))) :=
            Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom])
          let φ := TauCeti.GroupScheme.baseChangePointMulEquiv f (Grp.mk 𝒜.toOver) (𝟙_ _)
          rw [show P_R.left ≫ pullback.fst 𝒜.toOver.hom f = (φ P_R).left from
            (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _).symm]
          change (φ (φ.symm (e.inv ≫ extendValEquiv 𝒜 R_v ψ' y_𝒜))).left = _
          rw [φ.apply_symm_apply]; simp [e, Over.comp_left]
        rw [h1, h2, h3, h4]; rfl
      · change (p_kv.left ≫ res_map) ≫ 𝒜_R.toOver.hom =
          (Spec.map (CommRingCat.ofHom res_R) ≫ P_R.left) ≫ 𝒜_R.toOver.hom
        rw [Category.assoc, hres_w, ← Category.assoc, show p_kv.left ≫ 𝒜_kv.toOver.hom = 𝟙 _ from p_kv.w,
          Category.id_comp, Category.assoc, show P_R.left ≫ 𝒜_R.toOver.hom = 𝟙 _ from P_R.w]
        exact (Category.comp_id _).symm
    have hp_lnd : LandsIn p_kv.left U := landsIn_iff_mem.mpr hp_U
    have hp_idx : LandsIn p_kv.left (((ℒ.pow a).pull ι_kv).opens idx₀) := hp_lnd.mono hU_le
    have hP_R_lnd : LandsIn P_R.left (((ℒ.pow a).pull q_R).opens idx₀) := by
      rw [landsIn_iff_mem]
      let pt_kv : Spec (.of k_v) := closedPoint k_v
      have hcp : Spec.map (CommRingCat.ofHom res_R) pt_kv = closedPoint R_v :=
        PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap res_R)
      have hmem : P_R.left (closedPoint R_v) = (p_kv.left ≫ res_map) pt_kv := by
        rw [hcomm_pt, Scheme.Hom.comp_apply, hcp]
      rw [hmem, Scheme.Hom.comp_apply]
      change q_R (res_map (p_kv.left pt_kv)) ∈ (ℒ.pow a).opens idx₀
      rw [← Scheme.Hom.comp_apply, hres_fst]
      exact hp_idx (Set.mem_univ pt_kv)
    refine ⟨hP_R_lnd, ?_⟩
    have hF_bar_val : F_bar.val idx₀ (.of k_v) p_kv.left ≠ 0 := by
      rw [← hσ₀ _ _ hp_idx]
      exact ((PointFn.landsIn_basicOpen hp_idx σ₀).mp hp_lnd).ne_zero
    have h_res_val : res_R (F_R.val idx₀ (.of R_v) P_R.left) = F_bar.val idx₀ (.of k_v) p_kv.left := by
      have hpull : F_bar.val idx₀ (.of k_v) p_kv.left =
          F_R.val idx₀ (.of k_v) (p_kv.left ≫ res_map) := rfl
      rw [hpull, hcomm_pt]
      exact ((H0.isSection_val F_R).1 idx₀ (CommRingCat.ofHom res_R) P_R.left hP_R_lnd).symm
    have h_unit : IsUnit (F_R.val idx₀ (.of R_v) P_R.left) :=
      isUnit_of_map_unit res_R _ (Ne.isUnit (h_res_val ▸ hF_bar_val))
    refine le_antisymm (F_R.val idx₀ (.of R_v) P_R.left).2 ?_
    calc (1 : ℝ≥0) = v (((h_unit.unit * h_unit.unit⁻¹ : R_vˣ) : R_v) : ℂ) := by
          rw [mul_inv_cancel, Units.val_one, Subring.coe_one, map_one]
      _ = v ((h_unit.unit : R_v) : ℂ) * v ((h_unit.unit⁻¹ : R_vˣ) : ℂ) := by
          rw [Units.val_mul, Subring.coe_mul, map_mul]
      _ ≤ v ((h_unit.unit : R_v) : ℂ) * 1 :=
          mul_le_mul_of_nonneg_left (h_unit.unit⁻¹ : R_vˣ).1.2 zero_le
      _ = v (F_R.val idx₀ (.of R_v) P_R.left : ℂ) := by simp
  have hx_eq : e_kv (redPointHom 𝒜 R_v ψ' x_𝒜) = e_iso.inv ≫ xbar_pt := by
    rw [hx_red]; exact e_kv.apply_symm_apply _
  have hxw_eq : e_kv (redPointHom 𝒜 R_v ψ' (x_𝒜 * w_𝒜)) = e_iso.inv ≫ (xbar_pt ≫ T_w) := by
    have h1 : xbar_pt ≫ T_w = xbar_pt * (e_iso.hom ≫ w_unit) := by
      have htu : xbar_pt ≫ toUnit 𝒜_kv.toOver = e_iso.hom := Subsingleton.elim _ _
      dsimp only [T_w]
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, htu]
    have h2 : e_iso.inv ≫ (xbar_pt ≫ T_w) = (e_iso.inv ≫ xbar_pt) * w_unit := by
      rw [h1, MonObj.comp_mul (M := 𝒜_kv.toOver), ← Category.assoc, e_iso.inv_hom_id, Category.id_comp]
    rw [h2, map_mul, map_mul, hx_eq]
  have hxw_U : (xbar_pt ≫ T_w).left (closedPoint k_v) ∈ U := hxbar_mem.2
  obtain ⟨hx_lnd, hx_val⟩ := hpt_good xbar_pt x_𝒜 hx_eq hxbar_mem.1
  obtain ⟨hxw_lnd, hxw_val⟩ := hpt_good (xbar_pt ≫ T_w) (x_𝒜 * w_𝒜) hxw_eq hxw_U
  exact ⟨ℓ, n_tor, idx₀, x_𝒜, hℓ_prime, pow_ne_zero n_tor hℓ_prime.ne_zero, hx_pow,
    hx_lnd, hxw_lnd, hx_val, hxw_val⟩

end Lib.HilbertModularForms.Geometry.Engine
