module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux0
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux1
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux2
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAuxBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqKer0Aux
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne

/-!
# Nonzero reduction kernel on a valuative arc

Constructs `W_ker ≠ ⊥` on a valuative arc `y` via `carayol_morita_pow_direct_summand` (`K = 1, N = 1`)
and `carayol_morita_exists_nonzero_reduction_kernel_on_arc`, proving
`carayol_arc_morita_exists_nonzero_ker`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory AddMonObj
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ArcNonzeroKer

/-- Constructs a nonzero `ResField w`-subspace `W_ker ≠ ⊥` inside the reduction kernel of `ψ_y ∘ σ_w`. -/
theorem carayol_arc_morita_exists_nonzero_ker {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {v : Valuation ℂ NNReal} (g : carayolSimilAdelic D d) (z : UpperHalfPlane) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (y : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
      (_hy_gen : New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ y =
        L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
      {x₀ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
      (_hx₀ : New.specMap (IsLocalRing.residue v.valuationSubring) ≫ y = x₀)
      (w : New.FinPlace (cmCompositum F d)) {p : ℕ} (_hp : p.Prime) [Fact p.Prime]
      [CharP (ResidueField v.valuationSubring) p] {b₀ : ℤ}
      (_hdvd : (p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (_hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (_hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      (_hstar : star w ≠ w)
      (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
      (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
      (_hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
          M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
      (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
        z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
      (_hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) pkg.hw)
        (star (carayolHalfInt F d) - carayolHalfInt F d)))
      {ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring}
      (_hx₀_base : (Spec.preimage (x₀ ≫ L.G_Y.base.hom ≫
        New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))).hom = ρ₀_k)
      (_hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
      (_hb_ρk : ρ₀_k (carayolHalfInt F d - b₀) = 0)
      (_hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
      {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶
          CarayolThetaObject.groupScheme (X := L.toThetaFamily) y)}
      (_hψ_y_inj : Function.Injective ψ_y)
      (_hψ_y_cm : ∀ (c : 𝓞 (cmCompositum F d)) u,
        ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) =
          c • ψ_y (QuotientAddGroup.mk u))
      (_hψ_y_quat : ∀ (q : 𝒪.carrier) u,
        ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q.val) * u)) =
          ψ_y (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct y q)
      (_h_cartier :
        ∀ {A' : Over (Spec (CommRingCat.of v.valuationSubring))} [New.IsAbelianScheme A']
          (ψ : y.groupScheme ⟶ A') [New.IsIsogeny ψ]
          (φ : y.groupScheme ⟶ y.groupScheme) [New.IsAdditive φ]
          {Z : Scheme} {i : Z ⟶ y.groupScheme.left} [IsClosedImmersion i],
          (∀ m, ψ_y m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ Z, l ≫ i = (ψ_y m ≫ φ).left) →
          ∀ {W : Over (Spec (CommRingCat.of v.valuationSubring))} (w' : W ⟶ y.groupScheme),
            w' ≫ ψ = 0 → ∃ l : W.left ⟶ Z, l ≫ i = (w' ≫ φ).left),
    ∃ W_ker : Submodule (New.ResField w) (Fin 2 → New.ResField w),
      W_ker ≠ ⊥ ∧
      ∀ v_w : Fin 2 → New.ResField w, v_w ∈ W_ker ↔
        toUnit ((Over.map (New.specMap (IsLocalRing.residue v.valuationSubring))).obj
          (New.specOver (ResidueField v.valuationSubring) (ResidueField v.valuationSubring))) ≫
            ψ_y (carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w) = 0 := by
  intro y hy_gen x₀ hx₀ w p hp _ _ b₀ hdvd hcop hw_p hstar hw_not_neg φ_v hmax_v hφ_w
    hstar_unit ρ₀_k hx₀_base hker_ρk hb_ρk hα_unit ψ_y hψ_y_inj hψ_y_cm hψ_y_quat h_cartier
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let V := v.valuationSubring; let k := ResidueField V; let π := IsLocalRing.residue V
  let E := cmCompositum F d; let β := carayolHalfInt F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let σ_w := carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w
  let W_ker : Submodule (New.ResField w) (Fin 2 → New.ResField w) :=
    { carrier := { v_w | toUnit ((Over.map (New.specMap π)).obj (New.specOver k k)) ≫ ψ_y (σ_w v_w) = 0 }
      zero_mem' := by simp [map_zero, comp_zero]
      add_mem' := fun {v₁ v₂} h₁ h₂ ↦ by
        change toUnit _ ≫ ψ_y (σ_w (v₁ + v₂)) = 0
        rw [map_add, map_add, comp_add]
        exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)
      smul_mem' := fun r {v_w} hv ↦ by
        obtain ⟨c, hc⟩ := New.algebraMap_ResField_surjective w r
        change toUnit _ ≫ ψ_y (σ_w (r • v_w)) = 0
        have hc_eq : (IsLocalRing.residue (New.LocInt w) ⟨algebraMap E (New.LocField w) (c : E),
            New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact w.intValuation_le_one c)⟩) = r := hc
        have hσ := (carayolMoritaSectionMap_cmMul_F 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w c v_w).symm
        rw [hc_eq] at hσ
        change toUnit _ ≫ ψ_y (carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w (r • v_w)) = 0
        rw [hσ, hψ_y_cm, New.ModuleObj.comp_smul]
        exact (congrArg (c • ·) hv).trans (smul_zero c) }
  have hp_vF : (p : 𝓞 F) ∈ (w.below F).asIdeal :=
    (New.FinPlace.mem_comap (f := algebraMap F E)).mpr (by simpa using hw_p)
  obtain ⟨K, e_u, e_J, hK_ge, he_sum, heJ, _, heu_mul, hp_mem⟩ :=
    carayol_prime_pow_idem_split (w.below F) hp le_rfl hp_vF
  obtain ⟨U_K, hq11, _, _, _⟩ := exists_carayol_localMatrixUnitsPow 𝒪 (w.below F) hK_ge φ_v hmax_v
  have hq11_w (r c : Fin 2) : Valued.v (carayolSplitMatIso d w φ_v (carayolEvalAtE D E w
      (carayolDiagEmbE D E (quatMap (algebraMap F E) U_K.q₁₁.val))) r c -
      if r = 0 ∧ c = 0 then 1 else 0) < 1 := by
    have hmat : carayolSplitMatIso d w φ_v (carayolEvalAtE D E w
        (carayolDiagEmbE D E (quatMap (algebraMap F E) U_K.q₁₁.val))) =
        (φ_v (quatMap (algebraMap F (New.LocField (w.below F))) U_K.q₁₁.val)).map
          (carayolLocFieldIncl d w) := by
      have heval : carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) U_K.q₁₁.val)) =
          carayolLocalQuatIncl D d w (quatMap (algebraMap F (New.LocField (w.below F))) U_K.q₁₁.val) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact (carayolLocFieldIncl_algebraMap d w _).symm
      rw [heval, carayolSplitMatIso_localQuatIncl]
    rw [hmat, Matrix.map_apply]
    have hsub : (carayolLocFieldIncl d w)
        (φ_v (quatMap (algebraMap F (New.LocField (w.below F))) U_K.q₁₁.val) r c) -
        (if r = 0 ∧ c = 0 then (1 : New.LocField w) else 0) =
        carayolLocFieldIncl d w (φ_v (quatMap (algebraMap F (New.LocField (w.below F))) U_K.q₁₁.val) r c -
          if r = 0 ∧ c = 0 then 1 else 0) := by
      split_ifs <;> simp [map_sub, map_one]
    rw [hsub, v_carayolLocFieldIncl_of_isSplit hstar]
    exact hq11 r c
  have _ : New.IsIsogeny (((p : 𝓞 E) ^ 1) • 𝟙 y.groupScheme) :=
    carayol_isIsogeny_smul_id y (by simp [hp.ne_zero])
  have hql := carayol_pullback_quatAct_laws L.toThetaFamily y
  have hq_eq (q : 𝒪.carrier) : y.quatAct q = (Over.pullback y).map (L.toThetaFamily.quatAct q) := by
    have h1 := hql.2.2.2.2.2 (𝟙 y.groupScheme) q
    have h2 := y.pointEquiv_quatAct q (𝟙 y.groupScheme)
    erw [Category.id_comp] at h1 h2
    exact y.isGroupBaseChange.pointEquiv.injective (h2.trans h1.symm)
  obtain ⟨S₁, _, _, _, _, ι₁, _, hι₁_ci, hι₁_univ⟩ := carayol_morita_pow_direct_summand U_K hdvd hcop
    he_sum heJ heu_mul hp_mem y.quatAct (fun q ↦ y.quatAct_isLinear q)
    (fun q₁ q₂ ↦ by rw [hq_eq, hq_eq, hq_eq]; exact hql.2.1 q₁ q₂)
    (fun q₁ q₂ ↦ by rw [hq_eq, hq_eq, hq_eq]; exact hql.2.2.1 q₁ q₂)
    (fun a ↦ by rw [hq_eq]; exact hql.2.2.2.2.1 a)
  have hι₁_univ' : ∀ ⦃W : Over (Spec (CommRingCat.of V))⦄ (w' : W ⟶ y.groupScheme),
      (∃ u : W ⟶ New.specOver V S₁, u ≫ ι₁ = w') ↔
      (β - (b₀ : 𝓞 E)) • w' = 0 ∧
      (∀ a ∈ (w.below F).asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • w' = 0) ∧
      w' ≫ y.quatAct U_K.q₁₁ = w' := fun W w' ↦ by simpa only [pow_one] using hι₁_univ w'
  obtain ⟨⟨L_Y, hL_Y⟩, _⟩ := carayolLevelCover_base_isLieLine L g z y hy_gen hx₀ w hK_ge
    (U_K.toLocalMatrixUnits hK_ge) hx₀_base hker_ρk hb_ρk hstar_unit
  obtain ⟨c_w, e_w, hc_ne, hcw_ρ, hew_ρ, hv_cw, hew_off⟩ := exists_cw_and_ew w hstar ρ₀_k hker_ρk
  have _ : New.IsIsogeny (c_w • 𝟙 y.groupScheme) := carayol_isIsogeny_smul_id y hc_ne
  let υ_M : (carayolAdelicAlg D E ⧸ ℳ) → (carayolAdelicAlg D E ⧸ ℳ) :=
    QuotientAddGroup.lift ℳ (AddMonoidHom.mk' (fun s_m ↦ QuotientAddGroup.mk
      (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (e_w : E)) *
        (carayolDiagEmbE D E (quatMap (algebraMap F E) U_K.q₁₁.val) * s_m))) fun s₁ s₂ ↦ by
      rw [mul_add, mul_add, QuotientAddGroup.mk_add]) fun s_m hs_m ↦ by
      change QuotientAddGroup.mk _ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact carayolSelfDualAdelicLat_cmMul 𝒪 d pkg.P_pel.α Q pkg.b e_w
        (carayolSelfDualAdelicLat_left_mul_order 𝒪 pkg.P_pel.α_herm hα_unit
          (Subring.subset_closure (Or.inr ⟨U_K.q₁₁.1, U_K.q₁₁.2, rfl⟩)) hs_m)
  have hυ_pt (m : carayolAdelicAlg D E ⧸ ℳ) :
      ψ_y m ≫ (e_w • y.quatAct U_K.q₁₁) = ψ_y (υ_M m) := by
    obtain ⟨s_m, rfl⟩ := QuotientAddGroup.mk_surjective m
    rw [New.ModuleObj.comp_smul, ← hψ_y_quat U_K.q₁₁ s_m, ← hψ_y_cm e_w]; rfl
  have hυ_into (m : carayolAdelicAlg D E ⧸ ℳ) (hm : ψ_y m ≫ (c_w • 𝟙 y.groupScheme) = 0) :
      υ_M m ∈ Set.range σ_w := by
    obtain ⟨s_m, rfl⟩ := QuotientAddGroup.mk_surjective m
    have hc_mem : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c_w : E)) * s_m ∈ ℳ := by
      rw [New.ModuleObj.comp_smul, Category.comp_id, ← hψ_y_cm c_w s_m] at hm
      exact (QuotientAddGroup.eq_zero_iff _).mp (hψ_y_inj (hm.trans (map_zero ψ_y).symm))
    exact carayol_cw_ker_mem_sectionMap 𝒪 pkg.P_pel.α pkg.P_pel.α_herm Q pkg.b hα_unit w
      hw_not_neg φ_v hφ_w hq11_w hc_ne hv_cw hew_off s_m hc_mem
  have hσ_mem (v_w : Fin 2 → New.ResField w) :
      (β - (b₀ : 𝓞 E)) • ψ_y (σ_w v_w) = 0 ∧
      (∀ a ∈ (w.below F).asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • ψ_y (σ_w v_w) = 0) ∧
      ψ_y (σ_w v_w) ≫ y.quatAct U_K.q₁₁ = ψ_y (σ_w v_w) := by
    refine ⟨?_, fun a ha ↦ ?_, ?_⟩
    · change (β - (b₀ : 𝓞 E)) • ψ_y (QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w)) = 0
      rw [← hψ_y_cm]
      have hmem := carayolMoritaSectionMap_ann_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w
        (β - (b₀ : 𝓞 E)) (hker_ρk ▸ RingHom.mem_ker.mpr hb_ρk)
      dsimp only [carayolMoritaSectionMapRaw]
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
    · change algebraMap (𝓞 F) (𝓞 E) a • ψ_y (QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w)) = 0
      rw [← hψ_y_cm]
      have ha_w : algebraMap (𝓞 F) (𝓞 E) a ∈ w.asIdeal :=
        (New.FinPlace.mem_comap (f := algebraMap F E)).mp (Ideal.pow_le_self (by omega) ha)
      have hmem := carayolMoritaSectionMap_ann_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w
        (algebraMap (𝓞 F) (𝓞 E) a) ha_w
      dsimp only [carayolMoritaSectionMapRaw]
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
    · change ψ_y (QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w)) ≫ y.quatAct U_K.q₁₁ = _
      rw [← hψ_y_quat U_K.q₁₁]
      dsimp only [carayolMoritaSectionMapRaw]
      rw [carayolMoritaSectionMap_q11_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w hq11_w v_w]
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := carayol_morita_exists_nonzero_reduction_kernel_on_arc
    rfl (y.quatAct_isLinear U_K.q₁₁) hL_Y hb_ρk
    hcop (fun a ha ↦ RingHom.mem_ker.mp <| by
      rw [hker_ρk]; exact (New.FinPlace.mem_comap (f := algebraMap F E)).mp (Ideal.pow_le_self (by omega) ha))
    ι₁ hι₁_univ' ψ_y (map_zero ψ_y) hψ_y_inj (fun {A'} _ ψ _ φ _ _ i _ h ↦ h_cartier ψ φ h)
    hcw_ρ hew_ρ σ_w (map_zero σ_w) (carayolMoritaSectionMap_injective _ _ _ _ _ _ _)
    hσ_mem hυ_pt hυ_into
  exact ⟨W_ker, fun hbot ↦ by
    have h0 : v₀ ∈ (⊥ : Submodule (New.ResField w) (Fin 2 → New.ResField w)) := by
      rw [← hbot]; exact hv₀_ker
    simp only [Submodule.mem_bot] at h0
    exact hv₀_ne h0, fun _ ↦ Iff.rfl⟩

end ArcNonzeroKer

end Lib.HilbertGalois.Carayol
