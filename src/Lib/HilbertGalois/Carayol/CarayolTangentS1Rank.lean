module

public import Lib.HilbertGalois.Carayol.CarayolTangentStep2Data
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.HilbertGalois.Carayol.CarayolTangentTensorCard
import Lib.HilbertGalois.Carayol.CarayolTangentTorsionCard
import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- The `V_val`-rank of the Morita direct-summand torsion algebra `S₁` equals `q_{wE}^2`. -/
lemma carayol_finrank_S1_eq {D : QuatAlg F} (τ₀ : InfinitePlace F) {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {v : Valuation ℂ NNReal}
    {x_V : CarayolThetaObject X (Spec (CommRingCat.of v.valuationSubring))}
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left}
    (hα : New.specMap v.valuationSubring.subtype ≫ x_V = ηn)
    (z : UpperHalfPlane) {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (he_smul : ∀ c u, c • e_η u = e_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u))
    (he_hol_η : New.HolomorphicAt (fun w ↦ (e_η w).left) 0)
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
    {c : 𝓞 (cmCompositum F d)} (hc_mem : c ∈ wE.asIdeal) (hc_ne : c ≠ 0)
    (b : ℤ) (k : Type) [Field k]
    (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))))
    (st2 : CarayolStep2Data τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k)
    {S₁ : Type} [CommRing S₁] [Algebra v.valuationSubring S₁]
    [Module.Finite v.valuationSubring S₁] [Module.Flat v.valuationSubring S₁]
    {ι₁ : New.specOver v.valuationSubring S₁ ⟶ x_V.groupScheme}
    (hι₁_mono : Mono ι₁)
    (hι₁_univ : ∀ ⦃T : Over (Spec (CommRingCat.of v.valuationSubring))⦄ (y : T ⟶ x_V.groupScheme),
      (∃ z : T ⟶ New.specOver v.valuationSubring S₁, z ≫ ι₁ = y) ↔
      (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ (Over.pullback x_V).map (X.quatAct U.q₁₁) = y) :
    Module.finrank v.valuationSubring S₁ =
      Nat.card (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) ^ 2 := by
  let E := cmCompositum F d
  let V_val := v.valuationSubring
  let A_V := x_V.groupScheme
  let quatAct_V : 𝒪.carrier → (x_V.groupScheme ⟶ x_V.groupScheme) :=
    fun q ↦ (Over.pullback x_V).map (X.quatAct q)
  have hquat_V := carayol_pullback_quatAct_laws X x_V
  have _ : Module.Free V_val S₁ := Module.free_of_flat_of_isLocalRing
  have _ := st2.hB_M_local
  let : Algebra V_val ℂ := v.valuationSubring.subtype.toAlgebra
  let R₀ := TensorProduct V_val ℂ S₁
  let x_η : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := ηn
  let q_VC : (Over.map (New.specMap v.valuationSubring.subtype)).obj x_η.groupScheme ⟶ A_V :=
    x_V.pullbackMap hα
  have hq_VC_gbc : New.IsGroupBaseChange (New.specMap v.valuationSubring.subtype) q_VC :=
    carayol_isGroupBaseChange_pullbackMap hα
  have h_R0_tan : ∀ ψ : R₀ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ, ∀ x : R₀, (ψ x).snd = 0 := by
    intro ψ x
    let ψ_S1 : S₁ →ₐ[V_val] TrivSqZeroExt ℂ ℂ :=
      (ψ.restrictScalars V_val).comp Algebra.TensorProduct.includeRight
    let z_C_spec : New.specOver V_val (TrivSqZeroExt ℂ ℂ) ⟶ New.specOver V_val S₁ :=
      New.specOver.map ψ_S1
    let φ_0 : TrivSqZeroExt ℂ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
      (Algebra.ofId ℂ (TrivSqZeroExt ℂ ℂ)).comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
    let ψ₀_S1 : S₁ →ₐ[V_val] TrivSqZeroExt ℂ ℂ := (φ_0.restrictScalars V_val).comp ψ_S1
    let z₀_C_spec : New.specOver V_val (TrivSqZeroExt ℂ ℂ) ⟶ New.specOver V_val S₁ :=
      New.specOver.map ψ₀_S1
    let id_VC : (Over.map (New.specMap v.valuationSubring.subtype)).obj
        (New.specOver ℂ (TrivSqZeroExt ℂ ℂ)) ⟶ New.specOver V_val (TrivSqZeroExt ℂ ℂ) :=
      Over.homMk (𝟙 _) (by
        rw [Category.id_comp]
        change Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
    let y_C : New.specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ x_η.groupScheme :=
      hq_VC_gbc.pointEquiv.symm (id_VC ≫ z_C_spec ≫ ι₁)
    let y₀_C : New.specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ x_η.groupScheme :=
      hq_VC_gbc.pointEquiv.symm (id_VC ≫ z₀_C_spec ≫ ι₁)
    have hc_diff : c • (y_C - y₀_C) = 0 := by
      have h_z1 : ∀ a ∈ wE.asIdeal, a • (id_VC ≫ z_C_spec ≫ ι₁) = 0 := fun a ha ↦ by
        have h1 := (hι₁_univ (z_C_spec ≫ ι₁)).mp ⟨z_C_spec, rfl⟩ |>.1 a ha
        rw [← New.ModuleObj.comp_smul, h1, AddMonObj.comp_zero]
      have h_z0 : ∀ a ∈ wE.asIdeal, a • (id_VC ≫ z₀_C_spec ≫ ι₁) = 0 := fun a ha ↦ by
        have h1 := (hι₁_univ (z₀_C_spec ≫ ι₁)).mp ⟨z₀_C_spec, rfl⟩ |>.1 a ha
        rw [← New.ModuleObj.comp_smul, h1, AddMonObj.comp_zero]
      rw [smul_sub, ← map_smul, h_z1 c hc_mem, ← map_smul, h_z0 c hc_mem, sub_self]
    have h_inf_diff : New.IsInfinitesimal
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (y_C - y₀_C) := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
      apply hq_VC_gbc.pointEquiv.injective
      apply Over.OverMorphism.ext
      have h_eq_S1 : New.specOver.map ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).restrictScalars V_val |>.comp ψ_S1) =
          New.specOver.map ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).restrictScalars V_val |>.comp ψ₀_S1) := by
        congr 1
      have h1 : (New.specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
          (hq_VC_gbc.pointEquiv y_C).left =
          (New.specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
            (hq_VC_gbc.pointEquiv y₀_C).left := by
        rw [hq_VC_gbc.pointEquiv.apply_symm_apply, hq_VC_gbc.pointEquiv.apply_symm_apply]
        change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
            (z_C_spec.left ≫ ι₁.left) =
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
            (z₀_C_spec.left ≫ ι₁.left)
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        dsimp only [z_C_spec, z₀_C_spec]
        change (New.specOver.map ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).restrictScalars V_val) ≫
            New.specOver.map ψ_S1).left =
          (New.specOver.map ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).restrictScalars V_val) ≫
            New.specOver.map ψ₀_S1).left
        rw [New.specOver.map_comp, New.specOver.map_comp, h_eq_S1]
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left] at h1 ⊢
      exact h1
    obtain ⟨hlie_η_pb, -⟩ := carayol_isLieChart_pullback X st2.hmE_lie st2.hmD_act (x := x_η) st2.hφ_η
    let V_η := x_η.toFamily.left ⁻¹ᵁ st2.V_M
    let z_η : Fin (carayolAbelianDim F) → Γ(x_η.groupScheme.left, V_η) :=
      fun i ↦ x_η.toFamily.left.appLE st2.V_M V_η (le_refl _) (st2.z_M i)
    have h_tc0 : New.tangentCoords z_η (y_C - y₀_C) = 0 := by
      have h0_inf : New.IsInfinitesimal
          (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
          (0 : New.specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ x_η.groupScheme) := by
        rw [New.IsInfinitesimal, AddMonObj.comp_zero]
      have h_ht_C : Spec.map (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫
          𝟙 (Spec (CommRingCat.of ℂ)) =
          (New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := Category.comp_id _
      have h_tc_0 : New.tangentCoords z_η
          (0 : New.specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ x_η.groupScheme) = 0 := by
        have h00 := hlie_η_pb.tangentCoords_add h_ht_C h0_inf h0_inf
        rw [add_zero] at h00
        exact left_eq_add.mp h00
      have h_tc_c := ((hlie_η_pb.2 h_ht_C).2 h_inf_diff).1 c
      rw [hc_diff, h_tc_0] at h_tc_c
      have h_tc_inv : ∀ j, (New.tangentCoords z_η (y_C - y₀_C) j).fst = 0 := fun j ↦
        New.IsEtaleChart.map_tangentCoords_eq_zero (hlie_η_pb.2 h_ht_C).1 h_inf_diff j
      let v_tan : Fin (carayolAbelianDim F) → ℂ :=
        fun j ↦ (New.tangentCoords z_η (y_C - y₀_C) j).snd
      have hv_eq : ((st2.mE_M c).map st2.φ_η.hom) *ᵥ v_tan = 0 := by
        ext j
        have h1 := congrArg TrivSqZeroExt.snd (congrFun h_tc_c j)
        simp [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.algebraMap_eq_inl] at h1
        exact h1.symm
      obtain ⟨w, hw_w⟩ := st2.D_η.surjective v_tan
      have hw0 : carayolCMActionFun τ₀ (fun _ ↦ -1) d z c w = 0 :=
        st2.D_η.injective (by rw [st2.hD_η c w, hw_w, hv_eq, map_zero])
      have hw_zero : w = 0 := by
        ext τ' i j
        have h1 := congrFun (congrFun (congrFun hw0 τ') i) j
        rw [carayolCMActionFun_apply_eq] at h1
        have hc_ne_E : (c : E) ≠ 0 := by exact_mod_cast hc_ne
        rcases mul_eq_zero.mp h1 with hc0 | hw0'
        · exfalso
          split_ifs at hc0 with hτ hj
          · exact hc_ne_E ((cmEmbAt F d τ₀).injective (by simpa using hc0))
          · exact hc_ne_E ((cmEmbAt F d τ₀).injective (by simpa using star_eq_zero.mp hc0))
          · exact hc_ne_E ((cmEmbAt F d τ').injective (by simpa using star_eq_zero.mp hc0))
        · exact hw0'
      have hv_zero : v_tan = 0 := by rw [← hw_w, hw_zero, map_zero]
      ext j
      · exact h_tc_inv j
      · exact congrFun hv_zero j
    have hy_eq : y_C = y₀_C :=
      hlie_η_pb.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (hlie_η_pb.2 rfl).1 h_inf_diff h_tc0
        |> sub_eq_zero.mp
    have hz_eq : z_C_spec = z₀_C_spec := by
      apply hι₁_mono.right_cancellation
      have h1 := congrArg hq_VC_gbc.pointEquiv hy_eq
      rw [hq_VC_gbc.pointEquiv.apply_symm_apply, hq_VC_gbc.pointEquiv.apply_symm_apply] at h1
      exact (Over.OverMorphism.ext (by
        have h2 := congrArg CommaMorphism.left h1
        simpa [id_VC] using h2))
    have hψ_eq : ψ_S1 = ψ₀_S1 := New.specOver.map_bijective.injective hz_eq
    have hψ_R0 : ψ = φ_0.comp ψ := by
      apply Algebra.TensorProduct.ext (by ext)
      ext1 s
      exact AlgHom.congr_fun hψ_eq s
    have h_snd := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hψ_R0 x)
    simpa [φ_0, TrivSqZeroExt.algebraMap_eq_inl] using h_snd
  have h_card_R0 : Nat.card (R₀ →ₐ[ℂ] ℂ) = Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 2 := by
    let id_base : Over.mk ηn ⟶ (Over.map x_V).obj (New.specOver V_val ℂ) :=
      Over.homMk (𝟙 _) (by
        rw [Category.id_comp]
        change New.specMap v.valuationSubring.subtype ≫ x_V = ηn
        exact hα)
    let e_pts : (R₀ →ₐ[ℂ] ℂ) ≃ { y : Over.mk ηn ⟶ X.total //
        (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ X.quatAct U.q₁₁ = y } :=
      { toFun := fun φ ↦
          let φ_S1 : S₁ →ₐ[V_val] ℂ :=
            (φ.restrictScalars V_val).comp Algebra.TensorProduct.includeRight
          let y_VC : New.specOver V_val ℂ ⟶ A_V := New.specOver.map φ_S1 ≫ ι₁
          let y_tot : Over.mk ηn ⟶ X.total := id_base ≫ x_V.isGroupBaseChange.pointEquiv y_VC
          ⟨y_tot, fun a ha ↦ by
            have h1 := (hι₁_univ y_VC).mp ⟨New.specOver.map φ_S1, rfl⟩ |>.1 a ha
            dsimp only [y_tot]
            rw [← New.ModuleObj.comp_smul, ← map_smul, h1, map_zero, AddMonObj.comp_zero],
          by
            have h1 := (hι₁_univ y_VC).mp ⟨New.specOver.map φ_S1, rfl⟩ |>.2
            dsimp only [y_tot]
            rw [Category.assoc, ← hquat_V.2.2.2.2.2 y_VC U.q₁₁]
            erw [h1]⟩
        invFun := fun ⟨y, hy_wE, hy_q11⟩ ↦ by
          let id_base_inv : (Over.map x_V).obj (New.specOver V_val ℂ) ⟶ Over.mk ηn :=
            Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hα.symm)
          let y_VC : New.specOver V_val ℂ ⟶ A_V :=
            x_V.isGroupBaseChange.pointEquiv.symm (id_base_inv ≫ y)
          have hy_VC : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧ y_VC ≫ quatAct_V U.q₁₁ = y_VC := by
            refine ⟨fun a ha ↦ x_V.isGroupBaseChange.pointEquiv.injective ?_,
              x_V.isGroupBaseChange.pointEquiv.injective ?_⟩
            · rw [map_smul, map_zero, x_V.isGroupBaseChange.pointEquiv.apply_symm_apply,
                ← New.ModuleObj.comp_smul, hy_wE a ha, AddMonObj.comp_zero]
            · rw [hquat_V.2.2.2.2.2, x_V.isGroupBaseChange.pointEquiv.apply_symm_apply,
                Category.assoc, hy_q11]
          let z_VC := Classical.choose ((hι₁_univ y_VC).mpr hy_VC)
          let φ_S1 : S₁ →ₐ[V_val] ℂ := New.specOver.map_bijective.surjective z_VC |>.choose
          exact Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ) φ_S1 (fun _ _ ↦ mul_comm _ _)
        left_inv := fun φ ↦ by
          apply Algebra.TensorProduct.ext (by ext)
          ext s
          dsimp only
          set id_base_inv : (Over.map x_V).obj (New.specOver V_val ℂ) ⟶ Over.mk ηn :=
            Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hα.symm)
          set y_VC := x_V.isGroupBaseChange.pointEquiv.symm
            (id_base_inv ≫ id_base ≫ x_V.isGroupBaseChange.pointEquiv
              (New.specOver.map ((φ.restrictScalars V_val).comp Algebra.TensorProduct.includeRight) ≫ ι₁))
          have hy_VC_eq : y_VC = New.specOver.map ((φ.restrictScalars V_val).comp
              Algebra.TensorProduct.includeRight) ≫ ι₁ := by
            dsimp only [y_VC]
            have h_id : id_base_inv ≫ id_base = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
            rw [← Category.assoc, h_id, Category.id_comp, LinearEquiv.symm_apply_apply]
          have hy_VC_cond : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧
              y_VC ≫ quatAct_V U.q₁₁ = y_VC :=
            (hι₁_univ y_VC).mp ⟨New.specOver.map ((φ.restrictScalars V_val).comp
              Algebra.TensorProduct.includeRight), hy_VC_eq.symm⟩
          have hz_spec := Classical.choose_spec ((hι₁_univ y_VC).mpr hy_VC_cond)
          have h_map := (New.specOver.map_bijective.surjective
            (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose_spec
          have hz_eq : New.specOver.map (New.specOver.map_bijective.surjective
              (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose =
              New.specOver.map ((φ.restrictScalars V_val).comp Algebra.TensorProduct.includeRight) :=
            hι₁_mono.right_cancellation _ _ (by rw [h_map, hz_spec, hy_VC_eq])
          have hφ_eq := New.specOver.map_bijective.injective hz_eq
          let φ_S1 : S₁ →ₐ[V_val] ℂ :=
            (New.specOver.map_bijective.surjective
              (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose
          have h1 := Algebra.TensorProduct.lift_tmul (Algebra.ofId ℂ ℂ) φ_S1
            (fun _ _ ↦ mul_comm _ _) (1 : ℂ) s
          dsimp at h1 ⊢
          rw [h1, one_mul]
          exact AlgHom.congr_fun hφ_eq s
        right_inv := fun ⟨y, hy_wE, hy_q11⟩ ↦ Subtype.ext <| by
          dsimp only
          set id_base_inv : (Over.map x_V).obj (New.specOver V_val ℂ) ⟶ Over.mk ηn :=
            Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hα.symm)
          set y_VC := x_V.isGroupBaseChange.pointEquiv.symm (id_base_inv ≫ y)
          have hy_VC_cond : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧
              y_VC ≫ quatAct_V U.q₁₁ = y_VC := by
            refine ⟨fun a ha ↦ x_V.isGroupBaseChange.pointEquiv.injective ?_,
              x_V.isGroupBaseChange.pointEquiv.injective ?_⟩
            · rw [map_smul, map_zero, x_V.isGroupBaseChange.pointEquiv.apply_symm_apply,
                ← New.ModuleObj.comp_smul, hy_wE a ha, AddMonObj.comp_zero]
            · rw [hquat_V.2.2.2.2.2, x_V.isGroupBaseChange.pointEquiv.apply_symm_apply,
                Category.assoc, hy_q11]
          have hz_spec := Classical.choose_spec ((hι₁_univ y_VC).mpr hy_VC_cond)
          have h_map := (New.specOver.map_bijective.surjective
            (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose_spec
          have h_incl : ((Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ)
              (New.specOver.map_bijective.surjective
                (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose
              (fun _ _ ↦ mul_comm _ _)).restrictScalars V_val).comp
              Algebra.TensorProduct.includeRight =
              (New.specOver.map_bijective.surjective
                (Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond))).choose := by
            ext s; simp
          rw [h_incl, h_map, hz_spec, x_V.isGroupBaseChange.pointEquiv.apply_symm_apply,
            ← Category.assoc]
          have h_id : id_base ≫ id_base_inv = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
          rw [h_id, Category.id_comp] }
    rw [Nat.card_congr e_pts]
    exact carayol_morita_torsion_card_complex X z e_η he_ker he_smul he_hol_η wE U
  have h_finrank_R0 : Module.finrank ℂ R₀ = Module.finrank V_val S₁ := by
    let bS := Module.finBasis V_val S₁
    let bR0 := bS.baseChange ℂ
    rw [Module.finrank_eq_card_basis bR0, Module.finrank_eq_card_basis bS]
    simp only [Fintype.card_fin]
  rw [← h_finrank_R0, carayol_finrank_tensor_complex_eq_card h_R0_tan, h_card_R0]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- Base change of a finite free `V`-algebra `S₁` to `k` preserves `finrank`. -/
lemma carayol_finrank_baseChange {V k S₁ : Type} [CommRing V] [StrongRankCondition V]
    [Field k] [Algebra V k] [CommRing S₁] [Algebra V S₁] [Module.Finite V S₁] [Module.Free V S₁] :
    Module.finrank k (TensorProduct V k S₁) = Module.finrank V S₁ := by
  let bS := Module.finBasis V S₁
  let bSk := bS.baseChange k
  rw [Module.finrank_eq_card_basis bSk, Module.finrank_eq_card_basis bS]
  simp only [Fintype.card_fin]

end Lib.HilbertGalois.Carayol
