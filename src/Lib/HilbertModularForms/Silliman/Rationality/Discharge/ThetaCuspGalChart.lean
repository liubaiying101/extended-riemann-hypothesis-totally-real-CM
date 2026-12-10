module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCancel
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalL
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpCompat
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspNonvanishing
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Galois Chart Endomorphism on `W_ℂ ep (Sum.inl (Sum.inr ()))` (`ThetaCuspGalChart`)

Provides the clean algebraic bridge on the Galois-fixed chart `j_e0 := Sum.inl (Sum.inr ())`:
1. `augE0Idx ep : ExtNonemptyIdx ep` (nonempty since `rmAugE0 ≠ 0`).
2. `extractRatio_W_augE0_galL`: `extractRatio_W ep D _ (galL ep D σ s) = galY0Ext.appLE (extractRatio_W ep D _ s)`.
3. `extractRatio_ℂ_extBaseSectionC`: compatibility of `extractRatio_ℂ` with `extBaseSectionC`.
4. `galWℂRingHom`: `σ_ℂ`-semilinear ring endomorphism of `Γ(Y0ℂ, W_ℂ ep (augE0Idx ep).1)` sending
   `extRatioA` by `galIndexPerm` (up to unit scalar) and `extractRatio_ℂ (extBaseSectionC ·)` by `galL`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section AugE0Chart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma augE0_ne_zero (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) :
    rmExtNullForm ep (Sum.inl (Sum.inr ())) ≠ 0 := by
  have _ : 2 ≤ Module.finrank ℚ F := hF
  obtain ⟨L₀, hL₀_ne, hL₀_t⟩ := exists_slash_rmAugE0_tendsto_ne_zero (P.t cl) ep.he odd_one
    ep.hr' (one_mem (GL2Plus F))
  intro h0
  have hfun : slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) (1 : GL (Fin 2) F)
      (rmAugE0 (P.t cl) ep.e 1 ep.r') = 0 := by
    ext τ
    change slash _ 1 (rmExtNullForm ep (Sum.inl (Sum.inr ()))).1 τ = 0
    rw [h0]; simp [slash]
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  rw [hfun] at hL₀_t
  exact hL₀_ne (tendsto_nhds_unique hL₀_t tendsto_const_nhds)

/-- Nonempty chart index `j_e0 := Sum.inl (Sum.inr ())`, fixed pointwise by `galIndexPerm`. -/
def augE0Idx (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) : ExtNonemptyIdx ep :=
  ⟨Sum.inl (Sum.inr ()), nonempty_W_ℂ_of_nonempty_V_chart ep (Sum.inl (Sum.inr ())) <| by
    have hfun : (rmExtNullForm ep (Sum.inl (Sum.inr ()))).1 ≠ 0 :=
      fun h0 ↦ augE0_ne_zero hF ep (Subtype.ext h0)
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hfun
    refine ⟨fun p ↦ (τ p : ℂ), fun p ↦ (τ p).im_pos, ?_⟩
    have hτ' : (fun p ↦ UpperHalfPlane.ofComplex ((τ p : ℂ))) = τ :=
      funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
    rwa [hτ']⟩

lemma galY0Ext_preimage_W_augE0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep / ℚ)) :
    galY0Ext ep σ ⁻¹ᵁ W_ext ep (Sum.inl (Sum.inr ())) = W_ext ep (Sum.inl (Sum.inr ())) := by
  rw [galY0Ext_preimage_W, galIndexPerm_augE0]

lemma extractRatio_W_augE0_galL (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ : Gal(K_ext ep / ℚ))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    extractRatio_W ep D (Sum.inl (Sum.inr ())) (galL ep D σ s) =
      ((galY0Ext ep σ).appLE (W_ext ep (Sum.inl (Sum.inr ()))) (W_ext ep (Sum.inl (Sum.inr ())))
        (galY0Ext_preimage_W_augE0 ep σ).ge).hom (extractRatio_W ep D (Sum.inl (Sum.inr ())) s) := by
  let e0 : ExtIndex ep := Sum.inl (Sum.inr ())
  refine injective_smul_sectionTensorPow_g1_ext ep D e0 le_rfl ?_
  dsimp only [e0]
  change extractRatio_W ep D (Sum.inl (Sum.inr ())) (galLFun ep D σ s) •
      sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep (Sum.inl (Sum.inr ()))) =
    ((galY0Ext ep σ).appLE (W_ext ep (Sum.inl (Sum.inr ()))) (W_ext ep (Sum.inl (Sum.inr ())))
      (galY0Ext_preimage_W_augE0 ep σ).ge).hom (extractRatio_W ep D (Sum.inl (Sum.inr ())) s) •
    sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep (Sum.inl (Sum.inr ())))
  rw [← extractRatio_W_spec ep D (Sum.inl (Sum.inr ())) (galLFun ep D σ s)]
  symm
  let U := fun i : ExtIndex ep ↦ W_ext ep (galIndexPerm ep σ i)
  have hgl := (TopCat.Presheaf.IsSheaf.isSheafUniqueGluing
    ((TauCeti.tensorPow (L0Ext_O ep) D).obj.isSheaf) U
    (galLocalSection ep D σ s) (galLocalSection_compat ep D σ s)).choose_spec.1 (Sum.inl (Sum.inr ()))
  change ((TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map
      (TopologicalSpace.Opens.leSupr U (Sum.inl (Sum.inr ()))).op) _ =
    galLocalSection ep D σ s (Sum.inl (Sum.inr ())) at hgl
  have he0 : W_ext ep (galIndexPerm ep σ (Sum.inl (Sum.inr ()))) = W_ext ep (Sum.inl (Sum.inr ())) := by
    rw [galIndexPerm_augE0]
  have hres : (TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map
      (homOfLE le_top : W_ext ep (Sum.inl (Sum.inr ())) ⟶ ⊤).op (galLFun ep D σ s) =
      (TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map (eqToHom he0.symm).op
        (galLocalSection ep D σ s (Sum.inl (Sum.inr ()))) := by
    dsimp only [galLFun]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hgl,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 2
  rw [hres]
  dsimp only [galLocalSection]
  have hm0 : ((TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map (eqToHom he0.symm).op)
      (galLocalRatio ep D σ s (Sum.inl (Sum.inr ())) •
        sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep (galIndexPerm ep σ (Sum.inl (Sum.inr ()))))) =
      (Y0Ext_O ep).presheaf.map (eqToHom he0.symm).op
          (galLocalRatio ep D σ s (Sum.inl (Sum.inr ()))) •
        ((TauCeti.tensorPow (L0Ext_O ep) D).obj.presheaf.map (eqToHom he0.symm).op)
          (sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep (galIndexPerm ep σ (Sum.inl (Sum.inr ()))))) :=
    ((TauCeti.tensorPow (L0Ext_O ep) D).obj.val.map _).hom.map_smul _ _
  rw [hm0, map_sectionTensorPow]
  dsimp only [galLocalRatio]
  congr 1
  · rw [map_mul, galPhaseUnit_augE0, Units.val_one, one_pow, map_one, map_one, one_mul]
    exact (ConcreteCategory.congr_hom ((galY0Ext ep σ).appLE_map _ (eqToHom he0.symm).op) _).symm
  · congr 1
    dsimp only [g1_W_ext_i]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 2

lemma extractRatio_ℂ_extBaseSectionC (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (j : ExtNonemptyIdx ep) (s : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    extractRatio_ℂ ep D j (extBaseSectionC ep D s) =
      ((pY0ℂ ep).appLE (W_ext ep j.1) (W_ℂ ep j.1) le_rfl).hom (extractRatio_W ep D j.1 s) := by
  rw [extractRatio_ℂ_eq_iff ep hD]
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
  let M_C := (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj
  let φ₀ := monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D
  let φ_mod : ((InvertibleSheaf.pullback (pY0ℂ ep)).obj (TauCeti.tensorPow (L0Ext_O ep) D)).obj ≅ M_C :=
    { hom := φ₀.hom.hom, inv := φ₀.inv.hom,
      hom_inv_id := congrArg (·.hom) φ₀.hom_inv_id, inv_hom_id := congrArg (·.hom) φ₀.inv_hom_id }
  let φ : (Scheme.Modules.pullback (pY0ℂ ep)).obj M_O ≅ M_C :=
    eqToIso (InvertibleSheaf.pullback_obj_obj (pY0ℂ ep) (TauCeti.tensorPow (L0Ext_O ep) D)).symm ≪≫ φ_mod
  have hleTop : W_ℂ ep j.1 ≤ pY0ℂ ep ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  have hres : M_C.presheaf.map (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op (extBaseSectionC ep D s) =
      φ.hom.app (W_ℂ ep j.1)
        ((pY0ℂ ep).pullbackSectionsLE M_O ⊤ (W_ℂ ep j.1) hleTop s) := by
    have hpb : ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map
        (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op
        ((pY0ℂ ep).pullbackSectionsLE M_O ⊤ ⊤ (Scheme.Hom.preimage_top _).ge s) =
        (pY0ℂ ep).pullbackSectionsLE M_O ⊤ (W_ℂ ep j.1) hleTop s := by
      rw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
    have hbase_s : extBaseSectionC ep D s =
        φ₀.hom.hom.app ⊤ ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge s) := by
      let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
      have ht := extBaseChangeSectionsEquiv_tmul ep D (1 : ℂ) s
      rw [one_smul] at ht; exact ht
    have hφ_eq : φ.hom.app ⊤ ((pY0ℂ ep).pullbackSectionsLE M_O ⊤ ⊤ (Scheme.Hom.preimage_top _).ge s) =
        extBaseSectionC ep D s := by
      rw [hbase_s]; rfl
    have hnat := φ.hom.naturality_apply (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤)
      ((pY0ℂ ep).pullbackSectionsLE M_O ⊤ ⊤ (Scheme.Hom.preimage_top _).ge s)
    rw [hφ_eq] at hnat
    exact hnat.symm.trans (congrArg (φ.hom.app (W_ℂ ep j.1)) hpb)
  have hloc : (pY0ℂ ep).pullbackSectionsLE M_O ⊤ (W_ℂ ep j.1) hleTop s =
      (pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
        (extractRatio_W ep D j.1 s • sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep j.1)) := by
    rw [← extractRatio_W_spec ep D j.1 s, Scheme.Hom.pullbackSectionsLE_map]
  have hsmul : (pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
      (extractRatio_W ep D j.1 s • sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep j.1)) =
      ((pY0ℂ ep).appLE (W_ext ep j.1) (W_ℂ ep j.1) le_rfl).hom (extractRatio_W ep D j.1 s) •
        (pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
          (sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep j.1)) :=
    map_smulₛₗ ((pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl)
      (extractRatio_W ep D j.1 s) _
  have hpow : φ.hom.app (W_ℂ ep j.1)
      ((pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
        (sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep j.1))) = s_gen_ℂ ep D j.1 := by
    have h1 : φ.hom.app (W_ℂ ep j.1)
        ((pY0ℂ ep).pullbackSectionsLE M_O (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
          (sectionTensorPow (L0Ext_O ep) D (g1_W_ext_i ep j.1))) =
        sectionTensorPow ((InvertibleSheaf.pullback (pY0ℂ ep)).obj (L0Ext_O ep)) D
          ((pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
            (g1_W_ext_i ep j.1)) :=
      monoidalTensorPowIso_pullback_sectionTensorPow (pY0ℂ ep) (L0Ext_O ep) D
        (le_rfl : W_ℂ ep j.1 ≤ pY0ℂ ep ⁻¹ᵁ W_ext ep j.1) (g1_W_ext_i ep j.1)
    have h2 : (pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj (W_ext ep j.1) (W_ℂ ep j.1) le_rfl
        (g1_W_ext_i ep j.1) = g1_W_ℂ ep j.1 := by
      dsimp only [g1_W_ℂ, g1_ℂ, g1_W_ext_i]
      change _ = ((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map
        (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op
        ((pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge
          (g1_ext_i ep j.1))
      rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]
    rw [h1, h2]; rfl
  rw [hres, hloc, hsmul, φ.hom.app_smul, hpow]

end AugE0Chart

section GalChartRingHom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

/-- `σ_ℂ`-semilinear ring endomorphism of `Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (Sum.inl (Sum.inr ())))`
lifting `galY0Ext ep σ_ext`. -/
def galWℂRingHom (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o)) :
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) →+*
      Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) :=
  let W_O := W_ext ep (augE0Idx hF ep).1; let W_C := W_ℂ ep (augE0Idx hF ep).1
  let _ := openAlgebraO (sY0Ext (C_ext_O ep)) W_O; let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ W_C
  let eB := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ)
    (isAffineOpen_W_ext ep (augE0Idx hF ep).1)
  let ψ_O : Γ(Y0Ext_O ep, W_O) →+* Γ(Y0Ext_O ep, W_O) :=
    ((galY0Ext ep σ_ext).appLE W_O W_O (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom
  have hbase (o : O_ext ep) (a : Γ(Y0Ext_O ep, W_O)) :
      ψ_O (o • a) = ringOfIntegersAlgEquiv σ_ext o • ψ_O a := by
    change ψ_O (y0BaseMap ep W_O o * a) = y0BaseMap ep W_O (ringOfIntegersAlgEquiv σ_ext o) * ψ_O a
    rw [map_mul]
    exact congrArg (· * ψ_O a)
      (galY0Ext_appLE_y0BaseMap ep σ_ext (U := W_O) (V := W_O)
        (galY0Ext_preimage_W_augE0 ep σ_ext).ge o)
  let bilAdd : Γ(Y0Ext_O ep, W_O) ⊗[O_ext ep] ℂ →+ Γ(Y0Ext_O ep, W_O) ⊗[O_ext ep] ℂ :=
    TensorProduct.liftAddHom
      { toFun := fun a ↦
          { toFun := fun c ↦ ψ_O a ⊗ₜ[O_ext ep] σ_ℂ c
            map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
            map_add' c₁ c₂ := by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := by ext c; simp [TensorProduct.zero_tmul]
        map_add' a₁ a₂ := by ext c; simp [map_add, TensorProduct.add_tmul] }
      fun o a c ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hbase]
        rw [TensorProduct.smul_tmul]
        change ψ_O a ⊗ₜ[O_ext ep] (ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o) * σ_ℂ c) =
          ψ_O a ⊗ₜ[O_ext ep] σ_ℂ (ιO_ext ep o * c)
        rw [map_mul, hcompat o]
  let bilRing : Γ(Y0Ext_O ep, W_O) ⊗[O_ext ep] ℂ →+* Γ(Y0Ext_O ep, W_O) ⊗[O_ext ep] ℂ :=
    { toFun := bilAdd
      map_zero' := bilAdd.map_zero
      map_add' := bilAdd.map_add
      map_one' := by
        change bilAdd (1 ⊗ₜ[O_ext ep] 1) = 1 ⊗ₜ[O_ext ep] 1
        simp [bilAdd]
      map_mul' x y := by
        induction x using TensorProduct.inductionOn with
        | tmul a₁ c₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul a₂ c₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change bilAdd ((a₁ * a₂) ⊗ₜ[O_ext ep] (c₁ * c₂)) =
              bilAdd (a₁ ⊗ₜ[O_ext ep] c₁) * bilAdd (a₂ ⊗ₜ[O_ext ep] c₂)
            simp [bilAdd]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [mul_add, bilAdd.map_add, hy₁, hy₂, bilAdd.map_add, mul_add]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [add_mul, bilAdd.map_add, hx₁, hx₂, bilAdd.map_add, add_mul] }
  eB.toRingHom.comp (bilRing.comp eB.symm.toRingHom)

lemma galWℂRingHom_algebraMap (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (c : ℂ) :
    letI := y0CAlgebra ep (W_ℂ ep (augE0Idx hF ep).1)
    galWℂRingHom hF ep σ_ℂ σ_ext hcompat (algebraMap ℂ _ c) = algebraMap ℂ _ (σ_ℂ c) := by
  let W_O := W_ext ep (augE0Idx hF ep).1; let W_C := W_ℂ ep (augE0Idx hF ep).1
  let _ := openAlgebraO (sY0Ext (C_ext_O ep)) W_O; let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ W_C
  let _ := y0CAlgebra ep W_C
  let eB := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ)
    (isAffineOpen_W_ext ep (augE0Idx hF ep).1)
  have heB (x : ℂ) : eB (1 ⊗ₜ[O_ext ep] x) =
      @algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) _ _ (y0CAlgebra ep _) x := by
    change pullbackTensorHom (sY0Ext (C_ext_O ep)) ℂ W_O (1 ⊗ₜ[O_ext ep] x) = _
    rw [pullbackTensorHom_tmul, map_one, one_mul]; rfl
  rw [← heB c]; dsimp only [galWℂRingHom, RingHom.comp_apply]
  change eB _ =
    @algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) _ _ (y0CAlgebra ep _) (σ_ℂ c)
  erw [eB.symm_apply_apply]
  change eB (((galY0Ext ep σ_ext).appLE W_O W_O (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom 1
      ⊗ₜ[O_ext ep] σ_ℂ c) = _
  rw [map_one]
  exact heB (σ_ℂ c)

lemma galWℂRingHom_app (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (a : Γ(Y0Ext_O ep, W_ext ep (augE0Idx hF ep).1)) :
    galWℂRingHom hF ep σ_ℂ σ_ext hcompat
        (((pY0ℂ ep).appLE (W_ext ep (augE0Idx hF ep).1) (W_ℂ ep (augE0Idx hF ep).1) le_rfl).hom a) =
      ((pY0ℂ ep).appLE (W_ext ep (augE0Idx hF ep).1) (W_ℂ ep (augE0Idx hF ep).1) le_rfl).hom
        (((galY0Ext ep σ_ext).appLE (W_ext ep (augE0Idx hF ep).1)
          (W_ext ep (augE0Idx hF ep).1) (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom a) := by
  let W_O := W_ext ep (augE0Idx hF ep).1; let W_C := W_ℂ ep (augE0Idx hF ep).1
  let _ := openAlgebraO (sY0Ext (C_ext_O ep)) W_O; let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ W_C
  let eB := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ)
    (isAffineOpen_W_ext ep (augE0Idx hF ep).1)
  have heB (x : Γ(Y0Ext_O ep, W_O)) :
      eB (x ⊗ₜ[O_ext ep] 1) = ((pY0ℂ ep).appLE W_O W_C le_rfl).hom x := by
    change pullbackTensorHom (sY0Ext (C_ext_O ep)) ℂ W_O (x ⊗ₜ[O_ext ep] 1) = _
    rw [pullbackTensorHom_tmul, map_one, mul_one, Scheme.Hom.app_eq_appLE]
  rw [← heB a]; dsimp only [galWℂRingHom, RingHom.comp_apply]
  change eB _ = _
  erw [eB.symm_apply_apply]
  change eB (((galY0Ext ep σ_ext).appLE W_O W_O (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom a
      ⊗ₜ[O_ext ep] σ_ℂ 1) = _
  rw [map_one]
  exact heB _

lemma galWℂRingHom_extRatioA (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (a : ExtIndex ep) :
    letI := y0CAlgebra ep (W_ℂ ep (augE0Idx hF ep).1)
    galWℂRingHom hF ep σ_ℂ σ_ext hcompat (extRatioA ep (augE0Idx hF ep) a) =
      algebraMap ℂ _ (ιO_ext ep (galPhaseUnit ep σ_ext a : O_ext ep)) *
        extRatioA ep (augE0Idx hF ep) (galIndexPerm ep σ_ext a) := by
  let j0 := augE0Idx hF ep
  let _ := y0CAlgebra ep (W_ℂ ep j0.1)
  rw [← pY0ℂ_appLE_ratio_Y0 ep j0 a, galWℂRingHom_app]
  have hrat := ratio_Y0_galY0Ext ep σ_ext (Sum.inl (Sum.inr ())) a
  have hr_eq : ((galY0Ext ep σ_ext).appLE (W_ext ep (Sum.inl (Sum.inr ())))
        (W_ext ep (Sum.inl (Sum.inr ()))) (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom
        (ratio_Y0 ep (Sum.inl (Sum.inr ())) a) =
      y0BaseMap ep (W_ext ep (Sum.inl (Sum.inr ()))) (galPhaseUnit ep σ_ext a : O_ext ep) *
        ratio_Y0 ep (Sum.inl (Sum.inr ())) (galIndexPerm ep σ_ext a) := by
    have hperm := galIndexPerm_augE0 ep σ_ext
    have hph : galPhaseUnit ep σ_ext a * (galPhaseUnit ep σ_ext (Sum.inl (Sum.inr ())))⁻¹ =
        galPhaseUnit ep σ_ext a := by rw [galPhaseUnit_augE0, inv_one, mul_one]
    rw [hph] at hrat
    refine (fun (x : ExtIndex ep) (hx : x = Sum.inl (Sum.inr ()))
        (hle : W_ext ep x ≤ galY0Ext ep σ_ext ⁻¹ᵁ W_ext ep (Sum.inl (Sum.inr ())))
        (h_eq : ((galY0Ext ep σ_ext).appLE (W_ext ep (Sum.inl (Sum.inr ()))) (W_ext ep x) hle).hom
            (ratio_Y0 ep (Sum.inl (Sum.inr ())) a) =
          y0BaseMap ep (W_ext ep x) (galPhaseUnit ep σ_ext a : O_ext ep) *
            ratio_Y0 ep x (galIndexPerm ep σ_ext a)) ↦ ?_) _ hperm _ hrat
    subst hx; exact h_eq
  change ((pY0ℂ ep).appLE (W_ext ep (Sum.inl (Sum.inr ()))) (W_ℂ ep j0.1) le_rfl).hom
      (((galY0Ext ep σ_ext).appLE (W_ext ep (Sum.inl (Sum.inr ())))
        (W_ext ep (Sum.inl (Sum.inr ()))) (galY0Ext_preimage_W_augE0 ep σ_ext).ge).hom
        (ratio_Y0 ep (Sum.inl (Sum.inr ())) a)) = _
  rw [hr_eq, map_mul]; congr 1
  · dsimp only [y0BaseMap]
    have hL : (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
          (sY0Ext (C_ext_O ep)).appLE ⊤ (W_ext ep (Sum.inl (Sum.inr ()))) le_top ≫
          (pY0ℂ ep).appLE (W_ext ep (Sum.inl (Sum.inr ()))) (W_ℂ ep j0.1) le_rfl =
        CommRingCat.ofHom (ιO_ext ep) ≫
          (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (sY0ℂ ep).appLE ⊤ (W_ℂ ep j0.1) le_top := by
      have h1 := Scheme.Hom.appLE_comp_appLE (pY0ℂ ep) (sY0Ext (C_ext_O ep)) ⊤
        (W_ext ep (Sum.inl (Sum.inr ()))) (W_ℂ ep j0.1) le_top le_rfl
      have h2 := Scheme.Hom.appLE_comp_appLE (sY0ℂ ep) (Spec.map (CommRingCat.ofHom (ιO_ext ep))) ⊤
        ⊤ (W_ℂ ep j0.1) le_top le_top
      have hpc : ∀ {f g : Y0ℂ (C_ext_O ep) ⟶ Spec (.of (O_ext ep))} (hf : f = g) (hl hl'),
          f.appLE ⊤ (W_ℂ ep j0.1) hl = g.appLE ⊤ (W_ℂ ep j0.1) hl' := fun {f g} hf _ _ ↦ by subst hf; rfl
      have h_app : (Spec.map (CommRingCat.ofHom (ιO_ext ep))).appLE ⊤ ⊤ le_top =
          (Spec.map (CommRingCat.ofHom (ιO_ext ep))).appTop := by
        dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; simp; exact Category.comp_id _
      calc _ = (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
            (pY0ℂ ep ≫ sY0Ext (C_ext_O ep)).appLE ⊤ (W_ℂ ep j0.1) le_top := congrArg _ h1
        _ = (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
            (sY0ℂ ep ≫ Spec.map (CommRingCat.ofHom (ιO_ext ep))).appLE ⊤ (W_ℂ ep j0.1) le_top :=
            congrArg _ (hpc pullback.condition _ _)
        _ = ((Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
            (Spec.map (CommRingCat.ofHom (ιO_ext ep))).appTop) ≫
            (sY0ℂ ep).appLE ⊤ (W_ℂ ep j0.1) le_top :=
            (congrArg _ h2.symm).trans (by rw [h_app, Category.assoc])
        _ = _ := by rw [← Scheme.ΓSpecIso_inv_naturality]; rfl
    exact ConcreteCategory.congr_hom hL (galPhaseUnit ep σ_ext a : O_ext ep)
  · exact pY0ℂ_appLE_ratio_Y0 ep j0 (galIndexPerm ep σ_ext a)

lemma galWℂRingHom_extractRatio (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    {D : ℕ} (hD : 0 < D) (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    galWℂRingHom hF ep σ_ℂ σ_ext hcompat
        (extractRatio_ℂ ep D (augE0Idx hF ep) (extBaseSectionC ep D s)) =
      extractRatio_ℂ ep D (augE0Idx hF ep) (extBaseSectionC ep D (galL ep D σ_ext s)) := by
  rw [extractRatio_ℂ_extBaseSectionC ep hD, extractRatio_ℂ_extBaseSectionC ep hD,
    galWℂRingHom_app]
  exact congrArg _ (extractRatio_W_augE0_galL ep D σ_ext s).symm

/-- Additive automorphism `s ↦ (s.1, galCycloChar ep σ_ext • s.2)` matching `galIndexPerm`. -/
def twistRMLevelEquiv (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ)) :
    RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) ≃+
      RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) :=
  let c : ℤ := (galCycloChar ep σ_ext : ℤ)
  have hcop_m : IsCoprime c (m_ext ep : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [c] using galCycloChar_coprime ep σ_ext)
  have hcop_ev : IsCoprime c (extEvenPhaseOrder ep : ℤ) := by
    obtain ⟨q, hq⟩ := extEvenPhaseOrder_dvd_m_ext ep
    exact (by exact_mod_cast (show m_ext ep = _ from hq) ▸ hcop_m :
      IsCoprime c ((extEvenPhaseOrder ep : ℤ) * (q : ℤ))).of_mul_right_left
  { toEquiv := twistIndexEquiv (evenPhaseOrder_nsmul_zero ep) hcop_ev
    map_add' x y := Prod.ext rfl (smul_add c x.2 y.2) }

lemma galIndexPerm_ev_eq_twist (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    galIndexPerm ep σ_ext (Sum.inr (Sum.inl s)) = Sum.inr (Sum.inl (twistRMLevelEquiv ep σ_ext s)) := rfl

end GalChartRingHom

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
