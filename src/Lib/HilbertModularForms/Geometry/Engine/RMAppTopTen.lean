module

public import Lib.General.Geometry.LineBundles
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Lib.General.Geometry.ProjectiveSpace
import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-!
# Tensor Pushout and Gluing Helpers for Finite Local `appTop`

Extracts `appTopTenData`, `appTopMuA`, and `exists_appTop_glued_k_section` from
`abelianScheme_isIso_appTop_of_finiteLocal`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open New New.LineBundle
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing

namespace Lib.HilbertModularForms.Geometry.Engine

def appTopTenData {B : Type} [CommRing B] (A : AbelianScheme (Spec (.of B)))
    (R : Type) [CommRing R] (ψ : B →+* R) (U : A.toScheme.affineOpens) :
    let _ : Algebra B R := ψ.toAlgebra
    let _ : Algebra B Γ(A.toScheme, U.1) :=
      ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
    Σ' (e : Γ((A.baseChange (specMap ψ)).toScheme,
        pullback.fst A.toOver.hom (specMap ψ) ⁻¹ᵁ U.1) ≅
        .of (TensorProduct B Γ(A.toScheme, U.1) R)),
      (pullback.fst A.toOver.hom (specMap ψ)).app U.1 ≫ e.hom =
        CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom :=
  let _ : Algebra B R := ψ.toAlgebra
  let R_U := Γ(A.toScheme, U.1)
  let _ : Algebra B R_U :=
    ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
  let qR := specMap ψ
  let ιR := pullback.fst A.toOver.hom qR
  let AR := A.baseChange qR
  let H := IsPullback.of_hasPullback A.toOver.hom qR
  have hUY : ιR ⁻¹ᵁ U.1 = pullback.fst A.toOver.hom qR ⁻¹ᵁ U.1 ⊓
      pullback.snd A.toOver.hom qR ⁻¹ᵁ ⊤ := by
    ext x; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
  have hUST : (⊤ : (Spec (.of R)).Opens) ≤ qR ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]
  have hUSX : U.1 ≤ A.toOver.hom ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  have hpush := (isIso_pushoutSection_iff H hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY
      (isAffineOpen_top _) (isAffineOpen_top _) U.2)
  let e_B : Γ(Spec (.of B), ⊤) ≅ .of B := Scheme.ΓSpecIso (.of B)
  let e_R : Γ(Spec (.of R), ⊤) ≅ .of R := Scheme.ΓSpecIso (.of R)
  have h_top_pre : ιR ⁻¹ᵁ U.1 ≤ AR.toOver.hom ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  have hpush' : IsPushout (CommRingCat.ofHom (algebraMap B R_U))
      (CommRingCat.ofHom ψ) (ιR.app U.1)
      (e_R.inv ≫ AR.toOver.hom.appLE ⊤ (ιR ⁻¹ᵁ U.1) h_top_pre) := by
    refine hpush.of_iso e_B (Iso.refl _) e_R (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      change A.toOver.hom.appLE ⊤ U.1 hUSX =
        e_B.hom ≫ e_B.inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top
      rw [Iso.hom_inv_id_assoc]
    · have hqR_app : qR.appLE ⊤ ⊤ hUST = qR.appTop := by
        dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; congr 2
      rw [hqR_app]
      exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ)
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact Scheme.Hom.appLE_eq_app ιR
    · rw [Iso.refl_hom, Category.comp_id]
      change AR.toOver.hom.appLE ⊤ (ιR ⁻¹ᵁ U.1) h_top_pre =
        e_R.hom ≫ e_R.inv ≫ AR.toOver.hom.appLE ⊤ (ιR ⁻¹ᵁ U.1) h_top_pre
      rw [Iso.hom_inv_id_assoc]
  ⟨hpush'.isColimit.coconePointUniqueUpToIso (CommRingCat.pushoutCoconeIsColimit B R_U R),
    hpush'.isColimit.comp_coconePointUniqueUpToIso_hom
      (CommRingCat.pushoutCoconeIsColimit B R_U R) .left⟩

def appTopMuA {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B]
    (π_B : B →ₐ[k] k) (hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B)
    (a : B) (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0) :
    let _ : Algebra B k := π_B.toRingHom.toAlgebra
    k →ₗ[B] B :=
  let _ : Algebra B k := π_B.toRingHom.toAlgebra
  { toFun := fun x ↦ algebraMap k B x * a
    map_add' := fun x y ↦ by rw [map_add, add_mul]
    map_smul' := fun b x ↦ by
      change algebraMap k B (π_B b * x) * a = b * (algebraMap k B x * a)
      have hb_max : b - algebraMap k B (π_B b) ∈ IsLocalRing.maximalIdeal B := by
        rw [← hker_π, RingHom.mem_ker, map_sub]
        change π_B b - π_B (algebraMap k B (π_B b)) = 0; simp
      have hba := ha_soc _ hb_max
      rw [sub_mul] at hba
      rw [map_mul, mul_right_comm, ← sub_eq_zero.mp hba]; ring }

lemma exists_appTop_glued_k_section
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B)
    {a : B} (ha_ne : a ≠ 0) (ha_max : a ∈ IsLocalRing.maximalIdeal B)
    (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0)
    (A : AbelianScheme (Spec (.of B)))
    (hAk_iso : IsIso (A.baseChange (specMap π_B.toRingHom)).toOver.hom.appTop)
    (g : Γ(A.toScheme, ⊤))
    (hg_ι : (pullback.fst A.toOver.hom (specMap (Ideal.Quotient.mkₐ k (Ideal.span {a})).toRingHom)).appTop g = 0) :
    let q_k := specMap π_B.toRingHom
    let A_k := A.baseChange q_k
    let ι_k := pullback.fst A.toOver.hom q_k
    ∃ (h_U : ∀ U : A.toScheme.affineOpens, Γ(A.toScheme, U.1)) (c_k : Γ(Spec (.of k), ⊤)),
      (∀ U : A.toScheme.affineOpens,
        ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom a * h_U U =
          A.toScheme.presheaf.map (homOfLE le_top).op g) ∧
      (∀ U : A.toScheme.affineOpens,
        A_k.toScheme.presheaf.map (homOfLE le_top).op (A_k.toOver.hom.appTop c_k) =
          ι_k.app U.1 (h_U U)) := by
  let I : Ideal B := Ideal.span {a}
  let B' := B ⧸ I
  let φ : B →ₐ[k] B' := Ideal.Quotient.mkₐ k I
  have hI_le_max : I ≤ IsLocalRing.maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_max)
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI_le_max
  have : Nontrivial B' := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let q := specMap φ.toRingHom
  let A' := A.baseChange q
  let ι := pullback.fst A.toOver.hom q
  let q_k := specMap π_B.toRingHom
  let A_k := A.baseChange q_k
  let ι_k := pullback.fst A.toOver.hom q_k
  have h_fact (U : A.toScheme.affineOpens) :
      ∃ h_U : Γ(A.toScheme, U.1),
        ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom a * h_U =
          A.toScheme.presheaf.map (homOfLE le_top).op g := by
    let R_U := Γ(A.toScheme, U.1)
    let _ : Algebra B R_U :=
      ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
    obtain ⟨e_ten, he_inl⟩ := appTopTenData A B' φ.toRingHom U
    have hg_U_0 : (pullback.fst A.toOver.hom (specMap φ.toRingHom)).app U.1
        (A.toScheme.presheaf.map (homOfLE le_top).op g) = 0 := by
      have hnat_g := ConcreteCategory.congr_hom
        (Scheme.Hom.naturality ι (homOfLE (le_top : U.1 ≤ ⊤)).op) g
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat_g
      refine hnat_g.trans ?_
      change (A'.toScheme.presheaf.map _) (ι.app ⊤ g) = 0
      rw [show ι.app ⊤ g = ι.appTop g from rfl, hg_ι]
      exact map_zero _
    let q_U := Algebra.TensorProduct.quotIdealMapEquivTensorQuot R_U I
    have hqU_0 : Ideal.Quotient.mk (I.map (algebraMap B R_U))
        (A.toScheme.presheaf.map (homOfLE le_top).op g) = 0 := by
      apply q_U.injective
      rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
      have h1' : e_ten.hom ((pullback.fst A.toOver.hom (specMap φ.toRingHom)).app U.1
          (A.toScheme.presheaf.map (homOfLE le_top).op g)) =
          (A.toScheme.presheaf.map (homOfLE le_top).op g) ⊗ₜ[B] (1 : B') :=
        ConcreteCategory.congr_hom he_inl _
      have h2' : e_ten.hom ((pullback.fst A.toOver.hom (specMap φ.toRingHom)).app U.1
          (A.toScheme.presheaf.map (homOfLE le_top).op g)) = e_ten.hom 0 :=
        congrArg e_ten.hom hg_U_0
      rw [map_zero] at h2'
      exact h1'.symm.trans h2'
    have hmem : A.toScheme.presheaf.map (homOfLE le_top).op g ∈
        Ideal.span {algebraMap B R_U a} := by
      rw [← Set.image_singleton, ← Ideal.map_span]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hqU_0
    obtain ⟨h_U, hh_U⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨h_U, hh_U.symm⟩
  choose h_U hh_U using h_fact
  let _ : Algebra B k := π_B.toRingHom.toAlgebra
  let tenkIso (U : A.toScheme.affineOpens) := (appTopTenData A k π_B.toRingHom U).1
  have h_tenk_inl (U : A.toScheme.affineOpens) := (appTopTenData A k π_B.toRingHom U).2
  let μ_a := appTopMuA π_B hker_π a ha_soc
  have hμ_inj : Function.Injective μ_a := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hx0
    have hu : IsUnit (algebraMap k B x) := (IsUnit.mk0 x hx0).map (algebraMap k B)
    exact ha_ne (hu.mul_right_eq_zero.mp hx)
  have hL_inj (V : A.toScheme.affineOpens) :
      let _ : Algebra B Γ(A.toScheme, V.1) :=
        ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ V.1 le_top).hom.toAlgebra
      Function.Injective ((TensorProduct.rid B Γ(A.toScheme, V.1)).toLinearMap.comp
        (LinearMap.lTensor Γ(A.toScheme, V.1) μ_a)) := by
    let R_V := Γ(A.toScheme, V.1)
    let algV : Algebra B R_V :=
      ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ V.1 le_top).hom.toAlgebra
    have : Flat A.toOver.hom := inferInstance
    have hflat_V : (A.toOver.hom.appLE ⊤ V.1 le_top).hom.Flat :=
      HasRingHomProperty.appLE @Flat A.toOver.hom inferInstance
        ⟨⊤, isAffineOpen_top _⟩ V le_top
    have : Module.Flat B R_V := by
      rw [← RingHom.flat_algebraMap_iff]
      change ((A.toOver.hom.appLE ⊤ V.1 le_top).hom.comp
        (Scheme.ΓSpecIso (.of B)).inv.hom).Flat
      have h_inv_flat : (ConcreteCategory.hom (Scheme.ΓSpecIso (.of B)).inv).Flat :=
        RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv)
      exact RingHom.Flat.comp h_inv_flat hflat_V
    exact (TensorProduct.rid B R_V).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap μ_a hμ_inj)
  let h_k_loc (U : A.toScheme.affineOpens) : Γ(A_k.toScheme, ι_k ⁻¹ᵁ U.1) := ι_k.app U.1 (h_U U)
  have h_loc_eq : ∀ (U V : A.toScheme.affineOpens) (hVU : V.1 ≤ U.1),
      A_k.toScheme.presheaf.map (homOfLE (ι_k.preimage_mono hVU)).op (h_k_loc U) = h_k_loc V := by
    intro U V hVU
    let R_V := Γ(A.toScheme, V.1)
    let _ : Algebra B R_V :=
      ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ V.1 le_top).hom.toAlgebra
    let res_UV := A.toScheme.presheaf.map (homOfLE hVU).op
    have h_nat_ι : A_k.toScheme.presheaf.map (homOfLE (ι_k.preimage_mono hVU)).op
        (ι_k.app U.1 (h_U U)) = ι_k.app V.1 (res_UV (h_U U)) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.naturality ι_k (homOfLE hVU).op) (h_U U)).symm
    rw [show h_k_loc U = ι_k.app U.1 (h_U U) from rfl, h_nat_ι, show h_k_loc V = ι_k.app V.1 (h_U V) from rfl]
    apply (ConcreteCategory.bijective_of_isIso (tenkIso V).hom).1
    have hinl := ConcreteCategory.congr_hom (h_tenk_inl V)
    have hl : (tenkIso V).hom (ι_k.app V.1 (res_UV (h_U U))) = (res_UV (h_U U)) ⊗ₜ[B] (1 : k) :=
      hinl (res_UV (h_U U))
    have hr : (tenkIso V).hom (ι_k.app V.1 (h_U V)) = (h_U V) ⊗ₜ[B] (1 : k) := hinl (h_U V)
    rw [hl, hr]
    apply hL_inj V
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    dsimp [μ_a, appTopMuA]; rw [map_one, one_mul]; simp only [Algebra.smul_def]
    change algebraMap B R_V a * res_UV (h_U U) = algebraMap B R_V a * h_U V
    have hhV := hh_U V
    change algebraMap B R_V a * h_U V = _ at hhV
    have hhU := hh_U U
    change ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom a * h_U U = _ at hhU
    have h_alg_res : res_UV (((Scheme.ΓSpecIso (.of B)).inv ≫
        A.toOver.hom.appLE ⊤ U.1 le_top).hom a) = algebraMap B R_V a := by
      change (res_UV.hom ((A.toOver.hom.appLE ⊤ U.1 le_top).hom ((Scheme.ΓSpecIso (.of B)).inv.hom a))) =
        (A.toOver.hom.appLE ⊤ V.1 le_top).hom ((Scheme.ΓSpecIso (.of B)).inv.hom a)
      rw [← ConcreteCategory.comp_apply]; congr 2; dsimp only [res_UV, Scheme.Hom.appLE]
      rw [Category.assoc, ← Functor.map_comp]; rfl
    rw [hhV, ← h_alg_res]; erw [← map_mul res_UV.hom, hhU]
    dsimp only [res_UV]; erw [← ConcreteCategory.comp_apply, ← A.toScheme.presheaf.map_comp]; rfl
  have h_compat : TopCat.Presheaf.IsCompatible A_k.toScheme.presheaf
      (fun U : A.toScheme.affineOpens ↦ ι_k ⁻¹ᵁ U.1) h_k_loc := by
    intro U₁ U₂
    have hcov : ι_k ⁻¹ᵁ U₁.1 ⊓ ι_k ⁻¹ᵁ U₂.1 ≤
        ⨆ V : {V : A.toScheme.affineOpens // V.1 ≤ U₁.1 ⊓ U₂.1}, ι_k ⁻¹ᵁ V.1.1 := by
      intro x hx
      obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hW_le⟩ :=
        A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx (U₁.1 ⊓ U₂.1).isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW_aff⟩, hW_le⟩, hxW⟩
    refine A_k.toScheme.sheaf.eq_of_locally_eq'
      (fun V : {V : A.toScheme.affineOpens // V.1 ≤ U₁.1 ⊓ U₂.1} ↦ ι_k ⁻¹ᵁ V.1.1)
      _ (fun V ↦ homOfLE (ι_k.preimage_mono V.2)) hcov _ _ fun V ↦ ?_
    dsimp only
    change (A_k.toScheme.presheaf.map (homOfLE _).op ≫ A_k.toScheme.presheaf.map (homOfLE _).op) (h_k_loc U₁) =
      (A_k.toScheme.presheaf.map (homOfLE _).op ≫ A_k.toScheme.presheaf.map (homOfLE _).op) (h_k_loc U₂)
    rw [← A_k.toScheme.presheaf.map_comp, ← A_k.toScheme.presheaf.map_comp]
    exact (h_loc_eq U₁ V.1 (V.2.trans inf_le_left)).trans (h_loc_eq U₂ V.1 (V.2.trans inf_le_right)).symm
  have hcov_top : (⊤ : A_k.toScheme.Opens) ≤ ⨆ U : A.toScheme.affineOpens, ι_k ⁻¹ᵁ U.1 := by
    intro x _
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, -⟩ :=
      A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι_k x)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW_aff⟩, hxW⟩
  obtain ⟨h_k, hh_k, -⟩ := A_k.toScheme.sheaf.existsUnique_gluing'
    (fun U : A.toScheme.affineOpens ↦ ι_k ⁻¹ᵁ U.1) ⊤ (fun U ↦ homOfLE le_top) hcov_top h_k_loc h_compat
  obtain ⟨c_k, hc_k⟩ := (ConcreteCategory.isIso_iff_bijective A_k.toOver.hom.appTop).mp hAk_iso |>.2 h_k
  exact ⟨h_U, c_k, hh_U, fun U ↦ by rw [hc_k]; exact hh_k U⟩

end Lib.HilbertModularForms.Geometry.Engine
