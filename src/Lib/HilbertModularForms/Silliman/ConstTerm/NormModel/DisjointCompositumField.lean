module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.DisjointCompositum
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpEquiv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Linear Disjointness of `qExp_U1(K(U_1 c))` and `E_cyc M` over `M.KGlob` (`DisjointCompositumField`)

Proves:
1. `qExp_U1_fieldRange_inter_const_Ecyc`: `qExp_U1(K(U_1 c)) ∩ constEcycHom(E_cyc M) = M.KGlob`.
2. `isGalois_E_cyc` & `finiteDimensional_E_cyc`: `E_cyc M / M.KGlob` is finite Galois.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.PointFn New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section DisjointCompositumField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma exists_tau_landsIn_of_nonempty
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (V : (U_1 M 𝔫 c).Opens) (hV : (V : Set (U_1 M 𝔫 c)).Nonempty) :
    ∃ τ : HilbertHalfSpace F, LandsIn ((muTorsClosure M 𝔫 c).point τ).left V := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x, hx⟩ := hV
  obtain ⟨_, ⟨V₀, hV₀_mem, rfl⟩, hx₀, hV₀_le⟩ :=
    (Scheme.isBasis_affineOpens (U_1 M 𝔫 c)).exists_subset_of_mem_open hx V.isOpen
  have hV₀_aff : IsAffineOpen V₀ := hV₀_mem
  have hagree (τ : HilbertHalfSpace F) (hlands : LandsIn ((muTorsClosure M 𝔫 c).point τ).left V₀) :
      ofSection (1 : Γ(U_1 M 𝔫 c, V₀)) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
        ofSection (0 : Γ(U_1 M 𝔫 c, V₀)) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left :=
    False.elim (hnone τ (hlands.mono hV₀_le))
  have h_ext := (muTorsClosure M 𝔫 c).isSeparatingFamily.pointFn_ext
    (isRegularOn_ofSection (1 : Γ(U_1 M 𝔫 c, V₀))) (isRegularOn_ofSection (0 : Γ(U_1 M 𝔫 c, V₀)))
    hagree Γ(U_1 M 𝔫 c, V₀) hV₀_aff.fromSpec (landsIn_fromSpec hV₀_aff (𝟙 _))
  rw [← Category.id_comp hV₀_aff.fromSpec, ← Spec.map_id,
    ofSection_map_fromSpec, ofSection_map_fromSpec] at h_ext
  have h10 : (1 : Γ(U_1 M 𝔫 c, V₀)) = 0 := h_ext
  have hprime := (hV₀_aff.isoSpec.hom ⟨x, hx₀⟩).isPrime
  exact hprime.ne_top ((Ideal.eq_top_iff_one _).mpr (h10 ▸ Ideal.zero_mem _))

lemma basicOpen_nonempty_of_ne_zero
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) {W : (U_1 M 𝔫 c).Opens} (hW : IsAffineOpen W)
    {s : Γ(U_1 M 𝔫 c, W)} (hs : s ≠ 0) :
    ((U_1 M 𝔫 c).basicOpen s : Set (U_1 M 𝔫 c)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hbot : (U_1 M 𝔫 c).basicOpen s = ⊥ := SetLike.coe_injective hemp
  have hagree (τ : HilbertHalfSpace F) (hlands : LandsIn ((muTorsClosure M 𝔫 c).point τ).left W) :
      ofSection s (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
        ofSection (0 : Γ(U_1 M 𝔫 c, W)) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
    by_contra hne
    have hz : ofSection (0 : Γ(U_1 M 𝔫 c, W)) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left = 0 :=
      map_zero (evalAtComplexPoint _ hlands)
    have hunit : IsUnit (ofSection s (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left) :=
      Ne.isUnit (by rwa [hz] at hne)
    have hl := (landsIn_basicOpen hlands s).mpr hunit
    rw [hbot] at hl
    exact (Set.mem_empty_iff_false _).mp (hl (x := IsLocalRing.closedPoint ℂ) trivial)
  have h_ext := (muTorsClosure M 𝔫 c).isSeparatingFamily.pointFn_ext
    (isRegularOn_ofSection s) (isRegularOn_ofSection (0 : Γ(U_1 M 𝔫 c, W)))
    hagree Γ(U_1 M 𝔫 c, W) hW.fromSpec (landsIn_fromSpec hW (𝟙 _))
  rw [← Category.id_comp hW.fromSpec, ← Spec.map_id,
    ofSection_map_fromSpec, ofSection_map_fromSpec] at h_ext
  exact hs h_ext

lemma kGlobToEcyc_comp_qExp_Y_glob_φK
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    ((muTorsQExpData M c).qExp_U1.comp
      ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.comp (ψ_Y_to_Uab M c))).comp (φK_Y_glob M c) =
      constKGlobEcycHom M c := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  ext k
  have h1 : (muTorsQExpData M c).qExp_U1 ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom
      (ψ_Y_to_Uab M c (φK_Y_glob M c k))) =
      qExpGlobToEcyc M c (qExp_Uab_glob M c (ψ_Y_to_Uab M c (φK_Y_glob M c k))) :=
    RingHom.congr_fun (muTorsQExpData M c).qExp_U1_comp_u1ToUab _
  have h2 : qExp_Uab_glob M c (ψ_Y_to_Uab M c (φK_Y_glob M c k)) =
      qExp_Y_glob M c (φK_Y_glob M c k) := rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h1, h2, qExp_Y_glob_φK]
  change mapFracFormalQSeries M_lev (kGlobToEcyc M).injective
      (algebraMap (FormalQSeries F M_lev M.KGlob) _ (FormalQSeries.constHom k)) =
    constKGlobEcycHom M c k
  dsimp only [constKGlobEcycHom, constEcycHom]
  rw [RingHom.comp_apply, RingHom.comp_apply, mapFracFormalQSeries_algebraMap]
  congr 1
  ext ν
  change kGlobToEcyc M (if ν = PosSupport.zero _ then k else 0) =
    if ν = PosSupport.zero _ then kGlobToEcyc M k else 0
  split_ifs <;> simp

/-- `M.KGlob`-algebra structure on `E_cyc M` via `kGlobToEcyc M`. -/
@[instance_reducible]
def kGlobAlgebraEcyc (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    Algebra M.KGlob (E_cyc M) :=
  (kGlobToEcyc M).toAlgebra

lemma isCyclotomicExtension_kGlob_Ecyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    IsCyclotomicExtension {M_big M} M.KGlob (E_cyc M) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : NeZero (M_big M) := ⟨M_big_ne_zero M⟩
  let : NeZero ((M_big M : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (M_big_ne_zero M)⟩
  let : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) := CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  let : CharZero M.OGlob := ⟨fun a b hab ↦ by simpa using congrArg M.ιO hab⟩
  let : CharZero M.KGlob := IsFractionRing.charZero M.OGlob
  let : Algebra ℚ M.KGlob := RingHom.toAlgebra (Rat.castHom M.KGlob)
  let : IsScalarTower ℚ M.KGlob (E_cyc M) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      change (q : E_cyc M) = kGlobToEcyc M (q : M.KGlob)
      exact (map_ratCast (kGlobToEcyc M) q).symm
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rintro n hn _; rw [Set.mem_singleton_iff.mp hn]
    exact ⟨zetaBigEcyc M, isPrimitiveRoot_zetaBigEcyc M⟩
  · have hx := IsCyclotomicExtension.adjoin_roots (S := {M_big M}) (A := ℚ) (B := E_cyc M) x
    have hle : Algebra.adjoin ℚ {b : E_cyc M | ∃ n ∈ ({M_big M} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} ≤
        (Algebra.adjoin M.KGlob {b : E_cyc M | ∃ n ∈ ({M_big M} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}).restrictScalars ℚ :=
      Algebra.adjoin_le fun _ hb ↦ Algebra.subset_adjoin hb
    exact hle hx

lemma isGalois_E_cyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    IsGalois M.KGlob (E_cyc M) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  have : IsCyclotomicExtension {M_big M} M.KGlob (E_cyc M) := isCyclotomicExtension_kGlob_Ecyc M
  exact IsCyclotomicExtension.isGalois {M_big M} M.KGlob (E_cyc M)

lemma finiteDimensional_E_cyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    FiniteDimensional M.KGlob (E_cyc M) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  have : IsCyclotomicExtension {M_big M} M.KGlob (E_cyc M) := isCyclotomicExtension_kGlob_Ecyc M
  exact IsCyclotomicExtension.finiteDimensional {M_big M} M.KGlob (E_cyc M)

private lemma sigma_fixes_const_of_qExp_eq
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (y : (U_1 M 𝔫 c).functionField) (e : E_cyc M)
    (heq : letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
      qExp_U1 M c y = constEcycHom M c e)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
      E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
    σ e = e := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let d := muTorsQExpData M c
  let ch := d.ch
  let : Nonempty ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
  have hfrac : IsFractionRing Γ(U_1 M 𝔫 c, ch.W_U1) (U_1 M 𝔫 c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (U_1 M 𝔫 c) ch.W_U1 ch.hW_U1_aff
  obtain ⟨u_σ, hσ⟩ := sigma_qExp_U1 M c σ
  let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c u_σ).asIso.hom.left
  let α_inv : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c u_σ).asIso.inv.left
  have hα_inv_hom : α_inv ≫ α = 𝟙 (U_1 M 𝔫 c) := by
    change ((act_U1 M c u_σ).asIso.inv ≫ (act_U1 M c u_σ).asIso.hom).left = _
    rw [(act_U1 M c u_σ).asIso.inv_hom_id]; rfl
  let y' : (U_1 M 𝔫 c).functionField := dominantFunctionFieldMap α y
  have hy' : qExp_U1 M c y' = constEcycHom M c (σ e) := by
    have h1 := RingHom.congr_fun hσ y
    simp only [RingHom.comp_apply] at h1
    rw [← h1, heq]
    dsimp only [constEcycHom]
    rw [RingHom.comp_apply, RingHom.comp_apply, mapFracFormalQSeries_algebraMap]
    congr 1
    ext ν
    change σ (if ν = PosSupport.zero _ then e else 0) = if ν = PosSupport.zero _ then σ e else 0
    split_ifs <;> simp
  obtain ⟨s₁, s₂, hs₂, hy_eq⟩ := IsFractionRing.div_surjective (A := Γ(U_1 M 𝔫 c, ch.W_U1)) y
  obtain ⟨t₁, t₂, ht₂, hy'_eq⟩ := IsFractionRing.div_surjective (A := Γ(U_1 M 𝔫 c, ch.W_U1)) y'
  have hs₂_ne0 : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂
  have ht₂_ne0 : t₂ ≠ 0 := nonZeroDivisors.ne_zero ht₂
  have hBs₂ : ((U_1 M 𝔫 c).basicOpen s₂ : Set (U_1 M 𝔫 c)).Nonempty :=
    basicOpen_nonempty_of_ne_zero M c ch.hW_U1_aff hs₂_ne0
  have hBt₂ : ((U_1 M 𝔫 c).basicOpen t₂ : Set (U_1 M 𝔫 c)).Nonempty :=
    basicOpen_nonempty_of_ne_zero M c ch.hW_U1_aff ht₂_ne0
  have hW1 : (ch.W_U1 : Set (U_1 M 𝔫 c)).Nonempty :=
    ⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left (IsLocalRing.closedPoint ℂ),
      ch.hW_U1_pt trivial⟩
  have hW2 : ((α ⁻¹ᵁ ch.W_U1 : (U_1 M 𝔫 c).Opens) : Set (U_1 M 𝔫 c)).Nonempty := by
    obtain ⟨x, hx⟩ := hW1
    refine ⟨α_inv x, ?_⟩
    change α (α_inv x) ∈ ch.W_U1
    rw [← Scheme.Hom.comp_apply, hα_inv_hom]
    exact hx
  have hBs2' : ((α ⁻¹ᵁ (U_1 M 𝔫 c).basicOpen s₂ : (U_1 M 𝔫 c).Opens) : Set (U_1 M 𝔫 c)).Nonempty := by
    obtain ⟨x, hx⟩ := hBs₂
    refine ⟨α_inv x, ?_⟩
    change α (α_inv x) ∈ (U_1 M 𝔫 c).basicOpen s₂
    rw [← Scheme.Hom.comp_apply, hα_inv_hom]
    exact hx
  let W'' : (U_1 M 𝔫 c).Opens :=
    ch.W_U1 ⊓ (α ⁻¹ᵁ ch.W_U1) ⊓ (U_1 M 𝔫 c).basicOpen t₂ ⊓ (α ⁻¹ᵁ (U_1 M 𝔫 c).basicOpen s₂)
  have hW'' : (W'' : Set (U_1 M 𝔫 c)).Nonempty := by
    have : Nonempty ch.W_U1 := ⟨⟨_, hW1.some_mem⟩⟩
    have : Nonempty (α ⁻¹ᵁ ch.W_U1 : (U_1 M 𝔫 c).Opens) := ⟨⟨_, hW2.some_mem⟩⟩
    have : Nonempty ((U_1 M 𝔫 c).basicOpen t₂) := ⟨⟨_, hBt₂.some_mem⟩⟩
    have : Nonempty (α ⁻¹ᵁ (U_1 M 𝔫 c).basicOpen s₂ : (U_1 M 𝔫 c).Opens) := ⟨⟨_, hBs2'.some_mem⟩⟩
    exact ⟨genericPoint (U_1 M 𝔫 c),
      ⟨⟨⟨TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ch.W_U1,
         TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (α ⁻¹ᵁ ch.W_U1)⟩,
         TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ((U_1 M 𝔫 c).basicOpen t₂)⟩,
         TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (α ⁻¹ᵁ (U_1 M 𝔫 c).basicOpen s₂)⟩⟩
  obtain ⟨τ, hτ⟩ := exists_tau_landsIn_of_nonempty M c W'' hW''
  have hτ_W : LandsIn ((muTorsClosure M 𝔫 c).point τ).left ch.W_U1 :=
    hτ.mono (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hτ_αW : LandsIn ((muTorsClosure M 𝔫 c).point τ).left (α ⁻¹ᵁ ch.W_U1) :=
    hτ.mono (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hτ_Bt₂ : LandsIn ((muTorsClosure M 𝔫 c).point τ).left ((U_1 M 𝔫 c).basicOpen t₂) :=
    hτ.mono (inf_le_left.trans inf_le_right)
  have hτ_αBs₂ : LandsIn ((muTorsClosure M 𝔫 c).point τ).left (α ⁻¹ᵁ (U_1 M 𝔫 c).basicOpen s₂) :=
    hτ.mono inf_le_right
  let τ' : HilbertHalfSpace F := (gamma0MuTorsAct M c u_σ).1⁻¹ • τ
  have hpt_α : ((muTorsClosure M 𝔫 c).point τ).left ≫ α =
      ((muTorsClosure M 𝔫 c).point τ').left :=
    congrArg CommaMorphism.left (muTorsActScheme_comp_point M c u_σ τ)
  have hτ'_W : LandsIn ((muTorsClosure M 𝔫 c).point τ').left ch.W_U1 :=
    hpt_α ▸ fun z hz ↦ by
      change (((muTorsClosure M 𝔫 c).point τ).left ≫ α) z ∈ ch.W_U1
      rw [Scheme.Hom.comp_apply]
      exact hτ_αW hz
  have hτ'_Bs₂ : LandsIn ((muTorsClosure M 𝔫 c).point τ').left ((U_1 M 𝔫 c).basicOpen s₂) :=
    hpt_α ▸ fun z hz ↦ by
      change (((muTorsClosure M 𝔫 c).point τ).left ≫ α) z ∈ (U_1 M 𝔫 c).basicOpen s₂
      rw [Scheme.Hom.comp_apply]
      exact hτ_αBs₂ hz
  have hs₂_ne : ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left ≠ 0 :=
    ((landsIn_basicOpen hτ'_W s₂).mp hτ'_Bs₂).ne_zero
  have ht₂_ne : ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left ≠ 0 :=
    ((landsIn_basicOpen hτ_W t₂).mp hτ_Bt₂).ne_zero
  have hev_y : ofSection s₁ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left =
      eCycToComplex M e * ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left :=
    qExp_U1_eq_const_eval M c s₁ s₂ hs₂_ne0 e ((congrArg d.qExp_U1 hy_eq).trans heq) τ' hτ'_W
  have hev_y' : ofSection t₁ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
      eCycToComplex M (σ e) * ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left :=
    qExp_U1_eq_const_eval M c t₁ t₂ ht₂_ne0 (σ e) ((congrArg d.qExp_U1 hy'_eq).trans hy') τ hτ_W
  have hW''_le_W : W'' ≤ ch.W_U1 := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hW''_le_αW : W'' ≤ α ⁻¹ᵁ ch.W_U1 := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hx_pt : ((muTorsClosure M 𝔫 c).point τ).left (IsLocalRing.closedPoint ℂ) ∈ W'' :=
    hτ trivial
  obtain ⟨_, ⟨V₀, hV₀_mem, rfl⟩, hxV₀, hV₀_le⟩ :=
    (Scheme.isBasis_affineOpens (U_1 M 𝔫 c)).exists_subset_of_mem_open hx_pt W''.isOpen
  have hV₀_aff : IsAffineOpen V₀ := hV₀_mem
  have hV₀_le' : V₀ ≤ W'' := hV₀_le
  let : Nonempty V₀ := ⟨⟨_, hxV₀⟩⟩
  have hfracV₀ : IsFractionRing Γ(U_1 M 𝔫 c, V₀) (U_1 M 𝔫 c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (U_1 M 𝔫 c) V₀ hV₀_aff
  have hrel_germ : (U_1 M 𝔫 c).germToFunctionField V₀
        ((α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₁ *
          (U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₂) =
      (U_1 M 𝔫 c).germToFunctionField V₀
        ((U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₁ *
          (α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₂) := by
    have hg_res (u : Γ(U_1 M 𝔫 c, ch.W_U1)) :
        (U_1 M 𝔫 c).germToFunctionField V₀
          ((U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op u) =
        (U_1 M 𝔫 c).germToFunctionField ch.W_U1 u :=
      ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE (hV₀_le'.trans hW''_le_W))
        (genericPoint (U_1 M 𝔫 c)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀)) u
    have hg_app (u : Γ(U_1 M 𝔫 c, ch.W_U1)) :
        (U_1 M 𝔫 c).germToFunctionField V₀ ((α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) u) =
        dominantFunctionFieldMap α ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 u) := by
      have hg := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap α ch.W_U1) u
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hg
      have hr : (U_1 M 𝔫 c).germToFunctionField (α ⁻¹ᵁ ch.W_U1) (α.app ch.W_U1 u) =
          (U_1 M 𝔫 c).germToFunctionField V₀ ((α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) u) :=
        (ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE (hV₀_le'.trans hW''_le_αW))
          (genericPoint (U_1 M 𝔫 c)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀))
          (α.app ch.W_U1 u)).symm
      exact hr.symm.trans hg.symm
    rw [map_mul, map_mul, hg_res, hg_res, hg_app, hg_app]
    have hdiv : dominantFunctionFieldMap α ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 s₁) /
          dominantFunctionFieldMap α ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 s₂) =
        (U_1 M 𝔫 c).germToFunctionField ch.W_U1 t₁ /
          (U_1 M 𝔫 c).germToFunctionField ch.W_U1 t₂ := by
      change dominantFunctionFieldMap α (algebraMap _ _ s₁) /
          dominantFunctionFieldMap α (algebraMap _ _ s₂) =
        algebraMap _ _ t₁ / algebraMap _ _ t₂
      rw [← map_div₀, hy_eq, hy'_eq]
    have hds₂ : dominantFunctionFieldMap α ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 s₂) ≠ 0 := by
      intro h0
      apply hs₂_ne0
      have hz := (dominantFunctionFieldMap α).hom.injective (h0.trans (map_zero _).symm)
      exact IsFractionRing.injective Γ(U_1 M 𝔫 c, ch.W_U1) _ (hz.trans (map_zero _).symm)
    have hdt₂ : (U_1 M 𝔫 c).germToFunctionField ch.W_U1 t₂ ≠ 0 := fun h0 ↦
      ht₂_ne0 (IsFractionRing.injective Γ(U_1 M 𝔫 c, ch.W_U1) _ (h0.trans (map_zero _).symm))
    rw [div_eq_div_iff hds₂ hdt₂] at hdiv
    exact hdiv
  have hrel_V₀ :
      (α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₁ *
        (U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₂ =
      (U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₁ *
        (α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₂ :=
    IsFractionRing.injective Γ(U_1 M 𝔫 c, V₀) (U_1 M 𝔫 c).functionField hrel_germ
  have hV₀_pt : LandsIn ((muTorsClosure M 𝔫 c).point τ).left V₀ := fun z _ ↦ by
    change ((muTorsClosure M 𝔫 c).point τ).left z ∈ V₀
    rw [show (((muTorsClosure M 𝔫 c).point τ).left z) =
        ((muTorsClosure M 𝔫 c).point τ).left (IsLocalRing.closedPoint ℂ) from
      congrArg _ (@Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _)]
    exact hxV₀
  have hev_rel := congrArg (evalAtComplexPoint ((muTorsClosure M 𝔫 c).point τ).left hV₀_pt) hrel_V₀
  rw [map_mul, map_mul] at hev_rel
  change ofSection ((α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₁) (.of ℂ) _ *
      ofSection ((U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₂) (.of ℂ) _ =
    ofSection ((U_1 M 𝔫 c).presheaf.map (homOfLE (hV₀_le'.trans hW''_le_W)).op t₁) (.of ℂ) _ *
      ofSection ((α.appLE ch.W_U1 V₀ (hV₀_le'.trans hW''_le_αW)) s₂) (.of ℂ) _ at hev_rel
  rw [ofSection_appLE α (hV₀_le'.trans hW''_le_αW) s₁ hV₀_pt,
    ofSection_appLE α (hV₀_le'.trans hW''_le_αW) s₂ hV₀_pt,
    ofSection_map t₁ (homOfLE (hV₀_le'.trans hW''_le_W)).op hV₀_pt,
    ofSection_map t₂ (homOfLE (hV₀_le'.trans hW''_le_W)).op hV₀_pt,
    hpt_α, hev_y, hev_y'] at hev_rel
  have hec : eCycToComplex M e = eCycToComplex M (σ e) :=
    mul_right_cancel₀ (mul_ne_zero hs₂_ne ht₂_ne) <| by
      calc eCycToComplex M e * (ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left *
              ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left)
        _ = (eCycToComplex M e * ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left) *
              ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by ring
        _ = (eCycToComplex M (σ e) * ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left) *
              ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left := hev_rel
        _ = eCycToComplex M (σ e) * (ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ').left *
              ofSection t₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left) := by ring
  exact (eCycToComplex M).injective hec.symm

/-- Intersection of `qExp_U1(K(U_1 c))` and `constEcycHom(E_cyc M)` equals `M.KGlob`. -/
theorem qExp_U1_fieldRange_inter_const_Ecyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    ∀ {y : (U_1 M 𝔫 c).functionField} {e : E_cyc M},
      (muTorsQExpData M c).qExp_U1 y = constEcycHom M c e → e ∈ Set.range (kGlobToEcyc M) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  have : IsGalois M.KGlob (E_cyc M) := isGalois_E_cyc M
  have : FiniteDimensional M.KGlob (E_cyc M) := finiteDimensional_E_cyc M
  intro y e heq
  have hfix : e ∈ IntermediateField.fixedField
      ((⊥ : IntermediateField M.KGlob (E_cyc M)).fixingSubgroup) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact sigma_fixes_const_of_qExp_eq M c y e heq (σ : E_cyc M ≃ₐ[M.KGlob] E_cyc M)
  rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField M.KGlob (E_cyc M))] at hfix
  rwa [IntermediateField.mem_bot] at hfix

end DisjointCompositumField

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
