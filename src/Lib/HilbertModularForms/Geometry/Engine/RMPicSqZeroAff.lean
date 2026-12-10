module

public import Lib.HilbertModularForms.Geometry.Engine.RMPicSqZeroCtx
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Affine-Open Invariance for Square-Zero Picard Translation

Extracts `picSqZero_aff_eq` from `pic_pull_translation_eq_of_pull_sqZero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

lemma picSqZero_aff_eq
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    {π_B : B →ₐ[k] k} {φ : B →ₐ[k] B'} {hφ_surj : Function.Surjective φ}
    {a : B} {hker : RingHom.ker φ.toRingHom = Ideal.span {a}}
    {ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0}
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    {y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B}
    {hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0}
    {L : Pic A_B.left}
    (SD : PicSqZeroData π_B φ hφ_surj hker ha_soc y₀ hy₀_k L)
    (x y : A_B.left)
    (W : A_B.left.Opens) (hW : IsAffineOpen W) (hW_le : W ≤ SD.V x ⊓ SD.V y) :
    (picSqZeroMRef SD).transition x y Γ(A_B.left, W) (hW.fromSpec ≫ (translation y₀).left) =
      (picSqZeroMRef SD).transition x y Γ(A_B.left, W) hW.fromSpec := by
  let M_ref := picSqZeroMRef SD
  let D := Γ(A_B.left, W)
  let t₀ := hW.fromSpec
  have ht₀ : LandsIn t₀ (SD.V x ⊓ SD.V y) := (landsIn_fromSpec hW (𝟙 _)).mono hW_le
  have ht₀x : LandsIn t₀ (SD.V x) := ht₀.mono inf_le_left
  have ht₀y : LandsIn t₀ (SD.V y) := ht₀.mono inf_le_right
  let r_D := Spec.preimage (t₀ ≫ A_B.hom)
  let I_D := Ideal.map r_D.hom (RingHom.ker φ.toRingHom)
  let q_D : D →+* D ⧸ I_D := Ideal.Quotient.mk I_D
  have h_u_eval (z : A_B.left) (hz : LandsIn t₀ (SD.V z)) :
      q_D (PointFn.ofSection (SD.u_fun z) D t₀) =
        SD.u (SD.cov_i z) (.of (D ⧸ I_D)) (sqZeroPullbackLift φ.toRingHom hφ_surj t₀) := by
    let α_z : Γ(A_B.left, SD.V z) ⟶ D := PointFn.evalSection t₀ hz
    have hα_z : t₀ = Spec.map α_z ≫ (SD.hV_aff z).fromSpec :=
      (PointFn.map_evalSection_fromSpec (SD.hV_aff z) hz).symm
    have h_aux : ∀ (s : Spec D ⟶ A_B.left), s = Spec.map α_z ≫ (SD.hV_aff z).fromSpec →
        Ideal.Quotient.mk (Ideal.map (Spec.preimage (s ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom))
          (PointFn.ofSection (SD.u_fun z) D t₀) =
          SD.u (SD.cov_i z) _ (sqZeroPullbackLift φ.toRingHom hφ_surj s) := by
      rintro _ rfl
      let I_z := Ideal.map (Spec.preimage ((SD.hV_aff z).fromSpec ≫ A_B.hom)).hom
        (RingHom.ker φ.toRingHom)
      let I_D' := Ideal.map (Spec.preimage ((Spec.map α_z ≫ (SD.hV_aff z).fromSpec) ≫ A_B.hom)).hom
        (RingHom.ker φ.toRingHom)
      have h_le : I_z ≤ I_D'.comap α_z.hom := by
        intro v hv
        have hr : (Spec.preimage ((Spec.map α_z ≫ (SD.hV_aff z).fromSpec) ≫ A_B.hom)).hom =
            α_z.hom.comp (Spec.preimage ((SD.hV_aff z).fromSpec ≫ A_B.hom)).hom := by
          rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
        rw [Ideal.mem_comap]
        change α_z.hom v ∈ Ideal.map
          (Spec.preimage ((Spec.map α_z ≫ (SD.hV_aff z).fromSpec) ≫ A_B.hom)).hom
          (RingHom.ker φ.toRingHom)
        rw [hr, ← Ideal.map_map]
        exact Ideal.mem_map_of_mem α_z.hom hv
      let α_z' := CommRingCat.ofHom (Ideal.quotientMap I_D' α_z.hom h_le)
      have h_lift := sqZeroPullbackLift_comp φ.toRingHom hφ_surj α_z (SD.hV_aff z).fromSpec
      let ιφ := pullback.fst A_B.hom (specMap φ.toRingHom)
      have ht_in_z : LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj (SD.hV_aff z).fromSpec)
          ((SD.M.pull ιφ).opens (SD.cov_i z)) := by
        change LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj (SD.hV_aff z).fromSpec ≫ ιφ)
          (SD.M.opens (SD.cov_i z))
        rw [sqZeroPullbackLift_fst]
        exact ((landsIn_fromSpec (SD.hV_aff z) (𝟙 _)).mono (SD.hV_le z)).comp _
      have h_reg := SD.hu.1.1 (SD.cov_i z) α_z'
        (sqZeroPullbackLift φ.toRingHom hφ_surj (SD.hV_aff z).fromSpec) ht_in_z
      rw [h_lift] at h_reg
      rw [PointFn.ofSection_eq hz]
      change (Ideal.quotientMap I_D' α_z.hom h_le) (Ideal.Quotient.mk I_z (SD.u_fun z)) = _
      rw [SD.hu_eq z]
      exact h_reg.symm
    exact h_aux t₀ hα_z
  have h_trans_mod : q_D (M_ref.transition x y D t₀) = 1 := by
    let ιφ := pullback.fst A_B.hom (specMap φ.toRingHom)
    have h_tr_reg : (SD.M.transition (SD.cov_i x) (SD.cov_i y)).IsRegularOn
        (SD.M.opens (SD.cov_i x) ⊓ SD.M.opens (SD.cov_i y)) :=
      SD.M.regular (SD.cov_i x) (SD.cov_i y)
    have ht₀_M : LandsIn t₀ (SD.M.opens (SD.cov_i x) ⊓ SD.M.opens (SD.cov_i y)) :=
      ht₀.mono (inf_le_inf (SD.hV_le x) (SD.hV_le y))
    have h_M_q : q_D (SD.M.transition (SD.cov_i x) (SD.cov_i y) D t₀) =
        (SD.M.pull ιφ).transition (SD.cov_i x) (SD.cov_i y) (.of (D ⧸ I_D))
          (sqZeroPullbackLift φ.toRingHom hφ_surj t₀) := by
      change q_D (SD.M.transition (SD.cov_i x) (SD.cov_i y) D t₀) =
        SD.M.transition (SD.cov_i x) (SD.cov_i y) (.of (D ⧸ I_D))
          (sqZeroPullbackLift φ.toRingHom hφ_surj t₀ ≫ ιφ)
      rw [sqZeroPullbackLift_fst]
      exact (h_tr_reg (CommRingCat.ofHom q_D) t₀ ht₀_M).symm
    have h_u_rel := SD.hu.1.2 (SD.cov_i x) (SD.cov_i y) (.of (D ⧸ I_D))
      (sqZeroPullbackLift φ.toRingHom hφ_surj t₀)
      (by change LandsIn (_ ≫ ιφ) _; rw [sqZeroPullbackLift_fst]; exact (ht₀x.mono (SD.hV_le x)).comp _)
      (by change LandsIn (_ ≫ ιφ) _; rw [sqZeroPullbackLift_fst]; exact (ht₀y.mono (SD.hV_le y)).comp _)
    have h_inv_q : q_D (PointFn.ofSection (SD.inv_u x) D t₀) *
        q_D (PointFn.ofSection (SD.u_fun x) D t₀) = 1 := by
      rw [← map_mul, PointFn.ofSection_eq ht₀x, PointFn.ofSection_eq ht₀x, ← map_mul,
        SD.h_inv_mul x, map_one, map_one]
    change q_D ((PointFn.ofSection (SD.inv_u x) D t₀ *
        SD.M.transition (SD.cov_i x) (SD.cov_i y) D t₀) *
      PointFn.ofSection (SD.u_fun y) D t₀) = 1
    rw [map_mul, map_mul, h_M_q, h_u_eval y ht₀y, mul_assoc]
    rw [show (SD.M.pull ιφ).transition (SD.cov_i x) (SD.cov_i y) (CommRingCat.of (D ⧸ I_D))
          (sqZeroPullbackLift φ.toRingHom hφ_surj t₀) *
          SD.u (SD.cov_i y) (CommRingCat.of (D ⧸ I_D)) (sqZeroPullbackLift φ.toRingHom hφ_surj t₀) =
        SD.u (SD.cov_i x) (CommRingCat.of (D ⧸ I_D)) (sqZeroPullbackLift φ.toRingHom hφ_surj t₀) by
      exact h_u_rel.symm]
    rw [← h_u_eval x ht₀x, h_inv_q]
  have h_diff_I : M_ref.transition x y D t₀ - 1 ∈ I_D := Ideal.Quotient.eq.mp (by simpa using h_trans_mod)
  have hI_span : I_D = Ideal.span {r_D.hom a} := by
    dsimp [I_D]
    change Ideal.map r_D.hom (RingHom.ker φ.toRingHom) = Ideal.span {r_D.hom a}
    rw [hker, Ideal.map_span, Set.image_singleton]
  rw [hI_span, Ideal.mem_span_singleton] at h_diff_I
  obtain ⟨d, hd⟩ := h_diff_I
  have h_s_eq : M_ref.transition x y D t₀ = 1 + r_D.hom a * d := eq_add_of_sub_eq' hd
  have ht₀_tr : LandsIn (t₀ ≫ (translation y₀).left) W := by
    change LandsIn t₀ ((translation y₀).left ⁻¹ᵁ W)
    rw [SD.h_pre_open W]
    exact landsIn_fromSpec hW (𝟙 _)
  obtain ⟨τ_W, hτ_W⟩ := landsIn_opensRange.mp
    (show LandsIn (t₀ ≫ (translation y₀).left) hW.fromSpec.opensRange by
      rw [hW.opensRange_fromSpec]; exact ht₀_tr)
  have hτ_B : r_D ≫ τ_W = r_D := by
    apply Spec.map_inj.mp
    have hrD_eq : Spec.map r_D = t₀ ≫ A_B.hom := Spec.map_preimage (t₀ ≫ A_B.hom)
    rw [Spec.map_comp, hrD_eq, ← Category.assoc, hτ_W, Category.assoc, (translation y₀).w]
  let M_D := Ideal.map r_D.hom (IsLocalRing.maximalIdeal B)
  have hτ_mod : ∀ u : D, τ_W.hom u - u ∈ M_D := by
    intro u
    let q_k : D →+* D ⧸ M_D := Ideal.Quotient.mk M_D
    have h_mk := SD.h_mod_k (Spec.map (CommRingCat.ofHom q_k) ≫ t₀) fun m hm ↦ by
      rw [Category.assoc, Spec.preimage_comp]
      have h1 : (Spec.preimage (Spec.map (CommRingCat.ofHom q_k))).hom
          ((Spec.preimage (t₀ ≫ A_B.hom)).hom m) = q_k (r_D.hom m) := by
        rw [Spec.preimage_map]; rfl
      change (Spec.preimage (Spec.map (CommRingCat.ofHom q_k))).hom (r_D.hom m) = 0
      rw [h1]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem r_D.hom hm)
    rw [Category.assoc (Spec.map (CommRingCat.ofHom q_k)), ← hτ_W, ← Category.assoc,
      ← Spec.map_comp] at h_mk
    have h_eq_hom : τ_W ≫ CommRingCat.ofHom q_k = CommRingCat.ofHom q_k :=
      Spec.map_inj.mp ((cancel_mono t₀).mp h_mk)
    exact Ideal.Quotient.eq.mp (ConcreteCategory.congr_hom h_eq_hom u)
  have h_fix : τ_W.hom (M_ref.transition x y D t₀) = M_ref.transition x y D t₀ := by
    rw [h_s_eq, map_add, map_one, map_mul, show τ_W.hom (r_D.hom a) = r_D.hom a from
      ConcreteCategory.congr_hom hτ_B a]
    have hkill : r_D.hom a * (τ_W.hom d - d) = 0 := by
      have ha_mem : r_D.hom a ∈ I_D := hI_span ▸ Ideal.subset_span rfl
      have hd_mem : τ_W.hom d - d ∈ M_D := hτ_mod d
      have h_soc_I : ∀ x ∈ IsLocalRing.maximalIdeal B, ∀ y ∈ RingHom.ker φ.toRingHom, x * y = 0 := by
        intro x hx y hy
        rw [hker, Ideal.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        rw [← mul_assoc, ha_soc x hx, zero_mul]
      exact mul_comm (τ_W.hom d - d) (r_D.hom a) ▸
        ideal_map_mul_eq_zero_of_mul_eq_zero r_D.hom h_soc_I _ hd_mem _ ha_mem
    linear_combination hkill
  rw [← hτ_W, M_ref.regular x y τ_W t₀ ht₀, h_fix]

end Lib.HilbertModularForms.Geometry.Engine
