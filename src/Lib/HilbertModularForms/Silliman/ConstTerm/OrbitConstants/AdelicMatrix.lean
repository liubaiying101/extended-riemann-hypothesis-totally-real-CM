module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApproxSL2
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DetCongruence
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Etale.IndEtale

/-!
# `σ`-Torsion Matrix Extraction and `SL₂(F)` Strong Approximation (`Constants/AdelicMatrix`)

1. `exists_sigma_matrix`: extracts `M_mat, M_inv : Matrix (Fin 2) (Fin 2) (𝓞 F)` representing
   `hbc.pullSection` on `A₁[N_big]` in `{![1, 0], ![0, π₀]}` with `M_inv.det * M_mat.det ≡ 1 mod N_big`.
2. `exists_sl2_sigma_approx`: applies `DetCongruence.det_sub_one_mem_two_mul_lcm`,
   `AdelicLift.exists_adelic_sl2_lift`, and `exists_sl2_approx_principalLevel_public` to produce
   `δ₁ ∈ SL₂(F)` whose conjugate `H₁` matches `M_mat mod (2 * orbitMLcm M)` and
   `diag(d_inv, 1) * M_mat mod 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AdelicMatrix

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Extracts `M_mat, M_inv : Matrix (Fin 2) (Fin 2) (𝓞 F)` representing `hbc.pullSection` on
`A₁[N_big]` in the aligned basis `{![1, 0], ![0, π₀]}` with `M_inv.det * M_mat.det ≡ 1 mod N_big`. -/
theorem exists_sigma_matrix (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hx : specMap σ.toRingHom ≫ (M.X c).ηU τ = (M.X c).ηU τ)
    {N_big : ℕ} (hN_big : N_big ≠ 0)
    {π₀ : F} (hπ₀_mem : π₀ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (hπ₀_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1) :
    ∃ M_mat M_inv : Matrix (Fin 2) (Fin 2) (𝓞 F),
      ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![(N_big : F)⁻¹, 0])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 0 0 : F) / (N_big : F), (M_mat 0 1 : F) * π₀ / (N_big : F)]) ∧
       (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![0, (N_big : F)⁻¹ * π₀])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 1 0 : F) / (N_big : F), (M_mat 1 1 : F) * π₀ / (N_big : F)])) ∧
      M_inv.det * M_mat.det - 1 ∈ Ideal.span {(N_big : 𝓞 F)} := by
  let X := M.X c
  have hNF : (N_big : F) ≠ 0 := Nat.cast_ne_zero.mpr hN_big
  let N_u : Fˣ := Units.mk0 (N_big : F) hNF
  let tN : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F N_u
  have htN : toFractionalIdeal tN = FractionalIdeal.mk0 F (natIdeal F hN_big) :=
    toFractionalIdeal_natUnit hN_big
  have hextract_pt (pt : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ)) (hpt : N_big • pt = 0) :
      ∃ a₀ b₀ : 𝓞 F, pt = (X.u τ).expMap (rmPeriodMap τ
        ![(a₀ : F) / (N_big : F), (b₀ : F) * π₀ / (N_big : F)]) := by
    obtain ⟨z, hz⟩ := (X.u τ).surjective pt
    have hz_lat : N_big • z ∈ rmLattice (P.t c) τ := by
      rw [← X.u_lattice τ, (X.u τ).eq_zero_iff, map_nsmul, hz]; exact hpt
    obtain ⟨v, hv_lat, hv_eq⟩ := hz_lat
    obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv_lat
    obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hv0
    have hv1' : v 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by simpa [periodIdeal] using hv1
    have hxb_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1) ∈
        integralAdeles (𝓞 F) F :=
      (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
        ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hv1')
    obtain ⟨b₀, hb₀⟩ := exists_int_approx_completedIdeal hN_big ⟨_, hxb_int⟩
    refine ⟨a₀, b₀, ?_⟩
    rw [← hz]
    suffices hdiff : z - rmPeriodMap τ ![(a₀ : F) / (N_big : F), (b₀ : F) * π₀ / (N_big : F)] ∈
        (X.u τ).lattice by
      exact sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff]; exact hdiff)
    have hz_eq : z = rmPeriodMap τ ![(a₀ : F) / (N_big : F), v 1 / (N_big : F)] := by
      have h1 : (N_big : ℂ) • z = (N_big : ℂ) • rmPeriodMap τ ![(a₀ : F) / (N_big : F), v 1 / (N_big : F)] := by
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← hv_eq, ← map_nsmul]
        congr 1; ext i; fin_cases i <;>
          simp [ha₀, nsmul_eq_mul, mul_div_cancel₀ _ hNF]
      exact smul_right_injective (RMComplexSpace F) (Nat.cast_ne_zero.mpr hN_big : (N_big : ℂ) ≠ 0) h1
    rw [hz_eq, ← map_sub, X.u_lattice τ]
    refine ⟨![0, (v 1 - (b₀ : F) * π₀) / (N_big : F)], mem_polarizationLattice.mpr ⟨by simp, ?_⟩, ?_⟩
    · suffices hmem : (v 1 - (b₀ : F) * π₀) / (N_big : F) ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by
        simpa [periodIdeal] using hmem
      rw [← algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal,
        mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)]
      have hcomp : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ * ⟨_, hπ₀_int⟩ - ⟨_, hxb_int⟩ ∈
          completedIdeal F (natIdeal F hN_big).1 := by
        have hadd := Ideal.add_mem _ (Ideal.mul_mem_left _ (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀) hπ₀_cong) hb₀
        simpa [mul_sub, mul_one] using hadd
      have hfa := (mem_finiteAdelicIdeal_iff tN htN).mp
        ((coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN_big) _).mpr hcomp)
      have hneg := neg_mem hfa
      convert hneg using 1
      have htN_inv : ((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (N_big : F)⁻¹ := by
        simp [tN, N_u, ← map_inv, unitEmbedding_apply]
      change _ = -((((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b₀ *
          ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀) -
         (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1))))
      rw [htN_inv, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], div_eq_mul_inv,
        map_mul, map_sub, map_mul]
      ring
    · congr 1; ext i; fin_cases i <;> simp [sub_div]
  have hx_inv : specMap σ.symm.toRingHom ≫ X.ηU τ = X.ηU τ := by
    have h1 := congrArg (fun f ↦ specMap σ.symm.toRingHom ≫ f) hx
    rw [← Category.assoc, show specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 _ by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      convert Spec.map_id (CommRingCat.of ℂ)
      apply CommRingCat.hom_ext; ext z; exact σ.symm_apply_apply z, Category.id_comp] at h1
    exact h1.symm
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hx
  let hbc_inv := rmConcreteFamily_fiberMap_isGroupBaseChange X hx_inv
  let e₁ := (X.u τ).expMap (rmPeriodMap τ ![(N_big : F)⁻¹, 0])
  let e₂ := (X.u τ).expMap (rmPeriodMap τ ![0, (N_big : F)⁻¹ * π₀])
  have he₁_tor : N_big • e₁ = 0 := by
    rw [← map_nsmul, ← map_nsmul, ← (X.u τ).eq_zero_iff, X.u_lattice τ]
    refine ⟨![1, 0], mem_polarizationLattice.mpr ⟨FractionalIdeal.one_mem_one _, Submodule.zero_mem _⟩, ?_⟩
    congr 1; ext i; fin_cases i <;> simp [nsmul_eq_mul, mul_inv_cancel₀ hNF]
  have he₂_tor : N_big • e₂ = 0 := by
    rw [← map_nsmul, ← map_nsmul, ← (X.u τ).eq_zero_iff, X.u_lattice τ]
    refine ⟨![0, π₀], mem_polarizationLattice.mpr ⟨by simp, by simpa [periodIdeal] using hπ₀_mem⟩, ?_⟩
    congr 1; ext i; fin_cases i <;> simp [nsmul_eq_mul, mul_inv_cancel_left₀ hNF]
  obtain ⟨m00, m01, hm0⟩ := hextract_pt (hbc.pullSection e₁) (by rw [← map_nsmul, he₁_tor, map_zero])
  obtain ⟨m10, m11, hm1⟩ := hextract_pt (hbc.pullSection e₂) (by rw [← map_nsmul, he₂_tor, map_zero])
  obtain ⟨i00, i01, hi0⟩ := hextract_pt (hbc_inv.pullSection e₁) (by rw [← map_nsmul, he₁_tor, map_zero])
  obtain ⟨i10, i11, hi1⟩ := hextract_pt (hbc_inv.pullSection e₂) (by rw [← map_nsmul, he₂_tor, map_zero])
  let M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![m00, m01; m10, m11]
  let M_inv : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![i00, i01; i10, i11]
  have hlin (a b : 𝓞 F) :
      (X.u τ).expMap (rmPeriodMap τ ![(a : F) / (N_big : F), (b : F) * π₀ / (N_big : F)]) =
        a • e₁ + b • e₂ := by
    rw [← X.u_smul τ a, ← X.u_smul τ b, ← map_add]
    congr 1; ext w; simp [rmPeriodMap, rmIntAction, div_eq_mul_inv]; ring
  have hinv_comp (pt : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ)) :
      hbc_inv.pullSection (hbc.pullSection pt) = pt := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv.injective
    apply OverMorphism.ext
    have hcomp_fam (σ' : ℂ ≃+* ℂ) (hx' : specMap σ'.toRingHom ≫ X.ηU τ = X.ηU τ)
        (q : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ)) :
        ((rmConcreteFamily_fiberMap_isGroupBaseChange X hx').pullSection q).left ≫
          (X.toFamily (X.ηU τ)).left =
          specMap σ'.toRingHom ≫ q.left ≫ (X.toFamily (X.ηU τ)).left := by
      have hfm : (X.fiberMap hx').left ≫ (X.toFamily (X.ηU τ)).left = (X.toFamily (X.ηU τ)).left :=
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).isPullback.lift_fst _ _ _
      conv_lhs => rw [← hfm]
      rw [← Category.assoc, (rmConcreteFamily_fiberMap_isGroupBaseChange X hx').pullSection_comp q,
        Category.assoc]
    change (hbc_inv.pullSection (hbc.pullSection pt)).left ≫ (X.toFamily (X.ηU τ)).left =
      pt.left ≫ (X.toFamily (X.ηU τ)).left
    rw [hcomp_fam σ.symm hx_inv, hcomp_fam σ hx, ← Category.assoc,
      show specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 _ by
        rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        convert Spec.map_id (CommRingCat.of ℂ)
        apply CommRingCat.hom_ext; ext z; exact σ.symm_apply_apply z, Category.id_comp]
  have hzero_coords {a b : 𝓞 F} (h : a • e₁ + b • e₂ = 0) :
      a ∈ Ideal.span {(N_big : 𝓞 F)} ∧ b ∈ Ideal.span {(N_big : 𝓞 F)} := by
    rw [← hlin a b, ← (X.u τ).eq_zero_iff, X.u_lattice τ] at h
    obtain ⟨v, hv_lat, hv_eq⟩ := h
    have hv_val : v = ![(a : F) / (N_big : F), (b : F) * π₀ / (N_big : F)] :=
      rmPeriodMap_injective τ hv_eq
    rw [hv_val] at hv_lat
    obtain ⟨ha1, hb1⟩ := mem_polarizationLattice.mp hv_lat
    constructor
    · obtain ⟨q, hq⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha1
      simp only [Matrix.cons_val_zero] at hq
      rw [Ideal.mem_span_singleton]
      refine ⟨q, IsFractionRing.injective (𝓞 F) F ?_⟩
      rw [map_mul, map_natCast, hq, mul_div_cancel₀ _ hNF]
    · have hb_per : (b : F) * π₀ / (N_big : F) ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [periodIdeal] using hb1
      have hprod_mem : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b * ⟨_, hπ₀_int⟩ ∈
          completedIdeal F (natIdeal F hN_big).1 := by
        rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN_big),
          mem_finiteAdelicIdeal_iff tN htN]
        have hfa := (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
          ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hb_per)
        convert hfa using 1
        have htN_inv : ((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (N_big : F)⁻¹ := by
          simp [tN, N_u, ← map_inv, unitEmbedding_apply]
        change (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b *
            ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀))) = _
        rw [htN_inv, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], div_eq_mul_inv,
          map_mul, map_mul]; ring
      have hb_comp := Ideal.sub_mem _ hprod_mem
        (Ideal.mul_mem_left _ (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b) hπ₀_cong)
      have hb_in : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b ∈ completedIdeal F (natIdeal F hN_big).1 := by
        simpa [mul_sub, mul_one] using hb_comp
      exact (algebraMap_mem_completedIdeal_iff (K := F) (natIdeal_ne_bot hN_big)).mp hb_in
  have hprod0 : ((M_mat * M_inv) 0 0 - 1) • e₁ + ((M_mat * M_inv) 0 1) • e₂ = 0 := by
    have h1 := hinv_comp e₁
    rw [hm0, hlin, map_add, map_smul, map_smul, hi0, hi1, hlin, hlin, smul_add, smul_add] at h1
    have h2 : (m00 * i00 + m01 * i10) • e₁ + (m00 * i01 + m01 * i11) • e₂ = e₁ :=
      (by rw [add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul]; abel :
        (m00 * i00 + m01 * i10) • e₁ + (m00 * i01 + m01 * i11) • e₂ =
          m00 • i00 • e₁ + m00 • i01 • e₂ + (m01 • i10 • e₁ + m01 • i11 • e₂)).trans h1
    have h3 : (m00 * i00 + m01 * i10 - 1) • e₁ + (m00 * i01 + m01 * i11) • e₂ = 0 := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, h2, sub_self]
    simpa [M_mat, M_inv, Matrix.mul_apply, Fin.sum_univ_two] using h3
  have hprod1 : ((M_mat * M_inv) 1 0) • e₁ + ((M_mat * M_inv) 1 1 - 1) • e₂ = 0 := by
    have h1 := hinv_comp e₂
    rw [hm1, hlin, map_add, map_smul, map_smul, hi0, hi1, hlin, hlin, smul_add, smul_add] at h1
    have h2 : (m10 * i00 + m11 * i10) • e₁ + (m10 * i01 + m11 * i11) • e₂ = e₂ :=
      (by rw [add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul]; abel :
        (m10 * i00 + m11 * i10) • e₁ + (m10 * i01 + m11 * i11) • e₂ =
          m10 • i00 • e₁ + m10 • i01 • e₂ + (m11 • i10 • e₁ + m11 • i11 • e₂)).trans h1
    have h3 : (m10 * i00 + m11 * i10) • e₁ + (m10 * i01 + m11 * i11 - 1) • e₂ = 0 := by
      rw [sub_smul, one_smul, ← add_sub_assoc, h2, sub_self]
    simpa [M_mat, M_inv, Matrix.mul_apply, Fin.sum_univ_two] using h3
  obtain ⟨hc00, hc01⟩ := hzero_coords hprod0
  obtain ⟨hc10, hc11⟩ := hzero_coords hprod1
  let q := Ideal.Quotient.mk (Ideal.span {(N_big : 𝓞 F)})
  have hq_mul : M_mat.map q * M_inv.map q = 1 := by
    ext i j; rw [← Matrix.map_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [Matrix.map_apply, Matrix.one_apply_eq]
      exact sub_eq_zero.mp (by rw [← map_one q, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hc00)
    · simp only [Matrix.map_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc01
    · simp only [Matrix.map_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc10
    · simp only [Matrix.map_apply, Matrix.one_apply_eq]
      exact sub_eq_zero.mp (by rw [← map_one q, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hc11)
  have hq_det : q (M_inv.det * M_mat.det - 1) = 0 := by
    have h1 := congrArg Matrix.det hq_mul
    rw [Matrix.det_mul, Matrix.det_one,
      show (M_mat.map q).det = q M_mat.det by simp [Matrix.det_fin_two],
      show (M_inv.map q).det = q M_inv.det by simp [Matrix.det_fin_two]] at h1
    rw [map_sub, map_mul, map_one, mul_comm, h1, sub_self]
  exact ⟨M_mat, M_inv, ⟨hm0, hm1⟩, Ideal.Quotient.eq_zero_iff_mem.mp hq_det⟩

/-- Produces `δ₁ ∈ SL₂(F)` whose conjugate `H₁ := (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁`
is integral and matches `M_mat mod (2 * orbitMLcm M)` and `diag(d_inv, 1) * M_mat mod 𝔫`. -/
theorem exists_sl2_sigma_approx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₁ : NarrowClassGroup F) (τ₁ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hσ_K : ∀ k : M.KGlob, σ (orbitKGlobToComplex M k) = orbitKGlobToComplex M k)
    (hx : specMap σ.toRingHom ≫ (M.X c₁).ηU τ₁ = (M.X c₁).ηU τ₁)
    {N_big : ℕ} (hN_big : N_big ≠ 0)
    (hdvd_N : 2 * orbitMLcm M * polDegree (P.t c₁) (M.e c₁) * (M.r c₁ * M.r c₁ * 1) *
      torsNorm 𝔫 ∣ N_big)
    {π₀ : F} (hπ₀_mem : π₀ ∈ (periodIdeal P c₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hπ₀_int : (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1) :
    ∃ (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)) (d_inv : 𝓞 F) (δ₁ : GL (Fin 2) F),
      ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![(N_big : F)⁻¹, 0])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 0 0 : F) / (N_big : F), (M_mat 0 1 : F) * π₀ / (N_big : F)]) ∧
       (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![0, (N_big : F)⁻¹ * π₀])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 1 0 : F) / (N_big : F), (M_mat 1 1 : F) * π₀ / (N_big : F)])) ∧
      δ₁.det = 1 ∧
      let H₁ := (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁
      ∃ hH₁_int : ∀ i j, (H₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F,
        (∀ i j, (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (M_mat i j) :
            integralAdeles (𝓞 F) F) ∈
          completedIdeal F (natIdeal F (mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M))).1) ∧
        (∀ i j, (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)
            ((Matrix.diagonal ![d_inv, 1] * M_mat) i j) : integralAdeles (𝓞 F) F) ∈
          completedIdeal F 𝔫.1) := by
  obtain ⟨M_mat, M_inv, hM_act, hdet_inv⟩ :=
    exists_sigma_matrix M c₁ τ₁ σ hx hN_big hπ₀_mem hπ₀_int hπ₀_cong
  have hdet_2M : M_mat.det - 1 ∈ Ideal.span {((2 * orbitMLcm M : ℕ) : 𝓞 F)} :=
    det_sub_one_mem_two_mul_lcm M c₁ τ₁ σ hσ_K hx hN_big
      ((dvd_mul_right _ _).trans hdvd_N) hπ₀_mem hπ₀_int hπ₀_cong M_mat hM_act
  let d_inv : 𝓞 F := M_inv.det
  let N_mat : Matrix (Fin 2) (Fin 2) (𝓞 F) := Matrix.diagonal (![d_inv, 1] : Fin 2 → 𝓞 F) * M_mat
  let N_mod : ℕ := 2 * orbitMLcm M * torsNorm 𝔫
  have h2M0 : 2 * orbitMLcm M ≠ 0 := mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M)
  have hN_mod0 : N_mod ≠ 0 := mul_ne_zero h2M0 (torsNorm_ne_zero 𝔫)
  have hN_mod_dvd : N_mod ∣ N_big :=
    dvd_trans ⟨polDegree (P.t c₁) (M.e c₁) * (M.r c₁ * M.r c₁ * 1), by dsimp [N_mod]; ring⟩ hdvd_N
  have hN_mat_det : N_mat.det - 1 ∈ Ideal.span {(N_mod : 𝓞 F)} := by
    have heq : N_mat.det = d_inv * M_mat.det := by
      simp [N_mat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [heq]
    obtain ⟨q, hq⟩ := hN_mod_dvd
    have hle : Ideal.span {(N_big : 𝓞 F)} ≤ Ideal.span {(N_mod : 𝓞 F)} := by
      rw [Ideal.span_singleton_le_iff_mem, hq, Nat.cast_mul N_mod q]
      exact Ideal.mul_mem_right (q : 𝓞 F) _ (Ideal.subset_span (Set.mem_singleton (N_mod : 𝓞 F)))
    exact hle hdet_inv
  obtain ⟨g₁, hg₁_det, hg₁_int, hg₁_cong⟩ := exists_adelic_sl2_lift hN_mod0 N_mat hN_mat_det
  obtain ⟨M₀, hM₀, hconj⟩ :=
    exists_map_conj_principalLevel_le F (componentRep P c₁) (natIdeal_ne_bot hN_mod0)
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := componentRep P c₁ * g₁ * (componentRep P c₁)⁻¹
  have hg_det : g.det = 1 := by simp [g, hg₁_det]
  obtain ⟨δ₁, hδ₁, k, hk, h_eq⟩ := exists_sl2_approx_principalLevel_public hM₀ hg_det
  let k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c₁)⁻¹ * k⁻¹ * componentRep P c₁
  have hk' : k' ∈ principalLevel F (Fin 2) (natIdeal F hN_mod0).1 :=
    hconj ⟨k⁻¹, inv_mem hk, by simp [k']⟩
  have hH₁_eq : (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ = g₁ * k' := by
    have h1 : diagEmb δ₁ = g * k⁻¹ := eq_mul_inv_of_mul_eq h_eq.symm
    calc (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁
        = (componentRep P c₁)⁻¹ * ((componentRep P c₁ * g₁ * (componentRep P c₁)⁻¹) * k⁻¹) *
            componentRep P c₁ := by rw [h1]
      _ = g₁ * k' := by simp only [k']; group
  obtain ⟨hk'_int, -, hk'_cong⟩ := mem_principalLevel_iff.mp hk'
  have hH₁_int (i j : Fin 2) :
      (((componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hH₁_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hg₁_int i 0) (hk'_int 0 j)) (mul_mem (hg₁_int i 1) (hk'_int 1 j))
  have hH₁_mod (i j : Fin 2) :
      (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (N_mat i j) :
        integralAdeles (𝓞 F) F) ∈ completedIdeal F (natIdeal F hN_mod0).1 := by
    have hsplit : (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (N_mat i j) :
        integralAdeles (𝓞 F) F) =
        (⟨_, hg₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (N_mat i j)) +
        ∑ r : Fin 2, ⟨_, hg₁_int i r⟩ *
          (⟨_, hk'_int r j⟩ - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r j) := by
      refine Subtype.ext ?_
      change (((componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j - _ = _
      rw [hH₁_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j <;> simp [Matrix.one_apply] <;> ring
    rw [hsplit]
    exact Ideal.add_mem _ (hg₁_cong i j) (Ideal.sum_mem _ fun r _ ↦
      Ideal.mul_mem_left _ _ (by simpa [Matrix.one_apply] using hk'_cong r j))
  have hle_2M : (natIdeal F hN_mod0).1 ≤ (natIdeal F h2M0).1 := by
    dsimp [natIdeal, N_mod]; rw [Ideal.span_singleton_le_iff_mem]
    push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hle_n : (natIdeal F hN_mod0).1 ≤ 𝔫.1 := by
    dsimp [natIdeal, N_mod]; rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (by simpa [torsNorm] using Ideal.absNorm_mem 𝔫.1)
  have hd_inv_2M : d_inv - 1 ∈ Ideal.span {((2 * orbitMLcm M : ℕ) : 𝓞 F)} := by
    have h2M_dvd : 2 * orbitMLcm M ∣ N_big := (dvd_mul_right _ _).trans hN_mod_dvd
    have hle : Ideal.span {(N_big : 𝓞 F)} ≤ Ideal.span {((2 * orbitMLcm M : ℕ) : 𝓞 F)} := by
      obtain ⟨q, hq⟩ := h2M_dvd
      rw [Ideal.span_singleton_le_iff_mem, hq]
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hsub := Ideal.sub_mem _ (hle hdet_inv) (Ideal.mul_mem_left _ d_inv hdet_2M)
    simpa [d_inv, mul_sub, mul_one] using hsub
  refine ⟨M_mat, d_inv, δ₁, hM_act, hδ₁, hH₁_int, fun i j ↦ ?_,
    fun i j ↦ completedIdeal_mono F hle_n (hH₁_mod i j)⟩
  have hdiff_2M : N_mat i j - M_mat i j ∈ (natIdeal F h2M0).1 := by
    dsimp [natIdeal, N_mat]
    fin_cases i
    · simpa [Matrix.diagonal_mul, sub_one_mul] using Ideal.mul_mem_right (M_mat 0 j) _ hd_inv_2M
    · simp [Matrix.diagonal_mul]
  have hadd := Ideal.add_mem _ (completedIdeal_mono F hle_2M (hH₁_mod i j))
    ((algebraMap_mem_completedIdeal_iff (K := F) (natIdeal_ne_bot h2M0)).mpr hdiff_2M)
  simpa [map_sub] using hadd

end AdelicMatrix

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
