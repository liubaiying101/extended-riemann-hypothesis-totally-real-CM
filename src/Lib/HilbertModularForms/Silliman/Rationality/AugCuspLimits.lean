module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspNonvanishing
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Lib.HilbertModularForms.Geometry.Engine.RMConcreteSheetCover
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic

/-!
# Finite Cusp Rays for `rmAugNullCoords` (`AugCuspLimits`)

1. `exists_finite_cusp_double_coset_reps`: finiteness of `Γ₀ \ GL2Plus F / B⁺` for any
   finite-index `Γ₀ ≤ GammaPrincipal P 𝔪 cl`.
2. `exists_finite_cusp_limit_rays`: the cusp-limit vectors of `rmAugNullCoords` fall into finitely
   many nonzero projective rays (all with `Sum.inr ()` coordinate nonzero).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module
  NumberField NumberField.InfinitePlace Submodule TauCeti UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section FiniteCuspRays

/-- **Finiteness of double cosets `Γ₀ \ GL₂⁺(F) / B⁺`:** for any finite-index subgroup
`Γ₀ ≤ GammaPrincipal P 𝔪 cl`, there is a finite set `S ⊆ GL₂⁺(F)` such that every `δ ∈ GL₂⁺(F)`
factors as `δ = γ * s * b` with `γ ∈ Γ₀`, `s ∈ S`, and `b ∈ GL₂⁺(F)` upper-triangular (`b 1 0 = 0`). -/
theorem exists_finite_cusp_double_coset_reps (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) (Γ₀ : Subgroup (GL (Fin 2) F))
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex] :
    ∃ S : Finset (GL (Fin 2) F), (∀ s ∈ S, s ∈ GL2Plus F) ∧
      ∀ δ ∈ GL2Plus F, ∃ γ ∈ Γ₀, ∃ s ∈ S, ∃ b ∈ GL2Plus F,
        (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ δ = γ * s * b := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F (componentRep P cl) h𝔪0
  obtain ⟨U, hU⟩ := exists_finset_integralGL_cover (F := F) M hM0
  let Bucket := NarrowClassGroup F × {u₀ // u₀ ∈ U}
  have _ : Finite Bucket := inferInstance
  let _ : Fintype Bucket := Fintype.ofFinite Bucket
  let InBucket (pk : Bucket) (γ₁ : GL (Fin 2) F) : Prop :=
    γ₁.det = 1 ∧ ∃ u : GL (Fin 2) (integralAdeles (𝓞 F) F),
      diagEmb γ₁ = diagGL (idealIdele (P.t pk.1)) (idealIdele (P.t pk.1))⁻¹ * integralGL F (Fin 2) u ∧
      integralGL F (Fin 2) (pk.2.1⁻¹ * u) ∈ principalLevel F (Fin 2) M
  let repB (pk : Bucket) : GL (Fin 2) F := if h : ∃ γ₁, InBucket pk γ₁ then h.choose else 1
  have hrepB_spec (pk : Bucket) (h : ∃ γ₁, InBucket pk γ₁) : InBucket pk (repB pk) := by
    simp only [repB, h, ↓reduceDIte]; exact h.choose_spec
  have hrepB_pos (pk : Bucket) : (repB pk)⁻¹ ∈ GL2Plus F := by
    by_cases h : ∃ γ₁, InBucket pk γ₁
    · rw [mem_GL2Plus_iff, map_inv, (hrepB_spec pk h).1, inv_one]; exact NumberField.isTotallyPositive_one
    · simp [repB, h]
  let Q := GammaPrincipal P 𝔪 cl ⧸ Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)
  have _ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let cosetRep (q : Q) : GammaPrincipal P 𝔪 cl := Quotient.out q
  let S : Finset (GL (Fin 2) F) :=
    (Finset.univ : Finset (Q × Bucket)).image fun p ↦ (cosetRep p.1 : GL (Fin 2) F)⁻¹ * (repB p.2)⁻¹
  refine ⟨S, fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨⟨q, pk⟩, -, rfl⟩ := Finset.mem_image.mp hs; exact mul_mem (inv_mem (cosetRep q).2.1) (hrepB_pos pk)
  · obtain ⟨⟨d₁, hd₁_ne⟩, a_int, ha_int⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (-δ 1 0)
    obtain ⟨⟨d₂, hd₂_ne⟩, b_int, hb_int⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (δ 0 0)
    let c' : 𝓞 F := d₂ * a_int
    let d' : 𝓞 F := d₁ * b_int
    have hd_ne : (d₁ : F) * (d₂ : F) ≠ 0 := mul_ne_zero (by exact_mod_cast nonZeroDivisors.ne_zero hd₁_ne)
      (by exact_mod_cast nonZeroDivisors.ne_zero hd₂_ne)
    have hc'_eq : (c' : F) = ((d₁ : F) * (d₂ : F)) * (-δ 1 0) := by
      have h1 : algebraMap (𝓞 F) F a_int = algebraMap (𝓞 F) F d₁ * (-δ 1 0) := by
        rw [ha_int]; exact Algebra.smul_def _ _
      change algebraMap (𝓞 F) F (d₂ * a_int) =
        algebraMap (𝓞 F) F d₁ * algebraMap (𝓞 F) F d₂ * (-δ 1 0)
      rw [map_mul, h1]; ring
    have hd'_eq : (d' : F) = ((d₁ : F) * (d₂ : F)) * (δ 0 0) := by
      have h2 : algebraMap (𝓞 F) F b_int = algebraMap (𝓞 F) F d₂ * (δ 0 0) := by
        rw [hb_int]; exact Algebra.smul_def _ _
      change algebraMap (𝓞 F) F (d₁ * b_int) =
        algebraMap (𝓞 F) F d₁ * algebraMap (𝓞 F) F d₂ * (δ 0 0)
      rw [map_mul, h2]; ring
    have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
      by_contra h0; push Not at h0
      have h10 : (δ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
        have h := hc'_eq; rw [h0.1] at h
        have h' : ((d₁ : F) * (d₂ : F)) * (-δ 1 0) = 0 :=
          h.symm.trans (map_zero (algebraMap (𝓞 F) F))
        exact neg_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hd_ne)
      have h00 : (δ : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
        have h := hd'_eq; rw [h0.2] at h
        have h' : ((d₁ : F) * (d₂ : F)) * (δ 0 0) = 0 :=
          h.symm.trans (map_zero (algebraMap (𝓞 F) F))
        exact (mul_eq_zero.mp h').resolve_left hd_ne
      have hdet : (δ.det : F) = 0 := by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10]; ring
      exact δ.det.ne_zero hdet
    obtain ⟨cl', γ₁, u₁, hγ₁_det, ⟨α, _, _, hγ₁_10, hγ₁_11⟩, hγ₁_ad⟩ := exists_sl2_completion_of_int_pair P hcd
    obtain ⟨u₀, hu₀U, hu₀_mem⟩ := hU u₁
    let pk : Bucket := (cl', ⟨u₀, hu₀U⟩)
    obtain ⟨hγ₂_det, u₂, hγ₂_ad, hu₂_mem⟩ := hrepB_spec pk ⟨γ₁, hγ₁_det, u₁, hγ₁_ad, hu₀_mem⟩
    have hprod_gp : γ₁⁻¹ * repB pk ∈ GammaPrincipal P 𝔪 cl := by
      have hdet1 : (γ₁⁻¹ * repB pk).det = 1 := by rw [map_mul, map_inv, hγ₁_det, hγ₂_det, inv_one, one_mul]
      have had_eq : diagEmb (γ₁⁻¹ * repB pk) = integralGL F (Fin 2) (u₁⁻¹ * u₂) := by
        rw [map_mul, map_inv, hγ₁_ad, hγ₂_ad, mul_inv_rev, mul_assoc, ← mul_assoc _ (diagGL _ _),
          inv_mul_cancel, one_mul, ← map_inv, ← map_mul]
      have hM_mem : diagEmb (γ₁⁻¹ * repB pk) ∈ principalLevel F (Fin 2) M := by
        rw [had_eq, show u₁⁻¹ * u₂ = (u₀⁻¹ * u₁)⁻¹ * (u₀⁻¹ * u₂) by group, map_mul, map_inv]
        exact mul_mem (inv_mem hu₀_mem) hu₂_mem
      refine ⟨(show γ₁⁻¹ * repB pk ∈ GL2Plus F by
          rw [mem_GL2Plus_iff, hdet1]; exact NumberField.isTotallyPositive_one),
        (componentRep P cl)⁻¹ * diagEmb (γ₁⁻¹ * repB pk) * componentRep P cl,
        hconj ⟨diagEmb (γ₁⁻¹ * repB pk), hM_mem, rfl⟩, ?_⟩
      change componentRep P cl * ((componentRep P cl)⁻¹ * diagEmb (γ₁⁻¹ * repB pk) * componentRep P cl) *
        (componentRep P cl)⁻¹ = _; group
    let g_gp : GammaPrincipal P 𝔪 cl := ⟨γ₁⁻¹ * repB pk, hprod_gp⟩
    let q' : Q := QuotientGroup.mk g_gp⁻¹
    have hrel' : (cosetRep q')⁻¹ * g_gp⁻¹ ∈ Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl) :=
      (QuotientGroup.leftRel_apply).mp (Quotient.exact (Quotient.out_eq q'))
    let γ₀ : GL (Fin 2) F := (g_gp * cosetRep q').1
    have hγ₀_mem : γ₀ ∈ Γ₀ := by
      have hinv := Γ₀.inv_mem (show ((cosetRep q')⁻¹ * g_gp⁻¹).1 ∈ Γ₀ from hrel')
      simpa [γ₀, mul_inv_rev] using hinv
    let b : GL (Fin 2) F := γ₁ * δ
    have hb_pos : b ∈ GL2Plus F := mul_mem (by rw [mem_GL2Plus_iff, hγ₁_det]; exact NumberField.isTotallyPositive_one) hδ
    have hb10 : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have hmul : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 * δ 0 0 +
          (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1 * δ 1 0 := by
        simp [b, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, hγ₁_10, hγ₁_11, hc'_eq, hd'_eq]; ring
    have hδ_fac : δ = γ₀ * ((cosetRep q' : GL (Fin 2) F)⁻¹ * (repB pk)⁻¹) * b := by
      change δ = (γ₁⁻¹ * repB pk * (cosetRep q' : GL (Fin 2) F)) *
        ((cosetRep q' : GL (Fin 2) F)⁻¹ * (repB pk)⁻¹) * (γ₁ * δ)
      group
    exact ⟨γ₀, hγ₀_mem, (cosetRep q' : GL (Fin 2) F)⁻¹ * (repB pk)⁻¹,
      Finset.mem_image.mpr ⟨(q', pk), Finset.mem_univ _, rfl⟩, b, hb_pos, hb10, hδ_fac⟩

/-- **Finite projective cusp-limit rays for `rmAugNullCoords` (`2 ≤ [F : ℚ]`):**
there exist finitely many vectors `L_ν : ι_aug → ℂ` with `L_ν (Sum.inr ()) ≠ 0` such that for
EVERY `δ ∈ GL2Plus F`, `slash w0 δ (rmAugNullCoords · j)` converges along `atImInfty` to `c * L_ν j`
for some `ν` and `c ≠ 0` (independent of `j`). -/
theorem exists_finite_cusp_limit_rays (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {p0 : ℕ} {e : F} (cl : NarrowClassGroup F)
    (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    let ι := RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit
    ∃ (M : ℕ) (L : Fin M → ι → ℂ), (∀ ν, L ν (Sum.inr ()) ≠ 0) ∧
      (∀ ν, ∃ δ ∈ GL2Plus F, ∀ j : ι,
        Tendsto (slash w0 δ (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j)) (atImInfty (F := F)) (𝓝 (L ν j))) ∧
      ∀ δ ∈ GL2Plus F, ∃ (ν : Fin M) (c : ℂ), c ≠ 0 ∧
        ∀ j : ι, Tendsto (slash w0 δ (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j))
          (atImInfty (F := F)) (𝓝 (c * L ν j)) := by
  intro w0 ι
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  let 𝔪 := natIdeal F hM
  let Γ_th := rmThetaCongSubgroup (P.t cl) e n r
  let Γ₀ : Subgroup (GL (Fin 2) F) := (Γ_th.subgroupOf (GammaPrincipal P 𝔪 cl)).map (GammaPrincipal P 𝔪 cl).subtype
  have hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 cl := fun _ ⟨g, _, h⟩ ↦ h ▸ g.2
  have _ : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex :=
    rmThetaCongSubgroup_map_finiteIndex P e n r cl hM
  obtain ⟨S, hS_pos, hS_cov⟩ := exists_finite_cusp_double_coset_reps P 𝔪 cl Γ₀
  have hlim_all (δ : GL (Fin 2) F) (hδ : δ ∈ GL2Plus F) (j : ι) :
      ∃ L : ℂ, Tendsto (slash w0 δ (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j)) atImInfty (𝓝 L) := by
    refine exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup hF P cl hM ?_
      (fun γ hγ ↦ slash_rmAugNullCoords (P.t cl) he hn hr hr1 hγ j) hδ
    cases j with
    | inl s => exact (rmLevelThetaCoord_zero_isHolomorphic (P.t cl) he hn.pos.ne' s).pow _
    | inr u => exact fun z hz ↦
        (analyticAt_rmAugE0 (P.t cl) he hn hr hz).differentiableAt.differentiableWithinAt
  choose Lfn hLfn using hlim_all
  let eS : Fin S.card ≃ {s // s ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun ν j ↦ Lfn (eS ν).1 (hS_pos _ (eS ν).2) j, fun ν ↦ ?_,
    fun ν ↦ ⟨(eS ν).1, hS_pos _ (eS ν).2, fun j ↦ hLfn _ _ j⟩, fun δ hδ ↦ ?_⟩
  · obtain ⟨L₀, hL₀_ne, hL₀_t⟩ := exists_slash_rmAugE0_tendsto_ne_zero (P.t cl) he hn hr (hS_pos _ (eS ν).2)
    have heq := tendsto_nhds_unique (hLfn (eS ν).1 (hS_pos _ (eS ν).2) (Sum.inr ())) hL₀_t
    dsimp only; rwa [heq]
  · obtain ⟨γ, hγ, s, hsS, b, hb_pos, hb10, rfl⟩ := hS_cov δ hδ
    have hγ_th : γ ∈ Γ_th := by rcases hγ with ⟨g, hg, rfl⟩; exact hg
    have hdet_eq : b 0 0 * b 1 1 = (b.det : F) := by
      have h := Matrix.det_fin_two (b : Matrix (Fin 2) (Fin 2) F); rw [hb10, mul_zero, sub_zero] at h; exact h.symm
    have hd_ne : b 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
    let cb : ℂ := detNormFactor w0 b * ∏ w : InfinitePlace F, (realEmb w (b 1 1) : ℂ) ^ (-w0)
    have hcb_ne : cb ≠ 0 := mul_ne_zero (by
      rw [detNormFactor, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
        ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr b.det.ne_zero))) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦
        zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)))
    have hsmul_inf : Tendsto (fun τ : HilbertHalfSpace F ↦ b • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]; intro w
      have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_comap :
          Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
      have hdet : 0 < realEmb w (b.det : F) := realEmb_det_pos_of_mem_GL2Plus hb_pos w
      have hdw : realEmb w (b 1 1) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      have had : realEmb w (b 0 0) / realEmb w (b 1 1) = realEmb w (b.det : F) / (realEmb w (b 1 1)) ^ 2 := by
        have hm : realEmb w (b 0 0) * realEmb w (b 1 1) = realEmb w (b.det : F) := by rw [← map_mul, hdet_eq]
        field_simp [hdw]; linarith
      have him_eq : (fun τ : HilbertHalfSpace F ↦ ((b • τ) w).im) =
          fun τ ↦ (realEmb w (b 0 0) / realEmb w (b 1 1)) * (τ w).im := by
        ext τ
        rw [show ((b • τ) w).im = (((b • τ) w : ℂ)).im from rfl, smul_apply,
          UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hb_pos w)]
        have hsp : UpperHalfPlane.num (toGLReal w b) (τ w) / UpperHalfPlane.denom (toGLReal w b) (τ w) =
            ((realEmb w (b 0 0) / realEmb w (b 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
              ((realEmb w (b 0 1) / realEmb w (b 1 1) : ℝ) : ℂ) := by
          simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.GeneralLinearGroup.map_apply, hb10, map_zero, Complex.ofReal_zero, zero_mul, zero_add]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdw]
        rw [hsp, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact him_eq ▸ him.const_mul_atTop (by rw [had]; positivity)
    refine ⟨eS.symm ⟨s, hsS⟩, cb, hcb_ne, fun j ↦ ?_⟩
    have hsl_eq : slash w0 (γ * s * b) (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j) =
        fun τ ↦ cb * slash w0 s (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j) (b • τ) := by
      rw [slash_mul w0 (mul_mem (hΓ₀_le hγ).1 (hS_pos s hsS)) hb_pos,
        slash_mul w0 (hΓ₀_le hγ).1 (hS_pos s hsS), slash_rmAugNullCoords (P.t cl) he hn hr hr1 hγ_th j]
      ext τ; simp [slash, cb, automorphyFactor, toGLReal, UpperHalfPlane.denom, hb10]
    rw [hsl_eq]
    have hs_eq : (eS (eS.symm ⟨s, hsS⟩)).1 = s := congrArg Subtype.val (eS.apply_symm_apply ⟨s, hsS⟩)
    dsimp only; rw [show Lfn (eS (eS.symm ⟨s, hsS⟩)).1 (hS_pos _ (eS (eS.symm ⟨s, hsS⟩)).2) j =
      Lfn s (hS_pos s hsS) j by congr 1]
    exact ((hLfn s (hS_pos s hsS) j).comp hsmul_inf).const_mul cb

end FiniteCuspRays

end Lib.HilbertModularForms.Silliman.Rationality
