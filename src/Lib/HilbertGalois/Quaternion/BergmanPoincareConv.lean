module

public import Lib.HilbertGalois.Quaternion.GL2Trichotomy
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Data.Matrix.Countable
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private noncomputable def gl2PlusQuotEquiv' (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c' : NarrowClassGroup F) :
    (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) × projGamma P 𝔫 c' ≃ GL2PlusQuot 𝔫 :=
  let toGL2P : Gamma P 𝔫 c' → GL2Plus F := fun γ ↦ ⟨γ.1, ((mem_Gamma_iff P 𝔫 c').mp γ.2).1⟩
  Equiv.ofBijective (fun p ↦ QuotientGroup.mk (p.1.out * toGL2P p.2.out))
    ⟨fun ⟨q₁, δ₁⟩ ⟨q₂, δ₂⟩ h ↦ by
      have hz := QuotientGroup.eq.mp h
      have hH : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := by
        rw [show (q₁.out⁻¹ * q₂.out : GL2Plus F) = toGL2P δ₁.out *
            ((q₁.out * toGL2P δ₁.out)⁻¹ * (q₂.out * toGL2P δ₂.out)) * (toGL2P δ₂.out)⁻¹ by group]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ δ₁.out.2 (gl2CenterUnitsIn_le_Gamma P 𝔫 c' hz))
          (Subgroup.inv_mem _ δ₂.out.2)
      have hq : q₁ = q₂ := (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hH).trans (QuotientGroup.out_eq' q₂))
      subst hq; refine Prod.ext rfl ((QuotientGroup.out_eq' δ₁).symm.trans ((QuotientGroup.eq.mpr ?_).trans (QuotientGroup.out_eq' δ₂)))
      simpa [Subgroup.mem_subgroupOf, toGL2P] using hz,
     fun γ ↦ by
      let q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := QuotientGroup.mk γ.out
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((Gamma P 𝔫 c').subgroupOf (GL2Plus F)) γ.out
      have hδ_mem : (q₀.out⁻¹ * γ.out).1 ∈ Gamma P 𝔫 c' := by
        rw [show (q₀.out⁻¹ * γ.out : GL2Plus F) = u⁻¹ by
          apply Subtype.ext; change (q₀.out.1)⁻¹ * γ.out.1 = u.1⁻¹; rw [congrArg Subtype.val hu]; simp]
        exact (Gamma P 𝔫 c').inv_mem u.2
      let δ : projGamma P 𝔫 c' := QuotientGroup.mk ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c'))
        ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      refine ⟨(q₀, δ), ?_⟩
      rw [← QuotientGroup.out_eq' γ]; apply QuotientGroup.eq.mpr
      change ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 ∈ gl2CenterUnitsIn 𝔫
      rw [show ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 = a.1.1⁻¹ by
        have h1 : δ.out.1 = (q₀.out⁻¹ * γ.out).1 * a.1.1 := congrArg (fun x : Gamma P 𝔫 c' ↦ x.1) ha
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, toGL2P]; rw [h1]; simp [mul_assoc]]
      exact (gl2CenterUnitsIn 𝔫).inv_mem a.2⟩

omit [IsTotallyReal F] in
private lemma gl2CenterUnitsIn_props {𝔫 : (Ideal (𝓞 F))⁰} {a : GL (Fin 2) F}
    (ha : a ∈ gl2CenterUnitsIn 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    a ∈ Subgroup.center (GL (Fin 2) F) ∧ diagEmb a * g = g * diagEmb a ∧ diagEmb a ∈ K1 𝔫 := by
  obtain ⟨⟨α, rfl⟩, haK⟩ := ha
  refine ⟨Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
      simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]),
    Units.ext (Matrix.ext fun i j ↦ by
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]),
    haK⟩

private lemma norm_automorphyFactor_mul_prodIm (k : ℕ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (w : HilbertHalfSpace F) :
    ‖automorphyFactor (k : ℤ) γ w‖ * (prodIm w) ^ ((k : ℝ) / 2) = (prodIm (γ • w)) ^ ((k : ℝ) / 2) := by
  have h1 : ‖automorphyFactor (k : ℤ) γ w‖ ^ 2 * (prodIm w) ^ k = (prodIm (γ • w)) ^ k := by
    apply Complex.ofReal_injective
    have hcsq : ((‖automorphyFactor (k : ℤ) γ w‖ ^ 2 : ℝ) : ℂ) =
        automorphyFactor (k : ℤ) γ w * conj (automorphyFactor (k : ℤ) γ w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hcsq, Complex.ofReal_pow, Complex.ofReal_pow, prodIm_smul_eq k hγ w]
  have hp2 (x : ℝ) (hx : 0 ≤ x) : (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_im_pos w).le _))
    (Real.rpow_nonneg (prod_im_pos _).le _)).mp ?_
  rw [mul_pow, hp2 _ (prod_im_pos w).le, hp2 _ (prod_im_pos _).le]; exact h1

private lemma gl2PlusQuotEquiv'_term_norm (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z w : HilbertHalfSpace F)
    (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) (δ : projGamma P 𝔫 c') :
    ‖φ ((componentRep P c)⁻¹ * diagEmb (gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 * componentRep P c') *
      bergmanKernel F k z ((gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 • w) *
      conj (automorphyFactor (k : ℤ) (gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 w)‖ =
      ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
        (‖bergmanKernel F k (δ⁻¹ • (q₀.out.1⁻¹ • z)) w‖ *
          (prodIm (δ⁻¹ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2) * (prodIm z) ^ (-((k : ℝ) / 2))) := by
  let γ := gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)
  have hδ_pos : δ.out.1 ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c').mp δ.out.2).1
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F))
    (q₀.out * ⟨δ.out.1, hδ_pos⟩)
  obtain ⟨ha_cent, ha_comm, haK⟩ := gl2CenterUnitsIn_props a.2 (componentRep P c')
  change a.1.1 ∈ Subgroup.center (GL (Fin 2) F) at ha_cent
  change diagEmb a.1.1 * componentRep P c' = componentRep P c' * diagEmb a.1.1 at ha_comm
  change diagEmb a.1.1 ∈ K1 𝔫 at haK
  have ha' : γ.out.1 = q₀.out.1 * δ.out.1 * a.1.1 := congrArg Subtype.val ha
  have hφ_eq : φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') =
      φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') := by
    obtain ⟨_, u, hu, hconj⟩ := δ.out.2
    have hmul : diagEmb δ.out.1 * componentRep P c' = componentRep P c' * u := by
      have h1 : componentRep P c' * u * (componentRep P c')⁻¹ = diagEmb δ.out.1 := hconj
      rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
    have hEq : (componentRep P c)⁻¹ * (diagEmb q₀.out.1 * diagEmb δ.out.1 * diagEmb a.1.1) *
        componentRep P c' = ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') * u * diagEmb a.1.1 := by
      simp only [mul_assoc]; rw [ha_comm, ← mul_assoc (diagEmb δ.out.1), hmul]; simp only [mul_assoc]
    rw [ha', map_mul, map_mul, hEq, hφ.2.1 _ haK, hφ.2.1 u hu]
  have hγinv : γ.out.1⁻¹ • z = δ⁻¹ • (q₀.out.1⁻¹ • z) := by
    rw [(projGamma_smul_val P 𝔫 c' δ (q₀.out.1⁻¹ • z)).2, ha', mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
      smul_eq_self_of_mem_center ((Subgroup.center _).inv_mem ha_cent)]
  have hpz : 0 < prodIm z := prod_im_pos z
  have hzn : (prodIm z) ^ ((k : ℝ) / 2) * (prodIm z) ^ (-((k : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hpz, add_neg_cancel, Real.rpow_zero]
  have hsm := congrArg norm (bergmanKernel_smul k γ.out.2 (γ.out.1⁻¹ • z) w)
  rw [smul_inv_smul] at hsm
  have hnb : ‖bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖ *
      (prodIm z) ^ ((k : ℝ) / 2) = ‖bergmanKernel F k (γ.out.1⁻¹ • z) w‖ * (prodIm (γ.out.1⁻¹ • z)) ^ ((k : ℝ) / 2) := by
    have hmul : ‖bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖ *
        ‖automorphyFactor (k : ℤ) γ.out.1 (γ.out.1⁻¹ • z)‖ = ‖bergmanKernel F k (γ.out.1⁻¹ • z) w‖ := by
      simp only [norm_mul] at hsm ⊢; linarith
    have h2 := congrArg (· * (prodIm (γ.out.1⁻¹ • z)) ^ ((k : ℝ) / 2)) hmul
    rwa [mul_assoc, norm_automorphyFactor_mul_prodIm k γ.out.2 (γ.out.1⁻¹ • z), smul_inv_smul] at h2
  rw [mul_assoc, norm_mul, hφ_eq]; congr 1
  rw [← hγinv, ← hnb, mul_assoc, hzn, mul_one]

omit [IsTotallyReal F] in
private lemma finite_supp_coset (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) :
    Set.Finite {q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) |
      φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') ≠ 0} := by
  let f : (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 :=
    fun q₀ ↦ QuotientGroup.mk ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hu := QuotientGroup.eq.mp h
    have hmem : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := by
      refine Subgroup.mem_subgroupOf.mpr ⟨(GL2Plus F).mul_mem ((GL2Plus F).inv_mem q₁.out.2) q₂.out.2, _, hu, ?_⟩
      rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, map_mul, map_inv]; group
    exact (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (QuotientGroup.out_eq' q₂))
  refine (hφ.2.2.preimage hf_inj.injOn).subset fun q₀ hq₀ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
  change (f q₀).out = _ at hk₀; simpa [hk₀, hφ.2.1 k₀ k₀.2] using hq₀

theorem summable_bergmanPoincareKernel_norm (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) (z w : HilbertHalfSpace F) :
    Summable fun γ : GL2PlusQuot 𝔫 ↦
      ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
        bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖ := by
  let eGL := gl2PlusQuotEquiv' P 𝔫 c'; rw [← eGL.summable_iff]
  have hsupp := finite_supp_coset P 𝔫 hφ c c'
  change Summable fun p : (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) × projGamma P 𝔫 c' ↦
    ‖φ ((componentRep P c)⁻¹ * diagEmb (eGL p).out.1 * componentRep P c') *
      bergmanKernel F k z ((eGL p).out.1 • w) * conj (automorphyFactor (k : ℤ) (eGL p).out.1 w)‖
  dsimp only [eGL]
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun q₀ ↦ ?_, summable_of_ne_finset_zero (s := hsupp.toFinset) fun q₀ hq₀ ↦ ?_⟩
  · simp_rw [gl2PlusQuotEquiv'_term_norm P k 𝔫 hφ c c' z w q₀]
    exact (((((sum_bergmanKernel_pGamma_bound P hk 𝔫 c' (isCompact_singleton (x := z))).1
      (q₀.out.1⁻¹ • z) w).comp_injective inv_injective).mul_right _).mul_left _)
  · have h0 : φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') = 0 :=
      not_not.mp fun hne ↦ hq₀ (hsupp.mem_toFinset.mpr hne)
    simp_rw [gl2PlusQuotEquiv'_term_norm P k 𝔫 hφ c c' z w q₀, h0, norm_zero, zero_mul, tsum_zero]

private lemma bergmanPoincareKernel_weighted_bound_on (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) {K : Set (HilbertHalfSpace F)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ w : HilbertHalfSpace F,
      (∑' γ : GL2PlusQuot 𝔫,
        ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
          bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖) *
        (prodIm z) ^ ((k : ℝ) / 2) * (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
  let eGL := gl2PlusQuotEquiv' P 𝔫 c'; have hsupp := finite_supp_coset P 𝔫 hφ c c'
  let S₀ := hsupp.toFinset
  let K_all : Set (HilbertHalfSpace F) := ⋃ q₀ ∈ S₀, (fun z : HilbertHalfSpace F ↦ q₀.out.1⁻¹ • z) '' K
  have hK_all : IsCompact K_all := S₀.finite_toSet.isCompact_biUnion fun q₀ _ ↦
    hK.image (continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ q₀.out.1⁻¹)).comp (continuous_apply τ))
  obtain ⟨_, M_all, hM_all0, hM_all⟩ := sum_bergmanKernel_pGamma_bound P hk 𝔫 c' hK_all
  let Cφ : ℝ := ∑ q₀ ∈ S₀, ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖
  refine ⟨Cφ * M_all, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM_all0, fun z hz w ↦ ?_⟩
  have hsumm : Summable fun p ↦ ‖φ ((componentRep P c)⁻¹ * diagEmb (eGL p).out.1 * componentRep P c') *
      bergmanKernel F k z ((eGL p).out.1 • w) * conj (automorphyFactor (k : ℤ) (eGL p).out.1 w)‖ :=
    (eGL.summable_iff).mpr (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z w)
  rw [← eGL.tsum_eq, hsumm.tsum_prod' (fun q₀ ↦ hsumm.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2))]
  dsimp only [eGL]
  rw [tsum_eq_sum (s := S₀) fun q₀ hq₀ ↦ by
      have h0 : φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') = 0 :=
        not_not.mp fun hne ↦ hq₀ (hsupp.mem_toFinset.mpr hne)
      simp_rw [gl2PlusQuotEquiv'_term_norm P k 𝔫 hφ c c' z w q₀, h0, norm_zero, zero_mul, tsum_zero],
    Finset.sum_mul, Finset.sum_mul]
  calc ∑ q₀ ∈ S₀, (∑' δ : projGamma P 𝔫 c',
        ‖φ ((componentRep P c)⁻¹ * diagEmb (gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 * componentRep P c') *
          bergmanKernel F k z ((gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 • w) *
          conj (automorphyFactor (k : ℤ) (gl2PlusQuotEquiv' P 𝔫 c' (q₀, δ)).out.1 w)‖) *
        (prodIm z) ^ ((k : ℝ) / 2) * (prodIm w) ^ ((k : ℝ) / 2)
      = ∑ q₀ ∈ S₀, ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
          ((∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ *
            (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) * (prodIm w) ^ ((k : ℝ) / 2)) := by
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        have hz_pos : 0 < (prodIm z) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (prod_im_pos z) _
        have h_inv := (Equiv.inv (projGamma P 𝔫 c')).tsum_eq (fun δ ↦ ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ *
          (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2))
        change (∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ⁻¹ • (q₀.out.1⁻¹ • z)) w‖ *
          (prodIm (δ⁻¹ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) = _ at h_inv
        simp_rw [gl2PlusQuotEquiv'_term_norm P k 𝔫 hφ c c' z w q₀, tsum_mul_left, tsum_mul_right, h_inv]
        have hpz : 0 < prodIm z := prod_im_pos z
        have hzn : (prodIm z) ^ (-((k : ℝ) / 2)) * (prodIm z) ^ ((k : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hpz, neg_add_cancel, Real.rpow_zero]
        calc ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
              ((∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ *
                (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) * (prodIm z) ^ (-((k : ℝ) / 2))) *
              (prodIm z) ^ ((k : ℝ) / 2) * (prodIm w) ^ ((k : ℝ) / 2)
            = ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
                (((∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ *
                  (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) *
                  ((prodIm z) ^ (-((k : ℝ) / 2)) * (prodIm z) ^ ((k : ℝ) / 2))) * (prodIm w) ^ ((k : ℝ) / 2)) := by ring
          _ = _ := by rw [hzn, mul_one]
    _ ≤ ∑ q₀ ∈ S₀, ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ * M_all :=
        Finset.sum_le_sum fun q₀ hq₀ ↦ mul_le_mul_of_nonneg_left
          (hM_all (q₀.out.1⁻¹ • z) (Set.mem_biUnion hq₀ ⟨z, hz, rfl⟩) w) (norm_nonneg _)
    _ = Cφ * M_all := (Finset.sum_mul _ _ _).symm

theorem bergmanPoincareKernel_weighted_bound_of_fixed_z (P : PolarizationData F) {k : ℕ}
    (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (c c' : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : HilbertHalfSpace F,
      (∑' γ : GL2PlusQuot 𝔫,
        ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
          bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖) *
        (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := bergmanPoincareKernel_weighted_bound_on P hk 𝔫 hφ c c' isCompact_singleton
  have hz_pos : 0 < (prodIm z) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (prod_im_pos z) _
  refine ⟨M / (prodIm z) ^ ((k : ℝ) / 2), div_nonneg hM0 hz_pos.le, fun w ↦ (le_div_iff₀ hz_pos).mpr ?_⟩
  simpa [mul_assoc, mul_comm ((prodIm z) ^ ((k : ℝ) / 2))] using hM z (Set.mem_singleton z) w

private lemma bergmanDiag_pGamma_smul_norm (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F)
    (q : projGamma P 𝔫 c) (γ : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    ‖bergmanDiag P k φ c (q • γ).out.1 (q • z)‖ = ‖bergmanDiag P k φ c γ.out.1 z‖ := by
  have hq_smul : q • z = q.out.1 • z := (projGamma_smul_val P 𝔫 c q z).1
  have hconj_pos : q.out.1 * γ.out.1 * q.out.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ.out.2
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F))
    ⟨q.out.1 * γ.out.1 * q.out.1⁻¹, hconj_pos⟩
  have hqγ_eq : (q • γ).out.1 = (q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1 := by
    have h1 : q • γ = QuotientGroup.mk ⟨q.out.1 * γ.out.1 * q.out.1⁻¹, hconj_pos⟩ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' γ]
      exact Quotient.liftOn₂'_mk'' _ _ q.out γ.out
    rw [h1]; exact congrArg Subtype.val ha
  obtain ⟨ha_cent, ha_comm, haK⟩ := gl2CenterUnitsIn_props a.2 (componentRep P c)
  have ha_smul : a.1.1 • (q.out.1 • z) = q.out.1 • z := smul_eq_self_of_mem_center ha_cent _
  have h_aut : ‖automorphyFactor (k : ℤ) ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) (q.out.1 • z)‖ =
      ‖automorphyFactor (k : ℤ) (q.out.1 * γ.out.1 * q.out.1⁻¹) (q.out.1 • z)‖ := by
    have h1 := norm_automorphyFactor_mul_prodIm k (mul_mem hconj_pos a.1.2) (q.out.1 • z)
    have h2 := norm_automorphyFactor_mul_prodIm k hconj_pos (q.out.1 • z)
    rw [mul_smul, ha_smul] at h1
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos (prod_im_pos _) _).ne' (h1.trans h2.symm)
  rw [hq_smul, hqγ_eq]
  have hφ_a : φ ((componentRep P c)⁻¹ * diagEmb ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) * componentRep P c) =
      φ ((componentRep P c)⁻¹ * diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * componentRep P c) := by
    change diagEmb a.1.1 * componentRep P c = componentRep P c * diagEmb a.1.1 at ha_comm
    change diagEmb a.1.1 ∈ K1 𝔫 at haK
    have hEq : (componentRep P c)⁻¹ * (diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * diagEmb a.1.1) * componentRep P c =
        ((componentRep P c)⁻¹ * diagEmb (q.out.1 * γ.out.1 * q.out.1⁻¹) * componentRep P c) * diagEmb a.1.1 := by
      simp only [mul_assoc, ha_comm]
    rw [map_mul, hEq, hφ.2.1 _ haK]
  have hmul_a : ‖bergmanDiag P k φ c ((q.out.1 * γ.out.1 * q.out.1⁻¹) * a.1.1) (q.out.1 • z)‖ =
      ‖bergmanDiag P k φ c (q.out.1 * γ.out.1 * q.out.1⁻¹) (q.out.1 • z)‖ := by
    simp only [bergmanDiag, bergmanDiagArch, norm_mul, Complex.norm_conj, hφ_a, mul_smul, ha_smul, h_aut]
  rw [hmul_a, bergmanDiag_conj_smul P k 𝔫 hφ c q.out.2 γ.out.2 z]

theorem bergmanDiag_norm_bound_siegelTruncSet (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ siegelTruncSet P c T,
      (∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ.out.1 z‖) ≤ M := by
  obtain ⟨K, hK_cpt, hK_cov⟩ := exists_compact_cover_siegelTruncSet P 𝔫 c T
  obtain ⟨M, hM0, hM⟩ := bergmanPoincareKernel_weighted_bound_on P hk 𝔫 hφ c c hK_cpt
  refine ⟨M, hM0, fun z hz ↦ ?_⟩
  obtain ⟨q, hqz⟩ := hK_cov z hz
  let z' : HilbertHalfSpace F := q • z
  have hpi_pow : ‖((prodIm z' : ℝ) : ℂ) ^ k‖ = (prodIm z') ^ ((k : ℝ) / 2) * (prodIm z') ^ ((k : ℝ) / 2) := by
    have hpos : 0 < prodIm z' := prod_im_pos z'
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← Real.rpow_add hpos, add_halves, Real.rpow_natCast]
  have hdiag_rw (γ' : GL2PlusQuot 𝔫) : ‖bergmanDiag P k φ c γ'.out.1 z'‖ =
      ‖φ ((componentRep P c)⁻¹ * diagEmb γ'.out.1 * componentRep P c) *
        bergmanKernel F k z' (γ'.out.1 • z') * conj (automorphyFactor (k : ℤ) γ'.out.1 z')‖ *
        ((prodIm z') ^ ((k : ℝ) / 2) * (prodIm z') ^ ((k : ℝ) / 2)) := by
    simp only [bergmanDiag, bergmanDiagArch, norm_mul, hpi_pow]; ring
  calc ∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ.out.1 z‖
      = ∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c (q • γ).out.1 z'‖ :=
        tsum_congr fun γ ↦ (bergmanDiag_pGamma_smul_norm P k 𝔫 hφ c q γ z).symm
    _ = ∑' γ' : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ'.out.1 z'‖ :=
        (⟨fun γ ↦ q • γ, fun γ ↦ q⁻¹ • γ, inv_smul_smul q, smul_inv_smul q⟩ :
          GL2PlusQuot 𝔫 ≃ GL2PlusQuot 𝔫).tsum_eq (fun γ' ↦ ‖bergmanDiag P k φ c γ'.out.1 z'‖)
    _ ≤ M := by
        simp_rw [hdiag_rw]
        rw [tsum_mul_right, ← mul_assoc]
        exact hM z' hqz z'

theorem integrableOn_bergmanPoincareKernelOn_siegelTruncSet (P : PolarizationData F) {k : ℕ}
    (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (pred : GL (Fin 2) F → Prop)
    (c : NarrowClassGroup F) (T : ℝ) :
    IntegrableOn
      (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ pred c z * ((prodIm z) ^ k : ℂ))
      (siegelTruncSet P c T) (hilbertQuotMeasure P 𝔫 c) := by
  have : IsFiniteMeasure (hilbertQuotMeasure P 𝔫 c) :=
    isFiniteMeasure_quotMeasureAt (isOpen_level1 F (nonZeroDivisors.ne_zero 𝔫.2))
      (isCompact_level1 F 𝔫.1) (componentRep P c)
  obtain ⟨M, hM0, hM⟩ := bergmanDiag_norm_bound_siegelTruncSet P hk 𝔫 hφ c T
  let term : GL2PlusQuot 𝔫 → HilbertHalfSpace F → ℂ := fun γ z ↦
    if pred γ.out.1 then bergmanDiag P k φ c γ.out.1 z else 0
  have hterm_cont (γ : GL2PlusQuot 𝔫) : Continuous (term γ) := by
    by_cases hp : pred γ.out.1
    · simp only [term, hp, ↓reduceIte, bergmanDiag, bergmanDiagArch, bergmanKernel, automorphyFactor,
        bergmanFactor1D, prodIm]
      have hbf_cont (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
          (((z τ : ℂ) - conj ((toGLReal τ γ.out.1 • z τ : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) :=
        Continuous.zpow₀ (((UpperHalfPlane.continuous_coe.comp (continuous_apply τ)).sub
          (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp
            ((continuous_const_smul (toGLReal τ γ.out.1)).comp (continuous_apply τ))))).div_const _) _
          fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      have hden_cont (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
          (UpperHalfPlane.denom (toGLReal τ γ.out.1) (z τ)) ^ (-(k : ℤ)) :=
        Continuous.zpow₀ ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp
          (continuous_apply τ))).add continuous_const) _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
      have hprodC : ∀ (f : InfinitePlace F → HilbertHalfSpace F → ℂ), (∀ τ, Continuous (f τ)) →
          Continuous fun z ↦ ∏ τ : InfinitePlace F, f τ z := fun f hf ↦ by
        suffices ∀ s : Finset (InfinitePlace F), Continuous fun z ↦ ∏ τ ∈ s, f τ z from this Finset.univ
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert τ s hτ ih => simp_rw [Finset.prod_insert hτ]; exact (hf τ).mul ih
      have him_cont : Continuous fun z : HilbertHalfSpace F ↦ ((∏ τ, (z τ).im : ℝ) : ℂ) ^ k := by
        simp_rw [Complex.ofReal_prod]
        exact (hprodC _ fun τ ↦ Complex.continuous_ofReal.comp
          (UpperHalfPlane.continuous_im.comp (continuous_apply τ))).pow k
      exact continuous_const.mul (((continuous_const.mul (hprodC _ hbf_cont)).mul
        (Complex.continuous_conj.comp (continuous_const.mul (hprodC _ hden_cont)))).mul him_cont)
    · simp only [term, hp, ↓reduceIte]; exact continuous_const
  have hpi_norm (u : HilbertHalfSpace F) : ‖((prodIm u : ℝ) : ℂ) ^ k‖ = (prodIm u) ^ k := by
    have hpos : 0 < prodIm u := prod_im_pos u
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hsumm (z : HilbertHalfSpace F) : Summable fun γ : GL2PlusQuot 𝔫 ↦ term γ z := by
    refine Summable.of_norm ?_
    have hnorm_le (γ : GL2PlusQuot 𝔫) : ‖term γ z‖ ≤
        ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
          bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)‖ *
          (prodIm z) ^ k := by
      by_cases hp : pred γ.out.1
      · simp only [term, hp, ↓reduceIte, bergmanDiag, bergmanDiagArch, norm_mul, hpi_norm z, mul_assoc, le_refl]
      · simp only [term, hp, ↓reduceIte, norm_zero]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg (prod_im_pos z).le _)
    exact ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).mul_right ((prodIm z) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hnorm_le
  have hfn_eq (z : HilbertHalfSpace F) :
      bergmanPoincareKernelOn P k 𝔫 φ pred c z * ((prodIm z) ^ k : ℂ) = ∑' γ : GL2PlusQuot 𝔫, term γ z := by
    rw [bergmanPoincareKernelOn, ← tsum_mul_right]
    refine tsum_congr fun γ ↦ ?_
    by_cases hp : pred γ.out.1 <;> simp [term, hp, bergmanDiag, bergmanDiagArch, mul_assoc]
  have : Countable (GL2PlusQuot 𝔫) := by
    have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
    have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
    exact Function.Surjective.countable QuotientGroup.mk_surjective
  obtain ⟨g, hg⟩ := exists_surjective_nat (GL2PlusQuot 𝔫)
  let s : ℕ → Finset (GL2PlusQuot 𝔫) := fun n ↦ (Finset.range n).image g
  have htend : ∀ z, Tendsto (fun n ↦ ∑ γ ∈ s n, term γ z) atTop (nhds (∑' γ, term γ z)) := fun z ↦
    (hsumm z).hasSum.comp (tendsto_atTop_atTop.mpr fun t ↦ by
      choose m hm using fun γ : t ↦ hg γ.1
      refine ⟨t.attach.sup m + 1, fun n hn γ hγ ↦ Finset.mem_image.mpr
        ⟨m ⟨γ, hγ⟩, Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (Finset.mem_attach t ⟨γ, hγ⟩)) hn), hm ⟨γ, hγ⟩⟩⟩)
  have hmeas : AEStronglyMeasurable
      (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ pred c z * ((prodIm z) ^ k : ℂ))
      ((hilbertQuotMeasure P 𝔫 c).restrict (siegelTruncSet P c T)) := by
    simp_rw [hfn_eq]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (ae_of_all _ htend)
    have hsum_cont : Continuous fun z : HilbertHalfSpace F ↦ ∑ γ ∈ s n, term γ z := by
      induction s n using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert γ t hγ ih => simp_rw [Finset.sum_insert hγ]; exact (hterm_cont γ).add ih
    exact hsum_cont.aestronglyMeasurable
  refine (integrableOn_const (C := M)).mono' hmeas
    (ae_restrict_of_forall_mem (measurableSet_siegelTruncSet P c T) fun z hz ↦ ?_)
  rw [hfn_eq]
  have h1 : ‖∑' γ, term γ z‖ ≤ ∑' γ, ‖term γ z‖ := norm_tsum_le_tsum_norm (hsumm z).norm
  have hsumm_diag : Summable fun γ : GL2PlusQuot 𝔫 ↦ ‖bergmanDiag P k φ c γ.out.1 z‖ := by
    refine ((summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z).mul_right ((prodIm z) ^ k)).congr fun γ ↦ ?_
    simp only [bergmanDiag, bergmanDiagArch, norm_mul, hpi_norm z, mul_assoc]
  have h2 : ∑' γ : GL2PlusQuot 𝔫, ‖term γ z‖ ≤ ∑' γ : GL2PlusQuot 𝔫, ‖bergmanDiag P k φ c γ.out.1 z‖ :=
    (hsumm z).norm.tsum_le_tsum (fun γ ↦ by by_cases hp : pred γ.out.1 <;> simp [term, hp]) hsumm_diag
  simpa [Real.norm_of_nonneg hM0] using (h1.trans h2).trans (hM z hz)

end Lib.HilbertGalois
