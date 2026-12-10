module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
public import Lib.HilbertGalois.Quaternion.QuadTwistedAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanPoincareCusp
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.GL2CharProjTwist
import Lib.HilbertGalois.Quaternion.QuadCentralUnitParity
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedKernel
import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Lib.HilbertModularForms.Petersson.Integrability
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Twisted Siegel compact bound and spectral truncated convergence
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

section WeightedBound

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private noncomputable def gl2PlusQuotEquiv_qtb (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c' : NarrowClassGroup F) :
    (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) × projGamma P 𝔫 c' ≃ GL2PlusQuot 𝔫 :=
  let toGL2P : Gamma P 𝔫 c' → GL2Plus F := fun γ ↦ ⟨γ.1, ((mem_Gamma_iff P 𝔫 c').mp γ.2).1⟩
  Equiv.ofBijective (fun p ↦ QuotientGroup.mk (p.1.out * toGL2P p.2.out))
    ⟨fun ⟨q₁, δ₁⟩ ⟨q₂, δ₂⟩ h ↦ by
      have hz := QuotientGroup.eq.mp h
      have hH : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := by
        rw [show (q₁.out⁻¹ * q₂.out : GL2Plus F) = toGL2P δ₁.out *
            ((q₁.out * toGL2P δ₁.out)⁻¹ * (q₂.out * toGL2P δ₂.out)) * (toGL2P δ₂.out)⁻¹ by group]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ δ₁.out.2 (gl2CenterUnitsIn_le_Gamma P 𝔫 c' hz)) (Subgroup.inv_mem _ δ₂.out.2)
      have hq := (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hH).trans (QuotientGroup.out_eq' q₂))
      subst hq; exact Prod.ext rfl ((QuotientGroup.out_eq' δ₁).symm.trans ((QuotientGroup.eq.mpr (by
        simpa [Subgroup.mem_subgroupOf, toGL2P] using hz)).trans (QuotientGroup.out_eq' δ₂))),
     fun γ ↦ by
      let q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := QuotientGroup.mk γ.out
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((Gamma P 𝔫 c').subgroupOf (GL2Plus F)) γ.out
      have hδ_mem : (q₀.out⁻¹ * γ.out).1 ∈ Gamma P 𝔫 c' := by
        rw [show (q₀.out⁻¹ * γ.out : GL2Plus F) = u⁻¹ by
          apply Subtype.ext; change (q₀.out.1)⁻¹ * γ.out.1 = u.1⁻¹; rw [congrArg Subtype.val hu]; simp]
        exact (Gamma P 𝔫 c').inv_mem u.2
      let δ : projGamma P 𝔫 c' := QuotientGroup.mk ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c')) ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      refine ⟨(q₀, δ), ?_⟩; conv_rhs => rw [← QuotientGroup.out_eq' γ]
      apply QuotientGroup.eq.mpr; change ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 ∈ gl2CenterUnitsIn 𝔫
      rw [show ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 = a.1.1⁻¹ by
        have h1 : δ.out.1 = (q₀.out⁻¹ * γ.out).1 * a.1.1 := congrArg (fun x : Gamma P 𝔫 c' ↦ x.1) ha
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, toGL2P]; rw [h1]; simp [mul_assoc]]
      exact (gl2CenterUnitsIn 𝔫).inv_mem a.2⟩

omit [IsTotallyReal F] in
private lemma gl2CenterUnitsIn_props_qtb {𝔫 : (Ideal (𝓞 F))⁰} {a : GL (Fin 2) F}
    (ha : a ∈ gl2CenterUnitsIn 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    a ∈ Subgroup.center (GL (Fin 2) F) ∧ diagEmb a * g = g * diagEmb a ∧ diagEmb a ∈ K1 𝔫 := by
  obtain ⟨⟨α, rfl⟩, haK⟩ := ha
  exact ⟨Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]),
    Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]), haK⟩

private lemma norm_automorphyFactor_mul_prodIm_qtb (k : ℕ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    ‖automorphyFactor (k : ℤ) γ w‖ * (prodIm w) ^ ((k : ℝ) / 2) = (prodIm (γ • w)) ^ ((k : ℝ) / 2) := by
  have h1 : ‖automorphyFactor (k : ℤ) γ w‖ ^ 2 * (prodIm w) ^ k = (prodIm (γ • w)) ^ k := by
    apply Complex.ofReal_injective
    have hcsq : ((‖automorphyFactor (k : ℤ) γ w‖ ^ 2 : ℝ) : ℂ) = automorphyFactor (k : ℤ) γ w * conj (automorphyFactor (k : ℤ) γ w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hcsq, Complex.ofReal_pow, Complex.ofReal_pow, prodIm_smul_eq k hγ w]
  have hp2 (x : ℝ) (hx : 0 ≤ x) : (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_im_pos w).le _)) (Real.rpow_nonneg (prod_im_pos _).le _)).mp ?_
  rw [mul_pow, hp2 _ (prod_im_pos w).le, hp2 _ (prod_im_pos _).le]; exact h1

private lemma gl2PlusQuotEquiv_term_norm_qtb (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c c' : NarrowClassGroup F)
    (z w : HilbertHalfSpace F) (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) (δ : projGamma P 𝔫 c') :
    ‖φ ((componentRep P c)⁻¹ * diagEmb (gl2PlusQuotEquiv_qtb P 𝔫 c' (q₀, δ)).out.1 * componentRep P c') *
      bergmanKernel F k z ((gl2PlusQuotEquiv_qtb P 𝔫 c' (q₀, δ)).out.1 • w) *
      conj (automorphyFactor (k : ℤ) (gl2PlusQuotEquiv_qtb P 𝔫 c' (q₀, δ)).out.1 w)‖ =
      ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
        (‖bergmanKernel F k (δ⁻¹ • (q₀.out.1⁻¹ • z)) w‖ * (prodIm (δ⁻¹ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2) * (prodIm z) ^ (-((k : ℝ) / 2))) := by
  let γ := gl2PlusQuotEquiv_qtb P 𝔫 c' (q₀, δ); have hδ_pos : δ.out.1 ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c').mp δ.out.2).1
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) (q₀.out * ⟨δ.out.1, hδ_pos⟩)
  obtain ⟨ha_cent, ha_comm, haK⟩ := gl2CenterUnitsIn_props_qtb a.2 (componentRep P c')
  change a.1.1 ∈ Subgroup.center (GL (Fin 2) F) at ha_cent
  change diagEmb a.1.1 * componentRep P c' = componentRep P c' * diagEmb a.1.1 at ha_comm; change diagEmb a.1.1 ∈ K1 𝔫 at haK
  have ha' : γ.out.1 = q₀.out.1 * δ.out.1 * a.1.1 := congrArg Subtype.val ha
  have hφ_eq : φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') = φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') := by
    obtain ⟨_, u, hu, hconj⟩ := δ.out.2
    have hmul : diagEmb δ.out.1 * componentRep P c' = componentRep P c' * u := by
      rw [← show componentRep P c' * u * (componentRep P c')⁻¹ = diagEmb δ.out.1 from hconj, mul_assoc, inv_mul_cancel, mul_one]
    have hEq : (componentRep P c)⁻¹ * (diagEmb q₀.out.1 * diagEmb δ.out.1 * diagEmb a.1.1) * componentRep P c' =
        ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') * u * diagEmb a.1.1 := by
      simp only [mul_assoc]; rw [ha_comm, ← mul_assoc (diagEmb δ.out.1), hmul]; simp only [mul_assoc]
    rw [ha', map_mul, map_mul, hEq, hφ.2.1 _ haK, hφ.2.1 u hu]
  have hγinv : γ.out.1⁻¹ • z = δ⁻¹ • (q₀.out.1⁻¹ • z) := by
    rw [(projGamma_smul_val P 𝔫 c' δ (q₀.out.1⁻¹ • z)).2, ha', mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
      smul_eq_self_of_mem_center ((Subgroup.center _).inv_mem ha_cent)]
  have hpz : 0 < prodIm z := prod_im_pos z
  have hzn : (prodIm z) ^ ((k : ℝ) / 2) * (prodIm z) ^ (-((k : ℝ) / 2)) = 1 := by rw [← Real.rpow_add hpz, add_neg_cancel, Real.rpow_zero]
  have hsm := congrArg norm (bergmanKernel_smul k γ.out.2 (γ.out.1⁻¹ • z) w); rw [smul_inv_smul] at hsm
  have hnb : ‖bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖ * (prodIm z) ^ ((k : ℝ) / 2) =
      ‖bergmanKernel F k (γ.out.1⁻¹ • z) w‖ * (prodIm (γ.out.1⁻¹ • z)) ^ ((k : ℝ) / 2) := by
    have hmul : ‖bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖ *
        ‖automorphyFactor (k : ℤ) γ.out.1 (γ.out.1⁻¹ • z)‖ = ‖bergmanKernel F k (γ.out.1⁻¹ • z) w‖ := by simp only [norm_mul] at hsm ⊢; linarith
    have h2 := congrArg (· * (prodIm (γ.out.1⁻¹ • z)) ^ ((k : ℝ) / 2)) hmul
    rwa [mul_assoc, norm_automorphyFactor_mul_prodIm_qtb k γ.out.2 (γ.out.1⁻¹ • z), smul_inv_smul] at h2
  rw [mul_assoc, norm_mul, hφ_eq]; congr 1; rw [← hγinv, ← hnb, mul_assoc, hzn, mul_one]

omit [IsTotallyReal F] in
private lemma finite_supp_coset_qtb (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c c' : NarrowClassGroup F) :
    Set.Finite {q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) | φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') ≠ 0} := by
  let f : (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 :=
    fun q₀ ↦ QuotientGroup.mk ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hmem : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := by
      refine Subgroup.mem_subgroupOf.mpr ⟨(GL2Plus F).mul_mem ((GL2Plus F).inv_mem q₁.out.2) q₂.out.2, _, QuotientGroup.eq.mp h, ?_⟩
      rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group
    exact (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (QuotientGroup.out_eq' q₂))
  refine (hφ.2.2.preimage hf_inj.injOn).subset fun q₀ hq₀ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
  change (f q₀).out = _ at hk₀; simpa [hk₀, hφ.2.1 k₀ k₀.2] using hq₀

private lemma bergmanPoincareKernel_weighted_bound_on_qtb (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c c' : NarrowClassGroup F) {K : Set (HilbertHalfSpace F)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ w : HilbertHalfSpace F,
      (∑' γ : GL2PlusQuot 𝔫, ‖φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
          bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)‖) * (prodIm z) ^ ((k : ℝ) / 2) * (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
  let eGL := gl2PlusQuotEquiv_qtb P 𝔫 c'; have hsupp := finite_supp_coset_qtb P 𝔫 hφ c c'; let S₀ := hsupp.toFinset
  have hK_all : IsCompact (⋃ q₀ ∈ S₀, (fun z : HilbertHalfSpace F ↦ q₀.out.1⁻¹ • z) '' K) :=
    S₀.finite_toSet.isCompact_biUnion fun q₀ _ ↦ hK.image (continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ q₀.out.1⁻¹)).comp (continuous_apply τ))
  obtain ⟨_, M_all, hM_all0, hM_all⟩ := sum_bergmanKernel_pGamma_bound P hk 𝔫 c' hK_all
  refine ⟨(∑ q₀ ∈ S₀, ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖) * M_all,
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM_all0, fun z hz w ↦ ?_⟩
  have hsumm : Summable fun p ↦ ‖φ ((componentRep P c)⁻¹ * diagEmb (eGL p).out.1 * componentRep P c') *
      bergmanKernel F k z ((eGL p).out.1 • w) * conj (automorphyFactor (k : ℤ) (eGL p).out.1 w)‖ :=
    (eGL.summable_iff).mpr (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c' z w)
  rw [← eGL.tsum_eq, hsumm.tsum_prod' (fun q₀ ↦ hsumm.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2))]
  dsimp only [eGL]
  rw [tsum_eq_sum (s := S₀) fun q₀ hq₀ ↦ by
      have h0 : φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') = 0 := not_not.mp fun hne ↦ hq₀ (hsupp.mem_toFinset.mpr hne)
      simp_rw [gl2PlusQuotEquiv_term_norm_qtb P k 𝔫 hφ c c' z w q₀, h0, norm_zero, zero_mul, tsum_zero], Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun q₀ hq₀ ↦ ?_
  have h_inv := (Equiv.inv (projGamma P 𝔫 c')).tsum_eq (fun δ ↦ ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ * (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2))
  change (∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ⁻¹ • (q₀.out.1⁻¹ • z)) w‖ * (prodIm (δ⁻¹ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) = _ at h_inv
  simp_rw [gl2PlusQuotEquiv_term_norm_qtb P k 𝔫 hφ c c' z w q₀, tsum_mul_left, tsum_mul_right, h_inv]
  have hpz : 0 < prodIm z := prod_im_pos z
  have hzn : (prodIm z) ^ (-((k : ℝ) / 2)) * (prodIm z) ^ ((k : ℝ) / 2) = 1 := by rw [← Real.rpow_add hpz, neg_add_cancel, Real.rpow_zero]
  calc ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
        ((∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ * (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) *
          (prodIm z) ^ (-((k : ℝ) / 2))) * (prodIm z) ^ ((k : ℝ) / 2) * (prodIm w) ^ ((k : ℝ) / 2)
      = ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ *
          (((∑' δ : projGamma P 𝔫 c', ‖bergmanKernel F k (δ • (q₀.out.1⁻¹ • z)) w‖ * (prodIm (δ • (q₀.out.1⁻¹ • z))) ^ ((k : ℝ) / 2)) *
            ((prodIm z) ^ (-((k : ℝ) / 2)) * (prodIm z) ^ ((k : ℝ) / 2))) * (prodIm w) ^ ((k : ℝ) / 2)) := by ring
    _ ≤ ‖φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')‖ * M_all := by
        rw [hzn, mul_one]; exact mul_le_mul_of_nonneg_left (hM_all (q₀.out.1⁻¹ • z) (Set.mem_biUnion hq₀ ⟨z, hz, rfl⟩) w) (norm_nonneg _)

end WeightedBound

section TwistedBounds

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- Uniform bound on `∑' y, ‖quadTwistedTerm ... y z‖` over `siegelTruncSet P₀ c T`. -/
theorem quadTwistedTerm_norm_bound_siegelTruncSet
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d)) (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ siegelTruncSet P₀ c T,
      (∑' y : QuadTwistedQuot F d 𝔫, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖) ≤ C := by
  obtain ⟨K, hK_cpt, hK_cov⟩ := exists_compact_cover_siegelTruncSet P₀ (quadExtLevel F d 𝔫) c T
  set h := quadSigmaGL2Adele F d (componentRep P₀ c); set γ₀ := twistGamma P₀ (quadExtLevel F d 𝔫) h; set c' := twistComponent P₀ (quadExtLevel F d 𝔫) h
  obtain ⟨hγ₀, u, hu, hh⟩ := twistGamma_spec P₀ (quadExtLevel F d 𝔫) h
  change γ₀ ∈ GL2Plus (quadExtField F d) at hγ₀; change h = diagEmb γ₀ * componentRep P₀ c' * u at hh
  have hK'_cpt : IsCompact ((fun z ↦ γ₀⁻¹ • quadSigmaHalfSpace F d z) '' K) :=
    hK_cpt.image ((continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ γ₀⁻¹)).comp (continuous_apply τ)).comp
      (continuous_pi fun w ↦ continuous_apply (quadSigmaInfPlace F d w)))
  obtain ⟨M, hM0, hM⟩ := bergmanPoincareKernel_weighted_bound_on_qtb P₀ hk (quadExtLevel F d 𝔫) hφ c' c hK'_cpt
  refine ⟨M, hM0, fun z hz ↦ ?_⟩; obtain ⟨q, hqz⟩ := hK_cov z hz; let z' := q • z
  have hq_tsum : ∑' y : QuadTwistedQuot F d 𝔫, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ =
      ∑' y : QuadTwistedQuot F d 𝔫, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z'‖ :=
    (tsum_congr fun y ↦ congrArg norm (quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c q y z).symm).trans
      ((MulAction.toPerm q : Equiv.Perm (QuadTwistedQuot F d 𝔫)).tsum_eq (fun y ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z'‖))
  let H := (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)); let g₀ : GL2Plus (quadExtField F d) := ⟨γ₀, hγ₀⟩
  have hterm_rw (y : GL2PlusQuot (quadExtLevel F d 𝔫)) :
      ‖quadTwistedTerm F P₀ k φ c ((MulAction.toPerm g₀ : Equiv.Perm _) y).out.1 z'‖ =
        ‖φ ((componentRep P₀ c')⁻¹ * diagEmb y.out.1 * componentRep P₀ c) *
          bergmanKernel (quadExtField F d) k (γ₀⁻¹ • quadSigmaHalfSpace F d z') (y.out.1 • z') * conj (automorphyFactor (k : ℤ) y.out.1 z')‖ *
          (prodIm (γ₀⁻¹ • quadSigmaHalfSpace F d z')) ^ ((k : ℝ) / 2) * (prodIm z') ^ ((k : ℝ) / 2) := by
    obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul H (g₀ * y.out)
    have hy : (MulAction.toPerm g₀ : Equiv.Perm (GL2Plus (quadExtField F d) ⧸ H)) y = QuotientGroup.mk (g₀ * y.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' y]
      rfl
    have hγ : γ₀ * y.out.1 ∈ GL2Plus (quadExtField F d) := mul_mem hγ₀ y.out.2
    have hcoe : ((g₀ * y.out * (ζ : GL2Plus (quadExtField F d)) : GL2Plus _) : GL (Fin 2) (quadExtField F d)) = γ₀ * y.out.1 * ζ.1.1 := rfl
    have hφ' : φ ((componentRep P₀ c')⁻¹ * diagEmb y.out.1 * componentRep P₀ c) = φ (h⁻¹ * diagEmb (γ₀ * y.out.1) * componentRep P₀ c) := by
      rw [show h⁻¹ * diagEmb (γ₀ * y.out.1) * componentRep P₀ c = u⁻¹ * ((componentRep P₀ c')⁻¹ * diagEmb y.out.1 * componentRep P₀ c) by rw [hh, map_mul]; group]
      exact (hφ.1 u⁻¹ ((K1 (quadExtLevel F d 𝔫)).inv_mem hu) _).symm
    have hB := bergmanKernel_smul k (inv_mem hγ₀) (quadSigmaHalfSpace F d z') ((γ₀ * y.out.1) • z')
    have hpow : ‖((prodIm z' : ℝ) : ℂ) ^ k‖ = (prodIm z') ^ ((k : ℝ) / 2) * (prodIm z') ^ ((k : ℝ) / 2) := by
      have hpos : 0 < prodIm z' := prod_im_pos z'
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← Real.rpow_add hpos, add_halves, Real.rpow_natCast]
    have hpi_norm : ‖automorphyFactor (k : ℤ) γ₀⁻¹ (quadSigmaHalfSpace F d z')‖ * (prodIm z') ^ ((k : ℝ) / 2) =
        (prodIm (γ₀⁻¹ • quadSigmaHalfSpace F d z')) ^ ((k : ℝ) / 2) := by
      rw [← prodIm_quadSigmaHalfSpace F hσ z']; exact norm_automorphyFactor_mul_prodIm_qtb k (inv_mem hγ₀) (quadSigmaHalfSpace F d z')
    have haut_mul : automorphyFactor (k : ℤ) y.out.1 z' =
        automorphyFactor (k : ℤ) γ₀⁻¹ ((γ₀ * y.out.1) • z') * automorphyFactor (k : ℤ) (γ₀ * y.out.1) z' := by
      simpa [slash, mul_comm] using congrFun (slash_mul (k : ℤ) (inv_mem hγ₀) hγ (fun _ ↦ (1 : ℂ))) z'
    have hprod_eq : quadTwistedTerm F P₀ k φ c ((MulAction.toPerm g₀ : Equiv.Perm _) y).out.1 z' =
        automorphyFactor (k : ℤ) γ₀⁻¹ (quadSigmaHalfSpace F d z') * (φ ((componentRep P₀ c')⁻¹ * diagEmb y.out.1 * componentRep P₀ c) *
          bergmanKernel (quadExtField F d) k (γ₀⁻¹ • quadSigmaHalfSpace F d z') (y.out.1 • z') * conj (automorphyFactor (k : ℤ) y.out.1 z')) * ((prodIm z') ^ k : ℂ) := by
      rw [hy, hζ, hcoe, quadTwistedTerm, bergmanTranslateTerm_mul_center P₀ (quadExtLevel F d 𝔫) hZ₀ hφ h c _ z' hγ (Subgroup.mem_subgroupOf.mp ζ.2),
        bergmanTranslateTerm, ← hφ', ← hB, show (y.out.1 : GL (Fin 2) (quadExtField F d)) • z' = γ₀⁻¹ • (γ₀ * y.out.1) • z' by rw [mul_smul, inv_smul_smul],
        haut_mul, map_mul]; ring
    rw [hprod_eq, norm_mul, norm_mul, hpow]
    calc _ = ‖φ ((componentRep P₀ c')⁻¹ * diagEmb y.out.1 * componentRep P₀ c) * bergmanKernel (quadExtField F d) k (γ₀⁻¹ • quadSigmaHalfSpace F d z') (y.out.1 • z') *
            conj (automorphyFactor (k : ℤ) y.out.1 z')‖ * (‖automorphyFactor (k : ℤ) γ₀⁻¹ (quadSigmaHalfSpace F d z')‖ * (prodIm z') ^ ((k : ℝ) / 2)) * (prodIm z') ^ ((k : ℝ) / 2) := by ring
      _ = _ := by rw [hpi_norm]
  rw [hq_tsum]; change ∑' y : GL2PlusQuot (quadExtLevel F d 𝔫), ‖quadTwistedTerm F P₀ k φ c y.out.1 z'‖ ≤ M
  rw [← (MulAction.toPerm g₀ : Equiv.Perm (GL2PlusQuot (quadExtLevel F d 𝔫))).tsum_eq (fun y ↦ ‖quadTwistedTerm F P₀ k φ c y.out.1 z'‖)]
  simp_rw [hterm_rw, tsum_mul_right]; exact hM (γ₀⁻¹ • quadSigmaHalfSpace F d z') ⟨z', hqz, rfl⟩ z'

private lemma continuous_quadTwistedTerm_qtb (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d)) (γ : GL (Fin 2) (quadExtField F d)) :
    Continuous (quadTwistedTerm F P₀ k φ c γ) := by
  have hcoe : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ (z τ : ℂ) := fun τ ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply τ)
  have hsmul : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ ((γ • z) τ : ℂ) := fun τ ↦ by
    have : (fun z : HilbertHalfSpace (quadExtField F d) ↦ ((γ • z) τ : ℂ)) = fun z ↦ ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) := funext fun z ↦ by rw [HilbertModularForms.smul_apply]
    rw [this]; exact UpperHalfPlane.continuous_coe.comp ((continuous_const_smul _).comp (continuous_apply τ))
  have hbf : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ bergmanFactor1D k (quadSigmaHalfSpace F d z τ) ((γ • z) τ) := fun τ ↦
    Continuous.zpow₀ (((hcoe (quadSigmaInfPlace F d τ)).sub (Complex.continuous_conj.comp (hsmul τ))).div_const _) _
      fun z ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hden : ∀ τ, Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) := fun τ ↦
    Continuous.zpow₀ ((continuous_const.mul (hcoe τ)).add continuous_const) _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have him : Continuous (prodIm (F := quadExtField F d)) := by unfold prodIm; fun_prop
  have hbk : Continuous fun z ↦ bergmanKernel (quadExtField F d) k (quadSigmaHalfSpace F d z) (γ • z) := by unfold bergmanKernel; fun_prop
  have haut : Continuous fun z ↦ automorphyFactor (k : ℤ) γ z := by unfold automorphyFactor; fun_prop
  unfold quadTwistedTerm bergmanTranslateTerm
  exact ((continuous_const.mul hbk).mul (Complex.continuous_conj.comp haut)).mul ((Complex.continuous_ofReal.comp him).pow k)

/-- Finiteness of the termwise `lintegral` of `‖quadTwistedTerm‖ₑ` on `siegelTruncSet P₀ c T`. -/
theorem tsum_lintegral_quadTwistedTerm_siegelTruncSet_lt_top
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d)) (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (T : ℝ) :
    ∑' y : QuadTwistedQuot F d 𝔫,
      ∫⁻ z in siegelTruncSet P₀ c T, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ
        ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) < ⊤ := by
  have : IsFiniteMeasure (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) :=
    isFiniteMeasure_quotMeasureAt (isOpen_level1 (quadExtField F d) (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadExtLevel F d 𝔫).2))
      (isCompact_level1 (quadExtField F d) (quadExtLevel F d 𝔫).1) (componentRep P₀ c)
  obtain ⟨C, _, hC⟩ := quadTwistedTerm_norm_bound_siegelTruncSet F hσ P₀ hk 𝔫 hZ₀ hφ c T
  rw [← lintegral_tsum fun y ↦ (continuous_quadTwistedTerm_qtb F P₀ k φ c _).measurable.eNorm.aemeasurable]
  have hpt : ∀ z ∈ siegelTruncSet P₀ c T, ∑' y : QuadTwistedQuot F d 𝔫,
        ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ ≤ ENNReal.ofReal C := fun z hz ↦ by
    simp_rw [← ofReal_norm]; rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]; apply ENNReal.ofReal_le_ofReal
    obtain ⟨hγ₀, _, hu, hh⟩ := twistGamma_spec P₀ (quadExtLevel F d 𝔫) (quadSigmaGL2Adele F d (componentRep P₀ c))
    have hsumm : Summable fun y : QuadTwistedQuot F d 𝔫 ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ := by
      refine ((summable_bergmanTranslateTerm_norm P₀ hk (quadExtLevel F d 𝔫) hZ₀ hφ c _ hγ₀ hu hh (quadSigmaHalfSpace F d z) z).mul_right ((prodIm z) ^ k)).congr fun y ↦ ?_
      change ‖bergmanTranslateTerm _ _ _ _ _ _ _ (Quotient.out y).1‖ * _ = ‖bergmanTranslateTerm _ _ _ _ _ _ _ (Quotient.out y).1 * ((prodIm z : ℝ) : ℂ) ^ k‖
      have hpos : 0 < prodIm z := prod_im_pos z
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (hsumm.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)).trans (hC z hz)
  calc ∫⁻ z in siegelTruncSet P₀ c T, ∑' y : QuadTwistedQuot F d 𝔫, ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)
      ≤ ∫⁻ _ in siegelTruncSet P₀ c T, ENNReal.ofReal C ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) := setLIntegral_mono_ae' (measurableSet_siegelTruncSet P₀ c T) (ae_of_all _ hpt)
    _ ≤ ENNReal.ofReal C * (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) Set.univ := by rw [setLIntegral_const]; exact mul_le_mul_right (measure_mono (Set.subset_univ _)) _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end TwistedBounds

section SpectralConvergence

/-- Integrability of `bergmanTwistedDiag ... * (prodIm z)^k` on `hilbertQuotMeasure P 𝔫 c`. -/
theorem integrable_bergmanTwistedDiag {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (τ : HilbertHalfSpace F → HilbertHalfSpace F) (θ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (R : AdelicFn F →ₗ[ℂ] AdelicFn F) (hR : ∀ f z g, R f z g = f (τ z) (θ g))
    (hRT : ∀ f ∈ CuspForms (k : ℤ) (K1 𝔫), (R.comp (gl2ConvLin (K1 𝔫) hφ)) f ∈ CuspForms (k : ℤ) (K1 𝔫))
    (c : NarrowClassGroup F) :
    Integrable (fun z ↦ bergmanTwistedDiag P k 𝔫 φ τ θ c z * ((prodIm z) ^ k : ℂ)) (hilbertQuotMeasure P 𝔫 c) := by
  classical
  let W := CuspForms (F := F) (k : ℤ) (K1 𝔫)
  let : NormedAddCommGroup W := (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toCore
  let A : Module.End ℂ W := (R.comp (gl2ConvLin (K1 𝔫) hφ)).restrict hRT
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  have hker (z : HilbertHalfSpace F) : bergmanTwistedDiag P k 𝔫 φ τ θ c z * ((prodIm z) ^ k : ℂ) =
      ∑ i, peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c) := by
    set γ := twistGamma P 𝔫 (θ (componentRep P c)) with hγdef; set c' := twistComponent P 𝔫 (θ (componentRep P c)) with hc'def
    set z' : HilbertHalfSpace F := γ⁻¹ • τ z with hz'def
    let g : W := ⟨poincareAdelicAdj P k 𝔫 φ c' z', poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c' z'⟩
    let ev : W →ₗ[ℂ] ℂ := ⟨⟨fun f ↦ f.1 z (componentRep P c), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hg_expand : g.1 z (componentRep P c) = ∑ i, inner ℂ (b i) g * (b i).1 z (componentRep P c) := by
      simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul] using congrArg ev (b.sum_repr' g).symm
    have hval (i : Fin (Module.finrank ℂ W)) : (A (b i)).1 z (componentRep P c) = automorphyFactor (k : ℤ) γ⁻¹ (τ z) * inner ℂ g (b i) := by
      have hinner : inner ℂ g (b i) = gl2ConvOp (K1 𝔫) φ (b i).1 z' (componentRep P c') := peterssonInner_poincareAdelicAdj P hk 𝔫 hZ hφ c' z' (b i).2
      rw [hinner]; change R (gl2ConvOp (K1 𝔫) φ (b i).1) z (componentRep P c) = _
      rw [hR, cuspForm_apply_twist P 𝔫 (gl2ConvOp_mem_cuspForms hφ (b i).2) (θ (componentRep P c)) (τ z)]
    have hcomp : bergmanPoincareKernel P k 𝔫 φ c' c z' z = ∑ i, inner ℂ g (b i) * conj ((b i).1 z (componentRep P c)) := by
      rw [show bergmanPoincareKernel P k 𝔫 φ c' c z' z = conj (g.1 z (componentRep P c)) from by
          simp [g, poincareAdelicAdj_component P hk 𝔫 hZ hφ c' c z' z], hg_expand, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, inner_conj_symm]
    rw [bergmanTwistedDiag, ← hγdef, ← hc'def, ← hz'def, hcomp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [peterssonIntegrand, hval i]; simp only [prodIm, zpow_natCast, Complex.ofReal_pow]; ring
  have hint (i : Fin (Module.finrank ℂ W)) :
      Integrable (fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c)) (hilbertQuotMeasure P 𝔫 c) :=
    integrable_peterssonIntegrand_quotMeasureAt (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
      (isCompact_level1 F 𝔫.1) (b i).2 (A (b i)).2 (componentRep P c)
  suffices ∀ s : Finset (Fin (Module.finrank ℂ W)),
      Integrable (fun z ↦ ∑ i ∈ s, peterssonIntegrand (k : ℤ) (b i).1 (A (b i)).1 z (componentRep P c)) (hilbertQuotMeasure P 𝔫 c) from
    (this Finset.univ).congr (ae_of_all _ fun z ↦ (hker z).symm)
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact (hint i).add ih

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Spectral-side truncated convergence**: the truncated integrals of the twisted diagonal kernel
over `siegelTruncSet P₀ c T` converge as `T → ∞` to `Tr(σ ∘ T_{φ₀} | S_k(𝔫₀, χ₀))`. -/
theorem tendsto_truncated_quadTwisted_spectral {d k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) → idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    (P₀ : PolarizationData (quadExtField F d))
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup (quadExtField F d),
        ∫ z in siegelTruncSet P₀ c T,
          (∑' γ : GL2Plus (quadExtField F d) ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
            bergmanTranslateTerm P₀ k (gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀)
              (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z γ.out.1) * ((prodIm z) ^ k : ℂ)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
      atTop
      (nhds (LinearMap.trace ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
        (((quadSigmaAction F d).restrict (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) *
         ((gl2ConvLin (K1 (quadExtLevel F d 𝔫)) hφ₀).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ₀ hf))))) := by
  let ψ := quadExtChar F d 𝔫 χ; let φ := gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) ψ rep₀) φ₀
  have hZ₀ := fun ε hε ↦ quadExt_centralUnit_parity F (d := d) (k := k) h2 hσ 𝔫 hZ ε hε
  have hconv : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ := isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn (quadExtLevel F d 𝔫) ψ rep₀) hφ₀
  rw [quad_twisted_trace_eq_integral_tsum F hd h2 hσ hk3 𝔫 hZ χ rep₀ hrep₀ P₀ hφ₀]
  let _ : Fintype (NarrowClassGroup (quadExtField F d)) := Fintype.ofFinite _; simp_rw [tsum_fintype]
  let g (c : NarrowClassGroup (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
    (∑' γ : GL2Plus (quadExtField F d) ⧸ (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d)),
      bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z γ.out.1) * ((prodIm z) ^ k : ℂ)
  have htend (c : NarrowClassGroup (quadExtField F d)) :
      Tendsto (fun T : ℝ ↦ ∫ z in siegelTruncSet P₀ c T, g c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
        atTop (nhds (∫ z, g c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))) := by
    have hg_int : Integrable (g c) (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) :=
      (integrable_bergmanTwistedDiag P₀ hk3 (quadExtLevel F d 𝔫) hZ₀ hconv (quadSigmaHalfSpace F d) (quadSigmaGL2Adele F d)
        (quadSigmaAction F d) (fun _ _ _ ↦ rfl) (fun _ hf ↦ CuspFormsChar_le_CuspForms (k : ℤ) (quadExtLevel F d 𝔫) ψ
          (quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ (gl2ConvOp_charProj_conv_mem_cuspFormsChar ψ rep₀ hrep₀ hφ₀ hf))) c).congr
        (ae_of_all _ fun z ↦ by simp only [g, bergmanTwistedDiag_eq_tsum P₀ (quadExtLevel F d 𝔫) hZ₀ hconv])
    have htend_ind : Tendsto (fun T : ℝ ↦ ∫ z, (siegelTruncSet P₀ c T).indicator (g c) z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
        atTop (nhds (∫ z, g c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g c z‖)
        (Eventually.of_forall fun T ↦ hg_int.aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P₀ c T))
        (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ by by_cases hz : z ∈ siegelTruncSet P₀ c T <;> simp [hz])
        hg_int.norm (ae_of_all _ fun z ↦ ?_)
      obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P₀ c z
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨T₀, fun T hT ↦ (Set.indicator_of_mem (hT₀ T hT) (g c)).symm⟩)
    exact htend_ind.congr fun T ↦ integral_indicator (measurableSet_siegelTruncSet P₀ c T)
  suffices ∀ s : Finset (NarrowClassGroup (quadExtField F d)),
      Tendsto (fun T : ℝ ↦ ∑ c ∈ s, ∫ z in siegelTruncSet P₀ c T, g c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))
        atTop (nhds (∑ c ∈ s, ∫ z, g c z ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c))) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih => simp_rw [Finset.sum_insert hc]; exact (htend c).add ih

end SpectralConvergence

end Lib.HilbertGalois
