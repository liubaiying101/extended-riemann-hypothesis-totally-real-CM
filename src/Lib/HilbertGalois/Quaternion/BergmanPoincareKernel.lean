module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
import Lib.HilbertGalois.Quaternion.BergmanKernel
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bergman Poincaré kernel integral representation of `gl2ConvOp`

Built on `HilbertQuotMeasure.orbitMeasure_unfold_hilbertHalfSpace`:
* `gl2ConvOp_eq_bergman_integral`: integral-operator representation of `gl2ConvOp` on `CuspForms`
  via the Poincaré-averaged Bergman kernel `bergmanPoincareKernel`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma gl2CenterUnitsIn_le_Gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : gl2CenterUnitsIn 𝔫 ≤ Gamma P 𝔫 c := by
  rintro x ⟨⟨a, rfl⟩, haK⟩
  refine ⟨?_, diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a), haK, ?_⟩
  · change Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ GL2Plus F
    rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]
    exact NumberField.isTotallyPositive_sq a.ne_zero
  · have hcomm : componentRep P c * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
        diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * componentRep P c := by
      apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, hcomm,
      mul_inv_cancel_right]

lemma measurePreserving_gl2_hilbertHalfSpace (γ : GL (Fin 2) F) :
    MeasurePreserving (fun z : HilbertHalfSpace F ↦ γ • z) volume volume :=
  measurePreserving_smul_PGL2 (pgl2Mk γ)

lemma automorphyFactor_gl2CenterUnitsIn (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {a : GL (Fin 2) F} (ha : a ∈ gl2CenterUnitsIn 𝔫) (w : HilbertHalfSpace F) :
    automorphyFactor (k : ℤ) a w = 1 := by
  obtain ⟨⟨α, rfl⟩, haK⟩ := ha
  have hK' := (mem_level1_iff (K := F) (N := 𝔫.1)).mp haK
  have hK_inv := (mem_level1_iff (K := F) (N := 𝔫.1)).mp ((K1 𝔫).inv_mem haK)
  have hα_inv_int : algebraMap F 𝔸ᶠ[𝓞 F, F] ((α⁻¹ : Fˣ) : F) ∈ integralAdeles (𝓞 F) F := by
    have h1 := hK_inv.1 0 0
    rwa [← map_inv, show (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ from inv_eq_of_mul_eq_one_left (by ext i j; simp)] at h1
  obtain ⟨r₁, hr₁⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F) _).mp (hK'.1 0 0)
  obtain ⟨r₂, hr₂⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F) _).mp hα_inv_int
  let ε : (𝓞 F)ˣ := Units.mk r₁ r₂ (IsFractionRing.injective (𝓞 F) F (by rw [map_mul, hr₁, hr₂]; simp))
    (IsFractionRing.injective (𝓞 F) F (by rw [map_mul, hr₂, hr₁]; simp))
  have hε_eq : Units.map (algebraMap (𝓞 F) F).toMonoidHom ε = α := Units.ext hr₁
  have hε_K1 : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 := by
    have haK' : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) ∈ K1 𝔫 := haK
    convert haK' using 1; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [scalarGL, diagEmb, ← hε_eq, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  rw [automorphyFactor_scalar]
  rcases hZ ε hε_K1 with hpos | heven
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rwa [← hε_eq]) h]
  · split_ifs; · rfl
    simpa [Int.cast_natCast] using (Int.even_natCast k |>.mpr heven).neg_one_zpow (α := ℂ)

lemma prodIm_smul_eq (k : ℕ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    ((prodIm (γ • w)) ^ k : ℂ) =
      automorphyFactor (k : ℤ) γ w * conj (automorphyFactor (k : ℤ) γ w) * ((prodIm w) ^ k : ℂ) := by
  have hdet_pos := toGLReal_det_pos hγ
  have hdet_eq (τ : InfinitePlace F) : ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_eq τ ▸ hdet_pos τ
  have him : prodIm (γ • w) = (Algebra.norm ℚ (γ.det : F) : ℝ) * prodIm w /
      (∏ τ : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal τ γ) (w τ)‖) ^ 2 := by
    have hterm (τ : InfinitePlace F) : ((γ • w) τ).im = realEmb τ (γ.det : F) * (w τ).im /
        ‖UpperHalfPlane.denom (toGLReal τ γ) (w τ)‖ ^ 2 := by
      rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq,
        abs_of_pos (hdet_pos τ), hdet_eq τ, Complex.normSq_eq_norm_sq]
    simp only [prodIm, hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm, Finset.prod_pow]
  have hnorm_sq : automorphyFactor (k : ℤ) γ w * conj (automorphyFactor (k : ℤ) γ w) =
      (((Algebra.norm ℚ (γ.det : F) : ℝ) ^ k *
        ((∏ τ : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal τ γ) (w τ)‖) ^ (2 * k))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; congr 1
    simp only [automorphyFactor, detNormFactor, norm_mul, Complex.norm_real, norm_prod, norm_zpow,
      Finset.prod_zpow, abs_of_pos hnorm_pos]
    rw [mul_pow, Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_intCast, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2]
  rw [hnorm_sq, him, ← Complex.ofReal_pow, div_pow, mul_pow, ← pow_mul]
  push_cast; ring

private noncomputable def doubleCosetEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (Σ c' : NarrowClassGroup F, GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) ≃
      GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 :=
  Equiv.ofBijective
    (fun p ↦ QuotientGroup.mk ((componentRep P c)⁻¹ * diagEmb p.2.out.1 * componentRep P p.1))
    ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h ↦ by
      have hu := QuotientGroup.eq.mp h
      have heq : diagEmb q₂.out.1 * componentRep P c₂ = diagEmb q₁.out.1 * componentRep P c₁ *
          (((componentRep P c)⁻¹ * diagEmb q₁.out.1 * componentRep P c₁)⁻¹ *
            ((componentRep P c)⁻¹ * diagEmb q₂.out.1 * componentRep P c₂)) := by group
      have hc : c₁ = c₂ := (exists_eq_mul_componentRep_mul P 𝔫 (diagEmb q₂.out.1 * componentRep P c₂)).unique
        ⟨q₁.out.1, q₁.out.2, _, hu, heq⟩ ⟨q₂.out.1, q₂.out.2, 1, (K1 𝔫).one_mem, by simp⟩
      subst hc
      have hmemG : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c₁).subgroupOf (GL2Plus F) := by
        refine Subgroup.mem_subgroupOf.mpr ⟨(GL2Plus F).mul_mem ((GL2Plus F).inv_mem q₁.out.2) q₂.out.2, _, hu, ?_⟩
        rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, Subgroup.coe_mul,
          Subgroup.coe_inv, map_mul, map_inv]
        have h2 : diagEmb q₂.out.1 = diagEmb q₁.out.1 * componentRep P c₁ *
            (((componentRep P c)⁻¹ * diagEmb q₁.out.1 * componentRep P c₁)⁻¹ *
              ((componentRep P c)⁻¹ * diagEmb q₂.out.1 * componentRep P c₁)) * (componentRep P c₁)⁻¹ := by
          rw [← mul_inv_cancel_right (diagEmb q₂.out.1) (componentRep P c₁), heq]; group
        rw [h2]; group
      exact Sigma.ext rfl (heq_of_eq ((QuotientGroup.out_eq' q₁).symm.trans
        ((QuotientGroup.eq.mpr hmemG).trans (QuotientGroup.out_eq' q₂)))),
     fun r ↦ by
      obtain ⟨c', ⟨γ, hγ, u, hu, hrg⟩, -⟩ := exists_eq_mul_componentRep_mul P 𝔫 (componentRep P c * r.out)
      let q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := QuotientGroup.mk ⟨γ, hγ⟩
      refine ⟨⟨c', q₀⟩, ?_⟩
      obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul ((Gamma P 𝔫 c').subgroupOf (GL2Plus F)) ⟨γ, hγ⟩
      obtain ⟨_, u₀, hu₀, hδ_eq⟩ := Subgroup.mem_subgroupOf.mp δ.2
      rw [← QuotientGroup.out_eq' r]; apply QuotientGroup.eq.mpr
      have hr : r.out = (componentRep P c)⁻¹ * diagEmb γ * componentRep P c' * u := by
        simpa [mul_assoc] using congrArg ((componentRep P c)⁻¹ * ·) hrg
      have hq : diagEmb q₀.out.1 = diagEmb γ * (componentRep P c' * u₀ * (componentRep P c')⁻¹) := by
        rw [congrArg Subtype.val hδ, Subgroup.coe_mul, map_mul, ← hδ_eq, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, MulAut.conj_apply]
      change ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')⁻¹ * r.out ∈ K1 𝔫
      rw [show ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')⁻¹ * r.out = u₀⁻¹ * u by
        rw [hr, hq]; group]
      exact (K1 𝔫).mul_mem ((K1 𝔫).inv_mem hu₀) hu⟩

private noncomputable def gl2PlusQuotEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c' : NarrowClassGroup F) :
    (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) × projGamma P 𝔫 c' ≃
      GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F) :=
  let toGL2P : Gamma P 𝔫 c' → GL2Plus F := fun γ ↦ ⟨γ.1, (mem_Gamma_iff P 𝔫 c' |>.mp γ.2).1⟩
  Equiv.ofBijective (fun p ↦ QuotientGroup.mk (p.1.out * toGL2P p.2.out))
    ⟨fun ⟨q₁, δ₁⟩ ⟨q₂, δ₂⟩ h ↦ by
      have hz := QuotientGroup.eq.mp h
      have hH : q₁.out⁻¹ * q₂.out ∈ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := by
        rw [show (q₁.out⁻¹ * q₂.out : GL2Plus F) = toGL2P δ₁.out *
            ((q₁.out * toGL2P δ₁.out)⁻¹ * (q₂.out * toGL2P δ₂.out)) * (toGL2P δ₂.out)⁻¹ by group]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ δ₁.out.2
          (gl2CenterUnitsIn_le_Gamma P 𝔫 c' hz)) (Subgroup.inv_mem _ δ₂.out.2)
      have hq : q₁ = q₂ := (QuotientGroup.out_eq' q₁).symm.trans
        ((QuotientGroup.eq.mpr hH).trans (QuotientGroup.out_eq' q₂))
      subst hq; refine Prod.ext rfl ((QuotientGroup.out_eq' δ₁).symm.trans
        ((QuotientGroup.eq.mpr ?_).trans (QuotientGroup.out_eq' δ₂)))
      simpa [Subgroup.mem_subgroupOf, toGL2P] using hz,
     fun γ ↦ by
      let q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) := QuotientGroup.mk γ.out
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((Gamma P 𝔫 c').subgroupOf (GL2Plus F)) γ.out
      have hδ_mem : (q₀.out⁻¹ * γ.out).1 ∈ Gamma P 𝔫 c' := by
        rw [show (q₀.out⁻¹ * γ.out : GL2Plus F) = u⁻¹ by
          apply Subtype.ext; change (q₀.out.1)⁻¹ * γ.out.1 = u.1⁻¹; rw [congrArg Subtype.val hu]; simp]
        exact (Gamma P 𝔫 c').inv_mem u.2
      let δ : projGamma P 𝔫 c' := QuotientGroup.mk ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      refine ⟨(q₀, δ), ?_⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c'))
        ⟨(q₀.out⁻¹ * γ.out).1, hδ_mem⟩
      rw [← QuotientGroup.out_eq' γ]; apply QuotientGroup.eq.mpr
      change ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 ∈ gl2CenterUnitsIn 𝔫
      rw [show ((q₀.out * toGL2P δ.out)⁻¹ * γ.out).1 = a.1.1⁻¹ by
        have h1 : δ.out.1 = (q₀.out⁻¹ * γ.out).1 * a.1.1 := congrArg (fun x : Gamma P 𝔫 c' ↦ x.1) ha
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, toGL2P]; rw [h1]; simp [mul_assoc]]
      exact (gl2CenterUnitsIn 𝔫).inv_mem a.2⟩

/-- Bergman Poincaré kernel reproduces `gl2ConvOp (K1 𝔫) φ` on `CuspForms (k : ℤ) (K1 𝔫)`. -/
theorem gl2ConvOp_eq_bergman_integral (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫))
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    gl2ConvOp (K1 𝔫) φ f z (componentRep P c) =
      ∑' c' : NarrowClassGroup F,
        ∫ w : HilbertHalfSpace F,
          bergmanPoincareKernel P k 𝔫 φ c c' z w * f w (componentRep P c') * ((prodIm w) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c') := by
  let e := doubleCosetEquiv P 𝔫 c
  have hsupp_e : Set.Finite {p | φ (e p).out ≠ 0} := hφ.2.2.preimage e.injective.injOn
  have hsupp_c (c' : NarrowClassGroup F) : Set.Finite
      {q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) |
        φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') ≠ 0} := by
    refine (hsupp_e.preimage fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2).subset fun q₀ hq₀ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
    change (e ⟨c', q₀⟩).out = _ at hk₀; simpa [hk₀, hφ.2.1 k₀ k₀.2] using hq₀
  have hLHS : gl2ConvOp (K1 𝔫) φ f z (componentRep P c) =
      ∑' c' : NarrowClassGroup F, ∑ q₀ ∈ (hsupp_c c').toFinset,
        φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
          f z (diagEmb q₀.out.1 * componentRep P c') := by
    rw [gl2ConvOp, ← e.tsum_eq]
    have hsumm : Summable fun p : Σ c', GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F) ↦
        φ (e p).out * f z (componentRep P c * (e p).out) :=
      summable_of_ne_finset_zero (s := hsupp_e.toFinset) fun p hp ↦ by
        simp [show φ (e p).out = 0 by simpa [Set.Finite.mem_toFinset] using hp]
    rw [hsumm.tsum_sigma' fun _ ↦ hsumm.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2]
    refine tsum_congr fun c' ↦ ?_
    have hterm (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) :
        φ (e ⟨c', q₀⟩).out * f z (componentRep P c * (e ⟨c', q₀⟩).out) =
          φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
            f z (diagEmb q₀.out.1 * componentRep P c') := by
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c')
      change (e ⟨c', q₀⟩).out = _ at hk₀
      rw [hk₀, hφ.2.1 k₀ k₀.2, show componentRep P c * (((componentRep P c)⁻¹ *
          diagEmb q₀.out.1 * componentRep P c') * k₀.1) = (diagEmb q₀.out.1 * componentRep P c') * k₀.1 by group,
        mem_invariantSubmodule_iff.mp hf.1.1.1.2 k₀ k₀.2]
    simp_rw [hterm]
    exact tsum_eq_sum fun q₀ hq₀ ↦ by
      have : φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') = 0 := by
        by_contra hne; exact hq₀ ((Set.Finite.mem_toFinset _).mpr hne)
      simp [this]
  rw [hLHS]; refine tsum_congr fun c' ↦ ?_
  let S₀ := (hsupp_c c').toFinset
  let G (γ : GL2Plus F) (w : HilbertHalfSpace F) : ℂ :=
    bergmanKernel F k z (γ.1 • w) * conj (automorphyFactor (k : ℤ) γ.1 w) *
      f w (componentRep P c') * ((prodIm w) ^ k : ℂ)
  have hG_eq (γ : GL2Plus F) (w : HilbertHalfSpace F) :
      G γ w = bergmanKernel F k z (γ.1 • w) * f (γ.1 • w) (diagEmb γ.1 * componentRep P c') *
        ((prodIm (γ.1 • w)) ^ k : ℂ) := by
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ.1 γ.2 (componentRep P c')) w
    change automorphyFactor (k : ℤ) γ.1 w * f (γ.1 • w) (diagEmb γ.1 * componentRep P c') = f w (componentRep P c') at haut
    dsimp [G]; rw [prodIm_smul_eq k γ.2 w, ← haut]; ring
  have hG_int (γ : GL2Plus F) : Integrable (G γ) volume :=
    ((measurePreserving_gl2_hilbertHalfSpace γ.1).integrable_comp_of_integrable
      (bergman_reproducing_cuspForms k hk 𝔫 hf (diagEmb γ.1 * componentRep P c') z).1).congr
      (ae_of_all _ fun w ↦ (hG_eq γ w).symm)
  have hG_val (γ : GL2Plus F) :
      ∫ w : HilbertHalfSpace F, G γ w ∂volume = f z (diagEmb γ.1 * componentRep P c') := by
    have hmp := measurePreserving_gl2_hilbertHalfSpace γ.1
    have hmeas : AEStronglyMeasurable (fun w ↦ bergmanKernel F k z w *
        f w (diagEmb γ.1 * componentRep P c') * ((prodIm w : ℝ) ^ k : ℂ)) (Measure.map (γ.1 • ·) volume) := by
      rw [hmp.map_eq]; exact (bergman_reproducing_cuspForms k hk 𝔫 hf (diagEmb γ.1 * componentRep P c') z).1.aestronglyMeasurable
    calc ∫ w, G γ w ∂volume = ∫ w, bergmanKernel F k z (γ.1 • w) *
          f (γ.1 • w) (diagEmb γ.1 * componentRep P c') * ((prodIm (γ.1 • w)) ^ k : ℂ) ∂volume :=
          integral_congr_ae (ae_of_all _ fun w ↦ hG_eq γ w)
      _ = ∫ w, bergmanKernel F k z w * f w (diagEmb γ.1 * componentRep P c') * ((prodIm w) ^ k : ℂ)
          ∂(Measure.map (γ.1 • ·) volume) := (integral_map hmp.measurable.aemeasurable hmeas).symm
      _ = f z (diagEmb γ.1 * componentRep P c') := by
          rw [hmp.map_eq, (bergman_reproducing_cuspForms k hk 𝔫 hf (diagEmb γ.1 * componentRep P c') z).2]
  have hunfold (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) :=
    orbitMeasure_unfold_hilbertHalfSpace P 𝔫 c' (hG_int q₀.out)
  have hsum_int : ∑ q₀ ∈ S₀, φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
        f z (diagEmb q₀.out.1 * componentRep P c') =
      ∫ w : HilbertHalfSpace F, (∑ q₀ ∈ S₀, φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
          ∑' δ : projGamma P 𝔫 c', G q₀.out (δ • w)) ∂(hilbertQuotMeasure P 𝔫 c') := by
    rw [integral_finsetSum _ fun q₀ _ ↦ ((hunfold q₀).1.const_mul _)]
    exact Finset.sum_congr rfl fun q₀ _ ↦ by rw [integral_const_mul, (hunfold q₀).2.2, hG_val]
  rw [hsum_int]; refine integral_congr_ae ?_
  filter_upwards [(ae_ball_iff S₀.countable_toSet).2 fun q₀ _ ↦ (hunfold q₀).2.1] with w hw
  have hG_step (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) (δ : projGamma P 𝔫 c') :
      G q₀.out (δ • w) = bergmanKernel F k z ((q₀.out.1 * δ.out.1) • w) *
        conj (automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) w) * f w (componentRep P c') * ((prodIm w) ^ k : ℂ) := by
    have hδ_pos : δ.out.1 ∈ GL2Plus F := (mem_Gamma_iff P 𝔫 c' |>.mp δ.out.2).1
    have hδ_smul : δ • w = δ.out.1 • w := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    have hslash := congr_fun (component_slash_eq P hf.1 δ.out.2) w
    change automorphyFactor (k : ℤ) δ.out.1 w * f (δ.out.1 • w) (componentRep P c') = f w (componentRep P c') at hslash
    dsimp [G]; rw [hδ_smul, ← mul_smul, show automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) w =
      automorphyFactor (k : ℤ) q₀.out.1 (δ.out.1 • w) * automorphyFactor (k : ℤ) δ.out.1 w by
        simpa [slash, mul_comm] using congrFun (slash_mul (k : ℤ) q₀.out.2 hδ_pos (fun _ ↦ (1 : ℂ))) w,
      map_mul, prodIm_smul_eq k hδ_pos w, ← hslash]; ring
  have hφ_step (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) (δ : projGamma P 𝔫 c') :
      φ ((componentRep P c)⁻¹ * diagEmb (q₀.out.1 * δ.out.1) * componentRep P c') =
        φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') := by
    obtain ⟨_, u, hu, hconj⟩ := δ.out.2
    have hconj' : componentRep P c' * u * (componentRep P c')⁻¹ = diagEmb δ.out.1 := hconj
    have hmul : diagEmb δ.out.1 * componentRep P c' = componentRep P c' * u := by
      rw [← hconj']; group
    rw [map_mul, show (componentRep P c)⁻¹ * (diagEmb q₀.out.1 * diagEmb δ.out.1) * componentRep P c' =
        ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') * u by
      calc _ = (componentRep P c)⁻¹ * diagEmb q₀.out.1 * (diagEmb δ.out.1 * componentRep P c') := by group
        _ = (componentRep P c)⁻¹ * diagEmb q₀.out.1 * (componentRep P c' * u) := by rw [hmul]
        _ = _ := by group, hφ.2.1 u hu]
  by_cases hf0 : f w (componentRep P c') = 0
  · simp_rw [hG_step]; simp [hf0]
  have hC_ne : f w (componentRep P c') * ((prodIm w) ^ k : ℂ) ≠ 0 :=
    mul_ne_zero hf0 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (prod_im_pos w).ne'))
  let eGL := gl2PlusQuotEquiv P 𝔫 c'
  let term (γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) : ℂ :=
    φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
      bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)
  have hterm_eq (q₀ : GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) (δ : projGamma P 𝔫 c') :
      term (eGL (q₀, δ)) = φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
        (bergmanKernel F k z ((q₀.out.1 * δ.out.1) • w) *
          conj (automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) w)) := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F))
      (q₀.out * ⟨δ.out.1, (mem_Gamma_iff P 𝔫 c' |>.mp δ.out.2).1⟩)
    obtain ⟨⟨α, hα⟩, _⟩ := a.2
    have ha_eq : a.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    have ha_smul : a.1.1 • w = w := by
      rw [ha_eq]
      exact smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])) w
    have hcomm : diagEmb a.1.1 * componentRep P c' = componentRep P c' * diagEmb a.1.1 := by
      rw [ha_eq]; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have ha' : (eGL (q₀, δ)).out.1 = q₀.out.1 * δ.out.1 * a.1.1 := congrArg Subtype.val ha
    have haK : diagEmb a.1.1 ∈ K1 𝔫 := a.2.2
    dsimp [term]
    rw [ha', map_mul, show (componentRep P c)⁻¹ * (diagEmb (q₀.out.1 * δ.out.1) * diagEmb a.1.1) *
        componentRep P c' = ((componentRep P c)⁻¹ * diagEmb (q₀.out.1 * δ.out.1) * componentRep P c') * diagEmb a.1.1 by
      calc _ = (componentRep P c)⁻¹ * diagEmb (q₀.out.1 * δ.out.1) * (diagEmb a.1.1 * componentRep P c') := by group
        _ = (componentRep P c)⁻¹ * diagEmb (q₀.out.1 * δ.out.1) * (componentRep P c' * diagEmb a.1.1) := by rw [hcomm]
        _ = _ := by group,
      hφ.2.1 _ haK, hφ_step q₀ δ, mul_smul, ha_smul,
      show automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1 * a.1.1) w =
          automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) (a.1.1 • w) * automorphyFactor (k : ℤ) a.1.1 w by
        simpa [slash, mul_comm] using congrFun (slash_mul (k : ℤ)
          (mul_mem q₀.out.2 (mem_Gamma_iff P 𝔫 c' |>.mp δ.out.2).1) (gl2CenterUnitsIn_le_Gamma P 𝔫 c' a.2).1 (fun _ ↦ (1 : ℂ))) w,
      ha_smul, automorphyFactor_gl2CenterUnitsIn k 𝔫 hZ (a := a.1.1) a.2 w, mul_one, mul_assoc]
  have hfib_sum (q₀) (hq₀ : q₀ ∈ S₀) : Summable fun δ : projGamma P 𝔫 c' ↦ term (eGL (q₀, δ)) := by
    refine (((hw q₀ hq₀).mul_left (φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c'))).mul_right
      (f w (componentRep P c') * ((prodIm w) ^ k : ℂ))⁻¹).congr fun δ ↦ ?_
    rw [hterm_eq q₀ δ, hG_step q₀ δ]
    calc _ = (φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
            (bergmanKernel F k z ((q₀.out.1 * δ.out.1) • w) * conj (automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) w))) *
          ((f w (componentRep P c') * ((prodIm w) ^ k : ℂ)) * (f w (componentRep P c') * ((prodIm w) ^ k : ℂ))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hC_ne, mul_one]
  have hB_sum : bergmanPoincareKernel P k 𝔫 φ c c' z w =
      ∑ q₀ ∈ S₀, φ ((componentRep P c)⁻¹ * diagEmb q₀.out.1 * componentRep P c') *
        ∑' δ : projGamma P 𝔫 c', bergmanKernel F k z ((q₀.out.1 * δ.out.1) • w) *
          conj (automorphyFactor (k : ℤ) (q₀.out.1 * δ.out.1) w) := by
    change ∑' γ, term γ = _; rw [← eGL.tsum_eq]
    have hrow (q₀) (hq₀ : q₀ ∈ S₀) :
        HasSum (fun p : (GL2Plus F ⧸ (Gamma P 𝔫 c').subgroupOf (GL2Plus F)) × projGamma P 𝔫 c' ↦
          if p.1 = q₀ then term (eGL p) else 0) (∑' δ : projGamma P 𝔫 c', term (eGL (q₀, δ))) := by
      have hinj : Function.Injective (fun δ : projGamma P 𝔫 c' ↦ (q₀, δ)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
      refine ((hasSum_extend_zero hinj).mpr (hfib_sum q₀ hq₀).hasSum).congr_fun fun p ↦ ?_
      rcases p with ⟨p1, p2⟩; by_cases hp : p1 = q₀
      · subst hp; simp [hinj.extend_apply]
      · simp only [hp, ↓reduceIte]
        exact (Function.extend_apply' (f := fun δ : projGamma P 𝔫 c' ↦ (q₀, δ))
          (fun δ ↦ term (eGL (q₀, δ))) (fun _ ↦ 0) (p1, p2) fun ⟨δ, hδ⟩ ↦
            hp (congrArg Prod.fst hδ).symm).symm
    have hhs : HasSum (fun p ↦ term (eGL p))
        (∑ q₀ ∈ S₀, ∑' δ : projGamma P 𝔫 c', term (eGL (q₀, δ))) :=
      (hasSum_sum hrow).congr_fun fun p ↦ by
        have hite : (∑ q₀ ∈ S₀, if p.1 = q₀ then term (eGL p) else 0) =
            if p.1 ∈ S₀ then term (eGL p) else 0 := by simp [Finset.sum_ite_eq]
        rw [hite]
        by_cases hp : p.1 ∈ S₀
        · rw [ite_eq_left hp]
        · have h0 : φ ((componentRep P c)⁻¹ * diagEmb p.1.out.1 * componentRep P c') = 0 := by
            by_contra hne; exact hp ((Set.Finite.mem_toFinset _).mpr hne)
          rw [ite_eq_right hp, hterm_eq p.1 p.2, h0, zero_mul]
    rw [hhs.tsum_eq]; refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    simp_rw [hterm_eq q₀, tsum_mul_left]
  rw [hB_sum, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  rw [← tsum_mul_left, mul_assoc (φ _), mul_assoc (φ _), ← tsum_mul_right,
    ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun δ ↦ ?_; rw [hG_step q₀ δ]

end Lib.HilbertGalois
