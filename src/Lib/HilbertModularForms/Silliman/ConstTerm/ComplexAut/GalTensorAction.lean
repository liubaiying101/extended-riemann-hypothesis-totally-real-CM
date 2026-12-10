module

public import Lib.HilbertModularForms.Silliman.Rationality.Descent.GlobalTensorMul
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModSubspaceInvariance
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Semilinear `Aut(ℂ)` Galois Action on `ℂ ⊗[K_glob] MFull` (`GalTensorAction`)

1. `exists_gal_compat_K_glob`: restricts any `τ : ℂ ≃+* ℂ` to `σ_gal : Gal(K_glob P 𝔫 / ℚ)`.
2. `galTensorAction`, `compCancelLeft_galTensorAction`, and `qLFull_ℂ_galTensorAction`.
3. `modSubspace_galRingEquiv_of_qExp`: transfers `qExp f_τ = τ (qExp f)` for modular forms of
   weight `d_glob * W_tot P 𝔫` to the `galCancelLeft` relation in `ℂ ⊗[O_ext ep] LExtSec`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField TauCeti TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section GalTensorAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Any ring automorphism `τ : ℂ ≃+* ℂ` restricts to an automorphism `σ_gal : Gal(K_glob P 𝔫 / ℚ)`
compatible with `ιK_glob P 𝔫`. -/
theorem exists_gal_compat_K_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (τ : ℂ ≃+* ℂ) :
    ∃ σ_gal : Gal(K_glob P 𝔫 / ℚ),
      τ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom := by
  let m := m_glob P 𝔫
  have hm0 : m ≠ 0 := m_glob_ne_zero P 𝔫
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm0⟩
  have : IsCyclotomicExtension {m} ℚ (K_glob P 𝔫) := CyclotomicField.isCyclotomicExtension m ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_glob P 𝔫) (Set.mem_singleton m) hm0
  have hζC : IsPrimitiveRoot (ιK_glob P 𝔫 ζ) m := hζ.map_of_injective (ιK_glob P 𝔫).injective
  have hpow : τ (ιK_glob P 𝔫 ζ) ^ m = 1 := by rw [← map_pow, hζC.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpow
  let ω : K_glob P 𝔫 := ζ ^ a
  have hιω : ιK_glob P 𝔫 ω = τ (ιK_glob P 𝔫 ζ) := by simpa [ω, map_pow] using ha
  have hω_prim : IsPrimitiveRoot ω m :=
    (hιω.symm ▸ hζC.map_of_injective τ.injective).of_map_of_injective (ιK_glob P 𝔫).injective
  let pb := hζ.powerBasis ℚ
  have hroot : Polynomial.aeval ω (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval ω (minpoly ℚ ζ) = 0
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm0)),
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hω_prim.isRoot_cyclotomic (Nat.pos_of_ne_zero hm0)
  let σ₀ : K_glob P 𝔫 →ₐ[ℚ] K_glob P 𝔫 := pb.lift ω hroot
  have hsurj : Function.Surjective σ₀ := LinearMap.surjective_of_injective σ₀.injective
  let σ_gal : Gal(K_glob P 𝔫 / ℚ) := AlgEquiv.ofBijective σ₀ ⟨σ₀.injective, hsurj⟩
  let τQ : ℂ →ₐ[ℚ] ℂ := { toRingHom := τ.toRingHom, commutes' := fun r ↦ by simp }
  let ιAlg : K_glob P 𝔫 →ₐ[ℚ] ℂ := RingHom.toRatAlgHom (ιK_glob P 𝔫)
  refine ⟨σ_gal, ?_⟩
  have halg : τQ.comp ιAlg = ιAlg.comp σ₀ :=
    pb.algHom_ext <| by
      change τ (ιK_glob P 𝔫 pb.gen) = ιK_glob P 𝔫 (σ₀ pb.gen)
      rw [pb.lift_gen]; exact hιω.symm
  exact congrArg AlgHom.toRingHom halg

/-- `σ_ℂ`-semilinear Galois action `c ⊗ₜ m ↦ σ_ℂ c ⊗ₜ galLFull_K σ_gal m` on `ℂ ⊗[K_glob] MFull`. -/
def galTensorAction (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] Rationality.Discharge.MFull P 𝔫 d_glob) →+
      (ℂ ⊗[K_glob P 𝔫] Rationality.Discharge.MFull P 𝔫 d_glob) := by
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact TensorProduct.liftAddHom
    { toFun c :=
        { toFun m := σ_ℂ c ⊗ₜ[K_glob P 𝔫] Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal m
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' m₁ m₂ := by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by ext m; simp
      map_add' c₁ c₂ := by ext m; simp [map_add, TensorProduct.add_tmul] }
    fun k c m ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hsm : Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal (k • m) =
          σ_gal k • Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal m := by
        induction m using TensorProduct.inductionOn with
        | tmul k' l =>
          rw [smul_tmul']
          change tensorGalAct (galLFull P 𝔫 d_glob) (galLFull_smul P 𝔫 d_glob) σ_gal
              ((k * k') ⊗ₜ[O_glob P 𝔫] l) =
            σ_gal k • tensorGalAct (galLFull P 𝔫 d_glob) (galLFull_smul P 𝔫 d_glob) σ_gal
              (k' ⊗ₜ[O_glob P 𝔫] l)
          rw [tensorGalAct_tmul, tensorGalAct_tmul, map_mul, smul_tmul']; rfl
        | add u v hu hv =>
          simp only [smul_add, map_add, hu, hv]
      rw [hsm, TensorProduct.tmul_smul]
      change σ_ℂ (ιK_glob P 𝔫 k * c) ⊗ₜ[K_glob P 𝔫] _ =
        (ιK_glob P 𝔫 (σ_gal k) * σ_ℂ c) ⊗ₜ[K_glob P 𝔫] _
      have h1 : σ_ℂ (ιK_glob P 𝔫 k) = ιK_glob P 𝔫 (σ_gal k) := by
        simpa using RingHom.congr_fun hcompat k
      rw [map_mul, h1]

@[simp] lemma galTensorAction_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (c : ℂ) (m : Rationality.Discharge.MFull P 𝔫 d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    galTensorAction P 𝔫 d_glob hcompat (c ⊗ₜ[K_glob P 𝔫] m) =
      σ_ℂ c ⊗ₜ[K_glob P 𝔫] Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal m := by
  simp [galTensorAction]

lemma compCancelLeft_galTensorAction (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ) (cl : NarrowClassGroup F) {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] Rationality.Discharge.MFull P 𝔫 d_glob) :
    let ep := ep_fn P 𝔫 cl
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl (galTensorAction P 𝔫 d_glob hcompat z)) =
      galCancelLeft ep (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal) (σ_ℂ_ιO_ext hcompat)
        (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)) := by
  let ep := ep_fn P 𝔫 cl; let D := D_cl P 𝔫 d_glob cl
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    induction m using TensorProduct.inductionOn with
    | tmul k l =>
      rw [galTensorAction_tmul]
      change compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl
          (σ_ℂ c ⊗ₜ[K_glob P 𝔫] (σ_gal k ⊗ₜ[O_glob P 𝔫] galLFull P 𝔫 d_glob σ_gal l))) = _
      let x : LComp P 𝔫 d_glob cl := l cl
      have hp1 : projCompExt P 𝔫 d_glob cl
          (σ_ℂ c ⊗ₜ[K_glob P 𝔫] (σ_gal k ⊗ₜ[O_glob P 𝔫] galLFull P 𝔫 d_glob σ_gal l)) =
          σ_ℂ c ⊗ₜ[K_glob P 𝔫] (σ_gal k ⊗ₜ[O_glob P 𝔫] galLComp P 𝔫 d_glob cl σ_gal x) := rfl
      have hp2 : projCompExt P 𝔫 d_glob cl (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] l)) =
          c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] x) := rfl
      rw [hp1, hp2]
      induction x using LComp.inductionOn with
      | tmul o s =>
        rw [galLComp_mk]
        have hL (c' : ℂ) (k' : K_glob P 𝔫) (o' : O_glob P 𝔫) (s' : LExtSec ep D) :
            compCancelLeft P 𝔫 d_glob cl
              (c' ⊗ₜ[K_glob P 𝔫] (k' ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o' s')) =
            (c' * ιK_glob P 𝔫 k' * ιO_glob P 𝔫 o') ⊗ₜ[O_ext ep] s' := by
          dsimp only [compCancelLeft, LinearEquiv.trans_apply]
          rw [AlgebraTensorModule.cancelBaseChange_tmul]
          change (AlgebraTensorModule.cancelBaseChange (O_ext ep) (O_glob P 𝔫) ℂ ℂ (LExtSec ep D))
            ((k' • c') ⊗ₜ[O_glob P 𝔫] (o' ⊗ₜ[O_ext ep] s')) = _
          rw [AlgebraTensorModule.cancelBaseChange_tmul]
          change (ιO_glob P 𝔫 o' • (ιK_glob P 𝔫 k' • c')) ⊗ₜ[O_ext ep] s' = _
          rw [smul_eq_mul, smul_eq_mul]; congr 1; ring
        rw [hL, hL, galCancelLeft_tmul]
        have h1 : ιK_glob P 𝔫 (σ_gal k) = σ_ℂ (ιK_glob P 𝔫 k) := (RingHom.congr_fun hcompat k).symm
        have h2 : ιO_glob P 𝔫 (ringOfIntegersAlgEquiv σ_gal o) = σ_ℂ (ιO_glob P 𝔫 o) :=
          (RingHom.congr_fun hcompat (o : K_glob P 𝔫)).symm
        rw [h1, h2, ← map_mul, ← map_mul]
      | add u v hu hv => simp only [map_add, TensorProduct.tmul_add] at hu hv ⊢; rw [hu, hv]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, TensorProduct.tmul_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

lemma qLFull_ℂ_galTensorAction (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] Rationality.Discharge.MFull P 𝔫 d_glob) :
    qLFull_ℂ P 𝔫 d_glob (galTensorAction P 𝔫 d_glob hcompat z) =
      QExpansion.map σ_ℂ.toRingHom (qLFull_ℂ P 𝔫 d_glob z) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    rw [galTensorAction_tmul, qLFull_ℂ_tmul, qLFull_ℂ_tmul]
    have hgal : qLFull_K P 𝔫 d_glob (Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal m) =
        QExpansion.map σ_gal.toRingHom (qLFull_K P 𝔫 d_glob m) :=
      qLFull_K_gal P 𝔫 d_glob σ_gal m
    change σ_ℂ c • QExpansion.map (ιK_glob P 𝔫) (qLFull_K P 𝔫 d_glob
      (Rationality.Discharge.galLFull_K P 𝔫 d_glob σ_gal m)) = _
    rw [hgal, ← QExpansion.map_comp, ← hcompat, QExpansion.map_comp]
    ext <;> simp [QExpansion.map, map_mul]
  | add z₁ z₂ hz₁ hz₂ =>
    rw [(galTensorAction P 𝔫 d_glob hcompat).map_add, (qLFull_ℂ P 𝔫 d_glob).map_add,
      (qLFull_ℂ P 𝔫 d_glob).map_add, (QExpansion.map σ_ℂ.toRingHom).map_add, hz₁, hz₂]

/-- Whenever `f, f_τ ∈ ModularForms (d_glob * W_tot P 𝔫) (K1 𝔫)` have `qExp f_τ = τ (qExp f)`,
their `compCancelLeft` preimages in `ℂ ⊗[O_ext ep] LExtSec` are intertwined by `galCancelLeft`. -/
theorem modSubspace_galRingEquiv_of_qExp (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) {τ : ℂ ≃+* ℂ}
    {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : τ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    {f f_τ : AdelicFn F}
    (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hf_τ : f_τ ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hq : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f_τ =
      QExpansion.map τ.toRingHom (qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    let z := (anFullEquiv hF P 𝔫 hd).symm fun cl ↦ ⟨component P cl f, component_mem_pkg hF P 𝔫 hd hf cl⟩
    let z_τ := (anFullEquiv hF P 𝔫 hd).symm fun cl ↦ ⟨component P cl f_τ, component_mem_pkg hF P 𝔫 hd hf_τ cl⟩
    ∀ cl : NarrowClassGroup F,
      compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z_τ) =
        galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) τ (resGal P 𝔫 cl σ_gal)
          (σ_ℂ_ιO_ext hcompat)
          (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z z_τ cl
  have hz : z ∈ Rationality.Discharge.modSubspace hF P 𝔫 hd :=
    ⟨f, hf, fun c ↦ congrArg Subtype.val (congrFun ((anFullEquiv hF P 𝔫 hd).apply_symm_apply _) c)⟩
  let z' := galTensorAction P 𝔫 d_glob hcompat z
  have hz' : z' ∈ Rationality.Discharge.modSubspace hF P 𝔫 hd :=
    modSubspace_ringEquiv hF P 𝔫 hd hcompat z z' hz fun c ↦
      compCancelLeft_galTensorAction P 𝔫 d_glob c hcompat z
  obtain ⟨f', hf', hf'_eq⟩ := hz'
  have hq1 : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f' = qLFull_ℂ P 𝔫 d_glob z' :=
    qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd hf' hf'_eq
  have hqz : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f = qLFull_ℂ P 𝔫 d_glob z :=
    qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd hf
      fun c ↦ congrArg Subtype.val (congrFun ((anFullEquiv hF P 𝔫 hd).apply_symm_apply _) c)
  have hq_eq : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f' = qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f_τ := by
    rw [hq1, qLFull_ℂ_galTensorAction, ← hqz, hq]
  have hf_eq : f' = f_τ := qExp_injOn P _ 𝔫 hf' hf_τ hq_eq
  have hz_eq : z' = z_τ := (anFullEquiv hF P 𝔫 hd).injective <| funext fun c ↦ Subtype.ext <| by
    rw [hf'_eq c, hf_eq]
    exact (congrArg Subtype.val (congrFun ((anFullEquiv hF P 𝔫 hd).apply_symm_apply
      (fun cl ↦ ⟨component P cl f_τ, component_mem_pkg hF P 𝔫 hd hf_τ cl⟩)) c)).symm
  rw [← hz_eq]
  exact compCancelLeft_galTensorAction P 𝔫 d_glob cl hcompat z

end GalTensorAction

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
