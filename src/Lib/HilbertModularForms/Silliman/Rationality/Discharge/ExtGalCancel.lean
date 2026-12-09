module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQMaps
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylGal
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylGalAug
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `galCancelLeft` and Polynomial Evaluation Bridges (`ExtGalCancel`)

1. `galCancelLeft`: `σ_ℂ`-semilinear Galois action on `ℂ ⊗[O_ext ep] LExtSec ep D`, matching
   `autTensorAction` (at `σ_gal = 1`) and `galLFull` (at `(1 : ℂ) ⊗ₜ m`) on `compCancelLeft`.
2. `homogClear`, `evQ_O`, `evHol_O`, `evE21Q_O` and their `σPoly` covariance.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GalCancelLeft

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma σ_ℂ_ιO_ext {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (o : O_ext (ep_fn P 𝔫 cl)) :
    σ_ℂ (ιO_ext (ep_fn P 𝔫 cl) o) =
      ιO_ext (ep_fn P 𝔫 cl) (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ_gal) o) := by
  let ep := ep_fn P 𝔫 cl
  calc σ_ℂ (ιO_ext ep o)
      = σ_ℂ (ιK_glob P 𝔫 (jK P 𝔫 cl o.1)) := by
          change σ_ℂ (ιK_ext ep o.1) = _; rw [ιK_glob_jK]
    _ = ιK_glob P 𝔫 (σ_gal (jK P 𝔫 cl o.1)) := RingHom.congr_fun hcompat _
    _ = ιK_glob P 𝔫 (jK P 𝔫 cl (resGal P 𝔫 cl σ_gal o.1)) := by rw [jK_resGal]
    _ = ιO_ext ep (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ_gal) o) := by
          change _ = ιK_ext ep (resGal P 𝔫 cl σ_gal o.1); exact ιK_glob_jK P 𝔫 cl _

/-- Component projection `(ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LFull)) →ₗ[ℂ] (ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp cl))`. -/
def projCompExt (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)) →ₗ[ℂ]
      (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  LinearMap.baseChange ℂ (LinearMap.baseChange (K_glob P 𝔫)
    (LinearMap.proj (R := O_glob P 𝔫) (φ := fun c ↦ LComp P 𝔫 d_glob c) cl))

lemma anFullEquiv_eq_anCompEquiv_projExt (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ z : ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob),
      (anFullEquiv hF P 𝔫 hd z cl).1 =
        (anCompEquiv hF P 𝔫 hd cl (projCompExt P 𝔫 d_glob cl z)).1 := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    induction y using TensorProduct.inductionOn with
    | tmul k l =>
      rw [anFullEquiv_proj]
      dsimp only [projCompExt]; rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]; rfl
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, Submodule.coe_add, hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, hz₁, hz₂]

/-- `σ_ℂ`-semilinear action `c ⊗ₜ s ↦ σ_ℂ c ⊗ₜ galLExtSec ep D σ_ext s` on `ℂ ⊗[O_ext ep] LExtSec ep D`. -/
def galCancelLeft {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o)) :
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (ℂ ⊗[O_ext ep] LExtSec ep D) →+ (ℂ ⊗[O_ext ep] LExtSec ep D) :=
  letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun s ↦ σ_ℂ c ⊗ₜ[O_ext ep] galLExtSec ep D σ_ext s
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun s₁ s₂ ↦ by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by ext s; simp [TensorProduct.zero_tmul]
      map_add' := fun c₁ c₂ ↦ by ext s; simp [map_add, TensorProduct.add_tmul] }
    fun o c s ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, galLExtSec_smul]
      change σ_ℂ (ιO_ext ep o * c) ⊗ₜ[O_ext ep] galLExtSec ep D σ_ext s =
        σ_ℂ c ⊗ₜ[O_ext ep] (ringOfIntegersAlgEquiv σ_ext o • galLExtSec ep D σ_ext s)
      rw [map_mul, hcompat o, mul_comm, TensorProduct.tmul_smul]
      change _ = (ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o) • σ_ℂ c) ⊗ₜ[O_ext ep] _
      rw [smul_eq_mul, mul_comm]

lemma galCancelLeft_tmul {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (c : ℂ) (s : LExtSec ep D) :
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    galCancelLeft ep D σ_ℂ σ_ext hcompat (c ⊗ₜ[O_ext ep] s) =
      σ_ℂ c ⊗ₜ[O_ext ep] galLExtSec ep D σ_ext s := rfl

private lemma coeff_smul_formalQSeries' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (r • f).coeff ν = r * f.coeff ν := by
  rw [Algebra.smul_def]
  have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν := FormalQSeries.mem_posPairs.mpr (zero_add _)
  change (∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2) = r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ by
    split_ifs with h0
    · exfalso; apply hne; refine Prod.ext h0 (Subtype.ext ?_)
      have hp' : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      change p.2.1 = ν.1; rw [h0', zero_add] at hp'; exact hp'
    · exact zero_mul _) (fun h ↦ absurd hmem h)]; simp

lemma q_compCancel_galCancelLeft {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ_ℂ : ℂ ≃+* ℂ)
    (σ_ext : Gal(K_ext ep / ℚ))
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (w : letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep D) :
    q_compCancel ep D (galCancelLeft ep D σ_ℂ σ_ext hcompat w) =
      TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (q_compCancel ep D w) := by
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  induction w using TensorProduct.inductionOn with
  | tmul c s =>
    rw [galCancelLeft_tmul, q_compCancel_tmul, q_compCancel_tmul]
    refine FormalQSeries.ext (funext fun ν ↦ ?_)
    change (σ_ℂ c • TateCuspData.mapFormalQSeries (ιO_ext ep)
        (qOExt ep D (galLExtSec ep D σ_ext s).val).1).coeff ν =
      σ_ℂ ((c • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s.val).1).coeff ν)
    rw [coeff_smul_formalQSeries', coeff_smul_formalQSeries']
    have hgal : (qOExt ep D (galLExtSec ep D σ_ext s).val).1 =
        TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ_ext).toRingHom (qOExt ep D s.val).1 :=
      congrArg (fun x : Q0_ext ep ↦ x.1) (qOExt_galL ep D σ_ext s.val)
    change σ_ℂ c * ιO_ext ep ((qOExt ep D (galLExtSec ep D σ_ext s).val).1.coeff ν) =
      σ_ℂ (c * ιO_ext ep ((qOExt ep D s.val).1.coeff ν))
    rw [hgal]; change σ_ℂ c * ιO_ext ep (ringOfIntegersAlgEquiv σ_ext _) = _
    rw [map_mul, ← hcompat]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

lemma galLExtSec_one {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) (s : LExtSec ep D) :
    galLExtSec ep D 1 s = s :=
  galLExtSec_id ep D s

lemma compCancelLeft_galLFull_one_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ) (cl : NarrowClassGroup F) {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (m : K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    letI : Algebra (O_ext (ep_fn P 𝔫 cl)) ℂ := (ιO_ext (ep_fn P 𝔫 cl)).toAlgebra
    compCancelLeft P 𝔫 d_glob cl
        (projCompExt P 𝔫 d_glob cl
          ((1 : ℂ) ⊗ₜ[K_glob P 𝔫]
            tensorGalAct (galLFull P 𝔫 d_glob) (galLFull_smul P 𝔫 d_glob) σ_gal m)) =
      galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal)
        (σ_ℂ_ιO_ext hcompat)
        (compCancelLeft P 𝔫 d_glob cl
          (projCompExt P 𝔫 d_glob cl ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m))) := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  induction m using TensorProduct.inductionOn with
  | tmul k l =>
    rw [tensorGalAct_tmul]
    let x : LComp P 𝔫 d_glob cl := l cl
    have hp1 : projCompExt P 𝔫 d_glob cl
        ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] (σ_gal k ⊗ₜ[O_glob P 𝔫] galLFull P 𝔫 d_glob σ_gal l)) =
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] (σ_gal k ⊗ₜ[O_glob P 𝔫] galLComp P 𝔫 d_glob cl σ_gal x) := rfl
    have hp2 : projCompExt P 𝔫 d_glob cl ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] l)) =
        (1 : ℂ) ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] x) := rfl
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
      rw [hL, hL, galCancelLeft_tmul, one_mul, one_mul, map_mul]
      congr 1
      have h1 : σ_ℂ (ιK_glob P 𝔫 k) = ιK_glob P 𝔫 (σ_gal k) := RingHom.congr_fun hcompat k
      have h2 : σ_ℂ (ιO_glob P 𝔫 o) = ιO_glob P 𝔫 (ringOfIntegersAlgEquiv σ_gal o) := by
        change σ_ℂ (ιK_glob P 𝔫 (o : K_glob P 𝔫)) = ιK_glob P 𝔫 (σ_gal (o : K_glob P 𝔫))
        exact RingHom.congr_fun hcompat (o : K_glob P 𝔫)
      rw [h1, h2]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add] at hu hv ⊢
      rw [hu, hv]
  | add a b ha hb =>
    simp only [map_add, TensorProduct.tmul_add] at ha hb ⊢
    rw [ha, hb]

end GalCancelLeft

section HomogPolynomials

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Degree-`M.totalDegree` homogeneous polynomial obtained by padding `M` with `X (Sum.inl (Sum.inl 0))`. -/
def homogClear (ep : ExtParams P 𝔫 cl)
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
    MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) :=
  ∑ s ∈ M.support, MvPolynomial.C (M.coeff s) *
    MvPolynomial.X (Sum.inl (Sum.inl 0) : ExtIndex ep) ^ (M.totalDegree - s.sum fun _ k ↦ k) *
    ∏ j ∈ s.support, MvPolynomial.X j ^ s j

lemma homogClear_isHomogeneous (ep : ExtParams P 𝔫 cl)
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
    MvPolynomial.IsHomogeneous (homogClear ep M) M.totalDegree := by
  change homogClear ep M ∈ MvPolynomial.homogeneousSubmodule (ExtIndex ep) (O_ext ep) M.totalDegree
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs_le : (s.sum fun _ k ↦ k) ≤ M.totalDegree := MvPolynomial.le_totalDegree hs
  have h1 : MvPolynomial.IsHomogeneous
      (MvPolynomial.C (M.coeff s) *
        MvPolynomial.X (Sum.inl (Sum.inl 0) : ExtIndex ep) ^ (M.totalDegree - s.sum fun _ k ↦ k))
      (M.totalDegree - s.sum fun _ k ↦ k) := by
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul
      ((MvPolynomial.isHomogeneous_X _ _).pow _)
  have h2 : MvPolynomial.IsHomogeneous
      (∏ j ∈ s.support, (MvPolynomial.X j ^ s j : MvPolynomial (ExtIndex ep) (O_ext ep)))
      (s.sum fun _ k ↦ k) := by
    change MvPolynomial.IsHomogeneous
      (∏ j ∈ s.support, (MvPolynomial.X j ^ s j : MvPolynomial (ExtIndex ep) (O_ext ep)))
      (∑ j ∈ s.support, s j)
    have hp : ∀ s₀ : Finset (ExtIndex ep),
        MvPolynomial.IsHomogeneous
          (∏ j ∈ s₀, (MvPolynomial.X j ^ s j : MvPolynomial (ExtIndex ep) (O_ext ep)))
          (∑ j ∈ s₀, s j) := by
      intro s₀; induction s₀ using Finset.induction with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat]
        simpa [one_mul] using ((MvPolynomial.isHomogeneous_X (O_ext ep) a).pow (s a)).mul ih
    exact hp s.support
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel hs_le] at hmul

/-- Evaluate a polynomial at the algebraic theta-null `q`-series `rmExtCoordQSeries`. -/
def evQ_O (ep : ExtParams P 𝔫 cl) :
    MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) →+*
      FormalQSeries F (rmExtQLattice ep) (O_ext ep) :=
  MvPolynomial.eval₂Hom FormalQSeries.constHom
    (fun j ↦ rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep))

/-- Evaluate a polynomial at `rmExtNullForm ep j` in `HolomorphicHalfSpaceRing F`. -/
def evHol_O (ep : ExtParams P 𝔫 cl) :
    MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) →+* HolomorphicHalfSpaceRing F :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (HolomorphicHalfSpaceRing F) |>.comp (ιO_ext ep))
    (rmExtNullForm ep)

lemma isConvergentQSeries_evQ_O (ep : ExtParams P 𝔫 cl)
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep M))
      (evHol_O ep M).1 := by
  have hev : (fun τ ↦ MvPolynomial.eval₂Hom (ιO_ext ep) (fun j ↦ (rmExtNullForm ep j).1 τ) M) =
      (evHol_O ep M).1 := by
    ext τ
    induction M using MvPolynomial.induction_on with
    | C a => simp [evHol_O]
    | add p q hp hq =>
      dsimp only [evHol_O] at hp hq ⊢; rw [map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | mul_X p j hp =>
      dsimp only [evHol_O] at hp ⊢; rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact congrArg₂ (· * ·) hp rfl
  rw [← hev]
  refine isConvergentQSeries_eval₂_mvPoly (ιO_ext ep)
    (fun j ↦ rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep))
    (fun j τ ↦ (rmExtNullForm ep j).1 τ) (fun j ↦ ?_) M
  rw [rmExtCoordQSeries_map,
    show Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep) = zetaLevelComplex (P.t cl) ep.e 1 ep.r' from
      Units.ext (hζ_aug_ext ep),
    show Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep) = zetaEvenComplex ep from
      Units.ext (hζ_ev_ext ep),
    show Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep) = zetaSepComplex ep from
      Units.ext (hζ_sep_ext ep)]
  exact isConvergentQSeries_rmExtCoordQSeries ep j

lemma evQ_O_σPoly (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
    TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ_ext).toRingHom (evQ_O ep M) =
      evQ_O ep (σPoly ep σ_ext M) := by
  induction M using MvPolynomial.induction_on with
  | C a =>
    simp only [evQ_O, σPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    refine FormalQSeries.ext (funext fun ν ↦ Subtype.ext ?_)
    change ((ringOfIntegersAlgEquiv σ_ext)
      (if ν = PosSupport.zero (rmExtQLattice ep) then a else 0) : K_ext ep) =
      ((if ν = PosSupport.zero (rmExtQLattice ep) then ringOfIntegersAlgEquiv σ_ext a else 0 :
        O_ext ep) : K_ext ep)
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul (evQ_O ep), map_mul (TateCuspData.mapFormalQSeries _), hp,
      map_mul (σPoly ep σ_ext), map_mul (evQ_O ep)]
    congr 1
    dsimp only [evQ_O, σPoly]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', rmExtCoordQSeries_gal, Algebra.smul_def]; rfl

lemma evHol_O_ne_zero_of_evQ_O_ne_zero (ep : ExtParams P 𝔫 cl)
    {M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))} (hM : evQ_O ep M ≠ 0) :
    evHol_O ep M ≠ 0 := by
  intro h0
  apply hM
  have h1 : TateCuspData.mapFormalQSeries (ιO_ext ep) (evQ_O ep M) = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_zero (by
      have hconv := isConvergentQSeries_evQ_O ep M
      rwa [h0, ZeroMemClass.coe_zero] at hconv)
  refine FormalQSeries.ext (funext fun ν ↦ ?_)
  exact hιO_ext ep ((congrArg (fun s : FormalQSeries F (rmExtQLattice ep) ℂ ↦ s.coeff ν) h1).trans
    (map_zero (ιO_ext ep)).symm)

/-- Evaluate a polynomial at the `E₂₁(c)` `q`-series `extE21QSeries`. -/
def evE21Q_O (ep : ExtParams P 𝔫 cl) (M_W : ℕ) (c : F)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) →+*
      FormalQSeries F (extE21Lattice ep M_W) ℂ :=
  MvPolynomial.eval₂Hom (FormalQSeries.constHom.comp (ιO_ext ep))
    (fun j ↦ extE21QSeries ep (extE21Lattice ep M_W) M_W c j)

lemma evE21Q_O_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    (hc_mod : c_σ ≡ galCycloChar ep σ_ext [MOD m_ext ep])
    (hcompat : ∀ o : O_ext ep, σ_ℂ (ιO_ext ep o) = ιO_ext ep (ringOfIntegersAlgEquiv σ_ext o))
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (evE21Q_O ep M_W ((c_σ : F) * c) M) =
      evE21Q_O ep M_W c (σPoly ep σ_ext M) := by
  induction M using MvPolynomial.induction_on with
  | C a =>
    simp only [evE21Q_O, σPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    refine FormalQSeries.ext (funext fun ν ↦ ?_)
    change σ_ℂ (if ν = PosSupport.zero _ then ιO_ext ep a else 0) =
      if ν = PosSupport.zero _ then ιO_ext ep (ringOfIntegersAlgEquiv σ_ext a) else 0
    split_ifs <;> simp [hcompat a]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul (evE21Q_O ep M_W ((c_σ : F) * c)),
      map_mul (TateCuspData.mapFormalQSeries _), hp,
      map_mul (σPoly ep σ_ext), map_mul (evE21Q_O ep M_W c)]
    congr 1
    dsimp only [evE21Q_O, σPoly]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    simpa only [RingEquiv.toRingHom_eq_coe] using extE21QSeries_gal ep σ_ext hyp hc_mod j

end HomogPolynomials

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
