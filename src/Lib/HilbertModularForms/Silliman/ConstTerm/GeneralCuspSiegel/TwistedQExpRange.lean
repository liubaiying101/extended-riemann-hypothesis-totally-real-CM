module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GaloisTensorHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitCompQExp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI

/-!
# Range Equality and Galois Descent Span for `OrbitTwistedQExpData` (`TwistedQExpRange`)

For ANY `td : OrbitTwistedQExpData M 𝔫 c₀ cp` (without `htd_comp`):
1. `exists_comp_eq_qExpO` and `exists_qExpO_eq_comp`: `embOD ∘ td.qExpO` and
   `orbitCompQExpPub td.qd ∘ orbitTwistedValHom` have the exact same image.
2. `exists_qExpO_span_of_k1`: every `td.qd.qExp a` is a finite `OrbitEcyc`-linear combination of
   `embOD (td.qExpO x_i)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section OrbitTwistedRange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `Gal(OrbitEcyc M 𝔫 / M.KGlob)` is abelian. -/
lemma orbitEcyc_gal_comm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    ∀ σ τ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫, σ * τ = τ * σ := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  intro σ τ
  obtain ⟨c_σ, -, -, hσ⟩ := exists_orbitCycExp M 𝔫 σ
  obtain ⟨c_τ, -, -, hτ⟩ := exists_orbitCycExp M 𝔫 τ
  let ζ : OrbitEcyc M 𝔫 := orbitZetaBig M 𝔫
  have hζ : (σ * τ) ζ = (τ * σ) ζ := by
    change σ (τ ζ) = τ (σ ζ)
    rw [hτ, map_pow, hσ, ← pow_mul, map_pow, hτ, ← pow_mul, mul_comm]
  have _ : IsCyclotomicExtension {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫) :=
    isCyclotomicExtension_kGlob_orbitEcyc M 𝔫
  have hadj : Algebra.adjoin M.KGlob {ζ} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_orbitZetaBig M 𝔫)
  exact AlgEquiv.coe_toAlgHom_injective <|
    AlgHom.ext_of_adjoin_eq_top hadj fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; exact hζ

/-- Right Galois action `σ ↦ id ⊗ σ` on `OrbitTwistedField M 𝔫 c₀`. -/
def orbitTwistedRightGalAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) →*
      (OrbitTwistedField M 𝔫 c₀ ≃+* OrbitTwistedField M 𝔫 c₀) := by
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI := kGlobAlgOrbitEcyc M 𝔫
  let A := (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField
  let E := OrbitEcyc M 𝔫
  let rAct (σ : E ≃ₐ[M.KGlob] E) : OrbitCompositumRing M 𝔫 c₀ ≃ₐ[M.KGlob] OrbitCompositumRing M 𝔫 c₀ :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[M.KGlob] A) σ
  have hrAct_tmul (σ : E ≃ₐ[M.KGlob] E) (a : A) (b : E) :
      rAct σ (a ⊗ₜ[M.KGlob] b) = a ⊗ₜ[M.KGlob] σ b := by
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]; rfl
  have hrAct_comm (σ τ : E ≃ₐ[M.KGlob] E) (z : OrbitCompositumRing M 𝔫 c₀) :
      orbitDiagGalAct M 𝔫 c₀ τ (rAct σ z) = rAct σ (orbitDiagGalAct M 𝔫 c₀ τ z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [hrAct_tmul]
      change Algebra.TensorProduct.congr (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 τ)) τ
          (a ⊗ₜ[M.KGlob] σ b) =
        rAct σ (Algebra.TensorProduct.congr (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 τ)) τ
          (a ⊗ₜ[M.KGlob] b))
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, hrAct_tmul]
      congr 1
      exact AlgEquiv.congr_fun (orbitEcyc_gal_comm M 𝔫 τ σ) b
  have hrAct_mem (σ : E ≃ₐ[M.KGlob] E) (x : OrbitTwistedField M 𝔫 c₀) :
      rAct σ x.val.1 ∈ orbitTwistedSubalgebra M 𝔫 c₀ := fun τ ↦ by
    rw [hrAct_comm σ τ x.val.1, x.val.2 τ]
  have hrAct_mul (σ₁ σ₂ : E ≃ₐ[M.KGlob] E) (z : OrbitCompositumRing M 𝔫 c₀) :
      rAct (σ₁ * σ₂) z = rAct σ₁ (rAct σ₂ z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b => rw [hrAct_tmul, hrAct_tmul, hrAct_tmul, AlgEquiv.mul_apply]
  have hrAct_one (z : OrbitCompositumRing M 𝔫 c₀) : rAct 1 z = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul a b => rw [hrAct_tmul, AlgEquiv.one_apply]
  exact
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨⟨rAct σ x.val.1, hrAct_mem σ x⟩⟩
          invFun := fun x ↦ ⟨⟨rAct σ⁻¹ x.val.1, hrAct_mem σ⁻¹ x⟩⟩
          left_inv := fun x ↦ OrbitTwistedField.ext (by
            change rAct σ⁻¹ (rAct σ x.val.1) = x.val.1
            rw [← hrAct_mul, inv_mul_cancel, hrAct_one])
          right_inv := fun x ↦ OrbitTwistedField.ext (by
            change rAct σ (rAct σ⁻¹ x.val.1) = x.val.1
            rw [← hrAct_mul, mul_inv_cancel, hrAct_one])
          map_mul' := fun x y ↦ OrbitTwistedField.ext (map_mul (rAct σ) x.val.1 y.val.1)
          map_add' := fun x y ↦ OrbitTwistedField.ext (map_add (rAct σ) x.val.1 y.val.1) }
      map_one' := RingEquiv.ext fun x ↦ OrbitTwistedField.ext (hrAct_one x.val.1)
      map_mul' := fun σ₁ σ₂ ↦ RingEquiv.ext fun x ↦ OrbitTwistedField.ext (hrAct_mul σ₁ σ₂ x.val.1) }

private lemma twisted_qExp_agree_on_rightFixed
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp) (x : OrbitTwistedField M 𝔫 c₀)
    (hx : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫,
        orbitTwistedRightGalAct M 𝔫 c₀ σ x = x) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
      (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
        (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
      (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom M 𝔫 c₀ x) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let _ := kGlobAlgOrbitEcyc M 𝔫
  have _ : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  have _ : IsGalois M.KGlob (OrbitEcyc M 𝔫) := isGalois_orbitEcyc M 𝔫
  let _ : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have hz : ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫,
      Algebra.TensorProduct.congr
        (AlgEquiv.refl : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField ≃ₐ[M.KGlob] _) σ
        x.val.1 = x.val.1 := fun σ ↦
    congrArg (fun y : OrbitTwistedField M 𝔫 c₀ ↦ y.val.1) (hx σ)
  obtain ⟨a, ha⟩ := exists_tmul_one_of_forall_congr_refl_eq x.val.1 hz
  rw [td.hqExpO_fromK1 x a ha]
  change td.qd.qExp a = orbitCompQExpPub td.qd x.val.1
  rw [ha, orbitCompQExpPub_tmul, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
    (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
    map_one, mul_one]

/-- Every `embOD (td.qExpO x)` lies in the range of `orbitCompQExpPub td.qd ∘ orbitTwistedValHom`. -/
theorem exists_comp_eq_qExpO
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp) (x : OrbitTwistedField M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ y : OrbitTwistedField M 𝔫 c₀,
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
        (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
          (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
        (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom M 𝔫 c₀ y) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ := kGlobAlgOrbitEcyc M 𝔫
  have _ : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  let _ : Fintype (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) := Fintype.ofFinite _
  let _ : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  let φ₁ : OrbitTwistedField M 𝔫 c₀ →+* _ :=
    (orbitCompQExpPub td.qd).comp (orbitTwistedValHom M 𝔫 c₀)
  let φ₂ : OrbitTwistedField M 𝔫 c₀ →+* _ :=
    (mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD).comp td.qExpO
  obtain ⟨σ, hσ⟩ := exists_eq_map_of_agree_on_fixed (orbitTwistedRightGalAct M 𝔫 c₀) φ₁ φ₂
    (fun z hz ↦ (twisted_qExp_agree_on_rightFixed td z hz).symm) x
  exact ⟨orbitTwistedRightGalAct M 𝔫 c₀ σ x, hσ⟩

/-- Every `orbitCompQExpPub td.qd (orbitTwistedValHom y)` lies in the range of `embOD ∘ td.qExpO`. -/
theorem exists_qExpO_eq_comp
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp) (y : OrbitTwistedField M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ x : OrbitTwistedField M 𝔫 c₀,
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
        (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
          (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
        (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom M 𝔫 c₀ y) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ := kGlobAlgOrbitEcyc M 𝔫
  have _ : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  let _ : Fintype (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) := Fintype.ofFinite _
  let _ : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  let φ₁ : OrbitTwistedField M 𝔫 c₀ →+* _ :=
    (mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD).comp td.qExpO
  let φ₂ : OrbitTwistedField M 𝔫 c₀ →+* _ :=
    (orbitCompQExpPub td.qd).comp (orbitTwistedValHom M 𝔫 c₀)
  obtain ⟨σ, hσ⟩ := exists_eq_map_of_agree_on_fixed (orbitTwistedRightGalAct M 𝔫 c₀) φ₁ φ₂
    (fun z hz ↦ twisted_qExp_agree_on_rightFixed td z hz) y
  exact ⟨orbitTwistedRightGalAct M 𝔫 c₀ σ y, hσ.symm⟩

/-- Every `td.qd.qExp a` (`a ∈ K(orbitK1Scheme)`) is a finite `OrbitEcyc`-linear combination of
`embOD (td.qExpO (x i))` with `x i ∈ OrbitTwistedField M 𝔫 c₀`. -/
theorem exists_qExpO_span_of_k1
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp)
    (a : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ (n : ℕ) (x : Fin n → OrbitTwistedField M 𝔫 c₀) (c : Fin n → OrbitEcyc M 𝔫),
      td.qd.qExp a =
        ∑ i, mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
            (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
              (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
            (td.qExpO (x i)) *
          algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _
            (FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div (c i))) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let _ := kGlobAlgOrbitEcyc M 𝔫
  have _ : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  have _ : IsGalois M.KGlob (OrbitEcyc M 𝔫) := isGalois_orbitEcyc M 𝔫
  let _ : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  obtain ⟨n, z, c, hz_inv, hz_eq⟩ := exists_diag_fixed_span_tmul_one
    ((orbitK1ScaleAut M 𝔫 c₀).comp (orbitCycChar M 𝔫)) a
  let y (i : Fin n) : OrbitTwistedField M 𝔫 c₀ := ⟨⟨z i, hz_inv i⟩⟩
  choose x hx using fun i ↦ exists_qExpO_eq_comp td (y i)
  refine ⟨n, x, c, ?_⟩
  have h1 := congrArg (orbitCompQExpPub td.qd) hz_eq
  rw [orbitCompQExpPub_tmul, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
    (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
    map_one, mul_one, map_sum] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_mul, hx i, orbitCompQExpPub_tmul, map_one td.qd.qExp, one_mul]
  rfl

end OrbitTwistedRange

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
