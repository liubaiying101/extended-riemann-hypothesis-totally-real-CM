module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedField
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GaloisIntegralDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Galois Descent of General-`γ` Fourier Expansions on `OrbitTwistedField` (`OrbitTwistedQExpDescent`)

Extends `OrbitK1QExpData.qExp` to `OrbitCompositumRing M 𝔫 c₀` and applies
`galois_integral_descent_to_oGlob` to descend every element of `OrbitTwistedField M 𝔫 c₀` (`L^μ`)
to `FractionRing (FormalQSeries F cp.M_big M.OGlob)` — with ZERO `p`-denominators — at EVERY
`p`-unramified cusp `g ∈ GL2Plus F`, preserving `M.KGlob`-constants and `u^2`-unit invariance.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section TwistedDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `OrbitCompositumRing` `q`-expansion extending `qd.qExp` on `K(U')` and `constHom` on `OrbitEcyc`. -/
def orbitCompQExp {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) :
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    OrbitCompositumRing M 𝔫 c₀ →+* FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) :=
  letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
  letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  letI : Algebra M.KGlob (FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))) :=
    ((algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).comp
      (FormalQSeries.constHom.comp (kGlobToBigCyc M 𝔫 cp.D cp.hD_div))).toAlgebra
  let fL : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →ₐ[M.KGlob]
      FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) :=
    { toRingHom := qd.qExp, commutes' := fun k ↦ qd.hqExp_const k }
  let fR : OrbitEcyc M 𝔫 →ₐ[M.KGlob]
      FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) :=
    { toRingHom := (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).comp
        (FormalQSeries.constHom.comp (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div).toRingHom)
      commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom

lemma orbitCompQExp_tmul {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (a : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫);
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) (b : OrbitEcyc M 𝔫) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    orbitCompQExp qd (a ⊗ₜ[M.KGlob] b) =
      qd.qExp a * algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _
        (FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b)) :=
  letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
  letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  letI : Algebra M.KGlob (FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))) :=
    ((algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).comp
      (FormalQSeries.constHom.comp (kGlobToBigCyc M 𝔫 cp.D cp.hD_div))).toAlgebra
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Bundled descended general-`γ` `q`-expansion on `OrbitTwistedField M 𝔫 c₀` (`L^μ`) into
`Frac(FormalQSeries F cp.M_big M.OGlob)` (ZERO `p`-denominators!) and `M.KGlob`. -/
structure OrbitTwistedQExpData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) where
  qd : OrbitK1QExpData M 𝔫 c₀ cp
  qExpO :
    letI : IsDomain M.OGlob := M.isDomain_OGlob; letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    OrbitTwistedField M 𝔫 c₀ →+* FractionRing (FormalQSeries F cp.M_big M.OGlob)
  qExpK :
    letI : IsDomain M.OGlob := M.isDomain_OGlob; letI : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
    OrbitTwistedField M 𝔫 c₀ →+* FractionRing (FormalQSeries F cp.M_big M.KGlob)
  hqExpO_toK :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
    ∀ x : OrbitTwistedField M 𝔫 c₀,
      mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective M.OGlob M.KGlob) (qExpO x) = qExpK x
  hqExpK_const :
    letI : IsDomain M.OGlob := M.isDomain_OGlob; letI : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
    ∀ k : M.KGlob, qExpK (kGlobToTwistedField M 𝔫 c₀ k) =
      algebraMap (FormalQSeries F cp.M_big M.KGlob) _ (FormalQSeries.constHom k)
  hqExpO_fromK1 :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ (x : OrbitTwistedField M 𝔫 c₀) (a : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField),
      orbitTwistedValHom M 𝔫 c₀ x = a ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) →
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
          (qExpO x) = qd.qExp a
  hqExpO_comp :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ x : OrbitTwistedField M 𝔫 c₀,
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
          (qExpO x) = orbitCompQExp qd (orbitTwistedValHom M 𝔫 c₀ x)
  hqExpO_unit :
    letI : IsDomain M.OGlob := M.isDomain_OGlob; letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    ∀ (u : (𝓞 F)ˣ), (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)} →
    ∀ x : OrbitTwistedField M 𝔫 c₀,
      smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (qExpO x) = qExpO x
  hqExpK_unit :
    letI : IsDomain M.OGlob := M.isDomain_OGlob; letI : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
    ∀ (u : (𝓞 F)ˣ), (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)} →
    ∀ x : OrbitTwistedField M 𝔫 c₀,
      smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (qExpK x) = qExpK x

private lemma orbitCompQExp_int {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (z : OrbitCompositumRing M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ N D_s : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ),
      D_s ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D_s.coeff ν)) ∧
      orbitCompQExp qd z = algebraMap _ _ N / algebraMap _ _ D_s := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let S_int : Subring (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) :=
    coeffInSubring (integralClosure M.OGlob (CyclotomicField cp.D ℚ)).toSubring
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨N_a, D_a, hDa0, hNa_i, hDa_i, ha_eq⟩ := qd.hqExp_int a
    have : NeZero (orbitMBig M 𝔫) := ⟨orbitMBig_ne_zero M 𝔫⟩
    obtain ⟨m, hm_pos, hm_int⟩ := exists_pos_nat_mul_isIntegral_int b
    have hmD_ne0 : (m : CyclotomicField cp.D ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hm_int_KD : IsIntegral M.OGlob (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div ((m : OrbitEcyc M 𝔫) * b)) :=
      isIntegral_oGlob_of_isIntegral_int M 𝔫 cp.D cp.hD_div
        (hm_int.map (RingHom.toIntAlgHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div).toRingHom))
    let cN : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ) :=
      FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div ((m : OrbitEcyc M 𝔫) * b))
    let cD : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ) := FormalQSeries.constHom (m : CyclotomicField cp.D ℚ)
    have hcD_ne0 : cD ≠ 0 := fun h0 ↦ hmD_ne0 (by
      have h1 : cD.coeff (PosSupport.zero cp.M_big) = 0 := congrArg (fun q ↦ q.coeff (PosSupport.zero cp.M_big)) h0
      change (if PosSupport.zero cp.M_big = PosSupport.zero cp.M_big then (m : CyclotomicField cp.D ℚ) else 0) = 0 at h1
      simpa using h1)
    refine ⟨N_a * cN, D_a * cD, mul_ne_zero hDa0 hcD_ne0,
      S_int.mul_mem hNa_i (constHom_mem_coeffInSubring hm_int_KD),
      S_int.mul_mem hDa_i (constHom_mem_coeffInSubring (isIntegral_oGlob_of_isIntegral_int M 𝔫 cp.D cp.hD_div (isIntegral_natCast (a := m)))), ?_⟩
    rw [orbitCompQExp_tmul, ha_eq, map_mul, map_mul]
    let Q_D := FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
    let FQ_D := FractionRing Q_D
    have hmc : algebraMap Q_D FQ_D cN =
        algebraMap Q_D FQ_D cD *
          algebraMap Q_D FQ_D (FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b)) := by
      rw [← map_mul, ← map_mul]; congr 1; simp [cN]
    have hcD_fq : algebraMap Q_D FQ_D cD ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr hcD_ne0
    rw [hmc, div_mul_eq_mul_div, mul_comm (algebraMap Q_D FQ_D cD), ← mul_assoc,
      mul_div_mul_right _ _ hcD_fq, mul_div_right_comm]
  | add x y hx hy =>
    obtain ⟨N₁, D₁, hD1, hN1i, hD1i, h1⟩ := hx
    obtain ⟨N₂, D₂, hD2, hN2i, hD2i, h2⟩ := hy
    have hD1_fq : algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))
        (FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))) D₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD1
    have hD2_fq : algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))
        (FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))) D₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD2
    refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD1 hD2,
      S_int.add_mem (S_int.mul_mem hN1i hD2i) (S_int.mul_mem hN2i hD1i), S_int.mul_mem hD1i hD2i, ?_⟩
    rw [(orbitCompQExp qd).map_add, h1, h2, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hD1_fq hD2_fq]
    ring

private lemma orbitCompQExp_gal {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ (σ : CyclotomicField cp.D ℚ ≃ₐ[M.KGlob] CyclotomicField cp.D ℚ) (z : OrbitCompositumRing M 𝔫 c₀),
      mapFracFormalQSeries cp.M_big σ.toRingHom.injective (orbitCompQExp qd z) =
        orbitCompQExp qd (orbitDiagGalAct M 𝔫 c₀ (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ) z) := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  intro σ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExp qd).map_add, (mapFracFormalQSeries cp.M_big σ.toRingHom.injective).map_add,
      map_add (orbitDiagGalAct M 𝔫 c₀ (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)) x y,
      (orbitCompQExp qd).map_add, hx, hy]
  | tmul a b =>
    rw [orbitCompQExp_tmul, (mapFracFormalQSeries cp.M_big σ.toRingHom.injective).map_mul,
      qd.hqExp_gal hpr σ a, mapFracFormalQSeries_algebraMap]
    have hconst : TateCuspData.mapFormalQSeries σ.toRingHom
        (FormalQSeries.constHom (M := cp.M_big) (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b)) =
        FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div
          (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ b)) := by
      ext ν; change σ (if ν = PosSupport.zero _ then _ else 0) = if ν = PosSupport.zero _ then _ else 0
      split_ifs
      · exact (restrictBigCycGal_commutes M 𝔫 cp.D cp.hD_div σ b).symm
      · exact map_zero σ
    rw [hconst, ← orbitCompQExp_tmul]; congr 1

private lemma orbitCompQExp_unit {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)}) (z : OrbitCompositumRing M 𝔫 c₀) :
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (orbitCompQExp qd z) =
      orbitCompQExp qd z := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExp qd).map_add, (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).map_add, hx, hy]
  | tmul a b =>
    rw [orbitCompQExp_tmul, (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).map_mul,
      qd.hqExp_unit u hu a, smulUnitFrac_algebraMap]
    have hconst : FormalQSeries.smulUnit (M := cp.M_big) (u ^ 2) (unitSq_mem_totallyPositive u)
        (FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b)) =
        FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b) := by
      ext ν
      have hzero : PosSupport.smulUnit (u ^ 2)⁻¹ (inv_mem (unitSq_mem_totallyPositive u)) ν =
          PosSupport.zero cp.M_big ↔ ν = PosSupport.zero cp.M_big := by
        constructor <;> intro h <;> apply Subtype.ext
        · have h1 := congrArg Subtype.val h
          change (((((u ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) * ν.1 = 0 at h1
          have hu0 : (((((u ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (u ^ 2)⁻¹.ne_zero
          exact (mul_eq_zero.mp h1).resolve_left hu0
        · have h1 := congrArg Subtype.val h; change _ * ν.1 = 0; rw [h1]; change _ * (0 : F) = 0; exact mul_zero _
      change (if PosSupport.smulUnit (u ^ 2)⁻¹ (inv_mem (unitSq_mem_totallyPositive u)) ν =
            PosSupport.zero cp.M_big then orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b else 0) =
          if ν = PosSupport.zero cp.M_big then orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b else 0
      by_cases hν : ν = PosSupport.zero cp.M_big
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hzero.mpr hν) h, ite_eq_left_iff.mpr fun h ↦ absurd hν h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hzero.mp h) hν, ite_eq_right_iff.mpr fun h ↦ absurd h hν]
    rw [hconst]

private lemma orbitTwistedQExpO_exists {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M)
    (x : OrbitTwistedField M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ y : FractionRing (FormalQSeries F cp.M_big M.OGlob),
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
        (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
          (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)) y =
        orbitCompQExp qd (orbitTwistedValHom M 𝔫 c₀ x) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let _ : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  exact galois_integral_descent_to_oGlob M 𝔫 cp.D cp.hD_div cp.M_big
    (orbitCompQExp qd (orbitTwistedValHom M 𝔫 c₀ x)) (orbitCompQExp_int qd _) fun σ ↦ by
      rw [orbitCompQExp_gal qd hpr σ]
      change orbitCompQExp qd (orbitDiagGalAct M 𝔫 c₀ _ x.val.1) = orbitCompQExp qd x.val.1
      rw [x.val.2 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)]

private def orbitTwistedQExpO {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    OrbitTwistedField M 𝔫 c₀ →+* FractionRing (FormalQSeries F cp.M_big M.OGlob) :=
  letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let embOD := mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
    (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
      (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
  { toFun := fun x ↦ (orbitTwistedQExpO_exists qd hpr x).choose
    map_one' := embOD.injective (by
      rw [(orbitTwistedQExpO_exists qd hpr 1).choose_spec, embOD.map_one,
        (orbitTwistedValHom M 𝔫 c₀).map_one, (orbitCompQExp qd).map_one])
    map_mul' := fun x y ↦ embOD.injective (by
      rw [(orbitTwistedQExpO_exists qd hpr (x * y)).choose_spec, embOD.map_mul,
        (orbitTwistedQExpO_exists qd hpr x).choose_spec, (orbitTwistedQExpO_exists qd hpr y).choose_spec,
        (orbitTwistedValHom M 𝔫 c₀).map_mul, (orbitCompQExp qd).map_mul])
    map_zero' := embOD.injective (by
      rw [(orbitTwistedQExpO_exists qd hpr 0).choose_spec, embOD.map_zero,
        (orbitTwistedValHom M 𝔫 c₀).map_zero, (orbitCompQExp qd).map_zero])
    map_add' := fun x y ↦ embOD.injective (by
      rw [(orbitTwistedQExpO_exists qd hpr (x + y)).choose_spec, embOD.map_add,
        (orbitTwistedQExpO_exists qd hpr x).choose_spec, (orbitTwistedQExpO_exists qd hpr y).choose_spec,
        (orbitTwistedValHom M 𝔫 c₀).map_add, (orbitCompQExp qd).map_add]) }

private lemma orbitTwistedQExpO_spec {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M)
    (x : OrbitTwistedField M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
      (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
        (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
      (orbitTwistedQExpO qd hpr x) = orbitCompQExp qd (orbitTwistedValHom M 𝔫 c₀ x) :=
  (orbitTwistedQExpO_exists qd hpr x).choose_spec

/-- **Unconditional general-`γ` Galois descent for `OrbitTwistedField M 𝔫 c₀`**: at ANY
`p`-unramified cusp `g ∈ GL2Plus F` (with `primeToPNorm p 𝔫 ∣ orbitDGlob M`), constructs
`OrbitTwistedQExpData M 𝔫 c₀ cp` landing integrally in `Frac(FormalQSeries F cp.M_big M.OGlob)`. -/
theorem exists_orbitTwistedQExpData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) :
    Nonempty (OrbitTwistedQExpData M 𝔫 c₀ cp) := by
  obtain ⟨qd⟩ := exists_orbitK1QExpData M 𝔫 c₀ hg cp
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  have hemb := mapFracFormalQSeriesRing_comp cp.M_big
    (IsFractionRing.injective M.OGlob M.KGlob) (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective
  refine ⟨⟨qd, orbitTwistedQExpO qd hpr,
    (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective M.OGlob M.KGlob)).comp
      (orbitTwistedQExpO qd hpr), fun _ ↦ rfl, fun k ↦ ?_, fun x a hxa ↦ ?_,
    orbitTwistedQExpO_spec qd hpr, fun u hu x ↦ ?_, fun u hu x ↦ ?_⟩⟩
  · apply (mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective).injective
    have h1 := RingHom.congr_fun hemb (orbitTwistedQExpO qd hpr (kGlobToTwistedField M 𝔫 c₀ k))
    change mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective _ =
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD _ at h1
    rw [RingHom.comp_apply, h1, orbitTwistedQExpO_spec]
    have hval : orbitTwistedValHom M 𝔫 c₀ (kGlobToTwistedField M 𝔫 c₀ k) =
        orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) := by
      let _ := isIntegral_orbitBaseScheme M 𝔫 c₀; have _ := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
        (orbitBaseConstHom M 𝔫 c₀ k)) ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) = _
      congr 1; exact RingHom.congr_fun (orbitK1ToBase_comp_constHom M 𝔫 c₀ (muLine P 𝔫)) k
    rw [hval, orbitCompQExp_tmul, qd.hqExp_const k, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
      (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
      (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).map_one, mul_one,
      mapFracFormalQSeriesRing_algebraMap]
    congr 1; ext ν
    change (if ν = PosSupport.zero _ then _ else 0) = kGlobToBigCyc M 𝔫 cp.D cp.hD_div (if ν = PosSupport.zero _ then k else 0)
    split_ifs <;> simp
  · rw [orbitTwistedQExpO_spec, hxa, orbitCompQExp_tmul, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
      (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
      (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).map_one, mul_one]
  · apply (mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD).injective
    have hc := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac cp.M_big
      (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) hιOD (u ^ 2) (unitSq_mem_totallyPositive u)) (orbitTwistedQExpO qd hpr x)
    exact hc.trans (by rw [RingHom.comp_apply, orbitTwistedQExpO_spec, orbitCompQExp_unit qd u hu, ← orbitTwistedQExpO_spec qd hpr x])
  · apply (mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective).injective
    have hc := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac cp.M_big
      (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective (u ^ 2) (unitSq_mem_totallyPositive u))
      (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective M.OGlob M.KGlob) (orbitTwistedQExpO qd hpr x))
    have h1 := RingHom.congr_fun hemb (orbitTwistedQExpO qd hpr x)
    change mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective _ =
      mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD _ at h1
    change mapFracFormalQSeriesRing cp.M_big _ (smulUnitFrac cp.M_big (u ^ 2) _ _) = _
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc
    rw [RingHom.comp_apply, hc, h1, orbitTwistedQExpO_spec, orbitCompQExp_unit qd u hu, ← orbitTwistedQExpO_spec qd hpr x]

end TwistedDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
