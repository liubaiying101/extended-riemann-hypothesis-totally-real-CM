module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Compositum-Compatible `OrbitTwistedQExpData` (`OrbitCompQExp`)

Public-witness version of `OrbitTwistedQExpDescent.exists_orbitTwistedQExpData`, exposing
`orbitCompQExpPub` and the explicit compositum compatibility property `htd_comp`:
`mapFracFormalQSeriesRing ... (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom x)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section TwistedCompData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Compositum `q`-expansion `K(U'_{c₀, muLine}) ⊗[M.KGlob] OrbitEcyc →+* Frac(FormalQSeries ... K_D)`. -/
def orbitCompQExpPub {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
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

lemma orbitCompQExpPub_tmul {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (a : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫);
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) (b : OrbitEcyc M 𝔫) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    orbitCompQExpPub qd (a ⊗ₜ[M.KGlob] b) =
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

private lemma orbitCompQExpPub_int {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (z : OrbitCompositumRing M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∃ N D_s : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ),
      D_s ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D_s.coeff ν)) ∧
      orbitCompQExpPub qd z = algebraMap _ _ N / algebraMap _ _ D_s := by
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
    rw [orbitCompQExpPub_tmul, ha_eq, map_mul, map_mul]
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
    rw [(orbitCompQExpPub qd).map_add, h1, h2, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hD1_fq hD2_fq]
    ring

private lemma orbitCompQExpPub_gal {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ (σ : CyclotomicField cp.D ℚ ≃ₐ[M.KGlob] CyclotomicField cp.D ℚ) (z : OrbitCompositumRing M 𝔫 c₀),
      mapFracFormalQSeries cp.M_big σ.toRingHom.injective (orbitCompQExpPub qd z) =
        orbitCompQExpPub qd (orbitDiagGalAct M 𝔫 c₀ (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ) z) := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  intro σ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExpPub qd).map_add, (mapFracFormalQSeries cp.M_big σ.toRingHom.injective).map_add,
      map_add (orbitDiagGalAct M 𝔫 c₀ (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)) x y,
      (orbitCompQExpPub qd).map_add, hx, hy]
  | tmul a b =>
    rw [orbitCompQExpPub_tmul, (mapFracFormalQSeries cp.M_big σ.toRingHom.injective).map_mul,
      qd.hqExp_gal hpr σ a, mapFracFormalQSeries_algebraMap]
    have hconst : TateCuspData.mapFormalQSeries σ.toRingHom
        (FormalQSeries.constHom (M := cp.M_big) (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div b)) =
        FormalQSeries.constHom (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div
          (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ b)) := by
      ext ν; change σ (if ν = PosSupport.zero _ then _ else 0) = if ν = PosSupport.zero _ then _ else 0
      split_ifs
      · exact (restrictBigCycGal_commutes M 𝔫 cp.D cp.hD_div σ b).symm
      · exact map_zero σ
    rw [hconst, ← orbitCompQExpPub_tmul]; congr 1

private lemma orbitCompQExpPub_unit {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} {cp : OrbitCuspParams M 𝔫 c₀ g}
    (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)}) (z : OrbitCompositumRing M 𝔫 c₀) :
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (orbitCompQExpPub qd z) =
      orbitCompQExpPub qd z := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExpPub qd).map_add, (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).map_add, hx, hy]
  | tmul a b =>
    rw [orbitCompQExpPub_tmul, (smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u)).map_mul,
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

/-- Unconditional `OrbitTwistedQExpData` at ANY `p`-unramified cusp `g_q ∈ GL2Plus F` together
with explicit compositum compatibility `htd_comp`. -/
theorem exists_orbitTwistedQExpData_comp (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) :
    ∃ td : OrbitTwistedQExpData M 𝔫 c₀ cp,
      letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
      ∀ x : OrbitTwistedField M 𝔫 c₀,
        mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))
          (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom M 𝔫 c₀ x) := by
  obtain ⟨qd⟩ := exists_orbitK1QExpData M 𝔫 c₀ hg cp
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let : IsDomain M.OGlob := M.isDomain_OGlob
  let := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); let := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  have hex (x : OrbitTwistedField M 𝔫 c₀) :
      ∃ y : FractionRing (FormalQSeries F cp.M_big M.OGlob),
        mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD y =
          orbitCompQExpPub qd (orbitTwistedValHom M 𝔫 c₀ x) :=
    galois_integral_descent_to_oGlob M 𝔫 cp.D cp.hD_div cp.M_big
      (orbitCompQExpPub qd (orbitTwistedValHom M 𝔫 c₀ x)) (orbitCompQExpPub_int qd _) fun σ ↦ by
        rw [orbitCompQExpPub_gal qd hpr σ]
        change orbitCompQExpPub qd (orbitDiagGalAct M 𝔫 c₀ _ x.val.1) = orbitCompQExpPub qd x.val.1
        rw [x.val.2 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)]
  let embOD := mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) cp.M_big hιOD
  let qO : OrbitTwistedField M 𝔫 c₀ →+* FractionRing (FormalQSeries F cp.M_big M.OGlob) :=
    { toFun := fun x ↦ (hex x).choose
      map_one' := embOD.injective (by
        rw [(hex 1).choose_spec, embOD.map_one, (orbitTwistedValHom M 𝔫 c₀).map_one,
          (orbitCompQExpPub qd).map_one])
      map_mul' := fun x y ↦ embOD.injective (by
        rw [(hex (x * y)).choose_spec, embOD.map_mul, (hex x).choose_spec, (hex y).choose_spec,
          (orbitTwistedValHom M 𝔫 c₀).map_mul, (orbitCompQExpPub qd).map_mul])
      map_zero' := embOD.injective (by
        rw [(hex 0).choose_spec, embOD.map_zero, (orbitTwistedValHom M 𝔫 c₀).map_zero,
          (orbitCompQExpPub qd).map_zero])
      map_add' := fun x y ↦ embOD.injective (by
        rw [(hex (x + y)).choose_spec, embOD.map_add, (hex x).choose_spec, (hex y).choose_spec,
          (orbitTwistedValHom M 𝔫 c₀).map_add, (orbitCompQExpPub qd).map_add]) }
  have hqO_spec (x : OrbitTwistedField M 𝔫 c₀) :
      embOD (qO x) = orbitCompQExpPub qd (orbitTwistedValHom M 𝔫 c₀ x) := (hex x).choose_spec
  have hemb := mapFracFormalQSeriesRing_comp cp.M_big
    (IsFractionRing.injective M.OGlob M.KGlob) (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective
  refine ⟨⟨qd, qO, (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective M.OGlob M.KGlob)).comp qO,
    fun _ ↦ rfl, fun k ↦ ?_, fun x a hxa ↦ ?_, hqO_spec, fun u hu x ↦ ?_, fun u hu x ↦ ?_⟩,
    hqO_spec⟩
  · apply (mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective).injective
    have h1 := RingHom.congr_fun hemb (qO (kGlobToTwistedField M 𝔫 c₀ k))
    change mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective _ =
      embOD _ at h1
    rw [RingHom.comp_apply, h1, hqO_spec]
    have hval : orbitTwistedValHom M 𝔫 c₀ (kGlobToTwistedField M 𝔫 c₀ k) =
        orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) := by
      let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) :=
        isIntegral_orbitBaseScheme M 𝔫 c₀
      have _ := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
        (orbitBaseConstHom M 𝔫 c₀ k)) ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) = _
      congr 1; exact RingHom.congr_fun (orbitK1ToBase_comp_constHom M 𝔫 c₀ (muLine P 𝔫)) k
    rw [hval, orbitCompQExpPub_tmul, qd.hqExp_const k, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
      (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
      (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).map_one, mul_one,
      mapFracFormalQSeriesRing_algebraMap]
    congr 1; ext ν
    change (if ν = PosSupport.zero _ then _ else 0) = kGlobToBigCyc M 𝔫 cp.D cp.hD_div (if ν = PosSupport.zero _ then k else 0)
    split_ifs <;> simp
  · rw [show mapFracFormalQSeriesRing cp.M_big (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) _ (qO x) = embOD (qO x) from rfl,
      hqO_spec, hxa, orbitCompQExpPub_tmul, map_one (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div),
      (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
      (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).map_one, mul_one]
  · apply embOD.injective
    have hc := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac cp.M_big
      (f := oGlobToBigCyc M 𝔫 cp.D cp.hD_div) hιOD (u ^ 2) (unitSq_mem_totallyPositive u)) (qO x)
    exact hc.trans (by
      rw [RingHom.comp_apply]
      change _ = embOD (qO x)
      rw [hqO_spec, orbitCompQExpPub_unit qd u hu, ← hqO_spec])
  · apply (mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective).injective
    have hc := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac cp.M_big
      (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective (u ^ 2) (unitSq_mem_totallyPositive u))
      (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective M.OGlob M.KGlob) (qO x))
    have h1 := RingHom.congr_fun hemb (qO x)
    change mapFracFormalQSeriesRing cp.M_big (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective _ = embOD _ at h1
    change mapFracFormalQSeriesRing cp.M_big _ (smulUnitFrac cp.M_big (u ^ 2) _ _) = _
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc
    rw [RingHom.comp_apply, hc, h1, hqO_spec, orbitCompQExpPub_unit qd u hu, ← hqO_spec]

end TwistedCompData

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
