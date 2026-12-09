module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLevel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnfold
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsNorm
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorAbelian
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Center-unit norm subgroups, projective-to-strict unfolding, and finiteness

* `quadCenterNormSub`: subgroup `N_{F₀/F}(Z_{K₁(𝔫₀)}) ≤ gl2CenterUnitsIn 𝔫`, finite-index in
  `gl2CenterUnitsIn 𝔫`, with image in `quadRamBaseSubgroup F d 𝔫`.
* `quadZ0NormOne` / `quadZ0Rel`: norm-1 central units `Z₀¹` modulo `(1 - σ) Z₀` (finite).
* `twistedProj_orbital_eq_strict`: unfolds `quadTwistedEllDoubleCosetSetoid` (`P_γ`) to strict
  centralizer `T_γ = {t | t γ σ(t)⁻¹ = γ}` with center `Z₀ ⊓ T_γ` and constant `[Z₀¹ : Z₀_rel]⁻¹`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section CenterUnitHelpers

lemma gl2CenterUnitsIn_comm_gl2 {K : Type*} [Field K] [NumberField K] {𝔫 : (Ideal (𝓞 K))⁰}
    {z : GL (Fin 2) K} (hz : z ∈ gl2CenterUnitsIn 𝔫) (g : GL (Fin 2) K) :
    z * g = g * z := by
  obtain ⟨⟨a, rfl⟩, _⟩ := hz
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma exists_ringUnit_of_mem_gl2CenterUnitsIn {K : Type*} [Field K] [NumberField K]
    {𝔫 : (Ideal (𝓞 K))⁰} {z : GL (Fin 2) K} (hz : z ∈ gl2CenterUnitsIn 𝔫) :
    ∃ ε : (𝓞 K)ˣ, z = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) ∧
      scalarGL (Units.map (algebraMap (𝓞 K) (New.𝔸f K)).toMonoidHom ε) ∈ K1 𝔫 := by
  obtain ⟨⟨a, ha⟩, hK⟩ := hz
  obtain ⟨ε, hε, hεK⟩ := exists_ringOfIntegers_unit_of_scalar_mem_gl2CenterUnitsIn 𝔫
    (a := a) ⟨⟨a, rfl⟩, ha ▸ hK⟩
  exact ⟨ε, by rw [← ha, hε], hεK⟩

def gl2CenterUnitsInToUnit {K : Type*} [Field K] [NumberField K] (𝔫 : (Ideal (𝓞 K))⁰) :
    gl2CenterUnitsIn 𝔫 →* (𝓞 K)ˣ where
  toFun z := (exists_ringUnit_of_mem_gl2CenterUnitsIn z.2).choose
  map_one' := by
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have h1 := (exists_ringUnit_of_mem_gl2CenterUnitsIn (1 : gl2CenterUnitsIn 𝔫).2).choose_spec.1
    have h00 := congrArg (fun M : GL (Fin 2) K ↦ M.1 0 0) h1.symm
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using h00
  map_mul' x y := by
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hxy := (exists_ringUnit_of_mem_gl2CenterUnitsIn (x * y).2).choose_spec.1
    have hx := (exists_ringUnit_of_mem_gl2CenterUnitsIn x.2).choose_spec.1
    have hy := (exists_ringUnit_of_mem_gl2CenterUnitsIn y.2).choose_spec.1
    have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom
          ((exists_ringUnit_of_mem_gl2CenterUnitsIn (x * y).2).choose)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom
          ((exists_ringUnit_of_mem_gl2CenterUnitsIn x.2).choose *
           (exists_ringUnit_of_mem_gl2CenterUnitsIn y.2).choose)) := by
      rw [← hxy, map_mul, map_mul]
      calc ((x * y : gl2CenterUnitsIn 𝔫) : GL (Fin 2) K)
          = x.1 * y.1 := rfl
        _ = _ := by rw [← hx, ← hy]
    have h00 := congrArg (fun M : GL (Fin 2) K ↦ M.1 0 0) hmul
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using h00

lemma gl2CenterUnitsInToUnit_spec {K : Type*} [Field K] [NumberField K] (𝔫 : (Ideal (𝓞 K))⁰)
    (z : gl2CenterUnitsIn 𝔫) :
    z.1 = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom (gl2CenterUnitsInToUnit 𝔫 z)) ∧
      scalarGL (Units.map (algebraMap (𝓞 K) (New.𝔸f K)).toMonoidHom
        (gl2CenterUnitsInToUnit 𝔫 z)) ∈ K1 𝔫 :=
  (exists_ringUnit_of_mem_gl2CenterUnitsIn z.2).choose_spec

lemma gl2CenterUnitsInToUnit_injective {K : Type*} [Field K] [NumberField K] (𝔫 : (Ideal (𝓞 K))⁰) :
    Function.Injective (gl2CenterUnitsInToUnit 𝔫) := fun x y h ↦ Subtype.ext <| by
  rw [(gl2CenterUnitsInToUnit_spec 𝔫 x).1, (gl2CenterUnitsInToUnit_spec 𝔫 y).1, h]

lemma map_scalar_gl2 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (u : Aˣ) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom u) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [Matrix.GeneralLinearGroup.map_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar]

end CenterUnitHelpers

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section CenterNormSubgroup

lemma diagEmb_quadSigmaGL2 {d : ℕ} (g : GL (Fin 2) (quadExtField F d)) :
    diagEmb (quadSigmaGL2 F d g) = quadSigmaGL2Adele F d (diagEmb g) := by
  apply Units.ext; apply Matrix.ext; intro i j
  rw [quadSigmaGL2Adele, Matrix.GeneralLinearGroup.map_apply]
  change algebraMap (quadExtField F d) (New.𝔸f (quadExtField F d))
      ((quadSigmaGL2 F d g).1 i j) =
    quadSigmaAdele F d (algebraMap (quadExtField F d) (New.𝔸f (quadExtField F d)) (g.1 i j))
  rw [quadSigmaAdele, New.adeleMap_algebraMap]; rfl

lemma quadSigmaGL2_mem_Z0 {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {z₀ : GL (Fin 2) (quadExtField F d)}
    (hz : z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    quadSigmaGL2 F d z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
  obtain ⟨⟨a, rfl⟩, hK⟩ := hz
  refine ⟨⟨Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a,
    by rw [quadSigmaGL2, map_scalar_gl2]⟩, ?_⟩
  change diagEmb (quadSigmaGL2 F d (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) ∈
    K1 (quadExtLevel F d 𝔫)
  rw [diagEmb_quadSigmaGL2]
  exact quadSigmaGL2Adele_mem_K1 F 𝔫 hK

lemma map_mem_Z0_of_mem_Z {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {z : GL (Fin 2) F}
    (hz : z ∈ gl2CenterUnitsIn 𝔫) :
    Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z ∈
      gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
  obtain ⟨ε, rfl, _⟩ := exists_ringUnit_of_mem_gl2CenterUnitsIn hz
  let ε₀ : (𝓞 (quadExtField F d))ˣ :=
    Units.map (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d))).toMonoidHom ε
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d))
      (Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)).toMonoidHom ε₀) := by
    rw [map_scalar_gl2]; congr 1
  rw [hmap]
  refine ⟨⟨_, rfl⟩, ?_⟩
  change diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2)
    (Units.map (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)).toMonoidHom ε₀)) ∈
    K1 (quadExtLevel F d 𝔫)
  rw [diagEmb_scalar_eq_scalarGL]
  have h1 : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ∈ K1 𝔫 := hz.2
  rw [diagEmb_scalar_eq_scalarGL, mem_K1_iff_forall_evalAt_factor] at h1
  rw [mem_K1_iff_forall_evalAt_factor]
  intro w
  let v := w.below F
  have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hv := h1 v
  rw [mem_localK1_iff_factor] at hv ⊢
  have hev : ∀ (i j : Fin 2),
      ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
        (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
          (New.𝔸f (quadExtField F d))).toMonoidHom ε₀))).1 i j) =
      New.locMap (algebraMap F (quadExtField F d)) rfl
        ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom v)
          (scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε))).1 i j) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, adeleEvalRingHom, ε₀,
        RingOfIntegers.mapRingHom]
    · change algebraMap (quadExtField F d) (New.LocField w) (algebraMap F (quadExtField F d) (ε : F)) =
        New.locMap (algebraMap F (quadExtField F d)) rfl (algebraMap F (New.LocField v) (ε : F))
      exact (New.locMap_algebraMap (algebraMap F (quadExtField F d)) rfl (ε : F)).symm
    · change algebraMap (quadExtField F d) (New.LocField w) (algebraMap F (quadExtField F d) (ε : F)) =
        New.locMap (algebraMap F (quadExtField F d)) rfl (algebraMap F (New.LocField v) (ε : F))
      exact (New.locMap_algebraMap (algebraMap F (quadExtField F d)) rfl (ε : F)).symm
  obtain ⟨e, -, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) rfl
  have hint_w : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
      (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε₀)) ∈ New.localIntGL (Fin 2) w := by
    rw [New.mem_intGL]
    have hdiag_val (u : (𝓞 (quadExtField F d))ˣ) (i j : Fin 2) :
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
          (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
            (New.𝔸f (quadExtField F d))).toMonoidHom u))).1 i j ∈ New.LocInt w := by
      have hm : algebraMap (quadExtField F d) (New.𝔸f (quadExtField F d))
          ((algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)) (u : 𝓞 _)) ∈
          integralAdeles (𝓞 (quadExtField F d)) (quadExtField F d) :=
        (algebraMap_mem_integralAdeles_iff (R := 𝓞 (quadExtField F d)) _).mpr ⟨(u : 𝓞 _), rfl⟩
      fin_cases i <;> fin_cases j
      · rw [New.mem_LocInt]
        exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (mem_integralAdeles.mp hm w)
      · simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
      · simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
      · rw [New.mem_LocInt]
        exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (mem_integralAdeles.mp hm w)
    have hinv_mat (i j : Fin 2) :
        ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
          (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
            (New.𝔸f (quadExtField F d))).toMonoidHom ε₀)))⁻¹).1 i j =
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
          (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
            (New.𝔸f (quadExtField F d))).toMonoidHom ε₀⁻¹))).1 i j :=
      congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 i j) (by rw [← map_inv, ← map_inv, ← map_inv])
    exact ⟨hdiag_val ε₀, fun i j ↦ by rw [hinv_mat i j]; exact hdiag_val ε₀⁻¹ i j⟩
  have he_eq : e = w.asIdeal.ramificationIdx (𝓞 F) := by
    obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
    have h1' := he_pow (algebraMap F (New.LocField v) (ϖ : F))
    have hpow : (WithZero.exp (-1 : ℤ)) ^ w.asIdeal.ramificationIdx (𝓞 F) =
        WithZero.exp (-(w.asIdeal.ramificationIdx (𝓞 F) : ℤ)) := by
      rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    have hpow_e : (WithZero.exp (-1 : ℤ)) ^ e = WithZero.exp (-(e : ℤ)) := by
      rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, New.v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver (quadExtField F d) v w (ϖ : F),
      HeightOneSpectrum.valuation_of_algebraMap, hϖ, hpow, hpow_e, WithZero.exp_inj] at h1'
    simp only [neg_inj] at h1'
    exact_mod_cast h1'.symm
  have hcount : FractionalIdeal.count (quadExtField F d) w
        ((quadExtLevel F d 𝔫).1 : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) =
      (e : ℤ) * FractionalIdeal.count F v (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hI0 : 𝔫.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    have hJ0 : (quadExtLevel F d 𝔫).1 ≠ 0 := by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadExtLevel F d 𝔫).2
    rw [FractionalIdeal.count_coeIdeal _ _ hJ0, FractionalIdeal.count_coeIdeal _ _ hI0,
      Ideal.count_associates_factors_eq hJ0 w.isPrime w.ne_bot,
      Ideal.count_associates_factors_eq hI0 v.isPrime v.ne_bot,
      w.count_normalizedFactors_eq_multiplicity hJ0, v.count_normalizedFactors_eq_multiplicity hI0]
    have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
      (R := 𝓞 F) (S := 𝓞 (quadExtField F d)) (I := 𝔫.1) hI0 v.irreducible w.irreducible w.ne_bot
    have hJeq : Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1 = (quadExtLevel F d 𝔫).1 := rfl
    rw [hJeq, Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, ← he_eq,
      (FiniteMultiplicity.of_prime_left v.prime hI0).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left w.prime hJ0).emultiplicity_eq_multiplicity] at hmult
    exact_mod_cast ENat.natCast_inj.mp hmult
  refine ⟨hint_w, ?_, ?_⟩
  · have h10 : (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
        (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
          (New.𝔸f (quadExtField F d))).toMonoidHom ε₀))).1 1 0 = 0 := by
      simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
    rw [h10, map_zero]; exact zero_le
  · have h11sub : (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w)
        (scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
          (New.𝔸f (quadExtField F d))).toMonoidHom ε₀))).1 1 1 - 1 =
        New.locMap (algebraMap F (quadExtField F d)) rfl
          ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom v)
            (scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε))).1 1 1 - 1) := by
      rw [hev 1 1, map_sub, map_one]
    rw [h11sub, he_pow, hcount]
    have hp := pow_le_pow_left' hv.2.2 e
    rwa [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul] at hp

/-- Subgroup `N_{F₀/F}(Z_{K₁(𝔫₀)})` inside `GL₂(F)`. -/
def quadCenterNormSub (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) F) where
  carrier := {z | ∃ z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫),
    Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z = quadTwistedNormGL2 F d z₀}
  one_mem' := ⟨1, one_mem _, by simp [quadTwistedNormGL2]⟩
  mul_mem' {a b} := by
    rintro ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩
    refine ⟨za * zb, (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).mul_mem hza hzb, ?_⟩
    rw [map_mul, ha, hb, quadTwistedNormGL2, quadTwistedNormGL2, quadTwistedNormGL2, map_mul]
    have hc1 := gl2CenterUnitsIn_comm_gl2 hzb (quadSigmaGL2 F d za)
    calc (za * quadSigmaGL2 F d za) * (zb * quadSigmaGL2 F d zb)
        = za * (quadSigmaGL2 F d za * zb) * quadSigmaGL2 F d zb := by group
      _ = za * (zb * quadSigmaGL2 F d za) * quadSigmaGL2 F d zb := by rw [← hc1]
      _ = (za * zb) * (quadSigmaGL2 F d za * quadSigmaGL2 F d zb) := by group
  inv_mem' {a} := by
    rintro ⟨za, hza, ha⟩
    refine ⟨za⁻¹, (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).inv_mem hza, ?_⟩
    rw [map_inv, ha, quadTwistedNormGL2, quadTwistedNormGL2, map_inv, mul_inv_rev,
      gl2CenterUnitsIn_comm_gl2 ((gl2CenterUnitsIn _).inv_mem (quadSigmaGL2_mem_Z0 F 𝔫 hza)) za⁻¹]

lemma diagEmb_mem_quadRamBase_of_mem_quadCenterNormSub {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {z : GL (Fin 2) F} (hz : z ∈ quadCenterNormSub F d 𝔫) :
    z ∈ gl2CenterUnitsIn 𝔫 ∧ diagEmb z ∈ quadRamBaseSubgroup F d 𝔫 := by
  obtain ⟨z₀, hz₀, hnorm⟩ := hz
  obtain ⟨ε₀, rfl, hε₀K⟩ := exists_ringUnit_of_mem_gl2CenterUnitsIn hz₀
  let a₀ : (quadExtField F d)ˣ :=
    Units.map (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d)).toMonoidHom ε₀
  let nF : Fˣ := Units.map (Algebra.norm F) a₀
  have hmap_eq : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) nF) =
      quadTwistedNormGL2 F d (Matrix.GeneralLinearGroup.scalar (Fin 2) a₀) := by
    rw [map_scalar_gl2, quadTwistedNormGL2, quadSigmaGL2, map_scalar_gl2, ← map_mul]
    congr 1; apply Units.ext; exact algebraMap_norm_eq_mul_sigma F h2 hσ a₀.1
  have hz_eq : z = Matrix.GeneralLinearGroup.scalar (Fin 2) nF := by
    apply Units.ext; apply Matrix.ext; intro i j
    apply (algebraMap F (quadExtField F d)).injective
    have hm := congrArg (fun M : GL (Fin 2) (quadExtField F d) ↦ M.1 i j)
      (hnorm.trans hmap_eq.symm)
    simpa [Matrix.GeneralLinearGroup.map_apply] using hm
  let u₀ := unitEmbedding (𝓞 (quadExtField F d)) (quadExtField F d) a₀
  have hu₀_mem : u₀ ∈ integralUnits (𝓞 (quadExtField F d)) (quadExtField F d) :=
    mem_integralUnits_iff_val_mem_and_inv_mem.mpr
      ⟨(algebraMap_mem_integralAdeles_iff (R := 𝓞 (quadExtField F d)) _).mpr ⟨ε₀, rfl⟩,
       (algebraMap_mem_integralAdeles_iff (R := 𝓞 (quadExtField F d)) _).mpr
        ⟨((ε₀⁻¹ : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)), rfl⟩⟩
  have hu₀_cong : (⟨(u₀ : New.𝔸f (quadExtField F d)),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu₀_mem).1⟩ - 1 :
        integralAdeles (𝓞 (quadExtField F d)) (quadExtField F d)) ∈
      completedIdeal (quadExtField F d) (quadExtLevel F d 𝔫).1 := by
    rw [K1, mem_level1_iff] at hε₀K; exact hε₀K.2.2.2
  have hram := scalarGL_quadNormIdele_mem_quadRamBaseSubgroup F hd hd8 h2 hσ 𝔫 hsplit_n
    hu₀_mem hu₀_cong
  have hdiag : diagEmb z = scalarGL (quadNormIdele F d hσ u₀) := by
    rw [hz_eq, quadNormIdele_unitEmbedding F h2 hσ]
    apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, unitEmbedding, nF]
  rw [← hdiag] at hram
  exact ⟨⟨⟨nF, hz_eq.symm⟩, hram.1⟩, hram⟩

lemma finite_Z_quot_normSub {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (gl2CenterUnitsIn 𝔫 ⧸ (quadCenterNormSub F d 𝔫).subgroupOf (gl2CenterUnitsIn 𝔫)) := by
  let _ : CommGroup (gl2CenterUnitsIn 𝔫) :=
    { mul_comm := fun a b ↦ Subtype.ext (gl2CenterUnitsIn_comm_gl2 a.2 b.1) }
  let N := (quadCenterNormSub F d 𝔫).subgroupOf (gl2CenterUnitsIn 𝔫)
  have hfin_top : Finite (↥(⊤ : Subgroup (gl2CenterUnitsIn 𝔫)) ⧸ N.subgroupOf ⊤) := by
    refine finite_quot_of_sq_le_of_inj_units (K := F) (H := ⊤) (N := N) le_top
      ((gl2CenterUnitsInToUnit 𝔫).comp (⊤ : Subgroup (gl2CenterUnitsIn 𝔫)).subtype)
      (fun a b h ↦ Subtype.ext ((gl2CenterUnitsInToUnit_injective 𝔫) h)) ?_
    intro z _; change (z.1 ^ 2) ∈ quadCenterNormSub F d 𝔫
    refine ⟨Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z.1,
      map_mem_Z0_of_mem_Z F 𝔫 z.2, ?_⟩
    rw [quadTwistedNormGL2]
    have hσ_eq : quadSigmaGL2 F d (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z.1) =
        Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z.1 :=
      Units.ext <| Matrix.ext fun i j ↦ (quadExtGalAut F d).commutes (z.1.1 i j)
    rw [hσ_eq, ← map_mul, ← sq]
  exact Finite.of_equiv _
    { toFun := (Quotient.map' (fun z : ↥(⊤ : Subgroup (gl2CenterUnitsIn 𝔫)) ↦ z.1) fun _ _ h ↦
        QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)) :
        (↥(⊤ : Subgroup (gl2CenterUnitsIn 𝔫)) ⧸ N.subgroupOf ⊤) → (gl2CenterUnitsIn 𝔫 ⧸ N))
      invFun := (Quotient.map' (fun z : gl2CenterUnitsIn 𝔫 ↦ ⟨z, trivial⟩) fun _ _ h ↦
        QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.leftRel_apply.mp h)) :
        (gl2CenterUnitsIn 𝔫 ⧸ N) → (↥(⊤ : Subgroup (gl2CenterUnitsIn 𝔫)) ⧸ N.subgroupOf ⊤))
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }

end CenterNormSubgroup

end Lib.HilbertGalois
