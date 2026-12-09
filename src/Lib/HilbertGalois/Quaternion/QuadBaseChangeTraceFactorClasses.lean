module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClass
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorHilbert90
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
public import Lib.HilbertGalois.Quaternion.QuadRamLevel
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
public import Mathlib.Topology.Sheaves.Presheaf
import Lib.HilbertGalois.Quaternion.LevelIsotypic
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNorm
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global class correspondence for quadratic base change
Subgroups `Z_N`, `Z_𝔪`, `Z_𝔫`, `Z_cap`, fiber cardinality of `ConjClasses.map`, and `quadNormClassMap`.
-/

@[expose] public section
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField
namespace Lib.HilbertGalois
section SubgroupsAndFiniteness

private lemma comm_of_mem_gl2CenterUnits {K : Type*} [Field K] {z : GL (Fin 2) K}
    (hz : z ∈ gl2CenterUnits K) (g : GL (Fin 2) K) : z * g = g * z := by
  obtain ⟨a, rfl⟩ := hz; apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma normal_of_le_gl2CenterUnits {F : Type*} [Field F] {Z : Subgroup (GL (Fin 2) F)} (hZ : Z ≤ gl2CenterUnits F) : Z.Normal where
  conj_mem z hz g := by rw [← comm_of_mem_gl2CenterUnits (hZ hz) g, mul_inv_cancel_right]; exact hz

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private abbrev mapGL (d : ℕ) := Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap F (quadExtField F d))

lemma quadCenterNormSub_le_gl2CenterUnits (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : quadCenterNormSub F d 𝔫 ≤ gl2CenterUnits F := by
  rintro z ⟨z₀, hz₀, hnorm⟩; obtain ⟨a₀, ha₀⟩ := hz₀.1
  have hm : mapGL F d z = Matrix.GeneralLinearGroup.scalar (Fin 2) (a₀ * Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a₀) := by
    have hσa₀ : quadSigmaGL2 F d z₀ = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a₀) := by rw [← ha₀, quadSigmaGL2, map_scalar_gl2]
    rw [hnorm, quadTwistedNormGL2, hσa₀, ← ha₀, map_mul]
  have hinj := (algebraMap F (quadExtField F d)).injective
  have hent (i j : Fin 2) := congrArg (fun M : GL (Fin 2) (quadExtField F d) ↦ M.1 i j) hm
  have hz01 : z.1 0 1 = 0 := hinj (by simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar] using hent 0 1)
  have hz10 : z.1 1 0 = 0 := hinj (by simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar] using hent 1 0)
  have hz00 : z.1 0 0 = z.1 1 1 :=
    hinj (by simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar] using (hent 0 0).trans (hent 1 1).symm)
  have hne : z.1 0 0 ≠ 0 := fun h0 ↦ z.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, hz01]; ring)
  refine ⟨Units.mk0 (z.1 0 0) hne, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, hz01, hz10, hz00]

instance instNormal_quadCenterNormSub (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (quadCenterNormSub F d 𝔫).Normal :=
  normal_of_le_gl2CenterUnits (quadCenterNormSub_le_gl2CenterUnits F d 𝔫)

lemma quadCenterNormSub_le_Z (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : quadCenterNormSub F d 𝔫 ≤ gl2CenterUnitsIn 𝔫 := by
  intro z hz; refine ⟨quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hz, ?_⟩; obtain ⟨z₀, hz₀, hnorm⟩ := hz
  have hK0 : diagEmb (mapGL F d z) ∈ K1 (quadExtLevel F d 𝔫) :=
    ((by rw [hnorm, quadTwistedNormGL2]; exact (gl2CenterUnitsIn _).mul_mem hz₀ (quadSigmaGL2_mem_Z0 F 𝔫 hz₀) :
      mapGL F d z ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫))).2
  show diagEmb z ∈ K1 𝔫; rw [mem_K1_iff_forall_evalAt_factor] at hK0 ⊢; intro v
  obtain ⟨w, rfl⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
  have hwK := (mem_localK1_iff_factor (quadExtLevel F d 𝔫) w _).mp (hK0 w)
  have _ : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩; have _ : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  obtain ⟨e, -, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl
  have he_eq : e = w.asIdeal.ramificationIdx (𝓞 F) := by
    obtain ⟨ϖ, hϖ⟩ := (w.below F).intValuation_exists_uniformizer
    have h1' := he_pow (algebraMap F (New.LocField (w.below F)) (ϖ : F))
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, New.v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver (quadExtField F d) (w.below F) w (ϖ : F), HeightOneSpectrum.valuation_of_algebraMap,
      hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, smul_neg, smul_neg, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
      WithZero.exp_inj] at h1'
    exact_mod_cast (neg_inj.mp h1').symm
  have he_pos : 0 < e := by
    have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
    have _ : 0 < Module.finrank F (quadExtField F d) := Module.finrank_pos
    rw [← he_eq] at hmul; by_contra! h0; rw [show e = 0 by omega, zero_mul, mul_zero] at hmul; omega
  have hcount : FractionalIdeal.count (quadExtField F d) w ((quadExtLevel F d 𝔫).1 : FractionalIdeal (𝓞 (quadExtField F d))⁰ _) =
      (e : ℤ) * FractionalIdeal.count F (w.below F) (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hI0 : 𝔫.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    have hJ0 : (quadExtLevel F d 𝔫).1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadExtLevel F d 𝔫).2
    have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
      (R := 𝓞 F) (S := 𝓞 (quadExtField F d)) (I := 𝔫.1) hI0 (w.below F).irreducible w.irreducible w.ne_bot
    rw [show Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1 = (quadExtLevel F d 𝔫).1 from rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx (w.below F).asIdeal w.asIdeal (w.below F).ne_bot, ← he_eq,
      (FiniteMultiplicity.of_prime_left (w.below F).prime hI0).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left w.prime hJ0).emultiplicity_eq_multiplicity] at hmult
    rw [FractionalIdeal.count_coeIdeal _ _ hJ0, FractionalIdeal.count_coeIdeal _ _ hI0,
      Ideal.count_associates_factors_eq hJ0 w.isPrime w.ne_bot, Ideal.count_associates_factors_eq hI0 (w.below F).isPrime (w.below F).ne_bot,
      w.count_normalizedFactors_eq_multiplicity hJ0, (w.below F).count_normalizedFactors_eq_multiplicity hI0]
    exact_mod_cast ENat.natCast_inj.mp hmult
  have hmul : ∀ i j, (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) (diagEmb (mapGL F d z))).1 i j =
      New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl
        ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom (w.below F)) (diagEmb z)).1 i j) := fun i j ↦ by
    simp only [Matrix.GeneralLinearGroup.map_apply, diagEmb, adeleEvalRingHom]
    exact (New.locMap_algebraMap (algebraMap F (quadExtField F d)) rfl (z.1 i j)).symm
  have hmul_inv : ∀ i j, ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) (diagEmb (mapGL F d z)))⁻¹).1 i j =
      New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl
        (((Matrix.GeneralLinearGroup.map (adeleEvalRingHom (w.below F)) (diagEmb z))⁻¹).1 i j) := fun i j ↦ by
    simp only [← map_inv, Matrix.GeneralLinearGroup.map_apply, diagEmb, adeleEvalRingHom]
    exact (New.locMap_algebraMap (algebraMap F (quadExtField F d)) rfl (z⁻¹.1 i j)).symm
  have hval {a b : WithZero (Multiplicative ℤ)} (h : a ^ e ≤ b ^ e) : a ≤ b := (pow_le_pow_iff_left₀ zero_le zero_le he_pos.ne').mp h
  rw [mem_localK1_iff_factor, New.mem_intGL]; have hw_int := New.mem_intGL.mp hwK.1
  refine ⟨⟨fun i j ↦ (New.mem_LocInt).mpr (hval (by rw [← he_pow, ← hmul i j, one_pow]; exact (New.mem_LocInt).mp (hw_int.1 i j))),
    fun i j ↦ (New.mem_LocInt).mpr (hval (by rw [← he_pow, ← hmul_inv i j, one_pow]; exact (New.mem_LocInt).mp (hw_int.2 i j)))⟩,
    hval (by rw [← he_pow, ← hmul 1 0, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, ← hcount]; exact hwK.2.1),
    hval (by rw [← he_pow, map_sub, map_one, ← hmul 1 1, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, ← hcount]; exact hwK.2.2)⟩

lemma gl2CenterUnitsIn_ram_le (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : gl2CenterUnitsIn (quadRamModulus F d 𝔫) ≤ gl2CenterUnitsIn 𝔫 :=
  inf_le_inf_left _ (Subgroup.comap_mono (K1_quadRamModulus_le F d 𝔫))

lemma finite_Z_n_quot_m (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (gl2CenterUnitsIn 𝔫 ⧸ (gl2CenterUnitsIn (quadRamModulus F d 𝔫)).subgroupOf (gl2CenterUnitsIn 𝔫)) := by
  let Z_𝔫 := gl2CenterUnitsIn 𝔫
  have _ : Finite (K1 𝔫 ⧸ (K1 (quadRamModulus F d 𝔫)).subgroupOf (K1 𝔫)) :=
    finite_quotient_of_isOpen_isCompact F (isOpen_level1 F (quadRamModulus_ne_bot F d 𝔫)) (isCompact_level1 F 𝔫.1)
  refine Finite.of_injective (Quotient.map' (fun z : Z_𝔫 ↦ (⟨diagEmb z.1, z.2.2⟩ : K1 𝔫)) fun a b hab ↦
    QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr (by
      change (diagEmb a.1)⁻¹ * diagEmb b.1 ∈ K1 (quadRamModulus F d 𝔫); rw [← map_inv, ← map_mul]
      exact (QuotientGroup.leftRel_apply.mp hab).2))) fun a b hab ↦ ?_
  induction a using Quotient.inductionOn' with | h z₁ => induction b using Quotient.inductionOn' with | h z₂ =>
  change QuotientGroup.mk _ = QuotientGroup.mk _ at hab
  exact QuotientGroup.eq.mpr ⟨(Z_𝔫.mul_mem (Z_𝔫.inv_mem z₁.2) z₂.2).1, by
    simpa [← map_inv, ← map_mul] using Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hab)⟩

private lemma finite_quot_inf_of_le {G : Type*} [Group G] {A B C : Subgroup G}
    (hAC : A ≤ C) [Finite (C ⧸ B.subgroupOf C)] : Finite (A ⧸ (A ⊓ B).subgroupOf A) := by
  refine Finite.of_injective (Quotient.map' (fun z : A ↦ (⟨z.1, hAC z.2⟩ : C)) fun _ _ h ↦
    QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.leftRel_apply.mp h).2)) fun a b hab ↦ ?_
  induction a using Quotient.inductionOn' with | h z₁ => induction b using Quotient.inductionOn' with | h z₂ =>
  change QuotientGroup.mk _ = QuotientGroup.mk _ at hab
  exact QuotientGroup.eq.mpr ⟨A.mul_mem (A.inv_mem z₁.2) z₂.2, Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hab)⟩

lemma finite_Z_N_quot_cap (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (quadCenterNormSub F d 𝔫 ⧸ (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫)).subgroupOf _) :=
  have _ := finite_Z_n_quot_m F d 𝔫; finite_quot_inf_of_le (quadCenterNormSub_le_Z F d 𝔫)

lemma finite_Z_m_quot_cap (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (gl2CenterUnitsIn (quadRamModulus F d 𝔫) ⧸
      (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫)).subgroupOf _) :=
  have _ := finite_Z_quot_normSub F (d := d) 𝔫
  inf_comm (gl2CenterUnitsIn (quadRamModulus F d 𝔫)) (quadCenterNormSub F d 𝔫) ▸ finite_quot_inf_of_le (gl2CenterUnitsIn_ram_le F d 𝔫)
end SubgroupsAndFiniteness
section TraceAndFiber
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma gl2_trace_conj {K : Type*} [Field K] (h δ : GL (Fin 2) K) :
    Matrix.trace ((h * δ * h⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = Matrix.trace (δ : Matrix (Fin 2) (Fin 2) K) := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]; simp

private lemma trace_scalar_mul {K : Type*} [Field K] (a : Kˣ) (g : GL (Fin 2) K) :
    Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (a : K) * Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) := by
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]

omit [NumberField F] in
private lemma isTotallyImaginaryElliptic_conj_iff {h δ : GL (Fin 2) F} :
    IsTotallyImaginaryElliptic (h * δ * h⁻¹) ↔ IsTotallyImaginaryElliptic δ := by
  have hdet : ((h * δ * h⁻¹).det : F) = (δ.det : F) := congrArg Units.val (by
    rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, mul_inv_cancel, mul_one])
  simp only [IsTotallyImaginaryElliptic, gl2_trace_conj, hdet]

omit [NumberField F] in
lemma isTIE_and_tr_ne_zero_of_conj_Z {h δ₁ δ₂ z : GL (Fin 2) F} (hz : z ∈ gl2CenterUnits F) (heq : h * δ₁ * h⁻¹ * z = δ₂) :
    (IsTotallyImaginaryElliptic δ₁ ↔ IsTotallyImaginaryElliptic δ₂) ∧
      (Matrix.trace (δ₁ : Matrix (Fin 2) (Fin 2) F) ≠ 0 ↔ Matrix.trace (δ₂ : Matrix (Fin 2) (Fin 2) F) ≠ 0) := by
  obtain ⟨a, rfl⟩ := hz
  have heq' : Matrix.GeneralLinearGroup.scalar (Fin 2) a * (h * δ₁ * h⁻¹) = δ₂ :=
    (comm_of_mem_gl2CenterUnits (z := Matrix.GeneralLinearGroup.scalar (Fin 2) a) ⟨a, rfl⟩ (h * δ₁ * h⁻¹)).trans heq
  refine ⟨⟨fun h1 ↦ heq' ▸ isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj_iff.mpr h1) a, fun h2 ↦ ?_⟩, ?_⟩
  · have h1 := isTotallyImaginaryElliptic_scalar_mul h2 a⁻¹
    rwa [← heq', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, isTotallyImaginaryElliptic_conj_iff] at h1
  · rw [show Matrix.trace (δ₂ : Matrix (Fin 2) (Fin 2) F) = (a : F) * Matrix.trace (δ₁ : Matrix (Fin 2) (Fin 2) F) by
      rw [← heq', trace_scalar_mul, gl2_trace_conj], mul_ne_zero_iff, and_iff_right a.ne_zero]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma card_conjClasses_fiber_of_trace_ne_zero {Z_sub Z_sup : Subgroup (GL (Fin 2) F)} [Z_sub.Normal] [Z_sup.Normal]
    (hZ : Z_sub ≤ Z_sup) (hZ_sup : Z_sup ≤ gl2CenterUnits F) [Finite (Z_sup ⧸ Z_sub.subgroupOf Z_sup)]
    (c_sup : ConjClasses (GL (Fin 2) F ⧸ Z_sup)) (htr : Matrix.trace (c_sup.out.out : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    let π : GL (Fin 2) F ⧸ Z_sub →* GL (Fin 2) F ⧸ Z_sup := QuotientGroup.map Z_sub Z_sup (MonoidHom.id (GL (Fin 2) F)) hZ
    Finite {c_sub : ConjClasses (GL (Fin 2) F ⧸ Z_sub) // ConjClasses.map π c_sub = c_sup} ∧
      Nat.card {c_sub : ConjClasses (GL (Fin 2) F ⧸ Z_sub) // ConjClasses.map π c_sub = c_sup} = Nat.card (Z_sup ⧸ Z_sub.subgroupOf Z_sup) := by
  intro π; let δ : GL (Fin 2) F := c_sup.out.out
  let e : (Z_sup ⧸ Z_sub.subgroupOf Z_sup) ≃ {c_sub : ConjClasses (GL (Fin 2) F ⧸ Z_sub) // ConjClasses.map π c_sub = c_sup} :=
    Equiv.ofBijective (Quotient.lift (fun z : Z_sup ↦ ⟨ConjClasses.mk (QuotientGroup.mk (z.1 * δ)), by
      have hq : (QuotientGroup.mk (z.1 * δ) : GL (Fin 2) F ⧸ Z_sup) = QuotientGroup.mk δ := QuotientGroup.eq.mpr (by
        rw [mul_inv_rev, mul_assoc, comm_of_mem_gl2CenterUnits (hZ_sup (Z_sup.inv_mem z.2)) δ, ← mul_assoc, inv_mul_cancel, one_mul]
        exact Z_sup.inv_mem z.2)
      change ConjClasses.mk (QuotientGroup.mk (z.1 * δ) : GL (Fin 2) F ⧸ Z_sup) = c_sup
      rw [hq, QuotientGroup.out_eq']; exact Quotient.out_eq c_sup⟩)
      fun z₁ z₂ hz ↦ Subtype.ext <| congrArg ConjClasses.mk <| QuotientGroup.eq.mpr <| by
        have hz' : z₁.1⁻¹ * z₂.1 ∈ Z_sub := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hz)
        rw [mul_inv_rev, mul_assoc, ← mul_assoc z₁.1⁻¹ z₂.1 δ,
          comm_of_mem_gl2CenterUnits (hZ_sup (Z_sup.mul_mem (Z_sup.inv_mem z₁.2) z₂.2)) δ, ← mul_assoc, inv_mul_cancel, one_mul]; exact hz')
    ⟨fun a b hab ↦ by
      induction a using Quotient.inductionOn' with | h z₁ => induction b using Quotient.inductionOn' with | h z₂ =>
      obtain ⟨hbar, hconj⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val hab))
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hbar
      have hmem : (h * (z₁.1 * δ) * h⁻¹)⁻¹ * (z₂.1 * δ) ∈ Z_sub := QuotientGroup.eq.mp hconj
      set z_sub := (h * (z₁.1 * δ) * h⁻¹)⁻¹ * (z₂.1 * δ)
      have hrel : (z₁.1 * z_sub) * (h * δ * h⁻¹) = z₂.1 * δ := by
        rw [mul_assoc z₁.1, comm_of_mem_gl2CenterUnits (hZ_sup (hZ hmem)) _, show z₁.1 * (h * δ * h⁻¹ * z_sub) = z₁.1 * h * δ * h⁻¹ * z_sub by group,
          comm_of_mem_gl2CenterUnits (hZ_sup z₁.2) h]; dsimp [z_sub]; group
      have hz12 := hZ_sup (Z_sup.mul_mem z₁.2 (hZ hmem)); have htr_eq := congrArg (fun M : GL (Fin 2) F ↦ Matrix.trace M.1) hrel
      rw [← hz12.choose_spec, ← (hZ_sup z₂.2).choose_spec, trace_scalar_mul, trace_scalar_mul, gl2_trace_conj] at htr_eq
      have hz_eq : z₁.1 * z_sub = z₂.1 := hz12.choose_spec.symm.trans (Units.ext (mul_right_cancel₀ htr htr_eq) ▸ (hZ_sup z₂.2).choose_spec)
      exact QuotientGroup.eq.mpr (show z₁.1⁻¹ * z₂.1 ∈ Z_sub by rw [← hz_eq]; simpa [mul_assoc] using hmem),
     fun ⟨c_sub, hc_sub⟩ ↦ by
      let γ := c_sub.out.out
      have hmap : ConjClasses.mk (QuotientGroup.mk γ : GL (Fin 2) F ⧸ Z_sup) = ConjClasses.mk (QuotientGroup.mk δ : GL (Fin 2) F ⧸ Z_sup) := by
        have h1 : π c_sub.out = QuotientGroup.mk γ := by change π c_sub.out = π (QuotientGroup.mk γ); rw [QuotientGroup.out_eq']
        rw [← h1, show ConjClasses.mk (π c_sub.out) = ConjClasses.map π (ConjClasses.mk c_sub.out) from rfl,
          show ConjClasses.mk c_sub.out = c_sub from Quotient.out_eq c_sub, hc_sub, QuotientGroup.out_eq']; exact (Quotient.out_eq c_sup).symm
      obtain ⟨hbar, hconj⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmap); obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hbar
      have hmem : (h * γ * h⁻¹)⁻¹ * δ ∈ Z_sup := QuotientGroup.eq.mp hconj; set z_sup := (h * γ * h⁻¹)⁻¹ * δ
      refine ⟨QuotientGroup.mk ⟨z_sup⁻¹, Z_sup.inv_mem hmem⟩, Subtype.ext ?_⟩; dsimp only
      have hz_rel : h⁻¹ * (z_sup⁻¹ * δ) * h = γ := by
        have h1 : h * γ * h⁻¹ * z_sup = δ := by dsimp [z_sup]; group
        rw [← h1, ← comm_of_mem_gl2CenterUnits (hZ_sup hmem) (h * γ * h⁻¹)]; group
      refine (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk h⁻¹, by
        change QuotientGroup.mk (h⁻¹ * (z_sup⁻¹ * δ) * h) = QuotientGroup.mk γ; rw [hz_rel]⟩)).trans ?_
      rw [QuotientGroup.out_eq']; exact Quotient.out_eq c_sub⟩
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm⟩
end TraceAndFiber
section TwistedNormClasses
variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

def IsTwistedRegularTIE [NumberField.IsTotallyReal F] (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (c : Quotient (quadTwistedConjSetoid F d 𝔫)) : Prop :=
  ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
    Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F = h_conj * quadTwistedNormGL2 F d c.out * h_conj⁻¹ ∧
    IsTotallyImaginaryElliptic δ_F ∧ Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F) ≠ 0

lemma exists_rep_norm_eq_of_isTwistedRegularTIE [NumberField.IsTotallyReal F] {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰} {c : Quotient (quadTwistedConjSetoid F d 𝔫)} (hc : IsTwistedRegularTIE F d 𝔫 c) :
    ∃ (γ : GL (Fin 2) (quadExtField F d)) (δ : GL (Fin 2) F),
      Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ = c ∧
      quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ ∧
      IsTotallyImaginaryElliptic δ ∧ Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  obtain ⟨δ, h_conj, hmap, hTIE, htr⟩ := hc; let γ := h_conj * c.out * (quadSigmaGL2 F d h_conj)⁻¹
  refine ⟨γ, δ, Eq.symm ?_, ?_, hTIE, htr⟩
  · conv_lhs => rw [← Quotient.out_eq c]
    exact Quotient.sound (s := quadTwistedConjSetoid F d 𝔫) ⟨h_conj, 1, by simp [γ]⟩
  · dsimp only [γ]; rw [quadTwistedNormGL2_twistedConj F hσ, ← hmap]

lemma gl2_conj_of_map_conj {K L : Type*} [Field K] [Field L] (ι : K →+* L) {δ₁ δ₂ : GL (Fin 2) K}
    (hreg₁ : Matrix.trace (δ₁ : Matrix (Fin 2) (Fin 2) K) ^ 2 ≠ 4 * (δ₁.det : K))
    (hconj : IsConj (Matrix.GeneralLinearGroup.map ι δ₁) (Matrix.GeneralLinearGroup.map ι δ₂)) :
    ∃ h : GL (Fin 2) K, h * δ₁ * h⁻¹ = δ₂ := by
  obtain ⟨hL, hhL⟩ := isConj_iff.mp hconj
  have htr : Matrix.trace δ₁.1 = Matrix.trace δ₂.1 := ι.injective (by
    have hLtr := gl2_trace_conj hL (Matrix.GeneralLinearGroup.map ι δ₁)
    rw [hhL] at hLtr; simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.trace_fin_two] using hLtr.symm)
  have hdet : (δ₁.det : K) = (δ₂.det : K) := ι.injective (by
    have h1 : (Matrix.GeneralLinearGroup.map ι δ₁).det = (Matrix.GeneralLinearGroup.map ι δ₂).det := by
      rw [← hhL, map_mul, map_mul, map_inv, mul_comm _ (Matrix.GeneralLinearGroup.map ι δ₁).det, mul_assoc, mul_inv_cancel, mul_one]
    simpa [Matrix.GeneralLinearGroup.map_det] using congrArg Units.val h1)
  have hns {δ : GL (Fin 2) K} (hr : Matrix.trace δ.1 ^ 2 ≠ 4 * (δ.det : K)) : ¬ (δ.1 0 1 = 0 ∧ δ.1 1 0 = 0 ∧ δ.1 0 0 = δ.1 1 1) := by
    rintro ⟨h01, h10, h00⟩; apply hr; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two, h01, h10, h00]; ring
  obtain ⟨Q₁, hQ₁, hC₁⟩ := exists_conj_companion δ₁.1 (hns hreg₁); obtain ⟨Q₂, hQ₂, hC₂⟩ := exists_conj_companion δ₂.1 (hns (by rwa [← htr, ← hdet]))
  let Q₁' := Matrix.GeneralLinearGroup.mkOfDetNeZero Q₁ hQ₁; let Q₂' := Matrix.GeneralLinearGroup.mkOfDetNeZero Q₂ hQ₂
  have hC_eq : !![0, -δ₁.1.det; 1, δ₁.1.trace] = !![0, -δ₂.1.det; 1, δ₂.1.trace] := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply, hdet, htr]
  have ha {δ : GL (Fin 2) K} {Q : Matrix (Fin 2) (Fin 2) K} (hQ : Q.det ≠ 0) {C : Matrix (Fin 2) (Fin 2) K} (h : δ.1 * Q = Q * C) :
      (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ)⁻¹.1 * δ.1 * (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ).1 = C := by
    let Q' := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ
    rw [mul_assoc, show δ.1 * Q'.1 = Q'.1 * C from h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h1 : Q₁'⁻¹.1 * δ₁.1 * Q₁'.1 = Q₂'⁻¹.1 * δ₂.1 * Q₂'.1 := by rw [ha hQ₁ hC₁, ha hQ₂ hC₂, hC_eq]
  refine ⟨Q₂' * Q₁'⁻¹, Units.ext (by
    calc (Q₂' * Q₁'⁻¹ * δ₁ * (Q₂' * Q₁'⁻¹)⁻¹).1 = Q₂'.1 * (Q₁'⁻¹.1 * δ₁.1 * Q₁'.1) * Q₂'⁻¹.1 := by simp [mul_assoc]
      _ = (Q₂' * Q₂'⁻¹).1 * δ₂.1 * (Q₂' * Q₂'⁻¹).1 := by rw [h1]; simp only [Units.val_mul, mul_assoc]
      _ = δ₂.1 := by simp)⟩

private lemma map_mem_gl2CenterUnits {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {z : GL (Fin 2) F} (hz : z ∈ quadCenterNormSub F d 𝔫) :
    mapGL F d z ∈ gl2CenterUnits (quadExtField F d) := by
  obtain ⟨a, ha⟩ := quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hz; rw [← ha, map_scalar_gl2]; exact ⟨_, rfl⟩

private lemma exists_quadCenterNormSub_of_mem_Z0 {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {𝔫 : (Ideal (𝓞 F))⁰} {z₀ : GL (Fin 2) (quadExtField F d)}
    (hz₀ : z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) : ∃ z ∈ quadCenterNormSub F d 𝔫, mapGL F d z = quadTwistedNormGL2 F d z₀ := by
  obtain ⟨a₀, ha₀⟩ := hz₀.1
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (Algebra.norm F) a₀), ⟨z₀, hz₀, ?_⟩, ?_⟩ <;>
    · rw [map_scalar_gl2, ← ha₀, quadTwistedNormGL2, quadSigmaGL2, map_scalar_gl2, ← map_mul]
      congr 1; exact Units.ext (algebraMap_norm_eq_mul_sigma F h2 hσ a₀.1)

private lemma quadTwistedNormGL2_mul_Z0 {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (γ : GL (Fin 2) (quadExtField F d))
    {z₀ : GL (Fin 2) (quadExtField F d)} (hz₀ : z₀ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    quadTwistedNormGL2 F d (γ * z₀) = quadTwistedNormGL2 F d γ * quadTwistedNormGL2 F d z₀ := by
  simp only [quadTwistedNormGL2, map_mul]; rw [mul_assoc γ z₀, ← mul_assoc z₀, gl2CenterUnitsIn_comm_gl2 hz₀ (quadSigmaGL2 F d γ)]; group

omit [Algebra F New.Ω] in
private lemma reg_of_isTIE [NumberField.IsTotallyReal F] {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) :
    Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ^ 2 ≠ 4 * (δ.det : F) := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  intro h; have h1 := congrArg (realEmb τ) h; rw [map_pow, map_mul, map_ofNat] at h1; linarith [hδ τ]

def quadNormClassMap [NumberField.IsTotallyReal F] (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (x : {c : Quotient (quadTwistedConjSetoid F d 𝔫) // IsTwistedRegularTIE F d 𝔫 c}) :
    ConjClasses (GL (Fin 2) F ⧸ quadCenterNormSub F d 𝔫) := ConjClasses.mk (QuotientGroup.mk (Classical.choose x.2))

private lemma quadNormClassMap_spec [NumberField.IsTotallyReal F] {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰} {c : Quotient (quadTwistedConjSetoid F d 𝔫)} (hc : IsTwistedRegularTIE F d 𝔫 c)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ = c)
    {δ : GL (Fin 2) F} (hnorm : quadTwistedNormGL2 F d γ = mapGL F d δ) :
    quadNormClassMap F d 𝔫 ⟨c, hc⟩ = ConjClasses.mk (QuotientGroup.mk δ) := by
  let δ₁ := Classical.choose hc; obtain ⟨h_conj, hmap₁, hTIE₁, _⟩ := Classical.choose_spec hc
  obtain ⟨g, z₀, hgz⟩ := Quotient.exact (hγ.trans (Quotient.out_eq c).symm)
  obtain ⟨z, hz, hznorm⟩ := exists_quadCenterNormSub_of_mem_Z0 F h2 hσ z₀.2
  have hN_out : quadTwistedNormGL2 F d c.out = g * mapGL F d δ * g⁻¹ * mapGL F d z := by
    rw [← hgz, quadTwistedNormGL2_mul_Z0 F _ z₀.2, quadTwistedNormGL2_twistedConj F hσ, hnorm, hznorm]
  have hconj_map : IsConj (mapGL F d δ₁) (mapGL F d (δ * z)) := isConj_iff.mpr ⟨g⁻¹ * h_conj⁻¹, by
    rw [map_mul, hmap₁, hN_out, show g⁻¹ * h_conj⁻¹ * (h_conj * (g * mapGL F d δ * g⁻¹ * mapGL F d z) * h_conj⁻¹) * (g⁻¹ * h_conj⁻¹)⁻¹ =
      mapGL F d δ * (g⁻¹ * (mapGL F d z * g)) by group, comm_of_mem_gl2CenterUnits (map_mem_gl2CenterUnits F hz) g]; group⟩
  obtain ⟨h, hh⟩ := gl2_conj_of_map_conj (algebraMap F (quadExtField F d)) (reg_of_isTIE F hTIE₁) hconj_map
  have hmk : QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) (δ * z) = QuotientGroup.mk δ :=
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using (quadCenterNormSub F d 𝔫).inv_mem hz)
  refine (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk h,
    show QuotientGroup.mk (h * δ₁ * h⁻¹) = QuotientGroup.mk (δ * z) by rw [hh]⟩)).trans (congrArg ConjClasses.mk hmk)

private lemma exists_twisted_rep_of_conj_normSub {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {𝔫 : (Ideal (𝓞 F))⁰}
    {γ : GL (Fin 2) (quadExtField F d)} {δ₁ δ₂ : GL (Fin 2) F} (hnorm : quadTwistedNormGL2 F d γ = mapGL F d δ₁)
    (hconj : ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₁) =
      ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₂)) :
    ∃ (z h : GL (Fin 2) F) (γ' : GL (Fin 2) (quadExtField F d)), z ∈ quadCenterNormSub F d 𝔫 ∧ h * δ₁ * h⁻¹ * z = δ₂ ∧
      (quadTwistedConjSetoid F d 𝔫).r γ γ' ∧ quadTwistedNormGL2 F d γ' = mapGL F d δ₂ := by
  obtain ⟨hbar, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj); obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hbar
  have hz_mem : (h * δ₁ * h⁻¹)⁻¹ * δ₂ ∈ quadCenterNormSub F d 𝔫 := QuotientGroup.eq.mp hc
  set z := (h * δ₁ * h⁻¹)⁻¹ * δ₂; have hrel : h * δ₁ * h⁻¹ * z = δ₂ := by dsimp [z]; group
  have hz' := hz_mem; obtain ⟨z₀, hz₀, hznorm⟩ := hz'; let mh := mapGL F d h
  refine ⟨z, h, mh * γ * (quadSigmaGL2 F d mh)⁻¹ * z₀, hz_mem, hrel, ⟨mh, ⟨z₀, hz₀⟩, rfl⟩, ?_⟩
  rw [quadTwistedNormGL2_mul_Z0 F _ hz₀, quadTwistedNormGL2_twistedConj F hσ, hnorm, ← hznorm]
  simp only [mh, mapGL, ← map_inv, ← map_mul, hrel]

lemma quadNormClassMap_injective [NumberField.IsTotallyReal F] {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰) :
    Function.Injective (quadNormClassMap F d 𝔫) := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
  obtain ⟨γ₁, δ₁, hγ₁, hnorm₁, -, -⟩ := exists_rep_norm_eq_of_isTwistedRegularTIE F hσ hc₁
  obtain ⟨γ₂, δ₂, hγ₂, hnorm₂, hTIE₂, -⟩ := exists_rep_norm_eq_of_isTwistedRegularTIE F hσ hc₂
  have hc : ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₁) =
      ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₂) :=
    (quadNormClassMap_spec F h2 hσ hc₁ hγ₁ hnorm₁).symm.trans (heq.trans (quadNormClassMap_spec F h2 hσ hc₂ hγ₂ hnorm₂))
  obtain ⟨_, _, γ₁', _, _, hrel₁, hnorm₁'⟩ := exists_twisted_rep_of_conj_normSub F hσ hnorm₁ hc
  obtain ⟨t, ht⟩ := twistedConj_of_norm_eq F h2 hσ hTIE₂ hnorm₁' hnorm₂
  exact Subtype.ext (hγ₁.symm.trans ((Quotient.sound hrel₁).trans
    ((Quotient.sound (s := quadTwistedConjSetoid F d 𝔫) ⟨t, 1, by simpa using ht⟩).trans hγ₂)))

theorem quadNormClassMap_range_iff [NumberField.IsTotallyReal F] {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (cN : ConjClasses (GL (Fin 2) F ⧸ quadCenterNormSub F d 𝔫)) :
    cN ∈ Set.range (quadNormClassMap F d 𝔫) ↔ IsTotallyImaginaryElliptic cN.out.out ∧
      Matrix.trace (cN.out.out : Matrix (Fin 2) (Fin 2) F) ≠ 0 ∧ ∀ (w : New.FinPlace (quadExtField F d))
        (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w), IsLocalTwistedNormAt F d w hwσ cN.out.out := by
  let δ := cN.out.out; constructor
  · rintro ⟨⟨c, hc⟩, hcN⟩; obtain ⟨γ, δ₁, hγ, hnorm₁, hTIE₁, htr₁⟩ := exists_rep_norm_eq_of_isTwistedRegularTIE F hσ hc
    have hc₁ : ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₁) =
        ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ) := by
      rw [← quadNormClassMap_spec F h2 hσ hc hγ hnorm₁, hcN, QuotientGroup.out_eq']; exact (Quotient.out_eq cN).symm
    obtain ⟨z, _, γ', hz, hrel, -, hnorm'⟩ := exists_twisted_rep_of_conj_normSub F hσ hnorm₁ hc₁
    have hinv := isTIE_and_tr_ne_zero_of_conj_Z (quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hz) hrel
    exact ⟨hinv.1.mp hTIE₁, hinv.2.mp htr₁, fun w hwσ ↦ isLocalTwistedNormAt_of_twistedNorm F hσ w hwσ (by rw [← hnorm', one_mul, inv_one, mul_one])⟩
  · rintro ⟨hTIE, htr, hloc⟩; obtain ⟨γ, hγnorm⟩ := exists_twistedNorm_of_isLocalTwistedNorm F hd h2 hσ hTIE hloc
    let c := Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ; obtain ⟨g, z₀, hgz⟩ := Quotient.exact (Quotient.out_eq c).symm
    obtain ⟨z, hz, hznorm⟩ := exists_quadCenterNormSub_of_mem_Z0 F h2 hσ z₀.2
    have hN_out : quadTwistedNormGL2 F d c.out = g * mapGL F d (δ * z) * g⁻¹ := by
      rw [← hgz, quadTwistedNormGL2_mul_Z0 F _ z₀.2, quadTwistedNormGL2_twistedConj F hσ, hγnorm, ← hznorm,
        mul_assoc (g * mapGL F d δ) g⁻¹, ← comm_of_mem_gl2CenterUnits (map_mem_gl2CenterUnits F hz) g⁻¹, map_mul]; dsimp only [δ]; group
    have hinv := isTIE_and_tr_ne_zero_of_conj_Z (quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hz) (by simp : 1 * δ * 1⁻¹ * z = δ * z)
    have hc : IsTwistedRegularTIE F d 𝔫 c := ⟨δ * z, g⁻¹, by rw [hN_out]; group, hinv.1.mp hTIE, hinv.2.mp htr⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [quadNormClassMap_spec F h2 hσ hc (γ := γ) rfl hγnorm, QuotientGroup.out_eq']; exact Quotient.out_eq cN

lemma exists_twisted_rep_for_cap_lift [NumberField.IsTotallyReal F] {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {c : Quotient (quadTwistedConjSetoid F d 𝔫)} (hc : IsTwistedRegularTIE F d 𝔫 c)
    (c'' : ConjClasses (GL (Fin 2) F ⧸ (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))))
    (hmap : ConjClasses.map (QuotientGroup.map (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
        (quadCenterNormSub F d 𝔫) (MonoidHom.id _) inf_le_left) c'' = quadNormClassMap F d 𝔫 ⟨c, hc⟩) :
    ∃ γ'' : GL (Fin 2) (quadExtField F d), Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ'' = c ∧
      quadTwistedNormGL2 F d γ'' = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) c''.out.out := by
  let δ'' := c''.out.out; obtain ⟨γ, δ₁, hγ, hnorm₁, -, -⟩ := exists_rep_norm_eq_of_isTwistedRegularTIE F hσ hc
  let π := QuotientGroup.map (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
    (quadCenterNormSub F d 𝔫) (MonoidHom.id _) inf_le_left
  have heq : ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ₁) =
      ConjClasses.mk (QuotientGroup.mk (s := quadCenterNormSub F d 𝔫) δ'') := by
    have hc'' : ConjClasses.mk c''.out = c'' := Quotient.out_eq c''
    have h1 : π c''.out = QuotientGroup.mk δ'' := by change π c''.out = π (QuotientGroup.mk δ''); rw [QuotientGroup.out_eq']
    rw [← quadNormClassMap_spec F h2 hσ hc hγ hnorm₁, ← hmap, ← hc'',
      show ConjClasses.map π (ConjClasses.mk c''.out) = ConjClasses.mk (π c''.out) from rfl, h1]
  obtain ⟨_, _, γ'', _, _, hrel, hnorm''⟩ := exists_twisted_rep_of_conj_normSub F hσ hnorm₁ heq
  exact ⟨γ'', (Quotient.sound hrel).symm.trans hγ, hnorm''⟩
end TwistedNormClasses
end Lib.HilbertGalois
