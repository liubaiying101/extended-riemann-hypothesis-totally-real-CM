module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
public import Lib.Shimura.HeckeTower.HeckeData
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary algebraic and coset helpers for `QuatOrbitalTraceFormula`

Provides `traceFormulaAux_testWeight`, center characterization lemmas, `Z · K` decomposition
helpers, finite class-coset sets `traceFormulaAux_quatClassCosets`, and `τ`-invariance lemmas.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TraceFormulaAux1

variable {F : Type} [Field F] [NumberField F]

lemma traceFormulaAux_scalarAdelic_comm (D : QuatAlg F) (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic) :
    D.scalarAdelic z * g = g * D.scalarAdelic z :=
  Units.ext (Algebra.commutes (z : New.𝔸f F) (g : D.AdelicRing))

lemma traceFormulaAux_scalarAdelic_injective (D : QuatAlg F) :
    Function.Injective D.scalarAdelic :=
  fun _ _ h ↦ Units.ext (congrArg (fun x : D.QuatAdelic ↦ (x : D.AdelicRing).re) h)

def traceFormulaAux_testWeight (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (g : D.QuatAdelic) (q : D.QuatAdelic ⧸ K) : ℂ :=
  open scoped Classical in
  if h : ∃ z : (New.𝔸f F)ˣ,
      (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * g) : D.QuatAdelic ⧸ K) = q
  then (χ h.choose : ℂ)⁻¹ else 0

lemma traceFormulaAux_testWeight_mul_eq (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (k₁ k₂ : D.QuatAdelic) (_hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic) (q : D.QuatAdelic ⧸ K) :
    traceFormulaAux_testWeight D K χ (k₁ * (D.scalarAdelic z * g) * k₂) (k₁ • q) =
      (χ z : ℂ)⁻¹ * traceFormulaAux_testWeight D K χ g q := by
  classical
  have heq (w : (New.𝔸f F)ˣ) :
      (QuotientGroup.mk ((D.scalarAdelic w)⁻¹ * (k₁ * (D.scalarAdelic z * g) * k₂)) :
        D.QuatAdelic ⧸ K) = k₁ • q ↔
      (QuotientGroup.mk ((D.scalarAdelic (w * z⁻¹))⁻¹ * g) : D.QuatAdelic ⧸ K) = q := by
    have hinv : (D.scalarAdelic (w * z⁻¹))⁻¹ = D.scalarAdelic z * (D.scalarAdelic w)⁻¹ := by
      rw [← map_inv, mul_inv_rev, inv_inv, map_mul, map_inv]
    have hmul : (D.scalarAdelic w)⁻¹ * (k₁ * (D.scalarAdelic z * g) * k₂) =
        k₁ * ((D.scalarAdelic (w * z⁻¹))⁻¹ * g) * k₂ := by
      calc (D.scalarAdelic w)⁻¹ * (k₁ * (D.scalarAdelic z * g) * k₂)
          = ((D.scalarAdelic w)⁻¹ * k₁) * (D.scalarAdelic z * g) * k₂ := by group
        _ = k₁ * ((D.scalarAdelic w)⁻¹ * D.scalarAdelic z * g) * k₂ := by
            rw [← map_inv, traceFormulaAux_scalarAdelic_comm, map_inv]; group
        _ = k₁ * (D.scalarAdelic z * (D.scalarAdelic w)⁻¹ * g) * k₂ := by
            rw [← map_inv, traceFormulaAux_scalarAdelic_comm D w⁻¹ (D.scalarAdelic z), map_inv]
        _ = k₁ * ((D.scalarAdelic (w * z⁻¹))⁻¹ * g) * k₂ := by rw [← hinv]
    rw [hmul, QuotientGroup.mk_mul_of_mem _ hk₂]
    change k₁ • (QuotientGroup.mk ((D.scalarAdelic (w * z⁻¹))⁻¹ * g) : D.QuatAdelic ⧸ K) = k₁ • q ↔ _
    exact (MulAction.injective k₁).eq_iff
  have hex : (∃ w, (QuotientGroup.mk ((D.scalarAdelic w)⁻¹ * (k₁ * (D.scalarAdelic z * g) * k₂)) :
      D.QuatAdelic ⧸ K) = k₁ • q) ↔
      ∃ u, (QuotientGroup.mk ((D.scalarAdelic u)⁻¹ * g) : D.QuatAdelic ⧸ K) = q :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨w * z⁻¹, (heq w).mp hw⟩,
     fun ⟨u, hu⟩ ↦ ⟨u * z, (heq (u * z)).mpr (by simpa using hu)⟩⟩
  dsimp only [traceFormulaAux_testWeight]
  split_ifs with h₁ h₂ h₃
  · have hk := QuotientGroup.eq.mp (((heq h₁.choose).mp h₁.choose_spec).trans h₂.choose_spec.symm)
    have hsc : ((D.scalarAdelic (h₁.choose * z⁻¹))⁻¹ * g)⁻¹ * ((D.scalarAdelic h₂.choose)⁻¹ * g) =
        D.scalarAdelic (h₁.choose * z⁻¹ * h₂.choose⁻¹) := by
      calc ((D.scalarAdelic (h₁.choose * z⁻¹))⁻¹ * g)⁻¹ * ((D.scalarAdelic h₂.choose)⁻¹ * g)
          = g⁻¹ * (D.scalarAdelic (h₁.choose * z⁻¹) * (D.scalarAdelic h₂.choose⁻¹ * g)) := by
              rw [mul_inv_rev, inv_inv, ← map_inv, mul_assoc]
        _ = g⁻¹ * (D.scalarAdelic (h₁.choose * z⁻¹) * (g * D.scalarAdelic h₂.choose⁻¹)) := by
              rw [traceFormulaAux_scalarAdelic_comm D h₂.choose⁻¹ g]
        _ = (g⁻¹ * g) * (D.scalarAdelic (h₁.choose * z⁻¹) * D.scalarAdelic h₂.choose⁻¹) := by
              rw [← mul_assoc _ g, traceFormulaAux_scalarAdelic_comm D (h₁.choose * z⁻¹) g]; group
        _ = D.scalarAdelic (h₁.choose * z⁻¹ * h₂.choose⁻¹) := by
              rw [inv_mul_cancel, one_mul, ← map_mul]
    have hχ1 := hχ_K _ (hsc ▸ hk)
    simp only [map_mul, map_inv] at hχ1
    have h1 : (χ h₁.choose : ℂ) * (χ z : ℂ)⁻¹ * (χ h₂.choose : ℂ)⁻¹ = 1 := by
      simpa [Units.val_mul, Units.val_inv_eq_inv_val] using congrArg Units.val hχ1
    calc (χ h₁.choose : ℂ)⁻¹
        = (χ h₁.choose : ℂ)⁻¹ * ((χ h₁.choose : ℂ) * (χ z : ℂ)⁻¹ * (χ h₂.choose : ℂ)⁻¹) := by
            rw [h1, mul_one]
      _ = (χ z : ℂ)⁻¹ * (χ h₂.choose : ℂ)⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (χ h₁.choose).ne_zero, one_mul]
  · exact absurd (hex.mp h₁) h₂
  · exact absurd (hex.mpr h₃) h₁
  · ring

lemma traceFormulaAux_finsum_mul_cosetFn (D : QuatAlg F) {K : Subgroup D.QuatAdelic}
    (a : MonoidAlgebra ℂ D.QuatAdelic) (f : D.QuatAdelic ⧸ K → ℂ) (c : ℂ) :
    (∑ᶠ q, c * (New.Variety.cosetFn K a q * f q)) =
      c * ∑ᶠ q, New.Variety.cosetFn K a q * f q := by
  have hs (h : D.QuatAdelic ⧸ K → ℂ) :
      Function.support (fun q ↦ h q * (New.Variety.cosetFn K a q * f q)) ⊆
        (New.Variety.cosetFn K a).support :=
    fun q hq ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hq (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ (hs (fun _ ↦ c)),
    finsum_eq_sum_of_support_subset _ (s := (New.Variety.cosetFn K a).support)
      (fun q hq ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hq (by simp [h0])),
    Finset.mul_sum]

lemma traceFormulaAux_continuousMul_quatAdelic (D : QuatAlg F) : ContinuousMul D.QuatAdelic := by
  have : ContinuousMul D.AdelicRing := by
    refine ⟨continuous_induced_rng.mpr (continuous_pi_iff.mpr fun (i : Fin 4) ↦ ?_)⟩
    have h0 : Continuous (QuaternionAlgebra.equivTuple
        (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) := continuous_induced_dom
    have hre₁ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.1.re :=
      (continuous_apply 0).comp (h0.comp continuous_fst)
    have himI₁ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.1.imI :=
      (continuous_apply 1).comp (h0.comp continuous_fst)
    have himJ₁ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.1.imJ :=
      (continuous_apply 2).comp (h0.comp continuous_fst)
    have himK₁ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.1.imK :=
      (continuous_apply 3).comp (h0.comp continuous_fst)
    have hre₂ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.2.re :=
      (continuous_apply 0).comp (h0.comp continuous_snd)
    have himI₂ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.2.imI :=
      (continuous_apply 1).comp (h0.comp continuous_snd)
    have himJ₂ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.2.imJ :=
      (continuous_apply 2).comp (h0.comp continuous_snd)
    have himK₂ : Continuous fun p : D.AdelicRing × D.AdelicRing ↦ p.2.imK :=
      (continuous_apply 3).comp (h0.comp continuous_snd)
    fin_cases i <;>
      simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        zero_mul, add_zero]
    · exact (((hre₁.mul hre₂).add ((continuous_const.mul himI₁).mul himI₂)).add
        ((continuous_const.mul himJ₁).mul himJ₂)).sub
        ((continuous_const.mul himK₁).mul himK₂)
    · exact ((hre₁.mul himI₂).add (himI₁.mul hre₂)).sub
        ((continuous_const.mul himJ₁).mul himK₂) |>.add ((continuous_const.mul himK₁).mul himJ₂)
    · exact (((hre₁.mul himJ₂).add ((continuous_const.mul himI₁).mul himK₂)).add
        (himJ₁.mul hre₂)).sub ((continuous_const.mul himK₁).mul himI₂)
    · exact (((hre₁.mul himK₂).add (himI₁.mul himJ₂)).sub (himJ₁.mul himI₂)).add
        (himK₁.mul hre₂)
  infer_instance

private lemma quat_center_im_zero {R : Type*} [CommRing R] {a b : R} (h2 : IsUnit (2 : R))
    (ha : IsUnit a) (x : ℍ[R, a, b])
    (hi : (⟨0, 1, 0, 0⟩ : ℍ[R, a, b]) * x = x * ⟨0, 1, 0, 0⟩)
    (hj : (⟨0, 0, 1, 0⟩ : ℍ[R, a, b]) * x = x * ⟨0, 0, 1, 0⟩) :
    x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  have hk1 := congrArg QuaternionAlgebra.imK hi
  have hj1 := congrArg QuaternionAlgebra.imJ hi
  have hk2 := congrArg QuaternionAlgebra.imK hj
  simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imJ_mul, zero_mul, add_zero, sub_zero,
    mul_zero, mul_one, zero_add, zero_sub] at hk1 hj1 hk2
  refine ⟨h2.mul_right_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr (by simpa using hk2.symm)),
    h2.mul_right_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr (by simpa using hk1)),
    (h2.mul ha).mul_right_eq_zero.mp ?_⟩
  rw [two_mul, add_mul]; conv_lhs => rhs; rw [hj1]
  exact add_neg_cancel _

lemma traceFormulaAux_mem_scalarAdelic_range_of_mem_center (D : QuatAlg F) {u : D.QuatAdelic}
    (hu : u ∈ Subgroup.center D.QuatAdelic) : u ∈ D.scalarAdelic.range := by
  have ha1 : algebraMap F (New.𝔸f F) D.a * algebraMap F (New.𝔸f F) D.a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ D.ha, map_one]
  have hb1 : algebraMap F (New.𝔸f F) D.b * algebraMap F (New.𝔸f F) D.b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ D.hb, map_one]
  let qi : D.QuatAdelic := ⟨⟨0, 1, 0, 0⟩, ⟨0, algebraMap F (New.𝔸f F) D.a⁻¹, 0, 0⟩,
    by ext <;> simp [ha1], by ext <;> simp [mul_comm, ha1]⟩
  let qj : D.QuatAdelic := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, algebraMap F (New.𝔸f F) D.b⁻¹, 0⟩,
    by ext <;> simp [hb1], by ext <;> simp [mul_comm, hb1]⟩
  have h2a : (2 : New.𝔸f F) * algebraMap F (New.𝔸f F) (2 : F)⁻¹ = 1 := by
    rw [show (2 : New.𝔸f F) = algebraMap F (New.𝔸f F) 2 from (map_ofNat _ 2).symm,
      ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h2u : IsUnit (2 : New.𝔸f F) := ⟨⟨2, algebraMap F (New.𝔸f F) (2 : F)⁻¹, h2a,
    by rw [mul_comm, h2a]⟩, rfl⟩
  have hau : IsUnit (algebraMap F (New.𝔸f F) D.a) :=
    ⟨⟨_, algebraMap F (New.𝔸f F) D.a⁻¹, ha1, by rw [mul_comm, ha1]⟩, rfl⟩
  obtain ⟨himI, himJ, himK⟩ := quat_center_im_zero h2u hau u.val
    (Units.ext_iff.mp (Subgroup.mem_center_iff.mp hu qi))
    (Units.ext_iff.mp (Subgroup.mem_center_iff.mp hu qj))
  have h1 : (u : D.AdelicRing).re * (u⁻¹ : D.QuatAdelic).val.re = 1 := by
    have hmul := congrArg QuaternionAlgebra.re u.mul_inv
    rw [QuaternionAlgebra.re_mul, himI, himJ, himK] at hmul
    simpa using hmul
  refine ⟨⟨(u : D.AdelicRing).re, (u⁻¹ : D.QuatAdelic).val.re, h1, by simpa [mul_comm] using h1⟩,
    Units.ext ?_⟩
  ext <;> simp [QuatAlg.scalarAdelic, himI, himJ, himK]

lemma traceFormulaAux_mem_quatCenter_of_mem_center (D : QuatAlg F) {u : D.Carrierˣ}
    (hu : u ∈ Subgroup.center D.Carrierˣ) : u ∈ quatCenterSubgroup D := by
  let qi : D.Carrierˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, D.a⁻¹, 0, 0⟩,
    by ext <;> simp [D.ha], by ext <;> simp [D.ha]⟩
  let qj : D.Carrierˣ := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, D.b⁻¹, 0⟩,
    by ext <;> simp [D.hb], by ext <;> simp [D.hb]⟩
  obtain ⟨himI, himJ, himK⟩ := quat_center_im_zero (Ne.isUnit two_ne_zero) (Ne.isUnit D.ha) u.val
    (Units.ext_iff.mp (Subgroup.mem_center_iff.mp hu qi))
    (Units.ext_iff.mp (Subgroup.mem_center_iff.mp hu qj))
  have hre : (u : D.Carrier).re ≠ 0 := fun h0 ↦ by
    have hmul := congrArg QuaternionAlgebra.re u.mul_inv
    rw [QuaternionAlgebra.re_mul, himI, himJ, himK, h0] at hmul
    simp at hmul
  exact ⟨Units.mk0 (u : D.Carrier).re hre, Units.ext (by ext <;> simp [himI, himJ, himK])⟩

lemma traceFormulaAux_diagEmb_scalar_eq (D : QuatAlg F) (a : Fˣ) :
    D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
      D.scalarAdelic (New.principalIdele a) :=
  Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)

lemma traceFormulaAux_mem_ZK_iff (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (x : D.QuatAdelic) :
    x ∈ D.scalarAdelic.range ⊔ K ↔ ∃ z : (New.𝔸f F)ˣ, D.scalarAdelic z * x ∈ K := by
  let S : Subgroup D.QuatAdelic :=
    { carrier := {y | ∃ z : (New.𝔸f F)ˣ, D.scalarAdelic z * y ∈ K}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun {a b} ⟨za, ha⟩ ⟨zb, hb⟩ ↦ ⟨za * zb, by
        rw [map_mul, show D.scalarAdelic za * D.scalarAdelic zb * (a * b) =
            (D.scalarAdelic za * a) * (D.scalarAdelic zb * b) by
          rw [mul_assoc (D.scalarAdelic za), ← mul_assoc (D.scalarAdelic zb) a,
            traceFormulaAux_scalarAdelic_comm D zb a]; group]
        exact K.mul_mem ha hb⟩
      inv_mem' := fun {a} ⟨za, ha⟩ ↦ ⟨za⁻¹, by
        have hk := K.inv_mem ha
        rwa [mul_inv_rev, ← map_inv, ← traceFormulaAux_scalarAdelic_comm D za⁻¹ a⁻¹] at hk⟩ }
  refine ⟨fun hx ↦ (sup_le (by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, by simp⟩)
      (fun k hk ↦ ⟨1, by simpa using hk⟩) : D.scalarAdelic.range ⊔ K ≤ S) hx,
    fun ⟨z, hz⟩ ↦ ?_⟩
  rw [show x = (D.scalarAdelic z)⁻¹ * (D.scalarAdelic z * x) by group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z⁻¹, map_inv _ _⟩) (Subgroup.mem_sup_right hz)

def traceFormulaAux_zOfZK (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (x : D.QuatAdelic) : (New.𝔸f F)ˣ :=
  open scoped Classical in
  if h : x ∈ D.scalarAdelic.range ⊔ K then ((traceFormulaAux_mem_ZK_iff D K x).mp h).choose else 1

lemma traceFormulaAux_zOfZK_spec (D : QuatAlg F) (K : Subgroup D.QuatAdelic) {x : D.QuatAdelic}
    (hx : x ∈ D.scalarAdelic.range ⊔ K) :
    D.scalarAdelic (traceFormulaAux_zOfZK D K x) * x ∈ K := by
  simpa [traceFormulaAux_zOfZK, hx] using ((traceFormulaAux_mem_ZK_iff D K x).mp hx).choose_spec

lemma traceFormulaAux_chi_zOfZK_eq (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    {x : D.QuatAdelic} {z : (New.𝔸f F)ˣ} (hx : x ∈ D.scalarAdelic.range ⊔ K)
    (hz : D.scalarAdelic z * x ∈ K) : χ (traceFormulaAux_zOfZK D K x) = χ z := by
  have hK : D.scalarAdelic (traceFormulaAux_zOfZK D K x * z⁻¹) ∈ K := by
    have hmul := K.mul_mem (traceFormulaAux_zOfZK_spec D K hx) (K.inv_mem hz)
    rwa [mul_inv_rev, ← mul_assoc, mul_assoc _ x, mul_inv_cancel, mul_one,
      ← map_inv, ← map_mul] at hmul
  have h1 := hχ_K _ hK
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1

def traceFormulaAux_quatClassCosets [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (r₁ r₂ : D.QuatAdelic) :
    Finset (D.Carrierˣ ⧸ quatCenterSubgroup D) :=
  (by
    refine (finite_class_coset_mod_center D hD 𝒪 K hK_le r₁ r₂ 1).subset fun q hq ↦ ?_
    obtain ⟨z, hz⟩ := (traceFormulaAux_mem_ZK_iff D K _).mp hq
    refine ⟨(D.scalarAdelic z)⁻¹ * 1, ⟨_, ⟨z⁻¹, map_inv _ _⟩, 1, rfl, rfl⟩,
      D.scalarAdelic z * (r₁⁻¹ * (D.diagEmb q.out * r₂)), hz, ?_⟩
    rw [mul_assoc r₁⁻¹, mul_one]; group :
    {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      r₁⁻¹ * (D.diagEmb q.out * r₂) ∈ D.scalarAdelic.range ⊔ K}.Finite).toFinset

lemma traceFormulaAux_mem_quatClassCosets [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) {r₁ r₂ : D.QuatAdelic}
    {q : D.Carrierˣ ⧸ quatCenterSubgroup D} :
    q ∈ traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le r₁ r₂ ↔
      r₁⁻¹ * (D.diagEmb q.out * r₂) ∈ D.scalarAdelic.range ⊔ K :=
  Set.Finite.mem_toFinset _

lemma traceFormulaAux_tau_symm_scalar (D : QuatAlg F) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (τ : D.QuatAdelic ≃* D.QuatAdelic)
    (hτ_scalar : ∀ z : (New.𝔸f F)ˣ,
      ∃ z' : (New.𝔸f F)ˣ, τ (D.scalarAdelic z) = D.scalarAdelic z' ∧ χ z' = χ z)
    (z : (New.𝔸f F)ˣ) :
    ∃ z₀ : (New.𝔸f F)ˣ, τ.symm (D.scalarAdelic z) = D.scalarAdelic z₀ ∧ χ z₀ = χ z := by
  have hcen : τ.symm (D.scalarAdelic z) ∈ Subgroup.center D.QuatAdelic :=
    Subgroup.mem_center_iff.mpr fun g ↦
      τ.injective (by rw [map_mul, map_mul, τ.apply_symm_apply, traceFormulaAux_scalarAdelic_comm])
  obtain ⟨z₀, hz₀⟩ := traceFormulaAux_mem_scalarAdelic_range_of_mem_center D hcen
  obtain ⟨z', hz', hχz'⟩ := hτ_scalar z₀
  have hzz' : z' = z :=
    traceFormulaAux_scalarAdelic_injective D (by rw [← hz', hz₀, τ.apply_symm_apply])
  exact ⟨z₀, hz₀.symm, hχz'.symm.trans (congrArg χ hzz')⟩

lemma traceFormulaAux_tau_ZK (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (τ : D.QuatAdelic ≃* D.QuatAdelic) (hτ_K : ∀ g ∈ K, τ g ∈ K)
    (hτ_K_inv : ∀ g ∈ K, τ.symm g ∈ K)
    (hτ_scalar : ∀ z : (New.𝔸f F)ˣ,
      ∃ z' : (New.𝔸f F)ˣ, τ (D.scalarAdelic z) = D.scalarAdelic z' ∧ χ z' = χ z)
    (x : D.QuatAdelic) :
    τ x ∈ D.scalarAdelic.range ⊔ K ↔ x ∈ D.scalarAdelic.range ⊔ K := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨z₀, hz₀, _⟩ :=
      traceFormulaAux_tau_symm_scalar D χ τ hτ_scalar (traceFormulaAux_zOfZK D K (τ x))
    have hk := hτ_K_inv _ (traceFormulaAux_zOfZK_spec D K hx)
    rw [map_mul, hz₀, τ.symm_apply_apply] at hk
    exact (traceFormulaAux_mem_ZK_iff D K x).mpr ⟨z₀, hk⟩
  · obtain ⟨z', hz', _⟩ := hτ_scalar (traceFormulaAux_zOfZK D K x)
    have hk := hτ_K _ (traceFormulaAux_zOfZK_spec D K hx)
    rw [map_mul, hz'] at hk
    exact (traceFormulaAux_mem_ZK_iff D K (τ x)).mpr ⟨z', hk⟩

lemma traceFormulaAux_chi_z_of_tau (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (τ : D.QuatAdelic ≃* D.QuatAdelic) (hτ_K : ∀ g ∈ K, τ g ∈ K)
    (hτ_K_inv : ∀ g ∈ K, τ.symm g ∈ K)
    (hτ_scalar : ∀ z : (New.𝔸f F)ˣ,
      ∃ z' : (New.𝔸f F)ˣ, τ (D.scalarAdelic z) = D.scalarAdelic z' ∧ χ z' = χ z)
    {x : D.QuatAdelic} (hx : x ∈ D.scalarAdelic.range ⊔ K) :
    χ (traceFormulaAux_zOfZK D K (τ x)) = χ (traceFormulaAux_zOfZK D K x) := by
  obtain ⟨z', hz', hχz'⟩ := hτ_scalar (traceFormulaAux_zOfZK D K x)
  have hk := hτ_K _ (traceFormulaAux_zOfZK_spec D K hx)
  rw [map_mul, hz'] at hk
  exact (traceFormulaAux_chi_zOfZK_eq D K χ hχ_K
    ((traceFormulaAux_tau_ZK D K χ τ hτ_K hτ_K_inv hτ_scalar x).mpr hx) hk).trans hχz'

end TraceFormulaAux1

end Lib.HilbertGalois.BaseChange
