module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormLoc
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Finite-adelic norm `quadNormIdele` for `F₀ = quadExtField F d / F`

Defines `quadNormAdele` and `quadNormIdele` via Galois descent (`New.mem_range_finAdeleIncl_iff`)
and proves:
* `finAdeleIncl_quadNormAdele`: `finAdeleIncl F F₀ (quadNormAdele x) = x * quadSigmaAdele F d x`.
* `quadNormIdele_evalAt`, `quadNormIdele_unitEmbedding`, `quadNormIdele_mem_integralUnits`.
* `scalarGL_quadNormIdele_mem_quadRamBaseSubgroup`: norm of a `1 mod 𝔫₀` unit idele lies in
  `quadRamBaseSubgroup F d 𝔫` (using `localQuadChar_unit_iff_isSquare` at ramified places).
* `quadNormIdele_apply_eq_one_of_dvd`, `rayClassMk_toFractionalIdeal_quadNormIdele`:
  compatibility with `quadNormRayClassMap F d 𝔫`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section QuadNormAdele

omit [NumberField F] in
private lemma gal_eq_one_or_quadExtGalAut {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (τ : quadExtField F d ≃ₐ[F] quadExtField F d) :
    τ = AlgEquiv.refl ∨ τ = quadExtGalAut F d := by
  let pb : PowerBasis F (quadExtField F d) :=
    IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) = quadExtSqrtMem F d :=
    Subtype.ext rfl
  have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
    rw [← map_pow, show (quadExtSqrtMem F d) ^ 2 = algebraMap F (quadExtField F d) (d : F) from
      Subtype.ext (by simpa [quadExtSqrtMem] using Rational.realQuadSqrt_sq d), τ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      simpa [pb, hgen] using h))
  · right; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      simpa [pb, hgen, hσ] using h))

private lemma quadSigmaAdele_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : New.𝔸f (quadExtField F d)) :
    quadSigmaAdele F d (quadSigmaAdele F d x) = x := by
  rw [quadSigmaAdele, New.adeleMap_adeleMap,
    show (quadExtGalAut F d).toRingHom.comp (quadExtGalAut F d).toRingHom = RingHom.id _ from
      RingHom.ext (quadExtGalAut_sq F hσ), New.adeleMap_id]

lemma exists_finAdeleIncl_eq_mul_sigma {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : New.𝔸f (quadExtField F d)) :
    ∃ n : New.𝔸f F, New.finAdeleIncl F (quadExtField F d) n = x * quadSigmaAdele F d x := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  rw [← RingHom.mem_range, New.mem_range_finAdeleIncl_iff]
  intro τ
  rcases gal_eq_one_or_quadExtGalAut F hσ τ with rfl | rfl
  · exact New.adeleMap_id _
  · change quadSigmaAdele F d (x * quadSigmaAdele F d x) = x * quadSigmaAdele F d x
    rw [map_mul, quadSigmaAdele_involutive F hσ, mul_comm]

/-- Multiplicative norm `New.𝔸f (quadExtField F d) →* New.𝔸f F` characterized by
`finAdeleIncl (quadNormAdele x) = x * σ x`. -/
def quadNormAdele (d : ℕ)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    New.𝔸f (quadExtField F d) →* New.𝔸f F where
  toFun x := (exists_finAdeleIncl_eq_mul_sigma F hσ x).choose
  map_one' := New.adeleMap_injective (algebraMap F (quadExtField F d)) (by
    change New.finAdeleIncl F (quadExtField F d) _ = New.finAdeleIncl F (quadExtField F d) 1
    rw [(exists_finAdeleIncl_eq_mul_sigma F hσ 1).choose_spec, map_one, one_mul, map_one])
  map_mul' x y := New.adeleMap_injective (algebraMap F (quadExtField F d)) (by
    change New.finAdeleIncl F (quadExtField F d) _ = New.finAdeleIncl F (quadExtField F d) (_ * _)
    rw [(exists_finAdeleIncl_eq_mul_sigma F hσ (x * y)).choose_spec,
      map_mul (quadSigmaAdele F d), map_mul (New.finAdeleIncl F (quadExtField F d)),
      (exists_finAdeleIncl_eq_mul_sigma F hσ x).choose_spec,
      (exists_finAdeleIncl_eq_mul_sigma F hσ y).choose_spec]
    ring)

/-- Finite-idelic norm `(New.𝔸f (quadExtField F d))ˣ →* (New.𝔸f F)ˣ`. -/
def quadNormIdele (d : ℕ)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    (New.𝔸f (quadExtField F d))ˣ →* (New.𝔸f F)ˣ :=
  Units.map (quadNormAdele F d hσ)

lemma finAdeleIncl_quadNormAdele {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : New.𝔸f (quadExtField F d)) :
    New.finAdeleIncl F (quadExtField F d) (quadNormAdele F d hσ x) =
      x * quadSigmaAdele F d x :=
  (exists_finAdeleIncl_eq_mul_sigma F hσ x).choose_spec

lemma quadNormAdele_evalAt {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : New.𝔸f (quadExtField F d)) (w : New.FinPlace (quadExtField F d)) :
    New.locMap (algebraMap F (quadExtField F d)) rfl (quadNormAdele F d hσ x (w.below F)) =
      x w * New.locMap (quadExtGalAut F d).toRingHom rfl
        (x (New.FinPlace.comap (quadExtGalAut F d).toRingHom w)) := by
  have h := congrArg (fun a : New.𝔸f (quadExtField F d) ↦ a w)
    (finAdeleIncl_quadNormAdele F hσ x)
  rw [New.finAdeleIncl, New.adeleMap_apply (algebraMap F (quadExtField F d)) rfl,
    FiniteAdeleRing.mul_apply, quadSigmaAdele,
    New.adeleMap_apply (quadExtGalAut F d).toRingHom rfl] at h
  exact h

lemma quadNormIdele_unitEmbedding {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (α : (quadExtField F d)ˣ) :
    quadNormIdele F d hσ (unitEmbedding (𝓞 (quadExtField F d)) (quadExtField F d) α) =
      unitEmbedding (𝓞 F) F (Units.map (Algebra.norm F) α) := by
  apply Units.ext
  apply New.adeleMap_injective (algebraMap F (quadExtField F d))
  change New.finAdeleIncl F (quadExtField F d) (quadNormAdele F d hσ _) =
    New.finAdeleIncl F (quadExtField F d) _
  rw [finAdeleIncl_quadNormAdele, New.finAdeleIncl]
  change (algebraMap (quadExtField F d) (New.𝔸f (quadExtField F d)) α.1) *
      New.adeleMap (quadExtGalAut F d).toRingHom
        (algebraMap (quadExtField F d) (New.𝔸f (quadExtField F d)) α.1) =
    New.adeleMap (algebraMap F (quadExtField F d))
      (algebraMap F (New.𝔸f F) (Algebra.norm F α.1))
  rw [New.adeleMap_algebraMap, New.adeleMap_algebraMap, ← map_mul,
    algebraMap_norm_eq_mul_sigma F h2 hσ α.1]; rfl

lemma quadNormIdele_mem_integralUnits {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {u : (New.𝔸f (quadExtField F d))ˣ}
    (hu : u ∈ integralUnits (𝓞 (quadExtField F d)) (quadExtField F d)) :
    quadNormIdele F d hσ u ∈ integralUnits (𝓞 F) F := by
  obtain ⟨hu1, hu2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu
  have hmem (x : New.𝔸f (quadExtField F d)) (hx : x ∈ integralAdeles (𝓞 (quadExtField F d)) (quadExtField F d)) :
      quadNormAdele F d hσ x ∈ integralAdeles (𝓞 F) F := by
    change quadNormAdele F d hσ x ∈ New.Ô F
    rw [← New.adeleMap_mem_Ô (f := algebraMap F (quadExtField F d))]
    change New.finAdeleIncl F (quadExtField F d) (quadNormAdele F d hσ x) ∈ New.Ô (quadExtField F d)
    rw [finAdeleIncl_quadNormAdele]
    refine (New.Ô (quadExtField F d)).mul_mem hx ?_
    rw [quadSigmaAdele, New.adeleMap_mem_Ô]
    exact hx
  refine mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨hmem u.1 hu1, ?_⟩
  rw [← map_inv (quadNormIdele F d hσ) u]
  exact hmem (u⁻¹).1 hu2

lemma quadNormIdele_apply_eq_one_of_dvd {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰} {x : (New.𝔸f (quadExtField F d))ˣ}
    (hx : ∀ w : HeightOneSpectrum (𝓞 (quadExtField F d)),
      w.asIdeal ∣ (quadExtLevel F d 𝔫).1 → (x : New.𝔸f (quadExtField F d)) w = 1)
    {v : New.FinPlace F} (hv : v.asIdeal ∣ 𝔫.1) :
    ((quadNormIdele F d hσ x : (New.𝔸f F)ˣ) : New.𝔸f F) v = 1 := by
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
  have hwb : w.below F = v := hw
  subst hwb
  have hwdvd : w.asIdeal ∣ (quadExtLevel F d 𝔫).1 :=
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.dvd_iff_le.mp hv))
  have hσdvd : (New.FinPlace.comap (quadExtGalAut F d).toRingHom w).asIdeal ∣
      (quadExtLevel F d 𝔫).1 := comap_quadExtGalAut_dvd F 𝔫 w hwdvd
  have hev := quadNormAdele_evalAt F hσ x.1 w
  rw [hx w hwdvd, hx _ hσdvd, map_one, mul_one] at hev
  exact (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl).injective
    (hev.trans (map_one (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl)).symm)

lemma comap_eq_of_ram {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {w : New.FinPlace (quadExtField F d)} (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2, hram] at hmul
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hcard : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard = 1 := by
    have hpos : 1 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard := by
      by_contra! h0
      have h0' : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard = 0 := by omega
      rw [h0', zero_mul] at hmul; omega
    nlinarith
  obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp hcard
  have hw_mem : w ∈ ({u : New.FinPlace (quadExtField F d) | u.below F = w.below F} : Set _) := rfl
  have hσ_mem : New.FinPlace.comap (quadExtGalAut F d).toRingHom w ∈
      ({u : New.FinPlace (quadExtField F d) | u.below F = w.below F} : Set _) := by
    ext x
    change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) ∈ w.asIdeal ↔ _
    rw [show RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) =
      RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x from
        Subtype.ext ((quadExtGalAut F d).commutes x)]; rfl
  rw [hu₀] at hw_mem hσ_mem
  exact hσ_mem.trans hw_mem.symm

/-- If `u` is a finite unit idele of `F₀` congruent to `1 mod 𝔫₀`, then `scalarGL (quadNormIdele u)`
lies in `quadRamBaseSubgroup F d 𝔫`. -/
theorem scalarGL_quadNormIdele_mem_quadRamBaseSubgroup {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {u : (New.𝔸f (quadExtField F d))ˣ}
    (hu : u ∈ integralUnits (𝓞 (quadExtField F d)) (quadExtField F d))
    (hcong : (⟨(u : New.𝔸f (quadExtField F d)),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
        integralAdeles (𝓞 (quadExtField F d)) (quadExtField F d)) ∈
      completedIdeal (quadExtField F d) (quadExtLevel F d 𝔫).1) :
    scalarGL (quadNormIdele F d hσ u) ∈ quadRamBaseSubgroup F d 𝔫 := by
  have hy_unit := quadNormIdele_mem_integralUnits F hσ hu
  have hy_cong : (⟨((quadNormIdele F d hσ u : (New.𝔸f F)ˣ) : New.𝔸f F),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hy_unit).1⟩ - 1 :
        integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [mem_completedIdeal_iff_forall_val]; intro v
    change Valued.v (((quadNormIdele F d hσ u : (New.𝔸f F)ˣ) : New.𝔸f F) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · obtain ⟨w₁, w₂, hne, hb₁, hb₂, hwσ⟩ := hsplit_n v hv
      subst hb₁; subst hwσ
      have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
      have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₁
      rw [h2] at hmul
      have hfin : {w : New.FinPlace (quadExtField F d) | w.below F = w₁.below F}.Finite :=
        Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
      have hge2 : 2 ≤ {w : New.FinPlace (quadExtField F d) | w.below F = w₁.below F}.ncard :=
        (Set.ncard_pair hne) ▸ Set.ncard_le_ncard
          (by rintro w (rfl | rfl); rfl; exact hb₂) hfin
      have hef_pos : 0 < w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      have hef1 : w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) = 1 := by
        nlinarith
      have he1 : w₁.asIdeal.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef1
      have hq1 : w₁.q = (w₁.below F).q := by
        have : w₁.asIdeal.LiesOver (w₁.below F).asIdeal := ⟨rfl⟩
        have hp := Ideal.absNorm_pow_inertiaDeg (w₁.below F).asIdeal w₁.asIdeal
        rw [Nat.eq_one_of_mul_eq_one_left hef1, pow_one] at hp; exact hp.symm
      have hsurj := surjective_locMap_of_ram_one_q_eq F he1 hq1
      have hv_eq (a : New.LocField (w₁.below F)) :
          Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl a) = Valued.v a := by
        obtain ⟨z, hz⟩ := hsurj (New.uniformizer w₁ : New.LocField w₁)
        exact New.v_locMap_eq_of_isUnit_log _ rfl ⟨z, by rw [hz]; simp⟩ a
      have hev := quadNormAdele_evalAt F hσ u.1 w₁
      have hcnt (w : New.FinPlace (quadExtField F d)) (hwb : w.below F = w₁.below F)
          (hwe : w.asIdeal.ramificationIdx (𝓞 F) = 1) :
          FractionalIdeal.count (quadExtField F d) w
              ((quadExtLevel F d 𝔫).1 : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) =
            FractionalIdeal.count F (w₁.below F) (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have : w.asIdeal.LiesOver (w₁.below F).asIdeal := ⟨hwb.symm ▸ rfl⟩
        rw [FractionalIdeal.count_coeIdeal _ _ (ne_zero_ideal0 _),
          FractionalIdeal.count_coeIdeal _ _ (ne_zero_ideal0 _),
          Ideal.count_associates_factors_eq (ne_zero_ideal0 _) w.isPrime w.ne_bot,
          Ideal.count_associates_factors_eq (ne_zero_ideal0 _) (w₁.below F).isPrime (w₁.below F).ne_bot,
          w.count_normalizedFactors_eq_multiplicity (ne_zero_ideal0 _),
          (w₁.below F).count_normalizedFactors_eq_multiplicity (ne_zero_ideal0 _)]
        have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
          (R := 𝓞 F) (S := 𝓞 (quadExtField F d)) (I := 𝔫.1) (ne_zero_ideal0 𝔫)
          (w₁.below F).irreducible w.irreducible w.ne_bot
        rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w₁.below F).ne_bot, hwe, Nat.cast_one,
          one_mul,
          (FiniteMultiplicity.of_prime_left (w₁.below F).prime (ne_zero_ideal0 𝔫)).emultiplicity_eq_multiplicity]
          at hmult
        change emultiplicity w.asIdeal (quadExtLevel F d 𝔫).1 = _ at hmult
        rw [(FiniteMultiplicity.of_prime_left w.prime (ne_zero_ideal0 (quadExtLevel F d 𝔫))).emultiplicity_eq_multiplicity]
          at hmult
        exact_mod_cast (ENat.natCast_inj.mp hmult)
      have hcnt₁ := hcnt w₁ rfl he1
      have hw₂_e : (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁).asIdeal.ramificationIdx (𝓞 F) = 1 := by
        have hmul2 := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
          (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁)
        rw [hb₂, h2] at hmul2
        have hp2 : 0 < (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁).asIdeal.ramificationIdx (𝓞 F) *
            (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁).asIdeal.inertiaDeg (𝓞 F) :=
          Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul2; omega
        have hef2 : (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁).asIdeal.ramificationIdx (𝓞 F) *
            (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁).asIdeal.inertiaDeg (𝓞 F) = 1 := by
          nlinarith
        exact Nat.eq_one_of_mul_eq_one_right hef2
      have hcnt₂ := hcnt _ hb₂ hw₂_e
      have hu1_c := mem_completedIdeal_iff_forall_val.mp hcong w₁
      have hu2_c := mem_completedIdeal_iff_forall_val.mp hcong
        (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁)
      rw [hcnt₁] at hu1_c; rw [hcnt₂] at hu2_c
      have hσ_val (a : New.LocField (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁)) :
          Valued.v (New.locMap (quadExtGalAut F d).toRingHom rfl a) = Valued.v a :=
        New.v_locMap_eq_of_surjective _ rfl (quadExtGalAut F d).surjective a
      have hsub : New.locMap (algebraMap F (quadExtField F d)) rfl
          (((quadNormIdele F d hσ u : (New.𝔸f F)ˣ) : New.𝔸f F) (w₁.below F) - 1) =
          (u.1 w₁ - 1) * New.locMap (quadExtGalAut F d).toRingHom rfl
              (u.1 (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁)) +
            New.locMap (quadExtGalAut F d).toRingHom rfl
              (u.1 (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁) - 1) := by
        rw [map_sub, map_one, show New.locMap (algebraMap F (quadExtField F d)) rfl
          (((quadNormIdele F d hσ u : (New.𝔸f F)ˣ) : New.𝔸f F) (w₁.below F)) = _ from hev,
          map_sub, map_one]
        ring
      rw [← hv_eq, hsub]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hσ_val, mem_integralUnits_iff.mp hu _, mul_one]; exact hu1_c
      · rw [hσ_val]; exact hu2_c
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
      exact (Valuation.map_sub _ _ _).trans
        (max_le (mem_integralUnits_iff.mp hy_unit v).le (by simp))
  have hK1 : scalarGL (quadNormIdele F d hσ u) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_sub_one_mem 𝔫 hy_unit hy_cong
  refine Subgroup.mem_inf.mpr ⟨hK1, ?_⟩
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  intro v ⟨w, hwb, hram⟩
  subst hwb
  have hwσ := comap_eq_of_ram F h2 hram
  let yv : (New.LocField (w.below F))ˣ :=
    Units.map (adeleEvalRingHom (w.below F)).toMonoidHom (quadNormIdele F d hσ u)
  let uw : (New.LocField w)ˣ := Units.map (adeleEvalRingHom w).toMonoidHom u
  have hyv_eq : Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom yv =
      uw * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom uw := by
    apply Units.ext
    have hloc : ∀ (w' : New.FinPlace (quadExtField F d))
        (h : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w'),
        New.locMap (quadExtGalAut F d).toRingHom h (u.1 w') =
          New.locMap (quadExtGalAut F d).toRingHom rfl
            (u.1 (New.FinPlace.comap (quadExtGalAut F d).toRingHom w)) := fun w' h ↦ by
      subst h; rfl
    change New.locMap (algebraMap F (quadExtField F d)) rfl (quadNormAdele F d hσ u.1 (w.below F)) =
      u.1 w * New.locMap (quadExtGalAut F d).toRingHom hwσ (u.1 w)
    rw [hloc w hwσ]; exact quadNormAdele_evalAt F hσ u.1 w
  have hchar : localQuadChar F d w hwσ yv = 1 := by
    simp only [localQuadChar]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨uw, hyv_eq⟩ h]
  have hyv_v : Valued.v (yv : New.LocField (w.below F)) = 1 :=
    mem_integralUnits_iff.mp hy_unit (w.below F)
  obtain ⟨r, hr⟩ := (QBCR.localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram yv hyv_v).mp hchar
  have hr0 : r ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hr
    have hlt := (Valued.v (R := New.LocField (w.below F))).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hr)
    exact hlt.ne hyv_v
  let yint : (New.LocInt (w.below F))ˣ :=
    ⟨⟨yv.1, hyv_v.le⟩, ⟨yv⁻¹.1, by
        change Valued.v (yv⁻¹).1 ≤ 1
        rw [Units.val_inv_eq_inv_val, map_inv₀, hyv_v, inv_one]⟩,
      Subtype.ext yv.mul_inv, Subtype.ext yv.inv_mul⟩
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) yint, ?_, ?_⟩
  · refine ⟨by change (Matrix.GeneralLinearGroup.map _ _).1 1 0 = 0; simp,
      ⟨Units.mk0 r hr0, by
        change IsLocalRing.residue (New.LocInt (w.below F)) ⟨yv.1, hyv_v.le⟩ = r ^ 2
        rw [sq]; exact hr⟩,
      ⟨Units.mk0 r hr0, by
        change IsLocalRing.residue (New.LocInt (w.below F)) ⟨yv.1, hyv_v.le⟩ = r ^ 2
        rw [sq]; exact hr⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, yv, yint, adeleEvalRingHom]

end QuadNormAdele

end Lib.HilbertGalois
