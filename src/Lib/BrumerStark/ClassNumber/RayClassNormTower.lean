module

public import Lib.BrumerStark.ClassNumber.RayClassExtTower
import Mathlib.RingTheory.DedekindDomain.Instances

/-!
# Relative Norm on `T`-Smoothed Ray Class Groups in a Tower

For a tower `F ⊆ K ⊆ H` (`H / F` abelian CM, `T` a finite set of primes of `F`), defines the
relative norm `rayClassNormTower F H K T : Cl^T(H) →* Cl^T(K)` (ideal norm `Ideal.relNorm`) and
proves its basic identities with the extension map `rayClassExtTower F H K T : Cl^T(K) →* Cl^T(H)`:

* `rayClassNormTower_rayClassExtTower`: `N_{H/K} ∘ ext = (·) ^ [H : K]`;
* `rayClassExtTower_rayClassNormTower`: `ext ∘ N_{H/K} = ∏_{σ ∈ Gal(H/K)} σ`;
* `rayClassNormTower_rayClassAutT`: `N_{H/K}` is `Gal(H/F)`-equivariant.

Used for Dasgupta–Kakde (2023), Lemma 5.2 and Lemma 5.6, eqs. (72)–(76).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

section RayClassNormTower

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
  (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K H] [IsScalarTower F K H]
  (T : Finset (HeightOneSpectrum (𝓞 F)))

omit [NumberField.IsCMField H] in
private theorem algebraMap_intNorm_tower [IsGalois K H] (x : 𝓞 H) :
    algebraMap (𝓞 K) (𝓞 H) (Algebra.intNorm (𝓞 K) (𝓞 H) x) =
      ∏ σ : H ≃ₐ[K] H, RingOfIntegers.mapRingEquiv σ.toRingEquiv x := by
  apply NumberField.RingOfIntegers.coe_injective
  change algebraMap K H (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 H) x)) =
    ((∏ σ : H ≃ₐ[K] H, RingOfIntegers.mapRingEquiv σ.toRingEquiv x : 𝓞 H) : H)
  rw [Algebra.algebraMap_intNorm (L := H), Algebra.norm_eq_prod_automorphisms]
  push_cast
  rfl

omit [NumberField.IsCMField H] in
private theorem map_relNorm_tower [IsGalois K H] (I : Ideal (𝓞 H)) :
    (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 H)) =
      ∏ σ : H ≃ₐ[K] H, I.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom := by
  classical
  let R := 𝓞 K; let S := 𝓞 H
  let cO : (H ≃ₐ[K] H) → S →+* S := fun σ ↦ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
  refine Ideal.eq_of_localization_maximal fun Q hQ ↦ ?_
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField H)
  let P := Q.under R; have hP : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have : NeZero P := ⟨fun h ↦ by have : Q.LiesOver (⊥ : Ideal R) := ⟨h.symm⟩; exact hQ0 (Ideal.eq_bot_of_liesOver_bot R Q)⟩
  let Rₚ := Localization.AtPrime P; let P' := Algebra.algebraMapSubmonoid S P.primeCompl; let Sₚ := Localization P'
  have hfQ : (IsLocalization.map (Localization.AtPrime Q) (RingHom.id S)
      (fun _ ⟨_, hr, h⟩ ↦ h ▸ hr : P' ≤ Q.primeCompl.comap (RingHom.id S))).comp (algebraMap S Sₚ) =
      algebraMap S (Localization.AtPrime Q) := IsLocalization.map_comp _
  suffices hloc : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) =
      (∏ σ : H ≃ₐ[K] H, I.map (cO σ)).map (algebraMap S Sₚ) by
    rw [← hfQ, ← Ideal.map_map, ← Ideal.map_map, hloc]
  obtain ⟨⟨x, s⟩, hgen⟩ := IsLocalization.mk'_surjective P' (Submodule.IsPrincipal.generator (I.map (algebraMap S Sₚ)))
  dsimp only at hgen; let J : Ideal S := Ideal.span {x}
  have hu : IsUnit (IsLocalization.mk' Sₚ (1 : S) s) :=
    ⟨⟨IsLocalization.mk' Sₚ 1 s, algebraMap S Sₚ s.1, by rw [IsLocalization.mk'_spec, map_one],
      by rw [mul_comm, IsLocalization.mk'_spec, map_one]⟩, rfl⟩
  have hIJ : J.map (algebraMap S Sₚ) = I.map (algebraMap S Sₚ) := by
    rw [← (I.map (algebraMap S Sₚ)).span_singleton_generator, ← hgen, IsLocalization.mk'_eq_mul_mk'_one,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_right_unit hu]
  have hc_sub : ∀ σ : H ≃ₐ[K] H, P' ≤ P'.comap (cO σ) := fun σ _ ⟨r, hr, h⟩ ↦
    ⟨r, hr, h ▸ RingOfIntegers.ext (σ.commutes (r : K)).symm⟩
  have hcSₚ : ∀ σ : H ≃ₐ[K] H,
      (IsLocalization.map Sₚ (cO σ) (hc_sub σ)).comp (algebraMap S Sₚ) = (algebraMap S Sₚ).comp (cO σ) :=
    fun σ ↦ IsLocalization.map_comp (hc_sub σ)
  have hN_IJ : (Ideal.relNorm R I).map (algebraMap R Rₚ) = (Ideal.relNorm R J).map (algebraMap R Rₚ) := by
    simp_rw [← Ideal.spanNorm_eq]
    rw [← Ideal.spanIntNorm_localization R I P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ,
      ← Ideal.spanIntNorm_localization R J P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ, hIJ]
  have hN_map : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) =
      ((Ideal.relNorm R J).map (algebraMap R S)).map (algebraMap S Sₚ) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S Sₚ, IsScalarTower.algebraMap_eq R Rₚ Sₚ,
      ← Ideal.map_map, hN_IJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rₚ Sₚ,
      IsScalarTower.algebraMap_eq R S Sₚ, ← Ideal.map_map]
  have hspan_prod : ∀ (s : Finset (H ≃ₐ[K] H)) (f : (H ≃ₐ[K] H) → S),
      Ideal.span {∏ σ ∈ s, f σ} = ∏ σ ∈ s, Ideal.span {f σ} := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
    | insert σ s hσ ih =>
      rw [Finset.prod_insert hσ, ← Ideal.span_singleton_mul_span_singleton, ih, Finset.prod_insert hσ]
  have hmap_prod : ∀ (s : Finset (H ≃ₐ[K] H)) (f : (H ≃ₐ[K] H) → Ideal S),
      (∏ σ ∈ s, f σ).map (algebraMap S Sₚ) = ∏ σ ∈ s, (f σ).map (algebraMap S Sₚ) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top, Ideal.map_top]
    | insert σ s hσ ih => rw [Finset.prod_insert hσ, Ideal.map_mul, ih, Finset.prod_insert hσ]
  have hNJ : (Ideal.relNorm R J).map (algebraMap R S) = ∏ σ : H ≃ₐ[K] H, J.map (cO σ) := by
    rw [Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, algebraMap_intNorm_tower H K x,
      hspan_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [hN_map, hNJ, hmap_prod Finset.univ, hmap_prod Finset.univ]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [Ideal.map_map, ← hcSₚ σ, ← Ideal.map_map, hIJ, Ideal.map_map, hcSₚ σ, ← Ideal.map_map]

/-- The relative norm of an ideal of `𝓞 H` coprime to `𝔪_T(H)` is coprime to `𝔪_T(K)`.

Proof sketch: as in `Lib.BrumerStark.DyadicEq.rayClassNormT` (`bs-int`
`DyadicEq/RayClassNorm.lean`), with `map_relNorm`-type containment
`(relNorm I).map (algebraMap (𝓞 K) (𝓞 H)) ≤ ∏_σ σ I` replaced by `Ideal.le_relNorm`-style lemmas, or
directly: a maximal `p ⊇ relNorm I + 𝔪_T(K)` has a prime `P ∣ p` of `𝓞 H` dividing `I` (prime
factors of `relNorm I` lie under prime factors of `I`, `Ideal.relNorm_eq_pow_of_isMaximal`) and
`𝔪_T(H) = 𝔪_T(K) 𝓞_H` (`rayIdealT_tower_eq_map`). -/
theorem relNorm_mem_integralIdealsPrimeTo_tower {I : Ideal (𝓞 H)}
    (hI : I ∈ integralIdealsPrimeTo (smoothingModulusT F H T)) :
    Ideal.relNorm (𝓞 K) I ∈ integralIdealsPrimeTo (smoothingModulusT F K T) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  have : IsGalois K H := IsGalois.tower_top_of_isGalois F K H
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  obtain ⟨hIne, _⟩ :=
    Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hI)
  refine ⟨mt Ideal.relNorm_eq_bot_iff.mp hIne, ?_⟩
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  have : p.IsPrime := hp.isPrime
  obtain ⟨⟨P, hPp, hPlo⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 H)))
  have hN_le : (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 H)) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr (le_trans (le_trans le_sup_left hle) (hPlo.over.symm ▸ le_rfl))
  have hm_le : (smoothingModulusT F H T).finitePart ≤ P := by
    rw [rayIdealT_tower_eq_map F H K T]
    exact Ideal.map_le_iff_le_comap.mpr
      (le_trans (le_trans le_sup_right hle) (hPlo.over.symm ▸ le_rfl))
  rw [map_relNorm_tower H K I] at hN_le
  have hex : ∀ s : Finset (H ≃ₐ[K] H),
      (∏ σ ∈ s, I.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom) ≤ P →
        ∃ σ ∈ s, I.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom ≤ P := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top] at hs
      exact absurd (top_le_iff.mp hs) hPp.ne_top
    | insert σ s hσ ih =>
      rw [Finset.prod_insert hσ] at hs
      rcases hPp.mul_le.mp hs with h1 | h2
      · exact ⟨σ, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨τ, hτ, h2⟩ := ih h2
        exact ⟨τ, Finset.mem_insert_of_mem hτ, h2⟩
  obtain ⟨σ, -, hσI⟩ := hex Finset.univ hN_le
  have hIc := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp
      (mapIntegralIdealsPrimeToT T (σ.restrictScalars F) ⟨I, hI⟩).2)).2
  exact hPp.ne_top (top_le_iff.mp (hIc ▸ sup_le hσI hm_le))

/-- If `x ≡ 1 mod 𝔪_T(H)` then `N_{H/K}(x) ≡ 1 mod 𝔪_T(K)`.

Proof sketch: in the Galois closure, `N(x) = ∏ τ(x)` and each `τ(x) ≡ 1` modulo the extension of
`𝔪_T` (which is Galois-stable since `T` consists of primes of `F`); conclude with
`Ideal.comap_map_eq_self_of_faithfullyFlat` (cf. `bs-int` `algebraMap_intNorm_cmMaximalReal`). -/
theorem intNorm_sub_one_mem_tower {x : 𝓞 H}
    (hx : x - 1 ∈ (smoothingModulusT F H T).finitePart) :
    Algebra.intNorm (𝓞 K) (𝓞 H) x - 1 ∈ (smoothingModulusT F K T).finitePart := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  have : IsGalois K H := IsGalois.tower_top_of_isGalois F K H
  have h_mem : ∀ σ : H ≃ₐ[K] H,
      RingOfIntegers.mapRingEquiv σ.toRingEquiv x - 1 ∈ (smoothingModulusT F H T).finitePart := by
    intro σ
    let eO := RingOfIntegers.mapRingEquiv (σ.restrictScalars F).toRingEquiv
    change eO x - 1 ∈ (smoothingModulusT F H T).finitePart
    rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T (σ.restrictScalars F)]
    exact Ideal.mem_map_of_mem eO.toRingHom hx
  have hprod : (∏ σ : H ≃ₐ[K] H, RingOfIntegers.mapRingEquiv σ.toRingEquiv x) - 1 ∈
      (smoothingModulusT F H T).finitePart := by
    have hfin : ∀ s : Finset (H ≃ₐ[K] H),
        (∏ σ ∈ s, RingOfIntegers.mapRingEquiv σ.toRingEquiv x) - 1 ∈
          (smoothingModulusT F H T).finitePart := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [(smoothingModulusT F H T).finitePart.zero_mem]
      | insert σ s hσ ih =>
        rw [Finset.prod_insert hσ,
          show RingOfIntegers.mapRingEquiv σ.toRingEquiv x *
              (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv x) - 1 =
            (RingOfIntegers.mapRingEquiv σ.toRingEquiv x - 1) *
              (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv x) +
            ((∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv x) - 1) by ring]
        exact (smoothingModulusT F H T).finitePart.add_mem
          ((smoothingModulusT F H T).finitePart.mul_mem_right _ (h_mem σ)) ih
    exact hfin Finset.univ
  rw [← algebraMap_intNorm_tower H K x,
    show (1 : 𝓞 H) = algebraMap (𝓞 K) (𝓞 H) 1 from (map_one _).symm,
    ← (algebraMap (𝓞 K) (𝓞 H)).map_sub] at hprod
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 H) (smoothingModulusT F K T).finitePart,
    Ideal.mem_comap, ← rayIdealT_tower_eq_map F H K T]
  exact hprod

/-- The relative norm on integral ideals prime to `𝔪_T`. -/
def relNormIntegralIdealsTower :
    integralIdealsPrimeTo (smoothingModulusT F H T) →*
      integralIdealsPrimeTo (smoothingModulusT F K T) where
  toFun I := ⟨Ideal.relNorm (𝓞 K) I.1, relNorm_mem_integralIdealsPrimeTo_tower F H K T I.2⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top])
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Relative norm `N_{H/K} : Cl^T(H) →* Cl^T(K)` on `T`-smoothed ray class groups. -/
def rayClassNormTower :
    RayClassGroup (smoothingModulusT F H T) →* RayClassGroup (smoothingModulusT F K T) :=
  idealClassLift ((idealClass (smoothingModulusT F K T)).comp (relNormIntegralIdealsTower F H K T))
    fun J hJ ↦ by
      obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
      rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
      refine ⟨Algebra.intNorm (𝓞 K) (𝓞 H) α, intNorm_sub_one_mem_tower F H K T hα1,
        fun w hw ↦ by simp [smoothingModulusT] at hw, ?_⟩
      change Ideal.relNorm (𝓞 K) J.1 = Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 H) α}
      rw [hspan, Ideal.relNorm_singleton]

theorem rayClassNormTower_idealClass (J : integralIdealsPrimeTo (smoothingModulusT F H T)) :
    rayClassNormTower F H K T (idealClass (smoothingModulusT F H T) J) =
      idealClass (smoothingModulusT F K T) (relNormIntegralIdealsTower F H K T J) :=
  idealClassLift_idealClass _ _ J

/-- `N_{H/K} ∘ ext_{H/K} = (·) ^ [H : K]`.

Proof sketch: `RayClassGroup.hom_ext`; on ideal classes use `Ideal.relNorm_algebraMap`
(`relNorm (I.map (algebraMap _ _)) = I ^ finrank`). -/
theorem rayClassNormTower_rayClassExtTower (x : RayClassGroup (smoothingModulusT F K T)) :
    rayClassNormTower F H K T (rayClassExtTower F H K T x) = x ^ Module.finrank K H := by
  obtain ⟨I, rfl⟩ := idealClass_surjective _ x
  rw [rayClassExtTower_idealClass, rayClassNormTower_idealClass, ← map_pow]
  congr 1
  apply Subtype.ext
  change Ideal.relNorm (𝓞 K) (I.1.map (algebraMap (𝓞 K) (𝓞 H))) = I.1 ^ Module.finrank K H
  rw [Ideal.relNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 H) H]

/-- `ext_{H/K} ∘ N_{H/K} = ∏_{σ ∈ Gal(H/K)} σ` on `Cl^T(H)`.

Proof sketch: `RayClassGroup.hom_ext`; on ideal classes use
`Ideal.map_algebraMap_relNorm`-type identity `(relNorm I) 𝓞_H = ∏_{σ ∈ Gal(H/K)} σ(I)` (Galois
case; cf. `bs-int` `map_relNorm_cmMaximalReal` for the quadratic case) and
`rayClassAutT_idealClass`. -/
theorem rayClassExtTower_rayClassNormTower [IsGalois K H]
    (x : RayClassGroup (smoothingModulusT F H T)) :
    rayClassExtTower F H K T (rayClassNormTower F H K T x) =
      ∏ σ : H ≃ₐ[K] H, rayClassAutT T (σ.restrictScalars F) x := by
  classical
  obtain ⟨I, rfl⟩ := idealClass_surjective _ x
  rw [rayClassNormTower_idealClass, rayClassExtTower_idealClass]
  simp_rw [rayClassAutT_idealClass]
  rw [← map_prod]
  congr 1
  apply Subtype.ext
  change (Ideal.relNorm (𝓞 K) I.1).map (algebraMap (𝓞 K) (𝓞 H)) =
    ((integralIdealsPrimeTo (smoothingModulusT F H T)).subtype
      (∏ σ : H ≃ₐ[K] H, mapIntegralIdealsPrimeToT T (σ.restrictScalars F) I))
  rw [map_prod, map_relNorm_tower H K I.1]
  rfl

/-- `N_{H/K}` is `Gal(H/F)`-equivariant: `N(σ x) = σ|_K N(x)`.

Proof sketch: `RayClassGroup.hom_ext`; `Ideal.relNorm` commutes with ring isomorphisms
compatible with the tower (`σ|_K` on `𝓞 K`, `σ` on `𝓞 H`). -/
theorem rayClassNormTower_rayClassAutT [Normal F K] (σ : H ≃ₐ[F] H)
    (x : RayClassGroup (smoothingModulusT F H T)) :
    rayClassNormTower F H K T (rayClassAutT T σ x) =
      rayClassAutT T (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K σ)
        (rayClassNormTower F H K T x) := by
  obtain ⟨I, rfl⟩ := idealClass_surjective _ x
  rw [rayClassAutT_idealClass, rayClassNormTower_idealClass,
    rayClassNormTower_idealClass, rayClassAutT_idealClass]
  congr 1
  apply Subtype.ext
  let σK := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K σ
  let eK := RingOfIntegers.mapRingEquiv σK.toRingEquiv
  let eH := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have he : RingHom.comp (algebraMap K H) (σK.toRingEquiv : K →+* K) =
      RingHom.comp (σ.toRingEquiv : H →+* H) (algebraMap K H) :=
    RingHom.ext fun y ↦ AlgEquiv.restrictNormal_commutes σ K y
  have hint : ∀ z : 𝓞 H,
      eK (Algebra.intNorm (𝓞 K) (𝓞 H) z) = Algebra.intNorm (𝓞 K) (𝓞 H) (eH z) := fun z ↦ by
    apply NumberField.RingOfIntegers.coe_injective
    change σK (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 H) z)) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 H) (eH z))
    rw [Algebra.algebraMap_intNorm (L := H), Algebra.algebraMap_intNorm (L := H)]
    exact (AlgEquiv.eq_symm_apply _).mp
      (Algebra.norm_eq_of_equiv_equiv σK.toRingEquiv σ.toRingEquiv he (z : H))
  change Ideal.relNorm (𝓞 K) (I.1.map eH.toRingHom) = (Ideal.relNorm (𝓞 K) I.1).map eK.toRingHom
  refine le_antisymm ?_ ?_
  · rw [Ideal.relNorm_apply, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : eH.symm z ∈ I.1 := Ideal.symm_apply_mem_of_equiv_iff.mpr hz
    rw [← eH.apply_symm_apply z, ← hint (eH.symm z)]
    exact Ideal.mem_map_of_mem eK.toRingHom (Ideal.subset_span ⟨eH.symm z, hz', rfl⟩)
  · rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    change eK (Algebra.intNorm (𝓞 K) (𝓞 H) z) ∈ Ideal.relNorm (𝓞 K) (I.1.map eH.toRingHom)
    rw [hint z, Ideal.relNorm_apply]
    exact Ideal.subset_span ⟨eH z, Ideal.mem_map_of_mem eH.toRingHom hz, rfl⟩

end RayClassNormTower

end Lib.BrumerStark.ClassNumber
