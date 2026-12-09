module

public import Lib.BrumerStark.Stickelberger
public import TauCeti.Algebra.Module.Presentation.Quadratic
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Module.CharacterModule

/-!
# Core Definitions for the Brumer–Stark Formalization

Shared definitions and Tau Ceti re-exports for the Brumer–Stark formalization, generalized to
finite smoothing sets `T : Finset (HeightOneSpectrum (𝓞 F))` so the `DKSData` parameter class is
closed under both subfield descent (Dasgupta–Kakde (2023), §4.2, §5.2) and base-field ascent
(Dasgupta–Kakde (2023), Lemma 5.3).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark

/-! ### Group-ring involution `#`, character group rings, and quadratic presentations -/

/-- The contragredient `#`-involution `σ ↦ σ⁻¹` on `R[G]`. -/
def groupRingInvolution (R G : Type*) [CommRing R] [CommGroup G] :
    MonoidAlgebra R G ≃+* MonoidAlgebra R G :=
  (MonoidAlgebra.domCongr R R (MulEquiv.inv G)).toRingEquiv

@[simp]
theorem groupRingInvolution_single {R G : Type*} [CommRing R] [CommGroup G] (g : G) (r : R) :
    groupRingInvolution R G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  simp [groupRingInvolution]

/-- The `#`-involution `σ ↦ σ⁻¹` on `minusGroupRing K G c = K[G] / (1 + c)` when `c * c = 1`. -/
def minusGroupRingInvolution (K G : Type*) [CommRing K] [CommGroup G] (c : G) (hc : c * c = 1) :
    minusGroupRing K G c ≃+* minusGroupRing K G c :=
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hI : Ideal.map (groupRingInvolution K G).toRingHom
      (Ideal.span {MonoidAlgebra.single (1 : G) (1 : K) + MonoidAlgebra.single c (1 : K)}) =
      Ideal.span {MonoidAlgebra.single (1 : G) (1 : K) + MonoidAlgebra.single c (1 : K)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp [hc_inv]
  Ideal.quotientEquiv _ _ (groupRingInvolution K G) hI.symm

/-- Odd characters `ψ : G →* Oˣ` (`ψ c = -1`) with respect to an involution `c ∈ G`. -/
def oddCharacters (O G : Type*) [CommRing O] [CommGroup G] (c : G) : Set (G →* Oˣ) :=
  {ψ | ψ c = -1}

/-- The odd character group ring `R_{Ψ⁻}` over `O`, reusing `Set.charGroupRing`. -/
abbrev minusCharGroupRing (O G : Type*) [CommRing O] [CommGroup G] (c : G) :
    Subalgebra O (oddCharacters O G c → O) :=
  (oddCharacters O G c).charGroupRing

/-- An `R`-module `M` is quadratically presented (DK §2.3), reusing
`TauCeti.IsQuadraticallyPresented`. -/
abbrev QuadraticallyPresented (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  TauCeti.IsQuadraticallyPresented R M

/-! ### Condition (1), smooth primes, and the `DK-S` parameter bundle -/

/-- Dasgupta–Kakde condition (1) (`bs-refs/dk.txt` L145–147): no nontrivial root of unity
`ζ ∈ μ(H)` is congruent to `1` modulo every prime `w` of `H` lying above a prime in `T`. -/
def NoRootsOfUnityCongOne (F H : Type) [Field F] [Field H] [Algebra F H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ ζ : (𝓞 H)ˣ, IsOfFinOrder ζ →
    (∀ v ∈ T, ∀ w : HeightOneSpectrum (𝓞 H), w.under (𝓞 F) = v → (ζ : 𝓞 H) - 1 ∈ w.asIdeal) →
    ζ = 1

/-- Singleton case of `NoRootsOfUnityCongOne`: no nontrivial root of unity of `H` is `≡ 1` modulo
every prime of `H` above `q`. -/
abbrev IsSmoothPrime (F H : Type) [Field F] [Field H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) : Prop :=
  NoRootsOfUnityCongOne F H {q}

/-- The Deligne–Ribet residue-characteristic bound on a prime `q` of `F` appearing in
`Lib.Unformalized`: `q` lies over a rational prime `r > [F : ℚ] + 1`. -/
def IsDeligneRibetPrime (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r

/-- Strictly-closed hypothesis bundle for odd-prime `DK-S` tracks (DK §3.2–§5, `bs-refs/dk.txt`
L145–147, L996–998, L1734–1759): `ℓ` is odd, `H / F` is unramified outside `ℓ`, and `T` is a finite
set of primes of `F` not dividing `ℓ` satisfying Condition (1). -/
structure DKSData (ℓ : ℕ) [Fact ℓ.Prime] (F H : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] where
  hℓ_odd : ℓ ≠ 2
  hram : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal →
    Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal
  T : Finset (HeightOneSpectrum (𝓞 F))
  hT_ℓ : ∀ v ∈ T, (ℓ : 𝓞 F) ∉ v.asIdeal
  hT_cond1 : NoRootsOfUnityCongOne F H T

section FieldExt

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-! ### Smoothed `L`-values and Stickelberger elements -/

/-- The `(S, T)`-smoothed Hecke `L`-value `L_{S,T}(χ, 0)` at `s = 0` (`bs-refs/dk.txt` L124–126). -/
def smoothedLValueT [IsAbelianGalois F H] (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : (H ≃ₐ[F] H) →* ℂˣ) : ℂ :=
  open Classical in
  let hχ := galCharToHecke F H χ
  let hfin := galCharToHecke_isFiniteOrder F H χ
  New.Tower.heckeLContinued hχ hfin 0 *
    (∏ v ∈ S, ((1 : ℂ) - if hχ.IsUnramifiedAt v then hχ.localValue v else 0)) *
    (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
      if hχ.IsUnramifiedAt v then hχ.localValue v else 0))

/-- Singleton smoothing specialization `L_{S,{q}}(χ, 0)` aligning with `smoothedHeckeLZero`. -/
abbrev smoothedLValue [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (q : HeightOneSpectrum (𝓞 F)) (χ : (H ≃ₐ[F] H) →* ℂˣ) : ℂ :=
  smoothedHeckeLZero F H S q χ

@[simp]
theorem smoothedLValueT_singleton [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (q : HeightOneSpectrum (𝓞 F)) (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    smoothedLValueT F H S {q} χ = smoothedLValue F H S q χ := by
  simp [smoothedLValueT, smoothedLValue, smoothedHeckeLZero]

/-- `IsStickelbergerSharp F H S q Θ_sharp` asserts the `Lib.Unformalized` interpolation identity
for `Θ_{S,{q}}^# ∈ ℤ[Gal(H/F)]`. -/
def IsStickelbergerSharp [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (q : HeightOneSpectrum (𝓞 F)) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) : Prop :=
  ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
    IsSmoothedLValueAtZero F H S q χ (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ))

/-- Finite-`T` Stickelberger interpolation predicate for `Θ_{S,T}^# ∈ ℤ[Gal(H/F)]`:
`∑_σ Θ_sharp(σ) χ(σ) = L_{S,T}(χ, 0)` (`bs-refs/dk.txt` L134). -/
def IsStickelbergerSharpT [IsAbelianGalois F H] (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) : Prop :=
  ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
    (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedLValueT F H S T χ

/-! ### Finite-`T` smoothing modulus, `Cl^T(H)^∨`, and `S`-depleted `Cl_S^T(H)` -/

/-- Height-one primes of `𝓞 H` lying over some prime in `S`. -/
def primesOverFinset (S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 H)) :=
  {w | ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal}

/-- The ideal `∏_{v ∈ T} v 𝓞_H` of `𝓞 H` extended from a finite set `T` of finite primes of `F`. -/
def rayIdealT (T : Finset (HeightOneSpectrum (𝓞 F))) : Ideal (𝓞 H) :=
  ∏ v ∈ T, rayIdeal F H v

/-- The finite-set smoothing modulus `𝔪_T = (∏_{v ∈ T} v 𝓞_H, ∅)` of `H`. When every `v ∈ T` is
unramified in `H / F` and `H` is CM, `RayClassGroup (smoothingModulusT F H T)` is canonically
Dasgupta–Kakde's `Cl^T(H)` (`bs-refs/dk.txt` L155–160). -/
def smoothingModulusT (T : Finset (HeightOneSpectrum (𝓞 F))) : Modulus H where
  finitePart := rayIdealT F H T
  finitePart_ne_bot := Finset.prod_ne_zero_iff.mpr fun v _ ↦ Ideal.map_ne_bot_of_ne_bot v.ne_bot
  infinitePart := ∅

@[simp]
theorem smoothingModulusT_singleton (q : HeightOneSpectrum (𝓞 F)) :
    smoothingModulusT F H {q} = smoothingModulus F H q := by
  ext <;> simp [smoothingModulusT, smoothingModulus, rayIdealT]

lemma map_ringOfIntegers_smoothingModulusT {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
      (smoothingModulusT F H T).finitePart = (smoothingModulusT F H T).finitePart := by
  classical
  change Ideal.map _ (∏ v ∈ T, rayIdeal F H v) = ∏ v ∈ T, rayIdeal F H v
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Ideal.map_mul, ih]
    congr 1; rw [rayIdeal, Ideal.map_map]; congr 1
    exact RingHom.ext fun x ↦ Subtype.ext (σ.commutes (x : F))

/-- Covariant action of `σ : Gal(H/F)` on integral ideals prime to `smoothingModulusT F H T`. -/
def mapIntegralIdealsPrimeToT {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    integralIdealsPrimeTo (smoothingModulusT F H T) →*
      integralIdealsPrimeTo (smoothingModulusT F H T) where
  toFun I :=
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    ⟨Ideal.map eO.toRingHom I.1, by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      obtain ⟨hI_ne, hI_sup⟩ :=
        Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
      refine ⟨mt (Ideal.map_eq_bot_iff_of_injective eO.injective).mp hI_ne, ?_⟩
      rw [← map_ringOfIntegers_smoothingModulusT T σ, ← Ideal.map_sup, hI_sup, Ideal.map_top]⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

/-- Covariant action of `σ : Gal(H/F)` on `RayClassGroup (smoothingModulusT F H T)`. -/
def rayClassAutT {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    RayClassGroup (smoothingModulusT F H T) →* RayClassGroup (smoothingModulusT F H T) :=
  let 𝔪 := smoothingModulusT F H T
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  idealClassLift ((idealClass 𝔪).comp (mapIntegralIdealsPrimeToT T σ)) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨eO α, ?_, fun w hw ↦ by simp [𝔪, smoothingModulusT] at hw, ?_⟩
    · rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T σ]
      exact Ideal.mem_map_of_mem eO.toRingHom hα1
    · change Ideal.map eO.toRingHom (J : Ideal (𝓞 H)) = Ideal.span {eO α}
      rw [hspan, Ideal.map_span, Set.image_singleton]; rfl

@[simp]
theorem rayClassAutT_idealClass {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (I : integralIdealsPrimeTo (smoothingModulusT F H T)) :
    rayClassAutT T σ (idealClass (smoothingModulusT F H T) I) =
      idealClass (smoothingModulusT F H T) (mapIntegralIdealsPrimeToT T σ I) :=
  idealClassLift_idealClass _ _ I

theorem rayClassAutT_one {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    rayClassAutT T (1 : H ≃ₐ[F] H) = MonoidHom.id _ :=
  RayClassGroup.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, rayClassAutT_idealClass]
    congr 1; apply Subtype.ext
    change Ideal.map (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom J.1 = J.1
    rw [show (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
        RingHom.id (𝓞 H) from RingHom.ext fun _ ↦ Subtype.ext rfl, Ideal.map_id]

theorem rayClassAutT_mul {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (T : Finset (HeightOneSpectrum (𝓞 F))) (σ τ : H ≃ₐ[F] H) :
    rayClassAutT T (σ * τ) = (rayClassAutT T σ).comp (rayClassAutT T τ) :=
  RayClassGroup.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, rayClassAutT_idealClass]
    congr 1; apply Subtype.ext
    change Ideal.map _ J.1 = Ideal.map _ (Ideal.map _ J.1)
    rw [Ideal.map_map]; congr 1

/-- Contragredient `Gal(H/F)`-representation on `Cl^T(H)^∨ = Hom(Cl^T(H), ℚ/ℤ)`. -/
def tauCetiRayDualRepT (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Representation ℤ (H ≃ₐ[F] H)
      (Additive (RayClassGroup (smoothingModulusT F H T)) →+ AddCircle (1 : ℚ)) where
  toFun σ :=
    (AddMonoidHom.mk'
      (fun f : Additive (RayClassGroup (smoothingModulusT F H T)) →+ AddCircle (1 : ℚ) ↦
        f.comp (rayClassAutT T σ⁻¹).toAdditive)
      (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassAutT T (1 : H ≃ₐ[F] H)⁻¹ (Additive.toMul x))) = f x
    rw [inv_one, rayClassAutT_one, MonoidHom.id_apply]; rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassAutT T (σ * τ)⁻¹ (Additive.toMul x))) =
      f (Additive.ofMul (rayClassAutT T τ⁻¹ (rayClassAutT T σ⁻¹ (Additive.toMul x))))
    rw [mul_inv_rev, rayClassAutT_mul, MonoidHom.comp_apply]

/-- The contragredient Pontryagin dual `Cl^T(H)^∨` as a `ℤ[Gal(H/F)]`-module. -/
abbrev tauCetiRayDualModuleT (T : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  (tauCetiRayDualRepT F H T).asModule

instance instFiniteTauCetiRayDualModuleT (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Finite (tauCetiRayDualModuleT F H T) :=
  inferInstanceAs
    (Finite (Additive (RayClassGroup (smoothingModulusT F H T)) →+ AddCircle (1 : ℚ)))

/-- Subgroup of `Cl^T(H)` generated by classes of primes of `H` above `S` coprime to `𝔪_T`. -/
def rayClassSubgroupS (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (RayClassGroup (smoothingModulusT F H T)) :=
  Subgroup.closure
    {c | ∃ (w : HeightOneSpectrum (𝓞 H))
      (hw : w.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H T)),
      w ∈ primesOverFinset F H S ∧ c = idealClass (smoothingModulusT F H T) ⟨w.asIdeal, hw⟩}

/-- The `S`-depleted `T`-smoothed ray class group `Cl_S^T(H)` (`bs-refs/dk.txt` L163–165). -/
abbrev RayClassGroupS (S T : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  RayClassGroup (smoothingModulusT F H T) ⧸ rayClassSubgroupS F H S T

lemma actPlace_mem_primesOverFinset {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (σ : H ≃ₐ[F] H)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w ∈ primesOverFinset F H S) :
    actPlace σ w ∈ primesOverFinset F H S := by
  obtain ⟨v, hvS, hlo⟩ := hw
  refine ⟨v, hvS, ⟨Ideal.ext fun x ↦ ?_⟩⟩
  rw [Ideal.mem_comap, asIdeal_actPlace]
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hx : algebraMap (𝓞 F) (𝓞 H) x = eO (algebraMap (𝓞 F) (𝓞 H) x) :=
    (Subtype.ext (σ.commutes (x : F))).symm
  rw [hx, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
  refine ⟨fun hx' ↦ ⟨algebraMap (𝓞 F) (𝓞 H) x, by rw [hlo.over] at hx'; exact hx', rfl⟩,
    fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  rw [hlo.over]; change algebraMap (𝓞 F) (𝓞 H) x ∈ w.asIdeal; exact eO.injective hyx ▸ hy

lemma map_rayClassSubgroupS_le {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) :
    (rayClassSubgroupS F H S T).map (rayClassAutT T σ) ≤ rayClassSubgroupS F H S T := by
  rw [rayClassSubgroupS, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨w, hw, hwS, rfl⟩, rfl⟩
  rw [rayClassAutT_idealClass]
  refine Subgroup.subset_closure ⟨actPlace σ w, ?_, actPlace_mem_primesOverFinset σ hwS, ?_⟩
  · rw [asIdeal_actPlace]; exact (mapIntegralIdealsPrimeToT T σ ⟨w.asIdeal, hw⟩).2
  · congr 1; exact Subtype.ext (asIdeal_actPlace σ w).symm

/-- Covariant Galois action of `σ : Gal(H/F)` on `RayClassGroupS F H S T`. -/
def rayClassAutS (S T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    RayClassGroupS F H S T →* RayClassGroupS F H S T :=
  QuotientGroup.map (rayClassSubgroupS F H S T) (rayClassSubgroupS F H S T)
    (rayClassAutT T σ) (Subgroup.map_le_iff_le_comap.mp (map_rayClassSubgroupS_le S T σ))

/-- Covariant `Gal(H/F)`-representation on `Additive (RayClassGroupS F H S T)`. -/
def rayClassSRep (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Representation ℤ (H ≃ₐ[F] H) (Additive (RayClassGroupS F H S T)) where
  toFun σ := (rayClassAutS F H S T σ).toAdditive.toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun x ↦ Additive.toMul.injective ?_
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    change QuotientGroup.mk (rayClassAutT T (1 : H ≃ₐ[F] H) c) = QuotientGroup.mk c
    rw [rayClassAutT_one, MonoidHom.id_apply]
  map_mul' σ τ := by
    refine LinearMap.ext fun x ↦ Additive.toMul.injective ?_
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    change QuotientGroup.mk (rayClassAutT T (σ * τ) c) =
      QuotientGroup.mk (rayClassAutT T σ (rayClassAutT T τ c))
    rw [rayClassAutT_mul, MonoidHom.comp_apply]

/-- The `S`-depleted `T`-smoothed ray class group `Cl_S^T(H)` as a `ℤ[Gal(H/F)]`-module. -/
abbrev rayClassSModule (S T : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  (rayClassSRep F H S T).asModule

/-! ### Place lattices `Y_{H,Σ}` and degree-zero place modules `X_{H,Σ}` -/

/-- Infinite places of `H` lying above a finite set `S_inf` of infinite places of `F`. -/
def infPlacesAbove (S_inf : Finset (InfinitePlace F)) : Set (InfinitePlace H) :=
  {w | w.comap (algebraMap F H) ∈ S_inf}

instance instMulActionInfPlacesAbove (S_inf : Finset (InfinitePlace F)) :
    MulAction (H ≃ₐ[F] H) (infPlacesAbove F H S_inf) where
  smul σ w := ⟨σ • w.1, by
    change (σ • w.1).comap (algebraMap F H) ∈ S_inf
    have hcomp : (σ • w.1).comap (algebraMap F H) = w.1.comap (algebraMap F H) := by
      ext x
      change (σ • w.1) (algebraMap F H x) = w.1 (algebraMap F H x)
      rw [InfinitePlace.smul_apply, AlgEquiv.commutes]
    rw [hcomp]; exact w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul σ τ w := Subtype.ext (mul_smul σ τ w.1)

/-- Places of `H` above `Σ = S_inf ∪ S` (for DK `Σ ⊃ S_∞`, take `S_inf = Finset.univ`). -/
abbrev PlacesAbove (S_inf : Finset (InfinitePlace F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  ↥(infPlacesAbove F H S_inf) ⊕
    ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))

/-- The `ℤ[Gal(H/F)]`-module `Y_{H,Σ} = ℤ[Σ_H]` of divisors supported on places above `Σ`. -/
abbrev placeLatticeModule (S_inf : Finset (InfinitePlace F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H S_inf S)).asModule

/-- The `ℤ[Gal(H/F)]`-module `X_{H,Σ} = ker(ℤ[Σ_H] → ℤ)` of degree-zero divisors on places above
`Σ = S_inf ∪ S` (DK §6 (P1), DKSW §1.2/§2.1). -/
abbrev degreeZeroPlacesModule (S_inf : Finset (InfinitePlace F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
    (PlacesAbove F H S_inf S)).toRepresentation.asModule

end FieldExt

end Lib.BrumerStark
