module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertGalois.Interface.RationalBaseChange
import Lib.HilbertGalois.Rational.LiftChar
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Transport of `RationalOrdinaryGaloisRepProp` along `ℚ ≃ₐ[ℚ] F` when `[F : ℚ] = 1`

Reduces `RationalOrdinaryGaloisRepProp` for an arbitrary degree-1 number field `F` to its
`F = ℚ` specialization (`RatOrdinaryGaloisRepProp`) via `ratEquivOfFinrankOne : ℚ ≃ₐ[ℚ] F`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Rational

/-- The `F = ℚ` specialization of `RationalOrdinaryGaloisRepProp`. -/
def RatOrdinaryGaloisRepProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ →
    ∀ (k : ℕ), Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 ℚ))⁰),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn ℚ),
    f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
    ∀ (a α : HeightOneSpectrum (𝓞 ℚ) → O'),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → IsUnit (α v)) →
    ∃ ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 ℚ) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/ℚ) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 ℚ) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/ℚ), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 ℚ) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/ℚ), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
              charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) ∧
      (∀ c : Gal(New.Ω/ℚ), New.IsComplexConj c → (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∃ M : GL (Fin 2) (FractionRing O'), IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α v) M)

/-- The canonical `ℚ`-algebra isomorphism `ℚ ≃ₐ[ℚ] F` when `Module.finrank ℚ F = 1`. -/
def ratEquivOfFinrankOne {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) :
    ℚ ≃ₐ[ℚ] F :=
  AlgEquiv.ofBijective (Algebra.ofId ℚ F)
    ⟨(Algebra.ofId ℚ F).injective, by
      have htop : LinearMap.range (Algebra.ofId ℚ F).toLinearMap = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          rw [LinearMap.finrank_range_of_inj (Algebra.ofId ℚ F).injective, Module.finrank_self, hF]
      intro y; exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)⟩

/-- Induced isomorphism `Gal(New.Ω/F) ≃* Gal(New.Ω/ℚ)` when `Module.finrank ℚ F = 1`. -/
def galEquivOfFinrankOne {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (hF : Module.finrank ℚ F = 1) : Gal(New.Ω/F) ≃* Gal(New.Ω/ℚ) where
  toFun σ := σ.restrictScalars ℚ
  invFun τ :=
    { τ.toRingEquiv with
      commutes' := fun x ↦ by
        obtain ⟨q, rfl⟩ := (ratEquivOfFinrankOne hF).surjective x
        change τ (algebraMap F New.Ω (algebraMap ℚ F q)) = algebraMap F New.Ω (algebraMap ℚ F q)
        rw [← IsScalarTower.algebraMap_apply ℚ F New.Ω q]; exact τ.commutes q }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl

/-- Induced isomorphism `𝓞 ℚ ≃+* 𝓞 F` when `Module.finrank ℚ F = 1`. -/
def intEquivOfFinrankOne {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) :
    𝓞 ℚ ≃+* 𝓞 F :=
  NumberField.RingOfIntegers.mapRingEquiv (ratEquivOfFinrankOne hF).toRingEquiv

/-- Induced equivalence `HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 ℚ)`. -/
def placeEquivOfFinrankOne {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) :
    HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 ℚ) where
  toFun v := New.FinPlace.comap (ratEquivOfFinrankOne hF).toRingHom v
  invFun v := New.FinPlace.comap (ratEquivOfFinrankOne hF).symm.toRingHom v
  left_inv v := HeightOneSpectrum.ext <| Ideal.ext fun x ↦ by
    change (intEquivOfFinrankOne hF) ((intEquivOfFinrankOne hF).symm x) ∈ v.asIdeal ↔ x ∈ v.asIdeal; simp
  right_inv v := HeightOneSpectrum.ext <| Ideal.ext fun x ↦ by
    change (intEquivOfFinrankOne hF).symm ((intEquivOfFinrankOne hF) x) ∈ v.asIdeal ↔ x ∈ v.asIdeal; simp

section Helpers
open TauCeti.GlobalNumberFields IsDedekindDomain FiniteAdeleRing

private def eInf {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) : InfinitePlace F ≃ InfinitePlace ℚ :=
  have aux : ∀ {A B : Type} [Field A] [Field B] (g : A ≃+* B) (w : InfinitePlace B),
      InfinitePlace.mk ((InfinitePlace.mk (w.embedding.comp g.toRingHom)).embedding.comp g.symm.toRingHom) = w := fun g w ↦
    InfinitePlace.ext _ _ fun x ↦ by simp only [InfinitePlace.apply, RingHom.comp_apply]; rw [InfinitePlace.norm_embedding_eq, InfinitePlace.apply, RingHom.comp_apply, InfinitePlace.norm_embedding_eq]; simp
  { toFun := fun w ↦ InfinitePlace.mk (w.embedding.comp (ratEquivOfFinrankOne hF).toRingHom), invFun := fun w ↦ InfinitePlace.mk (w.embedding.comp (ratEquivOfFinrankOne hF).symm.toRingHom)
    left_inv := aux (ratEquivOfFinrankOne hF).toRingEquiv, right_inv := aux (ratEquivOfFinrankOne hF).symm.toRingEquiv }

private def eHalf {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (z : HilbertHalfSpace ℚ) : HilbertHalfSpace F := fun w ↦ z (eInf hF w)

private def eAdele {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) : New.𝔸f ℚ ≃+* New.𝔸f F :=
  { toFun := New.adeleMap (ratEquivOfFinrankOne hF).toRingHom, invFun := New.adeleMap (ratEquivOfFinrankOne hF).symm.toRingHom
    left_inv := New.adeleMap_ringEquiv_symm_apply_apply (ratEquivOfFinrankOne hF).toRingEquiv
    right_inv := New.adeleMap_ringEquiv_symm_apply_apply (ratEquivOfFinrankOne hF).symm.toRingEquiv, map_mul' := map_mul _, map_add' := map_add _ }

private def eGL2A {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) : GL (Fin 2) (New.𝔸f ℚ) ≃* GL (Fin 2) (New.𝔸f F) :=
  { toFun := Matrix.GeneralLinearGroup.map (eAdele hF).toRingHom, invFun := Matrix.GeneralLinearGroup.map (eAdele hF).symm.toRingHom
    left_inv := fun g ↦ by ext i j; simp [Matrix.GeneralLinearGroup.map_apply], right_inv := fun g ↦ by ext i j; simp [Matrix.GeneralLinearGroup.map_apply]
    map_mul' := map_mul _ }

private def comapLevel {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 ℚ))⁰ :=
  ⟨Ideal.comap (intEquivOfFinrankOne hF).toRingHom 𝔫.1, by
    rw [mem_nonZeroDivisors_iff_ne_zero]; intro h; obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
    have hy' : (intEquivOfFinrankOne hF).symm y ∈ Ideal.comap (intEquivOfFinrankOne hF).toRingHom 𝔫.1 := by rw [Ideal.mem_comap]; simpa using hy
    rw [h, Ideal.zero_eq_bot, Ideal.mem_bot] at hy'; exact hy0 ((intEquivOfFinrankOne hF).symm.injective (by simpa using hy'))⟩

private lemma dvd_comapLevel_iff {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ 𝔫.1 ↔ (placeEquivOfFinrankOne hF v).asIdeal ∣ (comapLevel hF 𝔫).1 := by
  simp only [Ideal.dvd_iff_le]; refine ⟨fun h x hx ↦ h (Ideal.mem_comap.mp hx), fun h y hy ↦ ?_⟩
  have h' := h (show (intEquivOfFinrankOne hF).symm y ∈ (comapLevel hF 𝔫).1 from by rw [comapLevel, Ideal.mem_comap]; simpa using hy)
  change intEquivOfFinrankOne hF ((intEquivOfFinrankOne hF).symm y) ∈ v.asIdeal at h'; simpa using h'

private lemma map_placeEquiv_symm {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (w : HeightOneSpectrum (𝓞 F)) :
    Ideal.map (algebraMap (𝓞 ℚ) (𝓞 F)) (placeEquivOfFinrankOne hF w).asIdeal = w.asIdeal := by
  let eO := intEquivOfFinrankOne hF
  rw [show algebraMap (𝓞 ℚ) (𝓞 F) = eO.toRingHom from RingHom.ext fun x ↦ Subtype.ext rfl]; ext x
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eO.symm x, by change eO (eO.symm x) ∈ w.asIdeal; simpa using hx, by simp⟩⟩

private lemma absNorm_placeEquiv {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (v : HeightOneSpectrum (𝓞 F)) :
    Ideal.absNorm (placeEquivOfFinrankOne hF v).asIdeal = Ideal.absNorm v.asIdeal := by
  have habs : ∀ {K : Type} [Field K] [NumberField K] (A : Ideal (𝓞 K)), A ≠ ⊥ → Ideal.absNorm A = Nat.card (𝓞 K ⧸ A) := fun A hA ↦ by rw [← Submodule.cardQuot_apply]; simp [Ideal.absNorm, hA]
  rw [habs _ (placeEquivOfFinrankOne hF v).ne_bot, habs _ v.ne_bot]; exact Nat.card_congr (Ideal.quotientEquiv _ v.asIdeal (intEquivOfFinrankOne hF) (map_placeEquiv_symm hF v).symm).toEquiv

private lemma eGL2A_mem_K1_iff {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰) (u : GL (Fin 2) (New.𝔸f ℚ)) :
    eGL2A hF u ∈ K1 𝔫 ↔ u ∈ K1 (comapLevel hF 𝔫) := by
  rw [K1, K1, mem_level1_iff, mem_level1_iff]
  have hint : ∀ x : New.𝔸f ℚ, eAdele hF x ∈ integralAdeles (𝓞 F) F ↔ x ∈ integralAdeles (𝓞 ℚ) ℚ := fun _ ↦ New.adeleMap_mem_Ô (ratEquivOfFinrankOne hF).toRingHom
  let eInt : integralAdeles (𝓞 ℚ) ℚ ≃+* integralAdeles (𝓞 F) F :=
    { toFun := fun x ↦ ⟨eAdele hF x.1, (hint x.1).mpr x.2⟩, invFun := fun y ↦ ⟨(eAdele hF).symm y.1, (hint _).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext ((eAdele hF).symm_apply_apply x.1), right_inv := fun y ↦ Subtype.ext ((eAdele hF).apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1), map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  have hcomp_eq : Ideal.map eInt.toRingHom (completedIdeal ℚ (comapLevel hF 𝔫).1) = completedIdeal F 𝔫.1 := by
    rw [completedIdeal_def, completedIdeal_def, Ideal.map_map, ← Ideal.map_comap_of_surjective (intEquivOfFinrankOne hF).toRingHom (intEquivOfFinrankOne hF).surjective 𝔫.1, Ideal.map_map]
    congr 1; exact RingHom.ext fun r ↦ Subtype.ext <| by change eAdele hF (algebraMap (𝓞 ℚ) (New.𝔸f ℚ) r) = algebraMap (𝓞 F) (New.𝔸f F) (intEquivOfFinrankOne hF r); rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ, IsScalarTower.algebraMap_apply (𝓞 F) F]; exact New.adeleMap_algebraMap _ _
  have hcomp : ∀ x : integralAdeles (𝓞 ℚ) ℚ, eInt x ∈ completedIdeal F 𝔫.1 ↔ x ∈ completedIdeal ℚ (comapLevel hF 𝔫).1 := fun x ↦ by
    rw [← hcomp_eq, Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective]; exact ⟨fun ⟨y, hy, hyx⟩ ↦ eInt.injective hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
  have hinv_e : ∀ i j, (↑(eGL2A hF u)⁻¹ : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) i j = eAdele hF ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) (New.𝔸f ℚ)) i j) := fun i j ↦ by rw [← map_inv (eGL2A hF)]; rfl
  refine ⟨fun ⟨hg, hginv, hc, hd⟩ ↦ ?_, fun ⟨hg, hginv, hc, hd⟩ ↦ ?_⟩
  · have hg0 := fun i j ↦ (hint _).mp (hg i j)
    refine ⟨hg0, fun i j ↦ (hint _).mp (hinv_e i j ▸ hginv i j), (hcomp ⟨_, hg0 1 0⟩).mp hc, (hcomp ⟨_, sub_mem (hg0 1 1) (one_mem _)⟩).mp ?_⟩
    convert hd using 1; ext; simp [eInt, eGL2A, Matrix.GeneralLinearGroup.map_apply]
  · refine ⟨fun i j ↦ (hint _).mpr (hg i j), fun i j ↦ hinv_e i j ▸ (hint _).mpr (hginv i j), (hcomp ⟨_, hg 1 0⟩).mpr hc, ?_⟩
    convert (hcomp ⟨_, sub_mem (hg 1 1) (one_mem _)⟩).mpr hd using 1; ext; simp [eInt, eGL2A, Matrix.GeneralLinearGroup.map_apply]

private def eFrac {F : Type} [Field F] [NumberField F] : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ →* (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.map (FractionalIdeal.extendedHom F (𝓞 F)).toMonoidHom

private lemma eFrac_count {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) (w : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F w (eFrac (F := F) I : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.count ℚ (placeEquivOfFinrankOne hF w) (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
  let pE := placeEquivOfFinrankOne hF
  have he_p : ∀ u : HeightOneSpectrum (𝓞 ℚ), FractionalIdeal.extendedHom F (𝓞 F) (u.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = ((pE.symm u).asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
    fun u ↦ by rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]; congr 1; simpa [pE] using map_placeEquiv_symm hF (pE.symm u)
  have heI : (eFrac (F := F) I : FractionalIdeal (𝓞 F)⁰ F) = ∏ᶠ v : HeightOneSpectrum (𝓞 F), (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ FractionalIdeal.count ℚ (pE v) (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    change (FractionalIdeal.extendedHom F (𝓞 F)).toMonoidHom (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = _; conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' ℚ (Units.ne_zero I)]
    rw [MonoidHom.map_finprod _ ((FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)).subset fun u hu h0 ↦ hu (by dsimp only at h0 ⊢; rw [h0, zpow_zero]))]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_zpow₀, he_p]
    rw [← finprod_comp_equiv pE.symm (f := fun v : HeightOneSpectrum (𝓞 F) ↦ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ FractionalIdeal.count ℚ (pE v) (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ))]; simp only [Equiv.apply_symm_apply]
  rw [heI, FractionalIdeal.count_finprod F w _ (Filter.eventually_cofinite.mpr ((FractionalIdeal.finite_factors _).preimage pE.injective.injOn))]

private lemma toFractionalIdeal_eAdele {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (t : (New.𝔸f ℚ)ˣ) :
    toFractionalIdeal (Units.map (eAdele hF).toMonoidHom t) = eFrac (toFractionalIdeal t) := by
  apply Units.ext; rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (Units.ne_zero (toFractionalIdeal _)), ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (Units.ne_zero (eFrac _))]
  refine finprod_congr fun w ↦ congrArg ((w.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ ·) ?_
  rw [count_coe_toFractionalIdeal, adicOrd_def, eFrac_count hF, count_coe_toFractionalIdeal, adicOrd_def]
  change -WithZero.log (Valued.v (New.adeleMap (ratEquivOfFinrankOne hF).toRingHom (t : New.𝔸f ℚ) w)) = _
  rw [New.adeleMap_apply (ratEquivOfFinrankOne hF).toRingHom rfl, New.v_locMap_eq_of_surjective (ratEquivOfFinrankOne hF).toRingHom rfl (ratEquivOfFinrankOne hF).surjective]; rfl

private lemma eFrac_mem_idealsPrimeTo {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    (I : idealsPrimeTo (narrowRayModulus (comapLevel hF 𝔫))) : eFrac (F := F) I.1 ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro w hw; rw [eFrac_count hF]
  exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp I.2 _ ((Modulus.mem_support_iff (narrowRayModulus (comapLevel hF 𝔫)) _).mpr ((dvd_comapLevel_iff hF 𝔫 w).mp ((Modulus.mem_support_iff (narrowRayModulus 𝔫) w).mp hw)))

private def eRay {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰) : NarrowRayClassGroup (comapLevel hF 𝔫) →* NarrowRayClassGroup 𝔫 :=
  let 𝔪₀ := narrowRayModulus (comapLevel hF 𝔫); let 𝔪 := narrowRayModulus 𝔫; let pE := placeEquivOfFinrankOne hF; let eO := intEquivOfFinrankOne hF
  let φ : idealsPrimeTo 𝔪₀ →* NarrowRayClassGroup 𝔫 :=
    { toFun := fun I ↦ rayClassMk 𝔪 ⟨eFrac I.1, eFrac_mem_idealsPrimeTo hF 𝔫 I⟩
      map_one' := by rw [← map_one (rayClassMk 𝔪)]; congr 1; exact Subtype.ext (map_one _)
      map_mul' := fun I J ↦ by rw [← map_mul (rayClassMk 𝔪)]; congr 1; exact Subtype.ext (map_mul _ _ _) }
  rayClassLift φ fun I hI ↦ by
    obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hI; rw [MonoidHom.mem_ker]; change rayClassMk 𝔪 _ = 1; rw [rayClassMk_eq_one_iff, mem_ray_iff]
    let x' : Fˣ := Units.map (ratEquivOfFinrankOne hF).toMonoidHom x; refine ⟨x', isCongrOne_iff.mpr ⟨fun w hw ↦ ?_, fun w _ ↦ ?_⟩, ?_⟩
    · have hp : New.FinPlace.comap (ratEquivOfFinrankOne hF).toRingHom w = pE w := rfl
      have hloc := New.locMap_algebraMap (ratEquivOfFinrankOne hF).toRingHom hp ((x : ℚ) - 1)
      have hv := New.v_locMap_eq_of_surjective (ratEquivOfFinrankOne hF).toRingHom hp (ratEquivOfFinrankOne hF).surjective
        (@algebraMap ℚ _ _ _ (instAlgebraAdicCompletion (𝓞 ℚ) ℚ (pE w)) ((x : ℚ) - 1))
      have hval : w.valuation F ((x' : F) - 1) = (pE w).valuation ℚ ((x : ℚ) - 1) := by
        rw [← adicCompletion.valued_coe, ← adicCompletion.valued_coe, show (x' : F) - 1 = (ratEquivOfFinrankOne hF).toRingHom ((x : ℚ) - 1) by simp [x']]
        exact (congrArg Valued.v hloc).symm.trans hv
      have hdvd_pow : ∀ n : ℕ, w.asIdeal ^ n ∣ 𝔫.1 ↔ (pE w).asIdeal ^ n ∣ (comapLevel hF 𝔫).1 := fun n ↦ by
        simp only [Ideal.dvd_iff_le]
        have hc : ∀ J : Ideal (𝓞 F), Ideal.comap eO.toRingHom J = Ideal.map eO.symm.toRingHom J := fun J ↦ by
          ext z; rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eO.symm.toRingHom eO.symm.surjective]; exact ⟨fun h ↦ ⟨eO z, h, by simp⟩, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (by simpa using hy)⟩
        rw [← show Ideal.comap eO.toRingHom (w.asIdeal ^ n) = (pE w).asIdeal ^ n by rw [hc, Ideal.map_pow, ← hc]; rfl]
        exact ⟨fun h a ha ↦ h (Ideal.mem_comap.mp ha), fun h b hb ↦ by simpa using Ideal.mem_comap.mp (h (show eO.symm b ∈ Ideal.comap eO.toRingHom 𝔫.1 from by rw [Ideal.mem_comap]; simpa using hb))⟩
      have hexp : 𝔪.exponent w = 𝔪₀.exponent (pE w) := Nat.le_antisymm
        ((Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪₀ (pE w)).mp ((hdvd_pow _).mp (Modulus.pow_exponent_dvd_finitePart 𝔪 w)))
        ((Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪 w).mp ((hdvd_pow _).mpr (Modulus.pow_exponent_dvd_finitePart 𝔪₀ (pE w))))
      rw [hval, hexp]; exact (isCongrOne_iff.mp hx).1 (pE w) ((dvd_comapLevel_iff hF 𝔫 w).mp hw)
    · let w₀ : InfinitePlace ℚ := Classical.arbitrary (InfinitePlace ℚ)
      have h1 : (InfinitePlace.embedding_of_isReal w.property).comp (algebraMap ℚ F) = algebraMap ℚ ℝ := Subsingleton.elim _ _
      have h2 : InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀) = algebraMap ℚ ℝ := Subsingleton.elim _ _
      change 0 < (InfinitePlace.embedding_of_isReal w.property) (algebraMap ℚ F (x : ℚ)); rw [← RingHom.comp_apply, h1, ← h2]
      exact (isCongrOne_iff.mp hx).2 ⟨w₀, IsTotallyReal.isReal w₀⟩ (mem_narrowModulus_infinitePart _)
    · apply Units.ext; change (toPrincipalIdeal (𝓞 F) F x' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.extendedHom F (𝓞 F) (I.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
      rw [← hxI, coe_toPrincipalIdeal, coe_toPrincipalIdeal]
      let f' : ℚ →+* F := IsLocalization.map F (algebraMap (𝓞 ℚ) (𝓞 F)) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
      rw [← show IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 F)) (x : ℚ) = (x' : F) from DFunLike.congr_fun (Subsingleton.elim f' (algebraMap ℚ F)) (x : ℚ)]
      exact (FractionalIdeal.extendedHom_spanSingleton F (𝓞 F) (x : ℚ)).symm

private lemma eRay_mk {F : Type} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    (I : idealsPrimeTo (narrowRayModulus (comapLevel hF 𝔫))) :
    eRay hF 𝔫 (rayClassMk (narrowRayModulus (comapLevel hF 𝔫)) I) = rayClassMk (narrowRayModulus 𝔫) ⟨eFrac I.1, eFrac_mem_idealsPrimeTo hF 𝔫 I⟩ := by
  dsimp only [eRay]; exact rayClassLift_rayClassMk _ _ _

private lemma continuous_galEquiv {F : Type} [Field F] [NumberField F] [Algebra F New.Ω] (hF : Module.finrank ℚ F = 1) : Continuous (galEquivOfFinrankOne hF) := by
  refine continuous_of_continuousAt_one _ fun s hs ↦ ?_; change (galEquivOfFinrankOne hF) ⁻¹' s ∈ nhds (1 : Gal(New.Ω/F))
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs; rw [krullTopology_mem_nhds_one_iff]; obtain ⟨E, _, hEs⟩ := hs
  let B := Module.finBasis ℚ E; let S : Set New.Ω := Set.range fun i ↦ (B i : New.Ω); have : Finite S := (Set.finite_range _).to_subtype
  refine ⟨IntermediateField.adjoin F S, IntermediateField.finiteDimensional_adjoin fun x _ ↦ (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top, fun g hg ↦ hEs ?_⟩
  change galEquivOfFinrankOne hF g ∈ E.fixingSubgroup; rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
  have h_eq : (x : New.Ω) = ∑ i, (B.repr ⟨x, hx⟩ i : ℚ) • (B i : New.Ω) := by
    conv_lhs => change E.val ⟨x, hx⟩; rw [← B.sum_repr ⟨x, hx⟩, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Algebra.smul_def, map_mul, AlgHom.commutes]; rfl
  change g x = x; rw [h_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgi : g (B i : New.Ω) = B i := hg ⟨B i, IntermediateField.subset_adjoin F S ⟨i, rfl⟩⟩
  rw [Algebra.smul_def, map_mul, show (algebraMap ℚ New.Ω) (B.repr ⟨x, hx⟩ i) = algebraMap F New.Ω (algebraMap ℚ F (B.repr ⟨x, hx⟩ i)) from IsScalarTower.algebraMap_apply ℚ F New.Ω _, g.commutes, hgi, ← Algebra.smul_def]

private lemma heckeT_transport {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (hF : Module.finrank ℚ F = 1)
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) (v : HeightOneSpectrum (𝓞 ℚ)) :
    heckeT (k : ℤ) (comapLevel hF 𝔫) (primeIdeal0 v) (fun z g ↦ f (eHalf hF z) (eGL2A hF g)) =
      fun z g ↦ heckeT (k : ℤ) 𝔫 (primeIdeal0 ((placeEquivOfFinrankOne hF).symm v)) f (eHalf hF z) (eGL2A hF g) := by
  let pE := placeEquivOfFinrankOne hF; let 𝔫₀ := comapLevel hF 𝔫; let w := pE.symm v
  let g₀ := diagGL (idealIdele (FractionalIdeal.mk0 ℚ (primeIdeal0 v))) 1; let g₁ := diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 w))) 1
  have := finite_decompQuotient_K1 𝔫₀ g₀; have := finite_decompQuotient_K1 𝔫 (eGL2A hF g₀); have := finite_decompQuotient_K1 𝔫 g₁
  let : Fintype (DoubleCoset.DecompQuotient (K1 𝔫₀) (K1 𝔫₀) g₀) := Fintype.ofFinite _
  have hnorm : heckeNormFactor (k : ℤ) (primeIdeal0 v) = heckeNormFactor (k : ℤ) (primeIdeal0 w) :=
    by simp [heckeNormFactor, primeIdeal0, show Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal by simpa [w, pE] using absNorm_placeEquiv hF w]
  have hop : heckeOperator (eGL2A hF g₀) (K1 𝔫) f = ∑ u : DoubleCoset.DecompQuotient (K1 𝔫₀) (K1 𝔫₀) g₀, rightTranslate (eGL2A hF ((u.out : GL (Fin 2) (New.𝔸f ℚ)) * g₀)) f := by
    refine heckeOperator_eq_sum_of_leftCosets _ (fun u ↦ ?_) (fun x hx ↦ ?_) (fun u₁ u₂ h ↦ ?_) hf
    · exact DoubleCoset.mem_doubleCoset.mpr ⟨eGL2A hF u.out, (eGL2A_mem_K1_iff hF 𝔫 u.out).mpr u.out.2, 1, (K1 𝔫).one_mem, by rw [map_mul, mul_one]⟩
    · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx; let k₁' := (eGL2A hF).symm k₁; let k₂' := (eGL2A hF).symm k₂
      have hk₁' : k₁' ∈ K1 𝔫₀ := (eGL2A_mem_K1_iff hF 𝔫 k₁').mp (by simpa [k₁'] using hk₁)
      have hk₂' : k₂' ∈ K1 𝔫₀ := (eGL2A_mem_K1_iff hF 𝔫 k₂').mp (by simpa [k₂'] using hk₂)
      let u : DoubleCoset.DecompQuotient (K1 𝔫₀) (K1 𝔫₀) g₀ := QuotientGroup.mk (⟨k₁', hk₁'⟩ : K1 𝔫₀)
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul _ (⟨k₁', hk₁'⟩ : K1 𝔫₀)
      have hn' : g₀⁻¹ * (n : GL (Fin 2) (New.𝔸f ℚ)) * g₀ ∈ K1 𝔫₀ := DoubleCoset.conj_mem_of_stabilizer g₀ n
      have hout : (u.out : GL (Fin 2) (New.𝔸f ℚ)) = k₁' * n := by simpa [u, Subgroup.coe_mul] using congrArg Subtype.val hn
      refine ⟨u, QuotientGroup.eq.mpr ?_⟩
      have hcalc : (eGL2A hF ((u.out : GL (Fin 2) (New.𝔸f ℚ)) * g₀))⁻¹ * (k₁ * eGL2A hF g₀ * k₂) = eGL2A hF ((g₀⁻¹ * (n : GL (Fin 2) (New.𝔸f ℚ)) * g₀)⁻¹ * k₂') := by
        rw [hout, ← (eGL2A hF).apply_symm_apply k₁, ← (eGL2A hF).apply_symm_apply k₂]; simp only [← map_mul, ← map_inv]; congr 1; dsimp [k₁', k₂']; group
      rw [hcalc]; exact (eGL2A_mem_K1_iff hF 𝔫 _).mpr ((K1 𝔫₀).mul_mem ((K1 𝔫₀).inv_mem hn') hk₂')
    · exact DoubleCoset.mk_out_mul_injective (K1 𝔫₀) (K1 𝔫₀) g₀ (QuotientGroup.eq.mpr ((eGL2A_mem_K1_iff hF 𝔫 _).mp (by have hq := QuotientGroup.eq.mp h; rwa [← map_inv, ← map_mul] at hq)))
  have hdc : eGL2A hF g₀ ∈ DoubleCoset.doubleCoset g₁ (K1 𝔫 : Set _) (K1 𝔫) := by
    let t₀ := Units.map (eAdele hF).toMonoidHom (idealIdele (FractionalIdeal.mk0 ℚ (primeIdeal0 v))); let t₁ := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 w))
    have ht : toFractionalIdeal t₀ = toFractionalIdeal t₁ := by
      rw [toFractionalIdeal_eAdele hF, toFractionalIdeal_idealIdele, toFractionalIdeal_idealIdele]; apply Units.ext
      change FractionalIdeal.extendedHom F (𝓞 F) ((v.asIdeal : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = ((w.asIdeal : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
      rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]; congr 1; simpa [w, pE] using map_placeEquiv_symm hF w
    have hu : t₁⁻¹ * t₀ ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, ht, inv_mul_cancel]
    refine DoubleCoset.mem_doubleCoset.mpr ⟨1, (K1 𝔫).one_mem, diagGL (t₁⁻¹ * t₀) 1, diagGL_mem_K1_of_mem_integralUnits 𝔫 hu, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [eGL2A, g₀, g₁, t₀, t₁, diagGL]
  have hop2 := heckeOperator_eq_of_mem_doubleCoset hdc hf
  ext z g; simp only [heckeT, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hnorm]; congr 1
  rw [heckeOperator_apply, ← hop2, hop]; simp only [Finset.sum_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, map_mul]; rfl

private lemma cuspForms_transport {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (hF : Module.finrank ℚ F = 1)
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O' : Type} [CommRing O'] (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) :
    (fun z g ↦ f (eHalf hF z) (eGL2A hF g)) ∈ CuspFormsChar (k : ℤ) (comapLevel hF 𝔫) ((Units.map ι.toMonoidHom).comp (ψ.comp (eRay hF 𝔫))) := by
  let e := ratEquivOfFinrankOne hF; let pE := placeEquivOfFinrankOne hF; let 𝔫₀ := comapLevel hF 𝔫
  let f₀ : AdelicFn ℚ := fun z g ↦ f (eHalf hF z) (eGL2A hF g); let eGL2 : GL (Fin 2) ℚ →* GL (Fin 2) F := Matrix.GeneralLinearGroup.map e.toRingHom
  have haut : f₀ ∈ automorphicSubmodule (k : ℤ) := by
    rw [mem_automorphicSubmodule_iff]; intro γ hγ g; ext z
    have hγ' : eGL2 γ ∈ GL2Plus F := by rw [mem_GL2Plus_iff] at hγ ⊢; rw [show ((eGL2 γ).det : F) = e (γ.det : ℚ) by change (e.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℚ)).det = e (γ.det : ℚ); rw [← RingHom.map_det]; rfl]; exact hγ.map e.toRingHom
    have htoGL : ∀ w : InfinitePlace F, toGLReal (eInf hF w) γ = toGLReal w (eGL2 γ) := fun w ↦ by have hemb : realEmb (eInf hF w) = (realEmb w).comp e.toRingHom := Subsingleton.elim _ _; ext i j; simp [toGLReal, eGL2, hemb]
    have hsmul : eHalf hF (γ • z) = eGL2 γ • eHalf hF z := by ext w; change ((γ • z) (eInf hF w) : ℂ) = ((eGL2 γ • eHalf hF z) w : ℂ); simp [HilbertModularForms.smul_apply, eHalf, htoGL w]
    have hfactor : automorphyFactor (k : ℤ) γ z = automorphyFactor (k : ℤ) (eGL2 γ) (eHalf hF z) := by
      simp only [automorphyFactor, detNormFactor]; rw [show ((eGL2 γ).det : F) = algebraMap ℚ F (γ.det : ℚ) by change (e.toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℚ)).det = e (γ.det : ℚ); rw [← RingHom.map_det]; rfl, Algebra.norm_algebraMap, hF, pow_one, Algebra.norm_self]
      exact congrArg (_ * ·) (Fintype.prod_bijective (eInf hF) (eInf hF).bijective _ _ fun w ↦ by simp [htoGL w, eHalf]).symm
    have hdiag : eGL2A hF (diagEmb γ * g) = diagEmb (eGL2 γ) * eGL2A hF g := by rw [map_mul]; congr 1; ext i j; simp [eGL2A, eAdele, diagEmb, eGL2, Matrix.GeneralLinearGroup.map_apply]
    change automorphyFactor (k : ℤ) γ z * f (eHalf hF (γ • z)) (eGL2A hF (diagEmb γ * g)) = f (eHalf hF z) (eGL2A hF g); rw [hfactor, hsmul, hdiag]; exact congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 (eGL2 γ) hγ' (eGL2A hF g)) (eHalf hF z)
  have hinv : f₀ ∈ invariantSubmodule (K1 𝔫₀) := mem_invariantSubmodule_iff.mpr fun u hu z g ↦ by change f (eHalf hF z) (eGL2A hF (g * u)) = _; rw [map_mul]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.1.2 _ ((eGL2A_mem_K1_iff hF 𝔫 u).mpr hu) _ _
  have hhol : f₀ ∈ holomorphicSubmodule := fun g ↦ (hf.1.1.1.2 (eGL2A hF g)).comp (differentiable_pi.mpr fun w ↦ differentiable_apply (eInf hF w)).differentiableOn fun z hz w ↦ hz (eInf hF w)
  have h_tendsto : Filter.Tendsto (eHalf hF) atImInfty atImInfty := by (conv_rhs => rw [atImInfty]); rw [Filter.tendsto_comap_iff, Filter.tendsto_pi]; exact fun w ↦ (Filter.tendsto_pi.mp (Filter.tendsto_comap : Filter.Tendsto (fun z : HilbertHalfSpace ℚ ↦ fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) (eInf hF w)
  have hdiam : f₀ ∈ ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫₀), LinearMap.ker (diamond 𝔫₀ 𝔞 - (((Units.map ι.toMonoidHom).comp (ψ.comp (eRay hF 𝔫))) (rayClassMk (narrowRayModulus 𝔫₀) 𝔞) : ℂ) • LinearMap.id) := by
    rw [Submodule.mem_iInf]; intro 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    let y : (New.𝔸f F)ˣ := Units.map (eAdele hF).toMonoidHom (primeToIdele 𝔫₀ 𝔞); let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫) := ⟨eFrac 𝔞.1, eFrac_mem_idealsPrimeTo hF 𝔫 𝔞⟩
    have hy1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (y : New.𝔸f F) v = 1 := fun v hv ↦ by
      change New.adeleMap e.toRingHom (primeToIdele 𝔫₀ 𝔞 : New.𝔸f ℚ) v = 1; have hp : New.FinPlace.comap e.toRingHom v = pE v := rfl
      rw [New.adeleMap_apply e.toRingHom hp, primeToIdele_apply_eq_one 𝔫₀ 𝔞 ((dvd_comapLevel_iff hF 𝔫 v).mp hv), map_one]
    have hscal : eGL2A hF (scalarGL (primeToIdele 𝔫₀ 𝔞)) = scalarGL y := by ext i j; fin_cases i <;> fin_cases j <;> simp [eGL2A, scalarGL, y]
    ext z g; change f (eHalf hF z) (eGL2A hF (g * scalarGL (primeToIdele 𝔫₀ 𝔞))) = (ι ((ψ.comp (eRay hF 𝔫)) (rayClassMk (narrowRayModulus 𝔫₀) 𝔞)) : ℂ) * f (eHalf hF z) (eGL2A hF g); rw [map_mul, hscal]
    have hk := (Submodule.mem_iInf _).mp hf.1.2 𝔞'; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hk
    have h1 := congrFun (congrFun (diamond_eq_rightTranslate_scalarGL 𝔞' (by rw [toFractionalIdeal_eAdele hF, toFractionalIdeal_primeToIdele]) hy1 hf.1.1) (eHalf hF z)) (eGL2A hF g)
    change rightTranslate (scalarGL y) f (eHalf hF z) (eGL2A hF g) = _; rw [h1, congrFun (congrFun hk (eHalf hF z)) (eGL2A hF g)]; dsimp only [MonoidHom.comp_apply]; rw [eRay_mk]; rfl
  exact ⟨⟨⟨⟨⟨haut, hinv⟩, hhol⟩, fun g ↦ (hf.1.1.2 (eGL2A hF g)).comp_tendsto h_tendsto⟩, hdiam⟩, fun g ↦ (hf.2 (eGL2A hF g)).comp h_tendsto⟩
end Helpers

/-- Transport a nonzero `ℓ`-ordinary cuspidal eigenform over a degree-1 field `F` to `ℚ`. -/
theorem exists_transported_rat_eigenform {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF : Module.finrank ℚ F = 1) {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn F)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 F) → O')
    (hT : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) :
    ∃ (𝔫₀ : (Ideal (𝓞 ℚ))⁰) (ψ₀ : NarrowRayClassGroup 𝔫₀ →* O'ˣ) (f₀ : AdelicFn ℚ),
      (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫₀.1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 ↔ (placeEquivOfFinrankOne hF v).asIdeal ∣ 𝔫₀.1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        charOnIdeal ψ v.asIdeal = charOnIdeal ψ₀ (placeEquivOfFinrankOne hF v).asIdeal) ∧
      f₀ ∈ CuspFormsChar (k : ℤ) 𝔫₀ ((Units.map ι.toMonoidHom).comp ψ₀) ∧ f₀ ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫₀.1 →
        heckeT (k : ℤ) 𝔫₀ (primeIdeal0 v) f₀ = ι (a ((placeEquivOfFinrankOne hF).symm v)) • f₀) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
        heckeU (k : ℤ) 𝔫₀ (primeIdeal0 v) f₀ = ι (α ((placeEquivOfFinrankOne hF).symm v)) • f₀) := by
  classical
  let pE := placeEquivOfFinrankOne hF; let 𝔫₀ := comapLevel hF 𝔫; let ψ₀ := ψ.comp (eRay hF 𝔫); let f₀ : AdelicFn ℚ := fun z g ↦ f (eHalf hF z) (eGL2A hF g)
  refine ⟨𝔫₀, ψ₀, f₀, fun v hv ↦ ?_, dvd_comapLevel_iff hF 𝔫, fun v ↦ ?_, cuspForms_transport hF ι ψ hf, ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · simpa [pE] using (dvd_comapLevel_iff hF 𝔫 (pE.symm v)).mp (hℓ_dvd _ (by simpa [pE, placeEquivOfFinrankOne, New.FinPlace.mem_comap] using hv))
  · by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hnot : ∀ {K : Type} [Field K] [NumberField K] {𝔪 : TauCeti.GlobalNumberFields.Modulus K} (u : HeightOneSpectrum (𝓞 K)), u.asIdeal ∣ 𝔪.finitePart → u.asIdeal ∉ TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
        fun u hu h ↦ u.isPrime.ne_top (top_le_iff.mp ((TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top.mp (TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mp h)).2 ▸ sup_le le_rfl (Ideal.dvd_iff_le.mp hu)))
      rw [charOnIdeal_eq_zero_of_not_coprime ψ (hnot v hv), charOnIdeal_eq_zero_of_not_coprime ψ₀ (hnot _ ((dvd_comapLevel_iff hF 𝔫 v).mp hv))]
    · have h1 := prime_mem_integralIdealsPrimeTo_of_not_dvd (𝔪 := narrowRayModulus 𝔫) hv
      have h2 := prime_mem_integralIdealsPrimeTo_of_not_dvd (𝔪 := narrowRayModulus 𝔫₀) fun h ↦ hv ((dvd_comapLevel_iff hF 𝔫 v).mpr h)
      simp only [charOnIdeal, h1, h2, ↓reduceDIte, ψ₀, MonoidHom.comp_apply]; congr 2
      rw [TauCeti.GlobalNumberFields.idealClass_apply, TauCeti.GlobalNumberFields.idealClass_apply, eRay_mk]; congr 1; apply Subtype.ext; apply Units.ext
      simp only [eFrac, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
      rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]; congr 1; exact (map_placeEquiv_symm hF v).symm
  · intro h0; apply hf0; ext z g; have hfe : eHalf hF (fun u ↦ z ((eInf hF).symm u)) = z := funext fun w ↦ by simp [eHalf]
    simpa [f₀, hfe] using congrFun (congrFun h0 (fun u ↦ z ((eInf hF).symm u))) ((eGL2A hF).symm g)
  · rw [heckeT_transport hF hf.1.1.1.1.2 v, hT (pE.symm v) (fun h ↦ hv (by simpa [pE] using (dvd_comapLevel_iff hF 𝔫 (pE.symm v)).mp h))]; rfl
  · change heckeT (k : ℤ) 𝔫₀ (primeIdeal0 v) f₀ = _; rw [heckeT_transport hF hf.1.1.1.1.2 v, hU (pE.symm v) (by simpa [pE, placeEquivOfFinrankOne, New.FinPlace.mem_comap] using hv)]; rfl

/-- `RatOrdinaryGaloisRepProp` implies full `RationalOrdinaryGaloisRepProp`. -/
theorem rationalOrdinaryGaloisRepProp_of_rat_case (hRat : RatOrdinaryGaloisRepProp) :
    RationalOrdinaryGaloisRepProp := by
  intro ℓ _ hℓ_odd F _ _ _ _ hF k hk_odd hk3 𝔫 hℓ_dvd O' _ _ _ _ _ ι hι ψ f hf hf0 a α hT hU hord
  obtain ⟨𝔫₀, ψ₀, f₀, hℓ_dvd₀, hdvd_iff, hchar_eq, hf₀, hf₀0, hT₀, hU₀⟩ := exists_transported_rat_eigenform hF hℓ_dvd ι ψ f hf hf0 a α hT hU
  let pE := placeEquivOfFinrankOne hF; let γ := galEquivOfFinrankOne hF
  have hvℓ_iff : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 ℚ) ∈ (pE v).asIdeal ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := fun v ↦ by simp [pE, placeEquivOfFinrankOne, New.FinPlace.mem_comap]
  obtain ⟨ρ₀, hcont₀, hunram₀, htr₀, hdet₀, hodd₀, hord_basis₀⟩ :=
    hRat ℓ hℓ_odd k hk_odd hk3 𝔫₀ hℓ_dvd₀ O' ι hι ψ₀ f₀ hf₀ hf₀0 (a ∘ pE.symm) (α ∘ pE.symm) hT₀ hU₀ fun v hv ↦ hord (pE.symm v) (by simpa [pE] using (hvℓ_iff (pE.symm v)).mp (by simpa [pE] using hv))
  let ρ : Gal(New.Ω/F) →* GL (Fin 2) O' := ρ₀.comp γ.toMonoidHom
  have hplace : ∀ v : HeightOneSpectrum (𝓞 F), ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v → New.IsPlaceOver A (pE v) := fun v A hA x ↦ by
    have := hA (RingOfIntegers.mapRingHom (ratEquivOfFinrankOne hF).toRingHom x); simpa [pE, placeEquivOfFinrankOne, New.FinPlace.mem_comap, ← IsScalarTower.algebraMap_apply ℚ F New.Ω] using this
  have hsmul : ∀ g : Gal(New.Ω/F), ∀ x : New.Ω, (γ g) • x = g • x := fun _ _ ↦ rfl
  have hdec : ∀ A : ValuationSubring New.Ω, ∀ g : Gal(New.Ω/F), g ∈ New.decompGroup Gal(New.Ω/F) A ↔ γ g ∈ New.decompGroup Gal(New.Ω/ℚ) A := fun A g ↦ by simp only [New.mem_decompGroup_iff, hsmul]
  have hfrob : ∀ A : ValuationSubring New.Ω, ∀ q : ℕ, ∀ g : Gal(New.Ω/F), New.IsFrob A q g ↔ New.IsFrob A q (γ g) := fun A q g ↦ and_congr (hdec A g) (forall₂_congr fun x _ ↦ by simp only [hsmul])
  refine ⟨ρ, fun n ↦ (hcont₀ n).preimage (continuous_galEquiv hF),
    fun v hv hvℓ A hA g hg ↦ hunram₀ (pE v) (fun h ↦ hv ((hdvd_iff v).mpr h)) (fun h ↦ hvℓ ((hvℓ_iff v).mp h)) A (hplace v A hA) (γ g) ((hfrob A 1 g).mp hg),
    fun v hv hvℓ A hA σ hσ ↦ by simpa [ρ, pE] using htr₀ (pE v) (fun h ↦ hv ((hdvd_iff v).mpr h)) (fun h ↦ hvℓ ((hvℓ_iff v).mp h)) A (hplace v A hA) (γ σ) (absNorm_placeEquiv hF v ▸ (hfrob A _ σ).mp hσ),
    fun v hv hvℓ A hA σ hσ ↦ by
      have hres := hdet₀ (pE v) (fun h ↦ hv ((hdvd_iff v).mpr h)) (fun h ↦ hvℓ ((hvℓ_iff v).mp h)) A (hplace v A hA) (γ σ) (absNorm_placeEquiv hF v ▸ (hfrob A _ σ).mp hσ)
      rwa [absNorm_placeEquiv hF v, ← hchar_eq v] at hres,
    fun c hc ↦ hodd₀ (γ c) (by simpa [New.IsComplexConj, hsmul] using hc),
    fun v hv A hA ↦ by
      obtain ⟨M, hM⟩ := hord_basis₀ (pE v) ((hvℓ_iff v).mpr hv) A (hplace v A hA); refine ⟨M, fun g hg ↦ ?_⟩; obtain ⟨h1, h2, h3⟩ := hM (γ g) ((hdec A g).mp hg)
      have hrep : repMatrixK ρ g = repMatrixK ρ₀ (γ g) := rfl; refine ⟨hrep ▸ h1, fun hgin ↦ hrep ▸ h2 ((hfrob A 1 g).mp hgin), fun hfg ↦ by simpa [pE, hrep] using h3 (absNorm_placeEquiv hF v ▸ (hfrob A _ g).mp hfg)⟩⟩

end Lib.HilbertGalois.Rational
