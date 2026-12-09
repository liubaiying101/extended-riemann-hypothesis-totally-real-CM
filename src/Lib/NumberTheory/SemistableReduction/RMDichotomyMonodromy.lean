module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
public import Lib.NumberTheory.SemistableReduction.LocalFieldDVR
public import Lib.NumberTheory.SemistableReduction.RMMonodromyLinearAlgebra
public import Lib.NumberTheory.SemistableReduction.TateModuleRM
public import Lib.NumberTheory.SemistableReduction.UnipotentInertia
public import Lib.NumberTheory.SemistableReduction.WeilPairingTheta
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

/-!
# RM Monodromy Dichotomy on the `ℓ`-adic Tate Module

Connects the generic-arc `ℓ`-adic Galois representation `rmGaloisRep γ ℓ` to the nonarchimedean
local field `adicField γ.V γ.E` and proves the monodromy dichotomy `rm_monodromy_tate_dichotomy`:
either inertia acts trivially on `rmTateModule γ ℓ`, or there is a nonzero inertia-invariant
vector in `rmTateModule γ ℓ` on which the square of an arithmetic Frobenius lift acts as `q²`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField ValuativeRel
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct Pointwise

namespace Lib.NumberTheory.SemistableReduction

/-! ### 1. Algebraic-closure lift of a field isomorphism -/

/-- Lift a field isomorphism `e : K ≃+* L` to an isomorphism of algebraic closures, using the
same `IsAlgClosed.lift` embedding underlying `Field.absoluteGaloisGroup.map e.toRingHom`. -/
def algClosureEquivOfRingEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    AlgebraicClosure K ≃+* AlgebraicClosure L :=
  letI : Algebra K L := e.toRingHom.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  haveI : Algebra.IsAlgebraic K L := (Algebra.isIntegral_of_surjective e.surjective).isAlgebraic
  RingEquiv.ofBijective g.toRingHom (TauCeti.algebraMap_algebraicClosure_bijective K L)

private theorem algClosureEquivOfRingEquiv_algebraMap {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (x : K) :
    algClosureEquivOfRingEquiv e (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (e x) := by
  let : Algebra K L := e.toRingHom.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  change g (algebraMap K (AlgebraicClosure K) x) = algebraMap L (AlgebraicClosure L) (e x)
  rw [g.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  rfl

private theorem algClosureEquivOfRingEquiv_map_apply {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (TauCeti.absoluteGaloisGroupMapEquiv e g) x =
      (algClosureEquivOfRingEquiv e).symm
        (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (algClosureEquivOfRingEquiv e x)) := by
  rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
  let : Algebra K L := e.toRingHom.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := f.toAlgebra
  apply (algClosureEquivOfRingEquiv e).injective
  rw [RingEquiv.apply_symm_apply]
  exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L g x

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
  (γ : RMGenericArc X z₀)

/-! ### 2. Odd prime `ℓ ∣ r` invertible in `γ.V` and coprime to residue characteristic -/

/-- When `Nat.card (RMLevelIndex P e (r * r * n))` is a unit in `O`, there is a prime `ℓ ∣ r`
which is a unit in `γ.V`, nonzero in `IsLocalRing.ResidueField γ.V`, and coprime to the residue
characteristic of `adicField γ.V γ.E`. -/
theorem exists_odd_prime_dvd_r_isUnit
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ IsUnit (ℓ : γ.V) ∧ (ℓ : IsLocalRing.ResidueField γ.V) ≠ 0 ∧
      ℓ.Coprime (ringChar 𝓀[adicField γ.V γ.E]) := by
  let ℓ := r.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega : r ≠ 1)
  have hℓr : ℓ ∣ r := Nat.minFac_dvd r
  have hN : r * r * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hℓ_dvd_card : ℓ ∣ Nat.card (RMLevelIndex P e (r * r * n)) := by
    rw [card_rmLevelIndex P he hN]
    have hdim : 0 < Module.finrank ℚ F := Module.finrank_pos
    exact dvd_pow (dvd_mul_of_dvd_left
      (dvd_pow ((hℓr.trans (dvd_mul_right r r)).trans (dvd_mul_right _ n)) hdim.ne') _)
      (by decide : 2 ≠ 0)
  let φ : O →+* γ.V := (Spec.preimage (γ.arc ≫ C.scheme.hom)).hom
  have hcard_unit : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : γ.V) := by
    simpa only [map_natCast] using hT.map φ
  obtain ⟨k, hk⟩ := hℓ_dvd_card
  have hℓ_unit : IsUnit (ℓ : γ.V) :=
    isUnit_of_mul_isUnit_left (by simpa only [hk, Nat.cast_mul] using hcard_unit)
  have hℓ_res : (ℓ : IsLocalRing.ResidueField γ.V) ≠ 0 := by
    simpa only [map_natCast] using (hℓ_unit.map (IsLocalRing.residue γ.V)).ne_zero
  have hchar_ne : ringChar (IsLocalRing.ResidueField γ.V) ≠ 0 := fun h0 ↦ by
    have : CharP (IsLocalRing.ResidueField γ.V) 0 := ringChar.of_eq h0
    have : CharZero (IsLocalRing.ResidueField γ.V) := CharP.charP_to_charZero _
    exact not_finite (IsLocalRing.ResidueField γ.V)
  have hchar_prime : (ringChar (IsLocalRing.ResidueField γ.V)).Prime :=
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField γ.V) _).resolve_right hchar_ne
  have hℓ_cop : ℓ.Coprime (ringChar 𝓀[adicField γ.V γ.E]) := by
    rw [ringChar_residueField_adicCompletion γ.V γ.E]
    exact (Nat.coprime_primes hℓ_prime hchar_prime).mpr fun heq ↦
      hℓ_res (by rw [heq]; exact ringChar.Nat.cast_ringChar)
  exact ⟨ℓ, hℓ_prime, hℓr, hℓ_unit, hℓ_res, hℓ_cop⟩

/-! ### 3. Algebraic-closure and absolute-Galois-group transport -/

/-- Ring isomorphism `AlgebraicClosure γ.E ≃+* AlgebraicClosure (adicField γ.V γ.E)` lifting
`(localFieldEquiv γ.V γ.E).eK`. -/
def rmAlgClosureEquiv : AlgebraicClosure γ.E ≃+* AlgebraicClosure (adicField γ.V γ.E) :=
  algClosureEquivOfRingEquiv (localFieldEquiv γ.V γ.E).eK

theorem rmAlgClosureEquiv_algebraMap (x : γ.E) :
    rmAlgClosureEquiv γ (algebraMap γ.E (AlgebraicClosure γ.E) x) =
      algebraMap (adicField γ.V γ.E) (AlgebraicClosure (adicField γ.V γ.E))
        ((localFieldEquiv γ.V γ.E).eK x) :=
  algClosureEquivOfRingEquiv_algebraMap (localFieldEquiv γ.V γ.E).eK x

/-- Topological group isomorphism between the absolute Galois groups of `adicField γ.V γ.E` and
`γ.E`, given by conjugation along `rmAlgClosureEquiv γ`. -/
def rmLocalGalEquiv :
    Field.absoluteGaloisGroup (adicField γ.V γ.E) ≃ₜ* Field.absoluteGaloisGroup γ.E :=
  TauCeti.absoluteGaloisGroupMapEquiv (localFieldEquiv γ.V γ.E).eK

theorem rmLocalGalEquiv_apply (g : Field.absoluteGaloisGroup (adicField γ.V γ.E))
    (x : AlgebraicClosure γ.E) :
    DFunLike.coe (F := Gal(AlgebraicClosure γ.E/γ.E)) (rmLocalGalEquiv γ g) x =
      (rmAlgClosureEquiv γ).symm
        (DFunLike.coe (F := Gal(AlgebraicClosure (adicField γ.V γ.E)/adicField γ.V γ.E)) g
          (rmAlgClosureEquiv γ x)) :=
  algClosureEquivOfRingEquiv_map_apply (localFieldEquiv γ.V γ.E).eK g x

theorem cyclotomicCharacter_rmLocalGalEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) :
    cyclotomicCharacter (AlgebraicClosure γ.E) ℓ (rmLocalGalEquiv γ g).toRingEquiv =
      TauCeti.localCyclotomicCharacter ℓ (adicField γ.V γ.E) g := by
  rw [← TauCeti.localCyclotomicCharacter_apply, rmLocalGalEquiv,
    TauCeti.absoluteGaloisGroupMapEquiv_apply]
  exact TauCeti.localCyclotomicCharacter_map ℓ (localFieldEquiv γ.V γ.E).eK.toRingHom g

/-- The `ℓ`-adic Galois representation of `Field.absoluteGaloisGroup (adicField γ.V γ.E)` on
`rmTateModule γ ℓ`, pulled back from `rmGaloisRep γ ℓ` along `rmLocalGalEquiv γ`. -/
def rmLocalGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℤ_[ℓ] (Field.absoluteGaloisGroup (adicField γ.V γ.E)) (rmTateModule γ ℓ) :=
  (rmGaloisRep γ ℓ).comp (rmLocalGalEquiv γ).toMulEquiv.toMonoidHom

theorem rmLocalGaloisRep_isOpen_stabilizer_mod_pow (ℓ : ℕ) [Fact ℓ.Prime]
    (hMulE : MulByDegree γ.E γ.abelianVariety) (k : ℕ) (t : rmTateModule γ ℓ) :
    IsOpen {g : Field.absoluteGaloisGroup (adicField γ.V γ.E) |
      rmLocalGaloisRep γ ℓ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ k • (⊤ : Submodule ℤ_[ℓ] (rmTateModule γ ℓ)))} :=
  (isOpen_stabilizer_mod_pow γ ℓ hMulE k t).preimage (rmLocalGalEquiv γ).continuous

theorem rmLocalGaloisRep_congruence_sq {ℓ : ℕ} [Fact ℓ.Prime] (hℓr : ℓ ∣ r)
    (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (t : rmTateModule γ ℓ) :
    rmLocalGaloisRep γ ℓ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ 2 • (⊤ : Submodule ℤ_[ℓ] (rmTateModule γ ℓ))) :=
  rmGaloisRep_congruence_sq γ ℓ hℓr (rmLocalGalEquiv γ g) t

theorem rmLocalGaloisRep_smul_OF (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (d : 𝓞 F) (t : rmTateModule γ ℓ) :
    rmLocalGaloisRep γ ℓ g (d • t) = d • rmLocalGaloisRep γ ℓ g t :=
  rmGaloisRep_smul γ ℓ (rmLocalGalEquiv γ g) d t

/-! ### 4. Main monodromy dichotomy on `rmTateModule γ ℓ` -/

private theorem commute_rmRatEnd_padicBaseChangeRep (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (a : ℚ_[ℓ] ⊗[ℚ] F) :
    Commute (rmRatEnd γ ℓ a) (padicBaseChangeRep (rmLocalGaloisRep γ ℓ) g) := by
  let Φ := padicBaseChangeRep (rmLocalGaloisRep γ ℓ) g
  have hOF (d : 𝓞 F) : Commute (rmRatEnd γ ℓ ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F))) Φ := by
    apply LinearMap.ext; intro v
    induction v using TensorProduct.inductionOn with
    | tmul c t =>
      have hsm (u : rmTateModule γ ℓ) :
          rmRatEnd γ ℓ ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) (c ⊗ₜ[ℤ_[ℓ]] u) = c ⊗ₜ[ℤ_[ℓ]] (d • u) := by
        change ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) • (c ⊗ₜ[ℤ_[ℓ]] u) = _
        rw [show c ⊗ₜ[ℤ_[ℓ]] u = c • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] u) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          smul_comm, rmRat_smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [mul_apply_eq_comp, Φ, padicBaseChangeRep_apply, LinearMap.baseChange_tmul,
        hsm, rmLocalGaloisRep_smul_OF]
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [mul_apply_eq_comp, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  induction a using TensorProduct.inductionOn with
  | tmul q f =>
    obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰) f
    obtain ⟨k, hk0, hks⟩ := s.2
    have hk_ne : (k : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hk0)
    have hkf : (k : ℚ) • f = (d : F) := by
      have hsF : ((s : 𝓞 F) : F) = (k : F) := by rw [← hks]; simp
      rw [Rat.smul_def, Rat.cast_intCast, mul_comm]; simpa [hsF] using hds
    have hq_eq : (k : ℚ_[ℓ]) • (q ⊗ₜ[ℚ] f) = q • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) := by
      have hk1 : (k : ℚ_[ℓ]) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] f) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F) := by
        rw [← hkf, ← TensorProduct.smul_tmul, Rat.smul_def, Rat.cast_intCast, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [show q ⊗ₜ[ℚ] f = q • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] f) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        smul_comm (k : ℚ_[ℓ]) q, hk1]
    exact smul_right_injective (Module.End ℚ_[ℓ] (rmRatTateModule γ ℓ)) hk_ne <| by
      dsimp only
      rw [← smul_mul_assoc, ← mul_smul_comm, ← map_smul, hq_eq, map_smul,
        smul_mul_assoc, mul_smul_comm, (hOF d).eq]
  | add a₁ a₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂

/-- **Monodromy dichotomy on `rmTateModule γ ℓ`**: either inertia acts trivially on the `ℓ`-adic
Tate module, or there is a nonzero inertia-invariant vector on which the square of an arithmetic
Frobenius lift acts by `q²`. -/
theorem rm_monodromy_tate_dichotomy
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓr : ℓ ∣ r)
    (hℓ_cop : ℓ.Coprime (ringChar 𝓀[adicField γ.V γ.E]))
    (hMulE : MulByDegree γ.E γ.abelianVariety) :
    let K := adicField γ.V γ.E
    let σ := TauCeti.arithFrobLift K
    let q := Nat.card (IsLocalRing.ResidueField γ.V)
    (∀ g ∈ TauCeti.inertiaSubgroup K, rmLocalGaloisRep γ ℓ g = 1) ∨
    (∃ t : rmTateModule γ ℓ, t ≠ 0 ∧
      (∀ g ∈ TauCeti.inertiaSubgroup K, rmLocalGaloisRep γ ℓ g t = t) ∧
      rmLocalGaloisRep γ ℓ (σ * σ) t = ((q : ℤ_[ℓ]) ^ 2) • t) := by
  intro K σ q
  have : Module.Free ℤ_[ℓ] (rmTateModule γ ℓ) := free_rmTateModule γ ℓ hMulE
  have : Module.Finite ℤ_[ℓ] (rmTateModule γ ℓ) := finite_rmTateModule γ ℓ hMulE
  let ρ := rmLocalGaloisRep γ ℓ
  let γI := tameInertiaGen K hℓ_cop
  have hγI := topologicalClosure_zpowers_tameInertiaGen K hℓ_cop
  let N := monodromyOp ρ γI.1
  let Φ := padicBaseChangeRep ρ σ
  have hσ : TauCeti.IsArithFrobeniusLift K σ := TauCeti.isArithFrobeniusLift_arithFrobLift K
  have hq_eq : Nat.card 𝓀[K] = q := natCard_residueField_adicCompletion γ.V γ.E
  have hq_pos : 0 < q := Nat.card_pos
  have hcont := rmLocalGaloisRep_isOpen_stabilizer_mod_pow γ ℓ hMulE
  have hcong := rmLocalGaloisRep_congruence_sq γ hℓr
  have htmul_inj : Function.Injective
      (fun t : rmTateModule γ ℓ ↦ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : rmRatTateModule γ ℓ)) := by
    have hinj := (Module.Flat.rTensor_preserves_injective_linearMap (M := rmTateModule γ ℓ)
      (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]) (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])).comp
      (TensorProduct.lid ℤ_[ℓ] (rmTateModule γ ℓ)).symm.injective
    simpa [Function.comp_def] using hinj
  let liftEnd (M : Module.End ℚ_[ℓ] (rmRatTateModule γ ℓ))
      (hM : ∀ a : ℚ_[ℓ] ⊗[ℚ] F, Commute (rmRatEnd γ ℓ a) M) :
      Module.End (ℚ_[ℓ] ⊗[ℚ] F) (rmRatTateModule γ ℓ) :=
    { toFun := M
      map_add' := M.map_add
      map_smul' := fun a v ↦ LinearMap.congr_fun (hM a).symm v }
  let ΦF := liftEnd Φ (commute_rmRatEnd_padicBaseChangeRep γ ℓ σ)
  let NF := liftEnd N fun a ↦ commute_monodromyOp ρ γI.1 (commute_rmRatEnd_padicBaseChangeRep γ ℓ γI.1 a)
  by_cases hN : NF = 0
  · left
    have hN0 : N = 0 := LinearMap.ext fun v ↦ LinearMap.congr_fun hN v
    have htriv := (monodromyOp_eq_zero_iff hℓ_cop hcont hcong hγI).mp hN0
    intro g hg
    apply LinearMap.ext; intro t
    apply htmul_inj
    simpa [padicBaseChangeRep_apply, LinearMap.baseChange_tmul] using
      LinearMap.congr_fun (htriv g hg) ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t)
  · right
    have hNF_nilp : IsNilpotent NF := by
      obtain ⟨k, hk⟩ := isNilpotent_monodromyOp hℓ_cop hcont hcong γI.2
      have hpow (m : ℕ) (v : rmRatTateModule γ ℓ) : (NF ^ m) v = (N ^ m) v := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
      exact ⟨k, LinearMap.ext fun v ↦ by rw [hpow k v, hk]; rfl⟩
    have hrel : ∀ v, ΦF (NF v) = (q : ℚ_[ℓ]) • NF (ΦF v) := fun v ↦ by
      have h := LinearMap.congr_fun (frobenius_comp_monodromyOp hℓ_cop hcont hcong hσ γI.2) v
      rwa [hq_eq] at h
    obtain ⟨b⟩ := nonempty_linearEquiv_rmRatTateModule γ ℓ hMulE
    obtain ⟨e_rat, halt, hnondeg, hbal, hgal⟩ := exists_rmRatWeilPairing γ ℓ hMulE
    have hΦ_pair : ∀ x y, e_rat (ΦF x) (ΦF y) = (q : ℚ_[ℓ]) • e_rat x y := fun x y ↦ by
      have h := hgal (rmLocalGalEquiv γ σ) x y
      rw [cyclotomicCharacter_rmLocalGalEquiv γ ℓ σ] at h
      have hcyc : ((TauCeti.localCyclotomicCharacter ℓ K σ : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) = (q : ℚ_[ℓ]) := by
        rw [hσ.coe_localCyclotomicCharacter ℓ hℓ_cop, hq_eq, PadicInt.coe_natCast]
      rw [hcyc] at h
      exact h
    obtain ⟨w, hw0, hNw, hΦw⟩ :=
      (rm_monodromy_nilpotent_sq_and_frob_sq_eigenvalue b hq_pos hNF_nilp hrel
        e_rat halt hnondeg hbal hΦ_pair).2 hN
    obtain ⟨t, ht0, hNt, hΦt⟩ := exists_lattice_mem_ker_frob_sq_eq hw0 hNw hΦw
    refine ⟨t, ht0, fun g hg ↦ ?_, ?_⟩
    · have hmem : ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : rmRatTateModule γ ℓ) ∈
          (LinearMap.ker N : Set (rmRatTateModule γ ℓ)) := hNt
      rw [ker_monodromyOp_eq_fixedPoints hℓ_cop hcont hcong hγI] at hmem
      exact htmul_inj (by simpa [padicBaseChangeRep_apply, LinearMap.baseChange_tmul] using hmem g hg)
    · apply htmul_inj
      have hlhs : ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (ρ (σ * σ) t) : rmRatTateModule γ ℓ) =
          Φ (Φ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t)) := by
        rw [show ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (ρ (σ * σ) t) : rmRatTateModule γ ℓ) =
            padicBaseChangeRep ρ (σ * σ) ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t) by
          simp [padicBaseChangeRep_apply, LinearMap.baseChange_tmul]]
        rw [map_mul, mul_apply_eq_comp]
      dsimp only
      change ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (ρ (σ * σ) t) : rmRatTateModule γ ℓ) = _
      rw [hlhs, hΦt, ← map_natCast (algebraMap ℤ_[ℓ] ℚ_[ℓ]), ← map_pow,
        TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]

end Lib.NumberTheory.SemistableReduction
