module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.TwistedProj

/-!
# Algebraic Properties of the Odd Trivial-Zero-Free Group Ring `S.R = R_Ψ`

Establishes ring-theoretic properties of `S.R = trivialZeroFreeChiComponent S.O G S.G' S.χ θ`:
* `moduleFinite_oddR_padicInt`, `moduleFinite_oddR_O`: finiteness over `ℤ_[ℓ]` and `S.O`.
* `isTorsionFree_oddR_O`, `isReduced_oddR`, `isLocalRing_oddR`: `S.O`-torsion-freeness,
  reducedness, and locality (when `Nontrivial S.R`, e.g. `¬ IsUnit S.Θ`).
* `complex_separates_oddR`: `ℂ`-points separate elements of `S.R` (used in `QExpPrinciple`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section OddRingProps

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private theorem exists_complement_of_coprime_index {G : Type*} [CommGroup G] [Finite G]
    {G' : Subgroup G} {ℓ : ℕ} (hcop : Nat.Coprime (Nat.card G') ℓ)
    (hidx : ∃ k : ℕ, G'.index = ℓ ^ k) :
    ∃ P : Subgroup G, P.IsComplement' G' ∧ IsPGroup ℓ P := by
  obtain ⟨k, hk⟩ := hidx
  let P : Subgroup G := (powMonoidHom (ℓ ^ k) : G →* G).ker
  refine ⟨P, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_, fun p ↦ ⟨k, Subtype.ext p.2⟩⟩
  · rw [Subgroup.disjoint_def]
    intro g hgP hgG'
    have h1 : g ^ (ℓ ^ k) = 1 := hgP
    have h2 : g ^ Nat.card G' = 1 := by
      let := Fintype.ofFinite G'
      rw [Nat.card_eq_fintype_card]
      exact congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hgG'⟩ : G')))
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hdvd : orderOf g ∣ Nat.gcd (Nat.card G') (ℓ ^ k) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2) (orderOf_dvd_iff_pow_eq_one.mpr h1)
    rw [hcopk.gcd_eq_one, Nat.dvd_one] at hdvd
    exact orderOf_eq_one_iff.mp hdvd
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hbez : (1 : ℤ) = (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) +
        ((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k) := by
      simpa [hcopk.gcd_eq_one] using Nat.gcd_eq_gcd_ab (Nat.card G') (ℓ ^ k)
    refine ⟨g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k)), ?_,
      g ^ (((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k)), ?_, ?_⟩
    · change (g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k))) ^ (ℓ ^ k) = 1
      have hcard : Nat.card G' * (ℓ ^ k) = Nat.card G := by
        rw [← hk, Subgroup.card_mul_index]
      have hgcard : g ^ Nat.card G = 1 := by
        let := Fintype.ofFinite G
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [← zpow_natCast, ← zpow_mul,
        show (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) * (ℓ ^ k : ℕ) =
          (Nat.card G : ℤ) * (Nat.card G').gcdA (ℓ ^ k) by push_cast [← hcard]; ring,
        zpow_mul, zpow_natCast, hgcard, one_zpow]
    · have hgℓ : g ^ (ℓ ^ k) ∈ G' := by
        let := Fintype.ofFinite (G ⧸ G')
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hk, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [zpow_mul, zpow_natCast]
      exact G'.zpow_mem hgℓ _
    · dsimp only
      rw [← zpow_add, ← hbez, zpow_one]

private noncomputable def chiComponentEquivMonoidAlgebra {O G : Type}
    [CommRing O] [CommGroup G] {P G' : Subgroup G} (hPG' : P.IsComplement' G') (χ : G' →* Oˣ) :
    chiComponent O G G' χ ≃ₐ[O] MonoidAlgebra O P := by
  let I : Ideal (MonoidAlgebra O G) := Ideal.span (Set.range fun g : G' ↦
    MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O))
  let f := MonoidAlgebra.componentProj hPG' χ
  let ι := MonoidAlgebra.mapDomainAlgHom O O P.subtype
  have hker : I = RingHom.ker f := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MonoidAlgebra.componentProj_single_right,
        ← OneMemClass.coe_one P, MonoidAlgebra.componentProj_single_left, one_mul, sub_self]
    · intro x hx
      have hsub : ∀ y : MonoidAlgebra O G, y - ι (f y) ∈ I := fun y ↦ by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, map_add,
            show a + b - (ι (f a) + ι (f b)) = (a - ι (f a)) + (b - ι (f b)) by abel]
          exact I.add_mem ha hb
        | single g a =>
          obtain ⟨⟨p, h⟩, rfl⟩ := hPG'.prodMulEquiv.surjective g
          rw [Subgroup.IsComplement'.prodMulEquiv_apply]
          simp only [f, ι, MonoidAlgebra.componentProj_single_mul,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            Subgroup.coe_subtype]
          have heq : MonoidAlgebra.single ((p : G) * (h : G)) a -
              MonoidAlgebra.single (p : G) (a * (χ h : O)) =
              MonoidAlgebra.single (p : G) a *
                (MonoidAlgebra.single (h : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ h : O)) := by
            simp [mul_sub, MonoidAlgebra.single_mul_single]
          rw [heq]
          exact I.mul_mem_left _ (Ideal.subset_span ⟨h, rfl⟩)
      have hx0 : f x = 0 := RingHom.mem_ker.mp hx
      simpa [hx0] using hsub x
  exact (Ideal.quotientEquivAlgOfEq O hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (MonoidAlgebra.componentProj_surjective hPG' χ))

private theorem exists_injective_hom_to_algClosure (S : OddHMFSetup ℓ F H) :
    let K := FractionRing S.O
    let Kbar := AlgebraicClosure K
    ∃ (I : Type) (f : S.R →+* (I → Kbar)),
      Function.Injective f ∧
      ∀ (c : S.O) (x : S.R) (i : I),
        f (c • x) i = algebraMap K Kbar (algebraMap S.O K c) * f x i := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  obtain ⟨P, hPG', _⟩ := exists_complement_of_coprime_index S.hG'_coprime S.hG'_index
  let e := chiComponentEquivMonoidAlgebra hPG' S.χ
  let K := FractionRing S.O
  let Kbar := AlgebraicClosure K
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have hinjO : Function.Injective (algebraMap ℤ_[ℓ] S.O) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero S.O := ⟨fun m n h ↦ CharZero.cast_injective <| hinjO <| by simpa using h⟩
  have hOK : Function.Injective (algebraMap S.O K) := IsFractionRing.injective S.O K
  let ι : S.O →+* Kbar := (algebraMap K Kbar).comp (algebraMap S.O K)
  have hι : Function.Injective ι := (algebraMap K Kbar).injective.comp hOK
  have : CharZero Kbar := ⟨fun m n h ↦ CharZero.cast_injective <| hι <| by simpa using h⟩
  let := Fintype.ofFinite P
  have hexp : Monoid.exponent P ∣ Fintype.card P :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one
  have hne0 : Monoid.exponent P ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (zero_dvd_iff.mp (h0 ▸ hexp))
  have : NeZero ((Monoid.exponent P : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr hne0⟩
  have : HasEnoughRootsOfUnity Kbar (Monoid.exponent P) := inferInstance
  let j : MonoidAlgebra S.O P →+* MonoidAlgebra Kbar P := MonoidAlgebra.mapRingHom P ι
  have hj : Function.Injective j := fun a b hab ↦ by
    ext p
    apply hι
    simpa [j] using congrArg (fun z : MonoidAlgebra Kbar P ↦ z.coeff p) hab
  let Φ : chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ →+* ((P →* Kbarˣ) → Kbar) :=
    RingHom.pi fun ψ : P →* Kbarˣ ↦ ψ.charEval.toRingHom.comp (j.comp e.toRingHom)
  have hΦ : Function.Injective Φ := fun a b hab ↦
    e.injective <| hj <| Set.jointEval_injective <| funext fun ⟨ψ, _⟩ ↦ by
      simpa [Set.jointEval_apply, Φ] using congrFun hab ψ
  let θ : chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ :=
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) S.Θ_sharp
  let Ψ : Set (P →* Kbarˣ) := {ψ | Φ θ ψ ≠ 0}
  let Φ' : chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ →+* (Ψ → Kbar) :=
    RingHom.pi fun ψ : Ψ ↦ ψ.1.charEval.toRingHom.comp (j.comp e.toRingHom)
  have hker : ∀ r : chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ,
      r ∈ annihilatorIdeal θ ↔ Φ' r = 0 := fun r ↦ by
    change θ * r = 0 ↔ Φ' r = 0
    rw [← hΦ.eq_iff, map_zero, map_mul, funext_iff, funext_iff]
    simp only [Pi.mul_apply, Pi.zero_apply]
    constructor
    · intro h ψ
      exact (mul_eq_zero.mp (h ψ.1)).resolve_left ψ.2
    · intro h ψ
      by_cases hθ : Φ θ ψ = 0
      · rw [hθ, zero_mul]
      · rw [show Φ r ψ = Φ' r ⟨ψ, hθ⟩ from rfl, h ⟨ψ, hθ⟩, mul_zero]
  let f : S.R →+* (Ψ → Kbar) :=
    Ideal.Quotient.lift (annihilatorIdeal θ) Φ' fun r hr ↦ (hker r).mp hr
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker r).mpr hx)
  have hf_smul : ∀ (c : S.O) (x : S.R) (ψ : Ψ), f (c • x) ψ = ι c * f x ψ := fun c x ψ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def]
    change Φ (algebraMap S.O (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) c * r) ψ.1 = ι c * Φ r ψ.1
    rw [map_mul, Pi.mul_apply]
    congr 1
    have hec : e (algebraMap S.O (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) c) =
        MonoidAlgebra.single (1 : P) c := by
      rw [e.commutes, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    change ψ.1.charEval (j (e (algebraMap S.O _ c))) = ι c
    rw [hec]
    simp [j, MonoidAlgebra.mapRingHom_single]
  exact ⟨↥Ψ, f, hf_inj, hf_smul⟩

/-- `S.R` is a finite `S.O`-module.

Proof sketch: `S.R` is a quotient of `chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ`, which is a quotient
of the finite free `S.O`-module `MonoidAlgebra S.O (H ≃ₐ[F] H)`. Apply `Module.Finite.of_surjective`. -/
theorem moduleFinite_oddR_O (S : OddHMFSetup ℓ F H) :
    Module.Finite S.O S.R := by
  have : Module.Finite S.O (MonoidAlgebra S.O (H ≃ₐ[F] H)) := inferInstance
  have : Module.Finite S.O (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ S.O _).toLinearMap
      Ideal.Quotient.mk_surjective
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ S.O _).toLinearMap
    Ideal.Quotient.mk_surjective

/-- `S.R` is a finite `ℤ_[ℓ]`-module. -/
theorem moduleFinite_oddR_padicInt (S : OddHMFSetup ℓ F H) :
    Module.Finite ℤ_[ℓ] S.R := by
  have : Module.Finite S.O S.R := moduleFinite_oddR_O S
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  exact Module.Finite.trans S.O S.R

/-- `S.R` embeds into a finite product of copies of `AlgebraicClosure (FractionRing S.O)`,
hence `S.R` is reduced, `S.O`-torsion-free, and separated by `ℂ`-points.

Proof sketch: as in `Ribet.NonZeroDivisor`, obtain a complement `P` of `S.G'` (`|P| = ℓ^k`, a
finite `ℓ`-group) and `e : chiComponent S.O G S.G' S.χ ≃ₐ[S.O] MonoidAlgebra S.O P`. Let
`Kbar := AlgebraicClosure (FractionRing S.O)`; `Set.jointEval` embeds `MonoidAlgebra S.O P` into
`(P →* Kbarˣ) → Kbar` (using `CharZero Kbar` and `HasEnoughRootsOfUnity`). Under this embedding,
`annihilatorIdeal θ` is precisely the kernel of evaluation on `Ψ := {ψ | ψ(e θ) ≠ 0}`, giving an
injective `S.O`-algebra hom `S.R →ₐ[S.O] (Ψ → Kbar)`. Compose with
`nonempty_algClosure_fractionRing_ringEquiv_complex S.O` to obtain `ℂ`-point separation. -/
theorem complex_separates_oddR (S : OddHMFSetup ℓ F H) :
    ∀ a : S.R, (∀ φ : S.R →+* ℂ, φ a = 0) → a = 0 := by
  intro a ha
  obtain ⟨I, f, hf_inj, _⟩ := exists_injective_hom_to_algClosure S
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := ℓ) S.O
  apply hf_inj
  ext i
  apply eℂ.injective
  simpa using ha (eℂ.toRingHom.comp ((Pi.evalRingHom (fun _ : I ↦ _) i).comp f))

/-- `S.R` is reduced.

Proof sketch: direct corollary of `complex_separates_oddR` (`a ^ k = 0 → ∀ φ : S.R →+* ℂ,
(φ a) ^ k = 0 → φ a = 0 → a = 0`). -/
theorem isReduced_oddR (S : OddHMFSetup ℓ F H) : IsReduced S.R := by
  refine ⟨fun a ⟨k, hk⟩ ↦ complex_separates_oddR S a fun φ ↦ ?_⟩
  have h0 : φ a ^ k = 0 := by rw [← map_pow, hk, map_zero]
  exact IsReduced.eq_zero (φ a) ⟨k, h0⟩

/-- `S.R` is `S.O`-torsion-free.

Proof sketch: reuse `exists_complement_of_coprime_index` + `chiComponentEquivMonoidAlgebra` (as in
`Ribet.NonZeroDivisor.exists_pow_ell_mem_span_of_mem_nonZeroDivisors`), or directly from the
`S.O`-algebra embedding `S.R ↪ (Ψ → AlgebraicClosure (FractionRing S.O))` since `S.O` is a domain
injecting into `AlgebraicClosure (FractionRing S.O)`. -/
theorem isTorsionFree_oddR_O (S : OddHMFSetup ℓ F H) :
    Module.IsTorsionFree S.O S.R := by
  obtain ⟨I, f, hf_inj, hf_smul⟩ := exists_injective_hom_to_algClosure S
  have hOKbar : Function.Injective
      ((algebraMap (FractionRing S.O) (AlgebraicClosure (FractionRing S.O))).comp
        (algebraMap S.O (FractionRing S.O))) :=
    (algebraMap (FractionRing S.O) (AlgebraicClosure (FractionRing S.O))).injective.comp
      (IsFractionRing.injective S.O (FractionRing S.O))
  refine ⟨fun {c} hc x y hxy ↦ hf_inj (funext fun i ↦ ?_)⟩
  have hc0 : algebraMap (FractionRing S.O) (AlgebraicClosure (FractionRing S.O))
      (algebraMap S.O (FractionRing S.O) c) ≠ 0 :=
    fun h ↦ hc.ne_zero (hOKbar (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hc0
  rw [← hf_smul c x i, ← hf_smul c y i]
  exact congrArg (fun z ↦ f z i) hxy

/-- When `S.R` is nontrivial (in particular whenever `¬ IsUnit S.Θ`), `S.R` is a local ring.

Proof sketch: `chiComponent S.O G S.G' S.χ ≃ₐ[S.O] MonoidAlgebra S.O P` where `P` is a finite
`ℓ`-group (`IsPGroup ℓ P`), so `chiComponent` is a local ring by
`isLocalRing_monoidAlgebra_of_isPGroup`. Since `S.R` is a nontrivial quotient of `chiComponent`,
apply `isLocalRing_quotient_of_isLocalRing`. -/
theorem isLocalRing_oddR (S : OddHMFSetup ℓ F H) [Nontrivial S.R] :
    IsLocalRing S.R := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  obtain ⟨P, hPG', hP⟩ := exists_complement_of_coprime_index S.hG'_coprime S.hG'_index
  let e := chiComponentEquivMonoidAlgebra hPG' S.χ
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : IsLocalRing (MonoidAlgebra S.O P) := isLocalRing_monoidAlgebra_of_isPGroup S.O P hP
  exact IsLocalRing.of_surjective'
    ((Ideal.Quotient.mk _).comp e.symm.toRingHom)
    (Ideal.Quotient.mk_surjective.comp e.symm.surjective)

end OddRingProps

end Lib.BrumerStark
