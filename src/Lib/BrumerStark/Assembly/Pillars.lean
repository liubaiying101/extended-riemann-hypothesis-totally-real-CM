module

public import Lib.BrumerStark.GroupRingForms.ConcreteDatum
public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Lib.BrumerStark.GroupRingForms.Conductor

/-!
# The Silliman and Galois Pillars

Defines the two independent analytic and Galois-theoretic pillars for Brumer–Stark:

1. **`SillimanPillar`** (`:= SillimanHMFProp`):
   * Shimura rationality of `M_k` and `S_k` (Shimura, *Ann. of Math.* **102** (1975), Thm 7).
   * Odd-`ℓ` Eisenstein–cusp form congruences (Dasgupta–Kakde, *Ann. of Math.* **197** (2023),
     Thms 8.17 and 8.18).
   * Dyadic Eisenstein–cusp form congruence and `2^g`-divisibility of `Θ^#` on `R_hi`
     (Dasgupta–Kakde–Silliman–Wang, Silliman).
   * Reducedness of ordinary Hilbert modular cusp-form Hecke algebras (Dasgupta–Kakde (2023),
     §8.5; Casselman (1973) and ordinary stabilization).

2. **`GaloisPillar`** (`:= OddGaloisPillar ∧ DyadicGaloisPillar`):
   Attaches ordinary Hilbert modular Galois representations to the concrete ordinary Hilbert modular
   cusp-form Hecke algebras (`ConcreteOddHeckeInput.toDatum` and `ConcreteDyadicHeckeInput.toDatum`,
   built from `heckeAlgebraOn` acting on an ordinary cuspidal submodule `M ≤ cuspFormsOverChar ...`
   with bijective `U`-operator). Published sources:
   * Taylor (1989), *On Galois representations associated to Hilbert modular forms*, Invent. Math.
     **98**, Thm 1; Blasius–Rogawski (1989); Carayol (1986).
   * Wiles (1988), *On ordinary `λ`-adic representations associated to modular forms*, Invent.
     Math. **94**, Thms 1–2; Skinner–Wiles (1999); Barnet-Lamb–Gee–Geraghty–Taylor (BLGGT).
   * Casselman (1973) / Miyake strong multiplicity one and Dasgupta–Kakde (2023), §§8.5–9.2
     (ordinary newform decomposition, Galois representations, Lemmas 9.1–9.2 and Prop. 9.3).
   * Dasgupta–Kakde–Silliman–Wang (dyadic Galois representations and irreducibility).

## Independence and bridge theorems

Neither pillar mentions the other in its statement, and both combine to produce the Galois
representation inputs for the odd and dyadic Ribet arguments:
* `ordinaryHilbertGaloisRepProp_of_pillars : SillimanPillar → GaloisPillar → OrdinaryHilbertGaloisRepProp`
  (`SillimanPillar` constructs `ConcreteOddHeckeInput` via `exists_concreteOddHeckeInput_of_silliman`;
  `OddGaloisPillar` attaches `OrdinaryHilbertGaloisRepDatum` to `I.toDatum`).
* `dyadicGaloisRepProp_of_pillars : SillimanPillar → GaloisPillar → DyadicGaloisRepProp`
  (`SillimanPillar` supplies `x₀ = Θ^#/2^g` and, in the non-unit case, constructs
  `ConcreteDyadicHeckeInput` via `exists_concreteDyadicHeckeInput_of_silliman`;
  `DyadicGaloisPillar` attaches `DyadicGaloisRepDatum` to `I.toDatum`).

-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

/-- **Phase II Pillar 1 (`SillimanPillar`)**: Contract `#7` (`SillimanHMFProp`), bundling Shimura
rationality `(a1)`, DK Thms 8.17/8.18 `(b1)`/`(b2)`, BS2 Thm 5.2 `(b₂)`, BS2 Lemma 5.0 `(c)`,
and reducedness of ordinary cusp-form Hecke algebras `(d)`. -/
def SillimanPillar : Prop :=
  SillimanHMFProp

/-- **Odd-`ℓ` ordinary Hilbert modular Galois representations** on the concrete ordinary cusp-form
Hecke algebra `I.toDatum` (`heckeAlgebraOn ... I.M I.hM` localized at the Eisenstein maximal ideal,
acting on an `ℓ`-ordinary cuspidal submodule `I.M ≤ cuspFormsOverChar S.P k (oddFullLevel S) S.R
(oddFullChar S)` with bijective `U = ∏_{𝔭 ∣ ℓ} U_𝔭`): Taylor (1989) Thm 1, Blasius–Rogawski
(1989), Wiles (1988) Thms 1–2, Skinner–Wiles, Carayol (1986), Casselman (1973), BLGGT, and
DK §8.5–§9.2 (Dasgupta–Kakde (2023)). -/
def OddGaloisPillar : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) (m : ℕ) (I : ConcreteOddHeckeInput S m)
    [Algebra F New.Ω],
    Nonempty (OrdinaryHilbertGaloisRepDatum I.toDatum)

/-- **Dyadic (`ℓ = 2`) ordinary Hilbert modular Galois representations** on the concrete
`2`-ordinary cusp-form Hecke algebra `I.toDatum` (`heckeAlgebraOn ... I.M I.hM` localized at the
Eisenstein maximal ideal, acting on a `2`-ordinary cuspidal submodule `I.M ≤ cuspFormsOverChar P k
(wkLevel 𝔠 D.T ∅ .one) R ψ` with bijective `U = ∏_{𝔭 ∈ D.S} U_𝔭`): BLGHT (2011) Thm 1.1,
Caraiani (2012) Thm 1.1/1.2, BLGGT (2014) Thm A & Cor. 1.2, Sen (1973), Colmez–Fontaine (2000),
Casselman (1973), and BS2 §6 (`BS2 L458–491`). -/
def DyadicGaloisPillar : Prop :=
  ∀ (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (I : ConcreteDyadicHeckeInput D Θ_sharp) [Algebra F New.Ω],
    Nonempty (DyadicGaloisRepDatum I.toDatum)

/-- **Phase II Pillar 2 (`GaloisPillar`)**: ordinary Hilbert modular Galois representations for
concrete ordinary cusp-form Hecke algebras, in both the odd-`ℓ` and dyadic (`ℓ = 2`) regimes. -/
def GaloisPillar : Prop :=
  OddGaloisPillar ∧ DyadicGaloisPillar

/-- `SillimanPillar` restricted to an extension-closed base-field class `C`. -/
def SillimanPillarFor (C : BaseFieldClass) : Prop :=
  SillimanHMFFor C

/-- `OddGaloisPillar` restricted to totally real base fields `F` in the class `C`. -/
def OddGaloisPillarFor (C : BaseFieldClass) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (_hC : C.pred F)
    (S : OddHMFSetup ℓ F H) (m : ℕ) (I : ConcreteOddHeckeInput S m)
    [Algebra F New.Ω],
    Nonempty (OrdinaryHilbertGaloisRepDatum I.toDatum)

/-- `DyadicGaloisPillar` restricted to totally real base fields `F` in the class `C`. -/
def DyadicGaloisPillarFor (C : BaseFieldClass) : Prop :=
  ∀ (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (_hC : C.pred F)
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (_hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (I : ConcreteDyadicHeckeInput D Θ_sharp) [Algebra F New.Ω],
    Nonempty (DyadicGaloisRepDatum I.toDatum)

/-- `GaloisPillar` restricted to an extension-closed base-field class `C`. -/
def GaloisPillarFor (C : BaseFieldClass) : Prop :=
  OddGaloisPillarFor C ∧ DyadicGaloisPillarFor C

theorem sillimanPillarFor_all_iff : SillimanPillarFor .all ↔ SillimanPillar :=
  sillimanHMFFor_all_iff

theorem oddGaloisPillarFor_all_iff : OddGaloisPillarFor .all ↔ OddGaloisPillar :=
  ⟨fun h ℓ _ F H _ _ _ _ _ _ _ _ ↦ h ℓ F H trivial,
   fun h ℓ _ F H _ _ _ _ _ _ _ _ _ ↦ h ℓ F H⟩

theorem dyadicGaloisPillarFor_all_iff : DyadicGaloisPillarFor .all ↔ DyadicGaloisPillar :=
  ⟨fun h F H _ _ _ _ _ _ _ _ ↦ h F H trivial,
   fun h F H _ _ _ _ _ _ _ _ _ ↦ h F H⟩

theorem galoisPillarFor_all_iff : GaloisPillarFor .all ↔ GaloisPillar :=
  and_congr oddGaloisPillarFor_all_iff dyadicGaloisPillarFor_all_iff

/-- **Bridge theorem (odd `ℓ`)** restricted to an extension-closed base-field class `C`:
`SillimanPillarFor C` and `GaloisPillarFor C` imply `OrdinaryHilbertGaloisRepFor C`. -/
theorem ordinaryHilbertGaloisRepFor_of_pillars (C : BaseFieldClass)
    (hSill : SillimanPillarFor C) (hGal : GaloisPillarFor C) :
    OrdinaryHilbertGaloisRepFor C := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ hC D Sram hSram O _ _ _ _ _ G' hG'_cop hG'_idx χ hχ_f hχ_odd
    Θ_sharp hΘ hΘ_nu m _
  obtain ⟨P⟩ := (inferInstance : Nonempty (PolarizationData F))
  obtain ⟨𝔠, hadm, h𝔠⟩ := exists_admissible_modulus_exact (F := F) (H := H) Sram
    (fun v hv ↦ by simpa [hSram v] using hv)
  let S : OddHMFSetup ℓ F H :=
    { D := D
      Sram := Sram
      hSram := hSram
      O := O
      finiteO := inferInstance
      G' := G'
      hG'_coprime := hG'_cop
      hG'_index := hG'_idx
      χ := χ
      hχ_faithful := hχ_f
      hχ_odd := hχ_odd
      Θ_sharp := Θ_sharp
      hΘ := hΘ
      P := P
      𝔠 := 𝔠
      hadm := hadm
      h𝔠 := fun v hv ↦ (h𝔠 v).mp hv }
  obtain ⟨I⟩ := exists_concreteOddHeckeInput_of_sillimanFor C hC S h𝔠 hΘ_nu hSill m
  exact ⟨I.toDatum, hGal.1 ℓ F H hC S m I⟩

/-- **Bridge theorem (odd `ℓ`)**: the two independent Phase II pillars imply Contract `#5`
(`OrdinaryHilbertGaloisRepProp`). -/
theorem ordinaryHilbertGaloisRepProp_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    OrdinaryHilbertGaloisRepProp :=
  ordinaryHilbertGaloisRepFor_all_iff.mp <|
    ordinaryHilbertGaloisRepFor_of_pillars .all
      (sillimanPillarFor_all_iff.mpr hSill) (galoisPillarFor_all_iff.mpr hGal)

/-- **Bridge theorem (dyadic `ℓ = 2`)** restricted to an extension-closed base-field class `C`:
`SillimanPillarFor C` and `GaloisPillarFor C` imply `DyadicGaloisRepFor C`. -/
theorem dyadicGaloisRepFor_of_pillars (C : BaseFieldClass)
    (hSill : SillimanPillarFor C) (hGal : GaloisPillarFor C) :
    DyadicGaloisRepFor C := by
  intro F H _ _ _ _ _ _ _ _ hC D Θ_sharp hΘ _
  obtain ⟨x₀, hx₀_eq, hx₀_nzd⟩ := hSill.2.2.2.2.1 F H hC D Θ_sharp hΘ
  by_cases hunit : IsUnit x₀
  · exact Or.inl ⟨x₀, hx₀_eq, hunit⟩
  · obtain ⟨I⟩ :=
      exists_concreteDyadicHeckeInput_of_sillimanFor C hC D Θ_sharp hΘ hx₀_eq hx₀_nzd hunit hSill
    exact Or.inr ⟨I.toDatum, hGal.2 F H hC D Θ_sharp hΘ I⟩

/-- **Bridge theorem (dyadic `ℓ = 2`)**: the two independent Phase II pillars imply Contract `#5₂`
(`DyadicGaloisRepProp`). -/
theorem dyadicGaloisRepProp_of_pillars (hSill : SillimanPillar) (hGal : GaloisPillar) :
    DyadicGaloisRepProp :=
  dyadicGaloisRepFor_all_iff.mp <|
    dyadicGaloisRepFor_of_pillars .all
      (sillimanPillarFor_all_iff.mpr hSill) (galoisPillarFor_all_iff.mpr hGal)

end Lib.BrumerStark
