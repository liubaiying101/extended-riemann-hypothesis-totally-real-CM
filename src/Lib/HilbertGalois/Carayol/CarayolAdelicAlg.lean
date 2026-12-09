module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Finite-adelic Carayol quaternion algebra `B(𝔸_f) = D ⊗_F 𝔸_{E_d}^f` and its involution

Defines `carayolAdelicAlg D E = ℍ[𝔸_E^f, D.a, D.b]`, `carayolAdelicUnits D E`, local completions
`carayolLocalAlg D E w`, diagonal and local evaluations, `carayolStarAdelic`, and the canonical
inclusions of `Dˣ(𝔸_F^f)` and `𝔸_E^f`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F]

/-- Finite-adelic base change `B(𝔸_f) = D ⊗_F 𝔸_E^f = ℍ[𝔸_E^f, D.a, D.b]`. -/
abbrev carayolAdelicAlg (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] : Type :=
  D.Over ((algebraMap E (New.𝔸f E)).comp (algebraMap F E))

/-- Unit group `B(𝔸_f)ˣ`. -/
abbrev carayolAdelicUnits (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] : Type :=
  (carayolAdelicAlg D E)ˣ

/-- Local completion `B_w = ℍ[E_w, D.a, D.b]` at a finite place `w` of `E`. -/
abbrev carayolLocalAlg (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E]
    (w : New.FinPlace E) : Type :=
  D.Over ((New.evalAt w).comp ((algebraMap E (New.𝔸f E)).comp (algebraMap F E)))

/-- Diagonal embedding `B →+* B(𝔸_f)` induced by `E →+* 𝔸_E^f`. -/
def carayolDiagEmbE (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    carayolAlg D E →+* carayolAdelicAlg D E :=
  quatMap (algebraMap E (New.𝔸f E))

/-- Evaluation `B(𝔸_f) →+* B_w` at a finite place `w` of `E`. -/
def carayolEvalAtE (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E]
    (w : New.FinPlace E) : carayolAdelicAlg D E →+* carayolLocalAlg D E w :=
  quatMap (New.evalAt w)

/-- Central inclusion `𝔸_E^f →+* B(𝔸_f)` sending `e` to `⟨e, 0, 0, 0⟩`. -/
def carayolCMInclAdelic (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    New.𝔸f E →+* carayolAdelicAlg D E where
  toFun e := ⟨e, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Second-kind involution `carayolStarAdelic` on `B(𝔸_f)`. -/
def carayolStarAdelic {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] (x : carayolAdelicAlg D E) : carayolAdelicAlg D E :=
  ⟨star x.re, -star x.imI, -star x.imJ, -star x.imK⟩

theorem finAdeleIncl_algebraMap_eq (E : Type) [Field E] [NumberField E] [Algebra F E] (c : F) :
    New.finAdeleIncl F E (algebraMap F (New.𝔸f F) c) =
      ((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) c :=
  New.adeleMap_algebraMap (algebraMap F E) c

theorem carayolQuatInclRing_mul (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E]
    (x y : D.AdelicRing) :
    (⟨New.finAdeleIncl F E (x * y).re, New.finAdeleIncl F E (x * y).imI,
      New.finAdeleIncl F E (x * y).imJ, New.finAdeleIncl F E (x * y).imK⟩ : carayolAdelicAlg D E) =
    (⟨New.finAdeleIncl F E x.re, New.finAdeleIncl F E x.imI,
      New.finAdeleIncl F E x.imJ, New.finAdeleIncl F E x.imK⟩ : carayolAdelicAlg D E) *
    ⟨New.finAdeleIncl F E y.re, New.finAdeleIncl F E y.imI,
      New.finAdeleIncl F E y.imJ, New.finAdeleIncl F E y.imK⟩ := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

/-- Canonical ring inclusion `D(𝔸_F^f) →+* B(𝔸_f)` induced by `New.finAdeleIncl F E`. -/
def carayolQuatInclRing (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    D.AdelicRing →+* carayolAdelicAlg D E where
  toFun x := ⟨New.finAdeleIncl F E x.re, New.finAdeleIncl F E x.imI,
    New.finAdeleIncl F E x.imJ, New.finAdeleIncl F E x.imK⟩
  map_one' := by ext <;> simp
  map_mul' := carayolQuatInclRing_mul D E
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Canonical group inclusion `Dˣ(𝔸_F^f) →* B(𝔸_f)ˣ`. -/
def carayolQuatInclAdelic (D : QuatAlg F) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    D.QuatAdelic →* carayolAdelicUnits D E :=
  Units.map (carayolQuatInclRing D E).toMonoidHom

theorem carayolStarAdelic_involutive {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] (x : carayolAdelicAlg D E) :
    carayolStarAdelic (carayolStarAdelic x) = x := by
  let _ := ‹NumberField F›
  rcases x with ⟨_, _, _, _⟩
  exact QuaternionAlgebra.ext (star_star _) (by simp [carayolStarAdelic])
    (by simp [carayolStarAdelic]) (by simp [carayolStarAdelic])

theorem carayolStarAdelic_mul {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra F E] (hF : ∀ c : F, star (algebraMap F E c) = algebraMap F E c)
    (x y : carayolAdelicAlg D E) :
    carayolStarAdelic (x * y) = carayolStarAdelic y * carayolStarAdelic x := by
  let _ := ‹NumberField F›
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolStarAdelic, hF] <;> ring

theorem carayolStarAdelic_diagEmbE {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] (x : carayolAlg D E) :
    carayolStarAdelic (carayolDiagEmbE D E x) = carayolDiagEmbE D E (carayolStar x) := by
  let _ := ‹NumberField F›
  rcases x with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolStarAdelic, carayolDiagEmbE, quatMap, carayolStar, New.star_algebraMap_finAdele]

theorem carayolDiagEmbE_injective (D : QuatAlg F) (E : Type) [Field E] [NumberField E]
    [Algebra F E] : Function.Injective (carayolDiagEmbE D E) := by
  let _ := ‹NumberField F›
  obtain ⟨w⟩ : Nonempty (New.FinPlace E) :=
    (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
      (RingOfIntegers.not_isField E)).nonempty
  have : Nontrivial (New.𝔸f E) := (New.evalAt w).domain_nontrivial
  intro x y h
  have hinj : Function.Injective (algebraMap E (New.𝔸f E)) := RingHom.injective _
  exact QuaternionAlgebra.ext
    (hinj (congrArg QuaternionAlgebra.re h))
    (hinj (congrArg QuaternionAlgebra.imI h))
    (hinj (congrArg QuaternionAlgebra.imJ h))
    (hinj (congrArg QuaternionAlgebra.imK h))

theorem carayolStarAdelic_cmIncl {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] (e : New.𝔸f E) :
    carayolStarAdelic (carayolCMInclAdelic D E e) = carayolCMInclAdelic D E (star e) := by
  let _ := ‹NumberField F›
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolStarAdelic, carayolCMInclAdelic]

theorem carayolStarAdelic_quatIncl {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] (hF : ∀ c : F, star (algebraMap F E c) = algebraMap F E c)
    (x : D.AdelicRing) :
    carayolStarAdelic (carayolQuatInclRing D E x) = carayolQuatInclRing D E (star x) := by
  have hstar : ∀ a : New.𝔸f F, star (New.finAdeleIncl F E a) = New.finAdeleIncl F E a := by
    refine New.denseRange_algebraMap_finAdele.eq fun c : F ↦ ?_
    rw [finAdeleIncl_algebraMap_eq, RingHom.comp_apply, New.star_algebraMap_finAdele, hF c]
  rcases x with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolStarAdelic, carayolQuatInclRing, hstar]

theorem continuous_carayolStarAdelic (D : QuatAlg F) (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] : Continuous (carayolStarAdelic (D := D) (E := E)) := by
  let _ := ‹NumberField F›
  have h : Continuous (QuaternionAlgebra.equivTuple
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) :
      carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa [Function.comp_def, carayolStarAdelic, QuaternionAlgebra.equivTuple] using
      ((continuous_apply 0).comp h).star
  · simpa [Function.comp_def, carayolStarAdelic, QuaternionAlgebra.equivTuple] using
      ((continuous_apply 1).comp h).star.neg
  · simpa [Function.comp_def, carayolStarAdelic, QuaternionAlgebra.equivTuple] using
      ((continuous_apply 2).comp h).star.neg
  · simpa [Function.comp_def, carayolStarAdelic, QuaternionAlgebra.equivTuple] using
      ((continuous_apply 3).comp h).star.neg

theorem continuous_carayolAdelicAlg_mul (D : QuatAlg F) (E : Type) [Field E] [NumberField E]
    [Algebra F E] : Continuous (fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.1 * p.2) := by
  let _ := ‹NumberField F›
  have h : Continuous (QuaternionAlgebra.equivTuple
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) :
      carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  have h0 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.1.re :=
    (continuous_apply 0).comp (h.comp continuous_fst)
  have h1 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.1.imI :=
    (continuous_apply 1).comp (h.comp continuous_fst)
  have h2 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.1.imJ :=
    (continuous_apply 2).comp (h.comp continuous_fst)
  have h3 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.1.imK :=
    (continuous_apply 3).comp (h.comp continuous_fst)
  have k0 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.2.re :=
    (continuous_apply 0).comp (h.comp continuous_snd)
  have k1 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.2.imI :=
    (continuous_apply 1).comp (h.comp continuous_snd)
  have k2 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.2.imJ :=
    (continuous_apply 2).comp (h.comp continuous_snd)
  have k3 : Continuous fun p : carayolAdelicAlg D E × carayolAdelicAlg D E ↦ p.2.imK :=
    (continuous_apply 3).comp (h.comp continuous_snd)
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp [Function.comp_def, QuaternionAlgebra.equivTuple] <;> fun_prop

end Lib.HilbertGalois.Carayol
