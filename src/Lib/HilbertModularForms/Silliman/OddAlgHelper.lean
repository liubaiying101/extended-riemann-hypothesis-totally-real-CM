module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.RingBridge
import Lib.HilbertModularForms.Silliman.DyadicHiAlgHelper
import Lib.HilbertModularForms.Silliman.PIDRetraction
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Component
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Odd-`ℓ` Trivial-Zero-Free Group-Ring Base Change, Retraction & Character-Ring Equivalence
Shared algebraic infrastructure for `OddCase2Proof` and `OddCase1Proof`:
`OddHMFSetup.extendO`, `oddRBaseChange`, `exists_oddR_retraction`, `oddChars`,
`oddREquivCharGroupRing`, `oddR_theta_mem_nonZeroDivisors`, and `oddJointEvalK_injective`.
-/
@[expose] public section
noncomputable section
namespace Lib.HilbertModularForms.Silliman

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory Lib.BrumerStark Lib.BrumerStark.ClassNumber
open scoped MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

/-! ### 1. DVR Extension & `OddHMFSetup.extendO` -/

section ExtendO

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Any `ℤ_[p]`-algebra map between finite `ℤ_[p]`-DVRs is injective. -/
theorem algebraMap_dvr_injective {p : ℕ} [Fact p.Prime] (O O' : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[p] O']
    [Module.Finite ℤ_[p] O'] [Algebra O O'] [IsScalarTower ℤ_[p] O O'] :
    Function.Injective (algebraMap O O') := by
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := p) O'
  let φ' : O' →+* ℂ :=
    eℂ.toRingHom.comp ((algebraMap (FractionRing O') _).comp (algebraMap O' (FractionRing O')))
  have hcomp : Function.Injective (φ'.comp (algebraMap O O')) :=
    ringHom_dvr_complex_injective (p := p) (φ'.comp (algebraMap O O'))
  exact fun a b hab ↦ hcomp (by change φ' (algebraMap O O' a) = φ' (algebraMap O O' b); rw [hab])

/-- Extend an `OddHMFSetup` to a finite `ℤ_[ℓ]`-DVR `O'` over `S.O`. -/
abbrev _root_.Lib.BrumerStark.OddHMFSetup.extendO (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] : OddHMFSetup ℓ F H where
  D := S.D
  Sram := S.Sram
  hSram := S.hSram
  O := O'
  finiteO := inferInstance
  G' := S.G'
  hG'_coprime := S.hG'_coprime
  hG'_index := S.hG'_index
  χ := (Units.map (algebraMap S.O O').toMonoidHom).comp S.χ
  hχ_faithful := fun a b hab ↦ S.hχ_faithful <| Units.ext <|
    have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
    algebraMap_dvr_injective (p := ℓ) S.O O' (congrArg Units.val hab)
  hχ_odd := fun g hg ↦ Units.ext <| by
    change algebraMap S.O O' (S.χ g : S.O) = -1
    rw [S.hχ_odd g hg]; simp
  Θ_sharp := S.Θ_sharp
  hΘ := S.hΘ
  P := S.P
  𝔠 := S.𝔠
  hadm := S.hadm
  h𝔠 := S.h𝔠

/-- Base change `chiComponent S.O G S.G' S.χ →+* chiComponent O' G S.G' (S.extendO O').χ`. -/
def chiComponentBaseChange (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] :
    chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ →+*
      chiComponent O' (H ≃ₐ[F] H) S.G' (S.extendO O').χ :=
  let G := H ≃ₐ[F] H
  let ιM : MonoidAlgebra S.O G →+* MonoidAlgebra O' G :=
    MonoidAlgebra.mapRingHom G (algebraMap S.O O')
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp ιM) fun a ha ↦ by
    change Ideal.Quotient.mk _ (ιM a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Submodule.span_induction (p := fun x _ ↦ ιM x ∈ chiComponentIdeal O' G S.G' (S.extendO O').χ)
      (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Ideal.add_mem _ h1 h2)
      (fun r _ _ h1 ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h1) ha
    rcases hx with ⟨g, rfl⟩
    change MonoidAlgebra.mapRingHom G (algebraMap S.O O')
      (MonoidAlgebra.single (g : G) (1 : S.O) - MonoidAlgebra.single (1 : G) (S.χ g : S.O)) ∈ _
    rw [map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]
    exact Ideal.subset_span ⟨g, rfl⟩

theorem chiComponentBaseChange_mk (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] (z : MonoidAlgebra S.O (H ≃ₐ[F] H)) :
    chiComponentBaseChange S O' (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap S.O O') z) := rfl

/-- Canonical base change `S.R →+* (S.extendO O').R`. -/
def oddRBaseChange (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] : S.R →+* (S.extendO O').R :=
  let G := H ≃ₐ[F] H
  let θ : chiComponent S.O G S.G' S.χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  let θ' : chiComponent O' G S.G' (S.extendO O').χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  have hθ : chiComponentBaseChange S O' θ = θ' := by
    change chiComponentBaseChange S O' (Ideal.Quotient.mk _
      (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) S.Θ_sharp)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom O') S.Θ_sharp)
    rw [chiComponentBaseChange_mk]; congr 1
    change ((MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap S.O O')).comp
      (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O))) S.Θ_sharp = _
    rw [← MonoidAlgebra.mapRingHom_comp]
    exact congrArg (fun f ↦ MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) f S.Θ_sharp) (RingHom.ext_int _ _)
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (chiComponentBaseChange S O')) fun x hx ↦ by
    change Ideal.Quotient.mk _ (chiComponentBaseChange S O' x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx' : θ * x = 0 := hx
    change θ' * chiComponentBaseChange S O' x = 0
    rw [← hθ, ← map_mul, hx', map_zero]

theorem oddRBaseChange_algebraMap (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    oddRBaseChange S O' (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (S.extendO O').R z := by
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk _
    (((MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap S.O O')).comp
      (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O))) z)) =
    Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom O') z))
  congr 2; rw [← MonoidAlgebra.mapRingHom_comp]
  exact congrArg (fun f ↦ MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) f z) (RingHom.ext_int _ _)

theorem oddRBaseChange_theta (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] :
    oddRBaseChange S O' S.Θ = (S.extendO O').Θ :=
  oddRBaseChange_algebraMap S O' S.Θ_sharp

/-- Existence of an `S.R`-linear retraction `(S.extendO O').R →+ S.R` sending `1 ↦ 1`. -/
theorem exists_oddR_retraction (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] :
    ∃ π : (S.extendO O').R →+ S.R,
      (∀ (r : S.R) (x : (S.extendO O').R), π (oddRBaseChange S O' r * x) = r * π x) ∧
      π 1 = 1 := by
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : Module.Finite S.O O' := Module.Finite.of_restrictScalars_finite ℤ_[ℓ] S.O O'
  obtain ⟨πO, _, hπO1⟩ := exists_pid_retraction (O := S.O) (O' := O')
    (algebraMap_dvr_injective (p := ℓ) S.O O')
  let G := H ≃ₐ[F] H
  let ιG : MonoidAlgebra S.O G →+* MonoidAlgebra O' G :=
    MonoidAlgebra.mapRingHom G (algebraMap S.O O')
  let πM : MonoidAlgebra O' G →+ MonoidAlgebra S.O G :=
    { toFun := fun x ↦ MonoidAlgebra.ofCoeff (x.coeff.mapRange πO (map_zero _))
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [Finsupp.mapRange_add] }
  have hπM_single (g : G) (a : O') : πM (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πO a) := by
    ext h; simp [πM, Finsupp.mapRange_single]
  have hπM_mul (r : MonoidAlgebra S.O G) (x : MonoidAlgebra O' G) : πM (ιG r * x) = r * πM x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_mul, hr₁, hr₂]
    | single g a =>
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => simp only [mul_add, map_add, hx₁, hx₂]
      | single h c =>
        simp only [ιG, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, hπM_single]
        congr 1; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let πChi : chiComponent O' G S.G' (S.extendO O').χ →+ chiComponent S.O G S.G' S.χ :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp πM) fun x hx ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, Ideal.Quotient.eq_zero_iff_mem]
      have hmem : ∀ z ∈ chiComponentIdeal O' G S.G' (S.extendO O').χ,
          ∀ w : MonoidAlgebra O' G, πM (w * z) ∈ chiComponentIdeal S.O G S.G' S.χ := by
        intro z hz
        refine Submodule.span_induction
          (p := fun z _ ↦ ∀ w : MonoidAlgebra O' G, πM (w * z) ∈ chiComponentIdeal S.O G S.G' S.χ)
          (fun u hu w ↦ ?_) (fun _ ↦ by simp)
          (fun _ _ _ _ ha hb w ↦ by rw [mul_add, map_add]; exact Ideal.add_mem _ (ha w) (hb w))
          (fun s _ _ ha w ↦ by rw [smul_eq_mul, ← mul_assoc]; exact ha (w * s)) hz
        rcases hu with ⟨g, rfl⟩
        have hgen : MonoidAlgebra.single (g : G) (1 : O') -
            MonoidAlgebra.single (1 : G) ((S.extendO O').χ g : O') =
            ιG (MonoidAlgebra.single (g : G) (1 : S.O) - MonoidAlgebra.single (1 : G) (S.χ g : S.O)) := by
          simp [ιG, map_sub, MonoidAlgebra.mapRingHom_single]
        dsimp only; rw [hgen, mul_comm w, hπM_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨g, rfl⟩)
      simpa using hmem x hx 1
  have hπChi_mul (r : chiComponent S.O G S.G' S.χ) (x : chiComponent O' G S.G' (S.extendO O').χ) :
      πChi (chiComponentBaseChange S O' r * x) = r * πChi x := by
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [chiComponentBaseChange_mk, ← map_mul]
    change Ideal.Quotient.mk _ (πM (ιG r' * x')) = Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πM x')
    rw [hπM_mul, map_mul]
  let θ : chiComponent S.O G S.G' S.χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  let θ' : chiComponent O' G S.G' (S.extendO O').χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  have hθ : chiComponentBaseChange S O' θ = θ' := by
    change chiComponentBaseChange S O' (Ideal.Quotient.mk _
      (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) S.Θ_sharp)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom O') S.Θ_sharp)
    rw [chiComponentBaseChange_mk]; congr 1
    change ((MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap S.O O')).comp
      (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O))) S.Θ_sharp = _
    rw [← MonoidAlgebra.mapRingHom_comp]
    exact congrArg (fun f ↦ MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) f S.Θ_sharp) (RingHom.ext_int _ _)
  let πR : (S.extendO O').R →+ S.R :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp πChi) fun x hx ↦ by
      change θ' * x = 0 at hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, Ideal.Quotient.eq_zero_iff_mem]
      change θ * πChi x = 0; rw [← hπChi_mul, hθ, hx, map_zero]
  refine ⟨πR, fun r x ↦ ?_, ?_⟩
  · obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (πChi (chiComponentBaseChange S O' r' * x')) =
      Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πChi x')
    rw [hπChi_mul, map_mul]
  · have hπM1 : πM 1 = 1 := by
      rw [show (1 : MonoidAlgebra O' G) = MonoidAlgebra.single (1 : G) (1 : O') from
        MonoidAlgebra.one_def, hπM_single, hπO1, ← MonoidAlgebra.one_def]
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (πM 1)) = 1
    rw [hπM1, map_one, map_one]

theorem oddRBaseChange_injective (S : OddHMFSetup ℓ F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O'] :
    Function.Injective (oddRBaseChange S O') := by
  obtain ⟨π, hπ_mul, hπ1⟩ := exists_oddR_retraction S O'
  intro a b hab
  have h (r : S.R) : π (oddRBaseChange S O' r) = r := by
    rw [← mul_one (oddRBaseChange S O' r), hπ_mul, hπ1, mul_one]
  rw [← h a, hab, h b]

end ExtendO

/-! ### 2. Character-group-ring equivalence `S.R ≃ₐ[S.O] (oddChars S).charGroupRing` -/

section OddChars

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- The set `Ψ` of characters of `Gal(H/F)` extending `S.χ` on which `S.Θ_sharp` does not vanish. -/
def oddChars (S : OddHMFSetup ℓ F H) : Set ((H ≃ₐ[F] H) →* S.Oˣ) :=
  { χ | χ.comp S.G'.subtype = S.χ ∧
    χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) S.Θ_sharp) ≠ 0 }

instance oddChars_finite (S : OddHMFSetup ℓ F H) : Finite (oddChars S) := by
  have : Finite ((H ≃ₐ[F] H) →* S.Oˣ) := finite_monoidHom_units_of_domain
  exact Subtype.finite

theorem oddChars_odd (S : OddHMFSetup ℓ F H) {χ : (H ≃ₐ[F] H) →* S.Oˣ} (hχ : χ ∈ oddChars S) :
    χ (cmConjAut F H) = -1 := by
  have hcG' : cmConjAut F H ∈ S.G' := Ribet.cmConjAut_mem_G' S.D.hℓ_odd S.hG'_index
  exact (DFunLike.congr_fun hχ.1 ⟨cmConjAut F H, hcG'⟩).trans (S.hχ_odd ⟨cmConjAut F H, hcG'⟩ rfl)

/-- Canonical surjection `S.R →ₐ[S.O] (oddChars S).charGroupRing`. -/
def oddRToCharGroupRing (S : OddHMFSetup ℓ F H) : S.R →ₐ[S.O] (oddChars S).charGroupRing :=
  let G := H ≃ₐ[F] H
  let toChi : chiComponent S.O G S.G' S.χ →ₐ[S.O] (oddChars S).charGroupRing :=
    Ideal.Quotient.liftₐ _ (Set.charGroupRing.proj (oddChars S)) fun a ha ↦ by
      refine Submodule.span_induction
        (p := fun x _ ↦ Set.charGroupRing.proj (oddChars S) x = 0)
        (fun x hx ↦ ?_) (map_zero _) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
        (fun r _ _ h1 ↦ by rw [smul_eq_mul, map_mul, h1, mul_zero]) ha
      rcases hx with ⟨g, rfl⟩
      apply Set.charGroupRing.ext; intro ⟨χ, hχ⟩
      rw [Set.charGroupRing.coe_proj_apply, map_sub]
      have hg : χ g = S.χ g := DFunLike.congr_fun hχ.1 g
      simp [MonoidHom.charEval, hg]
  let θ : chiComponent S.O G S.G' S.χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  Ideal.Quotient.liftₐ _ toChi fun x hx ↦ by
    have hx' : θ * x = 0 := hx
    apply Set.charGroupRing.ext; intro ⟨χ, hχ⟩
    have hmul : (toChi θ : oddChars S → S.O) ⟨χ, hχ⟩ * (toChi x : oddChars S → S.O) ⟨χ, hχ⟩ = 0 :=
      congrArg (fun u : (oddChars S).charGroupRing ↦ (u : oddChars S → S.O) ⟨χ, hχ⟩)
        (by rw [← map_mul, hx', map_zero] : toChi θ * toChi x = 0)
    have hθ_ev : (toChi θ : oddChars S → S.O) ⟨χ, hχ⟩ =
        χ.charEval (MonoidAlgebra.mapRingHom G (Int.castRingHom S.O) S.Θ_sharp) :=
      Set.charGroupRing.coe_proj_apply _ ⟨χ, hχ⟩
    rw [hθ_ev] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hχ.2

theorem oddRToCharGroupRing_surjective (S : OddHMFSetup ℓ F H) :
    Function.Surjective (oddRToCharGroupRing S) := fun y ↦ by
  obtain ⟨z, rfl⟩ := Set.charGroupRing.proj_surjective (oddChars S) y
  exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ z), rfl⟩

theorem oddRToCharGroupRing_injective (S : OddHMFSetup ℓ F H) {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) :
    Function.Injective (oddRToCharGroupRing S) := by
  let G := H ≃ₐ[F] H
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype S.G' := Fintype.ofFinite S.G'
  have hexp_dvd : Monoid.exponent G ∣ Nat.card G :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have _ : HasEnoughRootsOfUnity S.O (Nat.card G) := ⟨⟨ω, hω⟩, rootsOfUnity.isCyclic _ _⟩
  have _ : HasEnoughRootsOfUnity S.O (Monoid.exponent G) := HasEnoughRootsOfUnity.of_dvd S.O hexp_dvd
  have hG'_unit : IsUnit (Nat.card S.G' : S.O) := by
    have hndvd : ¬ ℓ ∣ Nat.card S.G' := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd).mp S.hG'_coprime.symm
    simpa using (PadicInt.isUnit_natCast_iff.mpr hndvd).map (algebraMap ℤ_[ℓ] S.O)
  have hker_eq : chiComponentIdeal S.O G S.G' S.χ =
      RingHom.ker (Set.charGroupRing.proj (componentCharSet S.O G S.G' S.χ)).toRingHom :=
    (chiComponentIdeal_eq_span_one_sub_charIdempotent S.G' hG'_unit S.χ).trans
      (Set.charGroupRing.ker_proj_eq_span_one_sub_charIdempotent S.G' hG'_unit S.χ).symm
  rw [injective_iff_map_eq_zero]; intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  change Ideal.Quotient.mk (chiComponentIdeal S.O G S.G' S.χ)
    (MonoidAlgebra.mapRingHom G (Int.castRingHom S.O) S.Θ_sharp) *
    Ideal.Quotient.mk (chiComponentIdeal S.O G S.G' S.χ) z = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hker_eq, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  apply Set.charGroupRing.ext; intro ⟨χ, hχ⟩
  rw [Set.charGroupRing.coe_proj_apply, map_mul]
  by_cases hθ : χ.charEval (MonoidAlgebra.mapRingHom G (Int.castRingHom S.O) S.Θ_sharp) = 0
  · rw [hθ, zero_mul]; rfl
  · have hmem : χ ∈ oddChars S := ⟨hχ, hθ⟩
    have hz0 : χ.charEval z = 0 := by
      rw [← Set.charGroupRing.coe_proj_apply z ⟨χ, hmem⟩]
      exact congrArg (fun u : (oddChars S).charGroupRing ↦ (u : oddChars S → S.O) ⟨χ, hmem⟩) ha
    rw [hz0, mul_zero]; rfl

/-- When `S.O` contains a primitive `#Gal(H/F)`-th root of unity, `oddRToCharGroupRing S` is an
`S.O`-algebra isomorphism `S.R ≃ₐ[S.O] (oddChars S).charGroupRing`. -/
def oddREquivCharGroupRing (S : OddHMFSetup ℓ F H) {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) :
    S.R ≃ₐ[S.O] (oddChars S).charGroupRing :=
  AlgEquiv.ofBijective (oddRToCharGroupRing S)
    ⟨oddRToCharGroupRing_injective S hω, oddRToCharGroupRing_surjective S⟩

theorem oddRToCharGroupRing_algebraMap (S : OddHMFSetup ℓ F H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    oddRToCharGroupRing S (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R z) =
      Set.charGroupRing.proj (oddChars S)
        (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) z) := rfl

theorem oddR_theta_mem_nonZeroDivisors (S : OddHMFSetup ℓ F H) {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) : S.Θ ∈ S.R⁰ := by
  have hcancel : ∀ x : S.R, S.Θ * x = 0 → x = 0 := fun x hx ↦
    oddRToCharGroupRing_injective S hω <| by
      rw [map_zero]; apply Set.charGroupRing.ext; intro ⟨χ, hχ⟩
      have hmul : (oddRToCharGroupRing S S.Θ : oddChars S → S.O) ⟨χ, hχ⟩ *
          (oddRToCharGroupRing S x : oddChars S → S.O) ⟨χ, hχ⟩ = 0 :=
        congrArg (fun u : (oddChars S).charGroupRing ↦ (u : oddChars S → S.O) ⟨χ, hχ⟩)
          (by rw [← map_mul, hx, map_zero] : oddRToCharGroupRing S S.Θ * oddRToCharGroupRing S x = 0)
      have hθ_ev : (oddRToCharGroupRing S S.Θ : oddChars S → S.O) ⟨χ, hχ⟩ =
          χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom S.O) S.Θ_sharp) :=
        Set.charGroupRing.coe_proj_apply _ ⟨χ, hχ⟩
      rw [hθ_ev] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hχ.2
  exact mem_nonZeroDivisors_iff.mpr ⟨hcancel, fun x hx ↦ hcancel x (mul_comm x _ ▸ hx)⟩

/-- Joint evaluation `S.R →ₐ[S.O] (oddChars S → FractionRing S.O)`. -/
def oddJointEvalK (S : OddHMFSetup ℓ F H) :
    S.R →ₐ[S.O] (oddChars S → FractionRing S.O) :=
  AlgHom.pi fun χ ↦ (Algebra.ofId S.O (FractionRing S.O)).comp
    ((Set.charGroupRing.evalAlgHom χ.2).comp (oddRToCharGroupRing S))

theorem oddJointEvalK_injective (S : OddHMFSetup ℓ F H) {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) : Function.Injective (oddJointEvalK S) := by
  intro a b hab
  apply oddRToCharGroupRing_injective S hω
  apply Set.charGroupRing.ext; intro χ
  exact IsFractionRing.injective S.O (FractionRing S.O)
    (by simpa [oddJointEvalK, Set.charGroupRing.evalAlgHom_apply] using congrFun hab χ)

theorem oddChars_nonempty (S : OddHMFSetup ℓ F H) [Nontrivial S.R] {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) : Nonempty (oddChars S) := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have h10 : (1 : S.R) = 0 := oddRToCharGroupRing_injective S hω <|
    Set.charGroupRing.ext fun χ ↦ False.elim (hne.false χ)
  exact one_ne_zero h10

theorem isLocalRing_oddChars_charGroupRing (S : OddHMFSetup ℓ F H) [Nontrivial S.R] {ω : S.O}
    (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) :
    IsLocalRing (oddChars S).charGroupRing := by
  have _ : IsLocalRing S.R := isLocalRing_oddR S
  have _ : Nontrivial (oddChars S).charGroupRing := (oddREquivCharGroupRing S hω).injective.nontrivial
  exact IsLocalRing.of_surjective' (oddRToCharGroupRing S).toRingHom
    (oddRToCharGroupRing_surjective S)

end OddChars

end Lib.HilbertModularForms.Silliman
