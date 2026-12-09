module

public import Lib.ClassField.Places.ValuationSubrings
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.Tactic.TypeStar

/-!
# Zero-`sorry` `ℓ`-adic model definitions for definite quaternionic modular forms

Defines `QuatWeightIdx`, `quatPadicEmb`, `quatPadicSplitAdelic`, `quatPadicComponent`,
`quatPadicWeightMatrix`, and `quatPadicModel`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Index type for `QuatWeightSpace F w`. -/
abbrev QuatWeightIdx (F : Type*) [Field F] (w : QuatWeight F) : Type _ :=
  ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)

/-- `ℓ`-adic embedding `F →+* PadicAlgCl ℓ` induced by `τ : InfinitePlace F` and `New.ιℓ`. -/
def quatPadicEmb (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ] (τ : InfinitePlace F) :
    F →+* PadicAlgCl ℓ :=
  New.ιℓ.toRingHom.comp τ.embedding

/-- Adelic ring homomorphism `D.AdelicRing →+* M₂(PadicAlgCl ℓ)` agreeing with `New.ιℓ ∘ quatComplexSplit`
on `D.Carrier` via `New.adeleExtension (quatPadicEmb ℓ τ)`. -/
def quatPadicSplitAdelic (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (τ : InfinitePlace F) :
    D.AdelicRing →+* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) :=
  let f : New.𝔸f F →+* PadicAlgCl ℓ := New.adeleExtension (quatPadicEmb ℓ τ)
  let s : PadicAlgCl ℓ :=
    New.ιℓ ((IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose)
  let b : PadicAlgCl ℓ := quatPadicEmb ℓ τ D.b
  have ha : f (algebraMap F (New.𝔸f F) D.a) = s ^ 2 := by
    rw [New.adeleExtension_algebraMap]
    change New.ιℓ (τ.embedding D.a) = (New.ιℓ _) ^ 2
    rw [← map_pow, (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec]
  have hb : f (algebraMap F (New.𝔸f F) D.b) = b :=
    New.adeleExtension_algebraMap (quatPadicEmb ℓ τ) D.b
  { toFun x := !![f x.re + s * f x.imI, b * (f x.imJ + s * f x.imK);
                  f x.imJ - s * f x.imK, f x.re - s * f x.imI]
    map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    map_mul' x y := by
      rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]; ring) }

/-- Continuous homomorphism `Dˣ(𝔸_F^f) →* GL₂(PadicAlgCl ℓ)` reading the `v_τ`-component of `g`
in the `τ`-splitting matching `New.ιℓ ∘ D.toGL2Complex τ`. -/
def quatPadicComponent (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (τ : InfinitePlace F) : D.QuatAdelic →* GL (Fin 2) (PadicAlgCl ℓ) :=
  Units.map (quatPadicSplitAdelic D ℓ τ).toMonoidHom

/-- `ℓ`-adic weight matrix `⨂_τ (det^{w.detPow τ} · Sym^{w.k τ - 2}(M τ))`. -/
def quatPadicWeightMatrix (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F)
    (M : ∀ _ : InfinitePlace F, GL (Fin 2) (PadicAlgCl ℓ)) :
    Matrix (QuatWeightIdx F w) (QuatWeightIdx F w) (PadicAlgCl ℓ) :=
  fun idx idx' ↦
    (∏ τ : InfinitePlace F, ((M τ).det.val) ^ w.detPow τ) *
      ∏ τ : InfinitePlace F, symMatrix (w.k τ - 2) (M τ).val (idx τ) (idx' τ)

/-- Projected `ℓ`-adic model `g ↦ M · ρ_w(z(g))⁻¹ · ιℓ(f g)` of `f : DefiniteQuatFn D w`. -/
def quatPadicModel (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w₀ w : QuatWeight F) (M : Matrix (QuatWeightIdx F w₀) (QuatWeightIdx F w) (PadicAlgCl ℓ))
    (f : DefiniteQuatFn D w) : D.QuatAdelic × QuatWeightIdx F w₀ → PadicAlgCl ℓ :=
  fun x ↦
    (M *ᵥ quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ x.1)⁻¹) *ᵥ
      fun i ↦ New.ιℓ (f x.1 i)) x.2

end Lib.HilbertGalois
