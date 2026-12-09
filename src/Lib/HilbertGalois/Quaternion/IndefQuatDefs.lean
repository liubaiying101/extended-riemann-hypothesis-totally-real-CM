module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
import Mathlib.Tactic.TypeStar

/-!
# Core zero-`sorry` definitions for indefinite Shimura-curve quaternionic forms

Defines `indefDoubleCosetSetoid`, `IndefDoubleCoset`, `indefCosetStab`, `indefWeightDiag`,
`indefWeightInner`, `indefConvOp`, `indefConvLin`, `IndefQuatFormsChar`, and `IsIndefElliptic`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped Quaternion Matrix nonZeroDivisors NumberField ComplexConjugate

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Setoid for the indefinite double-coset quotient `Dˣ(F)_+ \ Dˣ(𝔸_F^f) / K`. -/
def indefDoubleCosetSetoid (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    Setoid D.QuatAdelic where
  r g₁ g₂ := ∃ (γ : D.plusGroup τ₀) (u : K), g₂ = D.diagEmb γ.1 * g₁ * (u : D.QuatAdelic)
  iseqv :=
    ⟨fun g ↦ ⟨1, 1, by simp⟩,
     fun ⟨γ, u, h⟩ ↦ ⟨γ⁻¹, u⁻¹, by rw [h, Subgroup.coe_inv, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨γ₁, u₁, h₁⟩ ⟨γ₂, u₂, h₂⟩ ↦ ⟨γ₂ * γ₁, u₁ * u₂, by
       rw [h₂, h₁, Subgroup.coe_mul, map_mul, Subgroup.coe_mul]; group⟩⟩

/-- Indefinite double-coset space `Dˣ(F)_+ \ Dˣ(𝔸_F^f) / K`. -/
abbrev IndefDoubleCoset (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    Type _ :=
  Quotient (indefDoubleCosetSetoid D τ₀ K)

/-- Arithmetic Fuchsian group `Γ_g = Dˣ(F)_+ ∩ g K g⁻¹`. -/
def QuatAlg.indefCosetStab (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) : Subgroup (D.plusGroup τ₀) :=
  (K.map (MulAut.conj g).toMonoidHom).comap (D.diagEmb.comp (D.plusGroup τ₀).subtype)

/-- Explicit diagonal Hermitian weights and inner product on `IndefWeightSpace F τ₀ w`. -/
def indefWeightDiag (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (idx : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) : ℝ :=
  ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
    ((Nat.choose (w.k τ.1 - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ (idx τ).1)

def indefWeightInner (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (u v : IndefWeightSpace F τ₀ w) : ℂ :=
  ∑ idx : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
    (indefWeightDiag D τ₀ w idx : ℂ) * conj (u idx) * v idx

/-- Convolution action `(φ · f)(z, g) = ∑_{q ∈ Dˣ(𝔸ᶠ)/K} φ(q.out) • f(z, g * q.out)` on
indefinite quaternionic forms and its linear map. -/
def indefConvOp (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ) (f : IndefQuatFn D τ₀ w) :
    IndefQuatFn D τ₀ w :=
  fun z g ↦ ∑' q : D.QuatAdelic ⧸ K, φ q.out • f z (g * q.out)

def indefConvLin (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    IndefQuatFn D τ₀ w →ₗ[ℂ] IndefQuatFn D τ₀ w where
  toFun := indefConvOp D τ₀ w K φ
  map_add' f₁ f₂ := by
    ext z g idx
    have hs (f : IndefQuatFn D τ₀ w) :
        Summable (fun q : D.QuatAdelic ⧸ K ↦ φ q.out • f z (g * q.out)) :=
      summable_of_ne_finset_zero (s := hφ.2.2.toFinset) fun q hq ↦ by
        simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
    simpa [indefConvOp, smul_add] using congrFun (Summable.tsum_add (hs f₁) (hs f₂)) idx
  map_smul' c f := by
    ext z g idx
    have hfin : ∑' q : D.QuatAdelic ⧸ K, φ q.out • (c • f z (g * q.out)) =
        c • ∑' q : D.QuatAdelic ⧸ K, φ q.out • f z (g * q.out) := by
      rw [tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
            simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
          tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
            simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq],
          Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    simpa [indefConvOp] using congrFun hfin idx

/-- Right translation on `IndefQuatFn D τ₀ w` acting pointwise in `z : UpperHalfPlane`. -/
def indefRightTranslate (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (h : D.QuatAdelic) : IndefQuatFn D τ₀ w →ₗ[ℂ] IndefQuatFn D τ₀ w where
  toFun f z := quatRightTranslate h (f z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `ψ`-isotypic indefinite quaternionic modular forms `S_k(Dˣ, K₁(𝔫), ψ)`. -/
def IndefQuatFormsChar (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    Submodule ℂ (IndefQuatFn D τ₀ (QuatWeight.parallel k)) :=
  IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫) ⊓
    ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      LinearMap.ker
        (indefRightTranslate D τ₀ (QuatWeight.parallel k)
            (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞))) -
          ((((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ (2 - (k : ℤ)) : ℝ) : ℂ) *
            (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ)) • LinearMap.id)

/-- Predicate that `δ ∈ Dˣ(F)` is elliptic at the split infinite place `τ₀`. -/
def IsIndefElliptic (D : QuatAlg F) (τ₀ : InfinitePlace F) (δ : D.Carrierˣ) : Prop :=
  (realEmb τ₀ (D.trd δ.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd δ.val)

end Lib.HilbertGalois
