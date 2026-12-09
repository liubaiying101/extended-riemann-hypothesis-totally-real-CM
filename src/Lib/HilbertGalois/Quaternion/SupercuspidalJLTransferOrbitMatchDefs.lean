module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferProduct
import Mathlib.Tactic.TypeStar

/-!
# Shared definitions for the supercuspidal orbital-match assembly

Defines the local stabilizer subgroups `sjlU`, the local image `sjlLocImage`, the elliptic index
constant `sjlKappa`, the away/local embeddings `awayEmb`, `locEmbDiv`, `locEmbGL`, the local
centralizers `glCent`, `divCent`, and the normalizing constant `sjlDivConst`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

/-- Local stabilizer `T_loc ∩ g K₂ g⁻¹` as a subgroup of `T_loc`. -/
abbrev sjlU {G₂ : Type*} [Group G₂] (T_loc K₂ : Subgroup G₂) (g : G₂) : Subgroup T_loc :=
  (K₂.map (MulAut.conj g).toMonoidHom).comap T_loc.subtype

/-- Image in `T_loc` of a subgroup `L ≤ H` along `ι₂ : H →* G₂`. -/
def sjlLocImage {H G₂ : Type*} [Group H] [Group G₂] (ι₂ : H →* G₂) (T_loc : Subgroup G₂)
    (L : Subgroup H) : Subgroup T_loc :=
  (L.map ι₂).subgroupOf T_loc

/-- Elliptic index constant `[T_loc : L U₁] / ([L ∩ U₁ : Z] [T_loc : T_loc ∩ Z_loc K₂])`. -/
def sjlKappa {G₂ : Type*} [Group G₂] (T_loc Z_loc K₂ : Subgroup G₂) (L Z : Subgroup T_loc) : ℂ :=
  (Nat.card (T_loc ⧸ (L ⊔ sjlU T_loc K₂ 1)) : ℂ) /
    ((Nat.card ((L ⊓ sjlU T_loc K₂ 1 : Subgroup T_loc) ⧸ Z.subgroupOf (L ⊓ sjlU T_loc K₂ 1)) : ℂ) *
      (Nat.card (T_loc ⧸ sjlU T_loc (Z_loc ⊔ K₂) 1) : ℂ))

variable {F : Type} [Field F] [NumberField F]

/-- Away-from-`v₀` component of the diagonal embedding `Dˣ(F) →* Dˣ(𝔸ᶠ)`. -/
def awayEmb (D : QuatAlg F) (v₀ : New.FinPlace F) : D.Carrierˣ →* quatAwaySubgroup D v₀ :=
  (MonoidHom.fst _ _).comp ((quatProductEquiv D v₀).toMonoidHom.comp D.diagEmb)

/-- `v₀`-component of the diagonal embedding `Dˣ(F) →* D_{v₀}ˣ`. -/
def locEmbDiv (D : QuatAlg F) (v₀ : New.FinPlace F) : D.Carrierˣ →* (D.atFinPlace v₀)ˣ :=
  (D.evalAt v₀).comp D.diagEmb

/-- `v₀`-component of the diagonal embedding composed with a splitting `D_{v₀} ≃ M₂(F_{v₀})`. -/
def locEmbGL (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀)) :
    D.Carrierˣ →* GL (Fin 2) (New.LocField v₀) :=
  (Units.map φ_v₀.toMonoidHom).comp (locEmbDiv D v₀)

/-- Centralizer of the `v₀`-image of `δ` in `GL₂(F_{v₀})`. -/
abbrev glCent (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (δ : D.Carrierˣ) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Subgroup.centralizer ({locEmbGL D v₀ φ_v₀ δ} : Set (GL (Fin 2) (New.LocField v₀)))

/-- Centralizer of the `v₀`-image of `δ` in `D_{v₀}ˣ`. -/
abbrev divCent (D : QuatAlg F) (v₀ : New.FinPlace F) (δ : D.Carrierˣ) :
    Subgroup (D.atFinPlace v₀)ˣ :=
  Subgroup.centralizer ({locEmbDiv D v₀ δ} : Set (D.atFinPlace v₀)ˣ)

variable [NumberField.IsTotallyReal F]

/-- Normalizing constant `c_div = c_idemp · [GL₂(𝓞) : K(m)] / [𝓞_Dˣ : 1 + ϖ^{m+1} 𝓞_D]`. -/
def sjlDivConst (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F) (m : ℕ) (c_idemp : ℂ) : ℂ :=
  c_idemp *
    (Nat.card (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) : ℂ) /
    (Nat.card (divOrderUnits D 𝒪 v₀ ⧸
      (divCongruence D 𝒪 v₀ m).subgroupOf (divOrderUnits D 𝒪 v₀)) : ℂ)

end Lib.HilbertGalois.SJL
