module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import Lib.HilbertModularForms.Geometry.Engine.Sil24GeomBuilder
import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsConstant
import Mathlib.Tactic.TypeStar

/-!
# Completed-Stalk `G`-Equivariant Splittings at ALL Points (Cusp + Non-Cusp, Char `p` + Char `0`)

Discharges `AbstractEquivSurj.hsplit` at every point `y : Y` of the base scheme:
1. Off `Set.range iBdry.base`: automatic via `CuspSkyscraperSheaf.exists_equivariant_split_adicCompletion_off_closed`.
2. On `Set.range iBdry.base` (both closed char-`p` points and generic char-`0` points):
   `exists_hsplit_all_of_formalRingQ0Lat_cusps` constructs the `Γ(Y, ⊤)`-linear `G`-equivariant
   splitting from a formal cusp-stalk identification with `∏ i, FormalRingQ0Lat (L i) ... (R_i i)`,
   where constant-series embeddings `FormalQSeries.constHom` split `FormalQSeries.constCoeffHom`
   and `GlobalSectionsConstant` ensures `Γ(Y, ⊤)` acts purely by constants.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory NumberField
  TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section SplitProp

/-- **Completed-stalk equivariant splitting at a point `y`:** an additive section of the completed
stalk map of `φ : ℰ ⟶ 𝒬` at `y` which is `Γ(Y, ⊤)`-linear and `G`-equivariant. This is exactly the
datum consumed by `AbstractEquivSurj.hsplit`. -/
def HasCompletedStalkSplit {Y : Scheme.{0}} {G : Type*} [Monoid G] {ℰ 𝒬 : Y.Modules}
    (ρℰ : G →* CategoryTheory.End ℰ) (ρ𝒬 : G →* CategoryTheory.End 𝒬) (φ : ℰ ⟶ 𝒬) (y : Y) :
    Prop :=
  ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (𝒬.presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
    (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
      globalToCompletedStalk Y y a • s x) ∧
    (∀ g x, s (adicCompletionAction _ (stalkAction y ρ𝒬) g x) =
      adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
    ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x

end SplitProp

section FormalRingQ0LatConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every constant series `FormalQSeries.constHom r` lies in `FormalRingQ0Lat L M_hi hL U hU hUL R`
for any `ℤ`-submodule `L` of `F` and any ring `R`. -/
theorem constHom_mem_formalRingQ0Lat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R : Type*} [CommRing R] (r : R) :
    (⟨FormalQSeries.constHom (F := F) (M := M_hi) r,
      constHom_mem_formalRingQ0 M_hi U hU r⟩ : FormalRingQ0 M_hi U hU R) ∈
      FormalRingQ0Lat L M_hi hL U hU hUL R := by
  intro ν hν
  classical
  have hne : ν ≠ PosSupport.zero M_hi := fun h ↦ hν (h ▸ L.zero_mem)
  change (if ν = PosSupport.zero M_hi then r else 0) = 0
  simp [hne]

/-- Constant-series section `R →+ FormalRingQ0Lat L M_hi hL U hU hUL R`. -/
def formalRingQ0LatConstSplit
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] :
    R →+ FormalRingQ0Lat L M_hi hL U hU hUL R where
  toFun r := ⟨⟨FormalQSeries.constHom r, constHom_mem_formalRingQ0 M_hi U hU r⟩,
    constHom_mem_formalRingQ0Lat r⟩
  map_zero' := Subtype.ext <| Subtype.ext <| map_zero _
  map_add' r₁ r₂ := Subtype.ext <| Subtype.ext <| map_add _ r₁ r₂

/-- Constant-term evaluation on `FormalRingQ0Lat` is left-inverse to `formalRingQ0LatConstSplit`. -/
@[simp]
theorem constCoeffHom_formalRingQ0LatConstSplit
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (r : R) :
    FormalQSeries.constCoeffHom (formalRingQ0LatConstSplit (L := L) (M_hi := M_hi) (hL := hL)
      (U := U) (hU := hU) (hUL := hUL) R r).1.1 = r :=
  constCoeffHom_constHom r

end FormalRingQ0LatConst

section CompletedStalkSplit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Cusp completed-stalk splitting from `FormalRingQ0Lat` charts:**
at a point `y ∈ Set.range iBdry.base` (closed char-`p` OR generic char-`0`), given an additive
identification of the completed stalks of `ℰ` and `(iBdry)_* MBdry` with
`∀ i, FormalRingQ0Lat (L i) ... (R_i i)` and `∀ i, R_i i` where global sections act via
`constHom (σ i a)` (discharged by `GlobalSectionsConstant`), `G` preserves constant series
compatibly, and `φ` acts by `constCoeffHom`, produces the `Γ(Y, ⊤)`-linear `G`-equivariant
splitting required by `AbstractEquivSurj.hsplit`. -/
theorem exists_hsplit_at_cusp_of_formalRingQ0Lat
    {Z Y : Scheme.{0}} {G : Type*} [Monoid G] (iBdry : Z ⟶ Y) {ℰ : Y.Modules} {MBdry : Z.Modules}
    (ρℰ : G →* CategoryTheory.End ℰ) (ρMBdry : G →* CategoryTheory.End MBdry)
    (φ : ℰ ⟶ (pushforward iBdry).obj MBdry) (y : Y)
    {I : Type*} (L : I → Submodule ℤ F) (M_hi : I → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL : ∀ i, L i ≤ ((M_hi i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : I → Subgroup (𝓞 F)ˣ) (hU : ∀ i, U i ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ i, ∀ u ∈ U i, ∀ ν ∈ L i, ((u : (𝓞 F)ˣ) : F) * ν ∈ L i)
    (R_i : I → Type*) [∀ i, CommRing (R_i i)]
    (σ : ∀ i, Γ(Y, ⊤) →+* R_i i)
    (ρFR : G →* AddMonoid.End
      (∀ i, FormalRingQ0Lat (L i) (M_hi i) (hL i) (U i) (hU i) (hUL i) (R_i i)))
    (ρR : G →* AddMonoid.End (∀ i, R_i i))
    (hconst_eq : ∀ g (x : ∀ i, R_i i) i,
      (ρFR g (fun j ↦ formalRingQ0LatConstSplit (L := L j) (M_hi := M_hi j) (hL := hL j)
        (U := U j) (hU := hU j) (hUL := hUL j) (R_i j) (x j)) i).1.1 =
        FormalQSeries.constHom ((ρR g x) i))
    (eℰ : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y) ≃+
      (∀ i, FormalRingQ0Lat (L i) (M_hi i) (hL i) (U i) (hU i) (hUL i) (R_i i)))
    (e𝒬 : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (((pushforward iBdry).obj MBdry).presheaf.stalk y) ≃+ (∀ i, R_i i))
    (heℰ_smul : ∀ (a : Γ(Y, ⊤)) x i,
      (eℰ (globalToCompletedStalk Y y a • x) i).1.1 =
        FormalQSeries.constHom (σ i a) * (eℰ x i).1.1)
    (he𝒬_smul : ∀ (a : Γ(Y, ⊤)) x i,
      e𝒬 (globalToCompletedStalk Y y a • x) i = σ i a * e𝒬 x i)
    (heℰ_eq : ∀ g x, eℰ (adicCompletionAction _ (stalkAction y ρℰ) g x) = ρFR g (eℰ x))
    (he𝒬_eq : ∀ g x,
      e𝒬 (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
        ρR g (e𝒬 x))
    (hcomm : ∀ x i,
      FormalQSeries.constCoeffHom (eℰ x i).1.1 = e𝒬 (AdicCompletion.map _ (φ.stalkₗ y) x) i) :
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj MBdry).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
        adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
      ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x := by
  let s₀ : (∀ i, R_i i) →+
      ∀ i, FormalRingQ0Lat (L i) (M_hi i) (hL i) (U i) (hU i) (hUL i) (R_i i) :=
    { toFun := fun r i ↦ formalRingQ0LatConstSplit (L := L i) (M_hi := M_hi i) (hL := hL i)
        (U := U i) (hU := hU i) (hUL := hUL i) (R_i i) (r i)
      map_zero' := by ext i ν; exact congrArg (fun q : FormalQSeries F (M_hi i) (R_i i) ↦ q.coeff ν) (map_zero _)
      map_add' := fun r₁ r₂ ↦ by
        ext i ν
        exact congrArg (fun q : FormalQSeries F (M_hi i) (R_i i) ↦ q.coeff ν) (map_add _ (r₁ i) (r₂ i)) }
  let s := eℰ.symm.toAddMonoidHom.comp (s₀.comp e𝒬.toAddMonoidHom)
  refine ⟨s, fun a x ↦ eℰ.injective ?_, fun g x ↦ eℰ.injective ?_, fun x ↦ e𝒬.injective ?_⟩
  · ext i ν
    change (eℰ (eℰ.symm (s₀ (e𝒬 (globalToCompletedStalk Y y a • x)))) i).1.1.coeff ν =
      (eℰ (globalToCompletedStalk Y y a • s x) i).1.1.coeff ν
    rw [eℰ.apply_symm_apply, heℰ_smul]
    change (FormalQSeries.constHom (e𝒬 (globalToCompletedStalk Y y a • x) i)).coeff ν =
      (FormalQSeries.constHom (σ i a) * (eℰ (eℰ.symm (s₀ (e𝒬 x))) i).1.1).coeff ν
    rw [he𝒬_smul, eℰ.apply_symm_apply, map_mul]; rfl
  · funext i; apply Subtype.ext; apply Subtype.ext
    change (eℰ (eℰ.symm (s₀ (e𝒬 _))) i).1.1 =
      (eℰ (adicCompletionAction _ (stalkAction y ρℰ) g (eℰ.symm (s₀ (e𝒬 x)))) i).1.1
    rw [eℰ.apply_symm_apply, he𝒬_eq, heℰ_eq, eℰ.apply_symm_apply]
    exact (hconst_eq g (e𝒬 x) i).symm
  · funext i; rw [← hcomm]
    change FormalQSeries.constCoeffHom (eℰ (eℰ.symm (s₀ (e𝒬 x))) i).1.1 = e𝒬 x i
    rw [eℰ.apply_symm_apply]
    exact constCoeffHom_formalRingQ0LatConstSplit (R_i i) (e𝒬 x i)

/-- **Global `hsplit` discharger:** combines cusp-point splittings (`y ∈ Set.range iBdry.base`,
covering BOTH closed char-`p` and generic char-`0` points) with automatic off-cusp splittings
(`y ∉ Set.range iBdry.base`). -/
theorem exists_hsplit_all_of_cusp_split {Z Y : Scheme.{0}} {G : Type*} [Monoid G]
    (iBdry : Z ⟶ Y) [IsClosedImmersion iBdry] {ℰ : Y.Modules} {MBdry : Z.Modules}
    (ρℰ : G →* CategoryTheory.End ℰ) (ρMBdry : G →* CategoryTheory.End MBdry)
    (φ : ℰ ⟶ (pushforward iBdry).obj MBdry)
    (hcusp : ∀ y ∈ Set.range iBdry.base,
      ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
          (((pushforward iBdry).obj MBdry).presheaf.stalk y) →+
        AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
        (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
          globalToCompletedStalk Y y a • s x) ∧
        (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
          adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
        ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x)
    (y : Y) :
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj MBdry).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry ρMBdry)) g x) =
        adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
      ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x := by
  by_cases hy : y ∈ Set.range iBdry.base
  · exact hcusp y hy
  · obtain ⟨s, hs, hfs⟩ := exists_equivariant_split_adicCompletion_off_closed
      iBdry ρℰ (pushforwardAction iBdry ρMBdry) φ hy
    exact ⟨s.toAddMonoidHom, fun a x ↦ s.map_smul _ x,
      fun g x ↦ LinearMap.congr_fun (hs g) x, fun x ↦ LinearMap.congr_fun hfs x⟩

end CompletedStalkSplit

end Lib.HilbertModularForms.Silliman.ConstTerm
