module

public import Lib.BrumerStark.DyadicRW.CocycleHom
public import Lib.BrumerStark.DyadicRW.Coinvariants
public import Lib.BrumerStark.DyadicRW.ConeMinus
public import Lib.BrumerStark.DyadicRW.DyadicPresentation
public import Lib.BrumerStark.DyadicRW.ConeExactInj
public import Lib.BrumerStark.DyadicRW.ConeExact

/-!
# Assembly of `RitterWeissDatum₂` and `ritterWeiss₂ : RitterWeissProp₂`

Assembles the dyadic Ritter–Weiss datum `RitterWeissDatum₂ F H S T`
(`Lib.BrumerStark.Interface.RitterWeissDatum`) from:

* `ConeDef` / `ConeExact`: `Nabla := dyadicNabla F H S T`, `finite`, `incl`, `proj`,
  `incl_injective`, `proj_surjective`, `exact`, and `minus_incl_injective` (DKSW Thm 2.1,
  Prop. 4.7).
* `DyadicPresentation`: `presentation` over `ℤ_2[G]⁻` (DKSW Thm 2.2(2) / Prop. 4.13(2)).
* `CocycleHom`: `cocycleHom` (DKSW Thm 2.3 / Thm 4.16).
* `Coinvariants`: `coinvariants` (DKSW Lemma 4.6).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

/-- **The dyadic Ritter–Weiss datum `RitterWeissDatum₂ F H S T`** for any totally real `F`,
abelian CM extension `H / F`, and disjoint finite sets `S, T` of finite primes of `F` with `S`
nonempty, `S_ram(H/F) ⊆ S`, and `T` satisfying Condition (1). -/
def dyadicRitterWeissDatum
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (hA : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v ∉ T →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hA' : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hC : NoRootsOfUnityCongOne F H T) (hS : S.Nonempty) :
    RitterWeissDatum₂ F H S T :=
  have hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal :=
    fun v hvS ↦ by
      by_cases hvT : v ∈ T
      · exact hA' v hvT
      · exact hA v hvS hvT
  let C := canonicalPlaceChoice F H
  { Nabla := dyadicNabla F H S T
    finite := moduleFinite_dyadicCone F H S T C
    incl := coneIncl F H S T C
    proj := coneProj F H S T C
    incl_injective := coneIncl_injective F H S T hST C
    proj_surjective := coneProj_surjective F H S T C
    exact := coneExact F H S T C
    minus_incl_injective := coneIncl_minus_injective F H S T hST C
    presentation :=
      Classical.choice (isQuadraticallyPresented_dyadicCone F H S T hST hS_ram hC hS C)
    cocycleHom := fun N _ _ _ L _ _ _ _ _ _ κ v₀ wt x hv₀ hwt hκ hκ_v₀ hκ_S hκ_T hκ_unr ↦
      dyadicCone_cocycleHom F H S T C N L κ v₀ wt x hv₀ hwt hκ hκ_v₀ hκ_S hκ_T hκ_unr
    coinvariants := fun K _ _ _ _ _ _ _ ↦
      dyadicCone_coinvariants F H S T hST hS_ram hS C K }

/-- **`T-DYC` main theorem**: establishes `RitterWeissProp₂` (frozen contract `#3`). -/
theorem ritterWeiss₂ : RitterWeissProp₂ :=
  fun F H _ _ _ _ _ _ _ _ S T hST hA hA' hC hS ↦
    ⟨dyadicRitterWeissDatum F H S T hST hA hA' hC hS⟩

end Lib.BrumerStark.DyadicRW
