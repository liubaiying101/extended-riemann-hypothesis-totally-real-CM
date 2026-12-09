module

public import Lib.BrumerStark.DyadicRW.ConeCompare
import Lib.BrumerStark.DyadicRW.ConeCompareCompat
import Lib.BrumerStark.DyadicRW.ConeExact
import Lib.BrumerStark.DyadicRW.DyRichData2
import Mathlib.Tactic.TypeStar

/-!
# Proof of the Existence of `DyadicPresentationData`

Assembles `DyadicPresentationData F H S T C` from an enriched Ritter–Weiss diagram
`rd : RichDiagram F H S T C` (with the same local splitting maps as `C`): the comparison map
`coneToNabla rd` identifies `DyadicCone F H S T C` with the kernel of `∇ → X_{H,S_∞ ∪ S} → Y_{H,S_∞}`,
and `B^θ₁ := ker(B^θ → Y_{H,S_∞})`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

/-- A free module of rank `r` is stably isomorphic to `R^{r+1}`. -/
def stablyFreeEquivOfBasis {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {r : ℕ}
    (b : Module.Basis (Fin r) R M) : (M × R) ≃ₗ[R] (Fin (r + 1) → R) :=
  (b.equivFun.prodCongr (LinearEquiv.refl R R)).trans
    ((LinearEquiv.prodComm R (Fin r → R) R).trans (Fin.consLinearEquiv R fun _ : Fin (r + 1) ↦ R))

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- **Existence of `DyadicPresentationData`** for any disjoint finite `S, T` with `S` nonempty
and containing all finite primes ramified in `H / F`. -/
theorem exists_dyadicPresentationData (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hS : S.Nonempty) (C : DyadicPlaceChoice F H) :
    Nonempty (DyadicPresentationData F H S T C) := by
  classical
  obtain ⟨rd⟩ := exists_richDiagram F H S T hST hS_ram C
  have hmonoCl := rd.rw.p1_shortExact.mono_f
  have hepiX := rd.rw.p1_shortExact.epi_g
  have hepiB := rd.rw.epi_bToNabla
  have hmonoU := rd.rw.mono_uToV
  let ι := coneToNabla rd
  let p₂ := repHomAsLinear rd.rw.nablaToX
  let πInf : rd.rw.nabla.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] infPlacesModule F H :=
    degreeZeroToInfPlaces F H S ∘ₗ p₂
  obtain ⟨hιinj, hιrange⟩ := injective_and_range_eq_of_compat (coneIncl F H S T C)
    (coneProj F H S T C) (repHomAsLinear rd.rw.clToNabla) p₂ (degZeroIncl F H S) ι
    (coneExact F H S T C) (coneProj_surjective F H S T C)
    (repHomAsLinear_exact _ _ _ rd.rw.p1_shortExact.exact)
    (repHomAsLinear_injective rd.rw.clToNabla) (degZeroIncl_injective F H S)
    (coneToNabla_coneIncl rd) (nablaToX_coneToNabla rd)
  have hrange : ∀ n, n ∈ LinearMap.range ι ↔ πInf n = 0 := fun n ↦
    (hιrange n).trans (degreeZeroToInfPlaces_eq_zero_iff F H S (p₂ n)).symm
  let bToN := repHomAsLinear rd.rw.bToNabla
  let bToInf : rd.rw.Bθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] infPlacesModule F H :=
    πInf ∘ₗ bToN
  let B1 := LinearMap.ker bToInf
  have hvBN : ∀ v, bToN (repHomAsLinear rd.rw.vToB v) = 0 := fun v ↦ by
    change repHomAsLinear (rd.rw.vToB ≫ rd.rw.bToNabla) v = 0
    rw [rd.rw.vToB_comp_bToNabla]; rfl
  have hvB1 : ∀ v, repHomAsLinear rd.rw.vToB v ∈ B1 := fun v ↦ by
    rw [LinearMap.mem_ker]; change πInf (bToN _) = 0; rw [hvBN, map_zero]
  let vToB1 := LinearMap.codRestrict B1 (repHomAsLinear rd.rw.vToB) hvB1
  have hB1N : ∀ b : B1, bToN b.1 ∈ LinearMap.range ι := fun b ↦ (hrange _).2 b.2
  let eι := LinearEquiv.ofInjective ι hιinj
  let b1ToCone : B1 →ₗ[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C :=
    eι.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range ι) (bToN ∘ₗ B1.subtype) hB1N
  have hkey : ∀ b : B1, ι (b1ToCone b) = bToN b.1 := fun b ↦
    congrArg Subtype.val (eι.apply_symm_apply ⟨bToN b.1, hB1N b⟩)
  have hexVB := repHomAsLinear_exact _ _ _ rd.rw.exact_vB_bN
  have hbToN_surj := repHomAsLinear_surjective rd.rw.bToNabla
  exact ⟨{
    Vθ := rd.rw.Vθ
    Bθ := rd.rw.Bθ
    Bθ₁ := B1
    nablaFull := rd.rw.nabla.ρ.asModule
    rank := rd.bot.rankB
    fg_Vθ := rd.rw.fg_Vθ
    ct_Vθ := rd.rw.ct_Vθ
    Bθ_stablyFree := stablyFreeEquivOfBasis rd.basisBθ
    uToV := repHomAsLinear rd.rw.uToV
    vToB := repHomAsLinear rd.rw.vToB
    bToNablaFull := bToN
    uToV_injective := repHomAsLinear_injective rd.rw.uToV
    exact_uV_vB := repHomAsLinear_exact _ _ _ rd.rw.exact_uV_vB
    exact_vB_bN := hexVB
    bToNablaFull_surjective := hbToN_surj
    clToNablaFull := repHomAsLinear rd.rw.clToNabla
    nablaFullToX := p₂
    clToNablaFull_injective := repHomAsLinear_injective rd.rw.clToNabla
    nablaFullToX_surjective := repHomAsLinear_surjective rd.rw.nablaToX
    exact_cl_nablaFull_X := repHomAsLinear_exact _ _ _ rd.rw.p1_shortExact.exact
    b1ToB := B1.subtype
    bToInf := bToInf
    b1ToB_injective := Subtype.val_injective
    bToInf_surjective := (degreeZeroToInfPlaces_surjective F H S hS).comp
      ((repHomAsLinear_surjective rd.rw.nablaToX).comp hbToN_surj)
    exact_b1_b_inf := fun b ↦ ⟨fun h ↦ ⟨⟨b, h⟩, rfl⟩, fun ⟨b', hb'⟩ ↦ hb' ▸ b'.2⟩
    vToB1 := vToB1
    b1ToCone := b1ToCone
    exact_v_b1_cone := fun b ↦ by
      rw [← (injective_iff_map_eq_zero' ι).1 hιinj, hkey, hexVB b.1]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, congrArg Subtype.val hv⟩⟩
    b1ToCone_surjective := fun z ↦ by
      obtain ⟨b, hb⟩ := hbToN_surj (ι z)
      have hbmem : b ∈ B1 := by
        rw [LinearMap.mem_ker]; change πInf (bToN b) = 0; rw [hb]
        exact (hrange _).1 ⟨z, rfl⟩
      exact ⟨⟨b, hbmem⟩, hιinj (by rw [hkey]; exact hb)⟩ }⟩

end Lib.BrumerStark.DyadicRW
