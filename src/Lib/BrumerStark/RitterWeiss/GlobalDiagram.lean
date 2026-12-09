module

public import Lib.BrumerStark.Core.Defs
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.BrumerStark.RitterWeiss.GlobalDiagramBottom
import Lib.BrumerStark.RitterWeiss.GlobalDiagramTop
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Auxiliary Prime Sets and the Global Comparison Diagram `V → 𝔒` (DK Lemma A.1)

Implements the `(S, T)`-smoothed ideles `J_{S,T}`, auxiliary prime sets `S'`, and the global
comparison diagrams of Dasgupta–Kakde, *Ann. of Math.* **197** (2023), Appendix A, Lemma A.1 and
eqs. (134)–(145), in the setting where `S` contains all finite primes ramified in `H / F`
(so `S_ram' = ∅`).

* `smoothSIdeles`, `smoothSIdelesRep`: the `(S, T)`-ideles `J_{S,T} = I_{H,S} ∩ U_T^1`.
* `AuxiliaryPrimeSet`: finite `S' ⊇ S` disjoint from `T` with `Cl_{S'}^T(H) = 1` and decomposition
  groups covering `Gal(H/F)`.
* `GlobalComparisonDiagram`: the commutative diagrams (DK (136) and (143)) with `V`
  cohomologically trivial, `θ : V ⟶ 𝔒` surjective (DK Lemma A.1), and `B` finite free over `ℤ[G]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The permutation lattice `Y_{H,S} = ℤ[S_∞ ∪ S_H]` as a `Rep ℤ Gal(H/F)`. -/
abbrev placeLatticeRep (S : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  Rep.of (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S))

/-- The degree-zero place lattice `X_{H,S} = ker(Y_{H,S} → ℤ)` as a `Rep ℤ Gal(H/F)`. Its
underlying `ℤ[G]`-module is definitionally `degreeZeroPlacesModule F H Finset.univ S`. -/
abbrev degreeZeroPlacesRep (S : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  Rep.of (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H Finset.univ S)).toRepresentation

/-- The `(S, T)`-smoothed ideles `J_{S,T} = I_{H,S} ∩ ideleCongrOneSubgroup(𝔪_T)` (DK eq. (134)):
arbitrary at `S ∪ S_∞`, 1-units at `T`, and integral units outside `S ∪ T`. -/
def smoothSIdeles (S T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (IdeleGroup (𝓞 H) H) :=
  sIdeles (K := F) H (S : Set _) ⊓ ideleCongrOneSubgroup (smoothingModulusT F H T)

/-- Galois stability of `smoothSIdeles F H S T`. -/
theorem smul_mem_smoothSIdeles {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (S T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    {x : IdeleGroup (𝓞 H) H} (hx : x ∈ smoothSIdeles F H S T) :
    σ • x ∈ smoothSIdeles F H S T :=
  smul_mem_smoothSIdeles_aux S T σ hx

instance instMulDistribMulActionSmoothSIdeles (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    MulDistribMulAction (GalG F H) (smoothSIdeles F H S T) :=
  letI : SMul (GalG F H) (smoothSIdeles F H S T) :=
    ⟨fun σ x ↦ ⟨σ • x.1, smul_mem_smoothSIdeles S T σ x.2⟩⟩
  Subtype.coe_injective.mulDistribMulAction (smoothSIdeles F H S T).subtype fun _ _ ↦ rfl

/-- The `(S, T)`-smoothed ideles `J_{S,T}` as a `Rep ℤ Gal(H/F)`. -/
abbrev smoothSIdelesRep (S T : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  Rep.ofMulDistribMulAction (GalG F H) (smoothSIdeles F H S T)

/-- The canonical morphism `J_{S,T} ⟶ C_H` into the idele classes. -/
def smoothSIdelesToIdeleClass (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSIdelesRep F H S T ⟶ ideleClassRep F H :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (smoothSIdeles F H S T).subtype.toAdditive.toIntLinearMap fun _ _ ↦ rfl) ≫
    idelesToIdeleClass F H

/-- An auxiliary finite set of finite primes `S'` of `F` satisfying the four hypotheses of
DK Appendix A, §A.1 (`bs-refs/dk.txt` L4267–4277) for `(S, T)`. -/
structure AuxiliaryPrimeSet (S T : Finset (HeightOneSpectrum (𝓞 F))) where
  S' : Finset (HeightOneSpectrum (𝓞 F))
  subset : S ⊆ S'
  disjoint : Disjoint S' T
  generates_rayClass : rayClassSubgroupS F H S' T = ⊤
  covers_galois :
    ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal

/-- Existence of an auxiliary prime set `S'` for any disjoint finite sets `S, T` (by finiteness
of `RayClassGroup (smoothingModulusT F H T)` and Chebotarev density). -/
theorem exists_auxiliaryPrimeSet (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T) :
    Nonempty (AuxiliaryPrimeSet F H S T) := by
  obtain ⟨S', hSS', hS'T, hray, hcov⟩ := exists_auxiliaryPrimeSet_data F H S T hdisj
  exact ⟨⟨S', hSS', hS'T, hray, hcov⟩⟩

/-- The DK Appendix A comparison diagram (eqs. (136) and (143), `S_ram' = ∅`) for `(S, T)`,
assembling the local-to-global morphism `θ : V ⟶ 𝔒` (surjective by Lemma A.1) and the free
resolution envelope `0 → W → B → Y_{H,S} → 0` mapping onto `0 → ΔG → ℤ[G] → ℤ → 0`. -/
structure GlobalComparisonDiagram (S T : Finset (HeightOneSpectrum (𝓞 F))) where
  V : Rep ℤ (GalG F H)
  W : Rep ℤ (GalG F H)
  B : Rep ℤ (GalG F H)
  jToV : smoothSIdelesRep F H S T ⟶ V
  vToW : V ⟶ W
  jToV_comp_vToW : jToV ≫ vToW = 0
  rowJVW_shortExact : (ShortComplex.mk jToV vToW jToV_comp_vToW).ShortExact
  θ : V ⟶ globalSplittingModule F H
  θW : W ⟶ augIdeal F H
  comm_J : jToV ≫ θ = smoothSIdelesToIdeleClass F H S T ≫
    Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  comm_W : vToW ≫ θW = θ ≫
    Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  epi_θ : Epi θ
  ct_V : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype V) n)
  γ : W ⟶ B
  bToY : B ⟶ placeLatticeRep F H S
  γ_comp_bToY : γ ≫ bToY = 0
  rowWBY_shortExact : (ShortComplex.mk γ bToY γ_comp_bToY).ShortExact
  θB : B ⟶ Rep.leftRegular ℤ (GalG F H)
  θY : placeLatticeRep F H S ⟶ Rep.trivial ℤ (GalG F H) ℤ
  comm_γ : γ ≫ θB = θW ≫ Rep.augmentationι ℤ (GalG F H)
  comm_Y : bToY ≫ θY = θB ≫ Rep.augmentation ℤ (GalG F H)
  epi_θW : Epi θW
  epi_θB : Epi θB
  fg_B : Module.Finite ℤ B.V
  proj_B : Module.Projective (MonoidAlgebra ℤ (GalG F H)) B.ρ.asModule
  proj_ker_θB : Module.Projective (MonoidAlgebra ℤ (GalG F H)) (kernel θB).ρ.asModule
  fg_ker_θB : Module.Finite ℤ (kernel θB).V
  ker_θY_iso : kernel θY ≅ degreeZeroPlacesRep F H S

/-- **DK Lemma A.1 & Diagram (136)/(143)**: for disjoint finite sets `S, T` with `S` containing
all finite primes ramified in `H / F` (so `S_ram' = ∅`), a `GlobalComparisonDiagram F H S T`
exists. -/
theorem exists_globalComparisonDiagram (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nonempty (GlobalComparisonDiagram F H S T) := by
  classical
  obtain ⟨A⟩ := exists_auxiliaryPrimeSet F H S T hdisj
  have hexInf (v : InfinitePlace F) : ∃ w : InfinitePlace H, w.comap (algebraMap F H) = v :=
    NumberField.InfinitePlace.comap_surjective v
  let wInf (v : InfinitePlace F) : InfPlaceOver F H v :=
    ⟨(hexInf v).choose, (hexInf v).choose_spec⟩
  have hexFin (v : HeightOneSpectrum (𝓞 F)) :
      ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal := by
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) v
    exact ⟨w, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  let wFin (v : HeightOneSpectrum (𝓞 F)) :
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal } :=
    ⟨(hexFin v).choose, (hexFin v).choose_spec⟩
  obtain ⟨V, jToV₀, vToW, hjvw₀, θ, hSE_top, hcommJ₀, hcommW, hepiθ, hctV⟩ :=
    exists_topDiagram F H S T A.S' A.subset A.disjoint A.generates_rayClass A.covers_galois
      hS_ram wInf wFin
  obtain ⟨γ, bToY, hγb, θB, θY, hSE_bot, hcommγ, hcommY, hepiθW, hepiθB, hfgB, hprojB,
      hprojKer, hfgKer, ⟨hkerY⟩⟩ :=
    exists_bottomDiagram F H S A.S' A.subset hS_ram A.covers_galois wInf wFin
  let eSm : smoothSIdelesRep F H S T ≅ smoothIdelesRepAux F H S T :=
    { hom := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id
        fun _ _ ↦ rfl)
      inv := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id
        fun _ _ ↦ rfl)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hjvw : (eSm.hom ≫ jToV₀) ≫ vToW = 0 := by rw [Category.assoc, hjvw₀, comp_zero]
  have hSE : (ShortComplex.mk (eSm.hom ≫ jToV₀) vToW hjvw).ShortExact :=
    ShortComplex.shortExact_of_iso
      (show ShortComplex.mk jToV₀ vToW hjvw₀ ≅ ShortComplex.mk (eSm.hom ≫ jToV₀) vToW hjvw from
        ShortComplex.isoMk eSm.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hSE_top
  exact ⟨{
    V := V
    W := smoothW F H S A.S' wInf wFin
    B := smoothB F H A.S'
    jToV := eSm.hom ≫ jToV₀
    vToW := vToW
    jToV_comp_vToW := hjvw
    rowJVW_shortExact := hSE
    θ := θ
    θW := smoothθW F H S A.S' wInf wFin
    comm_J := by rw [Category.assoc, hcommJ₀, ← Category.assoc]; rfl
    comm_W := hcommW
    epi_θ := hepiθ
    ct_V := hctV
    γ := γ
    bToY := bToY
    γ_comp_bToY := hγb
    rowWBY_shortExact := hSE_bot
    θB := θB
    θY := θY
    comm_γ := hcommγ
    comm_Y := hcommY
    epi_θW := hepiθW
    epi_θB := hepiθB
    fg_B := hfgB
    proj_B := hprojB
    proj_ker_θB := hprojKer
    fg_ker_θB := hfgKer
    ker_θY_iso := hkerY }⟩

end Lib.BrumerStark.RitterWeiss
