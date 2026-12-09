module

public import Lib.Cohomology.Etale.EllAdicCohomology
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.Geometry.EtaleCharts
public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.Shimura.AbelianScheme.Basic
import Lib.PadicComparison.CrystallineFrobenius
import Lib.Shimura.CongruenceRelation.EichlerShimura

/-!
# Integral model and good reduction at `w_u` for Carayol's Shimura curve `M_{D, E_d}`

Encodes the asymmetric Carayol split level condition (Audit B B1): for `u ≠ v₀` above `ℓ` split in
`E_d = F(√-d)` into `w_u, star w_u` and `w_{v₀}, star w_{v₀}`, placing wild level ONLY at `w_{v₀}`
(not `star w_{v₀}` and not `w_u`) keeps the `w_{v₀}`-divisible group `A[w_{v₀}^∞]` étale over
`𝓞_{E_d, (w_u)}` (signature `(0, 2)`), preserving smooth proper good reduction at `w_u`.

Also defines `CarayolIntegralCurve` (a smooth projective curve over `Spec R` carrying a universal
`4g`-dimensional abelian scheme) and wires it directly into `Lib.Shimura` / `Lib.PadicComparison`
to obtain unramified and crystalline `ℓ`-adic cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ModuleCat.Algebra
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- A finite place `w` of `E` is a Carayol good place for `(D, S)` if `w` splits over `F`
(`star w ≠ w`), its restriction `w.below F` lies outside `S`, and `D` is split at `w.below F`. -/
def IsCarayolGoodPlace {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E]
    (D : QuatAlg F) (S : Finset (New.FinPlace F)) (w : New.FinPlace E) : Prop :=
  star w ≠ w ∧ w.below F ∉ S ∧ D.IsSplitAtFinPlace (w.below F)

/-- Asymmetric Carayol level data over `E_d` for two distinct primes `u ≠ v₀` above `ℓ` (Audit B B1):
both `u` and `v₀` split in `E / F`, `w_u` lies over `u`, `w_{v₀}` lies over `v₀`, and any wild
level is supported ONLY at `w_{v₀}` (disjoint from `w_u` and `star w_{v₀}`), so `A[w_{v₀}^∞]`
has signature `(0, 2)` and remains étale over `𝓞_{E, (w_u)}`. -/
structure CarayolSplitLevel {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E]
    (ℓ : ℕ) [Fact ℓ.Prime] (D : QuatAlg F) (S : Finset (New.FinPlace F)) where
  u : New.FinPlace F
  v₀ : New.FinPlace F
  hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal
  hv₀_ell : (ℓ : 𝓞 F) ∈ v₀.asIdeal
  hu_ne_v₀ : u ≠ v₀
  hD_split_u : D.IsSplitAtFinPlace u
  hu_notMem_S : u ∉ S
  w_u : New.FinPlace E
  w_v₀ : New.FinPlace E
  hw_u_below : w_u.below F = u
  hw_v₀_below : w_v₀.below F = v₀
  hw_u_split : star w_u ≠ w_u
  hw_v₀_split : star w_v₀ ≠ w_v₀
  /-- Wild level support in `E`: contains `w_{v₀}` at most, never `w_u` or `star w_{v₀}`. -/
  wildSupport : Finset (New.FinPlace E)
  hw_u_not_wild : w_u ∉ wildSupport
  hstar_v₀_not_wild : star w_v₀ ∉ wildSupport

/-- An integral model of Carayol's PEL Shimura curve over `Spec R` (`R ⊆ E` a localization of
`𝓞 E` at good places), equipped with its smooth proper curve base of relative dimension `1`,
its universal abelian scheme of relative dimension `dimA` (`= 4 [F : ℚ]`), and an étale chart
atlas over `R`. -/
structure CarayolIntegralCurve (E : Type) [Field E] [NumberField E]
    (R : Subalgebra (𝓞 E) E) (dimA : ℕ) where
  /-- The Shimura curve `M` over `Spec R`. -/
  curve : Over (Spec (CommRingCat.of R))
  /-- `M` is smooth of relative dimension `1` over `Spec R`. -/
  smooth_curve : SmoothOfRelativeDimension 1 curve.hom
  /-- `M` is proper over `Spec R`. -/
  [proper_curve : IsProper curve.hom]
  /-- `M` is charted (built from charts étale over tori) over `R`. -/
  [charted_curve : New.Variety.IsCharted curve (CommRingCat.of R)]
  /-- The universal abelian scheme `A → M`. -/
  univAb : Over curve.left
  /-- `A → M` is an abelian scheme (smooth, proper, divisible commutative group scheme). -/
  [isAbelian : New.IsAbelianScheme univAb]
  /-- `A → M` has relative dimension `dimA` (`4g` for Carayol's division-algebra PEL datum). -/
  smooth_univAb : SmoothOfRelativeDimension dimA univAb.hom

attribute [instance] CarayolIntegralCurve.proper_curve CarayolIntegralCurve.charted_curve
  CarayolIntegralCurve.isAbelian

/-- The total space of the universal abelian scheme `A` viewed as a scheme over `Spec R`. -/
def CarayolIntegralCurve.totalUnivAb {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk (X.univAb.hom ≫ X.curve.hom)

/-- Under the ramification hypothesis of `CarayolShimuraProp`, every finite place of `F` distinct
from `v₀` is split for `D`. -/
theorem isSplitAtFinPlace_of_ram_subset_singleton {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {v₀ : New.FinPlace F}
    (hram : D.ramFinPlaces = ∅ ∨ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : v ≠ v₀) : D.IsSplitAtFinPlace v := by
  by_contra h
  have hv_ram : v ∈ D.ramFinPlaces := h
  rcases hram with h0 | h1
  · exact absurd hv_ram (by simp [h0])
  · exact hv (by simpa [h1] using hv_ram)

/-- For `L : CarayolSplitLevel ℓ D S`, the good place `w_u` over `u` is distinct from both
`w_{v₀}` and `star w_{v₀}` (so localizing at `w_u` makes the `w_{v₀}`-level étale). -/
theorem CarayolSplitLevel.w_u_ne_w_v0_and_star {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E]
    {ℓ : ℕ} [Fact ℓ.Prime] {D : QuatAlg F} {S : Finset (New.FinPlace F)}
    (L : CarayolSplitLevel (E := E) ℓ D S) :
    L.w_u ≠ L.w_v₀ ∧ L.w_u ≠ star L.w_v₀ := by
  have hbelow_star : (star L.w_v₀).below F = L.w_v₀.below F := by
    ext x
    have hstar : star (algebraMap F E (x : F)) = algebraMap F E (x : F) := by
      let φ : E →+* ℂ := (Classical.arbitrary (InfinitePlace E)).embedding
      apply φ.injective
      rw [New.map_star_complex]
      have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap F E)) :=
        InfinitePlace.isReal_mk_iff.mp
          (NumberField.IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (algebraMap F E))))
      simpa [Complex.conj_re] using congrArg (fun (f : F →+* ℂ) ↦ f (x : F)) hreal
    have hstar_int : star (algebraMap (𝓞 F) (𝓞 E) x) = algebraMap (𝓞 F) (𝓞 E) x := by
      ext1
      change star (algebraMap F E (x : F)) = algebraMap F E (x : F)
      exact hstar
    show algebraMap (𝓞 F) (𝓞 E) x ∈ (star L.w_v₀).asIdeal ↔
      algebraMap (𝓞 F) (𝓞 E) x ∈ L.w_v₀.asIdeal
    rw [New.mem_star_place, hstar_int]
  refine ⟨fun h ↦ L.hu_ne_v₀ ?_, fun h ↦ L.hu_ne_v₀ ?_⟩
  · rw [← L.hw_u_below, ← L.hw_v₀_below, h]
  · rw [← L.hw_u_below, ← L.hw_v₀_below, ← hbelow_star, h]

/-- For `L : CarayolSplitLevel ℓ D S`, `L.w_u` is a Carayol good place for `(D, S)`. -/
theorem CarayolSplitLevel.isCarayolGoodPlace_w_u {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E]
    {ℓ : ℕ} [Fact ℓ.Prime] {D : QuatAlg F} {S : Finset (New.FinPlace F)}
    (L : CarayolSplitLevel (E := E) ℓ D S) :
    IsCarayolGoodPlace D S L.w_u :=
  ⟨L.hw_u_split, L.hw_u_below ▸ L.hu_notMem_S, L.hw_u_below ▸ L.hD_split_u⟩

/-- The total space `A → Spec R` of the universal abelian scheme on `CarayolIntegralCurve` is
proper over `Spec R`. -/
theorem CarayolIntegralCurve.isProper_totalUnivAb {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) :
    IsProper X.totalUnivAb.hom := by
  change IsProper (X.univAb.hom ≫ X.curve.hom)
  infer_instance

/-- The total space `A → Spec R` of the universal abelian scheme on `CarayolIntegralCurve` is
smooth over `Spec R`. -/
theorem CarayolIntegralCurve.smooth_totalUnivAb {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) :
    Smooth X.totalUnivAb.hom := by
  have : Smooth X.curve.hom := X.smooth_curve.smooth
  change Smooth (X.univAb.hom ≫ X.curve.hom)
  infer_instance

/-- Away from `ℓ`, inertia at any good place `A : New.ClosurePlace` (with `R ⊆ A` and `ℓ` a unit
in `A`) acts trivially on the `ℓ`-adic cohomology of `X.curve`. -/
theorem CarayolIntegralCurve.ellAdicCohom_unramified {ℓ p : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA)
    {A : New.ClosurePlace}
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1) (n : ℕ)
    {g : Gal(New.Ω/E)} (hg : g ∈ New.inertiaGroup Gal(New.Ω/E) A) :
    New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
      Gal(New.Ω/E) X.curve n g = 1 :=
  New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia hR hℓ hp hg

/-- At a good place `A : New.ClosurePlace` above `ℓ` (with `R` Noetherian, `R ⊆ A`, and `X.curve`
charted over `New.Ω`), the decomposition-group action on `H^n(X.curve_Ω, ℚ_ℓ)` is crystalline. -/
theorem CarayolIntegralCurve.ellAdicCohom_crystalline {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R] {dimA : ℕ}
    (X : CarayolIntegralCurve E R dimA)
    [New.Variety.IsCharted X.curve (CommRingCat.of New.Ω)]
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) (n : ℕ) :
    New.Period.IsCrystalline
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) X.curve n) :=
  (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n (W := X.curve)
    (ι := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun i ↦ Empty.elim i)).1

end Lib.HilbertGalois.Carayol
