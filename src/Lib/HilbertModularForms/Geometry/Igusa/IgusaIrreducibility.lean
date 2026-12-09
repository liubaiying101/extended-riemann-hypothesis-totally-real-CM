module

public import Lib.HilbertModularForms.Geometry.Igusa.ShimuraTaniyamaFrob
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorus
import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusPolarization
import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Deligne–Ribet Igusa Irreducibility (`DR80 Thm 4.5 / Cor 4.6`)

Proves geometric irreducibility of every `μ_{p^n}`- and `μ_𝔓`-Igusa cover
`Ig(𝔓) → M_𝒫(m, ζ)^{ord}_{𝔽_q}` (including `p = 2` and `p ∣ d_F` once `M_𝒫(m, ζ)^{ord}` is a
nonempty dense open in an irreducible component `M_𝒫(m, ζ)_{𝔽_q}`):
1. As `u` varies over `(𝓞_F / p^n 𝓞_F)ˣ`, the explicit ordinary CM abelian varieties `A_K / 𝔽_{q^b}`
   (`a ∣ b`) supply Frobenius elements in `π₁(M_𝒫(m, ζ)^{ord}_{𝔽_{q^a}})` mapping to `u`, proving
   surjectivity of the monodromy character over every finite extension `𝔽_{q^a}` (`a ≥ 1`).
2. Surjectivity over all `𝔽_{q^a}` yields geometric connectedness of `Ig(p^n)` over `𝔽_q`.
3. Smoothness of `M_𝒫(m, ζ)^{ord}_{𝔽_q}` and étaleness of `Ig(p^n) → M_𝒫(m, ζ)^{ord}_{𝔽_q}` turn
   geometric connectedness into geometric irreducibility (`DR80 Thm 4.5`).
4. Quotient `μ_𝔓`-Igusa covers (`𝔓 ∣ p^n 𝓞_F`) inherit geometric irreducibility via surjectivity
   (`DR80 Cor 4.6`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Ideal
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

/-- Moduli–Igusa cover interface on a fixed connected component `M_𝒫(m, ζ)^{ord}_{𝔽_q}`:
packages the smooth geometrically irreducible ordinary locus `M_ord` over `𝔽_q = 𝔽_{p^r}`,
the finite étale `(𝓞_F / p^n 𝓞_F)ˣ`-torsor Igusa cover `Ig → M_ord`, the étale fundamental
group monodromy character `ρ : π₁(M_ord) → (𝓞_F / p^n 𝓞_F)ˣ`, and the Frobenius-point
realization of the explicit ordinary CM tori `A_K / 𝔽_{q^b}` (`DR80 L3133–3150`). -/
structure OrdinaryIgusaCoverData (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (p r m n : ℕ) [Fact p.Prime] {v : Valuation ℂ NNReal} (hv : v p < 1)
    (cl : NarrowClassGroup F) (ζ : (𝓞 F ⧸ levelIdeal F m)ˣ) where
  hr : 0 < r
  hm : 0 < m
  hm_coprime : Nat.Coprime m (2 * p)
  hn : 1 ≤ n
  /-- The ordinary moduli component `M_𝒫(m, ζ)^{ord}_{𝔽_q}`. -/
  M_ord : Scheme.{0}
  /-- Structure morphism `M_ord ⟶ Spec 𝔽_q`. -/
  structM : M_ord ⟶ Spec (.of (ResidueFiniteField p r))
  /-- Smoothness of `M_ord` over `𝔽_q` (holds even for `p ∣ d_F` and `p = 2`). -/
  smoothM : Smooth structM
  /-- Geometric irreducibility of `M_ord` over `𝔽_q`. -/
  geomIrredM : GeometricallyIrreducible structM
  /-- The full `μ_{p^n}`-Igusa cover `Ig(p^n)` over `M_ord`. -/
  Ig : Scheme.{0}
  /-- The finite étale covering morphism `Ig(p^n) ⟶ M_ord`. -/
  cover : Ig ⟶ M_ord
  etaleCover : Etale cover
  finiteCover : IsFinite cover
  /-- Étale fundamental group `π₁(M_ord, x̄)`. -/
  etalePi1 : Type
  instGroupPi1 : Group etalePi1
  /-- Subgroup `π₁(M_ord ×_{𝔽_q} 𝔽_{q^a}, x̄) ≤ π₁(M_ord, x̄)` for each `a ≥ 1`. -/
  extPi1 : ∀ (a : ℕ), 0 < a → Subgroup etalePi1
  /-- Monodromy character `ρ : π₁(M_ord, x̄) → (𝓞_F / p^n 𝓞_F)ˣ` of the Igusa torsor. -/
  monodromy : etalePi1 →* (𝓞 F ⧸ pPowIdeal F p n)ˣ
  /-- Every ordinary CM torus `A_K` with parameters `P` (`a ∣ b`), good ordinary reduction,
  and level-`m` structure of determinant `ζ` gives a Frobenius element in `π₁(M_ord × 𝔽_{q^a})`
  whose monodromy equals `stFrobEigenvalue P` (`DR80 L3133–3150`). -/
  frobElem_of_cm : ∀ (a : ℕ) (ha : 0 < a) (u : (𝓞 F ⧸ pPowIdeal F p n)ˣ)
    (P : OrdinaryCMParams F p r m n a u) (D : CMPolarizationData P hv cl),
    GoodOrdinaryReductionData D → LevelMStructure D ζ →
    ∃ γ : extPi1 a ha, monodromy γ.1 = stFrobEigenvalue P
  /-- Galois-category connectedness criterion: if `ρ` remains surjective on `π₁(M_ord × 𝔽_{q^a})`
  for every `a ≥ 1`, then the `(𝓞_F / p^n 𝓞_F)ˣ`-torsor `Ig(p^n)` is geometrically connected
  over `𝔽_q` (`DR80 L3129`). -/
  geomConn_of_surj :
    (∀ (a : ℕ) (ha : 0 < a), Function.Surjective (monodromy.comp (extPi1 a ha).subtype)) →
    GeometricallyConnected (cover ≫ structM)

attribute [instance] OrdinaryIgusaCoverData.smoothM OrdinaryIgusaCoverData.geomIrredM
  OrdinaryIgusaCoverData.etaleCover OrdinaryIgusaCoverData.finiteCover
  OrdinaryIgusaCoverData.instGroupPi1

/-- A `μ_𝔓`-Igusa quotient cover `Ig(𝔓) → M_ord` for a nonzero ideal `𝔓 ∣ p^n 𝓞_F`, receiving a
surjective quotient map from `Ig(p^n)`. -/
structure QuotientIgusaCover {p r m n : ℕ} [Fact p.Prime] {v : Valuation ℂ NNReal}
    {hv : v p < 1} {cl : NarrowClassGroup F} {ζ : (𝓞 F ⧸ levelIdeal F m)ˣ}
    (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) (𝔓 : Ideal (𝓞 F)) where
  h𝔓_dvd : pPowIdeal F p n ≤ 𝔓
  IgP : Scheme.{0}
  coverP : IgP ⟶ C.M_ord
  quotMap : C.Ig ⟶ IgP
  quotMap_comp : quotMap ≫ coverP = C.cover
  surjQuot : Surjective quotMap

attribute [instance] QuotientIgusaCover.surjQuot

section MainTheorems

variable {p r m n : ℕ} [Fact p.Prime] {v : Valuation ℂ NNReal} {hv : v p < 1}
  {cl : NarrowClassGroup F} {ζ : (𝓞 F ⧸ levelIdeal F m)ˣ}

/-- **Monodromy surjectivity over every finite extension `𝔽_{q^a}` (`DR80 Thm 4.5`, Step 1):**
for every `a ≥ 1`, the restricted monodromy homomorphism
`π₁(M_𝒫(m, ζ)^{ord}_{𝔽_{q^a}}) → (𝓞_F / p^n 𝓞_F)ˣ` is surjective. -/
theorem monodromy_surjective_over_ext (C : OrdinaryIgusaCoverData F p r m n hv cl ζ)
    (a : ℕ) (ha : 0 < a) :
    Function.Surjective (C.monodromy.comp (C.extPi1 a ha).subtype) := by
  intro u
  obtain ⟨P⟩ := exists_ordinaryCMParams Fact.out C.hr C.hm C.hm_coprime C.hn ha u
  obtain ⟨D⟩ := exists_cmPolarizationData P hv cl
  obtain ⟨hRed⟩ := exists_goodOrdinaryReductionData D
  obtain ⟨L⟩ := exists_levelMStructure D ζ
  obtain ⟨γ, hγ⟩ := C.frobElem_of_cm a ha u P D hRed L
  exact ⟨γ, by simpa [stFrobEigenvalue_eq_u] using hγ⟩

/-- Surjectivity of the full monodromy homomorphism
`π₁(M_𝒫(m, ζ)^{ord}_{𝔽_q}) → (𝓞_F / p^n 𝓞_F)ˣ`. -/
theorem monodromy_surjective (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) :
    Function.Surjective C.monodromy := by
  intro u
  obtain ⟨γ, hγ⟩ := monodromy_surjective_over_ext C 1 Nat.one_pos u
  exact ⟨γ.1, hγ⟩

/-- Geometric connectedness of `Ig(p^n)` over `𝔽_q`. -/
theorem geometricallyConnected_igusaCover (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) :
    GeometricallyConnected (C.cover ≫ C.structM) :=
  C.geomConn_of_surj (monodromy_surjective_over_ext C)

/-- A smooth, geometrically connected scheme over a field is geometrically irreducible
(regular local stalks are domains, so connected implies irreducible after every field extension). -/
theorem geometricallyIrreducible_of_smooth_of_geometricallyConnected
    {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [Smooth f] [GeometricallyConnected f] :
    GeometricallyIrreducible f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let Z : Scheme.{0} := pullback f y
  have : ConnectedSpace Z :=
    GeometricallyConnected.geometrically_connectedSpace y (pullback.fst f y) (pullback.snd f y)
      (.of_hasPullback f y)
  have : Smooth (pullback.snd f y) := inferInstance
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f y)
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have hStalk : ∀ z : Z, IsDomain (Z.presheaf.stalk z) := fun z ↦ by
    have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (pullback.snd f y) z
    infer_instance
  exact TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk Z hStalk

/-- **Deligne–Ribet Theorem 4.5 (Full `μ_{p^n}`-Igusa Irreducibility):**
For every connected component `M_𝒫(m, ζ)^{ord}_{𝔽_q}` (including `p = 2` and `p ∣ d_F`),
the Igusa cover `Ig(p^n)` is geometrically irreducible over `𝔽_q`. -/
theorem geometricallyIrreducible_igusaCover (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) :
    GeometricallyIrreducible (C.cover ≫ C.structM) := by
  have : Smooth (C.cover ≫ C.structM) := inferInstance
  have : GeometricallyConnected (C.cover ≫ C.structM) := geometricallyConnected_igusaCover C
  exact geometricallyIrreducible_of_smooth_of_geometricallyConnected (C.cover ≫ C.structM)

/-- **Deligne–Ribet Corollary 4.6 (`μ_𝔓`-Igusa Irreducibility):**
For every ideal `𝔓` dividing `p^n 𝓞_F`, the quotient Igusa cover `Ig(𝔓)` is geometrically
irreducible over `𝔽_q`. -/
theorem geometricallyIrreducible_quotientIgusaCover
    (C : OrdinaryIgusaCoverData F p r m n hv cl ζ) {𝔓 : Ideal (𝓞 F)}
    (Q : QuotientIgusaCover C 𝔓) :
    GeometricallyIrreducible (Q.coverP ≫ C.structM) := by
  have : GeometricallyIrreducible (Q.quotMap ≫ (Q.coverP ≫ C.structM)) := by
    rw [← Category.assoc, Q.quotMap_comp]
    exact geometricallyIrreducible_igusaCover C
  exact AlgebraicGeometry.GeometricallyIrreducible.of_comp_of_surjective Q.quotMap
    (Q.coverP ≫ C.structM)

/-- **Open-density bridge (for `p = 2` and `p ∣ d_F`):**
Once `M_𝒫(m, ζ)_{𝔽_q}` is geometrically irreducible (supplied by `T-HBM-A2`), any nonempty open
ordinary subscheme `M_ord ↪ M_𝒫(m, ζ)_{𝔽_q}` is geometrically irreducible over `𝔽_q`. -/
theorem geometricallyIrreducible_ordinaryLocus_of_open
    {k : Type} [Field k] {M_ord M : Scheme.{0}} (j : M_ord ⟶ M)
    (structM : M ⟶ Spec (.of k)) [IsOpenImmersion j] [Nonempty M_ord]
    [GeometricallyIrreducible structM] :
    GeometricallyIrreducible (j ≫ structM) := by
  have : Surjective (j ≫ structM) :=
    ⟨fun x ↦ ⟨Classical.arbitrary M_ord, Subsingleton.elim _ x⟩⟩
  exact inferInstance

end MainTheorems

end Lib.HilbertModularForms.Geometry.Igusa
