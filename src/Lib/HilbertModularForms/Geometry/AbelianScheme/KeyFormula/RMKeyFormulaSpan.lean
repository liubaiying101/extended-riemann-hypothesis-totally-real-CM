module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords

/-!
# RM Key Formula Instantiation: spanning theta coordinates at every field point

`rm_exists_algClosed_hasSpanningCoords`: for the RM family `X` with invertible theta level
(`hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)`) and ANY field-valued point
`x : Spec K ⟶ X.U_ab`, there are an algebraically closed field `k` and `j : K →+* k` such that the
geometric point `specMap j ≫ x` satisfies `RMHasSpanningCoords` (constant global functions and
coordinate-spanning `H⁰` on every Noetherian local pullback, e.g. over `k` and over `k[ε]`).

Proof: join `x (closedPoint K)` to the dense complex point `X.ηU X.τ₀` by a valuative arc
(`New.exists_valuative_arc_of_isDenseFamily`), take `k` an algebraic closure of the residue field
of a point of `Spec K ×_{U_ab} Spec κ(V)`, and apply `rm_hasSpanningCoords_of_arc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- **Spanning theta coordinates at every field point.** Every field-valued point
`x : Spec K ⟶ X.U_ab` of the RM family (theta level invertible on the base) has an algebraically
closed extension `j : K →+* k` such that `specMap j ≫ x` has spanning theta coordinates. -/
theorem rm_exists_algClosed_hasSpanningCoords
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {K : Type} [Field K] (x : Spec (.of K) ⟶ X.U_ab.toScheme) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (j : K →+* k),
      RMHasSpanningCoords X (specMap j ≫ x) := by
  have : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  have : IsLocallyNoetherian X.U_ab.toScheme := inferInstance
  obtain ⟨-, v, a, ha_gen, ha_cl⟩ := New.exists_valuative_arc_of_isDenseFamily
    (fun _ : Unit ↦ X.ηU X.τ₀) X.τ₀_dense (x (IsLocalRing.closedPoint K))
  have hy : ValuativeArc.genericPt (O := v.valuationSubring) ≫ a = X.ηU X.τ₀ := by
    rw [ValuativeArc.genericPt_eq]; exact ha_gen
  let kV := IsLocalRing.ResidueField v.valuationSubring
  let b : Spec (.of kV) ⟶ X.U_ab.toScheme := specMap (IsLocalRing.residue v.valuationSubring) ≫ a
  have hb_pt : b (IsLocalRing.closedPoint kV) = a (IsLocalRing.closedPoint _) :=
    congrArg a (IsLocalRing.PrimeSpectrum.comap_residue _ _)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := b)
    (IsLocalRing.closedPoint K) (IsLocalRing.closedPoint kV) (by rw [hb_pt, ha_cl])
  let L := (pullback x b).residueField z
  let q : Spec L ⟶ pullback x b := (pullback x b).fromSpecResidueField z
  let jL : CommRingCat.of K ⟶ L := Spec.preimage (q ≫ pullback.fst x b)
  let χL : CommRingCat.of kV ⟶ L := Spec.preimage (q ≫ pullback.snd x b)
  have hcomm : Spec.map jL ≫ x = Spec.map χL ≫ b := by
    rw [Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  let j : K →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp jL.hom
  let χ : v.valuationSubring →+* AlgebraicClosure L :=
    ((algebraMap L (AlgebraicClosure L)).comp χL.hom).comp
      (IsLocalRing.residue v.valuationSubring)
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, j, ?_⟩
  have hpt : specMap j ≫ x = specMap χ ≫ a := by
    have h1 : specMap j = specMap (algebraMap L (AlgebraicClosure L)) ≫ Spec.map jL := by
      simp [specMap, j, ← Spec.map_comp]
    have h2 : specMap χ = specMap (algebraMap L (AlgebraicClosure L)) ≫ Spec.map χL ≫
        specMap (IsLocalRing.residue v.valuationSubring) := by
      simp [specMap, χ, ← Spec.map_comp]
    rw [h1, h2, Category.assoc, Category.assoc, Category.assoc, hcomm]
  rw [hpt]
  exact rm_hasSpanningCoords_of_arc P he hn hr hr1 i ιO hT X hy χ

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
