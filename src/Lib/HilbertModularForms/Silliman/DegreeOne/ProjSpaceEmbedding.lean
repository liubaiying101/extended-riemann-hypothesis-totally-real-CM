module

public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurve
import Lib.HilbertModularForms.Silliman.DegreeOne.AmpleCommRing
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Projective Embedding under Base Change (`g = 1`)

Uses `LineBundleClass.IsAmple.pullback` (for affine base-change projections) and
`exists_closedImmersion_proj_of_isAmple_commRing` to produce a closed immersion of any base change
of a proper scheme with an ample invertible sheaf (and in particular `yMid B hmN`) into
`Proj (Sym_{R'} (Fin (M_dim + 1) → R'))` without going through `New.ProjSpace`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BaseChangeAmple

/-- Ampleness is preserved under arbitrary affine base change along `Spec.map f`. -/
theorem isAmple_pullback_baseChange {O R' : Type} [CommRing O] [CommRing R'] (f : O →+* R')
    (X : Scheme.{0}) [X.Over (Spec (.of O))]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    (LineBundleClass.mk ((InvertibleSheaf.pullback
      (pullback.fst (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f)))).obj L)).IsAmple := by
  let p_O := pullback.fst (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f))
  have _ : IsAffineHom (Spec.map (CommRingCat.ofHom f)) := inferInstance
  have _ : IsAffineHom p_O :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ _).flip inferInstance
  have hpb : (LineBundleClass.pullback p_O (LineBundleClass.mk L)).IsAmple := hL.pullback p_O
  rwa [LineBundleClass.pullback_mk] at hpb

/-- Base change of a proper scheme `X ⟶ Spec O` with an ample invertible sheaf `L` along any
ring hom `f : O →+* R'` (`[IsNoetherianRing R']`) admits a projective closed immersion into
`Proj (Sym_{R'} (Fin (M_dim + 1) → R'))` with `L'^{⊗ d} ≅ j'^* 𝒪(1)`. -/
theorem exists_closedImmersion_proj_of_isAmple_baseChange {O R' : Type} [CommRing O] [CommRing R']
    [IsNoetherianRing R'] (f : O →+* R') (X : Scheme.{0}) [X.Over (Spec (.of O))]
    [IsProper (X ↘ Spec (.of O))] (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (d : ℕ) (_ : 0 < d) (M_dim : ℕ)
      (j' : pullback (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f)) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' (Fin (M_dim + 1) → R'))),
      IsClosedImmersion j' ∧
      j' ≫ TauCeti.SymmetricAlgebra.projToSpec R' (Fin (M_dim + 1) → R') =
        pullback.snd (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f)) ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (pullback.fst (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f)))).obj L) d).obj ≅
        (Scheme.Modules.pullback j').obj
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' (Fin (M_dim + 1) → R')) 1)) := by
  let Y' := pullback (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f))
  let p_O := pullback.fst (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f))
  let s' := pullback.snd (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f))
  let L' := (InvertibleSheaf.pullback p_O).obj L
  let _ : Y'.Over (Spec (.of R')) := ⟨s'⟩
  have _ : IsProper (Y' ↘ Spec (.of R')) :=
    inferInstanceAs (IsProper (pullback.snd (X ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom f))))
  have hL' : (LineBundleClass.mk L').IsAmple := isAmple_pullback_baseChange f X L hL
  obtain ⟨d, hd, M_dim, j', hj'_closed, hj'_over, hcls⟩ :=
    exists_closedImmersion_proj_of_isAmple_commRing (R := R') Y' L' hL'
  have hj'_spec : j' ≫ TauCeti.SymmetricAlgebra.projToSpec R' (Fin (M_dim + 1) → R') = s' := by
    rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    exact hj'_over.comp_over
  have hpow : LineBundleClass.mk (TauCeti.tensorPow L' d) =
      LineBundleClass.mk ((InvertibleSheaf.pullback j').obj
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R'
          (Fin (M_dim + 1) → R')) 1, inferInstance⟩) := by
    rw [LineBundleClass.mk_tensorPow, ← hcls, LineBundleClass.pullback_mk]
  obtain ⟨hiso⟩ := LineBundleClass.mk_eq_mk_iff.mp hpow
  exact ⟨d, hd, M_dim, j', hj'_closed, hj'_spec, ⟨hiso⟩⟩

/-- Specialization of `exists_closedImmersion_proj_of_isAmple_baseChange` to `yMid B hmN`. -/
theorem exists_closedImmersion_proj_yMid_baseChange {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    {R' : Type} [CommRing R'] [IsNoetherianRing R'] (f : B.RLoc →+* R') :
    ∃ (d : ℕ) (_ : 0 < d) (M_dim : ℕ)
      (j' : pullback (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom f)) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' (Fin (M_dim + 1) → R'))),
      IsClosedImmersion j' ∧
      j' ≫ TauCeti.SymmetricAlgebra.projToSpec R' (Fin (M_dim + 1) → R') =
        pullback.snd (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom f)) ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (pullback.fst (yMid B hmN ↘ Spec (.of B.RLoc)) (Spec.map (CommRingCat.ofHom f)))).obj
            (ℒ_mid B hmN)) d).obj ≅
        (Scheme.Modules.pullback j').obj
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' (Fin (M_dim + 1) → R')) 1)) :=
  exists_closedImmersion_proj_of_isAmple_baseChange f (yMid B hmN) (ℒ_mid B hmN) (isAmple_ℒ_mid B hmN)

end BaseChangeAmple

end Lib.HilbertModularForms.Silliman.DegreeOne
