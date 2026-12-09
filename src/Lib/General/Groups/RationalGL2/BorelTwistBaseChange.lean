module

public import Lib.General.Groups.RationalGL2.UnipotentPositive
import Mathlib.Tactic.Lemma

/-!
# Base-change morphisms for `O(B)`, `O(T)`, `O(U)`, and `torusIntegral`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

lemma baseChangeMap_gl2ToB {S : Type u} [CommRing S] [Algebra R S] :
    TauCeti.CommHopfAlgCat.baseChangeMap (K := S) (gl2ToB R) ≫ (obBaseChangeIso (R := R) S).hom =
      (ogl2BaseChangeIso (R := R) S).hom ≫ gl2ToB S :=
  TauCeti.CommHopfAlgCat.baseChangeMap_comp_baseChangeIsoOfEqQuotient_hom
    (TauCeti.GeneralLinear.Borel.definingHopfIdeal R)
    (TauCeti.GeneralLinear.Borel.definingHopfIdeal S) rfl rfl (ogl2BaseChangeIso (R := R) S) _
    (gl2ToB R) (gl2ToB S) (TauCeti.GeneralLinear.weightParabolicCoordinateMap_def R _)
    (TauCeti.GeneralLinear.weightParabolicCoordinateMap_def S _)

lemma obBaseChangeIso_hom_one_tmul_borelEntry {S : Type u} [CommRing S] [Algebra R S]
    (i k : Fin 2) :
    (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R i k) = borelEntry S i k := by
  have h := congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] matEntry R i k)) (baseChangeMap_gl2ToB R (S := S))
  change (obBaseChangeIso (R := R) S).hom.hom
      ((TauCeti.CommHopfAlgCat.baseChangeMap (K := S) (gl2ToB R)).hom ((1 : S) ⊗ₜ[R] matEntry R i k)) =
    (gl2ToB S).hom ((ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] matEntry R i k)) at h
  have hg := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 i k
  change (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] matEntry R i k) = matEntry S i k at hg
  rw [hg] at h
  simpa [borelEntry] using h

lemma obBaseChangeIso_hom_one_tmul_weightChar {S : Type u} [CommRing S] [Algebra R S]
    (a b : ℤ) :
    (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] (weightChar R a b : OB R)) =
      (weightChar S a b : OB S) := by
  let ι : OB R →* TauCeti.CommHopfAlgCat.baseChange (K := S) (OB R) :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := OB R)).toMonoidHom
  let φ : GroupLike R (OB R) →* Units (OB S) :=
    (Units.map ((obBaseChangeIso (R := R) S).hom.hom.toMonoidHom.comp ι)).comp
      (GroupLike.toUnits (R := R) (A := OB R))
  have hdiag (i : Fin 2) :
      φ (borelDiagGroupLike R i) = GroupLike.toUnits (R := S) (A := OB S) (borelDiagGroupLike S i) :=
    Units.ext (by
      change (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R i i) = borelEntry S i i
      exact obBaseChangeIso_hom_one_tmul_borelEntry R i i)
  change ((φ (weightChar R a b) : Units (OB S)) : OB S) = _
  rw [weightChar, map_mul, map_zpow, map_zpow, hdiag 0, hdiag 1, ← map_zpow, ← map_zpow, ← map_mul]
  rfl

noncomputable def otBaseChangeAlgHom (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] OT R →ₐ[S] OT S :=
  let G := Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)
  let fR : OT R →ₐ[R] OT S := MonoidAlgebra.lift R (OT S) G (MonoidAlgebra.of S G)
  let toAlgR : S ⊗[R] OT R →ₐ[R] OT S :=
    Algebra.TensorProduct.lift ((Algebra.ofId S (OT S)).restrictScalars R) fR
      (fun _ _ ↦ Commute.all _ _)
  { toRingHom := toAlgR.toRingHom
    commutes' := fun s ↦ by
      change toAlgR (s ⊗ₜ[R] 1) = algebraMap S (OT S) s
      simp [toAlgR] }

lemma otBaseChangeAlgHom_tmul_single {S : Type u} [CommRing S] [Algebra R S]
    (s : S) (g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) (r : R) :
    otBaseChangeAlgHom R S (s ⊗ₜ[R] MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (s * algebraMap R S r) := by
  change Algebra.TensorProduct.lift ((Algebra.ofId S (OT S)).restrictScalars R)
    (MonoidAlgebra.lift R (OT S) _ (MonoidAlgebra.of S _)) (fun _ _ ↦ Commute.all _ _)
    (s ⊗ₜ[R] MonoidAlgebra.single g r) = _
  rw [Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.coe_restrictScalars', Algebra.ofId_apply, MonoidAlgebra.lift_single,
    MonoidAlgebra.of_apply, Algebra.smul_def, IsScalarTower.algebraMap_eq R S (OT S),
    RingHom.comp_apply, ← mul_assoc, ← map_mul]
  rw [← MonoidAlgebra.of_apply, ← MonoidAlgebra.single_eq_algebraMap_mul_of]

noncomputable def otBaseChangeHom (S : Type u) [CommRing S] [Algebra R S] :
    TauCeti.CommHopfAlgCat.baseChange (K := S) (OT R) ⟶ OT S := by
  let toAlgS := otBaseChangeAlgHom R S
  have hsingle := otBaseChangeAlgHom_tmul_single (R := R) (S := S)
  have hbase_comul (g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
      Coalgebra.comul (R := S) (toAlgS ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R))) =
        TensorProduct.map toAlgS.toLinearMap toAlgS.toLinearMap
          (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R))) := by
    simp [toAlgS, hsingle, Coalgebra.comul]
  have hbase_counit (g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
      Coalgebra.counit (R := S) (toAlgS ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R))) =
        Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) := by
    simp [toAlgS, hsingle, Coalgebra.counit]
  have hcounit1 (y : OT R) :
      Coalgebra.counit (R := S) (toAlgS ((1 : S) ⊗ₜ[R] y)) =
        Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] y) := by
    induction y using MonoidAlgebra.induction_on with
    | of g => rw [MonoidAlgebra.of_apply]; exact hbase_counit g
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | smul r f hf =>
      simp only [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul, hf]
  have hcomul1 (y : OT R) :
      Coalgebra.comul (R := S) (toAlgS ((1 : S) ⊗ₜ[R] y)) =
        TensorProduct.map toAlgS.toLinearMap toAlgS.toLinearMap
          (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] y)) := by
    induction y using MonoidAlgebra.induction_on with
    | of g => rw [MonoidAlgebra.of_apply]; exact hbase_comul g
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | smul r f hf =>
      simp only [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul, hf]
  refine _root_.CommHopfAlgCat.Hom.mk
    { toFun := toAlgS
      map_add' := toAlgS.map_add'
      map_smul' := fun c x ↦ map_smul toAlgS c x
      map_one' := toAlgS.map_one'
      map_mul' := toAlgS.map_mul'
      counit_comp := LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul s y =>
          rw [show s ⊗ₜ[R] y = s • ((1 : S) ⊗ₜ[R] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          simp only [LinearMap.comp_apply, map_smul]
          exact congrArg (s • ·) (hcounit1 y)
        | add _ _ ha hb => simp only [map_add, ha, hb]
      map_comp_comul := LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul s y =>
          rw [show s ⊗ₜ[R] y = s • ((1 : S) ⊗ₜ[R] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          simp only [LinearMap.comp_apply, map_smul]
          exact congrArg (s • ·) (hcomul1 y).symm
        | add _ _ ha hb => simp only [map_add, ha, hb] }

noncomputable def ouBaseChangeHom (S : Type u) [CommRing S] [Algebra R S] :
    TauCeti.CommHopfAlgCat.baseChange (K := S) (OU R) ⟶ OU S := by
  refine TauCeti.CommHopfAlgCat.baseChangeLiftQuotient
    (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R
      TauCeti.GeneralLinear.Borel.weights)
    ((obBaseChangeIso (R := R) S).hom ≫ bToU S) ?_
  rw [TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, rfl⟩ := TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R
    TauCeti.GeneralLinear.Borel.weights z
  have hw : w ∈ (TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal R
      TauCeti.GeneralLinear.Borel.weights).toIdeal := by
    rw [← TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal_comapOfSurjective R
      TauCeti.GeneralLinear.Borel.weights]
    exact TauCeti.HopfIdeal.mem_comapOfSurjective.mpr ((TauCeti.HopfIdeal.mem_toIdeal).mp hz)
  let φ : OGL2 R →+* OGL2 S :=
    (RingHomClass.toRingHom (ogl2BaseChangeIso (R := R) S).hom.hom).comp
      Algebra.TensorProduct.includeRight.toRingHom
  have hmap : φ w ∈ (TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal S
      TauCeti.GeneralLinear.Borel.weights).toIdeal := by
    rw [TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal_toIdeal] at hw ⊢
    change w ∈ Ideal.comap φ (Ideal.span (TauCeti.GeneralLinear.weightUnipotentRelationSet S
      TauCeti.GeneralLinear.Borel.weights))
    refine (Ideal.span_le.mpr ?_) hw
    rintro u hu
    rw [TauCeti.GeneralLinear.mem_weightUnipotentRelationSet_iff] at hu
    rcases hu with ⟨i, k, hik, rfl⟩
    have hg := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix
      R S 2 i k
    have h1 : φ (TauCeti.GeneralLinear.genericMatrix R 2 i k -
        (1 : Matrix (Fin 2) (Fin 2) (OGL2 R)) i k) =
        TauCeti.GeneralLinear.genericMatrix S 2 i k -
          (1 : Matrix (Fin 2) (Fin 2) (OGL2 S)) i k := by
      change (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R]
        (TauCeti.GeneralLinear.genericMatrix R 2 i k -
          (1 : Matrix (Fin 2) (Fin 2) (OGL2 R)) i k)) = _
      rw [TensorProduct.tmul_sub, map_sub, hg]
      by_cases h : i = k <;>
        simp [Matrix.one_apply, h, show ((1 : S) ⊗ₜ[R] (1 : OGL2 R)) = 1 from rfl]
    change φ _ ∈ Ideal.span _
    rw [h1]
    exact Ideal.subset_span (TauCeti.GeneralLinear.sub_one_apply_mem_weightUnipotentRelationSet S
      TauCeti.GeneralLinear.Borel.weights hik)
  rw [TauCeti.HopfIdeal.mem_toIdeal,
    ← TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal_comapOfSurjective S
      TauCeti.GeneralLinear.Borel.weights] at hmap
  have hcomp := congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] w)) (baseChangeMap_gl2ToB R (S := S))
  change (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom w) =
    (gl2ToB S).hom (φ w) at hcomp
  change (bToU S).hom ((obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom w)) = 0
  rw [hcomp]
  exact (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff (OB S) _ _).mpr
    (TauCeti.HopfIdeal.mem_comapOfSurjective.mp hmap)

lemma baseChangeMap_bToU {S : Type u} [CommRing S] [Algebra R S] :
    TauCeti.CommHopfAlgCat.baseChangeMap (K := S) (bToU R) ≫ ouBaseChangeHom R S =
      (obBaseChangeIso (R := R) S).hom ≫ bToU S :=
  TauCeti.CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient _ _ _

lemma ouBaseChangeHom_one_tmul_uGen {S : Type u} [CommRing S] [Algebra R S] :
    (ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] uGen R) = uGen S := by
  have h := congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] borelEntry R 0 1)) (baseChangeMap_bToU R (S := S))
  change (ouBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] (bToU R).hom (borelEntry R 0 1)) =
    (bToU S).hom ((obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R 0 1)) at h
  rw [obBaseChangeIso_hom_one_tmul_borelEntry] at h
  exact h

lemma otBaseChangeHom_one_tmul_single {S : Type u} [CommRing S] [Algebra R S]
    (g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
    (otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) =
      MonoidAlgebra.single g (1 : S) := by
  change otBaseChangeAlgHom R S ((1 : S) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) = _
  rw [otBaseChangeAlgHom_tmul_single, map_one, mul_one]

lemma baseChangeMap_bToT {S : Type u} [CommRing S] [Algebra R S] :
    TauCeti.CommHopfAlgCat.baseChangeMap (K := S) (bToT R) ≫ otBaseChangeHom R S =
      (obBaseChangeIso (R := R) S).hom ≫ bToT S := by
  let lhs := TauCeti.CommHopfAlgCat.baseChangeMap (K := S) (bToT R) ≫ otBaseChangeHom R S
  let rhs := (obBaseChangeIso (R := R) S).hom ≫ bToT S
  suffices h : ∀ w : OGL2 R,
      lhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom w) = rhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom w) by
    refine _root_.CommHopfAlgCat.Hom.ext (DFunLike.ext _ _ fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul s y =>
      obtain ⟨w, rfl⟩ := TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R
        TauCeti.GeneralLinear.Borel.weights y
      rw [show s ⊗ₜ[R] (gl2ToB R).hom w = s • ((1 : S) ⊗ₜ[R] (gl2ToB R).hom w) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul]
      exact congrArg (s • ·) (h w)
    | add a b ha hb => simp only [map_add, ha, hb]
  let e := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2
  let φ (f : TauCeti.CommHopfAlgCat.baseChange (K := S) (OB R) ⟶ OT S) :
      TauCeti.GeneralLinear.CoordinateRing R 2 →+* OT S :=
    (RingHomClass.toRingHom f.hom).comp
      (Algebra.TensorProduct.includeRight.toRingHom.comp
        ((RingHomClass.toRingHom (gl2ToB R).hom).comp e.toRingEquiv.toRingHom))
  have hpoly : (φ lhs).comp (TauCeti.GeneralLinear.coordinateRingMap R 2).toRingHom =
      (φ rhs).comp (TauCeti.GeneralLinear.coordinateRingMap R 2).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hc : MvPolynomial.C r = r • (1 : MvPolynomial (Fin 2 × Fin 2) R) := by
        rw [Algebra.smul_def, mul_one]; rfl
      have h1 (f : TauCeti.CommHopfAlgCat.baseChange (K := S) (OB R) ⟶ OT S) :
          ((φ f).comp (TauCeti.GeneralLinear.coordinateRingMap R 2).toRingHom) (MvPolynomial.C r) =
            algebraMap R S r • (1 : OT S) := by
        change f.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom
          (e.toRingEquiv.toRingHom ((TauCeti.GeneralLinear.coordinateRingMap R 2) (MvPolynomial.C r)))) = _
        rw [hc, map_smul, map_one, show e.toRingEquiv.toRingHom (r • (1 : TauCeti.GeneralLinear.CoordinateRing R 2)) =
          r • (1 : OGL2 R) from map_smul e r 1 |>.trans (by simp [map_one])]
        rw [map_smul, map_one, TensorProduct.tmul_smul,
          show r • ((1 : S) ⊗ₜ[R] (1 : OB R)) = algebraMap R S r • ((1 : S) ⊗ₜ[R] (1 : OB R)) from
            (IsScalarTower.algebraMap_smul S r _).symm,
          map_smul, show ((1 : S) ⊗ₜ[R] (1 : OB R)) = 1 from rfl, map_one]
      exact (h1 lhs).trans (h1 rhs).symm
    · intro ik
      rcases ik with ⟨i, k⟩
      have he : e.toRingEquiv.toRingHom ((TauCeti.GeneralLinear.coordinateRingMap R 2) (MvPolynomial.X (i, k))) =
          matEntry R i k := by
        change e ((TauCeti.GeneralLinear.coordinateRingMap R 2) (MvPolynomial.X (i, k))) = _
        rw [matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
      change lhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom
          (e.toRingEquiv.toRingHom ((TauCeti.GeneralLinear.coordinateRingMap R 2) (MvPolynomial.X (i, k))))) =
        rhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom
          (e.toRingEquiv.toRingHom ((TauCeti.GeneralLinear.coordinateRingMap R 2) (MvPolynomial.X (i, k)))))
      rw [he]
      change lhs.hom ((1 : S) ⊗ₜ[R] borelEntry R i k) = rhs.hom ((1 : S) ⊗ₜ[R] borelEntry R i k)
      have hdiag (T : Type u) [CommRing T] :
          (bToT T).hom (borelEntry T i k) =
            if i = k then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨i⟩ (1 : ℤ))) (1 : T) else 0 := by
        have hc := congrArg (fun f ↦ f.hom (matEntry T i k))
          (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap T 2)
        dsimp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hc
        change (bToT T).hom (borelEntry T i k) = _ at hc
        rw [hc, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
        exact TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := T) (N := 2) i k
      have hL : lhs.hom ((1 : S) ⊗ₜ[R] borelEntry R i k) =
          if i = k then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨i⟩ (1 : ℤ))) (1 : S) else 0 := by
        change (otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] (bToT R).hom (borelEntry R i k)) = _
        rw [hdiag R]
        by_cases hik : i = k
        · simp only [hik, ↓reduceIte]; exact otBaseChangeHom_one_tmul_single R _
        · simp only [hik, ↓reduceIte, TensorProduct.tmul_zero, map_zero]
      have hR : rhs.hom ((1 : S) ⊗ₜ[R] borelEntry R i k) =
          if i = k then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨i⟩ (1 : ℤ))) (1 : S) else 0 := by
        change (bToT S).hom ((obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R i k)) = _
        rw [obBaseChangeIso_hom_one_tmul_borelEntry, hdiag S]
      exact hL.trans hR.symm
  have hloc : φ lhs = φ rhs := by
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨⟨p, s⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (Matrix.mvPolynomialX (Fin 2) (Fin 2) R).det) z
    have hzs : z * (TauCeti.GeneralLinear.coordinateRingMap R 2) s.1 =
        (TauCeti.GeneralLinear.coordinateRingMap R 2) p := by
      rw [TauCeti.GeneralLinear.coordinateRingMap_apply, TauCeti.GeneralLinear.coordinateRingMap_apply]
      exact hz
    have hu : IsUnit ((φ lhs) ((TauCeti.GeneralLinear.coordinateRingMap R 2) s.1)) := by
      rw [TauCeti.GeneralLinear.coordinateRingMap_apply]
      exact RingHom.isUnit_map _ (IsLocalization.map_units (TauCeti.GeneralLinear.CoordinateRing R 2) s)
    have h1 := congrArg (φ lhs) hzs
    have h2 := congrArg (φ rhs) hzs
    have hps : (φ lhs) ((TauCeti.GeneralLinear.coordinateRingMap R 2) p) =
        (φ rhs) ((TauCeti.GeneralLinear.coordinateRingMap R 2) p) :=
      RingHom.congr_fun hpoly p
    have hss : (φ lhs) ((TauCeti.GeneralLinear.coordinateRingMap R 2) s.1) =
        (φ rhs) ((TauCeti.GeneralLinear.coordinateRingMap R 2) s.1) :=
      RingHom.congr_fun hpoly s.1
    rw [map_mul, hps, ← h2, map_mul, ← hss] at h1
    exact hu.mul_right_cancel h1
  intro w
  have h0 := congrArg (fun g ↦ g (e.symm w)) hloc
  change lhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom (e (e.symm w))) =
    rhs.hom ((1 : S) ⊗ₜ[R] (gl2ToB R).hom (e (e.symm w))) at h0
  rwa [AlgEquiv.apply_symm_apply] at h0

lemma torusIntegral_baseChange {S : Type u} [CommRing S] [Algebra R S] (x : OT R) :
    algebraMap R S (torusIntegral R x) = torusIntegral S ((otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] x)) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, otBaseChangeHom_one_tmul_single]
    by_cases hg : g = 1
    · subst hg; simp [torusIntegral]
    · simp [torusIntegral, hg]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | smul r f hf =>
    rw [map_smul (torusIntegral R), smul_eq_mul, map_mul, TensorProduct.tmul_smul,
      show r • ((1 : S) ⊗ₜ[R] f) = algebraMap R S r • ((1 : S) ⊗ₜ[R] f) from
        (IsScalarTower.algebraMap_smul S r _).symm,
      map_smul ((otBaseChangeHom R S).hom), map_smul (torusIntegral S), smul_eq_mul, hf]


end RationalGL2
