module

public import Lib.General.Groups.RationalGL2.BorelFiniteGen
public import Lib.General.Groups.RationalGL2.CofreeAcyclicity
public import Lib.General.Groups.RationalGL2.HochschildDerivedComparison
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.KempfVanishing
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.BorelWeightBound
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Degree-0 Leray degeneration and higher cohomology vanishing for `∇(a, b)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def fixedIndEquiv (M : BMod R) :
    TauCeti.Comodule.fixedSubcomodule R (OGL2 R) ((indBToGL2 R).obj M) ≃ₗ[R]
      TauCeti.Comodule.fixedSubcomodule R (OB R) M :=
  let f := (gl2ToB R).hom.toCoalgHom
  letI : TauCeti.Comodule R (OB R) (TauCeti.Comodule.induced f M) :=
    TauCeti.Comodule.Corestrict f
  letI : TauCeti.Comodule R (OGL2 R) (M ⊗[R] OGL2 R) :=
    TauCeti.Comodule.cofree R (OGL2 R) M
  let toB : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) ((indBToGL2 R).obj M) →ₗ[R]
      TauCeti.Comodule.fixedSubcomodule R (OB R) M :=
    { toFun := fun t ↦ ⟨TauCeti.Comodule.cofreeCounit R (OGL2 R) M t.1.1, by
        let t' : TauCeti.Comodule.induced f M := t.1
        have ht : t' ∈ TauCeti.Comodule.fixedSubcomodule R (OB R)
            (TauCeti.Comodule.induced f M) :=
          TauCeti.Comodule.mem_fixedSubcomodule.mpr <| by
            rw [TauCeti.Comodule.corestrict_coact_apply,
              TauCeti.Comodule.mem_fixedSubcomodule.mp t.2,
              TensorProduct.map_tmul, LinearMap.id_apply, CoalgHom.toLinearMap_eq_ofClass]
            congr 1; exact map_one (gl2ToB R).hom
        rw [← TauCeti.Comodule.inducedEval_apply f t']
        exact (TauCeti.Comodule.inducedEval f).mem_fixedSubcomodule ht⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let fromB : TauCeti.Comodule.fixedSubcomodule R (OB R) M →ₗ[R]
      TauCeti.Comodule.fixedSubcomodule R (OGL2 R) ((indBToGL2 R).obj M) :=
    { toFun := fun m ↦
        ⟨⟨m.1 ⊗ₜ[R] (1 : OGL2 R), by
          rw [TauCeti.Comodule.mem_induced_iff, LinearMap.rTensor_tmul,
            TauCeti.Comodule.mem_fixedSubcomodule.mp m.2, LinearMap.lTensor_tmul,
            LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            LinearMap.rTensor_tmul]
          have h1 : (f : OGL2 R →ₗ[R] OB R) (1 : OGL2 R) = 1 := by
            simp only [f]; exact map_one (gl2ToB R).hom
          rw [h1, TensorProduct.assoc_symm_tmul]⟩, by
        refine (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective
          (TauCeti.Subcomodule.subtype (TauCeti.Comodule.induced f M))
          (fun _ _ h ↦ Subtype.ext (by simpa [TauCeti.Subcomodule.subtype_apply] using h))
          _).mp ?_
        rw [TauCeti.Comodule.mem_fixedSubcomodule, TauCeti.Subcomodule.subtype_apply,
          TauCeti.Comodule.cofree_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe]
        conv_lhs => rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.assoc_symm_tmul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (TensorProduct.add_tmul _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (TensorProduct.smul_tmul' _ _ _)) }
  { toFun := toB
    invFun := fromB
    map_add' := toB.map_add'
    map_smul' := toB.map_smul'
    left_inv := fun t ↦ Subtype.ext <| Subtype.ext <| by
      have hco : TauCeti.Comodule.cofreeCoact R (OGL2 R) M t.1.1 =
          t.1.1 ⊗ₜ[R] (1 : OGL2 R) := by
        have h1 := TauCeti.Subcomodule.subtype_rTensor_coact
          (TauCeti.Comodule.induced f M) t.1
        rw [TauCeti.Comodule.mem_fixedSubcomodule.mp t.2, LinearMap.rTensor_tmul,
          TauCeti.Comodule.cofree_coact] at h1
        exact h1.symm
      have h2 := congrArg ((TauCeti.Comodule.cofreeCounit R (OGL2 R) M).rTensor (OGL2 R)) hco
      rw [← LinearMap.comp_apply, TauCeti.Comodule.rTensor_cofreeCounit_comp_cofreeCoact,
        LinearMap.id_apply, LinearMap.rTensor_tmul] at h2
      exact h2.symm
    right_inv := fun m ↦ Subtype.ext <| by
      simp [toB, fromB, TauCeti.Comodule.cofreeCounit_def] }

@[simp]
lemma coe_fixedIndEquiv_apply (M : BMod R)
    (t : TauCeti.Comodule.fixedSubcomodule R (OGL2 R) ((indBToGL2 R).obj M)) :
    ((fixedIndEquiv R M t : TauCeti.Comodule.fixedSubcomodule R (OB R) M) : M) =
      TauCeti.Comodule.cofreeCounit R (OGL2 R) M t.1.1 := rfl

noncomputable def fixedIndIso :
    indBToGL2 R ⋙ fixedFunctor R (OGL2 R) ≅ fixedFunctor R (OB R) :=
  NatIso.ofComponents (fun M ↦ (fixedIndEquiv R M).toModuleIso)
    (fun {M N} g ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro t; apply Subtype.ext
      have hL : Subtype.val (ModuleCat.Hom.hom ((indBToGL2 R ⋙ fixedFunctor R (OGL2 R)).map g ≫
            (fixedIndEquiv R N).toModuleIso.hom) t) =
          TauCeti.Comodule.cofreeCounit R (OGL2 R) N
            ((g.toLinearMap.rTensor (OGL2 R)) t.1.1) := by
        erw [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, coe_fixedIndEquiv_apply,
          TauCeti.Comodule.Hom.fixedMap_apply]
        dsimp only [indBToGL2]
        erw [TauCeti.ComoduleCat.inducedFunctor_map, TauCeti.Comodule.coe_inducedMap_apply]
      have hR : Subtype.val (ModuleCat.Hom.hom ((fixedIndEquiv R M).toModuleIso.hom ≫
            (fixedFunctor R (OB R)).map g) t) =
          g.toLinearMap (TauCeti.Comodule.cofreeCounit R (OGL2 R) M t.1.1) := by
        erw [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, TauCeti.Comodule.Hom.fixedMap_apply,
          coe_fixedIndEquiv_apply]
        rfl
      exact Eq.trans hL (Eq.trans
        (LinearMap.congr_fun
          (TauCeti.Comodule.cofreeCounit_comp_rTensor (R := R) (C := OGL2 R) g.toLinearMap) t.1.1)
        hR.symm))


noncomputable def indInjectiveResolution (M : BMod R) (I : InjectiveResolution M)
    (hacyc : ∀ q : ℕ, 0 < q → Limits.IsZero ((rightDerivedInd R q).obj M)) :
    InjectiveResolution ((indBToGL2 R).obj M) :=
  let J := ((indBToGL2 R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have h0' : (indBToGL2 R).map (I.ι.f 0) ≫ (indBToGL2 R).map (I.cocomplex.d 0 1) = 0 := by
    rw [← (indBToGL2 R).map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hlim : Limits.IsLimit (Limits.KernelFork.ofι ((indBToGL2 R).map (I.ι.f 0)) h0') :=
    (Limits.isLimitMapConeForkEquiv' (indBToGL2 R) I.ι_f_zero_comp_complex_d).toFun
      (Limits.isLimitOfPreserves (indBToGL2 R) I.isLimitKernelFork)
  injectiveResolutionOfExact J
    (fun n ↦ indBToGL2_preserves_injectives R (I.cocomplex.X n))
    ((indBToGL2 R).map (I.ι.f 0)) h0'
    (Limits.Fork.IsLimit.mono hlim)
    (ShortComplex.exact_of_f_is_kernel _ hlim)
    (fun n ↦ by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact Limits.IsZero.of_iso (hacyc (n + 1) (Nat.succ_pos n))
        (I.isoRightDerivedObj (indBToGL2 R) (n + 1)).symm)

/-- **Degree-0 Leray degeneration**: if `R^q Ind_B^{GL₂}(M) = 0` for all `q > 0`, then
`Hⁱ(GL₂, Ind_B^{GL₂}(M)) ≅ Hⁱ(B, M)` for all `i : ℕ`. -/
theorem leray_deg_zero (M : BMod R)
    (hacyc : ∀ q : ℕ, 0 < q → Limits.IsZero ((rightDerivedInd R q).obj M)) (i : ℕ) :
    Nonempty (gl2Cohomology R ((indBToGL2 R).obj M) i ≅ borelCohomology R M i) := by
  obtain ⟨eG, -⟩ := exists_hochschildIsoRightDerived R (OGL2 R)
  obtain ⟨eB, -⟩ := exists_hochschildIsoRightDerived R (OB R)
  let I := CategoryTheory.injectiveResolution M
  let J := indInjectiveResolution R M I hacyc
  let hIso : ((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).obj J.cocomplex ≅
      ((fixedFunctor R (OB R)).mapHomologicalComplex _).obj I.cocomplex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ eqToIso rfl ≪≫ (fixedIndIso R).app (I.cocomplex.X n))
      (fun n m _ ↦ by
        simp only [Functor.mapHomologicalComplex_obj_d]
        exact ((fixedIndIso R).hom.naturality (I.cocomplex.d n m)).symm)
  exact ⟨(eG i).symm.app _ ≪≫
    J.isoRightDerivedObj (fixedFunctor R (OGL2 R)) i ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso hIso ≪≫
    (I.isoRightDerivedObj (fixedFunctor R (OB R)) i).symm ≪≫
    (eB i).app M⟩


/-- Higher `GL₂`-cohomology of every dominant costandard module `∇(a, b)` (`a ≤ b`) vanishes over
every commutative ring `R` (via `leray_deg_zero` + `borelCohomology_subsingleton_of_weight_bound`). -/
theorem gl2Cohomology_nablaWeight_isZero_of_pos {a b : ℤ} (hab : a ≤ b) {i : ℕ} (hi : 0 < i) :
    Limits.IsZero (gl2Cohomology R (nablaWeight R a b) i) := by
  obtain ⟨e⟩ := leray_deg_zero R (charModule R a b) (fun _ hq ↦ kempf_vanishing_weight R hab hq) i
  have hsub : Subsingleton (borelCohomology R (charModule R a b) i) := by
    refine borelCohomology_subsingleton_of_weight_bound R (charModule R a b) i fun c hc ↦ ?_
    have hchar : (bToT R).hom (weightChar R a b : OB R) =
        MonoidAlgebra.single (torusWeight.{u} a b) (1 : R) := by
      let singleU : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) →* (OT R)ˣ :=
        { toFun := fun g ↦ ⟨MonoidAlgebra.single g (1 : R), MonoidAlgebra.single g⁻¹ (1 : R),
            by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def],
            by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]⟩
          map_one' := by apply Units.ext; simp [← MonoidAlgebra.one_def]
          map_mul' := fun x y ↦ by apply Units.ext; simp [MonoidAlgebra.single_mul_single] }
      let u (k : Fin 2) : (OT R)ˣ :=
        Units.map (bToT R).hom.toMonoidHom (GroupLike.toUnits R (borelDiagGroupLike R k))
      have hu (k : Fin 2) : u k =
          singleU (Multiplicative.ofAdd (Finsupp.single (ULift.up k) (1 : ℤ))) := by
        apply Units.ext
        change (bToT R).hom (borelEntry R k k) =
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up k) (1 : ℤ))) (1 : R)
        rw [borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
        have hcomp := congrArg (fun h ↦ h.hom (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2
          (TauCeti.GeneralLinear.coordinateRingMap R 2 (MvPolynomial.X (k, k)))))
          (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap R 2)
        change (bToT R).hom ((gl2ToB R).hom _) = _ at hcomp
        rw [hcomp]
        simpa using TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := R) (N := 2) k k
      have hmul : Units.map (bToT R).hom.toMonoidHom (GroupLike.toUnits R (weightChar R a b)) =
          singleU (torusWeight.{u} a b) := by
        simp only [weightChar, map_mul, map_zpow]
        change (u 0) ^ a * (u 1) ^ b = _
        rw [hu 0, hu 1, ← singleU.map_zpow _ a, ← singleU.map_zpow _ b, ← singleU.map_mul]
        congr 1
        simp only [torusWeight, ← ofAdd_zsmul, ← ofAdd_add]
        congr 1; ext ⟨k⟩; fin_cases k <;> simp
      exact congrArg Units.val hmul
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx := (TauCeti.Comodule.mem_weightSpace (R := R) (V := (resT R).obj (charModule R a b))
      (g := torusWeight.{u} c (-c)) (v := (x : charModule R a b))).mp x.2
    have hy := (TauCeti.Comodule.mem_weightSpace (R := R) (V := (resT R).obj (charModule R a b))
      (g := torusWeight.{u} c (-c)) (v := (y : charModule R a b))).mp y.2
    have hzero (z : charModule R a b) (hz : TauCeti.Comodule.coact (R := R) (C := OT R)
        (M := (resT R).obj (charModule R a b)) z =
        z ⊗ₜ[R] MonoidAlgebra.single (torusWeight.{u} c (-c)) (1 : R)) : z = 0 := by
      let r : R := z
      have hco : TauCeti.Comodule.coact (R := R) (C := OT R)
          (M := (resT R).obj (charModule R a b)) z =
          r ⊗ₜ[R] MonoidAlgebra.single (torusWeight.{u} a b) (1 : R) := by
        erw [TauCeti.Comodule.corestrict_coact_apply (bToT R).hom.toCoalgHom z,
          TauCeti.Comodule.groupLike_coact_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          CoalgHom.toLinearMap_eq_ofClass, hchar]
        rfl
      have hlid := congrArg (TensorProduct.lid R (OT R)) (hco.symm.trans hz)
      have hne : torusWeight.{u} a b ≠ torusWeight.{u} c (-c) := by
        intro heq
        have ht := congrArg Multiplicative.toAdd heq
        have ha : a = c := by simpa [torusWeight] using DFunLike.congr_fun ht (ULift.up 0)
        have hb : b = -c := by simpa [torusWeight] using DFunLike.congr_fun ht (ULift.up 1)
        omega
      have hcoeff := congrArg (fun p : OT R ↦
        MonoidAlgebra.coeff p (torusWeight.{u} c (-c))) hlid
      change r * MonoidAlgebra.coeff (MonoidAlgebra.single (torusWeight.{u} a b) (1 : R))
          (torusWeight.{u} c (-c)) =
        r * MonoidAlgebra.coeff (MonoidAlgebra.single (torusWeight.{u} c (-c)) (1 : R))
          (torusWeight.{u} c (-c)) at hcoeff
      exact (by simpa [MonoidAlgebra.coeff_single, hne] using hcoeff.symm : r = 0)
    exact (hzero x.1 hx).trans (hzero y.1 hy).symm
  let _ : Subsingleton (gl2Cohomology R (nablaWeight R a b) i) :=
    @Equiv.subsingleton _ _ e.toLinearEquiv.toEquiv hsub
  exact ⟨fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero]; rfl)⟩⟩,
   fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ Subsingleton.elim _ _)⟩⟩⟩


end RationalGL2
