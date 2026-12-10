module

public import Lib.General.Groups.RationalGL2.NormalizedUnipotentComplex
import Lib.General.Groups.RationalGL2.NormUCofreeAcyclic
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Coalgebra.Comodule.Cointegral

/-!
# Degree-zero comparison for `C•(B, M) → C•(U, M)^T ← C̄•(U, M)^T`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma isIso_homologyMap_zero_of_cycles {C D : CochainComplex (ModuleCat.{u} R) ℕ}
    (φ : C ⟶ D)
    (hinj : ∀ x : C.X 0, (C.d 0 1).hom x = 0 → (φ.f 0).hom x = 0 → x = 0)
    (hsurj : ∀ w : D.X 0, (D.d 0 1).hom w = 0 →
      ∃ x : C.X 0, (C.d 0 1).hom x = 0 ∧ (φ.f 0).hom x = w) :
    IsIso (HomologicalComplex.homologyMap φ 0) := by
  have hinj_cyc : Function.Injective (HomologicalComplex.cyclesMap φ 0).hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hy : (C.d 0 1).hom ((C.iCycles 0).hom x) = 0 := by
      have h := congr(ModuleCat.Hom.hom $(C.iCycles_d 0 1) x)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using h
    have hφy : (φ.f 0).hom ((C.iCycles 0).hom x) = 0 := by
      have h := congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i φ 0) x)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at h
      exact h.symm
    have h0 : (C.iCycles 0).hom x = 0 := hinj _ hy hφy
    exact (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
      (h0.trans (map_zero (C.iCycles 0).hom).symm)
  have hsurj_cyc : Function.Surjective (HomologicalComplex.cyclesMap φ 0).hom := by
    intro z
    have hw : (D.d 0 1).hom ((D.iCycles 0).hom z) = 0 := by
      have h := congr(ModuleCat.Hom.hom $(D.iCycles_d 0 1) z)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using h
    obtain ⟨y, hy, hφy⟩ := hsurj _ hw
    refine ⟨C.cyclesMk y 1 (by simp) hy, ?_⟩
    apply (ModuleCat.mono_iff_injective (D.iCycles 0)).mp inferInstance
    have h1 := congr(ModuleCat.Hom.hom $(HomologicalComplex.cyclesMap_i φ 0)
      (C.cyclesMk y 1 (by simp) hy))
    have hi : (C.iCycles 0).hom (C.cyclesMk y 1 (by simp) hy) = y :=
      C.i_cyclesMk y 1 (by simp) hy
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [hi] at h1
    exact h1.trans hφy
  have : Mono (HomologicalComplex.cyclesMap φ 0) :=
    (ModuleCat.mono_iff_injective _).mpr hinj_cyc
  have : Epi (HomologicalComplex.cyclesMap φ 0) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj_cyc
  have : IsIso (HomologicalComplex.cyclesMap φ 0) := isIso_of_mono_of_epi _
  have : IsIso (C.homologyπ 0) := by change IsIso C.isoHomologyπ₀.hom; infer_instance
  have : IsIso (D.homologyπ 0) := by change IsIso D.isoHomologyπ₀.hom; infer_instance
  have hnat : C.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0 =
      HomologicalComplex.cyclesMap φ 0 ≫ D.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality φ 0
  have : IsIso (C.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) := by
    rw [hnat]; exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (C.homologyπ 0) (HomologicalComplex.homologyMap φ 0)

private lemma ouAlgEquivPoly_bToU_borelEntry (i j : Fin 2) :
    ouAlgEquivPoly R ((bToU R).hom (borelEntry R i j)) =
      (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1})
        ((MvPolynomial.renameEquiv R (unipotentIndexEquivPUnit.{u}))
          (TauCeti.GeneralLinear.weightUnipotentPolynomialGenericMatrix R
            TauCeti.GeneralLinear.Borel.weights i j)) := by
  have h0 := congrArg (fun f ↦ f.hom (matEntry R i j))
    ((Iso.comp_inv_eq _).mpr
      (TauCeti.GeneralLinear.Dynamic.mkQuotient_weightUnipotent_comp_weightUnipotentInParabolicCoordinateIso_hom
        R TauCeti.GeneralLinear.Borel.weights).symm : (gl2ToB R ≫ bToU R) ≫ _ = _)
  simp only [matEntry, CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    TauCeti.GeneralLinear.genericMatrix_apply] at h0
  dsimp only [ouAlgEquivPoly, AlgEquiv.trans_apply]
  change (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1})
      ((MvPolynomial.renameEquiv R (unipotentIndexEquivPUnit.{u}))
        (TauCeti.GeneralLinear.weightUnipotentCoordinateAlgEquiv R
          TauCeti.GeneralLinear.Borel.weights
          ((TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicCoordinateIso R
            TauCeti.GeneralLinear.Borel.weights).inv.hom ((bToU R).hom (borelEntry R i j))))) = _
  rw [borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, h0,
    ← TauCeti.GeneralLinear.genericMatrix_apply]
  congr 2
  exact TauCeti.GeneralLinear.weightUnipotentCoordinateAlgEquiv_mk_genericMatrix_apply R _ i j

private lemma bToU_borelEntry_diag (i : Fin 2) : (bToU R).hom (borelEntry R i i) = 1 := by
  apply (ouAlgEquivPoly R).injective
  rw [ouAlgEquivPoly_bToU_borelEntry,
    TauCeti.GeneralLinear.weightUnipotentPolynomialGenericMatrix_apply_of_le R _ le_rfl]
  simp

private lemma bToT_borelEntry (i j : Fin 2) :
    (bToT R).hom (borelEntry R i j) =
      if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1
      else 0 := by
  have h := congrArg (fun f ↦ f.hom (matEntry R i j))
    (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap R 2)
  have hX := TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := R) (N := 2) i j
  rw [← TauCeti.GeneralLinear.genericMatrix_apply] at hX
  simpa only [borelEntry, matEntry, bToT, gl2ToB, CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply] using h.trans hX

private lemma comul_borelEntry01 :
    Coalgebra.comul (R := R) (borelEntry R 0 1) =
      borelEntry R 0 0 ⊗ₜ[R] borelEntry R 0 1 + borelEntry R 0 1 ⊗ₜ[R] borelEntry R 1 1 := by
  have hm := (LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul (matEntry R 0 1)).symm
  change Coalgebra.comul (R := R) (borelEntry R 0 1) = _ at hm
  rw [hm, LinearMap.comp_apply, matEntry, TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, Fin.sum_univ_two, map_add]
  simp only [TensorProduct.map_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply]
  rfl

private lemma gl2ToB_surjective : Function.Surjective (gl2ToB R).hom := by
  rw [show gl2ToB R = _root_.CommHopfAlgCat.mkQuotient (OGL2 R)
    (TauCeti.GeneralLinear.Borel.definingHopfIdeal R) from by
    simp [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]]
  exact _root_.CommHopfAlgCat.mkQuotient_surjective (OGL2 R) _

private noncomputable def obToTUAlg : OB R →ₐ[R] OT R ⊗[R] OU R :=
  (Algebra.TensorProduct.map (bToT R).hom.toAlgHom (bToU R).hom.toAlgHom).comp
    (Bialgebra.comulAlgHom R (OB R))

private noncomputable def tuToOBAlg : OT R ⊗[R] OU R →ₐ[R] OB R :=
  let tToOB : OT R →ₐ[R] OB R :=
    MonoidAlgebra.lift R (OB R) (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))
      { toFun := fun g ↦
          (weightChar R (Multiplicative.toAdd g (ULift.up 0))
            (Multiplicative.toAdd g (ULift.up 1)) : OB R)
        map_one' := by simp [weightChar_zero]
        map_mul' := fun g h ↦ by simp [weightChar_add, toAdd_mul] }
  let uToOB : OU R →ₐ[R] OB R :=
    (Polynomial.aeval (((borelDiagGroupLike R 0)⁻¹ : GroupLike R (OB R)) * borelEntry R 0 1)).comp
      (ouAlgEquivPoly R).toAlgHom
  Algebra.TensorProduct.productMap tToOB uToOB

private lemma tuToOB_comp_obToTU :
    (tuToOBAlg R).toLinearMap ∘ₗ (obToTUAlg R).toLinearMap = LinearMap.id := by
  have hcomp : (tuToOBAlg R).comp (obToTUAlg R) = AlgHom.id R (OB R) := by
    suffices h : ((tuToOBAlg R).comp (obToTUAlg R)).comp (gl2ToB R).hom.toAlgHom =
        (AlgHom.id R (OB R)).comp (gl2ToB R).hom.toAlgHom from
      AlgHom.ext fun x ↦ by obtain ⟨y, rfl⟩ := gl2ToB_surjective R x; exact AlgHom.congr_fun h y
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2
    intro i j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ← TauCeti.GeneralLinear.genericMatrix_apply]
    change tuToOBAlg R (obToTUAlg R (borelEntry R i j)) = borelEntry R i j
    have hdiag (k : Fin 2) : tuToOBAlg R (obToTUAlg R (borelEntry R k k)) = borelEntry R k k := by
      dsimp only [obToTUAlg, AlgHom.comp_apply]
      rw [Bialgebra.comulAlgHom_apply, (isGroupLike_borelEntry_diag R k).2,
        Algebra.TensorProduct.map_tmul]
      simp only [BialgHom.coe_toAlgHom]
      rw [bToT_borelEntry, bToU_borelEntry_diag, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [tuToOBAlg, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      fin_cases k <;> simp [weightChar, borelDiagGroupLike]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hdiag 0
    · have h01 : obToTUAlg R (borelEntry R 0 1) =
          MonoidAlgebra.single (torusWeight 1 0) 1 ⊗ₜ[R] uGen R := by
        dsimp only [obToTUAlg, AlgHom.comp_apply]
        rw [Bialgebra.comulAlgHom_apply, comul_borelEntry01, map_add,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
        simp only [BialgHom.coe_toAlgHom]
        rw [bToT_borelEntry R 0 0, bToT_borelEntry R 0 1,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h Fin.zero_ne_one),
          bToU_borelEntry_diag R 1, show (bToU R).hom (borelEntry R 0 1) = uGen R from rfl]
        simp only [TensorProduct.zero_tmul, add_zero]
        congr 2
        apply Multiplicative.toAdd.injective
        ext ⟨k⟩
        fin_cases k <;> simp [torusWeight]
      rw [h01]
      have ht0 : MonoidAlgebra.lift R (OB R) (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))
          { toFun := fun g ↦
              (weightChar R (Multiplicative.toAdd g (ULift.up 0))
                (Multiplicative.toAdd g (ULift.up 1)) : OB R)
            map_one' := by simp [weightChar_zero]
            map_mul' := fun g h ↦ by simp [weightChar_add, toAdd_mul] }
          (MonoidAlgebra.single (torusWeight 1 0) 1) = borelEntry R 0 0 := by
        simp [torusWeight, weightChar, borelDiagGroupLike]
      dsimp only [tuToOBAlg]
      rw [Algebra.TensorProduct.productMap_apply_tmul, ht0, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, ouAlgEquivPoly_uGen, Polynomial.aeval_X,
        show borelEntry R 0 0 = (borelDiagGroupLike R 0).val from rfl, ← mul_assoc,
        ← GroupLike.val_mul, mul_inv_cancel, show (1 : GroupLike R (OB R)).val = 1 from rfl,
        one_mul]
    · simp [borelEntry_one_zero R]
    · exact hdiag 1
  exact LinearMap.ext (AlgHom.congr_fun hcomp)

private lemma mem_fixed_T_of_mem_fixed_B (M : BMod R) {m : M}
    (hmB : m ∈ TauCeti.Comodule.fixedSubcomodule R (OB R) M) :
    letI := ((resT R).obj M).instComodule
    m ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) ((resT R).obj M) := by
  let _ := ((resT R).obj M).instComodule
  let m' : (resT R).obj M := m
  change m' ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) ((resT R).obj M)
  rw [TauCeti.Comodule.mem_fixedSubcomodule]
  have hcoT : TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj M) m' =
      TensorProduct.map LinearMap.id (bToT R).hom.toLinearMap
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m) :=
    TauCeti.Comodule.corestrict_coact_apply (bToT R).hom.toCoalgHom m
  have hcoB : TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m = m ⊗ₜ[R] (1 : OB R) :=
    TauCeti.Comodule.mem_fixedSubcomodule.mp hmB
  rw [hcoT, hcoB, TensorProduct.map_tmul, LinearMap.id_apply]
  change m ⊗ₜ[R] (bToT R).hom (1 : OB R) = m ⊗ₜ[R] (1 : OT R)
  rw [map_one]

private lemma mem_fixed_B_of_mem_fixed_T_and_U (M : BMod R) {m : M}
    (hmT : letI := ((resT R).obj M).instComodule
      m ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) ((resT R).obj M))
    (hmU : letI := ((resU R).obj M).instComodule
      m ∈ TauCeti.Comodule.fixedSubcomodule R (OU R) ((resU R).obj M)) :
    m ∈ TauCeti.Comodule.fixedSubcomodule R (OB R) M := by
  let _ := ((resT R).obj M).instComodule
  let _ := ((resU R).obj M).instComodule
  rw [TauCeti.Comodule.mem_fixedSubcomodule]
  let bT := (bToT R).hom.toLinearMap
  let bU := (bToU R).hom.toLinearMap
  let coB := TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)
  let coT : M →ₗ[R] M ⊗[R] OT R :=
    TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj M)
  have hassoc_map : ∀ z : (M ⊗[R] OB R) ⊗[R] OB R,
      (TensorProduct.assoc R M (OT R) (OU R)).symm
        ((TensorProduct.map bT bU).lTensor M (TensorProduct.assoc R M (OB R) (OB R) z)) =
      TensorProduct.map (TensorProduct.map LinearMap.id bT) bU z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x b =>
      induction x using TensorProduct.inductionOn with
      | add a c ha hc => simp only [TensorProduct.add_tmul, map_add, ha, hc]
      | tmul m' b₁ => rfl
  have hrTensor : ∀ w : M ⊗[R] OB R,
      TensorProduct.map (TensorProduct.map LinearMap.id bT) bU (coB.rTensor (OB R) w) =
        coT.rTensor (OU R) (TensorProduct.map LinearMap.id bU w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul m' b =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[R] bU b)
        (TauCeti.Comodule.corestrict_coact_apply (bToT R).hom.toCoalgHom m').symm
  have hob_def : (obToTUAlg R).toLinearMap =
      TensorProduct.map bT bU ∘ₗ Coalgebra.comul (R := R) (A := OB R) := rfl
  let mT : (resT R).obj M := m
  let mU : (resU R).obj M := m
  change mT ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) ((resT R).obj M) at hmT
  change mU ∈ TauCeti.Comodule.fixedSubcomodule R (OU R) ((resU R).obj M) at hmU
  rw [TauCeti.Comodule.mem_fixedSubcomodule] at hmT hmU
  have hcoU : TensorProduct.map LinearMap.id bU (coB m) = m ⊗ₜ[R] (1 : OU R) :=
    (TauCeti.Comodule.corestrict_coact_apply (bToU R).hom.toCoalgHom m).symm.trans hmU
  have hcoT : coT m = m ⊗ₜ[R] (1 : OT R) := hmT
  have hTU : (obToTUAlg R).toLinearMap.lTensor M (coB m) =
      (obToTUAlg R).toLinearMap.lTensor M (m ⊗ₜ[R] (1 : OB R)) := by
    have h1 : (TensorProduct.assoc R M (OT R) (OU R)).symm
        ((obToTUAlg R).toLinearMap.lTensor M (coB m)) =
        (m ⊗ₜ[R] (1 : OT R)) ⊗ₜ[R] (1 : OU R) := by
      have hco : Coalgebra.comul.lTensor M (coB m) =
          TensorProduct.assoc R M (OB R) (OB R) (coB.rTensor (OB R) (coB m)) := by
        rw [← TauCeti.Comodule.coassoc_symm_apply m, LinearEquiv.apply_symm_apply]
      rw [hob_def, LinearMap.lTensor_comp, LinearMap.comp_apply, hco, hassoc_map, hrTensor,
        hcoU, LinearMap.rTensor_tmul, hcoT]
    have h2 : (TensorProduct.assoc R M (OT R) (OU R)).symm
        ((obToTUAlg R).toLinearMap.lTensor M (m ⊗ₜ[R] (1 : OB R))) =
        (m ⊗ₜ[R] (1 : OT R)) ⊗ₜ[R] (1 : OU R) := by
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one,
        Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul]
    exact (TensorProduct.assoc R M (OT R) (OU R)).symm.injective (h1.trans h2.symm)
  have hid := congrArg ((tuToOBAlg R).toLinearMap.lTensor M) hTU
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, tuToOB_comp_obToTU,
    LinearMap.lTensor_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    tuToOB_comp_obToTU, LinearMap.lTensor_id, LinearMap.id_apply] at hid
  exact hid

/-- `borelToUCochainComplexMap R M` induces an isomorphism on `H⁰`. -/
theorem isIso_borelToUCochainComplexMap_zero (M : BMod R) :
    IsIso (HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) 0) := by
  let _ := ((resT R).obj M).instComodule
  let _ := ((resU R).obj M).instComodule
  refine isIso_homologyMap_zero_of_cycles R (borelToUCochainComplexMap R M) ?_ ?_
  · intro x hx hφx
    let x' : M := x
    have hxB : x' ∈ TauCeti.Comodule.fixedSubcomodule R (OB R) M := by
      rw [← TauCeti.Subcomodule.mem_toSubmodule, ← TauCeti.Comodule.Cohomology.ker_d_zero,
        LinearMap.mem_ker]
      exact hx
    have hxT := mem_fixed_T_of_mem_fixed_B R M hxB
    have havg : tAvg R ((resT R).obj M) x = x :=
      ((isLeftCointegral_torusIntegral R).isProj_coactComponent
        (torusIntegral_one R) ((resT R).obj M)).map_id x hxT
    have hval : tAvg R ((resT R).obj M) x = 0 := congrArg Subtype.val hφx
    exact havg.symm.trans hval
  · intro w hw
    let m : (resU R).obj M := w.1
    have hmU : m ∈ TauCeti.Comodule.fixedSubcomodule R (OU R) ((resU R).obj M) := by
      rw [← TauCeti.Subcomodule.mem_toSubmodule, ← TauCeti.Comodule.Cohomology.ker_d_zero,
        LinearMap.mem_ker]
      exact congrArg Subtype.val hw
    have hmB : w.1 ∈ TauCeti.Comodule.fixedSubcomodule R (OB R) M :=
      mem_fixed_B_of_mem_fixed_T_and_U R M w.2 hmU
    refine ⟨w.1, ?_, Subtype.ext ?_⟩
    · exact TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule hmB
    · exact ((isLeftCointegral_torusIntegral R).isProj_coactComponent
        (torusIntegral_one R) ((resT R).obj M)).map_id w.1 w.2

/-- `normUToUCochainComplexMap R M` induces an isomorphism on `H⁰`. -/
theorem isIso_normUToUCochainComplexMap_zero (M : BMod R) :
    IsIso (HomologicalComplex.homologyMap (normUToUCochainComplexMap R M) 0) := by
  refine isIso_homologyMap_zero_of_cycles R (normUToUCochainComplexMap R M) ?_ ?_
  · intro x _ hφx
    exact Subtype.ext (congrArg Subtype.val hφx)
  · intro w hw
    let x : (normUCochainComplexTInv R M).X 0 := ⟨w.1, w.2⟩
    have hdw : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 0 w.1 = 0 :=
      congrArg Subtype.val hw
    refine ⟨x, Subtype.ext ?_, Subtype.ext rfl⟩
    change (normUCochainsProj R M 1)
      (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 0 (normUCochainsIncl R M 0 w.1)) = 0
    rw [show normUCochainsIncl R M 0 w.1 = w.1 from rfl, hdw, map_zero]

end RationalGL2
