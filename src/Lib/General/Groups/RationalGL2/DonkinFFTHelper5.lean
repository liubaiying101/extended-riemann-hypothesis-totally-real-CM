module

public import Lib.General.Groups.RationalGL2.DonkinFFTHelper3
public import Lib.General.Groups.RationalGL2.DonkinFFTHelper4
import Lib.General.Groups.RationalGL2.CohomologyBaseChange
import Lib.General.Groups.RationalGL2.ExtCohomology
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.MatrixGoodFiltration
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Field.ZMod

/-!
# Helper part 5 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

/-- **Donkin 1992 Matrix Invariant Theory over `ℤ`** (`BS2` L643):
`ℤ[M₂ʳ]^{GL₂} = traceDetSubalgebra ℤ r`. -/
theorem gl2Invariants_matrixCoordRing_eq_traceDet (r : ℕ) (f : matrixCoordRing ℤ r) :
    (f : matrixCoordObj ℤ r) ∈ gl2Fixed ℤ (matrixCoordObj ℤ r) ↔ f ∈ traceDetSubalgebra ℤ r := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ traceDetSubalgebra_le_fixed ℤ ℤ r hf⟩
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine (traceDetSubalgebra ℤ r).sum_mem fun d _ ↦ ?_
  let V := matrixCoordDegObj ℤ r d
  let fDeg : V := ⟨MvPolynomial.homogeneousComponent d f,
    MvPolynomial.homogeneousComponent_isHomogeneous d f⟩
  have hfDeg : fDeg ∈ gl2Fixed ℤ V :=
    (degObj_mem_gl2Fixed_iff ℤ fDeg).mpr (homogeneousComponent_mem_gl2Fixed ℤ ℤ hf d)
  let Ad : Submodule ℤ (gl2Fixed ℤ V) :=
    { carrier := { v : gl2Fixed ℤ V | degToPoly v.1 ∈ traceDetSubalgebra ℤ r }
      zero_mem' := (traceDetSubalgebra ℤ r).zero_mem
      add_mem' := fun ha hb ↦ (traceDetSubalgebra ℤ r).add_mem ha hb
      smul_mem' := fun z {x} hx ↦ by
        change (z • degToPoly x.1) ∈ traceDetSubalgebra ℤ r
        rw [← algebraMap_smul (matrixCoordRing ℤ r) z, smul_eq_mul]
        exact (traceDetSubalgebra ℤ r).mul_mem ((traceDetSubalgebra ℤ r).algebraMap_mem z) hx }
  let Q := (gl2Fixed ℤ V) ⧸ Ad
  have hGoodV : IsGoodFiniteIntModule V := isGoodFiniteIntModule_matrixCoordDegObj r d
  have hflatV : Module.Flat ℤ V := hGoodV.1
  have hfinV : Module.Finite ℤ V := hGoodV.2.1
  have hfinFix : Module.Finite ℤ (gl2Fixed ℤ V) := by
    let inclFix : gl2Fixed ℤ V →ₗ[ℤ] V :=
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfg : (LinearMap.range inclFix).FG := IsNoetherian.noetherian _
    have hfinRange : Module.Finite ℤ (LinearMap.range inclFix) := Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv (LinearEquiv.ofInjective inclFix Subtype.val_injective).symm
  have hfinQ : Module.Finite ℤ Q := Module.Finite.quotient ℤ Ad
  have hfinQ' : @Module.Finite ℤ Q _ _ (AddCommGroup.toIntModule Q) := by
    have heq : AddCommGroup.toIntModule Q = Submodule.Quotient.module Ad := Subsingleton.elim _ _
    rw [heq]
    exact hfinQ
  have hsubQ : Subsingleton Q := by
    refine @subsingleton_of_forall_zmod_tensor_subsingleton Q _ hfinQ' fun p _ ↦ ?_
    let k := AlgebraicClosure (ZMod p)
    have : Infinite k := infinite_of_isAlgClosed k
    apply subsingleton_of_tensor_field (F := ZMod p) (K := k)
    let eCan := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (ZMod p) k k Q
    refine @Equiv.subsingleton _ _ eCan.toEquiv ?_
    rw [subsingleton_iff_forall_eq 0]
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul c q =>
      obtain ⟨v, rfl⟩ := Ad.mkQ_surjective q
      have hcoe : ∀ z : DirectSum Unit (fun _ ↦ LinearMap.range (toGL2LinearMap ℤ (𝟙 V))),
          (DirectSum.coeAddMonoidHom (fun _ : Unit ↦ LinearMap.range (toGL2LinearMap ℤ (𝟙 V))) z : V) =
            (z () : V) := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of u a => simp
        | add a b ha hb => simp [ha, hb]
      have hGoodIntV : IsGoodIntModule V := ⟨hflatV, Unit, inferInstance, fun _ ↦ V, fun _ ↦ 𝟙 V,
        fun _ _ _ h ↦ h, ⟨fun x y h ↦ DirectSum.ext fun () ↦ Subtype.ext (by
          simpa [hcoe] using h),
          fun x ↦ ⟨DirectSum.of _ () ⟨x, ⟨x, rfl⟩⟩, by simp⟩⟩, fun _ ↦ hGoodV⟩
      have hH1 : Subsingleton (gl2Cohomology ℤ V 1) :=
        gl2Cohomology_subsingleton_of_isGoodIntModule hGoodIntV Nat.one_pos
      let e0 := (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V).symm.toLinearEquiv
      let e1 := LinearEquiv.ofBijective (gl2CohomologyBaseChangeMap (ZMod p) V 0)
        (gl2CohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton V p 0 hH1)
      let e2 := LinearEquiv.ofBijective
        (gl2CohomologyBaseChangeMap (R := ZMod p) k (gl2BaseChange (ZMod p) V) 0)
        (gl2CohomologyBaseChangeMap_bijective_of_flat k (gl2BaseChange (ZMod p) V) 0)
      let eTow := ((gl2CohomologyFunctor k 0).mapIso
        (gl2BaseChangeTowerIso p V k)).toLinearEquiv
      let e3 := (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k)
        (gl2BaseChange k V)).toLinearEquiv
      let ψ₀ : (k ⊗[ℤ] gl2Fixed ℤ V) ≃ₗ[k] gl2Fixed k (gl2BaseChange k V) :=
        (e0.baseChange ℤ k).trans
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (ZMod p) k k _).symm.trans
            ((e1.baseChange (ZMod p) k).trans (e2.trans (eTow.trans e3))))
      let degIso := matrixCoordDegBaseChangeIsoGen ℤ k r d
      let ψDeg : gl2Fixed k (gl2BaseChange k V) ≃ₗ[k] gl2Fixed k (matrixCoordDegObj k r d) :=
        (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) (gl2BaseChange k V)).symm.toLinearEquiv.trans
          ((((gl2CohomologyFunctor k 0).mapIso degIso).toLinearEquiv).trans
            (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) (matrixCoordDegObj k r d)).toLinearEquiv)
      let ψ : (k ⊗[ℤ] gl2Fixed ℤ V) ≃ₗ[k] gl2Fixed k (matrixCoordDegObj k r d) :=
        ψ₀.trans ψDeg
      have hψ_tmul : ∀ (a : k) (w : gl2Fixed ℤ V),
          degToPoly (ψ (a ⊗ₜ[ℤ] w)).1 =
            MvPolynomial.C a * MvPolynomial.map (Int.castRingHom k) (degToPoly w.1) := by
        intro a w
        have h0 : (ψ₀ (a ⊗ₜ[ℤ] w)).1 = a ⊗ₜ[ℤ] w.1 := by
          dsimp only [ψ₀, LinearEquiv.trans_apply]
          have h1 : (e0.baseChange ℤ k) (a ⊗ₜ[ℤ] w) = a ⊗ₜ[ℤ] e0 w := rfl
          rw [h1]
          have hcan : (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (ZMod p) k k _).symm
              (a ⊗ₜ[ℤ] e0 w) = a ⊗ₜ[ZMod p] ((1 : ZMod p) ⊗ₜ[ℤ] e0 w) := rfl
          rw [hcan]
          have he1 : (e1.baseChange (ZMod p) k) (a ⊗ₜ[ZMod p] ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)) =
              a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w) := rfl
          rw [he1]
          have hnat_tow := congrArg (fun φ : gl2Cohomology k _ 0 ⟶ _ ↦ φ.hom
              (e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w))))
            (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
              (R := k) (H := OGL2 k) (gl2BaseChangeTowerIso p V k).hom)
          change (e3 (eTow (e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w))))).1 = _
          rw [show (e3 (eTow (e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w))))) =
              (gl2BaseChangeTowerIso p V k).hom.fixedMap
                ((TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) _).hom.hom
                  (e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)))) from hnat_tow]
          rw [TauCeti.Comodule.Hom.fixedMap_apply]
          have h_e2 := gl2CohomologyBaseChangeMap_zero_tmul (gl2BaseChange (ZMod p) V) a
            ((TauCeti.Comodule.Cohomology.cohomologyZeroIso (ZMod p) (OGL2 (ZMod p))
              (gl2BaseChange (ZMod p) V)).hom.hom (e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)))
          have h_inv_hom : (TauCeti.Comodule.Cohomology.cohomologyZeroIso (ZMod p) (OGL2 (ZMod p))
              (gl2BaseChange (ZMod p) V)).inv.hom
              ((TauCeti.Comodule.Cohomology.cohomologyZeroIso (ZMod p) (OGL2 (ZMod p))
                (gl2BaseChange (ZMod p) V)).hom.hom (e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w))) =
              e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w) := by
            rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id,
              LinearMap.id_apply]
          rw [h_inv_hom] at h_e2
          have h_e1 := gl2CohomologyBaseChangeMap_zero_tmul V (1 : ZMod p) w
          change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso (ZMod p) (OGL2 (ZMod p))
            (gl2BaseChange (ZMod p) V)).hom.hom (e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w))).1 =
            (1 : ZMod p) ⊗ₜ[ℤ] w.1 at h_e1
          have he2_val : ((TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) _).hom.hom
              (e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)))).1 =
              a ⊗ₜ[ZMod p] ((1 : ZMod p) ⊗ₜ[ℤ] w.1) := by
            have h_e2' : e2 (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)) =
                gl2CohomologyBaseChangeMap (R := ZMod p) k (gl2BaseChange (ZMod p) V) 0
                  (a ⊗ₜ[ZMod p] e1 ((1 : ZMod p) ⊗ₜ[ℤ] e0 w)) := rfl
            rw [h_e2', h_e2]
            congr 1
          rw [he2_val]
          change (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (ZMod p) k k V)
              (a ⊗ₜ[ZMod p] ((1 : ZMod p) ⊗ₜ[ℤ] w.1)) = a ⊗ₜ[ℤ] w.1
          rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
        have hnat_deg := congrArg (fun φ : gl2Cohomology k _ 0 ⟶ _ ↦ φ.hom
            ((TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) (gl2BaseChange k V)).symm.hom
              (ψ₀ (a ⊗ₜ[ℤ] w))))
          (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
            (R := k) (H := OGL2 k) degIso.hom)
        have h1 : ψ (a ⊗ₜ[ℤ] w) = degIso.hom.fixedMap (ψ₀ (a ⊗ₜ[ℤ] w)) := by
          dsimp only [ψ, ψDeg, LinearEquiv.trans_apply]
          exact hnat_deg.trans (congrArg degIso.hom.fixedMap (by
            let I := TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) (gl2BaseChange k V)
            change I.hom.hom (I.symm.hom.hom (ψ₀ (a ⊗ₜ[ℤ] w))) = ψ₀ (a ⊗ₜ[ℤ] w)
            rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
            change (I.inv ≫ I.hom).hom (ψ₀ (a ⊗ₜ[ℤ] w)) = _
            rw [I.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]))
        rw [h1]
        erw [TauCeti.Comodule.Hom.fixedMap_apply]
        rw [h0]
        change degToPoly (degIso.hom (a ⊗ₜ[ℤ] w.1)) = _
        simp [degIso, matrixCoordDegBaseChangeIsoGen, matrixCoordRingBaseChangeEquiv]
        rfl
      have hψv_mem : degToPoly (ψ (1 ⊗ₜ[ℤ] v)).1 ∈ traceDetSubalgebra k r :=
        (gl2Invariants_matrixCoordRing_field_eq_traceDet k r _).mp
          ((degObj_mem_gl2Fixed_iff k (ψ (1 ⊗ₜ[ℤ] v)).1).mp (ψ (1 ⊗ₜ[ℤ] v)).2)
      let T : Subalgebra k (matrixCoordRing k r) :=
        { carrier := Submodule.span k
            (Set.range fun q : traceDetSubalgebra ℤ r ↦ MvPolynomial.map (Int.castRingHom k) q.1)
          mul_mem' := fun {x y} hx hy ↦ by
            refine Submodule.span_induction (fun x' hx' ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
            refine Submodule.span_induction (fun y' hy' ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
            rcases hx' with ⟨qx, rfl⟩; rcases hy' with ⟨qy, rfl⟩
            exact Submodule.subset_span ⟨⟨qx.1 * qy.1, (traceDetSubalgebra ℤ r).mul_mem qx.2 qy.2⟩,
              by simp⟩
          one_mem' := Submodule.subset_span ⟨1, by simp⟩
          add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
          zero_mem' := Submodule.zero_mem _
          algebraMap_mem' := fun c ↦ by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, by simp⟩) }
      have hT : traceDetSubalgebra k r ≤ T := by
        refine Algebra.adjoin_le ?_
        rintro x (⟨i, rfl⟩ | ⟨w, rfl⟩)
        · exact Submodule.subset_span ⟨⟨matDet ℤ i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩,
            by simp [matDet, coordMat, Matrix.det_fin_two]⟩
        · refine Submodule.subset_span ⟨⟨matTrWord ℤ w, Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩)⟩, ?_⟩
          simp [matTrWord, Matrix.trace_fin_two]
          have hprod : ∀ l : List (Fin r), ∀ a b,
              MvPolynomial.map (Int.castRingHom k) ((l.map (coordMat ℤ)).prod a b) =
                (l.map (coordMat k)).prod a b := fun l ↦ by
            induction l with
            | nil => intro a b; simp [Matrix.one_apply]
            | cons i t ih =>
              intro a b
              simp [Matrix.mul_apply, Fin.sum_univ_two, coordMat, ih]
          rw [hprod w 0 0, hprod w 1 1]
      have hspan : ∀ y : matrixCoordRing k r, y ∈ T.toSubmodule →
          ∃ u : k ⊗[ℤ] Ad, degToPoly (ψ (Ad.subtype.baseChange k u)).1 =
            MvPolynomial.homogeneousComponent d y := fun y hy ↦ by
        have hadd : ∀ x y : gl2Fixed k (matrixCoordDegObj k r d),
            degToPoly (x + y).1 = degToPoly x.1 + degToPoly y.1 := fun x y ↦ by
          erw [Submodule.coe_add]; rfl
        have hsmul : ∀ (a : k) (x : gl2Fixed k (matrixCoordDegObj k r d)),
            degToPoly (a • x).1 = a • degToPoly x.1 := fun a x ↦ by
          erw [Submodule.coe_smul]; rfl
        refine Submodule.span_induction (fun z hz ↦ ?_) ⟨0, by
            rw [map_zero, map_zero]
            have h01 : ((0 : gl2Fixed k (matrixCoordDegObj k r d)).1) = 0 := ZeroMemClass.coe_zero _
            have h02 : ((0 : matrixCoordDegObj k r d).1 : matrixCoordRing k r) = 0 :=
              Submodule.coe_zero
            change degToPoly (0 : gl2Fixed k (matrixCoordDegObj k r d)).1 = _
            rw [h01]
            change ((0 : matrixCoordDegObj k r d).1 : matrixCoordRing k r) = _
            rw [h02, map_zero]
            rfl⟩
          (fun _ _ _ _ ⟨ua, hua⟩ ⟨ub, hub⟩ ↦ ⟨ua + ub, by
            rw [map_add, map_add, hadd, hua, hub, map_add]⟩)
          (fun a _ _ ⟨ua, hua⟩ ↦ ⟨a • ua, by
            rw [map_smul, map_smul, hsmul, hua, map_smul]⟩) hy
        rcases hz with ⟨q, rfl⟩
        let qd := MvPolynomial.homogeneousComponent d q.1
        have hqd_mem : qd ∈ traceDetSubalgebra ℤ r := homogeneousComponent_mem_traceDetSubalgebra q.2 d
        have hqd_deg : qd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d q.1
        have hqd_fix : (⟨qd, hqd_deg⟩ : V) ∈ gl2Fixed ℤ V :=
          (degObj_mem_gl2Fixed_iff ℤ ⟨qd, hqd_deg⟩).mpr (traceDetSubalgebra_le_fixed ℤ ℤ r hqd_mem)
        refine ⟨(1 : k) ⊗ₜ[ℤ] ⟨⟨⟨qd, hqd_deg⟩, hqd_fix⟩, hqd_mem⟩, ?_⟩
        rw [LinearMap.baseChange_tmul, Submodule.coe_subtype, hψ_tmul, map_one, one_mul]
        ext m
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent,
          MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
        split_ifs <;> simp
      obtain ⟨u, hu⟩ := hspan (degToPoly (ψ (1 ⊗ₜ[ℤ] v)).1) (hT hψv_mem)
      have hcomp_eq : MvPolynomial.homogeneousComponent d (degToPoly (ψ (1 ⊗ₜ[ℤ] v)).1) =
          degToPoly (ψ (1 ⊗ₜ[ℤ] v)).1 := by
        dsimp only [degToPoly]
        rw [MvPolynomial.homogeneousComponent_of_mem (ψ (1 ⊗ₜ[ℤ] v)).1.2]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hcomp_eq] at hu
      have hu' : Ad.subtype.baseChange k u = (1 : k) ⊗ₜ[ℤ] v :=
        ψ.injective (Subtype.ext (Subtype.ext hu))
      have h0 : (1 : k) ⊗ₜ[ℤ] Ad.mkQ v = 0 := by
        have hcomp0 : Ad.mkQ.comp Ad.subtype = 0 :=
          LinearMap.ext fun z ↦ (Submodule.Quotient.mk_eq_zero Ad).mpr z.2
        have h1 := congrArg (Ad.mkQ.baseChange k) hu'
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp0,
          LinearMap.baseChange_zero, LinearMap.zero_apply, LinearMap.baseChange_tmul] at h1
        exact h1.symm
      calc c ⊗ₜ[ℤ] Ad.mkQ v
          = (c • (1 : k)) ⊗ₜ[ℤ] Ad.mkQ v := by simp
        _ = c • ((1 : k) ⊗ₜ[ℤ] Ad.mkQ v) := (TensorProduct.smul_tmul' c 1 _).symm
        _ = 0 := by rw [h0, smul_zero]
  have hQ0 : Ad.mkQ ⟨fDeg, hfDeg⟩ = 0 := @Subsingleton.elim _ hsubQ _ 0
  exact (Submodule.Quotient.mk_eq_zero Ad).mp hQ0

end DonkinFFTHelper

end RationalGL2
