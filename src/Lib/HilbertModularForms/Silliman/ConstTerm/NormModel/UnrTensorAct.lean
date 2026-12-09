module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.UnrLift
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Tensor-Product Linear Disjointness and Automorphism Transport (`UnrTensorAct`)

Establishes `unrTensorEquiv` (`K(Y_tame_unr U c) ⊗[K(M.Y c)] E ≃ₐ unrCompositum U c E`)
via `linearIndependent_ι_unr` and transports `K(M.Y c)`-automorphisms of `E` to
`K(Y_tame_unr U c)`-automorphisms of `unrCompositum U c E` (`unrTransportActHom`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section UnrTensorAct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Linear-disjointness isomorphism `K(Y_tame_unr U c) ⊗[K(M.Y c)] E ≃ₐ[K(Y_tame_unr U c)] unrCompositum U c E`. -/
def unrTensorEquiv (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)))
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E] :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
      (qExp_Y_glob U.G c).toAlgebra
    letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    ((Y_tame_unr U c).functionField ⊗[(U.G.Y c).functionField] ↥E) ≃ₐ[(Y_tame_unr U c).functionField]
      ↥(unrCompositum U c E) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  have : Module.Free (U.G.Y c).functionField ↥E := Module.Free.of_divisionRing _ _
  let bE := Module.finBasis (U.G.Y c).functionField ↥E
  have hspan : ∀ z : (Y_tame_unr U c).functionField ⊗[(U.G.Y c).functionField] ↥E,
      ∃ f : Fin (Module.finrank (U.G.Y c).functionField ↥E) → (Y_tame_unr U c).functionField,
        z = ∑ i, f i ⊗ₜ[(U.G.Y c).functionField] bE i := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul y e =>
      refine ⟨fun i ↦ y * (dominantFunctionFieldMap (prY_tame_unr U c)).hom (bE.repr e i), ?_⟩
      have hrepr : ∑ i, (bE.repr e i) • bE i = e := bE.sum_repr e
      conv_lhs => rw [← hrepr, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := (TensorProduct.smul_tmul (R := (U.G.Y c).functionField) (bE.repr e i) y (bE i)).symm
      have h2 : (bE.repr e i) • y =
          y * (dominantFunctionFieldMap (prY_tame_unr U c)).hom (bE.repr e i) :=
        (Algebra.smul_def (bE.repr e i) y).trans (mul_comm _ _)
      rw [h1, h2]
    | add x y ihx ihy =>
      obtain ⟨fx, rfl⟩ := ihx
      obtain ⟨fy, rfl⟩ := ihy
      refine ⟨fx + fy, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.add_tmul (fx i) (fy i) (bE i)).symm
  have hlin : LinearIndependent (Y_tame_unr U c).functionField (fun i ↦ ι_unr U c (bE i).1) := by
    have hb_val : LinearIndependent (U.G.Y c).functionField (fun i ↦ (bE i).1) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hg' : ∑ j ∈ s, g j • bE j = 0 := Subtype.ext <| by
        have hs : (∑ j ∈ s, g j • bE j).1 = ∑ j ∈ s, g j • (bE j).1 := by simp
        exact hs.trans hg
      exact (linearIndependent_iff'.mp bE.linearIndependent s g hg') i hi
    exact linearIndependent_ι_unr U c (fun i ↦ (bE i).1) hb_val
  have hinj : Function.Injective (unrLiftHom U c E) :=
      (injective_iff_map_eq_zero (unrLiftHom U c E)).mpr fun z hz ↦ by
    obtain ⟨f, rfl⟩ := hspan z
    have hval : (unrLiftHom U c E (∑ i, f i ⊗ₜ[(U.G.Y c).functionField] bE i)).1 =
        ∑ i, f i • ι_unr U c (bE i).1 := by
      rw [map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [unrLiftHom_tmul]
      rfl
    have hz_fq : ∑ i, f i • ι_unr U c (bE i).1 = 0 :=
      hval.symm.trans (congrArg Subtype.val hz)
    have hf0 : ∀ i, f i = 0 := fun i ↦
      linearIndependent_iff'.mp hlin Finset.univ f hz_fq i (Finset.mem_univ i)
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hf0 i, TensorProduct.zero_tmul]
  have hsurj : Function.Surjective (unrLiftHom U c E) := fun x ↦ by
    have hx : x.1 ∈ LinearMap.range (unrSpanMap U c bE) := x.2
    obtain ⟨f, hf⟩ := hx
    refine ⟨∑ i, f i ⊗ₜ[(U.G.Y c).functionField] bE i, Subtype.ext ?_⟩
    rw [← hf, map_sum, IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ unrLiftHom_tmul U c E (f i) (bE i)
  AlgEquiv.ofBijective (unrLiftHom U c E) ⟨hinj, hsurj⟩

/-- Transport `K(M.Y c)`-automorphisms of `E` to `K(Y_tame_unr U c)`-automorphisms of `unrCompositum U c E`. -/
def unrTransportActHom (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)))
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E] :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
      (qExp_Y_glob U.G c).toAlgebra
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (↥E ≃ₐ[(U.G.Y c).functionField] ↥E) →*
      (↥(unrCompositum U c E) ≃ₐ[(Y_tame_unr U c).functionField] ↥(unrCompositum U c E)) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  let e := unrTensorEquiv U c E
  { toFun := fun φ ↦
      (e.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl φ)).trans e
    map_one' := AlgEquiv.ext fun x ↦ by
      change e (Algebra.TensorProduct.congr AlgEquiv.refl (1 : ↥E ≃ₐ[(U.G.Y c).functionField] ↥E)
        (e.symm x)) = x
      rw [show (1 : ↥E ≃ₐ[(U.G.Y c).functionField] ↥E) = AlgEquiv.refl from rfl,
        Algebra.TensorProduct.congr_refl]
      exact e.apply_symm_apply x
    map_mul' := fun φ ψ ↦ AlgEquiv.ext fun x ↦ by
      change e (Algebra.TensorProduct.congr AlgEquiv.refl (φ * ψ) (e.symm x)) =
        e (Algebra.TensorProduct.congr AlgEquiv.refl φ
          (e.symm (e (Algebra.TensorProduct.congr AlgEquiv.refl ψ (e.symm x)))))
      rw [e.symm_apply_apply]
      congr 1
      change Algebra.TensorProduct.congr AlgEquiv.refl (φ * ψ) (e.symm x) =
        ((Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans
          (Algebra.TensorProduct.congr AlgEquiv.refl φ)) (e.symm x)
      rw [← Algebra.TensorProduct.congr_trans]
      rfl }

lemma unrTransportActHom_apply_iota (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F)
    (E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)))
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E]
    (φ : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      ↥E ≃ₐ[(U.G.Y c).functionField] ↥E)
    (x : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      ↥E) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
      (qExp_Y_glob U.G c).toAlgebra
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (unrTransportActHom U c E φ ⟨ι_unr U c x.1, mem_unrCompositum_of_mem U c x⟩).1 =
      ι_unr U c (φ x).1 := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  let e := unrTensorEquiv U c E
  have he_tmul (u : ↥E) :
      e (1 ⊗ₜ[(U.G.Y c).functionField] u) = ⟨ι_unr U c u.1, mem_unrCompositum_of_mem U c u⟩ :=
    Subtype.ext <| by
      change (unrLiftHom U c E (1 ⊗ₜ[(U.G.Y c).functionField] u)).1 = ι_unr U c u.1
      rw [unrLiftHom_tmul, map_one, one_mul]
  have hsymm : e.symm ⟨ι_unr U c x.1, mem_unrCompositum_of_mem U c x⟩ =
      1 ⊗ₜ[(U.G.Y c).functionField] x :=
    e.symm_apply_eq.mpr (he_tmul x).symm
  change (e (Algebra.TensorProduct.congr AlgEquiv.refl φ
    (e.symm ⟨ι_unr U c x.1, mem_unrCompositum_of_mem U c x⟩))).1 = ι_unr U c (φ x).1
  rw [hsymm]
  have hc : Algebra.TensorProduct.congr
      (AlgEquiv.refl : (Y_tame_unr U c).functionField ≃ₐ[(Y_tame_unr U c).functionField]
        (Y_tame_unr U c).functionField) φ
      (1 ⊗ₜ[(U.G.Y c).functionField] x) =
      1 ⊗ₜ[(U.G.Y c).functionField] φ x := by simp
  rw [hc, he_tmul]

end UnrTensorAct

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
