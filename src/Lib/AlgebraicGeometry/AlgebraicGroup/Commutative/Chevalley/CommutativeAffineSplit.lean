module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torus
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Unipotent
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Radical
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Splitting of smooth connected commutative affine groups over a perfect field

Over any perfect field `k`, every smooth geometrically connected commutative affine group scheme
`L` of finite type splits as a direct product `T × U` of a torus `T` and a smooth unipotent
group `U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite WithConv
open scoped TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

open TauCeti

section HopfAlgebraSplitting

private lemma torus_mapBaseChangeHopfIdeal {k K₁ K₂ : Type} [Field k] [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] (e : K₁ ≃ₐ[k] K₂) {H : FiniteTypeCommHopfAlgCat.{0, 0} k}
    (J : HopfIdeal K₁ (CommHopfAlgCat.baseChange (K := K₁) H.obj))
    (hJ : torusCommHopfAlgProperty K₁
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H) J)) :
    torusCommHopfAlgProperty K₂
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K₂) H)
        (CommHopfAlgCat.mapBaseChangeHopfIdeal e J)) := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  have _ : IsScalarTower k K₁ K₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let t := CommHopfAlgCat.baseChangeTowerIso (E := K₁) k K₂ H.obj
  have hcomap := CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso
    (H := H.obj) e (fun _ ↦ rfl) J
  let qIso : FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K₂) H)
        (CommHopfAlgCat.mapBaseChangeHopfIdeal e J) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K₂)
        (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K₁) H) J) :=
    ObjectProperty.isoMk _ <| CommHopfAlgCat.quotientIsoOfComapEq t.symm
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K₂) J) hcomap.symm ≪≫
      CommHopfAlgCat.quotientBaseChangeIso (K := K₂) J
  exact (torusCommHopfAlgProperty K₂).prop_of_iso qIso.symm
    (torusCommHopfAlgProperty.baseChange K₂ hJ)

private lemma isMaximalTorus_mapBaseChangeHopfIdeal {k K₁ K₂ : Type} [Field k] [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] (e : K₁ ≃ₐ[k] K₂) {H : FiniteTypeCommHopfAlgCat.{0, 0} k}
    {I : HopfIdeal K₁ (CommHopfAlgCat.baseChange (K := K₁) H.obj)}
    (hI : HopfIdeal.IsMaximalTorus K₁ (CommHopfAlgCat.baseChange (K := K₁) H.obj) I) :
    HopfIdeal.IsMaximalTorus K₂ (CommHopfAlgCat.baseChange (K := K₂) H.obj)
      (CommHopfAlgCat.mapBaseChangeHopfIdeal e I) := by
  rw [HopfIdeal.isMaximalTorus_iff] at hI ⊢
  refine ⟨torus_mapBaseChangeHopfIdeal e I hI.1, fun J' hJ' hle ↦ ?_⟩
  have hle' : CommHopfAlgCat.mapBaseChangeHopfIdeal e.symm J' ≤ I := by
    rw [← CommHopfAlgCat.mapBaseChangeHopfIdeal_le_mapBaseChangeHopfIdeal_iff e]
    simpa only [CommHopfAlgCat.mapBaseChangeHopfIdeal_mapBaseChangeHopfIdeal_symm] using hle
  simpa only [CommHopfAlgCat.mapBaseChangeHopfIdeal_mapBaseChangeHopfIdeal_symm] using
    (CommHopfAlgCat.mapBaseChangeHopfIdeal_le_mapBaseChangeHopfIdeal_iff e _ _).mpr
      (hI.2 _ (torus_mapBaseChangeHopfIdeal e.symm J' hJ') hle')

private def jordanSplitHom {k : Type} [Field k] (H : _root_.CommHopfAlgCat.{0} k)
    [Coalgebra.IsCocomm k H] (J_s J_u : HopfIdeal k H) :
    H ⟶ _root_.CommHopfAlgCat.of k
      (_root_.CommHopfAlgCat.quotient H J_s ⊗[k] _root_.CommHopfAlgCat.quotient H J_u) :=
  _root_.CommHopfAlgCat.ofHom ((Bialgebra.TensorProduct.map (_root_.CommHopfAlgCat.mkQuotient H J_s).hom
    (_root_.CommHopfAlgCat.mkQuotient H J_u).hom).comp (Bialgebra.comulBialgHom k H))

private lemma jordanSplitHom_bijective_on_points {K : Type} [Field K] [IsAlgClosed K]
    (H : Type) [CommRing H] [_root_.HopfAlgebra K H] [Algebra.FiniteType K H]
    [IsReduced H] [Coalgebra.IsCocomm K H] (A : CommAlgCat.{0} K) :
    Function.Bijective ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor (jordanSplitHom
      (_root_.CommHopfAlgCat.of K H)
      (HopfIdeal.ker (HopfAlgebra.Point.semisimplePartBialgHom K H))
      (HopfIdeal.ker (HopfAlgebra.Point.unipotentPartBialgHom K H)))).app A) := by
  let H₀ := _root_.CommHopfAlgCat.of K H
  let I_s := HopfIdeal.ker (HopfAlgebra.Point.semisimplePartBialgHom K H)
  let I_u := HopfIdeal.ker (HopfAlgebra.Point.unipotentPartBialgHom K H)
  let eProd := AffineGroup.Product.pointsMulEquiv (R := K)
    (H₁ := _root_.CommHopfAlgCat.quotient H₀ I_s)
    (H₂ := _root_.CommHopfAlgCat.quotient H₀ I_u) (A := A)
  have hformula (p : WithConv ((_root_.CommHopfAlgCat.quotient H₀ I_s ⊗[K]
      _root_.CommHopfAlgCat.quotient H₀ I_u) →ₐ[K] A)) :
      (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (jordanSplitHom H₀ I_s I_u)).app A p =
        CommHopfAlgCat.quotientPointsHom H₀ I_s A (eProd p).1 *
          CommHopfAlgCat.quotientPointsHom H₀ I_u A (eProd p).2 := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv,
      AlgHom.comp_apply]
    have hp : p.ofConv = Algebra.TensorProduct.productMap (eProd p).1.ofConv (eProd p).2.ofConv := by
      simpa only [eProd, AffineGroup.Product.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv]
        using congrArg WithConv.ofConv (eProd.symm_apply_apply p).symm
    have hx' : p.ofConv ((Bialgebra.TensorProduct.map (_root_.CommHopfAlgCat.mkQuotient H₀ I_s).hom
          (_root_.CommHopfAlgCat.mkQuotient H₀ I_u).hom) (Bialgebra.comulBialgHom K H x)) =
        (Algebra.TensorProduct.productMap
          (CommHopfAlgCat.quotientPointsHom H₀ I_s A (eProd p).1).ofConv
          (CommHopfAlgCat.quotientPointsHom H₀ I_u A (eProd p).2).ofConv)
          (Coalgebra.comul (R := K) (A := H) x) := by
      have hcomp :
          (Algebra.TensorProduct.productMap (eProd p).1.ofConv (eProd p).2.ofConv).comp
            (Bialgebra.TensorProduct.map (_root_.CommHopfAlgCat.mkQuotient H₀ I_s).hom
              (_root_.CommHopfAlgCat.mkQuotient H₀ I_u).hom).toAlgHom =
            Algebra.TensorProduct.productMap
              ((eProd p).1.ofConv.comp (_root_.CommHopfAlgCat.mkQuotient H₀ I_s).hom.toAlgHom)
              ((eProd p).2.ofConv.comp (_root_.CommHopfAlgCat.mkQuotient H₀ I_u).hom.toAlgHom) :=
        Algebra.TensorProduct.ext' fun a b ↦ by simp
      rw [hp, CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply,
        WithConv.ofConv_toConv, WithConv.ofConv_toConv]
      exact AlgHom.congr_fun hcomp (Bialgebra.comulBialgHom K H x)
    change p.ofConv ((Bialgebra.TensorProduct.map _ _) (Bialgebra.comulBialgHom K H x)) = _
    rw [hx', AlgHom.convMul_apply]
    change (Algebra.TensorProduct.productMap _ _).toLinearMap (Coalgebra.comul (R := K) (A := H) x) = _
    induction Coalgebra.comul (R := K) (A := H) x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  constructor
  · intro p q hpq
    rw [hformula p, hformula q] at hpq
    let W := WithConv ((_root_.CommHopfAlgCat.quotient H₀ I_s ⊗[K]
      _root_.CommHopfAlgCat.quotient H₀ I_u) →ₐ[K] A)
    let mkS (r : W) : CommHopfAlgCat.quotientPointsSubgroup H₀ I_s A :=
      ⟨_, CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H₀ I_s A (eProd r).1⟩
    let mkU (r : W) : CommHopfAlgCat.quotientPointsSubgroup H₀ I_u A :=
      ⟨_, CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H₀ I_u A (eProd r).2⟩
    have heq : (HopfAlgebra.Point.jordanFactorsMulEquiv K H A).symm (mkS p, mkU p) =
        (HopfAlgebra.Point.jordanFactorsMulEquiv K H A).symm (mkS q, mkU q) := by
      rw [HopfAlgebra.Point.jordanFactorsMulEquiv_symm_apply,
        HopfAlgebra.Point.jordanFactorsMulEquiv_symm_apply]
      exact hpq
    have hinj := (HopfAlgebra.Point.jordanFactorsMulEquiv K H A).symm.injective heq
    exact eProd.injective (Prod.ext
      (CommHopfAlgCat.quotientPointsHom_injective H₀ I_s A (congrArg (fun z ↦ z.1.val) hinj))
      (CommHopfAlgCat.quotientPointsHom_injective H₀ I_u A (congrArg (fun z ↦ z.2.val) hinj)))
  · intro g
    let su := HopfAlgebra.Point.jordanFactorsMulEquiv K H A g
    refine ⟨eProd.symm (CommHopfAlgCat.liftQuotientPoint H₀ I_s A su.1.val
        ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H₀ I_s A su.1.val).mp su.1.property),
      CommHopfAlgCat.liftQuotientPoint H₀ I_u A su.2.val
        ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H₀ I_u A su.2.val).mp su.2.property)), ?_⟩
    rw [hformula, eProd.apply_symm_apply, CommHopfAlgCat.quotientPointsHom_liftQuotientPoint,
      CommHopfAlgCat.quotientPointsHom_liftQuotientPoint,
      ← HopfAlgebra.Point.jordanFactorsMulEquiv_symm_apply]
    exact (HopfAlgebra.Point.jordanFactorsMulEquiv K H A).left_inv g

private lemma baseChange_quotient_tmul {k K : Type} [Field k] [Field K] [Algebra k K]
    {H : _root_.CommHopfAlgCat.{0} k} (J : HopfIdeal k H)
    {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)}
    (hJI : CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = I) (a : H) :
    ((CommHopfAlgCat.quotientBaseChangeIso (K := K) J).symm ≪≫ eqToIso (congrArg _ hJI)).hom.hom
        ((1 : K) ⊗ₜ[k] (_root_.CommHopfAlgCat.mkQuotient H J).hom a) =
      (_root_.CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H) I).hom ((1 : K) ⊗ₜ[k] a) := by
  have hcomp : CommHopfAlgCat.baseChangeMap (K := K) (_root_.CommHopfAlgCat.mkQuotient H J) ≫
      ((CommHopfAlgCat.quotientBaseChangeIso (K := K) J).symm ≪≫ eqToIso (congrArg _ hJI)).hom =
      _root_.CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H) I := by
    have h1 : CommHopfAlgCat.baseChangeMap (K := K) (_root_.CommHopfAlgCat.mkQuotient H J) ≫
        (CommHopfAlgCat.quotientBaseChangeIso (K := K) J).inv = _root_.CommHopfAlgCat.mkQuotient _ _ :=
      (cancel_mono (CommHopfAlgCat.quotientBaseChangeIso (K := K) J).hom).mp (by simp)
    dsimp [Iso.trans]; rw [← Category.assoc, h1]; subst hJI; simp
  simpa [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul] using
    congrArg (fun f : CommHopfAlgCat.baseChange (K := K) H ⟶ _ ↦ f.hom ((1 : K) ⊗ₜ[k] a)) hcomp

private lemma isIso_baseChange_jordanSplitHom {k : Type} [Field k]
    (H : FiniteTypeCommHopfAlgCat.{0, 0} k) [Algebra.Smooth k H] [Coalgebra.IsCocomm k H]
    (J_s J_u : HopfIdeal k H.obj)
    (hJ_s : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) J_s =
      HopfIdeal.ker (HopfAlgebra.Point.semisimplePartBialgHom (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)))
    (hJ_u : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) J_u =
      HopfIdeal.ker (HopfAlgebra.Point.unipotentPartBialgHom (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))) :
    IsIso (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k)
      (jordanSplitHom H.obj J_s J_u)) := by
  let K := AlgebraicClosure k
  let H_K := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : IsReduced H_K := isReduced_of_smooth K H_K
  let I_s := HopfIdeal.ker (HopfAlgebra.Point.semisimplePartBialgHom K H_K)
  let I_u := HopfIdeal.ker (HopfAlgebra.Point.unipotentPartBialgHom K H_K)
  let e_s := (CommHopfAlgCat.quotientBaseChangeIso (K := K) J_s).symm ≪≫ eqToIso (congrArg (_root_.CommHopfAlgCat.quotient H_K.obj) hJ_s)
  let e_u := (CommHopfAlgCat.quotientBaseChangeIso (K := K) J_u).symm ≪≫ eqToIso (congrArg (_root_.CommHopfAlgCat.quotient H_K.obj) hJ_u)
  let eTensor := _root_.CommHopfAlgCat.isoMk (Bialgebra.TensorProduct.baseChangeTensorBialgEquiv k K
    (_root_.CommHopfAlgCat.quotient H.obj J_s) (_root_.CommHopfAlgCat.quotient H.obj J_u)) ≪≫ _root_.CommHopfAlgCat.tensorProductCongr e_s e_u
  have hcomm : CommHopfAlgCat.baseChangeMap (K := K) (jordanSplitHom H.obj J_s J_u) ≫ eTensor.hom =
      jordanSplitHom H_K.obj I_s I_u := by
    apply _root_.CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun x ↦ ?_)
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply]
    change eTensor.hom.hom ((CommHopfAlgCat.baseChangeMap (K := K)
        (jordanSplitHom H.obj J_s J_u)).hom ((1 : K) ⊗ₜ[k] x)) =
      (jordanSplitHom H_K.obj I_s I_u).hom ((1 : K) ⊗ₜ[k] x)
    rw [CommHopfAlgCat.baseChangeMap_apply_tmul]
    change eTensor.hom.hom ((1 : K) ⊗ₜ[k] (Bialgebra.TensorProduct.map _ _).toLinearMap
        (Coalgebra.comul (R := k) (A := H.obj) x)) =
      (Bialgebra.TensorProduct.map _ _).toLinearMap (Coalgebra.comul (R := K) (A := H_K.obj) ((1 : K) ⊗ₜ[k] x))
    rw [TauCeti.Coalgebra.baseChange_comul_tmul]
    change eTensor.hom.hom ((1 : K) ⊗ₜ[k] (Bialgebra.TensorProduct.map _ _).toLinearMap
        (Coalgebra.comul (R := k) (A := H.obj) x)) =
      (Bialgebra.TensorProduct.map _ _).toLinearMap
        ((TensorProduct.AlgebraTensorModule.distribBaseChange k K H.obj H.obj).toLinearMap
          ((1 : K) ⊗ₜ[k] Coalgebra.comul (R := k) (A := H.obj) x))
    induction Coalgebra.comul (R := k) (A := H.obj) x using TensorProduct.inductionOn with
    | tmul a b =>
      calc eTensor.hom.hom ((1 : K) ⊗ₜ[k] (Bialgebra.TensorProduct.map
            (_root_.CommHopfAlgCat.mkQuotient H.obj J_s).hom
            (_root_.CommHopfAlgCat.mkQuotient H.obj J_u).hom (a ⊗ₜ[k] b)))
          = e_s.hom.hom ((1 : K) ⊗ₜ[k] (_root_.CommHopfAlgCat.mkQuotient H.obj J_s).hom a) ⊗ₜ[K]
              e_u.hom.hom ((1 : K) ⊗ₜ[k] (_root_.CommHopfAlgCat.mkQuotient H.obj J_u).hom b) := by simp [eTensor]
        _ = (_root_.CommHopfAlgCat.mkQuotient H_K.obj I_s).hom ((1 : K) ⊗ₜ[k] a) ⊗ₜ[K]
              (_root_.CommHopfAlgCat.mkQuotient H_K.obj I_u).hom ((1 : K) ⊗ₜ[k] b) := by
            rw [baseChange_quotient_tmul J_s hJ_s a, baseChange_quotient_tmul J_u hJ_u b]
        _ = _ := rfl
    | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
  have hiso : IsIso (jordanSplitHom H_K.obj I_s I_u) := by
    have : IsIso (_root_.CommHopfAlgCat.Hom.mapPointsFunctor.{0, 0, 0} (jordanSplitHom H_K.obj I_s I_u)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun A ↦ (ConcreteCategory.isIso_iff_bijective _).2 (jordanSplitHom_bijective_on_points H_K A)
    exact CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor _
  rw [← hcomm] at hiso; exact IsIso.of_isIso_comp_right _ eTensor.hom

/-- **Hopf-algebra splitting over a perfect field:** Every smooth geometrically connected
cocommutative finite-type commutative Hopf algebra over a perfect field `k` is isomorphic to the
tensor product of a torus coordinate Hopf algebra and a smooth unipotent coordinate Hopf algebra. -/
theorem exists_torus_unipotent_tensorIso_of_perfectField
    (k : Type) [Field k] [PerfectField k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} k)
    [Algebra.Smooth k H] [Coalgebra.IsCocomm k H]
    (hconn : TauCeti.geometricallyConnectedCommHopfAlgProperty k H.obj) :
    ∃ (T_H U_H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} k),
      TauCeti.torusCommHopfAlgProperty k T_H ∧
      TauCeti.smoothUnipotentCommHopfAlgProperty k U_H ∧
      Nonempty (H.obj ≅ _root_.CommHopfAlgCat.of k (T_H ⊗[k] U_H)) := by
  let K := AlgebraicClosure k
  let H_K := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : IsReduced H_K := isReduced_of_smooth K H_K
  have hconn_K : geometricallyConnectedCommHopfAlgProperty K H_K.obj :=
    geometricallyConnectedCommHopfAlgProperty.baseChange k K H.obj hconn
  let I_s := HopfIdeal.ker (HopfAlgebra.Point.semisimplePartBialgHom K H_K)
  let I_u := HopfIdeal.ker (HopfAlgebra.Point.unipotentPartBialgHom K H_K)
  have hmax_s : HopfIdeal.IsMaximalTorus K H_K.obj I_s :=
    HopfAlgebra.Point.isMaximalTorus_ker_semisimplePartBialgHom K H_K hconn_K
  have hgal : IsGalois k K := {}
  obtain ⟨J_s, hJ_s, -⟩ := (CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff
      (H := H.obj) (L := K) I_s).mpr fun σ ↦
    (HopfAlgebra.Point.isMaximalTorus_iff_eq_ker_semisimplePartBialgHom K H_K hconn_K _).mp
      (isMaximalTorus_mapBaseChangeHopfIdeal σ hmax_s)
  let J_u := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H
  have hJ_u : CommHopfAlgCat.baseChangeHopfIdeal (K := K) J_u = I_u :=
    (FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_unipotentRadicalDefiningIdeal_of_perfectField
      (K := K) H hconn (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k H.obj)).trans
      (HopfAlgebra.Point.unipotentRadicalDefiningIdeal_eq_ker_unipotentPartBialgHom K H_K hconn_K)
  let T_H := FiniteTypeCommHopfAlgCat.quotient H J_s
  let U_H := FiniteTypeCommHopfAlgCat.unipotentRadical H
  have hT_split :
      splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) T_H) := by
    let e_s : FiniteTypeCommHopfAlgCat.baseChange (K := K) T_H ≅
        FiniteTypeCommHopfAlgCat.of K (HopfAlgebra.Point.semisimpleFactor K H_K) :=
      ObjectProperty.isoMk _ ((CommHopfAlgCat.quotientBaseChangeIso (K := K) J_s).symm ≪≫
        eqToIso (congrArg (_root_.CommHopfAlgCat.quotient H_K.obj) hJ_s))
    let _ : _root_.IsReduced (HopfAlgebra.Point.semisimpleFactor K H_K) := isReduced_of_smooth K _
    let _ : ConnectedSpace (PrimeSpectrum (HopfAlgebra.Point.semisimpleFactor K H_K)) := (hconn_K.image
      (_root_.CommHopfAlgCat.ofHom (HopfAlgebra.Point.semisimplePartBialgHom K H_K))).connectedSpace
    exact (splitTorusCommHopfAlgProperty K).prop_of_iso e_s.symm
      (splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top _
        (HopfAlgebra.Point.groupLikeSetSpan_semisimpleFactor_eq_top K H_K))
  have hisoK := isIso_baseChange_jordanSplitHom H J_s J_u hJ_s hJ_u
  let fLin : H.obj →ₗ[k] (T_H ⊗[k] U_H) := (jordanSplitHom H.obj J_s J_u).hom.toLinearMap
  have hbij : Function.Bijective (jordanSplitHom H.obj J_s J_u).hom := by
    change Function.Bijective fLin
    rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := k) (M := K) (f := fLin)]
    exact ConcreteCategory.bijective_of_isIso (CommHopfAlgCat.baseChangeMap (K := K) (jordanSplitHom H.obj J_s J_u))
  have : IsIso ((forget (_root_.CommHopfAlgCat.{0} k)).map (jordanSplitHom H.obj J_s J_u)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (jordanSplitHom H.obj J_s J_u) :=
    isIso_of_reflects_iso (jordanSplitHom H.obj J_s J_u) (forget (_root_.CommHopfAlgCat.{0} k))
  exact ⟨T_H, U_H, torusCommHopfAlgProperty.of_baseChange k K T_H hT_split,
    FiniteTypeCommHopfAlgCat.smoothUnipotent_unipotentRadical H, ⟨asIso (jordanSplitHom H.obj J_s J_u)⟩⟩

end HopfAlgebraSplitting

section SchemeSplitting

private noncomputable def hopfSpecTensorIso {k : Type} [Field k]
    (H₁ H₂ : _root_.CommHopfAlgCat.{0} k) :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj
        (op (_root_.CommHopfAlgCat.of k (H₁ ⊗[k] H₂))) ≅
      Grp.mk (((AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op H₁)).X ⊗
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op H₂)).X) := by
  let G₁ := (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op H₁)
  let G₂ := (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op H₂)
  let G₁₂ := (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op (_root_.CommHopfAlgCat.of k (H₁ ⊗[k] H₂)))
  let π₁ : G₁₂ ⟶ G₁ := (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map (_root_.CommHopfAlgCat.ofHom
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))).op
  let π₂ : G₁₂ ⟶ G₂ := (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map (_root_.CommHopfAlgCat.ofHom
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))).op
  let φ : G₁₂ ⟶ G₁ ⊗ G₂ := CartesianMonoidalCategory.lift π₁ π₂
  have hG₁ : G₁.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k H₁)) := (hopfSpec_obj_X_hom k H₁).trans (Category.id_comp _)
  have hG₂ : G₂.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k H₂)) := (hopfSpec_obj_X_hom k H₂).trans (Category.id_comp _)
  let eScheme : (G₁.X ⊗ G₂.X).left ≅ G₁₂.X.left := Limits.pullback.congrHom hG₁ hG₂ ≪≫ pullbackSpecIso k H₁ H₂
  have hπ₁ : π₁.hom.hom.left = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : H₁ →+* H₁ ⊗[k] H₂)) := by
    change ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)).toAlgHom).op).left = _
    rw [TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom]; exact algSpec_map_left_ofAlgHom k _
  have hπ₂ : π₂.hom.hom.left = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : H₂ →ₐ[k] H₁ ⊗[k] H₂).toRingHom) := by
    change ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      (TauCeti.Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)).toAlgHom).op).left = _
    rw [TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom]; exact algSpec_map_left_ofAlgHom k _
  have hφ : φ.hom.hom.left = eScheme.inv := by
    apply CategoryTheory.Over.tensorObj_ext
    · exact ((by simp [φ] : φ.hom.hom.left ≫ Limits.pullback.fst G₁.X.hom G₂.X.hom =
          π₁.hom.hom.left).trans hπ₁).trans ((Category.assoc _ _ _).trans <|
        (congrArg ((pullbackSpecIso k H₁ H₂).inv ≫ ·) ((congrArg
          (· ≫ Limits.pullback.fst G₁.X.hom G₂.X.hom) (Limits.pullback.congrHom_inv hG₁ hG₂)).trans
          ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))).trans
        (pullbackSpecIso_inv_fst k H₁ H₂)).symm
    · exact ((by simp [φ] : φ.hom.hom.left ≫ Limits.pullback.snd G₁.X.hom G₂.X.hom =
          π₂.hom.hom.left).trans hπ₂).trans ((Category.assoc _ _ _).trans <|
        (congrArg ((pullbackSpecIso k H₁ H₂).inv ≫ ·) ((congrArg
          (· ≫ Limits.pullback.snd G₁.X.hom G₂.X.hom) (Limits.pullback.congrHom_inv hG₁ hG₂)).trans
          ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)))).trans
        (pullbackSpecIso_inv_snd k H₁ H₂)).symm
  have : IsIso ((CategoryTheory.Over.forget (Spec (CommRingCat.of k))).map φ.hom.hom) :=
    show IsIso φ.hom.hom.left from hφ ▸ inferInstance
  have : IsIso ((Mon.forget (CategoryTheory.Over (Spec (CommRingCat.of k)))).map φ.hom) :=
    isIso_of_reflects_iso φ.hom.hom (CategoryTheory.Over.forget (Spec (CommRingCat.of k)))
  have : IsIso ((Grp.forget₂Mon (CategoryTheory.Over (Spec (CommRingCat.of k)))).map φ) :=
    isIso_of_reflects_iso φ.hom (Mon.forget (CategoryTheory.Over (Spec (CommRingCat.of k))))
  have : IsIso φ :=
    isIso_of_reflects_iso φ (Grp.forget₂Mon (CategoryTheory.Over (Spec (CommRingCat.of k))))
  exact asIso φ

/-- **Scheme-level splitting over a perfect field:** Every smooth geometrically connected
commutative finite-type affine group scheme over a perfect field `k` splits as a product
`T × U` of a torus and a smooth unipotent group scheme. -/
theorem exists_torus_unipotent_iso_of_perfectField
    (k : Type) [Field k] [PerfectField k]
    (L : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    [IsCommMonObj L.obj.obj.X] [Smooth L.obj.obj.X.hom]
    [GeometricallyConnected L.obj.obj.X.hom] :
    ∃ (T U : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)),
      TauCeti.torusAffineGroupSchemeProperty k T ∧
      TauCeti.smoothUnipotentAffineGroupSchemeProperty k U ∧
      Nonempty (L.obj.obj ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let F := (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι ⋙
    (affineGroupSchemeProperty (CommRingCat.of k)).ι
  let objIso (X : FiniteTypeCommHopfAlgCat.{0, 0} k) := F.mapIso
    (finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k (op X)).symm
  let H : FiniteTypeCommHopfAlgCat.{0, 0} k := (E.inverse.obj L).unop
  let eL_spec : (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (op H.obj) ≅ L.obj.obj :=
    objIso H ≪≫ F.mapIso (E.counitIso.app L)
  have hsmooth : Algebra.Smooth k H := (smooth_iff_algebraSmooth_coordinate k L).mp inferInstance
  have hcocomm : Coalgebra.IsCocomm k H :=
    (isCocomm_iff_isCommMonObj_hopfSpec k H.obj).mpr (isCommMonObj_of_grp_iso eL_spec.symm inferInstance)
  have hconn : geometricallyConnectedCommHopfAlgProperty k H.obj :=
    (geometricallyConnected_iff_geometricallyConnected_coordinate k L).mp inferInstance
  obtain ⟨T_H, U_H, hT_H, hU_H, ⟨eH⟩⟩ := exists_torus_unipotent_tensorIso_of_perfectField k H hconn
  let T := E.functor.obj (op T_H)
  let U := E.functor.obj (op U_H)
  have hT : torusAffineGroupSchemeProperty k T := by
    change ((torusAffineGroupSchemeProperty k).inverseImage E.functor) (op T_H); rw [torusAffineGroupSchemeProperty_inverseImage]; exact hT_H
  have hU : smoothUnipotentAffineGroupSchemeProperty k U := by
    change ((smoothUnipotentAffineGroupSchemeProperty k).inverseImage E.functor) (op U_H); rw [smoothUnipotentAffineGroupSchemeProperty_inverseImage]; exact hU_H
  exact ⟨T, U, hT, hU, ⟨eL_spec.symm ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).mapIso eH.symm.op ≪≫
    hopfSpecTensorIso T_H.obj U_H.obj ≪≫ (objIso T_H ⊗ᵢ objIso U_H)⟩⟩

end SchemeSplitting

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
