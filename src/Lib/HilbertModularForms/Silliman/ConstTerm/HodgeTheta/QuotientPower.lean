module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelBoundaryBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.EquivPower
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.PureDeckCounit
import Mathlib.Tactic.Ring

/-!
# Quotient-Model Tensor Power and Equivariant `eℒ`/`heℒ` Combinator

1. `quotientProjPowModelOverTensorPow`: raises any `Q : S7QuotientProjPowModelOver L M₀` to its
   `k`-th tensor power (`0 < k`), keeping `vg`, `hσ`, `qDesc`, `sBase`, `hπ_over` definitionally
   unchanged and setting `ℒ_even := TauCeti.tensorPow Q.toPow.toQuot.ℒ_even k`.
2. `equivHodgeQuotientIsoOfPower` & `linearizationEquiv_equivHodgeQuotientIsoOfPower`: upgrades
   any non-equivariant `e₀ : jπ^* ℒ₀ ≅ H.ω^{⊗ (2 * m₀)}` on `H.U'` to a strictly `G`-equivariant
   `eℒ : jπ^* Q.ℒ_even ≅ H.ω^{⊗ (2 * H.m)}` whenever `Q.ℒ_even ≅ ℒ₀^{⊗ |G|}` and
   `H.m = m₀ * |G|`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  MvPolynomial NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

section QuotientModelTensorPow

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Raises any `S7QuotientProjPowModelOver L M₀` to the `k`-th tensor power (`0 < k`), keeping
the exact same `vg`, `hσ`, `qDesc`, `sBase`, `hπ_over` and setting
`ℒ_even := TauCeti.tensorPow Q.toPow.toQuot.ℒ_even k`. -/
def quotientProjPowModelOverTensorPow {L : S7LevelCoverInput p F 𝔫} {M₀ : ℕ}
    (Q : S7QuotientProjPowModelOver L M₀) {k : ℕ} (hk : 0 < k) :
    S7QuotientProjPowModelOver L (M₀ * k) :=
  let Q₀ := Q.toPow.toQuot
  let O := L.E.O'
  have hEx := exists_veronese_closedImmersion_projSpace Q₀.j_Ver hk
  let j_Ver' := hEx.choose
  have hj_cl : IsClosedImmersion j_Ver' := hEx.choose_spec.1
  have hj_snd : j_Ver' ≫ Limits.prod.snd = Q₀.qDesc ≫
      Proj.toSpecCoeff (homogeneousSubmodule Q₀.vg.T O) :=
    hEx.choose_spec.2.1.trans Q₀.hj_Ver_snd
  have hiso_Ver : Nonempty ((TauCeti.tensorPow
        ((InvertibleSheaf.pullback (Q₀.j_Ver ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne Q₀.T_Ver)) k).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin k → Q₀.T_Ver) j_Ver')).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O
          ((Fin k → Q₀.T_Ver) →₀ O)) 1)) := hEx.choose_spec.2.2.2
  have hiso_pow : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow Q₀.ℒ_even k) Q₀.d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin k → Q₀.T_Ver) j_Ver')).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O
          ((Fin k → Q₀.T_Ver) →₀ O)) 1)) := by
    obtain ⟨hQ⟩ := Q₀.hℒ_even_iso
    obtain ⟨hSym⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O Q₀.T_Ver Q₀.j_Ver
    have hd_cls : LineBundleClass.mk Q₀.ℒ_even ^ Q₀.d =
        LineBundleClass.mk ((InvertibleSheaf.pullback (Q₀.j_Ver ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne Q₀.T_Ver)) := by
      rw [← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨hQ ≪≫ hSym⟩
    have hcls : LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow Q₀.ℒ_even k) Q₀.d) =
        LineBundleClass.mk (TauCeti.tensorPow
          ((InvertibleSheaf.pullback (Q₀.j_Ver ≫ Limits.prod.fst)).obj
            (projSpaceTwistingSheafOne Q₀.T_Ver)) k) := by
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
        ← pow_mul, mul_comm k Q₀.d, pow_mul, hd_cls]
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ hiso_Ver.some⟩
  have hπ_ℒ' : LineBundleClass.pullback (projection L.σY' Q₀.hσ)
        (LineBundleClass.mk (TauCeti.tensorPow Q₀.ℒ_even k)) =
      (∏ g : L.G, LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne O L.σ))) ^ (2 * (M₀ * k) * Q₀.vg.D) := by
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, Q.toPow.hπ_ℒ, ← pow_mul]
    congr 1; ring
  { toPow :=
      { toQuot :=
          { vg := Q₀.vg
            hσ := Q₀.hσ
            qDesc := Q₀.qDesc
            T_Ver := Fin k → Q₀.T_Ver
            d := Q₀.d
            hd := Q₀.hd
            j_Ver := j_Ver'
            instReduced := Q₀.instReduced
            instFiniteProj := Q₀.instFiniteProj
            instFiniteQDesc := Q₀.instFiniteQDesc
            instProperBase := Q₀.instProperBase
            instClosedJVer := hj_cl
            hj_Ver_snd := hj_snd
            ℒ_even := TauCeti.tensorPow Q₀.ℒ_even k
            hℒ_even_iso := hiso_pow }
        hπ_ℒ := hπ_ℒ' }
    hπ_over := Q.hπ_over }

/-- **Equivariant `eℒ` + `heℒ` from any `|G|`-th power quotient bundle:** given
`eQ : Q.ℒ_even ≅ ℒ₀^{⊗ |G|}` on `quotient L.σY'` and a (possibly non-equivariant) isomorphism
`e₀ : jπ^* ℒ₀ ≅ H.ω^{⊗ (2 * m₀)}` on `H.U'`, produces `eℒ : jπ^* Q.ℒ_even ≅ H.ω^{⊗ (2 * H.m)}`
(when `H.m = m₀ * |G|`) together with `heℒ : LinearizationEquiv`. -/
def equivHodgeQuotientIsoOfPower {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (ℒ₀ : InvertibleSheaf (quotient L.σY'))
    (eQ : Q.ℒ_even ≅ TauCeti.tensorPow ℒ₀ (Fintype.card L.G))
    {m₀ : ℕ} (hm : H.m = m₀ * Fintype.card L.G)
    (e₀ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj ℒ₀ ≅
      TauCeti.tensorPow H.ω (2 * m₀)) :
    (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m) :=
  let σU' := restrictAction L.σY' H.hU'_inv
  let jπ := hodgeOpenProj H
  let hjπ := hodgeOpenProj_inv H
  let e1 : (InvertibleSheaf.pullback jπ).obj Q.ℒ_even ≅
      (InvertibleSheaf.pullback jπ).obj (TauCeti.tensorPow ℒ₀ (Fintype.card L.G)) :=
    (InvertibleSheaf.pullback jπ).mapIso eQ
  let e2 : (InvertibleSheaf.pullback jπ).obj (TauCeti.tensorPow ℒ₀ (Fintype.card L.G)) ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback jπ).obj ℒ₀) (Fintype.card L.G) :=
    ObjectProperty.isoMk _ (pullbackTensorPowModIso jπ ℒ₀ (Fintype.card L.G))
  let e3 : TauCeti.tensorPow ((InvertibleSheaf.pullback jπ).obj ℒ₀) (Fintype.card L.G) ≅
      TauCeti.tensorPow (TauCeti.tensorPow H.ω (2 * m₀)) (Fintype.card L.G) :=
    equivTensorPowCard (pureDeckLinearization σU' jπ hjπ ℒ₀.obj) (H.linω.tensorPow (2 * m₀)) e₀
  let e4 : TauCeti.tensorPow (TauCeti.tensorPow H.ω (2 * m₀)) (Fintype.card L.G) ≅
      TauCeti.tensorPow H.ω (2 * m₀ * Fintype.card L.G) :=
    (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * m₀) (Fintype.card L.G)).symm
  let e5 : TauCeti.tensorPow H.ω (2 * m₀ * Fintype.card L.G) ≅ TauCeti.tensorPow H.ω (2 * H.m) :=
    eqToIso (congrArg (TauCeti.tensorPow H.ω) (by rw [hm, mul_assoc]))
  e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5

/-- `equivHodgeQuotientIsoOfPower` satisfies `LinearizationEquiv` (`heℒ` in
`Design2AnalyticFrameContract`). -/
theorem linearizationEquiv_equivHodgeQuotientIsoOfPower {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (ℒ₀ : InvertibleSheaf (quotient L.σY'))
    (eQ : Q.ℒ_even ≅ TauCeti.tensorPow ℒ₀ (Fintype.card L.G))
    {m₀ : ℕ} (hm : H.m = m₀ * Fintype.card L.G)
    (e₀ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj ℒ₀ ≅
      TauCeti.tensorPow H.ω (2 * m₀)) :
    LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m))
      (equivHodgeQuotientIsoOfPower H ℒ₀ eQ hm e₀).hom.hom := by
  let σU' := restrictAction L.σY' H.hU'_inv
  let jπ := hodgeOpenProj H
  let hjπ := hodgeOpenProj_inv H
  have h1 : LinearizationEquiv (pureDeckLinearization σU' jπ hjπ Q.ℒ_even.obj)
      (pureDeckLinearization σU' jπ hjπ (TauCeti.tensorPow ℒ₀ (Fintype.card L.G)).obj)
      ((InvertibleSheaf.pullback jπ).mapIso eQ).hom.hom :=
    linearizationEquiv_pureDeck_map σU' jπ hjπ eQ.hom.hom
  have h2 : LinearizationEquiv
      (pureDeckLinearization σU' jπ hjπ (TauCeti.tensorPow ℒ₀ (Fintype.card L.G)).obj)
      ((pureDeckLinearization σU' jπ hjπ ℒ₀.obj).tensorPow (Fintype.card L.G))
      (pullbackTensorPowModIso jπ ℒ₀ (Fintype.card L.G)).hom :=
    linearizationEquiv_pureDeck_tensorPow σU' jπ hjπ ℒ₀ (Fintype.card L.G)
  have h3 : LinearizationEquiv
      ((pureDeckLinearization σU' jπ hjπ ℒ₀.obj).tensorPow (Fintype.card L.G))
      ((H.linω.tensorPow (2 * m₀)).tensorPow (Fintype.card L.G))
      (equivTensorPowCard (pureDeckLinearization σU' jπ hjπ ℒ₀.obj)
        (H.linω.tensorPow (2 * m₀)) e₀).hom.hom :=
    linearizationEquiv_equivTensorPowCard _ _ e₀
  have h4 : LinearizationEquiv
      ((H.linω.tensorPow (2 * m₀)).tensorPow (Fintype.card L.G))
      (H.linω.tensorPow (2 * m₀ * Fintype.card L.G))
      ((Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * m₀) (Fintype.card L.G)).symm).hom.hom :=
    linearizationEquiv_inv
      ((SheafOfModules.isInvertible H.U'.toScheme).ι.mapIso
        (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * m₀) (Fintype.card L.G)))
      (linearizationEquiv_tensorPowMulIso H.linω (2 * m₀) (Fintype.card L.G))
  have h5 : LinearizationEquiv
      (H.linω.tensorPow (2 * m₀ * Fintype.card L.G))
      (H.linω.tensorPow (2 * H.m))
      (eqToIso (congrArg (TauCeti.tensorPow H.ω) (by rw [hm, mul_assoc]))).hom.hom :=
    linearizationEquiv_eqToIso_tensorPow H.linω (by rw [hm, mul_assoc])
  exact linearizationEquiv_comp h1
    (linearizationEquiv_comp h2
      (linearizationEquiv_comp h3
        (linearizationEquiv_comp h4 h5)))

end QuotientModelTensorPow

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
