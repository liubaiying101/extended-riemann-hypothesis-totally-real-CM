module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Arbitrary-Exponent Quotient Projective Model `ℒ_pow = ℒ_base^{⊗ (2 * M_key)}`

Generalizes `S7QuotientProjModel` to any positive exponent `M_key > 0` (matching arbitrary
`CharZeroKeyFormulaPkg.expM`) while preserving the exact norm-bundle pullback identity on
`quotient L.σY'`:
1. `S7QuotientProjPowModel L M_key`: projective quotient model with `ℒ_pow := ℒ_base^{⊗ (2 * M_key)}`
   and exact pullback identity
   `π^* [ℒ_pow] = (∏ g, (σY' g⁻¹)^* [f_theta^* 𝒪(1)]) ^ (2 * M_key * vg.D)`.
2. `mkS7QuotientProjPowModel`: constructor from `L : S7LevelCoverInput p F 𝔫` and `0 < M_key`
   (without requiring `|G| ∈ O_unrˣ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  MvPolynomial NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

section QuotientProjPowModel

/-- Projective quotient model over `L.E.O'` with arbitrary positive even power `2 * M_key` of the
descended norm bundle `ℒ_base` and explicit norm-bundle pullback identity along `π : Y' ⟶ Y_base`. -/
structure S7QuotientProjPowModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (M_key : ℕ) : Type 1 where
  toQuot : S7QuotientProjModel L
  hπ_ℒ :
    LineBundleClass.pullback (projection L.σY' toQuot.hσ) (LineBundleClass.mk toQuot.ℒ_even) =
      (∏ g : L.G, LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ))) ^ (2 * M_key * toQuot.vg.D)

/-- Unconditional existence of `S7QuotientProjPowModel L M_key` for any `0 < M_key`. -/
theorem nonempty_s7QuotientProjPowModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) {M_key : ℕ} (hM_key : 0 < M_key) :
    Nonempty (S7QuotientProjPowModel L M_key) := by
  classical
  let O := L.E.O'
  let ν := orbitSegreHom O L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  have hν_eq := orbitSegreHom_equivariant O L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  have hν_fin : IsFinite ν := isFinite_orbitSegreHom O L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over
  obtain ⟨vg⟩ := exists_gradedVeroneseData O (L.G → L.σ) L.G
  let _ := vg.fintypeT
  let hσ := hasInvariantAffineCover_of_veronese O (L.G → L.σ) L.G L.σY' vg ν hν_eq
  let qDesc := quotProjDesc O (L.G → L.σ) L.G L.σY' vg ν hν_eq
  have hred : IsReduced (quotient L.σY') := isReduced_quotient L.G L.σY' hσ
  have hfin_q : IsFinite qDesc := inferInstance
  have hprop_q : IsProper (qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O)) := inferInstance
  have hcomm : projection L.σY' hσ ≫ qDesc = ν ≫ projToVeronese O (L.G → L.σ) L.G vg :=
    projection_quotProjDesc O (L.G → L.σ) L.G L.σY' vg ν hν_eq
  have hfin_π : IsFinite (projection L.σY' hσ) := by
    have : IsFinite (projection L.σY' hσ ≫ qDesc) := by rw [hcomm]; infer_instance
    exact IsFinite.of_comp (projection L.σY' hσ) qDesc
  let qProj : quotient L.σY' ⟶ New.ProjSpace vg.T ⨯ Spec (.of O) :=
    qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv
  have hfin_qProj : IsFinite qProj := by dsimp [qProj]; infer_instance
  obtain ⟨T', _, d, hd, j_base, hj_cl, hj_snd, ⟨hiso_base⟩⟩ :=
    exists_closedImmersion_projSpace_of_isFinite_projSpace
      (𝟙 (New.ProjSpace vg.T ⨯ Spec (.of O))) qProj
  have hj_snd' : j_base ≫ Limits.prod.snd =
      qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) := by
    rw [hj_snd, Category.id_comp]
    dsimp [qProj]
    rw [Category.assoc, ← projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff O vg.T, Iso.inv_hom_id_assoc]
  have hj_cl_inst : IsClosedImmersion j_base := hj_cl
  have ha_pos : 0 < 2 * M_key := Nat.mul_pos two_pos hM_key
  obtain ⟨j_Ver, hjV_cl, hjV_snd, _, ⟨hiso_Ver⟩⟩ :=
    exists_veronese_closedImmersion_projSpace j_base (a := 2 * M_key) ha_pos
  let ℒ_base : InvertibleSheaf (quotient L.σY') :=
    (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv ≫
      Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
  have hℒ_base_eq : ((InvertibleSheaf.pullback (qProj ≫ 𝟙 _ ≫ Limits.prod.fst)).obj
      (projSpaceTwistingSheafOne vg.T)) = ℒ_base := by
    simp [ℒ_base, qProj, Category.assoc]
  have hiso_pow : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ℒ_base (2 * M_key)) d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin (2 * M_key) → T') j_Ver)).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule O ((Fin (2 * M_key) → T') →₀ O)) 1)) := by
    have hcls : LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow ℒ_base (2 * M_key)) d) =
        LineBundleClass.mk (TauCeti.tensorPow
          ((InvertibleSheaf.pullback (j_base ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T'))
          (2 * M_key)) := by
      have hd_cls : LineBundleClass.mk ℒ_base ^ d =
          LineBundleClass.mk ((InvertibleSheaf.pullback (j_base ≫ Limits.prod.fst)).obj
            (projSpaceTwistingSheafOne T')) := by
        rw [← LineBundleClass.mk_tensorPow, ← hℒ_base_eq]
        exact LineBundleClass.mk_eq_mk_iff.mpr ⟨hiso_base⟩
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, ← pow_mul,
        mul_comm (2 * M_key) d, pow_mul, hd_cls, LineBundleClass.mk_tensorPow]
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ hiso_Ver⟩
  have hpb_base := pullback_projection_ℒ_base_eq O L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over vg
  have hpb_pow : LineBundleClass.pullback (projection L.σY' hσ)
      (LineBundleClass.mk (TauCeti.tensorPow ℒ_base (2 * M_key))) =
      (∏ g : L.G, LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne O L.σ))) ^ (2 * M_key * vg.D) := by
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, hpb_base, ← pow_mul,
      mul_comm vg.D (2 * M_key)]
  exact ⟨{
    toQuot :=
      { vg := vg
        hσ := hσ
        qDesc := qDesc
        T_Ver := Fin (2 * M_key) → T'
        d := d
        hd := hd
        j_Ver := j_Ver
        instReduced := hred
        instFiniteProj := hfin_π
        instFiniteQDesc := hfin_q
        instProperBase := hprop_q
        instClosedJVer := hjV_cl
        hj_Ver_snd := hjV_snd.trans hj_snd'
        ℒ_even := TauCeti.tensorPow ℒ_base (2 * M_key)
        hℒ_even_iso := hiso_pow }
    hπ_ℒ := hpb_pow }⟩

/-- Unconditional construction of `S7QuotientProjPowModel L M_key` for any `0 < M_key`. -/
def mkS7QuotientProjPowModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) {M_key : ℕ} (hM_key : 0 < M_key) :
    S7QuotientProjPowModel L M_key :=
  (nonempty_s7QuotientProjPowModel L hM_key).some

end QuotientProjPowModel

end Lib.HilbertModularForms.Silliman.ConstTerm
