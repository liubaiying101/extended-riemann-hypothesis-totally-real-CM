module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrameInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticHoloSpec
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelModelBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.QuotientAdapter
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelCuspSplit
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticBdryCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.DirectAnalyticBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullback

/-!
# Quotient Over-Base, Mod-`p` Cusp Separation, and `Design2NormModelContract`

1. `S7QuotientProjPowModelOver L M_key` & `mkS7QuotientProjPowModelOver`: unconditional projective
   quotient model carrying both `hπ_ℒ` (norm-bundle pullback identity) and
   `hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY'`.
2. `quotient_closedPoint_ne_levelCover` and `card_cuspOrbitFiber_levelCover`: specializes
   `ModPCuspSep` to `MultiCuspTateModel.ofLevelCover`, giving mod-`p` cusp separation and
   `Nat.card = 1` cusp-orbit fibers on `quotient L.σY'`.
3. `s7GeomInput_of_oLevel`: constructs `S7GeomInput p F P 𝔫` for any projective quotient model
   `Q : S7QuotientProjModel L`, `D : S7OLevelBoundaryData P L Q`,
   `F_an : S7OLevelAnalyticFrameInput D`, and `O_unr`-level `S7OLevelCuspChartInput` family.
4. `Design2NormModelContract`: bundles `Design2Setup`, `S7LevelCoverInput`, `S7QuotientProjModel`
   (with `hπ_over`), multi-cusp `FormalCuspChartData`, `S7HodgeSheafOData`, `S7CuspMapOInput`,
   `S7OLevelCuspChartInput`, and `S7OLevelAnalyticFrameInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory MvPolynomial NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

section QuotientProjPowOver

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective quotient power model `S7QuotientProjPowModel L M_key` together with the structural
compatibility `projection L.σY' toQuot.hσ ≫ toQuot.sBase = L.sY'` required by
`MultiCuspTateModel.ofLevelCover` and `mkOLevelBoundaryData_ofMultiCusp`. -/
structure S7QuotientProjPowModelOver {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (M_key : ℕ) : Type 1 where
  toPow : S7QuotientProjPowModel L M_key
  hπ_over : projection L.σY' toPow.toQuot.hσ ≫ toPow.toQuot.sBase = L.sY'

/-- Unconditional existence of `S7QuotientProjPowModelOver L M_key` for any `0 < M_key`. -/
theorem nonempty_s7QuotientProjPowModelOver {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) {M_key : ℕ} (hM_key : 0 < M_key) :
    Nonempty (S7QuotientProjPowModelOver L M_key) := by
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
  have hπ_over : projection L.σY' hσ ≫ qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) =
      L.sY' := by
    rw [← Category.assoc, hcomm, Category.assoc, projToVeronese_toSpecCoeff O (L.G → L.σ) L.G vg]
    dsimp only [ν, orbitSegreHom]
    rw [Category.assoc, piSegre_toSpecCoeff]
    exact (orbitProdHom O L.G L.σ L.σY' L.hσY'_over L.f_theta L.hf_over).w
  exact ⟨{
    toPow :=
      { toQuot :=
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
        hπ_ℒ := hpb_pow }
    hπ_over := hπ_over }⟩

/-- Unconditional constructor of `S7QuotientProjPowModelOver L M_key` for any `0 < M_key`. -/
def mkS7QuotientProjPowModelOver {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) {M_key : ℕ} (hM_key : 0 < M_key) :
    S7QuotientProjPowModelOver L M_key :=
  (nonempty_s7QuotientProjPowModelOver L hM_key).some

end QuotientProjPowOver

section ModPCuspSepBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Mod-`p` cusp separation specialized directly to `MultiCuspTateModel.ofLevelCover`:
if `L.Y'` is normal with G-ring stalk at `(chart c₂).c` satisfying `augIdeal ≤ Q`, and the
`L.G`-orbit of `(chart c₁).section_` avoids `(chart c₂).section_`, then the closed points of
`sec c₁` and `sec c₂` on `quotient L.σY'` are distinct. -/
theorem quotient_closedPoint_ne_levelCover {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel L)
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) L.E.O' L.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection L.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection L.σY' Q.hσ)
    (hNormalY' : IsNormalScheme L.Y') (c₁ c₂ : CuspPUnramFin p 𝔫)
    [hGR : IsGRing (L.Y'.presheaf.stalk (chart c₂).c)]
    (haug : ∀ (g : L.G)
        (hpt : ((chart c₁).section_ ≫ (L.σY' g).asIso.hom) (closedPoint L.E.O') = (chart c₂).c)
        (I : Ideal (chart c₂).T), I.IsPrime →
      I.comap (formalRingQ0LatAdicLiftHom (chart c₂).ψ) =
        RingHom.ker (sectionCompletedEvalHom (chart c₂)
          ((chart c₁).section_ ≫ (L.σY' g).asIso.hom) hpt) →
      FormalRingQ0Lat.augIdeal L.E.O' ≤ I)
    (hdisj : ∀ g : L.G, (chart c₁).section_ ≫ (L.σY' g).asIso.hom ≠ (chart c₂).section_) :
    let M := MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia
    M.sec c₁ (closedPoint L.E.O') ≠ M.sec c₂ (closedPoint L.E.O') := by
  let M := MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia
  have : IsNormalScheme L.Y' := hNormalY'
  have : IsDomain (M.Y.presheaf.stalk (M.chart c₂).c) := IsNormalScheme.isDomain_stalk (chart c₂).c
  have : IsIntegrallyClosed (M.Y.presheaf.stalk (M.chart c₂).c) :=
    IsNormalScheme.isIntegrallyClosed_stalk (chart c₂).c
  have : IsGRing (M.Y.presheaf.stalk (M.chart c₂).c) := hGR
  exact quotient_closedPoint_ne_of_sections_orbit_disjoint M
    L.σY' L.hσY'_over Q.hσ (Iso.refl _) (Category.comp_id _) c₁ c₂ haug hdisj

/-- `Nat.card = 1` cusp-orbit fiber over every closed boundary point of `quotient L.σY'` from
`G_dia`-orbit mod-`p` separation on `MultiCuspTateModel.ofLevelCover`. -/
theorem card_cuspOrbitFiber_levelCover {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel L)
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) L.E.O' L.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection L.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection L.σY' Q.hσ)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      let M := MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia
      M.sec c₁ (closedPoint L.E.O') ≠ M.sec c₂ (closedPoint L.E.O'))
    (c₀ : CuspPUnramFin p 𝔫) :
    let M := MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia
    Nat.card { q : Quotient (cuspDiaSetoid p 𝔫) //
      Quotient.lift (fun c ↦ M.sec c (closedPoint L.E.O'))
        (fun _ _ h ↦ congrArg (fun f : Spec (.of L.E.O') ⟶ quotient L.σY' ↦
          f (closedPoint L.E.O')) (cuspDiaSetoid_sec_eq M h)) q =
        M.sec c₀ (closedPoint L.E.O') } = 1 := by
  let M := MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia
  let _ := uniqueCuspOrbitFiberOfSep M hsep c₀
  exact Nat.card_unique

end ModPCuspSepBridge

section OLevelGeomInput

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_and4_of_exists_and5 {α : Type*} {P₁ P₂ P₃ P₄ P₅ : α → Prop}
    (h : ∃ x, P₁ x ∧ P₂ x ∧ P₃ x ∧ P₄ x ∧ P₅ x) :
    ∃ x, P₁ x ∧ P₂ x ∧ P₃ x ∧ P₄ x :=
  let ⟨x, h1, h2, h3, h4, _⟩ := h
  ⟨x, h1, h2, h3, h4⟩

private lemma elim_exists_and5 {α : Type*} {P₁ P₂ P₃ P₄ P₅ : α → Prop} {C : Prop}
    (h : ∃ x, P₁ x ∧ P₂ x ∧ P₃ x ∧ P₄ x ∧ P₅ x)
    (hC : ∀ x, P₁ x → P₂ x → P₄ x → P₅ x → C) : C :=
  let ⟨x, h1, h2, _, h4, h5⟩ := h
  hC x h1 h2 h4 h5

private def mkS7AnalyticBridgeInput_extRing {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (B : S7BaseChangeInput p 𝔫 (extRing E R))
    (uScale : ∀ r : Fin B.m, ℕ →
      C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing E R) ≃ₗ[extRing E R]
        C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing E R))
    (huScale_eq : ∀ (r : Fin B.m) (q : ℕ) (g : NarrowRayClassGroup 𝔫) x,
      uScale r q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing E R) g x) =
        diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing E R) g (uScale r q x))
    (huScale_A : ∀ (r : Fin B.m) (q : ℕ) (a : B.A_bdry) x,
      uScale r q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
        cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale r q x))
    (qExpSec : ∀ (q : ℕ) (r : Fin B.m),
      Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) → QExpansion F (extRing E R))
    (hqExpSec_mem : ∀ (q : ℕ) (r : Fin B.m)
      (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
      2 ≤ 2 * (B.m * q + r.1) + 1 →
      (∀ g : NarrowRayClassGroup 𝔫,
        sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
          B.eR' (((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ g :
            (extRing E R)ˣ) : extRing E R) • s) →
      qExpSec q r s ∈ formsOverChar P (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 (extRing E R)
        ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ))
    (hconstSec : ∀ (q : ℕ) (r : Fin B.m)
      (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
      2 ≤ 2 * (B.m * q + r.1) + 1 →
      (∀ g : NarrowRayClassGroup 𝔫,
        sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
          B.eR' (((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ g :
            (extRing E R)ˣ) : extRing E R) • s) →
      ∀ (φ' : extRing E R →+* ℂ) (f : AdelicFn F),
        f ∈ ModularFormsChar (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫
          ((Units.map φ'.toMonoidHom).comp
            ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ)) →
        qExp P (2 * (B.m * q + r.1) + 1 : ℤ) f = QExpansion.map φ' (qExpSec q r s) →
        constTermMap P p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 f =
          φ' ∘ ((cuspBdryEquiv B r (uScale r) (huScale_eq r) (huScale_A r) q).symm
            (((sectionsFunctor ⊤).map
              ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1) :
    S7AnalyticBridgeInput P
      ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ) B where
  uScale := uScale
  huScale_eq := huScale_eq
  huScale_A := huScale_A
  qExpSec := qExpSec
  hqExpSec_mem := hqExpSec_mem
  hconstSec := hconstSec

private def oLevel_uScale {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m) (q : ℕ) :
    C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) ≃ₗ[extRing L.E R]
      C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) :=
  cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
    (fun g w hw ↦ congrArg (· ^ q) (uNormOfFrame_K1 F_an R hpos r g w hw))
    (fun g b hb ↦ congrArg (· ^ q) (uNormOfFrame_borel F_an R hpos r g b hb))

private theorem oLevel_huScale_eq {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m) (q : ℕ)
    (g : NarrowRayClassGroup 𝔫) x :
    oLevel_uScale F_an R hpos r q
        (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R) g
        (oLevel_uScale F_an R hpos r q x) :=
  cuspUnitMulEquiv_diamond (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
    (fun g w hw ↦ congrArg (· ^ q) (uNormOfFrame_K1 F_an R hpos r g w hw))
    (fun g b hb ↦ congrArg (· ^ q) (uNormOfFrame_borel F_an R hpos r g b hb))
    (fun 𝔞 g ↦ congrArg (· ^ q) (uNormOfFrame_dia F_an R hpos r 𝔞 g)) g x

private theorem oLevel_huScale_A {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m) (q : ℕ)
    (a : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).A_bdry) x :
    oLevel_uScale F_an R hpos r q
        (cuspPointwiseAct (2 * r.1 + 1 : ℤ)
          ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ)
        ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).σ_cusp a)
        (oLevel_uScale F_an R hpos r q x) :=
  cuspUnitMulEquiv_pointwise (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
    (fun g w hw ↦ congrArg (· ^ q) (uNormOfFrame_K1 F_an R hpos r g w hw))
    (fun g b hb ↦ congrArg (· ^ q) (uNormOfFrame_borel F_an R hpos r g b hb))
    ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).σ_cusp a) x

private theorem oLevel_hqExpSec_mem {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ)
    (q : ℕ) (r : Fin (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m)
    (s : Γ((TauCeti.tensorPow (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj ⊗
      (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℰ r, ⊤))
    (hk2 : 2 ≤ 2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1)
    (ha_eig : ∀ g : NarrowRayClassGroup 𝔫,
      sectionsAction ⊤ (tensorLeftAction
        (TauCeti.tensorPow (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj
        ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ρℰ r)) g s =
        (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).eR'
          (((Units.map (algebraMap R (extRing L.E R)).toMonoidHom).comp
            ((ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :
              NarrowRayClassGroup 𝔫 →* Rˣ) g :
            (extRing L.E R)ˣ) : extRing L.E R) • s) :
    qExpSecOfFrame F_an R hpos q r s ∈
      formsOverChar P
        (2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1 : ℤ)
        𝔫 (extRing L.E R)
        ((Units.map (algebraMap R (extRing L.E R)).toMonoidHom).comp
          ((ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :
            NarrowRayClassGroup 𝔫 →* Rˣ)) :=
  mem_formsOverChar_extRing_of_holo_components hg L.E P
    𝔫 (hLat _ (Int.ofNat_le.mpr hk2)) R _ (qExpSecOfFrame F_an R hpos q r s) fun φ' ↦
    exists_and4_of_exists_and5
      (holoSpec_of_oLevelFrame hg P D F_an T hsqf R hpos ψ₀ q r s hk2 ha_eig φ')

private theorem oLevel_hconstSec {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ)
    (q : ℕ) (r : Fin (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m)
    (s : Γ((TauCeti.tensorPow (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj ⊗
      (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℰ r, ⊤))
    (hk2 : 2 ≤ 2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1)
    (ha_eig : ∀ g : NarrowRayClassGroup 𝔫,
      sectionsAction ⊤ (tensorLeftAction
        (TauCeti.tensorPow (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj
        ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ρℰ r)) g s =
        (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).eR'
          (((Units.map (algebraMap R (extRing L.E R)).toMonoidHom).comp
            ((ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :
              NarrowRayClassGroup 𝔫 →* Rˣ) g :
            (extRing L.E R)ˣ) : extRing L.E R) • s)
    (φ' : extRing L.E R →+* ℂ) (f : AdelicFn F)
    (hf : f ∈ ModularFormsChar
      (2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1 : ℤ) 𝔫
      ((Units.map φ'.toMonoidHom).comp
        ((Units.map (algebraMap R (extRing L.E R)).toMonoidHom).comp
          ((ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :
            NarrowRayClassGroup 𝔫 →* Rˣ))))
    (hq : qExp P
        (2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1 : ℤ) f =
      QExpansion.map φ' (qExpSecOfFrame F_an R hpos q r s)) :
    constTermMap P p
        (2 * ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).m * q + r.1) + 1 : ℤ) 𝔫 f =
      φ' ∘ ((cuspBdryEquiv (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos) r
        (oLevel_uScale F_an R hpos r)
        (oLevel_huScale_eq F_an R hpos r)
        (oLevel_huScale_A F_an R hpos r) q).symm
        (((sectionsFunctor ⊤).map
          ((tensorLeft (TauCeti.tensorPow
            (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj).map
            ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).φ r))).hom s)).1 :=
  elim_exists_and5
    (holoSpec_of_oLevelFrame hg P D F_an T hsqf R hpos ψ₀ q r s hk2 ha_eig φ')
    fun _ hholo hgam hqI hconstI ↦
      (constTermMap_eq_of_holo_components (p := p) hg P hf hholo hgam
        (hq.trans hqI.symm)).trans hconstI

/-- Existence of `S7AnalyticBridgeInput` on `extRing L.E R` from `O_unr`-level analytic frame data
`F_an`, keeping the `cuspBdryEquiv` proof outside `def`-level proof abstraction. -/
theorem nonempty_s7AnalyticBridge_oLevel {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* (extRing L.E R)ˣ :=
      (Units.map (algebraMap R (extRing L.E R)).toMonoidHom).comp ψ
    Nonempty (S7AnalyticBridgeInput P ψ'
      (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos)) := by
  have h1 := mkS7AnalyticBridgeInput_extRing (P := P) L.E R
    ((ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :
      NarrowRayClassGroup 𝔫 →* Rˣ)
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos)
    (oLevel_uScale F_an R hpos)
    (oLevel_huScale_eq F_an R hpos)
    (oLevel_huScale_A F_an R hpos)
    (qExpSecOfFrame F_an R hpos)
    (oLevel_hqExpSec_mem hg hLat T hsqf D F_an R hpos ψ₀)
  have h2 := oLevel_hconstSec hg T hsqf D F_an R hpos ψ₀
  exact ⟨h1 h2⟩

/-- Direct constructor of `S7GeomInput p F P 𝔫` for ANY projective quotient model
`Q : S7QuotientProjModel L` (not restricted to `mkS7QuotientProjPowModel`) from
`D : S7OLevelBoundaryData P L Q`, `F_an : S7OLevelAnalyticFrameInput D`, and `O_unr`-level
`S7OLevelCuspChartInput` charts. -/
def s7GeomInput_of_oLevel {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q)
    (F_an : S7OLevelAnalyticFrameInput D)
    (hCharts : ∀ hpos (r : Fin D.hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base →
        Nonempty (S7OLevelCuspChartInput D hpos r y)) :
    S7GeomInput p F P 𝔫 where
  levelCover := L
  baseChange := fun R _ _ _ _ _ _ hpos ↦ D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
  cuspSplit := fun R _ _ _ _ _ _ hpos r y hy ↦
    cuspSplit_of_oLevel_charts D hCharts R hpos r y hy
  analyticBridge := fun R _ _ _ _ _ _ hpos ψ₀ ↦
    (nonempty_s7AnalyticBridge_oLevel hg hLat T hsqf D F_an R hpos ψ₀).some

end OLevelGeomInput

section Design2Contract

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unified Norm-Model Contract (`g ≥ 2`, ZERO `CharZeroHodgeKeyProp`):**
bundles the exact plug-in outputs from Gap 1 (`FullCover`: `levelCover`, `Q`, `hπ_over`, `hodge`),
Gaps 2–4 (`CuspMap`: multi-cusp `FormalCuspChartData`, `hsec_dia`, `cuspMap`, `hCharts`), and
Gap 5 (`AnalyticFrame`: `S7OLevelAnalyticFrameInput`) on top of `Design2Setup P p 𝔫`. -/
structure Design2NormModelContract (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) : Type 2 where
  U : Design2Setup P p 𝔫
  levelCover : S7LevelCoverInput p F 𝔫
  [instCompleteO' : IsAdicComplete (maximalIdeal levelCover.E.O') levelCover.E.O']
  Q : S7QuotientProjModel levelCover
  hπ_over : projection levelCover.σY' Q.hσ ≫ Q.sBase = levelCover.sY'
  chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) levelCover.E.O' levelCover.sY'
  hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
        projection levelCover.σY' Q.hσ =
      (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection levelCover.σY' Q.hσ
  hodge : S7HodgeSheafOData levelCover Q
  cuspMap : S7CuspMapOInput
    (s7ClosedBoundaryOfSections P Q
      (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec
      (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).hsec_over
      hsec_dia)
    hodge
  hCharts : ∀ hpos (r : Fin hodge.m) (y : ↥(quotient levelCover.σY')),
    y ∈ ⋃ c : CuspPUnramFin p 𝔫,
        Set.range ((MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec c).base →
      Nonempty (S7OLevelCuspChartInput
        (mkOLevelBoundaryData_ofMultiCusp (P := P) hπ_over chart hsec_dia hodge cuspMap)
        hpos r y)
  frame : S7OLevelAnalyticFrameInput
    (mkOLevelBoundaryData_ofMultiCusp (P := P) hπ_over chart hsec_dia hodge cuspMap)

attribute [instance] Design2NormModelContract.instCompleteO'

namespace Design2NormModelContract

variable {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {hg : 2 ≤ Module.finrank ℚ F}

/-- Unconditional `S7CommonKeyFormulaPkg C.U.G` supplied by Piece A (`HodgeThetaBaseO`). -/
def keyPkg (C : Design2NormModelContract P p 𝔫 hg) : S7CommonKeyFormulaPkg C.U.G :=
  mkS7CommonKeyFormulaPkg hg C.U.G

/-- Underlying `MultiCuspTateModel P p 𝔫 C.levelCover.E.O'`. -/
def toMultiCuspTateModel (C : Design2NormModelContract P p 𝔫 hg) :
    MultiCuspTateModel P p 𝔫 C.levelCover.E.O' :=
  MultiCuspTateModel.ofLevelCover (P := P) C.Q C.hπ_over C.chart C.hsec_dia

/-- Underlying `S7OLevelBoundaryData P C.levelCover C.Q`. -/
def toOLevelBoundaryData (C : Design2NormModelContract P p 𝔫 hg) :
    S7OLevelBoundaryData P C.levelCover C.Q :=
  mkOLevelBoundaryData_ofMultiCusp (P := P) C.hπ_over C.chart C.hsec_dia C.hodge C.cuspMap

/-- Assembles `S7GeomInput p F P 𝔫` directly from `Design2NormModelContract`, fixed-`(F, P, 𝔫)`
integral-lattice fullness `hLat`, `T : S7AutCTransportInput p F P 𝔫`, and
`hsqf : PrimeToPSquarefreeProp F p 𝔫`. -/
def toS7GeomInputOfFull (C : Design2NormModelContract P p 𝔫 hg)
    (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    S7GeomInput p F P 𝔫 :=
  s7GeomInput_of_oLevel hg hLat T hsqf C.toOLevelBoundaryData C.frame C.hCharts

/-- Assembles `S7GeomInput p F P 𝔫` directly from `Design2NormModelContract`, `hLat`,
`T : S7AutCTransportInput p F P 𝔫`, and `hsqf : PrimeToPSquarefreeProp F p 𝔫`. -/
def toS7GeomInput (C : Design2NormModelContract P p 𝔫 hg) (hLat : IntegralLatticeFullProp)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    S7GeomInput p F P 𝔫 :=
  C.toS7GeomInputOfFull (fun k hk ↦ (hLat F P k hk 𝔫).1) T hsqf

end Design2NormModelContract

end Design2Contract

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
