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

/-- Direct constructor of `S7GeomInput p F P 𝔫` for ANY projective quotient model
`Q : S7QuotientProjModel L` (not restricted to `mkS7QuotientProjPowModel`) from
`D : S7OLevelBoundaryData P L Q`, `F_an : S7OLevelAnalyticFrameInput D`, and `O_unr`-level
`S7OLevelCuspChartInput` charts. -/
def s7GeomInput_of_oLevel {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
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
    { uScale := fun r q ↦
        cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
          (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
          (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
      huScale_eq := fun r q ↦
        cuspUnitMulEquiv_diamond (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
          (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
          (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
          (fun 𝔞 g ↦ by rw [uNormOfFrame_dia F_an R hpos r 𝔞 g])
      huScale_A := fun r q a ↦
        cuspUnitMulEquiv_pointwise (fun g ↦ uNormOfFrame F_an R hpos r g ^ q)
          (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
          (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
          ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).σ_cusp a)
      qExpSec := fun q r s ↦ qExpSecOfFrame F_an R hpos q r s
      hqExpSec_mem := fun q r s hk2 ha_eig ↦ by
        refine mem_formsOverChar_extRing_of_holo_components hg L.E P
          (by exact_mod_cast hk2) 𝔫 hLat R _ (qExpSecOfFrame F_an R hpos q r s) fun φ' ↦ ?_
        obtain ⟨fComp, hholo, hgam, hdia, hq, _⟩ :=
          holoSpec_of_oLevelFrame hg P D F_an T hsqf R hpos ψ₀ q r s hk2 ha_eig φ'
        exact ⟨fComp, hholo, hgam, hdia, hq⟩
      hconstSec := fun q r s hk2 ha_eig φ' f hf hq ↦ by
        obtain ⟨fComp, hholo, hgam, _, hqI, hconstI⟩ :=
          holoSpec_of_oLevelFrame hg P D F_an T hsqf R hpos ψ₀ q r s hk2 ha_eig φ'
        have h1 := constTermMap_eq_of_holo_components (p := p) hg P hf hholo hgam (hq.trans hqI.symm)
        exact h1.trans hconstI }

end OLevelGeomInput

section Design2Contract

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unified Design 2 Norm-Model Contract (`g ≥ 2`, ZERO `CharZeroHodgeKeyProp`):**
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

/-- Assembles `S7GeomInput p F P 𝔫` directly from `Design2NormModelContract`, `hLat`,
`T : S7AutCTransportInput p F P 𝔫`, and `hsqf : PrimeToPSquarefreeProp F p 𝔫`. -/
def toS7GeomInput (C : Design2NormModelContract P p 𝔫 hg) (hLat : IntegralLatticeFullProp)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    S7GeomInput p F P 𝔫 :=
  s7GeomInput_of_oLevel hg hLat T hsqf C.toOLevelBoundaryData C.frame C.hCharts

end Design2NormModelContract

end Design2Contract

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
