module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMActCoordPull
import Lib.HilbertModularForms.Geometry.Engine.RMDualNumberDelta
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Lib.HilbertModularForms.Geometry.Engine.RMPairingDiag
import Lib.HilbertModularForms.Geometry.Engine.RMPowNsmulInd
import Lib.HilbertModularForms.Geometry.Engine.RMSpanningArc
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionEtale
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma

/-!
# Rigidity over Artinian Local Algebras for `rmModuli2`

Proves `xsh_dualNumber_rigidity_over_artinianLocal` via `RMDualNumberDelta`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma xsh_dualNumber_rigidity_over_artinianLocal [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k)
    {x1 : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x1)
    {z0 z1 : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    (hz0 : z0 = specMap (algebraMap k B) ≫ x1)
    (hq0 : specMap π_B.toRingHom ≫ z0 = x1)
    (hq1 : specMap π_B.toRingHom ≫ z1 = x1)
    (h_base : z1 ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = z0 ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)
    (ν : ((rmShiftedAbelianScheme Xsh).baseChange z0).toOver ⟶
      ((rmShiftedAbelianScheme Xsh).baseChange z1).toOver)
    [IsMonHom ν]
    (hν_red :
      (Over.pullback (specMap π_B.toRingHom)).map ν ≫
        (Over.pullbackComp (specMap π_B.toRingHom) z1).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1) =
      (Over.pullbackComp (specMap π_B.toRingHom) z0).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0)) :
    z0 ≫ rmModuli2π Xsh = z1 ≫ rmModuli2π Xsh := by
  subst hz0
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have : IsNoetherianRing B := inferInstance
  let q_B : Spec (.of k) ⟶ Spec (.of B) := specMap π_B.toRingHom
  obtain ⟨M, hM⟩ := finiteLocal_maximalIdeal_pow_eq_bot π_B
  let M1 := max M 1
  have hM1 : IsLocalRing.maximalIdeal B ^ M1 = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right (le_max_left M 1)).trans hM.le)
  let A0 := xshFiber Xsh (specMap (algebraMap k B) ≫ x1)
  let A1 := xshFiber Xsh z1
  let ν_fib : A0 ⟶ A1 := ν
  let _ : IsAdditive ν_fib :=
    { zero_hom := by
        have h0 : (AddMonObj.zero : 𝟙_ (Over (Spec (.of B))) ⟶ A0) = 0 := by
          rw [Hom.zero_def, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit (𝟙_ _)) (𝟙 _),
            Category.id_comp]
        have h0' : (AddMonObj.zero : 𝟙_ (Over (Spec (.of B))) ⟶ A1) = 0 := by
          rw [Hom.zero_def, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit (𝟙_ _)) (𝟙 _),
            Category.id_comp]
        rw [h0, h0', ← xshFiber_one_eq_zero Xsh (specMap (algebraMap k B) ≫ x1),
          ← xshFiber_one_eq_zero Xsh z1]
        exact IsMonHom.one_hom (f := ν)
      add_hom := by delta pullbackAddObj; exact IsMonHom.mul_hom (f := ν) }
  let c₀ := (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).picClass
  let c₁ := (xshFiberBundle Xsh z1).picClass
  let L₀ : Pic A0.left := c₀ - c₁.pull ν_fib.left
  obtain ⟨δ, hδ2, hδ_pair⟩ :=
    xsh_dualNumber_delta hT Xsh hpic π_B hx hq0 hq1 ν hν_red
  have h_red_pt {T : Over (Spec (.of k))} (v : (Over.map q_B).obj T ⟶ A0) :=
    xsh_dualNumber_red_pt Xsh π_B hq0 hq1 ν hν_red v
  have h_sec_eq (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω ≫ ν_fib = xshFiberSections Xsh z1 ω := by
    let d := xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω ≫ ν_fib - xshFiberSections Xsh z1 ω
    have hd_red : ∀ (C : CommRingCat) (χ : Spec C ⟶ Spec (.of k))
        (u : (Over.map q_B).obj (Over.mk χ) ⟶ 𝟙_ (Over (Spec (.of B)))), u ≫ d = 0 := by
      intro C χ u
      let u₀ : Over.mk χ ⟶ xshFiber Xsh x1 :=
        SemiCartesianMonoidalCategory.toUnit (Over.mk χ) ≫ xshFiberSections Xsh x1 ω
      have hu {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme} (hq' : q_B ≫ z' = x1) :
          u ≫ xshFiberSections Xsh z' ω = (xshFiberMap_isGroupBaseChange Xsh hq').pointEquiv u₀ := by
        apply (isGroupBaseChange_counit (O := 𝓞 F) z').pointEquiv.injective
        apply Over.OverMorphism.ext
        have hl : (xshFiberMap Xsh hq').left ≫ (xshToFamily Xsh z').left = (xshToFamily Xsh x1).left :=
          xshFiberMap_comp_toFamily Xsh hq'
        change (u ≫ xshFiberSections Xsh z' ω).left ≫ (xshToFamily Xsh z').left =
          ((xshFiberMap_isGroupBaseChange Xsh hq').pointEquiv u₀).left ≫ (xshToFamily Xsh z').left
        rw [Over.comp_left, Category.assoc,
          (isGroupBaseChange_counit (O := 𝓞 F) z').pullSection_comp (Xsh.σ ω),
          show u.left = χ ≫ q_B by simpa using u.w, Category.assoc, ← Category.assoc q_B, hq',
          IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc, hl]
        dsimp [u₀]
        rw [Category.assoc, (isGroupBaseChange_counit (O := 𝓞 F) x1).pullSection_comp (Xsh.σ ω)]
      have h_red1 : (u ≫ xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω) ≫ ν_fib =
          (xshFiberMap_isGroupBaseChange Xsh hq1).pointEquiv
            ((xshFiberMap_isGroupBaseChange Xsh hq0).pointEquiv.symm
              (u ≫ xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω)) :=
        (h_red_pt (u ≫ xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω)).1
      rw [AddGrpObj.comp_sub, ← Category.assoc, h_red1,
        hu hq0, LinearEquiv.symm_apply_apply, ← hu hq1, sub_self]
    have hd_pow : p ^ (M1 - 1) • d = 0 :=
      xsh_pow_nsmul_eq_zero_of_comp_residue Xsh π_B hM1 d hd_red
    let K := Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
    let σ_hom := AddMonoidHom.mk' Xsh.σ Xsh.σ_add
    have hK_ω : K • Xsh.σ ω = 0 := by
      rw [show K • Xsh.σ ω = σ_hom (K • ω) from (map_nsmul σ_hom K ω).symm,
        card_nsmul_eq_zero' (x := ω), map_zero]
    let ν_hom : (𝟙_ (Over (Spec (.of B))) ⟶ A0) →+ (𝟙_ (Over (Spec (.of B))) ⟶ A1) :=
      AddMonoidHom.mk' (· ≫ ν_fib) fun a b ↦ AddMonObj.add_comp a b ν_fib
    have hKd : K • d = 0 := by
      change K • (ν_hom (xshFiberSections Xsh _ ω) - xshFiberSections Xsh z1 ω) = 0
      rw [smul_sub, ← map_nsmul ν_hom, xshFiberSections, ← map_nsmul, hK_ω, map_zero, map_zero,
        xshFiberSections, ← map_nsmul, hK_ω, map_zero, sub_zero]
    have h_ndvd2 := (xsh_odd_and_not_dvd_card hT Xsh x1).2.2
    have hcop : Nat.Coprime (p ^ (M1 - 1)) K :=
      Nat.Coprime.symm ((Fact.out : p.Prime).coprime_pow_of_not_dvd h_ndvd2)
    exact sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime hcop).mp ⟨hd_pow, hKd⟩)
  have hδ_pair' : c₀.pairing (SemiCartesianMonoidalCategory.toUnit A0 ≫ δ) (𝟙 A0) = L₀ := hδ_pair
  have h2L₀ : 2 • L₀ = 0 := by
    rw [← hδ_pair', ← (xshFiberBundle_parallelogram Xsh (specMap (algebraMap k B) ≫ x1)).pairing_nsmul_left,
      ← comp_nsmul, hδ2, AddMonObj.comp_zero]
    simp [Pic.pairing, Pic.atPoint]
  have h_cls_tr : ((xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).pull
      (translation δ).left).picClass = c₁.pull ν_fib.left := by
    have h_tr_cls : ((xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).pull
        (translation δ).left).picClass = c₀.pull (translation δ).left := Pic.pull_picClass _ _
    have h_sub_L : L₀ = c₀.pull (translation δ).left - c₀ :=
      hδ_pair'.symm.trans (pairing_toUnit_comp_eq_sub c₀ δ)
    have h_diff_0 : c₀.pull (translation δ).left - c₁.pull ν_fib.left = 0 := by
      have h_decomp : c₀.pull (translation δ).left - c₁.pull ν_fib.left =
          (c₀.pull (translation δ).left - c₀) + L₀ := by dsimp only [L₀]; abel
      rw [h_decomp, ← h_sub_L, ← two_nsmul, h2L₀]
    rw [h_tr_cls, sub_eq_zero.mp h_diff_0]
  obtain ⟨_, h_theta₀⟩ := exists_xsh_isThetaStructure hT Xsh
    (specMap (algebraMap k B) ≫ x1)
    (isGroupBaseChange_counit (O := 𝓞 F) (specMap (algebraMap k B) ≫ x1))
  obtain ⟨_, h_theta₁⟩ := exists_xsh_isThetaStructure hT Xsh z1 (isGroupBaseChange_counit (O := 𝓞 F) z1)
  obtain ⟨h_const, h_span⟩ := xsh_hasSpanningCoords_of_eq Xsh hx
    (b := specMap (algebraMap k B)) (rfl : specMap (algebraMap k B) ≫ x1 = specMap (algebraMap k B) ≫ x1)
  obtain ⟨h_theta₀_tr, h_span_tr⟩ :=
    isThetaStructure_pull_translation_twoTorsion h_theta₀ h_span hδ2
  have h_odd := (xsh_odd_and_not_dvd_card hT Xsh x1).1
  have h_pull_eq : (xshFiberBundle Xsh z1).pull ν_fib.left =
      (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).pull (translation δ).left :=
    h_theta₀_tr.pull_eq_of_picClass_eq h_const h_span_tr h_theta₁ h_odd ν_fib (fun l ↦ by
      change (isGroupBaseChange_counit (O := 𝓞 F) _).pullSection (xshDualLevelSections Xsh l) ≫ ν_fib =
        (isGroupBaseChange_counit (O := 𝓞 F) z1).pullSection (xshDualLevelSections Xsh l)
      exact h_sec_eq _) h_cls_tr
  let hbc_z0 := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (specMap (algebraMap k B) ≫ x1)
  let δ_U : (Over.map (specMap (algebraMap k B) ≫ x1)).obj (𝟙_ (Over (Spec (.of B)))) ⟶ Xsh.A_U :=
    hbc_z0.pointEquiv δ
  have h2δ_U : (2 : ℕ) • δ_U = 0 := by dsimp [δ_U]; rw [← map_nsmul, hδ2, map_zero]
  obtain ⟨y_T, hy_T⟩ := rmShiftedTwoTorsion_lift_exists Xsh δ_U h2δ_U
  let z0' : Spec (.of B) ⟶ Xsh.U_sh.toScheme := y_T.left ≫ rmShiftedAct Xsh
  have hy_T_w : y_T.left ≫ (rmShiftedTwoTorsion Xsh).structureMap = specMap (algebraMap k B) ≫ x1 := by
    simpa using y_T.w
  have hz0'_pi : z0' ≫ rmModuli2π Xsh = (specMap (algebraMap k B) ≫ x1) ≫ rmModuli2π Xsh := by
    dsimp only [z0']
    rw [Category.assoc, ← (rmModuli2_quotient_props Xsh).2.2.2.2.1.w, ← Category.assoc, hy_T_w]
  have h_base_0' : z0' ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = z1 ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom := by
    dsimp only [z0', rmShiftedAct]
    rw [Category.assoc, (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.1,
      ← Category.assoc, hy_T_w]
    exact h_base.symm
  have hz0'_eq : z0' = z1 := by
    refine xsh_eq_of_level_coords_eq Xsh z0' z1 h_base_0' fun ω ↦ ?_
    have h_coord1 : Xsh.N_U.pull (z1 ≫ (Xsh.σ ω).left) =
        ((xshFiberBundle Xsh z1).pull ν_fib.left).pull
          (xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω).left := by
      rw [← LineBundle.pull_comp, ← Over.comp_left, h_sec_eq ω,
        xshFiberBundle, ← LineBundle.pull_comp]
      dsimp only [xshFiberSections]
      rw [(isGroupBaseChange_counit (O := 𝓞 F) z1).pullSection_comp (Xsh.σ ω)]
    have h_coord0 : Xsh.N_U.pull (z0' ≫ (Xsh.σ ω).left) =
        ((xshFiberBundle Xsh _).pull (translation δ).left).pull
          (xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω).left := by
      have h1 : Xsh.N_U.pull (z0' ≫ (Xsh.σ ω).left) =
          Xsh.N_U.pull (y_T.left ≫ (SemiCartesianMonoidalCategory.toUnit
            (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left) :=
        calc Xsh.N_U.pull (z0' ≫ (Xsh.σ ω).left)
            = (Xsh.N_U.pull (Xsh.σ ω).left).pull z0' := LineBundle.pull_comp ..
          _ = ((levelCoordBundle Csh ω).pull Xsh.U_sh.ι).pull z0' := by rw [Xsh.σ_pull ω]
          _ = (levelCoordBundle Csh ω).pull (z0' ≫ Xsh.U_sh.ι) := (LineBundle.pull_comp ..).symm
          _ = (levelCoordBundle Csh ω).pull (y_T.left ≫ rmShiftedAct Xsh ≫ Xsh.U_sh.ι) := by
                dsimp only [z0']; rw [Category.assoc]
          _ = ((levelCoordBundle Csh ω).pull (rmShiftedAct Xsh ≫ Xsh.U_sh.ι)).pull y_T.left :=
                LineBundle.pull_comp ..
          _ = (Xsh.N_U.pull (SemiCartesianMonoidalCategory.toUnit
                  (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω +
                  rmShiftedTwoTorsionι Xsh).left).pull y_T.left :=
                congrArg (·.pull y_T.left) (rmShiftedAct_levelCoordBundle_pull Xsh ω)
          _ = Xsh.N_U.pull (y_T.left ≫ (SemiCartesianMonoidalCategory.toUnit
                (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left) :=
                (LineBundle.pull_comp ..).symm
      rw [h1]
      have h_tr_eq : (xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω ≫ translation δ).left ≫
            (xshToFamily Xsh (specMap (algebraMap k B) ≫ x1)).left =
          y_T.left ≫ (SemiCartesianMonoidalCategory.toUnit
            (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left := by
        have h_add : xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω ≫ translation δ =
            xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω +
              SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of B)))) ≫ δ := by
          rw [comp_translation]
        have h_pt : hbc_z0.pointEquiv (xshFiberSections Xsh (specMap (algebraMap k B) ≫ x1) ω +
              SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of B)))) ≫ δ) =
            y_T ≫ (SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
              Xsh.σ ω + rmShiftedTwoTorsionι Xsh) := by
          rw [map_add, comp_add, hy_T]
          have h_p1 : hbc_z0.pointEquiv (xshFiberSections Xsh _ ω) =
              y_T ≫ SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
                Xsh.σ ω := by
            rw [← Category.assoc]
            have h_u : y_T ≫ SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver =
                SemiCartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
            rw [h_u]
            exact Over.OverMorphism.ext (by
              simp only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
              dsimp only [xshFiberSections]
              erw [hbc_z0.pullSection_comp (Xsh.σ ω)]
              simp [Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom])
          have h_p2 : hbc_z0.pointEquiv (SemiCartesianMonoidalCategory.toUnit _ ≫ δ) = δ_U := by
            apply Over.OverMorphism.ext
            have h_u : SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of B)))) =
                𝟙 (𝟙_ (Over (Spec (.of B)))) := rfl
            simp [IsGroupBaseChange.pointEquiv_apply, δ_U, h_u]
          rw [h_p1, h_p2]
        rw [h_add]; exact congrArg Over.Hom.left h_pt
      rw [← LineBundle.pull_comp, ← h_tr_eq, LineBundle.pull_comp, ← LineBundle.pull_comp]; rfl
    rw [h_coord0, h_coord1, h_pull_eq]
  exact hz0'_pi.symm.trans (hz0'_eq ▸ rfl)

end Lib.HilbertModularForms.Geometry.Engine
