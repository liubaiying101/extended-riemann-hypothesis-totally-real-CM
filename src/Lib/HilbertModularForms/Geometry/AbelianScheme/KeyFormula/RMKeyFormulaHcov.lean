module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure

/-!
# RM Key Formula `hcov`: the `d` Non-Redundant Theta Sections Cover `A'`

Proves `rm_hcov`: for any base change `f : S' ⟶ X.U_ab`, the nonvanishing loci of the `d`
sections `rmThetaSections X f j` (`j : Fin (rmThetaSectionCount P he hn r)`) cover
`(rmAbelianSchemeOver X f).toScheme`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New New.LineBundle New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- **`rm_hcov`**: the `d = (r²n)^g · polDegree P e` coset-representative theta sections of
`rmThetaSheafOver X f` have nonvanishing loci covering `(rmAbelianSchemeOver X f).toScheme`. -/
theorem rm_hcov (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) :
    ⨆ j : Fin (rmThetaSectionCount P he hn r),
      (rmThetaSheafOver X f).obj.nonvanishingLocus (rmThetaSections X f j) = ⊤ := by
  refine top_le_iff.mp fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  let p₁ : (rmAbelianSchemeOver X f).toScheme ⟶ X.A_U.left :=
    pullback.fst (rmAbelianScheme X).toOver.hom f
  let z : X.A_U.left := p₁ y
  obtain ⟨s, hzs⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (X.N_U.cover.ge (TopologicalSpace.Opens.mem_top z))
  let κ := X.A_U.left.residueField z
  let q_z : Spec (.of κ) ⟶ X.A_U.left := X.A_U.left.fromSpecResidueField z
  have hqz_pt : q_z (IsLocalRing.closedPoint κ) = z :=
    X.A_U.left.fromSpecResidueField_apply z _
  have hqz_s : LandsIn q_z (X.N_U.opens s) := by
    rw [landsIn_iff_mem, hqz_pt]; exact hzs
  let t : Spec (.of κ) ⟶ X.U_ab.toScheme := q_z ≫ X.A_U.hom
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  let s_z : Spec (.of κ) ⟶ (X.fiber t).left :=
    hbc.isPullback.lift q_z (𝟙 (Spec (.of κ))) (Category.id_comp t).symm
  have hs_z_comp : s_z ≫ (X.toFamily t).left = q_z :=
    hbc.isPullback.lift_fst q_z (𝟙 (Spec (.of κ))) (Category.id_comp t).symm
  let N_t := X.fiberBundle t
  let hNt : N_t.IsLinearSystem := X.embeds.isLinearSystem.pull (X.toFamily t).left
  have hs_z_s : LandsIn s_z (N_t.opens s) := by
    change LandsIn (s_z ≫ (X.toFamily t).left) (X.N_U.opens s)
    rwa [hs_z_comp]
  let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
  obtain ⟨c, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X t hbc
  obtain ⟨j, hj⟩ := exists_rmThetaSectionRep_sub_mem P he hn r s
  let rep := rmThetaSectionRep P he hn r j
  have h_sec : coordSection hNt s = (c rep (-(s - rep)) : κ) • coordSection hNt rep := by
    have hadd := isThetaStructure_coordSection_add_of_mem h_theta hj rep
    rwa [add_sub_cancel] at hadd
  have heval := congrArg (fun σ : N_t.H0 κ ↦ σ.val s (.of κ) s_z) h_sec
  dsimp only [coordSection] at heval
  have hself : N_t.transition s s (.of κ) s_z = 1 :=
    N_t.transition_self s (.of κ) s_z hs_z_s
  rw [hself] at heval
  have hu : IsUnit (N_t.transition s rep (.of κ) s_z) := by
    change 1 = (Scheme.Spec.preimage (s_z ≫ (X.fiber t).hom)).unop.hom (c rep (-(s - rep)) : κ) *
      N_t.transition s rep (.of κ) s_z at heval
    exact ⟨⟨N_t.transition s rep (.of κ) s_z,
      (Scheme.Spec.preimage (s_z ≫ (X.fiber t).hom)).unop.hom (c rep (-(s - rep)) : κ),
      by rw [mul_comm]; exact heval.symm, heval.symm⟩, rfl⟩
  have hs_z_rep : LandsIn s_z (N_t.opens rep) :=
    ((hNt.isHomogeneousCoords_transition hs_z_s).landsIn_iff_isUnit rep).mpr hu
  have hqz_rep : LandsIn q_z (X.N_U.opens rep) := by
    change LandsIn (s_z ≫ (X.toFamily t).left) (X.N_U.opens rep) at hs_z_rep
    rwa [hs_z_comp] at hs_z_rep
  have hz_rep : z ∈ X.N_U.opens rep := by
    rwa [landsIn_iff_mem, hqz_pt] at hqz_rep
  refine ⟨j, ?_⟩
  rw [nonvanishingLocus_rmThetaSections]
  exact hz_rep

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
