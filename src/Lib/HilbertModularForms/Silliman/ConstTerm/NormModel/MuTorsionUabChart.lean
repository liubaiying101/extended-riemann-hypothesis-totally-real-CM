module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.LevelQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionFinite
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionReciprocity
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Base Affine Chart on `(M.X c).U_ab` for `U_1(c)` (`MuTorsionUabChart`)

Provides:
- `qExpGlobToEcyc` (+ `qExpGlobToEcyc_injective`) pushing `M.KGlob`-`q`-series into `E_cyc M`;
- `u1ToTorsion_comp_structureMap`: `u1ToTorsion M 𝔫 c t ≫ str = u1ToUab M 𝔫 c`;
- `MuTorsUabChartData` and `exists_muTorsUabChartData`: an affine open `W_Uab ⊆ (M.X c).U_ab`
  containing `(M.X c).ηU τ₀` whose sections have convergent `M.OGlob`-rational `q`-series
  numerator/denominator representations matching `qExp_Uab_glob M c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsUabChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma kGlob_mapFormalQSeries_injective
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    Function.Injective (TateCuspData.mapFormalQSeries (M := M_lev) (kGlobToEcyc M)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  dsimp only; intro f g hfg; ext ν; exact kGlobToEcyc_injective M (congrArg (fun h ↦ h.coeff ν) hfg)

/-- Canonical injection `Frac(FormalQSeries M_lev M.KGlob) →+* Frac(FormalQSeries M_lev (E_cyc M))`. -/
def qExpGlobToEcyc (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M_lev M.KGlob) →+* FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  IsFractionRing.lift (A := FormalQSeries F M_lev M.KGlob)
    (g := (algebraMap (FormalQSeries F M_lev (E_cyc M)) _).comp
      (TateCuspData.mapFormalQSeries (M := M_lev) (kGlobToEcyc M)))
    ((IsFractionRing.injective (FormalQSeries F M_lev (E_cyc M)) _).comp
      (kGlob_mapFormalQSeries_injective M c))

lemma qExpGlobToEcyc_injective
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    Function.Injective (qExpGlobToEcyc M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  exact RingHom.injective (qExpGlobToEcyc M c)

lemma u1ToTorsion_comp_structureMap (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) :
    u1ToTorsion M 𝔫 c t ≫ (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap = u1ToUab M 𝔫 c := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : IsProper (M.C c).scheme.hom := (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
  let G : Over (Spec (.of M.OGlob)) := Over.mk ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom)
  have : IsSeparated G.hom := MorphismProperty.comp_mem @IsSeparated _ _ inferInstance inferInstance
  let f : (muTorsClosure M 𝔫 c).scheme ⟶ G :=
    Over.homMk (u1ToTorsion M 𝔫 c t ≫ (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap)
      (by rw [Category.assoc]; exact Over.w ((muTorsClosure M 𝔫 c).proj (Sum.inr t)))
  have hfg : f = (muTorsClosure M 𝔫 c).proj (Sum.inl ()) :=
    New.IsSeparatingFamily.hom_ext (muTorsClosure M 𝔫 c).isSeparatingFamily fun τ ↦
      OverMorphism.ext <| by
        change ((muTorsClosure M 𝔫 c).point τ).left ≫
            u1ToTorsion M 𝔫 c t ≫ (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap =
          ((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToUab M 𝔫 c
        rw [← Category.assoc, ← Over.comp_left, ← Over.comp_left,
          ReducedClosure.point_comp_proj, ReducedClosure.point_comp_proj]
        exact rmTorsionComplexPt_comp_structureMap M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ
  exact congrArg Over.Hom.left hfg

lemma genericPoint_point_tau0 (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) {τ₀ : HilbertHalfSpace F}
    (hdense : IsDenseFamily fun _ : Unit ↦ ((muTorsClosure M 𝔫 c).point τ₀).left) :
    ((muTorsClosure M 𝔫 c).point τ₀).left (IsLocalRing.closedPoint ℂ) = genericPoint (U_1 M 𝔫 c) := by
  have : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  refine ((genericPoint_spec (U_1 M 𝔫 c)).eq ?_).symm
  rw [isGenericPoint_def, ← Set.univ_subset_iff, ← hdense.closure_range]
  exact closure_minimal (by rintro _ ⟨⟨⟩, rfl⟩; exact subset_closure rfl) isClosed_closure

lemma genericPoint_C_mem_W0 (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
    genericPoint (M.C c).scheme.left ∈ (rmLevelQExpData M c).W₀ ⊓ (M.X c).U_ab := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  refine ⟨((genericPoint_spec _).mem_open_set_iff (rmLevelQExpData M c).W₀.isOpen).mpr
    (by rw [Set.univ_inter]; exact Set.nonempty_coe_sort.mp (rmLevelQExpData M c).hneW₀), ?_⟩
  rw [← genericPoint_eq_of_isOpenImmersion (M.X c).U_ab.ι, ← Scheme.Opens.range_ι]
  exact Set.mem_range_self _

lemma exists_s0_coord_ne_zero (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) (t : MuTorsIdx P 𝔫 c) :
    ∃ s : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1),
      rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0 := by
  have hcoords := ((M.X c).u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t])
  obtain ⟨s, hs⟩ := ((M.X c).N_U.pull ((Over.mapPullbackAdj ((M.X c).ηU τ)).counit.app (M.X c).A_U).left).exists_landsIn
    (atGeneric ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]))
  exact ⟨s, ((hcoords s).1.mp hs).ne_zero⟩

lemma expMap_torsIdxRep_muTorsToTorsIdx
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    ((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))) =
      ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  refine (((M.X c).u τ).eq_zero_iff _).mp ?_
  rw [← map_sub, (M.X c).u_lattice τ]
  have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t)).choose_spec
  have hmem_z : ![(0 : F), muTorsRep t] ∈ torsSubmod P 𝔫 c := by
    rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.restrictScalars_mem, mem_polarizationLattice]
    have hm := muTorsRep_torsNorm_mem P 𝔫 c t
    change _ ∈ muTorsFracIdeal P c at hm; rw [muTorsFracIdeal] at hm; exact ⟨by simp, by simpa using hm⟩
  have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t], hmem_z⟩ : torsSubmod P 𝔫 c) =
      muTorsToTorsIdx P 𝔫 c t := by
    have hconv := congrArg (muTorsToTorsIdx P 𝔫 c) (muTorsRep_mk_sub_mem P 𝔫 c t)
    rwa [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
  have hsub : torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t] ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
    (Submodule.Quotient.eq ((Submodule.restrictScalars ℤ
      (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F))).submoduleOf (torsSubmod P 𝔫 c))).mp
        (hq.trans hmk.symm)
  exact ⟨_, neg_mem hsub, by rw [neg_sub]⟩

/-- Base affine open `W_Uab ⊆ (M.X c).U_ab` containing `(M.X c).ηU τ₀` with convergent
`M.OGlob`-rational `q`-series representations matching `qExp_Uab_glob`. -/
structure MuTorsUabChartData
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) where
  τ₀ : HilbertHalfSpace F
  hdense : IsDenseFamily fun _ : Unit ↦ ((muTorsClosure M 𝔫 c).point τ₀).left
  W_Uab : (M.X c).U_ab.toScheme.Opens
  hW_Uab_aff : IsAffineOpen W_Uab
  hW_Uab_pt : LandsIn ((M.X c).ηU τ₀) W_Uab
  hW_Uab_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
    LandsIn ((M.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_Uab
  eval_W_Uab : ∀ b : Γ((M.X c).U_ab.toScheme, W_Uab),
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    letI : Nonempty W_Uab := ⟨⟨(M.X c).ηU τ₀ (IsLocalRing.closedPoint ℂ), hW_Uab_pt trivial⟩⟩
    ∃ (N D : FormalQSeries F M_lev M.OGlob) (fN fD : HilbertHalfSpace F → ℂ),
      D ≠ 0 ∧
      qExp_Uab_glob M c ((M.X c).U_ab.toScheme.germToFunctionField W_Uab b) =
        algebraMap (FormalQSeries F M_lev M.KGlob) _
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) N) /
        algebraMap (FormalQSeries F M_lev M.KGlob) _
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) D) ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO N) fN ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO D) fD ∧
      AnalyticOnNhd ℂ (fun z ↦ fN (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      AnalyticOnNhd ℂ (fun z ↦ fD (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      ∀ τ : HilbertHalfSpace F, LandsIn ((M.X c).ηU τ) W_Uab →
        fD τ ≠ 0 ∧ fN τ = fD τ * ofSection b (.of ℂ) ((M.X c).ηU τ)

private lemma germ_map_eq_germ {Z : Scheme.{0}} [IrreducibleSpace Z]
    {U V : Z.Opens} [Nonempty U] [Nonempty V] (hle : V ≤ U) (s : Γ(Z, U)) :
    Z.germToFunctionField V (Z.presheaf.map (homOfLE hle).op s) = Z.germToFunctionField U s :=
  ConcreteCategory.congr_hom (Z.presheaf.germ_res (homOfLE hle) (genericPoint Z)
    (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) s

private lemma landsIn_basicOpen_preimage {X₁ X₂ : Scheme.{0}} (ι : X₁ ⟶ X₂) {W_C : X₂.Opens}
    (r_C : Γ(X₂, W_C)) {η : Spec (.of ℂ) ⟶ X₁} {pt : Spec (.of ℂ) ⟶ X₂} (hη : η ≫ ι = pt)
    (hW : LandsIn pt W_C) (hunit : IsUnit (ofSection r_C (.of ℂ) pt)) :
    LandsIn η (ι ⁻¹ᵁ X₂.basicOpen r_C) :=
  landsIn_preimage.2 (hη.symm ▸ (landsIn_basicOpen hW r_C).2 hunit)

/-- Existence of `MuTorsUabChartData M c`. -/
theorem exists_muTorsUabChartData
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    Nonempty (MuTorsUabChartData M c) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_C_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let X := M.X c
  let dC := rmLevelQExpData M c
  let W_C := dC.W₀
  obtain ⟨r_C, hr_C_le, hr_C_gen⟩ :=
    dC.hW₀.exists_basicOpen_le ⟨genericPoint (M.C c).scheme.left, genericPoint_C_mem_W0 M c⟩
      (genericPoint_C_mem_W0 M c).1
  let V_C : (M.C c).scheme.left.Opens := (M.C c).scheme.left.basicOpen r_C
  have hV_C_aff : IsAffineOpen V_C := dC.hW₀.basicOpen r_C
  have hV_C_le_W : V_C ≤ W_C := (M.C c).scheme.left.basicOpen_le r_C
  have hV_C_le_Uab : V_C ≤ X.U_ab := hr_C_le.trans inf_le_right
  let W_Uab : X.U_ab.toScheme.Opens := X.U_ab.ι ⁻¹ᵁ V_C
  have hW_Uab_aff : IsAffineOpen W_Uab :=
    hV_C_aff.preimage_of_isOpenImmersion X.U_ab.ι
      (by simpa [Scheme.Opens.opensRange_ι] using hV_C_le_Uab)
  have hV_C_img : X.U_ab.ι ''ᵁ W_Uab = V_C :=
    TopologicalSpace.Opens.ext (Set.image_preimage_eq_of_subset (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]; exact hV_C_le_Uab))
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_muTorsClosure M 𝔫 c
  let pt_U : Spec (.of ℂ) ⟶ U_1 M 𝔫 c := ((muTorsClosure M 𝔫 c).point τ₀).left
  have hpt_U_gen : pt_U (IsLocalRing.closedPoint ℂ) = genericPoint (U_1 M 𝔫 c) :=
    genericPoint_point_tau0 M c hdense
  have hη₀_gen : X.ηU τ₀ (IsLocalRing.closedPoint ℂ) = genericPoint X.U_ab.toScheme := by
    have hcomp : pt_U ≫ u1ToUab M 𝔫 c = X.ηU τ₀ := by
      rw [← Over.comp_left]
      change ((muTorsClosure M 𝔫 c).point τ₀ ≫ (muTorsClosure M 𝔫 c).proj (.inl ())).left = _
      rw [ReducedClosure.point_comp_proj]; rfl
    rw [← hcomp]
    erw [Scheme.Hom.comp_apply, hpt_U_gen, genericPoint_map_of_isDominant]
  have hW_Uab_pt : LandsIn (X.ηU τ₀) W_Uab := fun z _ ↦ by
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    change X.U_ab.ι (X.ηU τ₀ (IsLocalRing.closedPoint ℂ)) ∈ V_C
    rw [hη₀_gen, genericPoint_eq_of_isOpenImmersion]; exact hr_C_gen
  have hV_C_pt (τ : HilbertHalfSpace F) (hτ : LandsIn (X.ηU τ) W_Uab) :
      LandsIn ((M.C c).point τ).left V_C := by
    rw [← X.ηU_eq τ]; exact landsIn_preimage.1 hτ
  obtain ⟨Nr, Dr, fNr, fDr, hDr_ne, hqr, hconvNr, hconvDr, hanNr, hanDr, hevr⟩ := dC.eval_W₀ r_C
  have hV_C_pt0 : LandsIn ((M.C c).point τ₀).left V_C := hV_C_pt τ₀ hW_Uab_pt
  have hfNr0 : fNr τ₀ ≠ 0 := by
    obtain ⟨hDr0, hfr0⟩ := hevr τ₀ (hV_C_pt0.mono hV_C_le_W)
    have hur0 : IsUnit (ofSection r_C (.of ℂ) ((M.C c).point τ₀).left) :=
      (landsIn_basicOpen (hV_C_pt0.mono hV_C_le_W) r_C).1 hV_C_pt0
    rw [hfr0]; exact mul_ne_zero hDr0 hur0.ne_zero
  have hW_Uab_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      LandsIn (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_Uab := by
    have hτ₀_c : (fun w ↦ (τ₀ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
    have hfNr0' : fNr (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 := by
      simpa only [show (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos] using hfNr0
    filter_upwards [dC.hW₀_nhd τ₀ (hV_C_pt0.mono hV_C_le_W),
      (hanNr _ hτ₀_c).continuousAt.eventually_ne hfNr0'] with z hW_z hNr_z
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    exact landsIn_basicOpen_preimage X.U_ab.ι r_C (X.ηU_eq τ') hW_z
      (Ne.isUnit fun h0 ↦ hNr_z (by rw [(hevr τ' hW_z).2, h0, mul_zero]))
  have hNr_ne : Nr ≠ 0 := fun h0 ↦ by
    have hs1 : HasSum (fun ν : PosSupport (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) ↦
        (0 : FormalQSeries F _ ℂ).coeff ν * eF ν.1 τ₀) (fNr τ₀) := by simpa [h0] using (hconvNr τ₀).2
    have hs0 : HasSum (fun ν : PosSupport (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) ↦
        (0 : FormalQSeries F _ ℂ).coeff ν * eF ν.1 τ₀) 0 := by
      have hfn : (fun ν : PosSupport (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) ↦
          (0 : FormalQSeries F _ ℂ).coeff ν * eF ν.1 τ₀) = 0 := funext fun _ ↦ zero_mul _
      rw [hfn]; exact hasSum_zero
    exact hfNr0 (hs1.unique hs0)
  have : Nonempty W_Uab := ⟨⟨X.ηU τ₀ (IsLocalRing.closedPoint ℂ), hW_Uab_pt trivial⟩⟩
  refine ⟨⟨τ₀, hdense, W_Uab, hW_Uab_aff, hW_Uab_pt, hW_Uab_nhd, fun b ↦ ?_⟩⟩
  let e_b : Γ((M.C c).scheme.left, V_C) ≅ Γ(X.U_ab.toScheme, W_Uab) :=
    (M.C c).scheme.left.presheaf.mapIso (eqToIso hV_C_img).op ≪≫ X.U_ab.ι.appIso W_Uab
  let b_V : Γ((M.C c).scheme.left, V_C) := e_b.inv b
  have hb_V : X.U_ab.ι.app V_C b_V = b := by
    have hhom : e_b.hom = X.U_ab.ι.app V_C := by
      dsimp only [e_b, Iso.trans_hom, Functor.mapIso_hom]
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE,
        show (eqToIso hV_C_img).op.hom = (homOfLE hV_C_img.le).op from rfl,
        Scheme.Hom.map_appLE]
    have h2 : e_b.hom b_V = b := e_b.inv_hom_id_apply b
    rwa [hhom] at h2
  have : IsLocalization.Away r_C Γ((M.C c).scheme.left, V_C) := dC.hW₀.isLocalization_basicOpen r_C
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r_C) b_V
  have ha' : b_V * (M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op (r_C ^ k) =
      (M.C c).scheme.left.presheaf.map (homOfLE hV_C_le_W).op a := ha
  obtain ⟨Na, Da, fNa, fDa, hDa_ne, hqa, hconvNa, hconvDa, hanNa, hanDa, heva⟩ := dC.eval_W₀ a
  let : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.OGlob) :=
    isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
    isDomain_formalQSeries
  let N := Na * Dr ^ k
  let D := Da * Nr ^ k
  let fN : HilbertHalfSpace F → ℂ := fun τ ↦ fNa τ * fDr τ ^ k
  let fD : HilbertHalfSpace F → ℂ := fun τ ↦ fDa τ * fNr τ ^ k
  have hD_ne : D ≠ 0 := mul_ne_zero hDa_ne (pow_ne_zero k hNr_ne)
  have hq_eq : qExp_Uab_glob M c (X.U_ab.toScheme.germToFunctionField W_Uab b) =
      algebraMap (FormalQSeries F _ M.KGlob) _
        (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) N) /
      algebraMap (FormalQSeries F _ M.KGlob) _
        (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) D) := by
    have : Nonempty W_Uab := ⟨⟨X.ηU τ₀ (IsLocalRing.closedPoint ℂ), hW_Uab_pt trivial⟩⟩
    have : Nonempty V_C := ⟨⟨((M.C c).point τ₀).left (IsLocalRing.closedPoint ℂ), hV_C_pt0 trivial⟩⟩
    have : Nonempty W_C := dC.hneW₀
    have hψ_b : ψ_Uab_to_C M c (X.U_ab.toScheme.germToFunctionField W_Uab b) =
        (M.C c).scheme.left.germToFunctionField V_C b_V := by
      have hg := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap X.U_ab.ι V_C) b_V
      change dominantFunctionFieldMap X.U_ab.ι ((M.C c).scheme.left.germToFunctionField V_C b_V) =
        X.U_ab.toScheme.germToFunctionField W_Uab (X.U_ab.ι.app V_C b_V) at hg
      rw [hb_V] at hg
      have hcomp := congrArg (· ((M.C c).scheme.left.germToFunctionField V_C b_V))
        (ψ_Uab_to_C_comp_dominant M c)
      rw [RingHom.comp_apply, RingHom.id_apply] at hcomp
      rw [← hg]; exact hcomp
    have hgerm_mul : (M.C c).scheme.left.germToFunctionField V_C b_V *
        ((M.C c).scheme.left.germToFunctionField W_C r_C) ^ k =
        (M.C c).scheme.left.germToFunctionField W_C a := by
      have h1 := congrArg ((M.C c).scheme.left.germToFunctionField V_C) ha'
      rw [map_mul, germ_map_eq_germ hV_C_le_W, germ_map_eq_germ hV_C_le_W, map_pow] at h1
      exact h1
    have hq_mul : qExp_Uab_glob M c (X.U_ab.toScheme.germToFunctionField W_Uab b) *
        (dC.qExp ((M.C c).scheme.left.germToFunctionField W_C r_C)) ^ k =
        dC.qExp ((M.C c).scheme.left.germToFunctionField W_C a) := by
      change dC.qExp (ψ_Uab_to_C M c (X.U_ab.toScheme.germToFunctionField W_Uab b)) * _ = _
      rw [hψ_b, ← map_pow, ← map_mul, hgerm_mul]
    rw [hqa, hqr] at hq_mul
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    have h_inj_K (S : FormalQSeries F M_lev M.OGlob) (hS : S ≠ 0) :
        algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) S) ≠ 0 := fun h0 ↦
      hS <| FormalQSeries.ext <| funext fun ν ↦ IsFractionRing.injective M.OGlob M.KGlob
        ((congrArg (fun f : FormalQSeries F M_lev M.KGlob ↦ f.coeff ν)
          (IsFractionRing.injective (FormalQSeries F M_lev M.KGlob)
            (FractionRing (FormalQSeries F M_lev M.KGlob)) (h0.trans (map_zero _).symm))).trans
          (map_zero _).symm)
    have hNr_K_ne := h_inj_K Nr hNr_ne
    have hDr_K_ne := h_inj_K Dr hDr_ne
    have hDa_K_ne := h_inj_K Da hDa_ne
    simp only [N, D, map_mul, map_pow]
    have h_pow_ne : (algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
        (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Nr) /
        algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
        (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Dr)) ^ k ≠ 0 :=
      pow_ne_zero k (div_ne_zero hNr_K_ne hDr_K_ne)
    have hq_div : qExp_Uab_glob M c (X.U_ab.toScheme.germToFunctionField W_Uab b) =
        (algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Na) /
         algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Da)) /
        ((algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Nr) /
         algebraMap (FormalQSeries F M_lev M.KGlob) (FractionRing (FormalQSeries F M_lev M.KGlob))
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) Dr)) ^ k) :=
      (eq_div_iff h_pow_ne).mpr hq_mul
    dsimp only [M_lev] at hDa_K_ne hNr_K_ne hDr_K_ne hq_div
    rw [hq_div, div_pow]; field_simp [hDa_K_ne, hNr_K_ne, hDr_K_ne]
  refine ⟨N, D, fN, fD, hD_ne, hq_eq,
    by simpa only [N, map_mul, map_pow] using hasSum_formalQSeries_mul hconvNa (hconvDr.pow k),
    by simpa only [D, map_mul, map_pow] using hasSum_formalQSeries_mul hconvDa (hconvNr.pow k),
    fun z hz ↦ (hanNa z hz).mul ((hanDr z hz).pow k),
    fun z hz ↦ (hanDa z hz).mul ((hanNr z hz).pow k), fun τ hτ ↦ ?_⟩
  obtain ⟨hDaτ, hfaτ⟩ := heva τ ((hV_C_pt τ hτ).mono hV_C_le_W)
  obtain ⟨hDrτ, hfrτ⟩ := hevr τ ((hV_C_pt τ hτ).mono hV_C_le_W)
  have hurτ : IsUnit (ofSection r_C (.of ℂ) ((M.C c).point τ).left) :=
    (landsIn_basicOpen ((hV_C_pt τ hτ).mono hV_C_le_W) r_C).1 (hV_C_pt τ hτ)
  have hfNrτ : fNr τ ≠ 0 := by rw [hfrτ]; exact mul_ne_zero hDrτ hurτ.ne_zero
  refine ⟨mul_ne_zero hDaτ (pow_ne_zero k hfNrτ), ?_⟩
  have h_sec_rel : ofSection b (.of ℂ) (X.ηU τ) *
      (ofSection r_C (.of ℂ) ((M.C c).point τ).left) ^ k =
      ofSection a (.of ℂ) ((M.C c).point τ).left := by
    have h_res := congrArg (ofSection · (.of ℂ) ((M.C c).point τ).left) ha'
    rw [ofSection_eq (hV_C_pt τ hτ), map_mul, ← ofSection_eq (hV_C_pt τ hτ),
      ← ofSection_eq (hV_C_pt τ hτ), ofSection_map _ _ (hV_C_pt τ hτ),
      ofSection_map _ _ (hV_C_pt τ hτ), ofSection_eq ((hV_C_pt τ hτ).mono hV_C_le_W), map_pow,
      ← ofSection_eq ((hV_C_pt τ hτ).mono hV_C_le_W)] at h_res
    have h_bV : ofSection b_V (.of ℂ) ((M.C c).point τ).left = ofSection b (.of ℂ) (X.ηU τ) := by
      rw [← hb_V, ← X.ηU_eq τ, Scheme.Hom.app_eq_appLE, ofSection_appLE X.U_ab.ι le_rfl b_V hτ]
    rwa [h_bV] at h_res
  calc fN τ = fNa τ * fDr τ ^ k := rfl
    _ = (fDa τ * ofSection a (.of ℂ) ((M.C c).point τ).left) * fDr τ ^ k := by rw [hfaτ]
    _ = fDa τ * (fDr τ * ofSection r_C (.of ℂ) ((M.C c).point τ).left) ^ k * ofSection b (.of ℂ) (X.ηU τ) := by
      rw [← h_sec_rel]; ring
    _ = fD τ * ofSection b (.of ℂ) (X.ηU τ) := by rw [← hfrτ]

end MuTorsUabChart

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
