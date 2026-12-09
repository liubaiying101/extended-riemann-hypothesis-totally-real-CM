module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpUnits
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI

/-!
# Galois and `(𝓞 F / 𝔓)ˣ` Equivariance of `qExp_U1` (`MuTorsionQExpEquiv`)

Proves the generator formula `qExp_U1_act_U1_g_tors` for `act_U1 M c a` and the reciprocity
compatibility `sigma_qExp_U1` between coefficientwise `Gal(E_cyc M / M.KGlob)` and `act_U1 M c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsQExpEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private lemma dominantFunctionFieldMap_congr {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IrreducibleSpace Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

/-- Relation on `(U_1 M 𝔫 c).functionField` for the action `act_U1 M c a` on torsion coordinates
`ch.π_U1 (MvPolynomial.X (t, j))`. -/
theorem act_U1_g_tors_mul_eq
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) :
    let d := muTorsQExpData M c
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
      (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
    let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c a).asIso.hom.left
    let t' := muTorsAct (crtRep p 𝔫 a) t
    let g (u : MuTorsIdx P 𝔫 c) (k) :=
      (U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 (d.ch.π_U1 (MvPolynomial.X (u, k)))
    dominantFunctionFieldMap α (g t j) * g t' (d.ch.s₀ t) = g t' j := by
  let d := muTorsQExpData M c
  let ch := d.ch
  let W : (U_1 M 𝔫 c).Opens := ch.W_U1
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Nonempty W := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
  let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c a).asIso.hom.left
  let t' := muTorsAct (crtRep p 𝔫 a) t
  let W' : (U_1 M 𝔫 c).Opens := W ⊓ α ⁻¹ᵁ W
  have hgenW : genericPoint (U_1 M 𝔫 c) ∈ W := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W
  have hgenW' : genericPoint (U_1 M 𝔫 c) ∈ W' :=
    ⟨hgenW, by change α (genericPoint (U_1 M 𝔫 c)) ∈ W; rwa [genericPoint_map_of_isDominant α]⟩
  let : Nonempty W' := ⟨⟨genericPoint (U_1 M 𝔫 c), hgenW'⟩⟩
  let g_sec (u : MuTorsIdx P 𝔫 c) (k) : Γ(U_1 M 𝔫 c, W) := ch.π_U1 (MvPolynomial.X (u, k))
  let s_L : Γ(U_1 M 𝔫 c, W') :=
    α.appLE W W' inf_le_right (g_sec t j) *
      (U_1 M 𝔫 c).presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op (g_sec t' (ch.s₀ t))
  let s_R : Γ(U_1 M 𝔫 c, W') :=
    (U_1 M 𝔫 c).presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op (g_sec t' j)
  have h_agree (τ : HilbertHalfSpace F) (hτ : LandsIn ((muTorsClosure M 𝔫 c).point τ).left W') :
      ofSection s_L (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
        ofSection s_R (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
    let pt := ((muTorsClosure M 𝔫 c).point τ).left
    have hτW : LandsIn pt W := hτ.mono inf_le_left
    have hτ_α : LandsIn (pt ≫ α) W := landsIn_preimage.1 (hτ.mono inf_le_right)
    have hpt_α : pt ≫ α = ((muTorsClosure M 𝔫 c).point ((gamma0MuTorsAct M c a).1⁻¹ • τ)).left := by
      change ((muTorsClosure M 𝔫 c).point τ).left ≫ (act_U1 M c a).asIso.hom.left = _
      rw [act_U1_hom_left, ← Over.comp_left, muTorsActScheme_comp_point]
    have hτ_γ : LandsIn ((muTorsClosure M 𝔫 c).point ((gamma0MuTorsAct M c a).1⁻¹ • τ)).left W := by
      rwa [← hpt_α]
    rw [ofSection_eq hτ, map_mul, ← ofSection_eq hτ, ← ofSection_eq hτ,
      ofSection_appLE α inf_le_right _ hτ,
      ofSection_map (g_sec t' (ch.s₀ t)) (homOfLE (inf_le_left : W' ≤ W)).op hτ,
      ofSection_map (g_sec t' j) (homOfLE (inf_le_left : W' ≤ W)).op hτ]
    have hev_lhs : ofSection (g_sec t j) (.of ℂ) (pt ≫ α) =
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) ((gamma0MuTorsAct M c a).1⁻¹ • τ) j
            (rmPeriodMap ((gamma0MuTorsAct M c a).1⁻¹ • τ) ![0, muTorsRep t]) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) ((gamma0MuTorsAct M c a).1⁻¹ • τ)
            (ch.s₀ t) (rmPeriodMap ((gamma0MuTorsAct M c a).1⁻¹ • τ) ![0, muTorsRep t]))⁻¹ := by
      rw [hpt_α]
      have h3 := (ch.hπ_U1_eval _ hτ_γ).2.2 (MvPolynomial.X (t, j))
      simpa [g_sec, MvPolynomial.eval₂_X] using h3
    have hev_rhs1 : ofSection (g_sec t' (ch.s₀ t)) (.of ℂ) pt =
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t) (rmPeriodMap τ ![0, muTorsRep t']) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t')
            (rmPeriodMap τ ![0, muTorsRep t']))⁻¹ := by
      have h3 := (ch.hπ_U1_eval τ hτW).2.2 (MvPolynomial.X (t', ch.s₀ t))
      simpa [g_sec, MvPolynomial.eval₂_X] using h3
    have hev_rhs2 : ofSection (g_sec t' j) (.of ℂ) pt =
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ j (rmPeriodMap τ ![0, muTorsRep t']) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t')
            (rmPeriodMap τ ![0, muTorsRep t']))⁻¹ := by
      have h3 := (ch.hπ_U1_eval τ hτW).2.2 (MvPolynomial.X (t', j))
      simpa [g_sec, MvPolynomial.eval₂_X] using h3
    let q₁ := (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t)
        ((gamma0MuTorsAct M c a).1⁻¹ • τ)).left ≫ (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left
    let q₂ := (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left ≫
      (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left
    have hq_eq : q₁ = q₂ := by
      dsimp only [q₁, q₂]
      rw [← point_comp_u1ToTorsion M c t ((gamma0MuTorsAct M c a).1⁻¹ • τ), ← hpt_α,
        Category.assoc, Category.assoc]
      change pt ≫ (act_U1 M c a).asIso.hom.left ≫ u1ToTorsion M 𝔫 c t ≫ _ = _
      rw [← Category.assoc (Hom.left ((act_U1 M c) a).asIso.hom),
        act_U1_comp_u1ToTorsion, ← Category.assoc, point_comp_u1ToTorsion M c t' τ]
    have hq₁_exp : q₁ = (((M.X c).u ((gamma0MuTorsAct M c a).1⁻¹ • τ)).expMap
          (rmPeriodMap ((gamma0MuTorsAct M c a).1⁻¹ • τ) ![0, muTorsRep t])).left ≫
        ((M.X c).toFamily ((M.X c).ηU ((gamma0MuTorsAct M c a).1⁻¹ • τ))).left := by
      dsimp only [q₁]
      rw [rmTorsionComplexPt_comp_ι, rmPeriodMap_torsIdxRep_eq_muTorsRep]
    have hq₂_exp : q₂ = (((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t'])).left ≫
        ((M.X c).toFamily ((M.X c).ηU τ)).left := by
      dsimp only [q₂]
      rw [rmTorsionComplexPt_comp_ι, rmPeriodMap_torsIdxRep_eq_muTorsRep]
    have hc₁ : (M.X c).N_U.IsHomogeneousCoords q₁
        (fun k ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) ((gamma0MuTorsAct M c a).1⁻¹ • τ) k
          (rmPeriodMap ((gamma0MuTorsAct M c a).1⁻¹ • τ) ![0, muTorsRep t])) := by
      rw [hq₁_exp]
      exact New.LineBundle.IsHomogeneousCoords.pull_iff.mp
        (((M.X c).u_theta ((gamma0MuTorsAct M c a).1⁻¹ • τ)).hasFieldCoords _)
    have hc₂ : (M.X c).N_U.IsHomogeneousCoords q₂
        (fun k ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k
          (rmPeriodMap τ ![0, muTorsRep t'])) := by
      rw [hq₂_exp]
      exact New.LineBundle.IsHomogeneousCoords.pull_iff.mp (((M.X c).u_theta τ).hasFieldCoords _)
    have hs0_ne_γ : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) ((gamma0MuTorsAct M c a).1⁻¹ • τ)
        (ch.s₀ t) (rmPeriodMap ((gamma0MuTorsAct M c a).1⁻¹ • τ) ![0, muTorsRep t]) ≠ 0 :=
      (ch.hπ_U1_eval _ hτ_γ).2.1 t
    have hs0_lands : LandsIn q₁ ((M.X c).N_U.opens (ch.s₀ t)) :=
      (hc₁.landsIn_iff_isUnit (ch.s₀ t)).2 hs0_ne_γ.isUnit
    have hs0_ne_τ : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t)
        (rmPeriodMap τ ![0, muTorsRep t']) ≠ 0 :=
      (hc₂.landsIn_iff_isUnit (ch.s₀ t)).1 (hq_eq ▸ hs0_lands) |>.ne_zero
    have h_trans :=
      (hc₁.transition_eq_mul_inverse hs0_ne_γ.isUnit j).symm.trans
        (congrArg (fun q ↦ (M.X c).N_U.transition (ch.s₀ t) j (.of ℂ) q) hq_eq) |>.trans
        (hc₂.transition_eq_mul_inverse hs0_ne_τ.isUnit j)
    simp only [Ring.inverse_eq_inv'] at h_trans
    have hs0t'_ne : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t')
        (rmPeriodMap τ ![0, muTorsRep t']) ≠ 0 :=
      (ch.hπ_U1_eval τ hτW).2.1 t'
    rw [hev_lhs, hev_rhs1, hev_rhs2, h_trans]
    field_simp [hs0_ne_τ, hs0t'_ne]
  have hs_eq : s_L = s_R := by
    refine (U_1 M 𝔫 c).sheaf.eq_of_locally_eq'
      (fun V : {V : (U_1 M 𝔫 c).Opens // IsAffineOpen V ∧ V ≤ W'} ↦ V.1) W'
      (fun V ↦ homOfLE V.2.2) (fun x hx ↦ by
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW'⟩ :=
          (U_1 M 𝔫 c).isBasis_affineOpens.exists_subset_of_mem_open hx W'.isOpen
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV, hVW'⟩, hxV⟩) s_L s_R fun V ↦ ?_
    have hV_l : LandsIn V.2.1.fromSpec V.1 := by simpa using landsIn_fromSpec V.2.1 (𝟙 _)
    have h_ext := (muTorsClosure M 𝔫 c).isSeparatingFamily.pointFn_ext
      (isRegularOn_ofSection s_L) (isRegularOn_ofSection s_R)
      h_agree Γ(U_1 M 𝔫 c, V.1) V.2.1.fromSpec (hV_l.mono V.2.2)
    have hev (r : Γ(U_1 M 𝔫 c, W')) :
        ofSection r Γ(U_1 M 𝔫 c, V.1) V.2.1.fromSpec =
          (U_1 M 𝔫 c).presheaf.map (homOfLE V.2.2).op r := by
      rw [← ofSection_map (s := r) (homOfLE V.2.2).op hV_l]
      simpa using ofSection_map_fromSpec V.2.1 ((U_1 M 𝔫 c).presheaf.map (homOfLE V.2.2).op r) (𝟙 _)
    change (U_1 M 𝔫 c).presheaf.map (homOfLE V.2.2).op s_L =
      (U_1 M 𝔫 c).presheaf.map (homOfLE V.2.2).op s_R
    rwa [hev, hev] at h_ext
  have hg_eq := congrArg ((U_1 M 𝔫 c).germToFunctionField W') hs_eq
  dsimp only [s_L, s_R] at hg_eq
  rw [map_mul] at hg_eq
  have h1 : (U_1 M 𝔫 c).germToFunctionField W' (α.appLE W W' inf_le_right (g_sec t j)) =
      dominantFunctionFieldMap α ((U_1 M 𝔫 c).germToFunctionField W (g_sec t j)) := by
    have hcmp := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap α W)
      (g_sec t j)
    have hres : (U_1 M 𝔫 c).germToFunctionField (α ⁻¹ᵁ W) (α.app W (g_sec t j)) =
        (U_1 M 𝔫 c).germToFunctionField W' (α.appLE W W' inf_le_right (g_sec t j)) :=
      (ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE inf_le_right)
        (genericPoint (U_1 M 𝔫 c)) hgenW') (α.app W (g_sec t j))).symm
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcmp
    exact hres.symm.trans hcmp.symm
  have h2 (s : Γ(U_1 M 𝔫 c, W)) :
      (U_1 M 𝔫 c).germToFunctionField W' ((U_1 M 𝔫 c).presheaf.map (homOfLE inf_le_left).op s) =
        (U_1 M 𝔫 c).germToFunctionField W s :=
    ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE inf_le_left)
      (genericPoint (U_1 M 𝔫 c)) hgenW') s
  rwa [h1, h2, h2] at hg_eq

/-- For every `a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ` and `t : MuTorsIdx P 𝔫 c`, the shifted
theta denominator `muTorsThetaQSeries ... (muTorsAct (crtRep p 𝔫 a) t) (ch.s₀ t)` is nonzero
and `qExp_U1` evaluates `act_U1 M c a` on `g_tors t j` to the shifted theta ratio. -/
theorem qExp_U1_act_U1_g_tors
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) :
    let d := muTorsQExpData M c
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
      (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    let t' := muTorsAct (crtRep p 𝔫 a) t
    let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c a).asIso.hom.left
    muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t) (zetaBigEcyc M) ≠ 0 ∧
    d.qExp_U1 (dominantFunctionFieldMap α
        ((U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 (d.ch.π_U1 (MvPolynomial.X (t, j))))) =
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' j (zetaBigEcyc M)) /
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t) (zetaBigEcyc M)) := by
  let d := muTorsQExpData M c
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let t' := muTorsAct (crtRep p 𝔫 a) t
  let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c a).asIso.hom.left
  let g (u : MuTorsIdx P 𝔫 c) (k) :=
    (U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 (d.ch.π_U1 (MvPolynomial.X (u, k)))
  have h1 := act_U1_g_tors_mul_eq M c a t (d.ch.s₀ t')
  dsimp only at h1
  have hq1 : d.qExp_U1 (g t' (d.ch.s₀ t')) = 1 := by
    rw [d.qExp_U1_g_tors t' (d.ch.s₀ t'), div_self]
    exact fun h0 ↦ d.denom_t_ne_zero t' (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hg1_ne : g t' (d.ch.s₀ t') ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hq1; exact zero_ne_one hq1
  have hden_g_ne : g t' (d.ch.s₀ t) ≠ 0 := fun h0 ↦
    hg1_ne (by
      have h1' := h1
      change dominantFunctionFieldMap α (g t (d.ch.s₀ t')) * g t' (d.ch.s₀ t) = g t' (d.ch.s₀ t') at h1'
      rw [h0, mul_zero] at h1'; exact h1'.symm)
  have hq_den : d.qExp_U1 (g t' (d.ch.s₀ t)) ≠ 0 := fun h0 ↦
    hden_g_ne (d.qExp_U1.injective (h0.trans (map_zero _).symm))
  have hden_ne : muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t)
      (zetaBigEcyc M) ≠ 0 := fun h0 ↦ by
    have hq := d.qExp_U1_g_tors t' (d.ch.s₀ t)
    rw [h0, map_zero, zero_div] at hq
    exact hq_den hq
  refine ⟨hden_ne, ?_⟩
  have hm := congrArg d.qExp_U1 (act_U1_g_tors_mul_eq M c a t j)
  dsimp only at hm
  rw [map_mul, d.qExp_U1_g_tors t' (d.ch.s₀ t), d.qExp_U1_g_tors t' j] at hm
  have hden_t'_ne : algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
      (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t') (zetaBigEcyc M)) ≠ 0 :=
    fun h0 ↦ d.denom_t_ne_zero t' (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hden_s0_ne : algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
      (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t) (zetaBigEcyc M)) ≠ 0 :=
    fun h0 ↦ hden_ne (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have h_want : (algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' j (zetaBigEcyc M)) /
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t) (zetaBigEcyc M))) *
      (algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t) (zetaBigEcyc M)) /
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t') (zetaBigEcyc M))) =
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' j (zetaBigEcyc M)) /
      algebraMap _ (FractionRing (FormalQSeries F M_lev (E_cyc M)))
        (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t' (d.ch.s₀ t') (zetaBigEcyc M)) := by
    field_simp [hden_s0_ne, hden_t'_ne]
  exact mul_right_cancel₀ (div_ne_zero hden_s0_ne hden_t'_ne) (hm.trans h_want.symm)

/-- **Reciprocity on `U_1(c)` Function Field**: coefficientwise `σ ∈ Gal(E_cyc M / M.KGlob)` on
`qExp_U1 M c` equals precomposition with `(act_U1 M c u_σ).asIso.hom.left`. -/
theorem sigma_qExp_U1
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    (σ : letI : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra; E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
    ∃ u_σ : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ,
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra
      let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
      letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
      letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
      let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c u_σ).asIso.hom.left
      (mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective).comp (qExp_U1 M c) =
        (qExp_U1 M c).comp (dominantFunctionFieldMap α).hom := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra
  obtain ⟨c_σ, hc_congr, hc_unit, hc_q⟩ := sigma_muTorsThetaQSeries M c σ
  have hprim : IsPrimitiveRoot ((zetaBigEcyc M : E_cyc M) ^ c_σ) (M_big M) := by
    have h1 := (isPrimitiveRoot_zetaBigEcyc M).map_of_injective σ.injective
    have hζ : σ (zetaBigEcyc M : E_cyc M) = (zetaBigEcyc M : E_cyc M) ^ c_σ := by
      simpa using congrArg Units.val hc_unit
    rwa [hζ] at h1
  have hcop_big : Nat.Coprime c_σ (M_big M) :=
    (isPrimitiveRoot_zetaBigEcyc M).pow_iff_coprime (Nat.pos_of_ne_zero (M_big_ne_zero M)) c_σ |>.mp hprim
  have hcop : Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1) :=
    hcop_big.coprime_dvd_right (absNorm_pPart_dvd_M_big M)
  let u_σ := sigmaUnit p 𝔫 c_σ hcop
  refine ⟨u_σ, ?_⟩
  let d := muTorsQExpData M c
  let ch := d.ch
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let α : U_1 M 𝔫 c ⟶ U_1 M 𝔫 c := (act_U1 M c u_σ).asIso.hom.left
  let : Nonempty ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
  let : Nonempty ch.uab.W_Uab := ⟨⟨(M.X c).ηU ch.uab.τ₀ (IsLocalRing.closedPoint ℂ),
    ch.uab.hW_Uab_pt trivial⟩⟩
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  have : IsFractionRing Γ(U_1 M 𝔫 c, ch.W_U1) (U_1 M 𝔫 c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (U_1 M 𝔫 c) ch.W_U1 ch.hW_U1_aff
  refine IsFractionRing.ringHom_ext (A := Γ(U_1 M 𝔫 c, ch.W_U1)) fun s ↦ ?_
  obtain ⟨Q_poly, rfl⟩ := ch.hπ_U1_surj s
  induction Q_poly using MvPolynomial.induction_on with
  | C b =>
    change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.C b)))) =
      d.qExp_U1 (dominantFunctionFieldMap α
        ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.C b))))
    have hres : (U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.C b)) =
        dominantFunctionFieldMap (u1ToUab M 𝔫 c) ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b) := by
      rw [ch.hπ_U1_C b]
      have hg := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (u1ToUab M 𝔫 c) ch.uab.W_Uab) b
      have hres' : (U_1 M 𝔫 c).germToFunctionField (u1ToUab M 𝔫 c ⁻¹ᵁ ch.uab.W_Uab)
            ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b) =
          (U_1 M 𝔫 c).germToFunctionField ch.W_U1
            ((u1ToUab M 𝔫 c).appLE ch.uab.W_Uab ch.W_U1 ch.hW_U1_le_u1ToUab b) :=
        (ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE ch.hW_U1_le_u1ToUab)
          (genericPoint (U_1 M 𝔫 c)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ch.W_U1))
          ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b)).symm
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hg
      exact hres'.symm.trans hg.symm
    rw [hres]
    have hL : d.qExp_U1 (dominantFunctionFieldMap (u1ToUab M 𝔫 c)
          ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b)) =
        (qExpGlobToEcyc M c) (qExp_Uab_glob M c ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b)) :=
      RingHom.congr_fun d.qExp_U1_comp_u1ToUab _
    have hR_dom : dominantFunctionFieldMap α
          (dominantFunctionFieldMap (u1ToUab M 𝔫 c)
            ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b)) =
        dominantFunctionFieldMap (u1ToUab M 𝔫 c)
          ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b) := by
      have hcmp := ConcreteCategory.congr_hom
        (dominantFunctionFieldMap_comp α (u1ToUab M 𝔫 c))
        ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b)
      rw [ConcreteCategory.comp_apply] at hcmp
      have hα_comp : α ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c := act_U1_comp_u1ToUab M c u_σ
      rw [← hcmp, dominantFunctionFieldMap_congr hα_comp]
    rw [hR_dom, hL]
    exact RingHom.congr_fun (mapFracFormalQSeries_comp_kGlob M c σ.toRingEquiv
      (fun x ↦ σ.commutes x)) _
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
  | mul_X p₁ x ih =>
    simp only [map_mul] at ih ⊢
    rw [ih]
    congr 1
    change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        (d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.X x)))) =
      d.qExp_U1 (dominantFunctionFieldMap α
        ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.X x))))
    rw [d.qExp_U1_g_tors x.1 x.2, map_div₀, mapFracFormalQSeries_algebraMap,
      mapFracFormalQSeries_algebraMap, hc_q x.1 x.2, hc_q x.1 (ch.s₀ x.1),
      (qExp_U1_act_U1_g_tors M c u_σ x.1 x.2).2, muTorsAct_crtRep_sigmaUnit M c c_σ hc_congr hcop x.1]

end MuTorsQExpEquiv
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
