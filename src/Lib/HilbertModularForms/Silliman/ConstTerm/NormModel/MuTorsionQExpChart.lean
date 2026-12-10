module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionUabChart
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Affine Coordinate Chart for `U_1(c)` Over `W_Uab` (`MuTorsionQExpChart`)

Builds an explicit affine open chart `W_U1 ⊆ U_1 M 𝔫 c` over `uab.W_Uab ⊆ (M.X c).U_ab`,
equipped with a surjective polynomial presentation
`π_U1 : MvPolynomial (MuTorsIdx P 𝔫 c × RMLevelIndex ...) Γ((M.X c).U_ab.toScheme, uab.W_Uab) →+* Γ(U_1 M 𝔫 c, W_U1)`
that evaluates explicitly on complex points `((muTorsClosure M 𝔫 c).point τ).left` via `rmLevelThetaCoord`.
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

section MuTorsQExpChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma point_comp_u1ToUab (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    ((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToUab M 𝔫 c = (M.X c).ηU τ := by
  rw [← Over.comp_left]; change ((muTorsClosure M 𝔫 c).point τ ≫ (muTorsClosure M 𝔫 c).proj (.inl ())).left = _
  rw [ReducedClosure.point_comp_proj]; rfl

lemma point_comp_u1ToTorsion (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    ((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToTorsion M 𝔫 c t =
      (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ).left := by
  rw [← Over.comp_left]; change ((muTorsClosure M 𝔫 c).point τ ≫ (muTorsClosure M 𝔫 c).proj (.inr t)).left = _
  rw [ReducedClosure.point_comp_proj]; rfl

/-- Bundled affine coordinate chart on `U_1 M 𝔫 c` over `uab.W_Uab ⊆ (M.X c).U_ab`,
compatible with `rmLevelThetaCoord` evaluations on `ℍ^F`. -/
structure MuTorsQExpChartData (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) where
  uab : MuTorsUabChartData M c
  s₀ : MuTorsIdx P 𝔫 c → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)
  hs₀_ne : ∀ t, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) uab.τ₀ (s₀ t)
    (rmPeriodMap uab.τ₀ ![0, muTorsRep t]) ≠ 0
  W_U1 : (U_1 M 𝔫 c).Opens
  hW_U1_aff : IsAffineOpen W_U1
  hW_U1_pt : LandsIn ((muTorsClosure M 𝔫 c).point uab.τ₀).left W_U1
  hW_U1_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (uab.τ₀ w : ℂ)),
    LandsIn ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_U1
  hW_U1_le_u1ToUab : W_U1 ≤ u1ToUab M 𝔫 c ⁻¹ᵁ uab.W_Uab
  π_U1 : MvPolynomial (MuTorsIdx P 𝔫 c × RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
      Γ((M.X c).U_ab.toScheme, uab.W_Uab) →+* Γ(U_1 M 𝔫 c, W_U1)
  hπ_U1_surj : Function.Surjective π_U1
  hπ_U1_C : ∀ b, π_U1 (MvPolynomial.C b) = (u1ToUab M 𝔫 c).appLE uab.W_Uab W_U1 hW_U1_le_u1ToUab b
  hπ_U1_eval : ∀ (τ : HilbertHalfSpace F) (hlands : LandsIn ((muTorsClosure M 𝔫 c).point τ).left W_U1),
    LandsIn ((M.X c).ηU τ) uab.W_Uab ∧
    (∀ t, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ t) (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0) ∧
    ∀ Q_poly, ofSection (π_U1 Q_poly) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
      MvPolynomial.eval₂ (evalAtComplexPoint ((M.X c).ηU τ) (by
        rw [← point_comp_u1ToUab M c τ]; exact landsIn_preimage.1 (hlands.mono hW_U1_le_u1ToUab)))
        (fun k ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ k.1) (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹)
        Q_poly

private def liftFromSpec {U : Scheme.{0}} {W : U.Opens} (hW : IsAffineOpen W)
    {Z : Scheme.{0}} (f : Z ⟶ U) (hf : LandsIn f W) : Z ⟶ Spec Γ(U, W) :=
  IsOpenImmersion.lift hW.fromSpec f (by
    rintro _ ⟨z, rfl⟩
    rw [← Scheme.Hom.coe_opensRange, hW.opensRange_fromSpec]; exact hf trivial)

private lemma liftFromSpec_fac {U : Scheme.{0}} {W : U.Opens} (hW : IsAffineOpen W)
    {Z : Scheme.{0}} (f : Z ⟶ U) (hf : LandsIn f W) : liftFromSpec hW f hf ≫ hW.fromSpec = f :=
  IsOpenImmersion.lift_fac _ _ _

private lemma mem_finsetInf_opens_chart {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) : x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with | empty => simp | @insert a s _ ih => simp [ih]

private lemma ofSection_pull_AW {X₁ X₂ A_W : Scheme.{0}} {A : CommRingCat}
    (p_AW : A_W ⟶ X₂) [IsOpenImmersion p_AW] (ι_T : X₁ ⟶ X₂)
    {U_AW : A_W.Opens} {U_tors : X₁.Opens} {W_U1 : Scheme.{0}}
    {f : W_U1 ⟶ X₁} {q1 : Spec A ⟶ W_U1} {q_AW : Spec A ⟶ A_W}
    (hq_eq : q1 ≫ f ≫ ι_T = q_AW ≫ p_AW) {W1 : W_U1.Opens}
    (hle : W1 ≤ f ⁻¹ᵁ U_tors) (hle_T : U_tors ≤ ι_T ⁻¹ᵁ (p_AW ''ᵁ U_AW))
    (hq1 : LandsIn q1 W1) (hq_AW : LandsIn q_AW U_AW) (s : Γ(A_W, U_AW)) :
    ofSection ((f.appLE U_tors W1 hle)
      ((ι_T.appLE (p_AW ''ᵁ U_AW) U_tors hle_T) ((p_AW.appIso U_AW).inv s))) A q1 =
      ofSection s A q_AW := by
  rw [ofSection_appLE _ hle _ hq1, ofSection_appLE _ hle_T _ (landsIn_preimage.1 (hq1.mono hle)),
    Category.assoc q1 f ι_T, show q1 ≫ f ≫ ι_T = q_AW ≫ p_AW from hq_eq,
    ← ofSection_appLE p_AW (p_AW.preimage_image_eq U_AW).ge _ hq_AW]
  have h_inv_hom := (p_AW.appIso U_AW).inv_hom_id_apply s
  rw [Scheme.Hom.appIso_hom'] at h_inv_hom; exact congrArg (ofSection · A q_AW) h_inv_hom

private lemma appLE_congr_hom {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (V : Y.Opens)
    (U : X.Opens) (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) : f.appLE V U hf = g.appLE V U hg := by
  subst h; rfl

/-- Existence of `MuTorsQExpChartData M c`. -/
theorem exists_muTorsQExpChartData
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    Nonempty (MuTorsQExpChartData M c) := by
  classical
  obtain ⟨uab⟩ := exists_muTorsUabChartData M c
  let X := M.X c
  let τ₀ := uab.τ₀; let W_Uab := uab.W_Uab
  let s₀ := fun t ↦ (exists_s0_coord_ne_zero M c τ₀ t).choose
  have hs₀_ne (t : MuTorsIdx P 𝔫 c) := (exists_s0_coord_ne_zero M c τ₀ t).choose_spec
  let R₀ := Γ(X.U_ab.toScheme, W_Uab)
  let A_W : Scheme.{0} := pullback X.A_U.hom uab.hW_Uab_aff.fromSpec
  let p_AW : A_W ⟶ X.A_U.left := pullback.fst X.A_U.hom uab.hW_Uab_aff.fromSpec
  let s_AW : A_W ⟶ Spec R₀ := pullback.snd X.A_U.hom uab.hW_Uab_aff.fromSpec
  have hp_AW_pb : IsPullback p_AW s_AW X.A_U.hom uab.hW_Uab_aff.fromSpec :=
    IsPullback.of_hasPullback X.A_U.hom uab.hW_Uab_aff.fromSpec
  have : IsOpenImmersion p_AW := MorphismProperty.of_isPullback hp_AW_pb.flip inferInstance
  let N_W : LineBundle A_W (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) := X.N_U.pull p_AW
  have hAW_emb : N_W.IsProjEmbedding s_AW := X.embeds.of_isPullback hp_AW_pb
  let ch_t (t : MuTorsIdx P 𝔫 c) := hAW_emb.exists_affine_chart (s₀ t)
  let U_AW (t : MuTorsIdx P 𝔫 c) : A_W.Opens := N_W.opens (s₀ t)
  have hU_AW_aff (t) : IsAffineOpen (U_AW t) := (ch_t t).choose
  let π_t (t) := (ch_t t).choose_spec.choose
  have hπ_t_surj (t) : Function.Surjective (π_t t) := (ch_t t).choose_spec.choose_spec.1
  have hπ_t_eval (t) {A : CommRingCat} {u : Spec A ⟶ A_W} (hu : LandsIn u (U_AW t)) (Q) :
      ofSection (π_t t Q) A u = MvPolynomial.eval₂Hom (Spec.preimage (u ≫ s_AW)).hom
        (fun j ↦ N_W.transition (s₀ t) j A u) Q := (ch_t t).choose_spec.choose_spec.2.2 hu Q
  let U_A (t : MuTorsIdx P 𝔫 c) : X.A_U.left.Opens := p_AW ''ᵁ U_AW t
  have hU_A_aff (t) : IsAffineOpen (U_A t) := (hU_AW_aff t).image_of_isOpenImmersion p_AW
  let ι_T := (rmMTorsionι X (torsNorm_ne_zero 𝔫)).left
  have : IsClosedImmersion ι_T := isClosedImmersion_rmMTorsionι X (torsNorm_ne_zero 𝔫)
  let U_tors (t : MuTorsIdx P 𝔫 c) := ι_T ⁻¹ᵁ U_A t
  have hU_tors_aff (t) : IsAffineOpen (U_tors t) := (hU_A_aff t).preimage ι_T
  let U_fac : ∀ k : MuTorsTargetIdx P 𝔫 c, (muTorsTarget M 𝔫 c k).left.Opens
    | .inl () => W_Uab
    | .inr t => U_tors t
  have hU_fac_aff : ∀ k, IsAffineOpen (U_fac k)
    | .inl () => uab.hW_Uab_aff
    | .inr t => hU_tors_aff t
  let : Fintype (MuTorsTargetIdx P 𝔫 c) := Fintype.ofFinite _
  let V_pi : (∏ᶜ muTorsTarget M 𝔫 c).left.Opens :=
    Finset.univ.inf fun k ↦ (Pi.π (muTorsTarget M 𝔫 c) k).left ⁻¹ᵁ U_fac k
  obtain ⟨hV_pi_aff, hV_pi_adj⟩ :=
    isAffineOpen_pi_inf_opens (muTorsTarget M 𝔫 c) U_fac hU_fac_aff
  let incl := (muTorsClosure M 𝔫 c).incl.left
  let W_U1 : (U_1 M 𝔫 c).Opens := incl ⁻¹ᵁ V_pi
  have hW_U1_aff : IsAffineOpen W_U1 := hV_pi_aff.preimage incl
  have hW_U1_le_u1ToUab : W_U1 ≤ u1ToUab M 𝔫 c ⁻¹ᵁ W_Uab := fun x hx ↦
    (mem_finsetInf_opens_chart Finset.univ _ (incl x)).mp hx (.inl ()) (Finset.mem_univ _)
  have hW_U1_le_tors (t : MuTorsIdx P 𝔫 c) : W_U1 ≤ u1ToTorsion M 𝔫 c t ⁻¹ᵁ U_tors t := fun x hx ↦
    (mem_finsetInf_opens_chart Finset.univ _ (incl x)).mp hx (.inr t) (Finset.mem_univ _)
  have h_str (t : MuTorsIdx P 𝔫 c) :
      u1ToTorsion M 𝔫 c t ≫ ι_T ≫ X.A_U.hom = u1ToUab M 𝔫 c := by
    rw [Over.w (rmMTorsionι X (torsNorm_ne_zero 𝔫))]; exact u1ToTorsion_comp_structureMap M c t
  have lift_AW {A : CommRingCat} (t : MuTorsIdx P 𝔫 c) (q : Spec A ⟶ U_1 M 𝔫 c)
      (hq : LandsIn q W_U1) :
      ∃ q_AW : Spec A ⟶ A_W,
        q_AW ≫ p_AW = q ≫ u1ToTorsion M 𝔫 c t ≫ ι_T ∧
        q_AW ≫ s_AW = liftFromSpec uab.hW_Uab_aff (q ≫ u1ToUab M 𝔫 c)
          (landsIn_preimage.1 (hq.mono hW_U1_le_u1ToUab)) ∧
        LandsIn q_AW (U_AW t) := by
    let φ := liftFromSpec uab.hW_Uab_aff (q ≫ u1ToUab M 𝔫 c)
      (landsIn_preimage.1 (hq.mono hW_U1_le_u1ToUab))
    let q_AW : Spec A ⟶ A_W := pullback.lift (q ≫ u1ToTorsion M 𝔫 c t ≫ ι_T) φ (by
      rw [liftFromSpec_fac, Category.assoc, Category.assoc, h_str t])
    refine ⟨q_AW, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
    intro z _
    rw [← p_AW.preimage_image_eq (U_AW t)]
    change p_AW (q_AW z) ∈ p_AW ''ᵁ U_AW t
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, ← Category.assoc]
    exact landsIn_preimage.1 (landsIn_preimage.1 (hq.mono (hW_U1_le_tors t))) trivial
  have hq_A (τ : HilbertHalfSpace F) (t : MuTorsIdx P 𝔫 c) :
      ((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToTorsion M 𝔫 c t ≫ ι_T =
        ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t])).left ≫ (X.toFamily (X.ηU τ)).left := by
    rw [← Category.assoc, point_comp_u1ToTorsion, rmTorsionComplexPt_comp_ι,
      expMap_torsIdxRep_muTorsToTorsIdx]
  have hpt_lands (τ : HilbertHalfSpace F) (hτ_uab : LandsIn (X.ηU τ) W_Uab)
      (hτ_s : ∀ t, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ t)
        (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0) :
      LandsIn ((muTorsClosure M 𝔫 c).point τ).left W_U1 := by
    refine landsIn_preimage.2 fun x _ ↦ (mem_finsetInf_opens_chart Finset.univ _ _).2 ?_
    rintro (_ | t) _
    · change (((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToUab M 𝔫 c) x ∈ W_Uab
      rw [point_comp_u1ToUab]; exact hτ_uab trivial
    · change (((muTorsClosure M 𝔫 c).point τ).left ≫ u1ToTorsion M 𝔫 c t ≫ ι_T) x ∈ U_A t
      rw [hq_A τ t]
      let q_A := ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t])).left ≫ (X.toFamily (X.ηU τ)).left
      let q_W : Spec (.of ℂ) ⟶ A_W := pullback.lift q_A (liftFromSpec uab.hW_Uab_aff (X.ηU τ) hτ_uab) (by
        rw [liftFromSpec_fac]
        change (_ ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left) ≫ X.A_U.hom = _
        erw [Category.assoc, Over.w ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U),
          Over.map_obj_hom, ← Category.assoc, Over.w ((X.u τ).expMap _), Category.id_comp])
      have hq_W_fst : q_W ≫ p_AW = q_A := pullback.lift_fst _ _ _
      have hq_W_lands : LandsIn q_W (U_AW t) := by
        have h_eq : LandsIn q_A (X.N_U.opens (s₀ t)) ↔
            LandsIn (atGeneric (X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]))
              ((X.N_U.pull ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left).opens (s₀ t)) := by
          rw [LineBundle.pull_opens, landsIn_preimage]; rfl
        rw [show U_AW t = p_AW ⁻¹ᵁ X.N_U.opens (s₀ t) from rfl, landsIn_preimage, hq_W_fst, h_eq]
        exact (((X.u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t])).landsIn_iff_isUnit
          (s₀ t)).2 (hτ_s t).isUnit
      change q_A x ∈ p_AW ''ᵁ U_AW t
      rw [← hq_W_fst, Scheme.Hom.comp_apply]
      exact Set.mem_image_of_mem _ (hq_W_lands trivial)
  have hW_U1_pt : LandsIn ((muTorsClosure M 𝔫 c).point τ₀).left W_U1 := hpt_lands τ₀ uab.hW_Uab_pt hs₀_ne
  have hW_U1_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      LandsIn ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_U1 := by
    have hτ₀_c : (fun w ↦ (τ₀ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
    have hτ₀_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
    have h_ev_t : ∀ t : MuTorsIdx P 𝔫 c, ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ' (s₀ t) (rmPeriodMap τ' ![0, muTorsRep t]) ≠ 0 := fun t ↦ by
      have hne0 : muTorsScaleFactor (M.e c) (M.r c) (muTorsRep t) (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) *
          rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) (s₀ t)
            (rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ![0, muTorsRep t]) ≠ 0 := by
        rw [hτ₀_eq]; exact mul_ne_zero (muTorsScaleFactor_ne_zero _ _ _ _) (hs₀_ne t)
      filter_upwards [(muTorsScaleFactor_mul_analyticAt_tau (P.t c) (M.he c) (M.r c) (muTorsRep t)
        (s₀ t) hτ₀_c).continuousAt.eventually_ne hne0] with z hz
      exact fun h0 ↦ hz (by dsimp only; rw [h0, mul_zero])
    filter_upwards [uab.hW_Uab_nhd, Filter.eventually_all.2 h_ev_t] with z hz_uab hz_t
    exact hpt_lands _ hz_uab hz_t
  let g_tors (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) : Γ(U_1 M 𝔫 c, W_U1) :=
    ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
      ((ι_T.app (U_A t)) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.X j))))
  let π_U1 : MvPolynomial (MuTorsIdx P 𝔫 c × RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) R₀ →+*
      Γ(U_1 M 𝔫 c, W_U1) :=
    MvPolynomial.eval₂Hom ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab).hom (fun k ↦ g_tors k.1 k.2)
  have hπ_U1_C (b : R₀) : π_U1 (MvPolynomial.C b) = (u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab b :=
    MvPolynomial.eval₂Hom_C _ _ b
  have hpull_C_eq (t : MuTorsIdx P 𝔫 c) (b : R₀) :
      ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
        ((ι_T.app (U_A t)) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.C b)))) = π_U1 (MvPolynomial.C b) := by
    rw [hπ_U1_C]
    let q1 : Spec Γ(U_1 M 𝔫 c, W_U1) ⟶ U_1 M 𝔫 c := hW_U1_aff.fromSpec
    have hq1_lands : LandsIn q1 W_U1 := by simpa using landsIn_fromSpec hW_U1_aff (𝟙 _)
    obtain ⟨q_AW, hq_fst, hq_snd, hq_lands⟩ := lift_AW t q1 hq1_lands
    suffices h : ofSection (((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
        ((ι_T.app (U_A t)) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.C b))))) Γ(U_1 M 𝔫 c, W_U1) q1 =
        ofSection ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab b) Γ(U_1 M 𝔫 c, W_U1) q1 by
      rw [← Category.id_comp q1, ← Spec.map_id] at h
      simpa only [q1, ofSection_map_fromSpec, CommRingCat.hom_id, RingHom.id_apply] using h
    rw [show ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
        ((ι_T.app (U_A t)) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.C b)))) =
      ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
        ((ι_T.appLE (p_AW ''ᵁ U_AW t) (U_tors t) le_rfl) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.C b)))) from
      by rw [Scheme.Hom.app_eq_appLE ι_T]]
    rw [ofSection_pull_AW p_AW ι_T hq_fst.symm (hW_U1_le_tors t) le_rfl hq1_lands hq_lands,
      hπ_t_eval t hq_lands (MvPolynomial.C b), MvPolynomial.eval₂Hom_C,
      ofSection_appLE (u1ToUab M 𝔫 c) hW_U1_le_u1ToUab b hq1_lands, hq_snd,
      ← Spec.map_preimage (liftFromSpec uab.hW_Uab_aff _ _), Spec.preimage_map]
    conv_rhs =>
      rw [← liftFromSpec_fac uab.hW_Uab_aff (q1 ≫ u1ToUab M 𝔫 c)
        (landsIn_preimage.1 (hq1_lands.mono hW_U1_le_u1ToUab)), ← Spec.map_preimage (liftFromSpec _ _ _)]
    exact (ofSection_map_fromSpec uab.hW_Uab_aff b (Spec.preimage _)).symm
  have hπ_U1_surj : Function.Surjective π_U1 := by
    intro x
    obtain ⟨x', rfl⟩ := (incl.app_surjective V_pi hV_pi_aff) x
    let : Algebra M.OGlob Γ((∏ᶜ muTorsTarget M 𝔫 c).left, V_pi) :=
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (∏ᶜ muTorsTarget M 𝔫 c).hom.appLE ⊤ V_pi
        (fun _ _ ↦ trivial)).hom.toAlgebra
    have hx'_mem : x' ∈ (⊤ : Subalgebra M.OGlob Γ((∏ᶜ muTorsTarget M 𝔫 c).left, V_pi)) := trivial
    rw [← hV_pi_adj] at hx'_mem
    induction hx'_mem using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨_, ⟨k, rfl⟩, a, rfl⟩ := hy
      have hsub : V_pi ≤ (Pi.π (muTorsTarget M 𝔫 c) k).left ⁻¹ᵁ U_fac k :=
        Finset.inf_le (f := fun j ↦ (Pi.π (muTorsTarget M 𝔫 c) j).left ⁻¹ᵁ U_fac j) (Finset.mem_univ k)
      have hpull_pi : incl.app V_pi (((Pi.π (muTorsTarget M 𝔫 c) k).left.appLE (U_fac k) V_pi hsub) a) =
          (((muTorsClosure M 𝔫 c).proj k).left.appLE (U_fac k) W_U1 (fun z hz ↦ hsub hz)) a := by
        rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE incl (Pi.π (muTorsTarget M 𝔫 c) k).left
            (U_fac k) V_pi W_U1 hsub le_rfl]
        exact congrArg (· a) (appLE_congr_hom rfl (U_fac k) W_U1 _ _)
      rcases k with ⟨⟨⟩⟩ | t
      · exact ⟨MvPolynomial.C a, by rw [hπ_U1_C]; exact hpull_pi.symm⟩
      · obtain ⟨a_A, ha_A⟩ := (ι_T.app_surjective (U_A t) (hU_A_aff t)) a
        let a_AW : Γ(A_W, U_AW t) := (p_AW.appIso (U_AW t)).hom a_A
        obtain ⟨P_t, hP_t⟩ := hπ_t_surj t a_AW
        refine ⟨MvPolynomial.rename (Prod.mk t) P_t, ?_⟩
        have h_rename : π_U1 (MvPolynomial.rename (Prod.mk t) P_t) =
            MvPolynomial.eval₂Hom ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab).hom
              (fun j ↦ g_tors t j) P_t := by
          dsimp only [π_U1]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]; rfl
        have h_lhs : (((muTorsClosure M 𝔫 c).proj (.inr t)).left.appLE (U_tors t) W_U1
            (fun z hz ↦ hsub hz)) a =
            MvPolynomial.eval₂Hom ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab).hom
              (fun j ↦ g_tors t j) P_t := by
          let pull_t : Γ(A_W, U_AW t) →+* Γ(U_1 M 𝔫 c, W_U1) :=
            ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t)).hom.comp
              ((ι_T.app (U_A t)).hom.comp (p_AW.appIso (U_AW t)).inv.hom)
          have ha_eq : (((muTorsClosure M 𝔫 c).proj (.inr t)).left.appLE (U_tors t) W_U1
              (fun z hz ↦ hsub hz)) a = pull_t (π_t t P_t) := by
            rw [hP_t]; dsimp only [pull_t, a_AW, RingHom.comp_apply]
            erw [(p_AW.appIso (U_AW t)).hom_inv_id_apply a_A]; rw [ha_A]
          rw [ha_eq]
          change (pull_t.comp (π_t t)) P_t = _
          congr 1
          refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun j ↦ ?_)
          · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, ← hπ_U1_C]; exact hpull_C_eq t b
          · simp [pull_t, g_tors]
        rw [hpull_pi, h_lhs, h_rename]
    | algebraMap o =>
      let b₀ : R₀ := ((X.U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_Uab (fun _ _ ↦ trivial))
        ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)
      refine ⟨MvPolynomial.C b₀, ?_⟩
      rw [hπ_U1_C]
      have hL : ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab) b₀ =
          ((u1ToUab M 𝔫 c ≫ X.U_ab.ι ≫ (M.C c).scheme.hom).appLE ⊤ W_U1 (fun _ _ ↦ trivial))
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o) := by
        dsimp only [b₀]
        rw [← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE (u1ToUab M 𝔫 c) (X.U_ab.ι ≫ (M.C c).scheme.hom) ⊤ W_Uab W_U1
            (fun _ _ ↦ trivial) hW_U1_le_u1ToUab]
      have hR : incl.app V_pi ((∏ᶜ muTorsTarget M 𝔫 c).hom.appLE ⊤ V_pi (fun _ _ ↦ trivial)
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)) =
          ((incl ≫ (∏ᶜ muTorsTarget M 𝔫 c).hom).appLE ⊤ W_U1 (fun _ _ ↦ trivial))
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o) := by
        rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE incl (∏ᶜ muTorsTarget M 𝔫 c).hom ⊤ V_pi W_U1
            (fun _ _ ↦ trivial) le_rfl]
      change ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab) b₀ =
        incl.app V_pi ((∏ᶜ muTorsTarget M 𝔫 c).hom.appLE ⊤ V_pi (fun _ _ ↦ trivial)
          ((Scheme.ΓSpecIso (.of M.OGlob)).inv o))
      rw [hL, hR]
      have hw : u1ToUab M 𝔫 c ≫ X.U_ab.ι ≫ (M.C c).scheme.hom =
          incl ≫ (∏ᶜ muTorsTarget M 𝔫 c).hom := by
        rw [(muTorsClosure M 𝔫 c).incl.w, u1ToUab_base]
      exact congrArg (· ((Scheme.ΓSpecIso (.of M.OGlob)).inv o))
        (appLE_congr_hom hw ⊤ W_U1 _ _)
    | add x₁ x₂ _ _ hx₁ hx₂ => obtain ⟨P₁, hP₁⟩ := hx₁; obtain ⟨P₂, hP₂⟩ := hx₂; exact ⟨P₁ + P₂, by rw [map_add, map_add, hP₁, hP₂]⟩
    | mul x₁ x₂ _ _ hx₁ hx₂ => obtain ⟨P₁, hP₁⟩ := hx₁; obtain ⟨P₂, hP₂⟩ := hx₂; exact ⟨P₁ * P₂, by rw [map_mul, map_mul, hP₁, hP₂]⟩
  have hπ_U1_eval (τ : HilbertHalfSpace F) (hlands : LandsIn ((muTorsClosure M 𝔫 c).point τ).left W_U1) :
      LandsIn (X.ηU τ) W_Uab ∧
      (∀ t, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ t) (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0) ∧
      ∀ Q_poly, ofSection (π_U1 Q_poly) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
        MvPolynomial.eval₂ (evalAtComplexPoint (X.ηU τ) (by
          rw [← point_comp_u1ToUab M c τ]; exact landsIn_preimage.1 (hlands.mono hW_U1_le_u1ToUab)))
          (fun k ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
            (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ k.1) (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) Q_poly := by
    have hτ_uab : LandsIn (X.ηU τ) W_Uab := by
      rw [← point_comp_u1ToUab M c τ]; exact landsIn_preimage.1 (hlands.mono hW_U1_le_u1ToUab)
    let lift_pt (t : MuTorsIdx P 𝔫 c) := lift_AW t ((muTorsClosure M 𝔫 c).point τ).left hlands
    have hτ_s (t : MuTorsIdx P 𝔫 c) :
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ t) (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0 := by
      obtain ⟨q_W, hq_fst, _, hq_lands⟩ := lift_pt t
      have hq_N : LandsIn (q_W ≫ p_AW) (X.N_U.opens (s₀ t)) := landsIn_preimage.1 hq_lands
      rw [hq_fst, hq_A τ t] at hq_N
      have h_eq : LandsIn (atGeneric (X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]))
          ((X.N_U.pull ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left).opens (s₀ t)) := by
        rw [LineBundle.pull_opens, landsIn_preimage]; exact hq_N
      exact (((X.u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t])).landsIn_iff_isUnit (s₀ t)).mp h_eq |>.ne_zero
    refine ⟨hτ_uab, hτ_s, fun Q_poly ↦ ?_⟩
    have hgen (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) :
        ofSection (g_tors t j) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
          rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ j (rmPeriodMap τ ![0, muTorsRep t]) *
            (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ t) (rmPeriodMap τ ![0, muTorsRep t]))⁻¹ := by
      obtain ⟨q_W, hq_fst, _, hq_lands⟩ := lift_pt t
      rw [show g_tors t j = ((u1ToTorsion M 𝔫 c t).appLE (U_tors t) W_U1 (hW_U1_le_tors t))
          ((ι_T.appLE (p_AW ''ᵁ U_AW t) (U_tors t) le_rfl) ((p_AW.appIso (U_AW t)).inv (π_t t (MvPolynomial.X j)))) from
        by change _ = ((u1ToTorsion M 𝔫 c t).appLE _ _ _) ((ι_T.appLE _ _ le_rfl) _); rw [← Scheme.Hom.app_eq_appLE]]
      rw [ofSection_pull_AW p_AW ι_T hq_fst.symm (hW_U1_le_tors t) le_rfl hlands hq_lands,
        hπ_t_eval t hq_lands (MvPolynomial.X j), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      have h_hc_A : X.N_U.IsHomogeneousCoords (q_W ≫ p_AW)
          (fun l ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ l (rmPeriodMap τ ![0, muTorsRep t])) := by
        rw [hq_fst, hq_A τ t, ← New.LineBundle.IsHomogeneousCoords.pull_iff]
        exact (X.u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t])
      exact (New.LineBundle.IsHomogeneousCoords.pull_iff.mp h_hc_A).transition_eq_mul_inverse
        (hτ_s t).isUnit j |>.trans (by rw [Ring.inverse_eq_inv'])
    have h_ev_ring : (evalAtComplexPoint ((muTorsClosure M 𝔫 c).point τ).left hlands).comp π_U1 =
        (MvPolynomial.eval₂Hom (evalAtComplexPoint (X.ηU τ) hτ_uab)
          (fun k ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
            (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (s₀ k.1) (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) : _ →+* ℂ) := by
      refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun k ↦ ?_)
      · rw [RingHom.comp_apply, hπ_U1_C, MvPolynomial.eval₂Hom_C]
        change ofSection ((u1ToUab M 𝔫 c).appLE W_Uab W_U1 hW_U1_le_u1ToUab b) (.of ℂ) _ = ofSection b (.of ℂ) (X.ηU τ)
        rw [ofSection_appLE _ hW_U1_le_u1ToUab b hlands, point_comp_u1ToUab]
      · dsimp only [π_U1]
        rw [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        exact hgen k.1 k.2
    exact RingHom.congr_fun h_ev_ring Q_poly
  exact ⟨⟨uab, s₀, hs₀_ne, W_U1, hW_U1_aff, hW_U1_pt, hW_U1_nhd, hW_U1_le_u1ToUab,
    π_U1, hπ_U1_surj, hπ_U1_C, hπ_U1_eval⟩⟩
end MuTorsQExpChart
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
