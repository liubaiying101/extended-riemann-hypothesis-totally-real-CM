module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverCurve

/-!
# Blocker B (Part 6a): Pulled-Back `CarayolThetaFamily` on Level Covers

Equips every level cover `M_{K_Y} → Spec R'` (`CarayolLevelCoverDatum`) with a complete
`CarayolThetaFamily` over `Lev_Y := I × (Fin s → 𝓞 E_d)`, proving `eq_of_level_coords_eq` via
`pkg.X.eq_of_level_coords_eq` + `pkg.X.embeds.ext` + `L.h_sep_base_extra`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Pulled-back `CarayolThetaFamily` on a Blocker B level cover `L : CarayolLevelCoverDatum`
with expanded level module `I × (Fin s → 𝓞 E_d)`. -/
def CarayolLevelCoverDatum.toThetaFamily {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) :
    letI := pkg.hfinJ
    letI := pkg.hModI
    CarayolThetaFamily (F := F) 𝒪 d
      (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) pkg.Lg
      (carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) pkg.r pkg.i_cut ×
        (Fin s → 𝓞 (cmCompositum F d)))
      ((AddMonoidHom.inl _ _).comp
        (carayolDualToLevel 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) pkg.r pkg.i_cut))
      L.G_Y.base.left (L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)) := by
  letI := pkg.hfinJ
  letI := pkg.hModI
  let E := cmCompositum F d
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let J := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁
  let I := carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut
  let R' := carayolLevelLocRing D d S_bad pkg.r (Nat.card J) α_lev hw_lev
  let quatAct_Y (q : 𝒪.carrier) : L.G_Y.univAb ⟶ L.G_Y.univAb :=
    L.h_gbc.pointEquiv.symm (L.toBaseAb ≫ pkg.X.quatAct q)
  have hq_comp (q : 𝒪.carrier) : (Over.map L.π_base).map (quatAct_Y q) ≫ L.toBaseAb =
      L.toBaseAb ≫ pkg.X.quatAct q :=
    L.h_gbc.pointEquiv.apply_symm_apply _
  have hq_lin (q : 𝒪.carrier) : New.IsLinear (R := 𝓞 E) (quatAct_Y q) := by
    have _ := pkg.X.quatAct_linear q
    refine { toIsAddMonHom := ?_, smul_id_comp := fun c ↦ ?_ }
    · apply New.isAdditive_of_universal
      apply L.h_gbc.pointEquiv.injective
      simp only [map_add]
      change (Over.map L.π_base).map _ ≫ L.toBaseAb = _
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hq_comp q, ← Category.assoc,
        show (Over.map L.π_base).map (CartesianMonoidalCategory.fst _ _ + CartesianMonoidalCategory.snd _ _) ≫
            L.toBaseAb =
          (Over.map L.π_base).map (CartesianMonoidalCategory.fst _ _) ≫ L.toBaseAb +
          (Over.map L.π_base).map (CartesianMonoidalCategory.snd _ _) ≫ L.toBaseAb from
          L.h_gbc.pointEquiv.map_add _ _,
        AddMonObj.add_comp, Category.assoc, Category.assoc, ← hq_comp q, ← Category.assoc, ← Category.assoc]
      simp [New.IsGroupBaseChange.pointEquiv]
    · apply L.h_gbc.pointEquiv.injective
      rw [map_smul, New.IsGroupBaseChange.pointEquiv_apply, New.IsGroupBaseChange.pointEquiv_apply,
        CategoryTheory.Functor.map_comp, Category.assoc, hq_comp q, ← Category.assoc]
      have hsm : (Over.map L.π_base).map (c • 𝟙 L.G_Y.univAb) ≫ L.toBaseAb =
          L.toBaseAb ≫ (c • 𝟙 pkg.X.total) := Over.OverMorphism.ext (L.h_gbc.smul_id_comp c)
      rw [hsm, Category.assoc, (pkg.X.quatAct_linear q).smul_id_comp c, New.ModuleObj.comp_smul,
        ← hq_comp q]
  let levPts_Y : (I × (Fin s → 𝓞 E)) →ₗ[𝓞 E] (𝟙_ (Over L.G_Y.base.left) ⟶ L.G_Y.univAb) :=
    { toFun := fun v ↦
        L.h_gbc.pullSection (pkg.X.levelPoints v.1) + ∑ j : Fin s, v.2 j • L.σ_extra j
      map_add' := fun v₁ v₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul, smul_eq_mul] }
  refine
    { total := L.G_Y.univAb
      isAbelianScheme := L.G_Y.isAbelian
      moduleObj := L.G_Y.intAction
      quatAct := quatAct_Y
      quatAct_linear := hq_lin
      quatAct_add := fun q₁ q₂ ↦ L.h_gbc.pointEquiv.injective (by
        rw [map_add, L.h_gbc.pointEquiv.apply_symm_apply, L.h_gbc.pointEquiv.apply_symm_apply,
          L.h_gbc.pointEquiv.apply_symm_apply, pkg.X.quatAct_add, AddMonObj.comp_add])
      quatAct_mul := fun q₁ q₂ ↦ L.h_gbc.pointEquiv.injective (by
        rw [L.h_gbc.pointEquiv.apply_symm_apply, pkg.X.quatAct_mul]
        change L.toBaseAb ≫ pkg.X.quatAct q₂ ≫ pkg.X.quatAct q₁ =
          (Over.map L.π_base).map (quatAct_Y q₂ ≫ quatAct_Y q₁) ≫ L.toBaseAb
        rw [CategoryTheory.Functor.map_comp, Category.assoc, hq_comp q₁,
          ← Category.assoc ((Over.map L.π_base).map (quatAct_Y q₂)), hq_comp q₂, Category.assoc])
      quatAct_one := L.h_gbc.pointEquiv.injective (by
        rw [L.h_gbc.pointEquiv.apply_symm_apply, pkg.X.quatAct_one, Category.comp_id]
        change L.toBaseAb = (Over.map L.π_base).map (𝟙 _) ≫ L.toBaseAb
        rw [CategoryTheory.Functor.map_id, Category.id_comp])
      quatAct_int := fun c ↦ L.h_gbc.pointEquiv.injective (by
        rw [L.h_gbc.pointEquiv.apply_symm_apply, pkg.X.quatAct_int]
        exact (Over.OverMorphism.ext (L.h_gbc.smul_id_comp _)).symm)
      lineBundle := pkg.X.lineBundle.pull L.toBaseAb.left
      embeds := pkg.X.embeds.of_isPullback L.h_gbc.isPullback
      levelPoints := levPts_Y
      odd_card_H := pkg.X.odd_card_H
      theta_law := fun {B} _ _ t {T} _ _ q hq ↦ by
        let q_comp : (Over.map (t ≫ L.π_base)).obj T ⟶ pkg.X.total :=
          Over.homMk (q.left ≫ L.toBaseAb.left) (by
            change (q.left ≫ L.toBaseAb.left) ≫ pkg.X.total.hom = (T.hom ≫ t) ≫ L.π_base
            rw [Category.assoc, L.toBaseAb.w]
            change q.left ≫ L.G_Y.univAb.hom ≫ L.π_base = (T.hom ≫ t) ≫ L.π_base
            rw [← Category.assoc, q.w]; rfl)
        have hcomp : New.IsGroupBaseChange (t ≫ L.π_base) q_comp := by
          refine ⟨hq.isPullback.paste_horiz L.h_gbc.isPullback, fun {U} ↦ ?_⟩
          let e := (hq.pointEquiv (T := U)).trans (L.h_gbc.pointEquiv (T := (Over.map t).obj U))
          have he (u : U ⟶ T) : (Over.map (t ≫ L.π_base)).map u ≫ q_comp = e u :=
            Over.OverMorphism.ext (by simp [q_comp, e, New.IsGroupBaseChange.pointEquiv_apply, Category.assoc])
          exact ⟨fun u v ↦ (he (u + v)).trans ((map_add e u v).trans (congrArg₂ (· + ·) (he u).symm (he v).symm)),
            fun c u ↦ (he (c • u)).trans ((map_smul e c u).trans (congrArg (c • ·) (he u).symm))⟩
        obtain ⟨c, hc⟩ := pkg.X.theta_law (t ≫ L.π_base) hcomp
        refine ⟨c, ?_⟩
        have hsec : ((hq.pullSection ∘ₗ levPts_Y).toAddMonoidHom.comp
            ((AddMonoidHom.inl I (Fin s → 𝓞 E)).comp
              (carayolDualToLevel 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut))) =
            (hcomp.pullSection ∘ₗ pkg.X.levelPoints).toAddMonoidHom.comp
              (carayolDualToLevel 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) := by
          refine AddMonoidHom.ext fun h ↦ ?_
          change hq.pullSection (L.h_gbc.pullSection (pkg.X.levelPoints _) +
            ∑ j : Fin s, (0 : 𝓞 E) • L.σ_extra j) = hcomp.pullSection (pkg.X.levelPoints _)
          simp only [zero_smul, Finset.sum_const_zero, add_zero]
          apply hcomp.pointEquiv.injective
          apply Over.OverMorphism.ext
          change (hq.pullSection (L.h_gbc.pullSection _)).left ≫ (q.left ≫ L.toBaseAb.left) =
            (hcomp.pullSection _).left ≫ (q.left ≫ L.toBaseAb.left)
          rw [← Category.assoc, hq.pullSection_comp, Category.assoc, L.h_gbc.pullSection_comp,
            ← Category.assoc]
          exact (hcomp.pullSection_comp _).symm
        rw [hsec]
        convert hc using 1
        exact New.LineBundle.pull_comp _ _ _
      class_laws := by
        refine ⟨fun T u v ↦ by
          simpa [L.h_gbc.atPoint_picClass_pull] using
            pkg.X.class_laws.1 (L.h_gbc.pointEquiv u) (L.h_gbc.pointEquiv v),
          fun T x y ↦ by
            simpa [New.Pic.pairing, L.h_gbc.atPoint_picClass_pull] using
              pkg.X.class_laws.2 (L.h_gbc.pointEquiv x) (L.h_gbc.pointEquiv y)⟩
      relative_dim := L.G_Y.smooth_univAb
      eq_of_level_coords_eq := fun {B} t₁ t₂ h_base h_coord ↦ by
        have h_base_R' : t₁ ≫ L.G_Y.base.hom = t₂ ≫ L.G_Y.base.hom := by
          have _ : IsLocalization (carayolLevelSubmonoid D d S_bad pkg.r (Nat.card J) α_lev) R' :=
            Localization.subalgebra.isLocalization_subalgebra _ _ (carayolLevelSubmonoid_le_nzd hw_lev)
          have h_pre : CommRingCat.ofHom (algebraMap (𝓞 E) R') ≫
                Spec.preimage (t₁ ≫ L.G_Y.base.hom) =
              CommRingCat.ofHom (algebraMap (𝓞 E) R') ≫
                Spec.preimage (t₂ ≫ L.G_Y.base.hom) := by
            apply Spec.map_injective; simpa [Scheme.Spec_map, Category.assoc] using h_base
          have h_hom : Spec.preimage (t₁ ≫ L.G_Y.base.hom) = Spec.preimage (t₂ ≫ L.G_Y.base.hom) :=
            CommRingCat.hom_ext <| IsLocalization.ringHom_ext
              (carayolLevelSubmonoid D d S_bad pkg.r (Nat.card J) α_lev)
              (congrArg CommRingCat.Hom.hom h_pre)
          simpa using congrArg Spec.map h_hom
        have hπ_eq : t₁ ≫ L.π_base = t₂ ≫ L.π_base := by
          apply pkg.X.eq_of_level_coords_eq (t₁ ≫ L.π_base) (t₂ ≫ L.π_base)
          · have hbase_G : (t₁ ≫ L.π_base) ≫ pkg.G.base.hom = (t₂ ≫ L.π_base) ≫ pkg.G.base.hom := by
              rw [Category.assoc, Category.assoc, L.hπ_base_hom, ← Category.assoc, ← Category.assoc,
                h_base_R']
            rw [← Category.assoc (t₁ ≫ L.π_base), ← Category.assoc (t₂ ≫ L.π_base), hbase_G]
          · intro l
            have hl := h_coord (l, 0)
            have hlev_l : (levPts_Y (l, 0)).left ≫ L.toBaseAb.left =
                L.π_base ≫ (pkg.X.levelPoints l).left := by
              have h0 : levPts_Y (l, 0) = L.h_gbc.pullSection (pkg.X.levelPoints l) := by
                simp [levPts_Y]
              rw [h0]
              exact L.h_gbc.pullSection_comp _
            rw [← New.LineBundle.pull_comp, ← New.LineBundle.pull_comp, Category.assoc, Category.assoc,
              hlev_l, ← Category.assoc, ← Category.assoc] at hl
            exact hl
        refine L.h_sep_base_extra t₁ t₂ h_base_R' hπ_eq fun j ↦ ?_
        have hj := h_coord (0, Pi.single j 1)
        have hlev_j : levPts_Y (0, Pi.single j 1) = L.σ_extra j := by
          simp [levPts_Y, Pi.single_apply]
        rw [hlev_j] at hj
        have hpull_eq : pkg.X.lineBundle.pull ((t₁ ≫ (L.σ_extra j).left) ≫ L.toBaseAb.left) =
            pkg.X.lineBundle.pull ((t₂ ≫ (L.σ_extra j).left) ≫ L.toBaseAb.left) := by
          simpa [New.LineBundle.pull_comp, Category.assoc] using hj
        have hover_eq : ((t₁ ≫ (L.σ_extra j).left) ≫ L.toBaseAb.left) ≫ pkg.X.total.hom =
            ((t₂ ≫ (L.σ_extra j).left) ≫ L.toBaseAb.left) ≫ pkg.X.total.hom := by
          have hw (t : Spec B ⟶ L.G_Y.base.left) :
              ((t ≫ (L.σ_extra j).left) ≫ L.toBaseAb.left) ≫ pkg.X.total.hom = t ≫ L.π_base := by
            rw [Category.assoc, L.toBaseAb.w]
            change t ≫ ((L.σ_extra j).left ≫ L.G_Y.univAb.hom) ≫ L.π_base = _
            rw [(L.σ_extra j).w]
            exact congrArg (t ≫ ·) (Category.id_comp L.π_base)
          rw [hw t₁, hw t₂, hπ_eq]
        exact pkg.X.embeds.ext hpull_eq hover_eq }

end Lib.HilbertGalois.Carayol
