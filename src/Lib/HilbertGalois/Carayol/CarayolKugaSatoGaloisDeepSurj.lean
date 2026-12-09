module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSurjExtract
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Surjectivity of `C.point` on `CarayolDeepGraphClosure`

Proves `carayolDeepGraphClosure_point_surjective`: surjectivity of `C.point`
(`pt_surj`) for any `CarayolDeepGraphClosure L hR_alg ν hM γ` with `ℳ`-preserving
positive-integer-scale legs `γ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical Cardinal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DeepSurj

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
local notation "𝒦" => carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  (pkg.r ^ pkg.i_cut) s a
local notation "ℳ" => carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b

/-- **Surjectivity of `C.point`** on `CarayolDeepGraphClosure L hR_alg ν hM γ` for any
`ℳ`-preserving positive-integer-scale leg family `γ`. -/
theorem carayolDeepGraphClosure_point_surjective (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (hγ_stab : ∀ j, ∀ u ∈ ℳ, u * (γ j).val.val ∈ ℳ)
    (hγ_scale : ∀ j, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ j) = (μ : ℚ))
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ) :
    Function.Surjective C.point := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let iso := carayolKugaSatoIso L.G_Y X_Y rfl ν
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  have _ : Countable 𝓡 := Subtype.countable
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  have _ : IsLocallyNoetherian C.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  obtain ⟨ι, hι_fin, pts, hdense⟩ := carayolDeepGraphClosure_exists_finite_dense hF2 L hR_alg ν hM hK_open C
  intro t
  obtain ⟨pt, φ₀, hφ₀, h_countable⟩ := New.Variety.exists_countable_residue_point C.scheme.hom t.left
  obtain ⟨i_d, v, α, h_start, h_closed⟩ := New.exists_valuative_arc_of_isDenseFamily _ hdense pt
  let V := v.valuationSubring; let b := pts i_d
  let f₀ : Spec (CommRingCat.of (ResidueField V)) ⟶ C.scheme.left := New.specMap (residue V) ≫ α
  have h_pt : f₀ (closedPoint _) = pt := (congrArg α (PrimeSpectrum.comap_residue _ _)).trans h_closed
  subst h_pt
  let ρ := (Scheme.descResidueField (Scheme.stalkClosedPointTo f₀)).hom
  have h_centre_ρ : New.specMap (residue V) ≫ α = New.specMap ρ ≫ C.scheme.left.fromSpecResidueField (f₀ (closedPoint _)) :=
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ f₀).symm
  obtain ⟨φ, -, hφ_comp⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum) ρ.injective φ₀.injective
    (Cardinal.lift_le.2 ((Cardinal.mk_le_of_surjective IsLocalRing.residue_surjective).trans
      (Cardinal.mk_subtype_le _) : #(ResidueField V) ≤ #ℂ))
  have h_end : New.specMap (φ.comp (residue V)) ≫ α = t.left := by
    calc New.specMap (φ.comp (residue V)) ≫ α
        = New.specMap φ ≫ New.specMap (residue V) ≫ α := by simp [New.specMap]
      _ = New.specMap φ ≫ New.specMap ρ ≫ C.scheme.left.fromSpecResidueField _ := by rw [h_centre_ρ]
      _ = New.specMap (φ.comp ρ) ≫ C.scheme.left.fromSpecResidueField _ := by simp [New.specMap]
      _ = t.left := by rw [hφ_comp]; exact hφ₀
  have h_gen : New.ValuativeArc.genericPt (O := V) ≫ α = (C.point b).left := by
    rwa [New.ValuativeArc.genericPt_eq]
  have hinv_iso : iso.hom.left ≫ iso.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  -- Base leg (`none`): `fp_0 : Spec V ⟶ X_Y.fibrePower (T_M ⊕ Fin ν)`.
  let proj_none : C.scheme.left ⟶ (X_Y.fibrePower (T_M ⊕ Fin ν)).left := (C.proj none).left
  have h_pt_none : (C.point b).left ≫ proj_none = (L.deepDatumPt hR_alg ν hM b).left :=
    congrArg CommaMorphism.left (C.point_comp_proj b none)
  let fp_0 : Spec (CommRingCat.of V) ⟶ (X_Y.fibrePower (T_M ⊕ Fin ν)).left := α ≫ proj_none
  let y_0 : CarayolThetaObject X_Y (Spec (CommRingCat.of V)) := fp_0 ≫ (X_Y.fibrePower (T_M ⊕ Fin ν)).hom
  let x_0 : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y_0
  let n_b0 := (b.g, carayolCanonZ hindef d (e₀ := e₀) b.g b.z)
  have hy0_gen : New.ValuativeArc.genericPt (O := V) ≫ y_0 = L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0) := by
    dsimp only [y_0, fp_0]
    rw [← Category.assoc, ← Category.assoc, h_gen, h_pt_none]
    exact Over.w (Limits.Pi.lift _)
  have hx0_over : x_0 ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val)) := by
    dsimp only [x_0, y_0, fp_0]
    rw [← Category.assoc, ← Category.assoc, h_end, Category.assoc, Category.assoc]
    exact ((t ≫ C.proj none).w).trans (by simp [hR_alg])
  let st_0 (u : T_M ⊕ Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y_0.groupScheme :=
    (y_0.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of V))))).symm
      (Over.homMk (fp_0 ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left)
        (by rw [Category.assoc, (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).w]; rfl))
  have hst0_gen_fam (u : T_M ⊕ Fin ν) :
      ((carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection (st_0 u)).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).left =
        (L.deepDatumPt hR_alg ν hM b).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left := by
    have hfam : (y_0.pullbackMap hy0_gen).left ≫ y_0.toFamily.left =
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).left :=
      y_0.isGroupBaseChange.isPullback.lift_fst _ _ _
    have hps := (carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection_comp (st_0 u)
    have hpe : (st_0 u).left ≫ y_0.toFamily.left = fp_0 ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left :=
      (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((y_0.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
    rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe]; dsimp only [fp_0]
    rw [← Category.assoc, ← Category.assoc, h_gen, h_pt_none]
  obtain ⟨ψ_y0, ψ_x0, n_x0, hψ0_pull, hψ0_y_gen, hψ0_inj, hn0_eq, hψ0_match⟩ :=
    carayol_exists_simil_model_of_arc_with_torsion hF2 L n_b0 y_0 hy0_gen φ hα_unit hx0_over
  let fs_0 := carayolFrameShift hindef d (e₀ := e₀) n_x0.1
  let z_x0 : UpperHalfPlane := fs_0.1 • n_x0.2
  have hcz_0 : carayolCanonZ hindef d (e₀ := e₀) n_x0.1 z_x0 = n_x0.2 := by simp [carayolCanonZ, z_x0, fs_0]
  have hn0_x_eq : (n_x0.1, carayolCanonZ hindef d (e₀ := e₀) n_x0.1 z_x0) = n_x0 := Prod.ext rfl hcz_0
  -- Closed-point sections on `none`.
  let sx_0 (u : T_M ⊕ Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x_0.groupScheme :=
    (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_0) (x₀ := x_0) rfl).pullSection (st_0 u)
  have hsx0_fam (u : T_M ⊕ Fin ν) : (sx_0 u).left ≫ x_0.toFamily.left =
      (t.left ≫ proj_none) ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left := by
    have hfam : (y_0.pullbackMap (x₀ := x_0) rfl).left ≫ y_0.toFamily.left = x_0.toFamily.left :=
      y_0.isGroupBaseChange.isPullback.lift_fst _ _ _
    have hps := (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_0) (x₀ := x_0) rfl).pullSection_comp (st_0 u)
    have hpe : (st_0 u).left ≫ y_0.toFamily.left = fp_0 ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left :=
      (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((y_0.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
    rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe]; dsimp only [fp_0]
    rw [← Category.assoc, ← Category.assoc, h_end, Category.assoc]
  -- Match `Sum.inl t'` via `New.bijective_restrict_genericPt` + `hψ0_pull` + `hψ0_match`.
  have ht0_eq (t' : T_M) : (sx_0 (Sum.inl t')).left ≫ x_0.toFamily.left =
      (L.e_Y n_x0 (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_x0.1)
        n_x0.2 (carayolDeepTorsionApprox pkg M n_x0.1 t'))).left := by
    have h_inj_gen : Function.Injective (carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection :=
      ((carayolPullbackMapBC (X := X_Y) hy0_gen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
    have hV_eq : st_0 (Sum.inl t') = ψ_y0 (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')) := by
      apply h_inj_gen
      let pe_b0_bc := CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))
      let pe_b0 := pe_b0_bc.pointEquiv (T := 𝟙_ _)
      apply pe_b0.injective; apply Over.OverMorphism.ext; dsimp only [pe_b0]
      refine (congrArg CommaMorphism.left (pe_b0_bc.pointEquiv_apply _)).trans
        (Eq.trans ?_ (congrArg CommaMorphism.left (pe_b0_bc.pointEquiv_apply _)).symm)
      change ((carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection (st_0 (Sum.inl t'))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).left =
        ((carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection
            (ψ_y0 (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).left
      rw [hst0_gen_fam (Sum.inl t')]
      have hspec : carayolDiagEmbE D (cmCompositum F d) (carayolDeepTorsionApprox pkg M b.g t') *
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b.g).x.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t' ∈ ℳ := by
        have hx : (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b.g).x.val = b.g.val.val :=
          carayolAdelicAlg_ext fun w ↦ by
            dsimp only [carayolSignedFrameMulSimil, carayolSignedFrameOne]
            simp only [one_mul]
        rw [hx]; exact carayolDeepTorsionApprox_spec (pkg := pkg) M b.g t'
      rw [hψ0_y_gen _ _ hspec]
      exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t'))
    have hx_eq : sx_0 (Sum.inl t') = ψ_x0 (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')) := by
      let gbc := carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_0) (x₀ := x_0) rfl
      refine Over.OverMorphism.ext (gbc.isPullback.hom_ext ?_ ?_)
      · dsimp only [sx_0]; rw [gbc.pullSection_comp, hV_eq, (hψ0_pull _).symm]
      · exact (sx_0 (Sum.inl t')).w.trans (ψ_x0 _).w.symm
    have hq_eq : (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t') : carayolAdelicAlg D _ ⧸ ℳ) =
        QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (carayolDeepTorsionApprox pkg M n_x0.1 t') * n_x0.1.val.val) :=
      QuotientAddGroup.eq.mpr (by
        have h := carayolDeepTorsionApprox_spec (pkg := pkg) M n_x0.1 t'
        convert h using 1; abel)
    rw [hx_eq, hq_eq]; exact hψ0_match (carayolDeepTorsionApprox pkg M n_x0.1 t')
  -- Pick marked vectors `m₀` from `Sum.inr i` on `none`.
  obtain ⟨m₀_mod, hm₀_mod⟩ := carayolLevelCover_torusModel_complex L n_x0
  have hmarked_ex (i : Fin ν) : ∃ m : carayolTangentSpace F,
      (sx_0 (Sum.inr i)).left ≫ x_0.toFamily.left =
        (L.e_Y n_x0 (carayolCanonTorusIso hindef hindef.1 d n_x0.1 z_x0 m)).left := by
    let p_i : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_x0)) ⟶ X_Y.total :=
      Over.homMk ((sx_0 (Sum.inr i)).left ≫ x_0.toFamily.left) (by
        rw [Category.assoc, x_0.toFamily.w]; dsimp [Over.map]
        rw [← Category.assoc, (sx_0 (Sum.inr i)).w]; exact (Category.id_comp _).trans hn0_eq.symm)
    let pe₀ := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_x0))).pointEquiv (T := 𝟙_ _)
    obtain ⟨u, hu⟩ := m₀_mod.uniformisation.surjective (pe₀.symm p_i)
    refine ⟨(carayolCanonTorusIso hindef hindef.1 d n_x0.1 z_x0).symm u, ?_⟩
    rw [hm₀_mod.1] at hu
    rw [(carayolCanonTorusIso hindef hindef.1 d n_x0.1 z_x0).apply_symm_apply]
    exact (congrArg CommaMorphism.left (pe₀.symm.injective hu)).symm
  choose m₀ hm₀ using hmarked_ex
  -- Now prove `C.point ⟨z_x0, n_x0.1, m₀⟩ = t` componentwise on `Option J`!
  refine ⟨⟨z_x0, n_x0.1, m₀⟩, C.hom_ext fun o ↦ ?_⟩
  rw [C.point_comp_proj]
  cases o with
  | none =>
    apply Over.OverMorphism.ext
    have hbase : L.G_Y.complexPts (L.hκ_Y.symm.mp (n_x0.1, carayolCanonZ hindef d (e₀ := e₀) n_x0.1 z_x0)) =
        (t.left ≫ proj_none) ≫ (X_Y.fibrePower (T_M ⊕ Fin ν)).hom := by
      rw [hn0_x_eq, hn0_eq]; dsimp only [x_0, y_0, fp_0]; rw [← Category.assoc, ← Category.assoc, h_end, Category.assoc]
    let p₁ : Over.mk ((t.left ≫ proj_none) ≫ (X_Y.fibrePower (T_M ⊕ Fin ν)).hom) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
      Over.homMk (L.deepDatumPt hR_alg ν hM ⟨z_x0, n_x0.1, m₀⟩).left ((Over.w (Limits.Pi.lift _)).trans hbase)
    let p₂ : Over.mk ((t.left ≫ proj_none) ≫ (X_Y.fibrePower (T_M ⊕ Fin ν)).hom) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
      Over.homMk (t.left ≫ proj_none) rfl
    change p₁.left = p₂.left
    refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun u ↦ Over.OverMorphism.ext ?_)
    change (L.deepDatumPt hR_alg ν hM ⟨z_x0, n_x0.1, m₀⟩).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left =
      (t.left ≫ proj_none) ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left
    rw [← hsx0_fam u]
    cases u with
    | inl t' =>
      refine (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t'))).trans ?_
      rw [hcz_0]; exact (ht0_eq t').symm
    | inr i =>
      refine (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))).trans ?_
      rw [hcz_0]; exact (hm₀ i).symm
  | some j =>
    let proj_j : C.scheme.left ⟶ (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left := (C.proj (some j)).left
    have h_pt_j : (C.point b).left ≫ proj_j = (L.datumPt hR_alg ν (b.act (γ j))).left :=
      congrArg CommaMorphism.left (C.point_comp_proj b (some j))
    let fp_j : Spec (CommRingCat.of V) ⟶ (X_Y.fibrePower (Fin ν)).left := α ≫ proj_j ≫ iso.inv.left
    let y_j : CarayolThetaObject X_Y (Spec (CommRingCat.of V)) := fp_j ≫ (X_Y.fibrePower (Fin ν)).hom
    let x_j : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y_j
    let n_bj := (b.g * γ j, carayolCanonZ hindef d (e₀ := e₀) (b.g * γ j) b.z)
    have hyj_gen : New.ValuativeArc.genericPt (O := V) ≫ y_j = L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj) := by
      dsimp only [y_j, fp_j]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h_gen, h_pt_j]
      dsimp only [CarayolLevelCoverDatum.datumPt, CarayolSimilModuliPoint.act]
      change (_ ≫ iso.hom.left) ≫ iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom = _
      rw [Category.assoc, ← Category.assoc iso.hom.left, hinv_iso, Category.id_comp, Over.w]; rfl
    have hxj_over : x_j ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val)) := by
      dsimp only [x_j, y_j, fp_j]
      have hw : (iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom) ≫ L.G_Y.base.hom =
          (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := by rw [Category.assoc]; exact iso.inv.w
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h_end, Category.assoc, Category.assoc,
        Category.assoc, ← Category.assoc iso.inv.left, hw]
      exact ((t ≫ C.proj (some j)).w).trans (by simp [hR_alg])
    let s_ji (i : Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y_j.groupScheme :=
      (y_j.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm
        (Over.homMk (fp_j ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left)
          (by rw [Category.assoc, (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).w]; rfl))
    have hs0_gen (i : Fin ν) : (carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection (st_0 (Sum.inr i)) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y n_b0 (carayolCanonTorusIso hindef hindef.1 d b.g b.z (b.marked i))) := by
      let pe_b0_bc := CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))
      let pe_b0 := pe_b0_bc.pointEquiv (T := 𝟙_ _)
      apply pe_b0.injective; refine Eq.trans ?_ (pe_b0.apply_symm_apply _).symm; apply Over.OverMorphism.ext; dsimp only [pe_b0]
      refine (congrArg CommaMorphism.left (pe_b0_bc.pointEquiv_apply _)).trans ?_
      change ((carayolPullbackMapBC (X := X_Y) hy0_gen).pullSection (st_0 (Sum.inr i))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b0))).left = _
      rw [hst0_gen_fam (Sum.inr i)]
      exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))
    have hsj_gen (i : Fin ν) : (carayolPullbackMapBC (X := X_Y) hyj_gen).pullSection (s_ji i) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj))).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y n_bj (carayolCanonTorusIso hindef hindef.1 d (b.g * γ j) b.z (b.marked i))) := by
      let pe_bj_bc := CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj))
      let pe_bj := pe_bj_bc.pointEquiv (T := 𝟙_ _)
      apply pe_bj.injective; refine Eq.trans ?_ (pe_bj.apply_symm_apply _).symm; apply Over.OverMorphism.ext; dsimp only [pe_bj]
      have hfam : (y_j.pullbackMap hyj_gen).left ≫ y_j.toFamily.left =
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj))).left :=
        y_j.isGroupBaseChange.isPullback.lift_fst _ _ _
      have hps := (carayolPullbackMapBC (X := X_Y) hyj_gen).pullSection_comp (s_ji i)
      have hpe : (s_ji i).left ≫ y_j.toFamily.left = fp_j ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left :=
        (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
          (congrArg CommaMorphism.left ((y_j.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
      refine (congrArg CommaMorphism.left (pe_bj_bc.pointEquiv_apply _)).trans ?_
      change ((carayolPullbackMapBC (X := X_Y) hyj_gen).pullSection (s_ji i)).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj))).left = _
      rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe]
      dsimp only [fp_j]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h_gen, h_pt_j]
      dsimp only [CarayolLevelCoverDatum.datumPt, CarayolSimilModuliPoint.act]
      let φb : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bj)) ⟶ X_Y.fibrePower (Fin ν) :=
        Limits.Pi.lift fun k ↦ L.e_Y n_bj (carayolCanonTorusIso hindef hindef.1 d (b.g * γ j) b.z (b.marked k))
      change (φb.left ≫ iso.hom.left) ≫ iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left = _
      rw [Category.assoc, ← Category.assoc iso.hom.left, hinv_iso, Category.id_comp]
      exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) _ i)
    obtain ⟨ψ_yj, ψ_xj, n_xj, hψj_pull, hψj_y_gen, hψj_inj, hnj_eq, hψj_match⟩ :=
      carayol_exists_simil_model_of_arc_with_torsion hF2 L n_bj y_j hyj_gen φ hα_unit hxj_over
    let fs_j := carayolFrameShift hindef d (e₀ := e₀) n_xj.1
    let z_xj : UpperHalfPlane := fs_j.1 • n_xj.2
    have hcz_j : carayolCanonZ hindef d (e₀ := e₀) n_xj.1 z_xj = n_xj.2 := by simp [carayolCanonZ, z_xj, fs_j]
    have hnj_x_eq : (n_xj.1, carayolCanonZ hindef d (e₀ := e₀) n_xj.1 z_xj) = n_xj := Prod.ext rfl hcz_j
    obtain ⟨μ, hμ_pos, hμ_scale⟩ := hγ_scale j
    obtain ⟨χ, ψ, γ_j, hψ_sec, hχ_s, hz_eq, hg_eq, hmark⟩ :=
      carayol_arc_isog_extract_simil L φ b.g (γ j) (hγ_stab j) hμ_pos hμ_scale b.z y_0 y_j
        hy0_gen hyj_gen ψ_y0 ψ_x0 n_x0.1 z_x0 ψ_yj ψ_xj n_xj.1 z_xj
        hψ0_pull hψj_pull hψ0_y_gen hψj_y_gen hψj_inj
        ((congrArg (fun n ↦ L.G_Y.complexPts (L.hκ_Y.symm.mp n)) hn0_x_eq).trans hn0_eq)
        ((congrArg (fun n ↦ L.G_Y.complexPts (L.hκ_Y.symm.mp n)) hnj_x_eq).trans hnj_eq)
        (fun r ↦ by rw [hcz_0]; exact hψ0_match r) (fun r ↦ by rw [hcz_j]; exact hψj_match r)
    let sx_ji (i : Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x_j.groupScheme :=
      (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_j) (x₀ := x_j) rfl).pullSection (s_ji i)
    have hsxj_fam (i : Fin ν) : (sx_ji i).left ≫ x_j.toFamily.left =
        (t.left ≫ proj_j ≫ iso.inv.left) ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left := by
      have hfam : (y_j.pullbackMap (x₀ := x_j) rfl).left ≫ y_j.toFamily.left = x_j.toFamily.left :=
        y_j.isGroupBaseChange.isPullback.lift_fst _ _ _
      have hps := (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_j) (x₀ := x_j) rfl).pullSection_comp (s_ji i)
      have hpe : (s_ji i).left ≫ y_j.toFamily.left = fp_j ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left :=
        (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
          (congrArg CommaMorphism.left ((y_j.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
      rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe]; dsimp only [fp_j]
      rw [← Category.assoc, ← Category.assoc, h_end, Category.assoc]
    have ht_proj : L.datumPt hR_alg ν ⟨z_xj, n_xj.1, fun i ↦ carayolCanonRightMul hindef hindef.1 d γ_j z_x0 (m₀ i)⟩ =
        t ≫ C.proj (some j) := by
      apply Over.OverMorphism.ext
      have hinv_r : iso.inv.left ≫ iso.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
      change _ ≫ iso.hom.left = t.left ≫ proj_j
      rw [show t.left ≫ proj_j = (t.left ≫ proj_j ≫ iso.inv.left) ≫ iso.hom.left by
        rw [Category.assoc, Category.assoc, hinv_r, Category.comp_id]]
      congr 1
      have hbase : L.G_Y.complexPts (L.hκ_Y.symm.mp (n_xj.1, carayolCanonZ hindef d (e₀ := e₀) n_xj.1 z_xj)) =
          (t.left ≫ proj_j ≫ iso.inv.left) ≫ (X_Y.fibrePower (Fin ν)).hom := by
        rw [hnj_x_eq, hnj_eq]; dsimp only [x_j, y_j, fp_j]; rw [← Category.assoc, ← Category.assoc, h_end, Category.assoc]
      let P : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (n_xj.1, carayolCanonZ hindef d (e₀ := e₀) n_xj.1 z_xj))) ⟶
          X_Y.fibrePower (Fin ν) :=
        Limits.Pi.lift fun i ↦ L.e_Y (n_xj.1, carayolCanonZ hindef d (e₀ := e₀) n_xj.1 z_xj)
          (carayolCanonTorusIso hindef hindef.1 d n_xj.1 z_xj (carayolCanonRightMul hindef hindef.1 d γ_j z_x0 (m₀ i)))
      let p₁ : Over.mk ((t.left ≫ proj_j ≫ iso.inv.left) ≫ (X_Y.fibrePower (Fin ν)).hom) ⟶
          X_Y.fibrePower (Fin ν) := Over.homMk P.left (P.w.trans hbase)
      let p₂ : Over.mk ((t.left ≫ proj_j ≫ iso.inv.left) ≫ (X_Y.fibrePower (Fin ν)).hom) ⟶
          X_Y.fibrePower (Fin ν) := Over.homMk (t.left ≫ proj_j ≫ iso.inv.left) rfl
      change p₁.left = p₂.left
      refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun i ↦ Over.OverMorphism.ext ?_)
      change P.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left =
        (t.left ≫ proj_j ≫ iso.inv.left) ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left
      refine (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) _ i)).trans ?_
      rw [← hsxj_fam i]
      have hsx_comp : sx_0 (Sum.inr i) ≫ ψ = sx_ji i := by
        dsimp only [sx_0, sx_ji]; rw [hψ_sec, hχ_s (b.marked i) (st_0 (Sum.inr i)) (s_ji i) (hs0_gen i) (hsj_gen i)]
      rw [← hsx_comp]
      exact (hmark (m₀ i) (sx_0 (Sum.inr i)) (by rw [hn0_x_eq]; exact hm₀ i)).symm
    dsimp only [carayolDeepPt]
    rw [← ht_proj]
    refine (L.datumPt_eq_iff hR_alg _ _).2 ?_
    exact ⟨γ_j, 1, hz_eq, by change carayolSimilDiagEmb γ_j * (n_x0.1 * γ j) * 1 = n_xj.1; rw [mul_one]; exact hg_eq,
      fun i ↦ by simp [CarayolSimilModuliPoint.act]⟩

end DeepSurj

end Lib.HilbertGalois.Carayol
