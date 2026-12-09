module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.ArcExtension

/-!
# Valuative-Arc Polarized Isogeny Construction

Proves `carayol_exists_polarizedIsogeny_of_integral`: along any `V : ValuationSubring ℂ`, two
`CarayolThetaObject L.toThetaFamily (Spec V)` whose generic points are `(g, carayolCanonZ g z)` and
`(g * h, carayolCanonZ (g * h) z)` for integral `h ∈ adelicCarayolOrder 𝒪 d` of scale `μ > 0`
admit an `𝒪`-linear polarized isogeny `ψ : CarayolPolarizedIsogeny y y'` of multiplier `μ`
intertwining the `CarayolTorusModel` uniformizations via `carayolSimilTorusIso g (g * h) 1 z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PolarizedIsogeny

private lemma latticeForm_apply_of_heq {V : Type} [New.FinComplexSpace V]
    {L₁ L₂ : Submodule ℤ V} (hL : L₁ = L₂)
    {B₁ : New.ThetaTori.LatticeForm L₁} {B₂ : New.ThetaTori.LatticeForm L₂}
    (hB : HEq B₁ B₂) (u v : V) : B₁ u v = B₂ u v := by
  subst hL; cases eq_of_heq hB; rfl

/-- Opaque-`X` core: builds the additive polarized isogeny `ψ : y.groupScheme ⟶ y'.groupScheme`
over `Spec V` from two `CarayolTorusModel`s intertwined by `Φ` with multiplier `μ > 0`. -/
private theorem carayol_exists_isog_of_torusModels
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V : ValuationSubring ℂ}
    {y y' : CarayolThetaObject X (Spec (CommRingCat.of V))}
    (m₁ : CarayolTorusModel (X := X) y) (m₂ : CarayolTorusModel (X := X) y')
    (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
    {μ : ℕ} (hμ_pos : 0 < μ)
    (hΦ_lat : ∀ l ∈ m₁.uniformisation.lattice, Φ l ∈ m₂.uniformisation.lattice)
    (hB_pull : m₂.B.pullForm Φ.toContinuousLinearMap = μ • m₁.B)
    (hχ_pull : m₂.χ ∘ Φ = m₁.χ ^ μ) :
    ∃ ψ : y.groupScheme ⟶ y'.groupScheme,
      New.IsAdditive ψ ∧
      New.IsIsogeny ψ ∧
      (∀ u, m₁.uniformisation.expMap u ≫ ψ = m₂.uniformisation.expMap (Φ u)) ∧
      y'.lineBundle.picClass.pull ψ.left = μ • y.lineBundle.picClass := by
  let _ := ‹NumberField.IsTotallyReal F›
  have h_kill : ∀ l ∈ m₁.uniformisation.lattice, m₂.uniformisation.expMap (Φ l) = 0 := fun l hl ↦
    (m₂.uniformisation.eq_zero_iff (Φ l)).mp (hΦ_lat l hl)
  let s' : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y'.groupScheme) :=
    m₂.uniformisation.expMap.comp Φ.toAddEquiv.toAddMonoidHom
  have h_coords : New.HasThetaCoords m₁.uniformisation.lattice (New.atGeneric s') y'.lineBundle
      (μ • m₁.B) (m₁.χ ^ μ) (m₂.θ ∘ Φ) := by
    rw [← hB_pull, ← hχ_pull]
    have h1 := m₂.hasThetaCoords.pull Φ.toContinuousLinearMap (f := 𝟙 _) (e' := New.atGeneric s')
      (fun w ↦ by simp [New.atGeneric, s']) hΦ_lat
    rwa [New.LineBundle.pull_id] at h1
  have _ : New.IsPosRiemann m₁.B := m₁.isPosRiemann
  obtain ⟨hn_unit, h_tl⟩ := carayol_tors_lift (X := X) (y := y) m₁
  have hy_proj : y.lineBundle.IsProjEmbedding y.groupScheme.hom :=
    X.embeds.of_isPullback y.isGroupBaseChange.isPullback
  have hy'_proj : y'.lineBundle.IsProjEmbedding y'.groupScheme.hom :=
    X.embeds.of_isPullback y'.isGroupBaseChange.isPullback
  have hy_par : y.lineBundle.picClass.ParallelogramLaw := fun U u v ↦ by
    have h1 := X.class_laws.1 (y.isGroupBaseChange.pointEquiv u) (y.isGroupBaseChange.pointEquiv v)
    simp only [CarayolThetaObject.lineBundle, y.isGroupBaseChange.atPoint_picClass_pull,
      LinearEquiv.map_add, map_sub y.isGroupBaseChange.pointEquiv, LinearEquiv.map_zero]
    exact h1
  have hy'_par : y'.lineBundle.picClass.ParallelogramLaw := fun U u v ↦ by
    have h1 := X.class_laws.1 (y'.isGroupBaseChange.pointEquiv u) (y'.isGroupBaseChange.pointEquiv v)
    simp only [CarayolThetaObject.lineBundle, y'.isGroupBaseChange.atPoint_picClass_pull,
      LinearEquiv.map_add, map_sub y'.isGroupBaseChange.pointEquiv, LinearEquiv.map_zero]
    exact h1
  obtain ⟨ψ, hψ_add, hψ_exp, hψ_cls⟩ := New.Variety.exists_hom_of_hasThetaCoords
    m₁.uniformisation m₁.hasThetaCoords (s' := s') h_kill hn_unit
    (fun b hb ↦ (h_tl b hb).imp_right fun ⟨T, hT, _⟩ ↦ ⟨T, hT⟩)
    hy'_proj hy_proj hy_par hy'_par h_coords
  have h_surj : AlgebraicGeometry.Surjective ψ.left :=
    (New.Variety.isSeparatingFamily_atGeneric_of_surjective m₂.uniformisation.surjective).2.surjective _
      (New.atGeneric m₁.uniformisation.expMap ∘ Φ.symm) fun u ↦ by
        simp [New.atGeneric, ← Over.comp_left, hψ_exp, s']
  have h_isog : New.IsIsogeny ψ := New.Variety.isIsogeny_of_locallyQuasiFinite ψ
    (New.Variety.locallyQuasiFinite_of_pull_picClass hy_proj hμ_pos.ne' hψ_cls) h_surj
  exact ⟨ψ, hψ_add, h_isog, hψ_exp, hψ_cls⟩

omit [NumberField.IsTotallyReal F] in
/-- Opaque-`X` helper: `pullSection` commutes with `CarayolThetaObject.quatAct`. -/
private lemma carayol_pullSection_quatAct
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V : ValuationSubring ℂ}
    {y₀ : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hgen : New.ValuativeArc.genericPt (O := V) ≫ y₀ = x₀) (q : 𝒪.carrier)
    (w : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y₀.groupScheme) :
    (carayolPullbackMapBC hgen).pullSection (w ≫ y₀.quatAct q) =
      (carayolPullbackMapBC hgen).pullSection w ≫ x₀.quatAct q := by
  apply x₀.isGroupBaseChange.pointEquiv.injective
  rw [CarayolThetaObject.pointEquiv_quatAct]
  apply Over.OverMorphism.ext
  have h_fam : x₀.toFamily.left = (y₀.pullbackMap hgen).left ≫ y₀.toFamily.left :=
    (y₀.isGroupBaseChange.isPullback.lift_fst _ _ _).symm
  have hq_y : (y₀.quatAct q).left ≫ y₀.toFamily.left = y₀.toFamily.left ≫ (X.quatAct q).left := by
    have h1 := congrArg CommaMorphism.left (y₀.pointEquiv_quatAct q (𝟙 y₀.groupScheme))
    simpa [New.IsGroupBaseChange.pointEquiv_apply] using h1
  change ((carayolPullbackMapBC hgen).pullSection (w ≫ y₀.quatAct q)).left ≫ x₀.toFamily.left =
    (((carayolPullbackMapBC hgen).pullSection w).left ≫ x₀.toFamily.left) ≫ (X.quatAct q).left
  rw [h_fam, ← Category.assoc, (carayolPullbackMapBC hgen).pullSection_comp,
    ← Category.assoc, (carayolPullbackMapBC hgen).pullSection_comp, Category.assoc,
    Category.assoc, Category.assoc, Over.comp_left, Category.assoc, hq_y]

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

/-- **Valuative-Arc Polarized Isogeny Construction** (for any `h` preserving `ℳ` on the right of
positive integer scale `μ`): constructs an `𝒪`-linear polarized isogeny `ψ : CarayolPolarizedIsogeny y y'`
of multiplier `μ` intertwining the `CarayolTorusModel` uniformizations via `carayolSimilTorusIso g (g * h) 1 z`. -/
theorem carayol_exists_polarizedIsogeny_of_stab (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ}
    (g h : carayolSimilAdelic D d)
    (hh_stab : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b,
      u * h.val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal h = (μ : ℚ))
    (z : UpperHalfPlane)
    (y y' : let _ := pkg.hfinJ; let _ := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
    (hy'_gen : New.ValuativeArc.genericPt (O := V) ≫ y' =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z))) :
    let _ := pkg.hfinJ; let _ := pkg.hModI
    let X_Y := L.toThetaFamily
    let n₁ := (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)
    let n₂ := (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z)
    let Φ := carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z
    ∃ (m₁ : CarayolTorusModel (X := X_Y) y)
      (m₂ : CarayolTorusModel (X := X_Y) y')
      (ψ : CarayolPolarizedIsogeny (X := X_Y) y y'),
      ψ.mult = μ ∧
      (∀ u, (carayolPullbackMapBC (X := X_Y) hy_gen).pullSection (m₁.uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁))).pointEquiv
          (T := 𝟙_ _)).symm (L.e_Y n₁ u)) ∧
      (∀ u, (carayolPullbackMapBC (X := X_Y) hy'_gen).pullSection (m₂.uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂))).pointEquiv
          (T := 𝟙_ _)).symm (L.e_Y n₂ u)) ∧
      (∀ u, m₁.uniformisation.expMap u ≫ ψ.hom = m₂.uniformisation.expMap (Φ u)) ∧
      (∀ q : 𝒪.carrier, CarayolThetaObject.quatAct (X := X_Y) y q ≫ ψ.hom =
        ψ.hom ≫ CarayolThetaObject.quatAct (X := X_Y) y' q) := by
  intro _ _ X_Y n₁ n₂ Φ
  let e₀ := Classical.choice hindef.1
  obtain ⟨m₁C, hm₁C_exp, hm₁C_lat, hm₁C_B, hm₁C_χ, -⟩ := carayolLevelCover_torusModel_complex L n₁
  obtain ⟨m₂C, hm₂C_exp, hm₂C_lat, hm₂C_B, hm₂C_χ, -⟩ := carayolLevelCover_torusModel_complex L n₂
  obtain ⟨m₁, hm₁_lat, hm₁_pull, hm₁_B, hm₁_χ, -⟩ := carayolTorusModel_pullback_arc (X := X_Y) hy_gen m₁C
  obtain ⟨m₂, hm₂_lat, hm₂_pull, hm₂_B, hm₂_χ, -⟩ := carayolTorusModel_pullback_arc (X := X_Y) hy'_gen m₂C
  obtain ⟨hΦ_lat, hΦ_B, hΦ_χ⟩ := carayolSimilTorusIso_pullForm_and_multiplier_of_stab (pkg := pkg) g h hh_stab hμ_pos hμ_scale z
  have hΦ_lat' : ∀ l ∈ m₁.uniformisation.lattice, Φ l ∈ m₂.uniformisation.lattice := fun l hl ↦ by
    rw [hm₂_lat, hm₂C_lat]; rw [hm₁_lat, hm₁C_lat] at hl; exact hΦ_lat l hl
  have hB₁_eq : ∀ u v, m₁.B u v = pkg.B_f n₁ u v :=
    latticeForm_apply_of_heq (hm₁_lat.trans hm₁C_lat) (hm₁_B.trans hm₁C_B)
  have hB₂_eq : ∀ u v, m₂.B u v = pkg.B_f n₂ u v :=
    latticeForm_apply_of_heq (hm₂_lat.trans hm₂C_lat) (hm₂_B.trans hm₂C_B)
  have hB_pull : m₂.B.pullForm Φ.toContinuousLinearMap = μ • m₁.B := by
    ext u v
    change m₂.B (Φ u) (Φ v) = μ • m₁.B u v
    rw [hB₁_eq, hB₂_eq, nsmul_eq_mul]
    exact hΦ_B u v
  have hχ_pull : m₂.χ ∘ Φ = m₁.χ ^ μ := by
    funext u; simp only [Function.comp_apply, Pi.pow_apply, hm₁_χ, hm₁C_χ, hm₂_χ, hm₂C_χ]
    exact hΦ_χ u
  obtain ⟨ψ, hψ_add, h_isog, hψ_exp, hψ_cls⟩ :=
    carayol_exists_isog_of_torusModels (X := X_Y) m₁ m₂ Φ hμ_pos hΦ_lat' hB_pull hχ_pull
  have h_inj_pull {y₀ : CarayolThetaObject X_Y (Spec (CommRingCat.of V))}
      {x₀ : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ))}
      (hgen : New.ValuativeArc.genericPt (O := V) ≫ y₀ = x₀) :
      Function.Injective (carayolPullbackMapBC (X := X_Y) hgen).pullSection :=
    ((carayolPullbackMapBC (X := X_Y) hgen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have h_eY_quat (n : carayolSimilAdelic D d × UpperHalfPlane) (q : 𝒪.carrier) (u : carayolTangentSpace F) :
      L.e_Y n u ≫ X_Y.quatAct q =
        L.e_Y n (carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u) := by
    apply L.h_gbc.pointEquiv.injective
    apply Over.OverMorphism.ext
    have hq_left : (X_Y.quatAct q).left ≫ L.toBaseAb.left = L.toBaseAb.left ≫ (pkg.X.quatAct q).left :=
      congrArg CommaMorphism.left (L.h_gbc.pointEquiv.apply_symm_apply (L.toBaseAb ≫ pkg.X.quatAct q))
    change ((L.e_Y n u).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left =
      (L.e_Y n _).left ≫ L.toBaseAb.left
    have h1 : ((L.e_Y n u).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left =
        (L.e_Y n u).left ≫ (L.toBaseAb.left ≫ (pkg.X.quatAct q).left) :=
      (Category.assoc _ _ _).trans (congrArg ((L.e_Y n u).left ≫ ·) hq_left)
    have h2 : (L.e_Y n u).left ≫ (L.toBaseAb.left ≫ (pkg.X.quatAct q).left) =
        (pkg.e (pkg.hκ.symm.mp n) u).left ≫ (pkg.X.quatAct q).left :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pkg.X.quatAct q).left) (L.e_Y_toBaseAb n u))
    have hq := congrArg CommaMorphism.left (pkg.he_quat (pkg.hκ.symm.mp n) q u)
    have hmp : pkg.hκ.mp (pkg.hκ.symm.mp n) = n :=
      (fun {α β : Type} (h : α = β) (b : β) ↦ (by subst h; rfl : h.mp (h.symm.mp b) = b)) pkg.hκ n
    rw [hmp] at hq
    exact (h1.trans h2).trans (hq.trans (L.e_Y_toBaseAb n _).symm)
  have h_cm (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
      c • m₁.uniformisation.expMap u =
        m₁.uniformisation.expMap (carayolCMActionFun τ₀ (fun _ ↦ -1) d n₁.2 c u) := by
    apply h_inj_pull hy_gen
    rw [map_smul, hm₁_pull, hm₁_pull, hm₁C_exp]
    let e₁ := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁))).pointEquiv
      (T := 𝟙_ _)
    exact (e₁.symm.map_smul c (L.e_Y n₁ u)).symm.trans (congrArg e₁.symm (L.e_Y_smul n₁ c u))
  have h_cm' (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
      c • m₂.uniformisation.expMap u =
        m₂.uniformisation.expMap (carayolCMActionFun τ₀ (fun _ ↦ -1) d n₂.2 c u) := by
    apply h_inj_pull hy'_gen
    rw [map_smul, hm₂_pull, hm₂_pull, hm₂C_exp]
    let e₂ := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂))).pointEquiv
      (T := 𝟙_ _)
    exact (e₂.symm.map_smul c (L.e_Y n₂ u)).symm.trans (congrArg e₂.symm (L.e_Y_smul n₂ c u))
  have h_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ :=
    { toIsAddMonHom := hψ_add
      smul_id_comp := fun c ↦
        (New.Variety.isSeparatingFamily_atGeneric_of_surjective m₁.uniformisation.surjective).hom_ext fun u ↦ by
          rw [Category.assoc, Category.assoc]
          refine congrArg (_ ≫ ·) ?_
          rw [← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id, h_cm, hψ_exp,
            New.ModuleObj.comp_smul, hψ_exp, h_cm']
          exact congrArg m₂.uniformisation.expMap (carayolSimilTorusIso_cm_one g (g * h) z c u) }
  have h_quat (q : 𝒪.carrier) :
      CarayolThetaObject.quatAct (X := X_Y) y q ≫ ψ =
        ψ ≫ CarayolThetaObject.quatAct (X := X_Y) y' q := by
    refine (New.Variety.isSeparatingFamily_atGeneric_of_surjective m₁.uniformisation.surjective).hom_ext fun u ↦ ?_
    rw [Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    have hq₁ (v : carayolTangentSpace F) :
        m₁.uniformisation.expMap v ≫ CarayolThetaObject.quatAct (X := X_Y) y q =
        m₁.uniformisation.expMap (carayolQuatActionFun d e₀ n₁.2
          (quatMap (algebraMap F (cmCompositum F d)) q.val) v) := by
      apply h_inj_pull hy_gen
      rw [carayol_pullSection_quatAct (X := X_Y) hy_gen, hm₁_pull, hm₁_pull, hm₁C_exp]
      let e₁ := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁))).pointEquiv
        (T := 𝟙_ _)
      apply e₁.injective
      refine (CarayolThetaObject.pointEquiv_quatAct (X := X_Y) _ q _).trans ?_
      exact (congrArg (· ≫ X_Y.quatAct q) (e₁.apply_symm_apply (L.e_Y n₁ v))).trans
        ((h_eY_quat n₁ q v).trans (e₁.apply_symm_apply _).symm)
    have hq₂ (v : carayolTangentSpace F) :
        m₂.uniformisation.expMap v ≫ CarayolThetaObject.quatAct (X := X_Y) y' q =
        m₂.uniformisation.expMap (carayolQuatActionFun d e₀ n₂.2
          (quatMap (algebraMap F (cmCompositum F d)) q.val) v) := by
      apply h_inj_pull hy'_gen
      rw [carayol_pullSection_quatAct (X := X_Y) hy'_gen, hm₂_pull, hm₂_pull, hm₂C_exp]
      let e₂ := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂))).pointEquiv
        (T := 𝟙_ _)
      apply e₂.injective
      refine (CarayolThetaObject.pointEquiv_quatAct (X := X_Y) _ q _).trans ?_
      exact (congrArg (· ≫ X_Y.quatAct q) (e₂.apply_symm_apply (L.e_Y n₂ v))).trans
        ((h_eY_quat n₂ q v).trans (e₂.apply_symm_apply _).symm)
    rw [← Category.assoc, hq₁, hψ_exp, ← Category.assoc, hψ_exp, hq₂]
    refine congrArg m₂.uniformisation.expMap ?_
    have hq := carayolSimilTorusIso_quat hindef hindef.1 d g (g * h) 1 z
      (quatMap (algebraMap F (cmCompositum F d)) q.val) u
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z] at hq
    exact hq
  exact ⟨m₁, m₂, { hom := ψ, isLinear := h_lin, isIsogeny := h_isog, mult := μ, pull_picClass := hψ_cls },
    rfl, fun u ↦ by rw [hm₁_pull, hm₁C_exp]; rfl, fun u ↦ by rw [hm₂_pull, hm₂C_exp]; rfl,
    hψ_exp, h_quat⟩

/-- Wrapper for integral `h ∈ adelicCarayolOrder 𝒪 d`. -/
theorem carayol_exists_polarizedIsogeny_of_integral (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ}
    (g h : carayolSimilAdelic D d) (hh_int : h.val.val ∈ adelicCarayolOrder 𝒪 d)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal h = (μ : ℚ))
    (z : UpperHalfPlane)
    (y y' : let _ := pkg.hfinJ; let _ := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
    (hy'_gen : New.ValuativeArc.genericPt (O := V) ≫ y' =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z))) :
    let _ := pkg.hfinJ; let _ := pkg.hModI
    let X_Y := L.toThetaFamily
    let n₁ := (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)
    let n₂ := (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z)
    let Φ := carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z
    ∃ (m₁ : CarayolTorusModel (X := X_Y) y)
      (m₂ : CarayolTorusModel (X := X_Y) y')
      (ψ : CarayolPolarizedIsogeny (X := X_Y) y y'),
      ψ.mult = μ ∧
      (∀ u, (carayolPullbackMapBC (X := X_Y) hy_gen).pullSection (m₁.uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁))).pointEquiv
          (T := 𝟙_ _)).symm (L.e_Y n₁ u)) ∧
      (∀ u, (carayolPullbackMapBC (X := X_Y) hy'_gen).pullSection (m₂.uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂))).pointEquiv
          (T := 𝟙_ _)).symm (L.e_Y n₂ u)) ∧
      (∀ u, m₁.uniformisation.expMap u ≫ ψ.hom = m₂.uniformisation.expMap (Φ u)) ∧
      (∀ q : 𝒪.carrier, CarayolThetaObject.quatAct (X := X_Y) y q ≫ ψ.hom =
        ψ.hom ≫ CarayolThetaObject.quatAct (X := X_Y) y' q) :=
  carayol_exists_polarizedIsogeny_of_stab L g h
    (fun _ hu ↦ carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hu hh_int)
    hμ_pos hμ_scale z y y' hy_gen hy'_gen

end PolarizedIsogeny

end Lib.HilbertGalois.Carayol
