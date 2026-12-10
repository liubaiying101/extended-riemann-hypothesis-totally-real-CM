module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilTorusIsoHerm
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# `CarayolTorusModel` and pullback along valuative arcs

Constructs:
1. `carayolLevelCover_torusModel_complex`: explicit `CarayolTorusModel` on `L.toThetaFamily` at
   every complex point `L.G_Y.complexPts n` with exact `(expMap, lattice, B, χ, θ)`.
2. `carayolTorusModel_pullback_arc`: explicit Néron transport of `CarayolTorusModel` along a
   valuative arc `New.ValuativeArc O`.
3. `carayolSimilTorusIso_cm_one` & `carayolSimilTorusIso_pullForm_and_multiplier`: for integral
   `h ∈ adelicCarayolOrder 𝒪 d` of scale `μ > 0`, `Φ = carayolSimilTorusIso g (g * h) 1 z` maps
   `L₁ ⊆ L₂`, scales `B₂ ∘ Φ = μ • B₁`, and satisfies `χ₂ ∘ Φ = χ₁ ^ μ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section TorusModelAndArc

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

private lemma eq_mp_symm_mp {α β : Type} (h : α = β) (b : β) : h.mp (h.symm.mp b) = b := by
  subst h; rfl

/-- Explicit `CarayolTorusModel` on `L.toThetaFamily` at `L.G_Y.complexPts n`. -/
theorem carayolLevelCover_torusModel_complex (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n : carayolSimilAdelic D d × UpperHalfPlane) :
    let _ := pkg.hfinJ; let _ := pkg.hModI
    let X_Y := L.toThetaFamily
    let ηn : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := L.G_Y.complexPts (L.hκ_Y.symm.mp n)
    let e₀ := Classical.choice hindef.1
    let L_n := carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2
    let h₁ := carayolRescaledAction (pkg.hact n) (pkg.hodd n)
    ∃ m : CarayolTorusModel (X := X_Y) ηn,
      m.uniformisation.expMap =
        (ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm.toAddEquiv.toAddMonoidHom.comp (L.e_Y n) ∧
      m.uniformisation.lattice = L_n ∧
      HEq m.B (pkg.B_f n) ∧
      m.χ = h₁.multiplier ∧
      m.θ = fun u t ↦ carayolThetaCoord h₁ (pkg.θ₀ n) ((pkg.eT n).symm t) u := by
  intro _ _ X_Y ηn e₀ L_n h₁
  have _ : New.IsFullRankLattice L_n := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b _ _
  have he_hol : New.HolomorphicAt (fun u ↦ (L.e_Y n u).left) 0 := by
    have hbase_hol : New.HolomorphicAt (fun u ↦ (pkg.e (pkg.hκ.symm.mp n) u).left) 0 := by
      have hcomp := (pkg.h_hol n.1 n.2).2 0 |>.comp
        (g := fun u : carayolTangentSpace F ↦ ((n.2 : ℂ), u)) (analyticAt_const.prod analyticAt_id)
      simpa [n.2.im_pos, Prod.mk.eta] using hcomp
    obtain ⟨p, hp, hcoords⟩ := hbase_hol.exists_isHomogeneousCoords pkg.X.embeds.isLinearSystem
    let φ_fib : carayolTangentSpace F → (Spec (CommRingCat.of ℂ) ⟶ ηn.groupScheme.left) :=
      fun u ↦ ((ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm (L.e_Y n u)).left
    have hφ_comp (u : carayolTangentSpace F) : φ_fib u ≫ ηn.toFamily.left = (L.e_Y n u).left := by
      have h1 := congrArg CommaMorphism.left
        ((ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply (L.e_Y n u))
      simpa [φ_fib, New.IsGroupBaseChange.pointEquiv_apply] using h1
    have hφ_hol : New.HolomorphicAt φ_fib 0 :=
      New.HasGermAt.of_isHomogeneousCoords (X_Y.embeds.of_isPullback ηn.isGroupBaseChange.isPullback) hp
        (hcoords.mono fun u hu ↦ by
          rw [← L.e_Y_toBaseAb n u] at hu
          have h1 : X_Y.lineBundle.IsHomogeneousCoords (L.e_Y n u).left (p u) :=
            New.LineBundle.IsHomogeneousCoords.pull_iff.mpr hu
          rw [← hφ_comp u] at h1
          exact New.LineBundle.IsHomogeneousCoords.pull_iff.mpr h1)
        (fun u ↦ ((ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm (L.e_Y n u)).w)
    have hfun : (fun u ↦ (L.e_Y n u).left) = fun u ↦ φ_fib u ≫ ηn.toFamily.left :=
      funext fun u ↦ (hφ_comp u).symm
    rw [hfun]
    exact hφ_hol.comp_hom ηn.toFamily.left
  obtain ⟨u_Y, hu_exp, hu_lat⟩ := carayol_exists_uniformisation X_Y ηn (L.e_Y n) (L.e_Y_ker n) he_hol
  let u_car : New.Uniformisation ηn.groupScheme (carayolTangentSpace F) :=
    { expMap := (ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm.toAddEquiv.toAddMonoidHom.comp (L.e_Y n)
      lattice := L_n
      surjective := hu_exp ▸ u_Y.surjective
      eq_zero_iff := fun w ↦ by
        have h := u_Y.eq_zero_iff w
        rw [hu_exp, hu_lat] at h
        exact h
      immersive := hu_exp ▸ u_Y.immersive
      universal := fun γ hγ ↦ hu_exp ▸ u_Y.universal γ hγ }
  let J := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype (CarayolDualTorsion (pkg.B_f n)) := Fintype.ofEquiv J (pkg.eT n).symm.toEquiv
  let θ : carayolTangentSpace F → J → ℂ := fun u t ↦ carayolThetaCoord h₁ (pkg.θ₀ n) ((pkg.eT n).symm t) u
  have hN : ηn.lineBundle.IsProjEmbedding ηn.groupScheme.hom :=
    X_Y.embeds.of_isPullback ηn.isGroupBaseChange.isPullback
  have h_span : Submodule.span ℂ (Set.range fun t : J ↦ (θ · t)) =
      (pkg.B_f n).thetaSpace (L := L_n) h₁.multiplier := by
    have hr : (Set.range fun t : J ↦ (θ · t)) = Set.range (carayolThetaCoord h₁ (pkg.θ₀ n)) := by
      ext f
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(pkg.eT n).symm t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨pkg.eT n t, by funext u; simp only [θ, AddEquiv.symm_apply_apply]⟩
    rw [hr]; exact (carayolThetaCoord_mem_and_span h₁ (pkg.hΛ n) (pkg.hθ₀ n).1 (pkg.hθ₀ n).2).2
  have hcoords_n (u : carayolTangentSpace F) :
      pkg.X.lineBundle.IsHomogeneousCoords (pkg.e (pkg.hκ.symm.mp n) u).left (θ u) := by
    have hmp : ∀ {m : carayolSimilAdelic D d × UpperHalfPlane}, m = n →
        (fun t ↦ carayolThetaCoord (carayolRescaledAction (pkg.hact m) (pkg.hodd m))
          (pkg.θ₀ m) ((pkg.eT m).symm t) u) = θ u := by
      rintro _ rfl; rfl
    rw [← hmp (eq_mp_symm_mp pkg.hκ n)]
    exact pkg.he_coords (pkg.hκ.symm.mp n) u
  have hY : New.HasThetaCoords L_n (New.atGeneric u_car.expMap) ηn.lineBundle (pkg.B_f n) h₁.multiplier θ :=
    { isLinearSystem := hN.isLinearSystem
      isAppellHumbert := h₁.isAppellHumbert
      mem_thetaSpace := fun t ↦ (carayolThetaCoord_mem_and_span h₁ (pkg.hΛ n) (pkg.hθ₀ n).1 (pkg.hθ₀ n).2).1 _
      hasFieldCoords := fun u ↦ by
        have h_eq : (u_car.expMap u).left ≫ ηn.toFamily.left = (L.e_Y n u).left := by
          have h1 := congrArg CommaMorphism.left
            ((ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply (L.e_Y n u))
          rw [New.IsGroupBaseChange.pointEquiv_apply] at h1
          exact h1
        have h1 : pkg.X.lineBundle.IsHomogeneousCoords ((L.e_Y n u).left ≫ L.toBaseAb.left) (θ u) := by
          rw [L.e_Y_toBaseAb n u]; exact hcoords_n u
        have h2 : X_Y.lineBundle.IsHomogeneousCoords (L.e_Y n u).left (θ u) :=
          New.LineBundle.IsHomogeneousCoords.pull_iff.mpr h1
        rw [← h_eq] at h2
        rw [New.atGeneric_eq]
        exact New.LineBundle.IsHomogeneousCoords.pull_iff.mpr h2 }
  exact ⟨{ uniformisation := u_car, B := pkg.B_f n, χ := h₁.multiplier, θ := θ,
           hasThetaCoords := hY, isPosRiemann := New.isPosRiemann_of_re_pos h₁.pos,
           span_theta := h_span }, rfl, rfl, HEq.rfl, rfl, rfl⟩

/-- Explicit Néron transport of a `CarayolTorusModel` from `Spec ℂ` back to a `New.ValuativeArc O`. -/
theorem carayolTorusModel_pullback_arc {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    {y : CarayolThetaObject X (Spec (CommRingCat.of O))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hxy : New.ValuativeArc.genericPt (O := O) ≫ y = x)
    (m : CarayolTorusModel (X := X) x) :
    ∃ m' : CarayolTorusModel (X := X) y,
      m'.uniformisation.lattice = m.uniformisation.lattice ∧
      (∀ w, (carayolPullbackMapBC hxy).pullSection (m'.uniformisation.expMap w) =
        m.uniformisation.expMap w) ∧
      HEq m'.B m.B ∧ m'.χ = m.χ ∧ m'.θ = m.θ := by
  let _ := ‹NumberField.IsTotallyReal F›
  let pmap := y.pullbackMap hxy
  have hbc : New.IsGroupBaseChange (New.ValuativeArc.genericPt (O := O)) pmap :=
    carayolPullbackMapBC hxy
  have h_comp : pmap.left ≫ y.toFamily.left = x.toFamily.left :=
    y.isGroupBaseChange.isPullback.lift_fst _ _ _
  have h_lb : x.lineBundle = y.lineBundle.pull pmap.left :=
    (congrArg X.lineBundle.pull h_comp.symm).trans (New.LineBundle.pull_comp _ _ _)
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) ≃ₗ[𝓞 (cmCompositum F d)]
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
    LinearEquiv.ofBijective hbc.pullSection
      (hbc.pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt)
  have hj_comp (s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :
      (j s).left ≫ pmap.left = New.ValuativeArc.genericPt ≫ s.left := hbc.pullSection_comp s
  let e' : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :=
    j.symm.toAddEquiv.toAddMonoidHom.comp m.uniformisation.expMap
  have h_atGen : New.atGeneric e' =
      fun w ↦ New.atGeneric m.uniformisation.expMap w ≫ pmap.left := by
    funext w
    have h_eq : (m.uniformisation.expMap w).left ≫ pmap.left =
        New.ValuativeArc.genericPt ≫ (j.symm (m.uniformisation.expMap w)).left := by
      simp [← hj_comp]
    exact h_eq.symm
  have hy_proj : y.lineBundle.IsProjEmbedding y.groupScheme.hom :=
    X.embeds.of_isPullback y.isGroupBaseChange.isPullback
  have hx_proj : x.lineBundle.IsProjEmbedding x.groupScheme.hom :=
    X.embeds.of_isPullback x.isGroupBaseChange.isPullback
  have h_univ {W : Type} [New.FinComplexSpace W]
      (γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
      (hγ : New.HolomorphicAt (New.atGeneric γ) 0) :
      ∃ F' : W →L[ℂ] carayolTangentSpace F, ∀ z : W, e' (F' z) = γ z := by
    obtain ⟨q, hq_an, hq_coords⟩ := hγ.exists_isHomogeneousCoords hy_proj.isLinearSystem
    have hq_coords_x : ∀ᶠ w : W in nhds 0,
        x.lineBundle.IsHomogeneousCoords (New.atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
      filter_upwards [hq_coords] with w hw
      rw [h_lb, New.LineBundle.IsHomogeneousCoords.pull_iff]
      change y.lineBundle.IsHomogeneousCoords ((j (γ w)).left ≫ pmap.left) (q w)
      rwa [hj_comp]
    obtain ⟨F', hF'⟩ := m.uniformisation.universal (j.toAddMonoidHom.comp γ)
      (.of_isHomogeneousCoords hx_proj hq_an hq_coords_x fun _ ↦ Over.w _)
    exact ⟨F', fun z ↦ by simp [e', hF']⟩
  let u' : New.Uniformisation y.groupScheme (carayolTangentSpace F) :=
    { m.uniformisation with
      expMap := e'
      surjective := j.symm.surjective.comp m.uniformisation.surjective
      eq_zero_iff := by simp [e', New.Uniformisation.eq_zero_iff]
      immersive := fun z ↦ by
        rw [h_atGen]; exact m.uniformisation.isHolomorphicImmersionAt_of_isPullback hbc.isPullback z
      universal := h_univ }
  have h_theta' : New.HasThetaCoords u'.lattice (New.atGeneric u'.expMap) y.lineBundle m.B m.χ m.θ :=
    { m.hasThetaCoords with
      isLinearSystem := hy_proj.isLinearSystem
      hasFieldCoords := fun z ↦ by
        dsimp only [u']
        rw [h_atGen, ← New.LineBundle.IsHomogeneousCoords.pull_iff, ← h_lb]
        exact m.hasThetaCoords.hasFieldCoords z }
  exact ⟨{ uniformisation := u', B := m.B, χ := m.χ, θ := m.θ, hasThetaCoords := h_theta',
           isPosRiemann := m.isPosRiemann, span_theta := m.span_theta },
    rfl, fun w ↦ j.apply_symm_apply _, HEq.rfl, rfl, rfl⟩

/-- `carayolSimilTorusIso` at `γ = 1` commutes with the CM action `carayolCMActionFun`. -/
lemma carayolSimilTorusIso_cm_one (g₁ g₂ : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hindef.1
    let Φ := carayolSimilTorusIso hindef hindef.1 d g₁ g₂ 1 z
    Φ (carayolCMActionFun τ₀ (fun _ ↦ -1) d (carayolCanonZ hindef d (e₀ := e₀) g₁ z) c u) =
      carayolCMActionFun τ₀ (fun _ ↦ -1) d (carayolCanonZ hindef d (e₀ := e₀) g₂ z) c (Φ u) := by
  intro e₀ Φ
  let Ψ₁ := carayolCanonTorusIso hindef hindef.1 d g₁ z
  let Ψ₂ := carayolCanonTorusIso hindef hindef.1 d g₂ z
  have hΦΨ (v : carayolTangentSpace F) : Φ (Ψ₁ v) = Ψ₂ v := by
    have h1 := carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d g₁ g₂ 1 z v
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z, carayolCanonRightMul_one] at h1
    exact h1
  have hu : u = Ψ₁ (Ψ₁.symm u) := (Ψ₁.apply_symm_apply u).symm
  conv_lhs => rw [hu, ← carayolCanonTorusIso_cm hindef hindef.1 d g₁ z c (Ψ₁.symm u), hΦΨ,
    carayolCanonTorusIso_cm hindef hindef.1 d g₂ z c (Ψ₁.symm u)]
  rw [← hΦΨ, Ψ₁.apply_symm_apply]

/-- For `h` preserving `ℳ` on the right (`u * h ∈ ℳ`) of integer scale `μ > 0`,
`Φ = carayolSimilTorusIso g (g * h) 1 z` maps `L₁ ⊆ L₂`, scales `B₂ ∘ Φ = μ • B₁`, and satisfies
`χ₂ ∘ Φ = χ₁ ^ μ`. -/
theorem carayolSimilTorusIso_pullForm_and_multiplier_of_stab (g : carayolSimilAdelic D d)
    (h : carayolSimilAdelic D d)
    (hh_stab : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b,
      u * h.val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    {μ : ℕ} (_hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal h = (μ : ℚ))
    (z : UpperHalfPlane) :
    let e₀ := Classical.choice hindef.1
    let n₁ := (g, carayolCanonZ hindef d (e₀ := e₀) g z)
    let n₂ := (g * h, carayolCanonZ hindef d (e₀ := e₀) (g * h) z)
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g * h)
    let Φ := carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z
    (∀ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ n₁.2,
      Φ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₂ n₂.2) ∧
    (∀ u v, pkg.B_f n₂ (Φ u) (Φ v) = (μ : ℂ) * pkg.B_f n₁ u v) ∧
    (∀ u, (carayolRescaledAction (pkg.hact n₂) (pkg.hodd n₂)).multiplier (Φ u) =
      ((carayolRescaledAction (pkg.hact n₁) (pkg.hodd n₁)).multiplier u) ^ μ) := by
  intro e₀ n₁ n₂ f₁ f₂ Φ
  have hlat : ∀ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ n₁.2,
      Φ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₂ n₂.2 := by
    intro l hl
    have hf2 : f₂.x = f₁.x * h.val.val := by
      dsimp only [f₁, f₂, carayolSignedFrameMulSimil]
      rw [Units.val_mul, Units.val_mul]
      have hgh : (g * h).val.val = g.val.val * h.val.val := rfl
      rw [hgh]
      generalize (carayolSignedFrameOne hindef d e₀).x.val = a
      generalize g.val.val = b
      generalize h.val.val = c
      exact (mul_assoc a b c).symm
    have hlat_sub : carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f₁.x ≤
        carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f₂.x := fun y hy ↦ by
      change carayolDiagEmbE D (cmCompositum F d) y * f₂.x ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
      rw [hf2]
      have h_ass : carayolDiagEmbE D (cmCompositum F d) y * (f₁.x * h.val.val) =
          (carayolDiagEmbE D (cmCompositum F d) y * f₁.x) * h.val.val := by
        generalize carayolDiagEmbE D (cmCompositum F d) y = a
        generalize f₁.x.val = b
        generalize h.val.val = c
        exact (mul_assoc a b c).symm
      rw [h_ass]
      exact hh_stab _ hy
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ _ hx) hl
    rintro _ ⟨y, hy, rfl⟩
    have hmap : Φ (carayolBetaPeriodMap f₁ n₁.2 y) = carayolBetaPeriodMap f₂ n₂.2 y := by
      have h1 := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g (g * h) 1 z y
      dsimp only at h1
      have hy1 : y * ((1 : carayolSimilRatPos D d).1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = y := by
        rw [show (1 : carayolSimilRatPos D d).1 = 1 from rfl, inv_one, Units.val_one, mul_one]
      rw [carayolSimilActUHP_one τ₀ hindef.1 d z, hy1] at h1
      exact h1
    rw [hmap]
    exact Submodule.subset_span ⟨y, hlat_sub hy, rfl⟩
  have hB_eq : ∀ u v, pkg.B_f n₂ (Φ u) (Φ v) = (μ : ℂ) * pkg.B_f n₁ u v := fun u v ↦ by
    rw [pkg.hB n₂, pkg.hB n₁]
    have hherm := carayolSimilTorusIso_herm hindef hindef.1 d pkg.P_pel (pkg.r ^ 2 * pkg.N₀) g (g * h) 1 z u v
    dsimp only at hherm
    have hsc1 : carayolSimilRatScale (1 : carayolSimilRatPos D d) = 1 := by
      have hspec := carayolSimilRatScale_spec (1 : carayolSimilRatPos D d)
      have h1 : (1 : carayolSimilRatPos D d).1.val * carayolStar (1 : carayolSimilRatPos D d).1.val = 1 := by
        change (1 : carayolAlg D (cmCompositum F d)) * carayolStar (1 : carayolAlg D (cmCompositum F d)) = 1
        simp [carayolStar]
      rw [h1] at hspec
      have hre := congrArg QuaternionAlgebra.re hspec
      simpa using (Rat.cast_injective (α := cmCompositum F d) hre.symm)
    have hratio : carayolSimilScaleVal (g * h) /
        (carayolSimilRatScale (1 : carayolSimilRatPos D d) * carayolSimilScaleVal g) = (μ : ℚ) := by
      rw [hsc1, one_mul, carayolSimilScaleVal_mul, hμ_scale,
        mul_div_cancel_left₀ _ (carayolSimilScaleVal_pos g).ne']
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z, hratio, Rat.cast_natCast] at hherm
    exact hherm
  refine ⟨hlat, hB_eq, fun u ↦ ?_⟩
  have hcard : Nat.card (CarayolDualTorsion (pkg.B_f n₂)) = Nat.card (CarayolDualTorsion (pkg.B_f n₁)) :=
    (Nat.card_congr (pkg.eT n₂).toEquiv).trans (Nat.card_congr (pkg.eT n₁).toEquiv).symm
  have hβ_eq : carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d) =
      carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d) := by
    simp only [carayolRescaledBeta, hcard]
  have hFcm_eq : pkg.Fcm n₂ (carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d)) (Φ u) =
      Φ (pkg.Fcm n₁ (carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d)) u) := by
    rw [hβ_eq, pkg.hFcm n₂, pkg.hFcm n₁]
    exact (carayolSimilTorusIso_cm_one g (g * h) z _ u).symm
  have hriem : (pkg.B_f n₂).riemannForm (Φ (pkg.Fcm n₁ (carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d)) u)) (Φ u) =
      (μ : ℝ) * (pkg.B_f n₁).riemannForm (pkg.Fcm n₁ (carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d)) u) u := by
    let v := pkg.Fcm n₁ (carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d)) u
    change (((pkg.B_f n₂) (Φ v) (Φ u) - (pkg.B_f n₂) (Φ u) (Φ v)).im / (2 * Real.pi)) =
      (μ : ℝ) * (((pkg.B_f n₁) v u - (pkg.B_f n₁) u v).im / (2 * Real.pi))
    have h1 := hB_eq v u; have h2 := hB_eq u v
    generalize (pkg.B_f n₂) (Φ v) (Φ u) = a₂ at h1 ⊢
    generalize (pkg.B_f n₂) (Φ u) (Φ v) = b₂ at h2 ⊢
    generalize (pkg.B_f n₁) v u = a₁ at h1 ⊢
    generalize (pkg.B_f n₁) u v = b₁ at h2 ⊢
    rw [h1, h2, ← mul_sub, ← Complex.ofReal_natCast, Complex.im_ofReal_mul, mul_div_assoc]
  simp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier]
  rw [hFcm_eq, hriem]
  generalize (pkg.B_f n₁).riemannForm (pkg.Fcm n₁ (carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d)) u) u = r
  rw [← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- Wrapper for integral `h ∈ adelicCarayolOrder 𝒪 d`. -/
theorem carayolSimilTorusIso_pullForm_and_multiplier (g : carayolSimilAdelic D d)
    (h : carayolSimilAdelic D d) (hh_int : h.val.val ∈ adelicCarayolOrder 𝒪 d)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal h = (μ : ℚ))
    (z : UpperHalfPlane) :
    let e₀ := Classical.choice hindef.1
    let n₁ := (g, carayolCanonZ hindef d (e₀ := e₀) g z)
    let n₂ := (g * h, carayolCanonZ hindef d (e₀ := e₀) (g * h) z)
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g * h)
    let Φ := carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z
    (∀ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ n₁.2,
      Φ l ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₂ n₂.2) ∧
    (∀ u v, pkg.B_f n₂ (Φ u) (Φ v) = (μ : ℂ) * pkg.B_f n₁ u v) ∧
    (∀ u, (carayolRescaledAction (pkg.hact n₂) (pkg.hodd n₂)).multiplier (Φ u) =
      ((carayolRescaledAction (pkg.hact n₁) (pkg.hodd n₁)).multiplier u) ^ μ) :=
  carayolSimilTorusIso_pullForm_and_multiplier_of_stab (pkg := pkg) g h
    (fun _ hu ↦ carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hu hh_int)
    hμ_pos hμ_scale z

end TorusModelAndArc

end Lib.HilbertGalois.Carayol
