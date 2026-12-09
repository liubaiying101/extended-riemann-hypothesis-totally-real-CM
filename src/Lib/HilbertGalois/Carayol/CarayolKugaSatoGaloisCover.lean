module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpecAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepSurj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisNeat
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Deep Galois cover (`IsGaloisCovering`)

Proves:
1. `CarayolLevelCoverDatum.deepFibrePowerPerm` & `deepDatumPt_comp_perm`: algebraic permutation of
   the `T_M`-torsion factors matching `pt ↦ pt.act κ⁻¹.1`.
2. `carayolDeepGraphClosure_point_eq_iff`: exact `N`-orbit equivalence on `CarayolDeepGraphClosure`.
3. `carayolDeepGraphClosure_deckHom` & `carayolDeepGraphClosure_isGaloisCovering`:
   `New.Variety.IsGaloisCovering` for `Δ = 𝒦 ⧸ N` using `carayol_free_of_neatLevel`.
4. `carayolLevelCover_splitCoverGeom_uncond`: per-generator `CarayolSimilSplitCoverGeom`
   on `CarayolDeepGraphClosure` at any good split place `w`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DeepGaloisCover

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

/-- Algebraic automorphism of `L.deepFibrePower ν hM` permuting `T_M`-factors by `(perm κ)⁻¹`. -/
def CarayolLevelCoverDatum.deepFibrePowerPerm (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (κ : 𝒦) :
    L.deepFibrePower ν hM ⟶ L.deepFibrePower ν hM :=
  letI := pkg.hfinJ; letI := pkg.hModI
  letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let X_Y := L.toThetaFamily
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let σ : Equiv.Perm T_M := (carayolDeepPermHom 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM κ)⁻¹
  let p_perm : X_Y.fibrePower (T_M ⊕ Fin ν) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Limits.Pi.lift fun
      | Sum.inl t => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl (σ t))
      | Sum.inr i => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)
  (Over.map L.G_Y.base.hom).map p_perm

/-- `L.deepDatumPt` intertwines `deepFibrePowerPerm κ` with right translation `pt.act κ⁻¹.1`. -/
lemma CarayolLevelCoverDatum.deepDatumPt_comp_perm (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν) :
    L.deepDatumPt hR_alg ν hM pt ≫ L.deepFibrePowerPerm ν hM κ =
      L.deepDatumPt hR_alg ν hM (pt.act κ⁻¹.1) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let E := cmCompositum F d; let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let σ : Equiv.Perm T_M := (carayolDeepPermHom 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM κ)⁻¹
  let n₁ := (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z)
  let n₂ := (pt.g * κ⁻¹.1, carayolCanonZ hindef d (e₀ := e₀) (pt.g * κ⁻¹.1) pt.z)
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt.g
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (pt.g * κ⁻¹.1)
  have hz1 : carayolSimilActUHP τ₀ hindef.1 1 pt.z = pt.z := carayolSimilActUHP_one τ₀ hindef.1 d pt.z
  have hg1 : carayolSimilDiagEmb (1 : carayolSimilRatPos D d) * pt.g * κ⁻¹.1 = pt.g * κ⁻¹.1 := by
    rw [map_one, one_mul]
  have hbase : L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) :=
    (L.h_orbit_iff pt.z pt.z pt.g (pt.g * κ⁻¹.1)).mp ⟨1, κ⁻¹, hz1, hg1⟩
  apply Over.OverMorphism.ext
  let p_perm : X_Y.fibrePower (T_M ⊕ Fin ν) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Limits.Pi.lift fun
      | Sum.inl t => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl (σ t))
      | Sum.inr i => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)
  let p₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Over.homMk ((L.deepDatumPt hR_alg ν hM pt).left ≫ p_perm.left)
      (by rw [Category.assoc, p_perm.w]; exact (Over.w (Limits.Pi.lift _)).trans hbase)
  let p₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Over.homMk (L.deepDatumPt hR_alg ν hM (pt.act κ⁻¹.1)).left (Over.w (Limits.Pi.lift _))
  change p₁.left = p₂.left
  refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun j ↦ Over.OverMorphism.ext ?_)
  have hpi_perm (u : T_M ⊕ Fin ν) :
      p₁.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) u).left =
        (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total)
          (match u with | Sum.inl t => Sum.inl (σ t) | Sum.inr i => Sum.inr i)).left := by
    change ((L.deepDatumPt hR_alg ν hM pt).left ≫ p_perm.left) ≫ _ = _
    rw [Category.assoc, ← Over.comp_left]
    cases u <;> exact congrArg ((L.deepDatumPt hR_alg ν hM pt).left ≫ ·)
      (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π _ _))
  cases j with
  | inl t =>
    change p₁.left ≫ _ = p₂.left ≫ _
    rw [hpi_perm (Sum.inl t)]
    have hl₁ : (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl (σ t))).left =
        (L.e_Y n₁ (carayolBetaPeriodMap f₁ n₁.2 (carayolDeepTorsionApprox pkg M pt.g (σ t)))).left :=
      congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl (σ t)))
    have hl₂ : p₂.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)).left =
        (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 (carayolDeepTorsionApprox pkg M (pt.g * κ⁻¹.1) t))).left :=
      congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t))
    rw [hl₁, hl₂]
    have he := (L.e_Y_eq_of_simil (γ := 1) (k := κ⁻¹) hz1 hg1
      (carayolBetaPeriodMap f₁ n₁.2 (carayolDeepTorsionApprox pkg M pt.g (σ t)))).2
    have hmap := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d pt.g (pt.g * κ⁻¹.1) 1 pt.z
      (carayolDeepTorsionApprox pkg M pt.g (σ t))
    dsimp only at hmap; rw [hz1] at hmap; rw [he, hmap]
    let y₁ := carayolDeepTorsionApprox pkg M pt.g (σ t) * ((1 : carayolSimilRatPos D d).1⁻¹ : _).val
    let y₂ := carayolDeepTorsionApprox pkg M (pt.g * κ⁻¹.1) t
    have h1 : L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₁ - carayolBetaPeriodMap f₂ n₂.2 y₂) = 0 := by
      rw [L.e_Y_ker, show carayolBetaPeriodMap f₂ n₂.2 y₁ - carayolBetaPeriodMap f₂ n₂.2 y₂ =
        carayolBetaPeriodMap f₂ n₂.2 (y₁ - y₂) from ((carayolBetaPeriodLin' hindef d f₂ n₂.2).map_sub y₁ y₂).symm]
      have hL_eq : carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₂ n₂.2 =
          (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f₂.x).map
            ((carayolBetaPeriodLin' hindef d f₂ n₂.2).restrictScalars ℤ) := by
        dsimp [carayolBetaPeriodLattice]
        rw [show carayolBetaPeriodMap f₂ n₂.2 = ⇑((carayolBetaPeriodLin' hindef d f₂ n₂.2).restrictScalars ℤ) from rfl,
          ← Submodule.map_span, Submodule.span_eq]
      rw [hL_eq, Submodule.mem_map]
      refine ⟨y₁ - y₂, ?_, rfl⟩
      have hfx : f₂.x.val = (pt.g * κ⁻¹.1).val.val := carayolAdelicAlg_ext fun w ↦ by
        dsimp only [f₂, carayolSignedFrameMulSimil, carayolSignedFrameOne]
        simp only [one_mul]
      change carayolDiagEmbE D E (y₁ - y₂) * f₂.x.val ∈ ℳ; rw [hfx]
      have hperm_mem : carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M (σ t) * (κ.1⁻¹ : _).val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
        have hkill : (M : ℕ) • (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M (σ t) * (κ.1⁻¹ : _).val.val) ∈ ℳ := by
          rw [← smul_mul_assoc]; refine (κ⁻¹.2.1.2.1 _ ?_).1
          rw [carayolDeepTorsionAdele, nsmul_inv_adelic hM]
          have ht2 : carayolDiagEmbE D E (σ t).out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := (σ t).out.2
          simpa using ht2
        have hs := (carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM hkill).choose_spec.1
        have hch : (carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM hkill).choose = t := by
          change (carayolDeepPermHom 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
            (m_b := pkg.r ^ pkg.i_cut) (a := a) hM κ) (σ t) = t
          exact Equiv.apply_symm_apply _ t
        simpa [hch] using hs
      have hdecomp : carayolDiagEmbE D E (y₁ - y₂) * (pt.g * κ⁻¹.1).val.val =
          (carayolDiagEmbE D E (carayolDeepTorsionApprox pkg M pt.g (σ t)) * pt.g.val.val -
            carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M (σ t)) * (κ.1⁻¹ : _).val.val +
          (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M (σ t) * (κ.1⁻¹ : _).val.val -
            carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) -
          (carayolDiagEmbE D E (carayolDeepTorsionApprox pkg M (pt.g * κ⁻¹.1) t) * (pt.g * κ⁻¹.1).val.val -
            carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) := by
        refine carayolAdelicAlg_ext fun w ↦ ?_
        have hy1 : y₁ = carayolDeepTorsionApprox pkg M pt.g (σ t) := by
          dsimp only [y₁]; change _ * (1 : carayolAlg D E) = _; exact mul_one _
        have hgk : (pt.g * κ⁻¹.1).val.val = pt.g.val.val * (κ.1⁻¹ : _).val.val := rfl
        rw [hy1]; simp only [y₂, RingHom.map_sub, RingHom.map_add, RingHom.map_mul, sub_mul, mul_assoc, hgk]
        abel
      rw [hdecomp]
      exact (ℳ).sub_mem ((ℳ).add_mem (κ⁻¹.2.1.2.1 _ (carayolDeepTorsionApprox_spec (pkg := pkg) M pt.g (σ t))).1
        hperm_mem) (carayolDeepTorsionApprox_spec (pkg := pkg) M (pt.g * κ⁻¹.1) t)
    rw [map_sub, sub_eq_zero] at h1
    exact congrArg CommaMorphism.left h1
  | inr i =>
    change p₁.left ≫ _ = p₂.left ≫ _
    rw [hpi_perm (Sum.inr i)]
    have hl₁ : (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left =
        (L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))).left :=
      congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))
    have hl₂ : p₂.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left =
        (L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d (pt.g * κ⁻¹.1) pt.z (pt.marked i))).left :=
      congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))
    rw [hl₁, hl₂]
    have he := (L.e_Y_eq_of_simil (γ := 1) (k := κ⁻¹) hz1 hg1
      (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))).2
    have hcomp := carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d pt.g (pt.g * κ⁻¹.1) 1 pt.z (pt.marked i)
    rw [hz1, carayolCanonRightMul_one] at hcomp; rw [he, hcomp]

private lemma canonPeriodLattice_le_mul' (g t : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (ht : ∀ u ∈ ℳ, u * t.val.val ∈ ℳ) :
    carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b g z ≤
      carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b (g * t) z := by
  dsimp only [carayolCanonPeriodLattice]
  refine Submodule.span_mono (Set.image_mono fun y hy ↦ ?_)
  have hy' : carayolDiagEmbE D (cmCompositum F d) y *
      ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.val).val ∈ ℳ := hy
  change carayolDiagEmbE D (cmCompositum F d) y *
    ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * t).val).val ∈ ℳ
  have heq : carayolDiagEmbE D (cmCompositum F d) y *
      ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * t).val).val =
      (carayolDiagEmbE D (cmCompositum F d) y *
        ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.val).val) * t.val.val :=
    carayolAdelicAlg_ext fun w ↦ by
      simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
  rw [heq]; exact ht _ hy'

/-- Exact `N`-orbit equivalence for `C.point` on `CarayolDeepGraphClosure`. -/
theorem carayolDeepGraphClosure_point_eq_iff (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (hγ_stab : ∀ j, ∀ u ∈ ℳ, u * (γ j).val.val ∈ ℳ)
    (hN_deep : ∀ j, ∀ n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM, (γ j)⁻¹ * n.1 * γ j ∈ 𝒦)
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ)
    (x y : CarayolSimilModuliPoint F D d ν) :
    C.point x = C.point y ↔ L.deepDatumPt hR_alg ν hM x = L.deepDatumPt hR_alg ν hM y := by
  constructor
  · intro h
    have h1 := congrArg (· ≫ C.proj none) h
    rw [C.point_comp_proj, C.point_comp_proj] at h1
    exact h1
  · intro h
    obtain ⟨γ₀, ⟨n, hn⟩, hz, hg, hm⟩ := (L.deepDatumPt_eq_iff hR_alg ν hM x y).1 h
    refine C.hom_ext fun o ↦ ?_
    rw [C.point_comp_proj, C.point_comp_proj]
    cases o with
    | none => exact h
    | some j =>
      refine (L.datumPt_eq_iff hR_alg _ _).2 ⟨γ₀, ⟨(γ j)⁻¹ * n.1 * γ j, hN_deep j n hn⟩, hz, ?_,
        fun i ↦ canonPeriodLattice_le_mul' y.g (γ j) y.z (hγ_stab j) (hm i)⟩
      change carayolSimilDiagEmb γ₀ * (x.g * γ j) * ((γ j)⁻¹ * n.1 * γ j) = y.g * γ j
      calc carayolSimilDiagEmb γ₀ * (x.g * γ j) * ((γ j)⁻¹ * n.1 * γ j)
          = (carayolSimilDiagEmb γ₀ * x.g) * (γ j * (γ j)⁻¹ * n.1) * γ j := by simp only [mul_assoc]
        _ = (carayolSimilDiagEmb γ₀ * x.g * n.1) * γ j := by rw [mul_inv_cancel, one_mul]
        _ = y.g * γ j := by rw [hg]

attribute [local instance] finite_quot_carayolDeepSubgroup

/-- **Unconditional deep Galois covering** (`New.Variety.IsGaloisCovering`) for `Δ = 𝒦 ⧸ N` on
`CarayolDeepGraphClosure` with tower legs `carayolSimilTowerPairs 𝒦 N γ₀`. -/
theorem carayolDeepGraphClosure_isGaloisCovering (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {I₀ : Type} [Finite I₀] {γ₀ : I₀ → carayolSimilAdelic D d}
    (hγ₀_stab : ∀ i, ∀ u ∈ ℳ, u * (γ₀ i).val.val ∈ ℳ)
    (hγ₀_scale : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀ i) = (μ : ℚ))
    (hN_le : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM ≤ carayolLegCore 𝒦 γ₀)
    (C : CarayolDeepGraphClosure L hR_alg ν hM (carayolSimilTowerPairs 𝒦
      (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM) γ₀)) :
    let N := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM
    letI : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM
    ∃ deck : (FiniteGrp.of (𝒦 ⧸ N)).toGrp →* CategoryTheory.End C.scheme,
      (∀ (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν), C.point pt ≫ (deck ⟦κ⟧).asHom = C.point (pt.act κ⁻¹.1)) ∧
      New.Variety.IsGaloisCovering (C.proj none ≫ L.deepToKugaSato ν hM) deck := by
  let N := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM
  let _ : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM
  let _ : N.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM
  let γ := carayolSimilTowerPairs 𝒦 N γ₀
  have hγ_stab (j : (𝒦 ⧸ N) × I₀) (u : carayolAdelicAlg D _) (hu : u ∈ ℳ) : u * (γ j).val.val ∈ ℳ := by
    have heq : u * (γ j).val.val = (u * j.1.out.1.val.val) * (γ₀ j.2).val.val := carayolAdelicAlg_ext fun w ↦ by
      simp only [γ, carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
    rw [heq]; exact hγ₀_stab j.2 _ (j.1.out.2.1.2.1 u hu).1
  have hγ_scale (j : (𝒦 ⧸ N) × I₀) : ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ j) = (μ : ℚ) := by
    obtain ⟨μ, hμ, hs⟩ := hγ₀_scale j.2; refine ⟨μ, hμ, ?_⟩; dsimp only [γ, carayolSimilTowerPairs]
    rw [carayolSimilScaleVal_mul, j.1.out.2.1.1, one_mul, hs]
  have hN_deep (j : (𝒦 ⧸ N) × I₀) (n : 𝒦) (hn : n ∈ N) : (γ j)⁻¹ * n.1 * γ j ∈ 𝒦 := by
    have hγj : γ j = j.1.out.1 * γ₀ j.2 := rfl
    have hn' : ∀ (q : 𝒦) (i : I₀), (q.1 * γ₀ i)⁻¹ * n.1 * (q.1 * γ₀ i) ∈ 𝒦 := hN_le hn
    rw [hγj]; exact hn' j.1.out j.2
  have h_stab (pt : CarayolSimilModuliPoint F D d ν) {κ : 𝒦} :
      L.datumPt hR_alg ν (pt.act κ.1) = L.datumPt hR_alg ν pt := L.datumPt_act_mem_KY hR_alg pt κ.2
  have h_deep (pt : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : 𝒦} (hn : n ∈ N) :
      L.datumPt hR_alg ν (pt.act (n.1 * γ₀ i)) = L.datumPt hR_alg ν (pt.act (γ₀ i)) :=
    carayolSimil_deep_of_legCore h_stab pt i (hN_le hn)
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  have _ : Countable 𝓡 := Subtype.countable
  have hlift (κ : 𝒦) : ∃ f : C.scheme ⟶ C.scheme, ∀ pt, C.point pt ≫ f = C.point (pt.act κ⁻¹.1) := by
    obtain ⟨f, -, hf⟩ := C.exists_lift (fun pt ↦ pt.act κ⁻¹.1) (fun o ↦ match o with
      | none => (C.proj none : C.scheme ⟶ L.deepFibrePower ν hM) ≫ L.deepFibrePowerPerm ν hM κ
      | some (q, i) => C.proj (some ((κ⁻¹ : 𝒦 ⧸ N) * q, i))) fun pt o ↦ by
      cases o with
      | none =>
        let proj_none : C.scheme ⟶ L.deepFibrePower ν hM := C.proj none
        change C.point pt ≫ proj_none ≫ L.deepFibrePowerPerm ν hM κ =
          L.deepDatumPt hR_alg ν hM (pt.act κ⁻¹.1)
        rw [← Category.assoc]
        exact (congrArg (· ≫ L.deepFibrePowerPerm ν hM κ) (C.point_comp_proj pt none)).trans
          (L.deepDatumPt_comp_perm hR_alg ν hM κ pt)
      | some qi =>
        rcases qi with ⟨q, i⟩
        have hcomp : (C.point pt ≫ C.proj (some ((κ⁻¹ : 𝒦 ⧸ N) * q, i)) :
            New.specOver 𝓡 ℂ ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) =
            L.datumPt hR_alg ν (pt.act (γ ((κ⁻¹ : 𝒦 ⧸ N) * q, i))) :=
          C.point_comp_proj pt (some ((κ⁻¹ : 𝒦 ⧸ N) * q, i))
        change (C.point pt ≫ C.proj (some ((κ⁻¹ : 𝒦 ⧸ N) * q, i)) :
            New.specOver 𝓡 ℂ ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) =
          L.datumPt hR_alg ν ((pt.act κ⁻¹.1).act (γ (q, i)))
        rw [hcomp]; dsimp only [γ, carayolSimilTowerPairs]
        have hq : ((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹ ∈ N := by
          have heq : (⟦((κ⁻¹ : 𝒦 ⧸ N) * q).out⟧ : 𝒦 ⧸ N) = ⟦κ⁻¹ * q.out⟧ := by
            rw [Quotient.out_eq]; conv_lhs => rw [← Quotient.out_eq q]
            rw [← QuotientGroup.mk_inv, show ⟦q.out⟧ = (q.out : 𝒦 ⧸ N) from rfl, ← QuotientGroup.mk_mul]
          have hinv := N.inv_mem (QuotientGroup.eq.mp heq)
          rw [_root_.mul_inv_rev, inv_inv] at hinv
          exact (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM).mem_comm hinv
        have hmul : ((κ⁻¹ : 𝒦 ⧸ N) * q).out.1 * γ₀ i =
            (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹).1 * (κ⁻¹.1 * (q.out.1 * γ₀ i)) := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc (((κ⁻¹ : 𝒦 ⧸ N) * q).out.1),
            ← mul_assoc (κ⁻¹.1) q.out.1 (γ₀ i), inv_mul_cancel_left]
        rw [CarayolSimilModuliPoint.act_mul, hmul, ← CarayolSimilModuliPoint.act_mul]
        have hn' := (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM).conj_mem _ hq κ
        have hmul2 : (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹).1 * κ⁻¹.1 =
            κ⁻¹.1 * (κ * (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹) * κ⁻¹).1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
        rw [CarayolSimilModuliPoint.act_mul, ← mul_assoc _ κ⁻¹.1, hmul2, mul_assoc κ⁻¹.1,
          ← CarayolSimilModuliPoint.act_mul, ← CarayolSimilModuliPoint.act_mul]
        have hq2 := (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM).conj_mem _ hn' q.out⁻¹
        rw [inv_inv] at hq2
        have hmul3 : (κ * (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹) * κ⁻¹).1 * q.out.1 =
            q.out.1 * (q.out⁻¹ * (κ * (((κ⁻¹ : 𝒦 ⧸ N) * q).out * (κ⁻¹ * q.out)⁻¹) * κ⁻¹) * q.out).1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
        rw [CarayolSimilModuliPoint.act_mul, ← mul_assoc _ q.out.1, hmul3, mul_assoc q.out.1,
          ← CarayolSimilModuliPoint.act_mul, h_deep _ i hq2, ← CarayolSimilModuliPoint.act_mul,
          ← CarayolSimilModuliPoint.act_mul]
    exact ⟨f, hf⟩
  choose lift_fn hlift_fn using hlift
  let deck : (FiniteGrp.of (𝒦 ⧸ N)).toGrp →* CategoryTheory.End C.scheme :=
    QuotientGroup.lift N
      { toFun := fun κ ↦ CategoryTheory.End.of (lift_fn κ)
        map_one' := CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
          change C.point pt ≫ lift_fn 1 = C.point pt ≫ 𝟙 _
          rw [hlift_fn 1 pt, inv_one, Subgroup.coe_one, CarayolSimilModuliPoint.act_one, Category.comp_id])
        map_mul' := fun κ₁ κ₂ ↦ CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
          change C.point pt ≫ lift_fn (κ₁ * κ₂) = C.point pt ≫ lift_fn κ₂ ≫ lift_fn κ₁
          rw [hlift_fn (κ₁ * κ₂) pt, ← Category.assoc, hlift_fn κ₂ pt, hlift_fn κ₁ _,
            CarayolSimilModuliPoint.act_mul, _root_.mul_inv_rev, Subgroup.coe_mul]) }
      fun κ hκ ↦ CategoryTheory.End.ext (C.isSeparatingFamily.hom_ext fun pt ↦ by
        change C.point pt ≫ lift_fn κ = C.point pt ≫ 𝟙 _
        rw [hlift_fn κ pt, Category.comp_id, carayolDeepGraphClosure_point_eq_iff L hR_alg ν hM hγ_stab hN_deep C]
        refine (L.deepDatumPt_eq_iff hR_alg ν hM _ _).2 ⟨1, ⟨κ, hκ⟩,
          carayolSimilActUHP_one τ₀ hindef.1 d pt.z, ?_, fun i ↦ by
            simp [CarayolSimilModuliPoint.act, carayolCanonRightMul_one]⟩
        change carayolSimilDiagEmb 1 * (pt.g * κ⁻¹.1) * κ.1 = pt.g
        rw [map_one, one_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one])
  have hdeck (κ : 𝒦) (pt : CarayolSimilModuliPoint F D d ν) :
      C.point pt ≫ (deck ⟦κ⟧).asHom = C.point (pt.act κ⁻¹.1) := hlift_fn κ pt
  let proj_none : C.scheme ⟶ L.deepFibrePower ν hM := C.proj none
  let π_deep : C.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν := proj_none ≫ L.deepToKugaSato ν hM
  have hπ_pt (pt : CarayolSimilModuliPoint F D d ν) : C.point pt ≫ π_deep = L.datumPt hR_alg ν pt := by
    dsimp only [π_deep]; rw [← Category.assoc]
    exact (congrArg (· ≫ L.deepToKugaSato ν hM) (C.point_comp_proj pt none)).trans
      (L.deepDatumPt_comp_toKugaSato hR_alg ν hM pt)
  have h_surj := carayolDeepGraphClosure_point_surjective hF2 L hR_alg ν hM hK_open hα_unit hγ_stab hγ_scale C
  have hinj_alg : ∀ (k : Type) [Field k] [CharZero k] (f : 𝓡 →+* k), Function.Injective f := fun k _ _ f ↦ by
    let _ : Algebra 𝓡 k := f.toAlgebra
    exact ((Algebra.IsAlgebraic.trans ℤ (𝓞 (cmCompositum F d)) (cmCompositum F d)).tower_bot_of_injective
      Subtype.val_injective).injective_tower_top 𝓡 Int.cast_injective
  refine ⟨deck, hdeck, New.Variety.isGaloisCovering_of_complex_points (R := CommRingCat.of 𝓡) hinj_alg ?_ ?_ ?_⟩
  · refine Quotient.ind fun κ ↦ C.isSeparatingFamily.hom_ext fun pt ↦ ?_
    rw [← Category.assoc, hdeck κ pt]
    change C.point (pt.act κ⁻¹.1) ≫ π_deep = C.point pt ≫ π_deep; rw [hπ_pt, hπ_pt]; exact h_stab pt (κ := κ⁻¹)
  · exact (L.datumPt_isDenseFamily hR_alg ν).surjective _ _ fun pt ↦ congrArg (·.left) (hπ_pt pt)
  · refine h_surj.forall₂.2 fun x y h ↦ ?_
    change C.point x ≫ π_deep = C.point y ≫ π_deep at h; rw [hπ_pt, hπ_pt] at h
    obtain ⟨γ₀, k, hz, hg, hm⟩ := (L.datumPt_eq_iff hR_alg x y).1 h
    have hact_eq : C.point (x.act k.1) = C.point y := by
      rw [carayolDeepGraphClosure_point_eq_iff L hR_alg ν hM hγ_stab hN_deep C, L.deepDatumPt_eq_iff hR_alg ν hM]
      refine ⟨γ₀, 1, hz, ?_, fun i ↦ hm i⟩
      change carayolSimilDiagEmb γ₀ * (x.g * k.1) * 1 = y.g; rw [mul_one, ← hg, mul_assoc]
    refine ⟨⟦k⁻¹⟧, (hdeck k⁻¹ x).trans (by rw [inv_inv]; exact hact_eq), Quotient.ind fun κ' hκ' ↦ ?_⟩
    dsimp only at hκ'; rw [hdeck κ' x] at hκ'
    have hdeep_eq := (carayolDeepGraphClosure_point_eq_iff L hR_alg ν hM hγ_stab hN_deep C _ _).1 (hκ'.trans hact_eq.symm)
    obtain ⟨γ₁, ⟨n, hn⟩, hz₁, hg₁, -⟩ := (L.deepDatumPt_eq_iff hR_alg ν hM _ _).1 hdeep_eq
    have hγ₁_K : x.g⁻¹ * carayolSimilDiagEmb γ₁ * x.g ∈ 𝒦 := by
      have heq : x.g⁻¹ * carayolSimilDiagEmb γ₁ * x.g = (k * n⁻¹ * κ').1 := by
        have h1 : carayolSimilDiagEmb γ₁ * (x.g * κ'⁻¹.1) * n.1 = x.g * k.1 := hg₁
        have h2 : carayolSimilDiagEmb γ₁ * x.g = x.g * k.1 * n.1⁻¹ * κ'.1 := by
          rw [← h1, show (κ'⁻¹ : 𝒦).1 = (κ'.1)⁻¹ from rfl]; simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
        rw [mul_assoc, h2]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
      rw [heq]; exact (k * n⁻¹ * κ').2
    have hγ₁_one : γ₁ = 1 := carayol_free_of_neatLevel hindef 𝒪 hNeat x.g γ₁ x.z hγ₁_K hz₁
    rw [hγ₁_one, map_one, one_mul] at hg₁
    have hkn : κ'⁻¹.1 * n.1 = k.1 := mul_left_cancel (by rw [← mul_assoc]; exact hg₁)
    change (⟦κ'⟧ : 𝒦 ⧸ N) = ⟦k⁻¹⟧; rw [QuotientGroup.eq]
    have hmem : κ'⁻¹ * k⁻¹ = k * n⁻¹ * k⁻¹ := Subtype.ext <| by
      change (κ'⁻¹ : 𝒦).1 * (k⁻¹ : 𝒦).1 = k.1 * n.1⁻¹ * (k⁻¹ : 𝒦).1; rw [eq_mul_inv_of_mul_eq hkn]
    exact hmem ▸ (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM).conj_mem _ (N.inv_mem hn) k

end DeepGaloisCover

end Lib.HilbertGalois.Carayol
