module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
import Lib.HilbertGalois.Carayol.CarayolLevelCoverFiberInv
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Orbit Equivalence, `K_Y`-Invariance, `actCM` & Density of `datumPt`

Proves the four core properties of `CarayolLevelCoverDatum.datumPt`:
1. `datumPt_eq_iff`: exact orbit characterization modulo `G'(ℚ)⁺`, `K_Y`, and the canonical
   period lattice `carayolCanonPeriodLattice`.
2. `datumPt_act_mem_KY`: `K_Y`-invariance `L.datumPt ν (pt.act k) = L.datumPt ν pt`.
3. `datumPt_actCM`: compatibility with `carayolSimilKugaSatoMulMap` (`2 * α i` multipliers).
4. `datumPt_isDenseFamily`: `New.IsDenseFamily fun pt ↦ (L.datumPt ν pt).left`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DatumPtProperties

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

lemma CarayolLevelCoverDatum.e_Y_smul (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n : carayolSimilAdelic D d × UpperHalfPlane) (c : 𝓞 (cmCompositum F d))
    (u : carayolTangentSpace F) :
    c • L.e_Y n u = L.e_Y n (carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let eIso : (Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n))) ≅
      Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) :=
    Over.isoMk (Iso.refl _) (by simpa [Over.map] using (L.hπ_pts n).symm)
  apply L.h_gbc.pointEquiv.injective
  rw [map_smul]
  have h1 (v : carayolTangentSpace F) :
      L.h_gbc.pointEquiv (L.e_Y n v) = eIso.hom ≫ pkg.e (pkg.hκ.symm.mp n) v :=
    (L.h_gbc.pointEquiv (T := Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))).apply_symm_apply _
  rw [h1 u, h1 _, ← New.ModuleObj.comp_smul]
  exact congrArg (eIso.hom ≫ ·) (by simpa using pkg.he_smul (pkg.hκ.symm.mp n) c u)

lemma CarayolLevelCoverDatum.e_Y_eq_of_simil (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {z₁ z₂ : UpperHalfPlane} {g₁ g₂ : carayolSimilAdelic D d}
    {γ : carayolSimilRatPos D d}
    {k : carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a}
    (hz : carayolSimilActUHP τ₀ hindef.1 γ z₁ = z₂)
    (hg : carayolSimilDiagEmb γ * g₁ * k.1 = g₂) (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hindef.1
    let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
    let n₂ := (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)
    L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) ∧
      (L.e_Y n₁ u).left =
        (L.e_Y n₂ (carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁ u)).left := by
  intro e₀ n₁ n₂
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have hη_Y : L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) :=
    (L.h_orbit_iff z₁ z₂ g₁ g₂).mp ⟨γ, k, hz, hg⟩
  refine ⟨hη_Y, ?_⟩
  obtain ⟨-, he_base⟩ := carayol_base_e_eq_of_simil pkg (k := ⟨k.1, k.2.1⟩) hz hg
  have h_toBase : (L.e_Y n₁ u).left ≫ L.toBaseAb.left =
      (L.e_Y n₂ (carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁ u)).left ≫ L.toBaseAb.left := by
    rw [L.e_Y_toBaseAb, L.e_Y_toBaseAb]
    exact he_base u
  have h_hom : (L.e_Y n₁ u).left ≫ L.G_Y.univAb.hom =
      (L.e_Y n₂ (carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁ u)).left ≫ L.G_Y.univAb.hom := by
    have w1 := (L.e_Y n₁ u).w; have w2 := (L.e_Y n₂ (carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁ u)).w
    exact w1.trans (hη_Y.trans w2.symm)
  exact L.h_gbc.isPullback.hom_ext h_toBase h_hom

/-- Exact orbit equivalence for `L.datumPt ν`. -/
theorem CarayolLevelCoverDatum.datumPt_eq_iff (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    {ν : ℕ} (p₁ p₂ : CarayolSimilModuliPoint F D d ν) :
    L.datumPt hR_alg ν p₁ = L.datumPt hR_alg ν p₂ ↔
      ∃ (γ : carayolSimilRatPos D d)
        (k : carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a),
        carayolSimilActUHP τ₀ hindef.1 γ p₁.z = p₂.z ∧
        carayolSimilDiagEmb γ * p₁.g * k.1 = p₂.g ∧
        ∀ i : Fin ν,
          p₂.marked i - carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i) ∈
            carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b p₂.g p₂.z := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let e₀ := Classical.choice hindef.1
  let n₁ := (p₁.g, carayolCanonZ hindef d (e₀ := e₀) p₁.g p₁.z)
  let n₂ := (p₂.g, carayolCanonZ hindef d (e₀ := e₀) p₂.g p₂.z)
  let X_Y := L.toThetaFamily
  let φ₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁)) ⟶ X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i ↦ L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked i))
  let φ₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i ↦ L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z (p₂.marked i))
  have hdatum_iff : L.datumPt hR_alg ν p₁ = L.datumPt hR_alg ν p₂ ↔
      L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) ∧
      ∀ i : Fin ν,
        (L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked i))).left =
        (L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z (p₂.marked i))).left := by
    constructor
    · intro h
      have hleft : φ₁.left = φ₂.left := by
        have h1 : φ₁.left ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left =
            φ₂.left ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left := congrArg CommaMorphism.left h
        have hinv : (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left ≫
            (carayolKugaSatoIso L.G_Y X_Y rfl ν).inv.left = 𝟙 (X_Y.fibrePower (Fin ν)).left := by
          rw [← Over.comp_left, Iso.hom_inv_id]; rfl
        calc φ₁.left = φ₁.left ≫ 𝟙 (X_Y.fibrePower (Fin ν)).left := (Category.comp_id _).symm
          _ = φ₁.left ≫ ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left ≫
              (carayolKugaSatoIso L.G_Y X_Y rfl ν).inv.left) := by rw [hinv]
          _ = φ₂.left ≫ ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left ≫
              (carayolKugaSatoIso L.G_Y X_Y rfl ν).inv.left) := by simp only [← Category.assoc, h1]
          _ = φ₂.left ≫ 𝟙 (X_Y.fibrePower (Fin ν)).left := by rw [hinv]
          _ = φ₂.left := Category.comp_id _
      have hη : L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) := by
        have w1 : φ₁.left ≫ (X_Y.fibrePower (Fin ν)).hom = L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) := φ₁.w
        have w2 : φ₂.left ≫ (X_Y.fibrePower (Fin ν)).hom = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) := φ₂.w
        rw [← w1, hleft, w2]
      refine ⟨hη, fun i ↦ ?_⟩
      have hpi := congrArg (· ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left) hleft
      have h1 : φ₁.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left =
          (L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked i))).left :=
        congrArg CommaMorphism.left (Limits.Pi.lift_comp_π
          (fun j ↦ L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked j))) i)
      have h2 : φ₂.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left =
          (L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z (p₂.marked i))).left :=
        congrArg CommaMorphism.left (Limits.Pi.lift_comp_π
          (fun j ↦ L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z (p₂.marked j))) i)
      rwa [h1, h2] at hpi
    · rintro ⟨hη, hi⟩
      apply Over.OverMorphism.ext
      change φ₁.left ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left =
        φ₂.left ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left
      congr 1
      let φ₁' : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (Fin ν) :=
        Over.homMk φ₁.left (by rw [φ₁.w, hη])
      have h_eq : φ₁' = φ₂ := Limits.Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext <| by
        change φ₁.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left =
          φ₂.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left
        have h1 := congrArg CommaMorphism.left (Limits.Pi.lift_comp_π
          (fun j ↦ L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked j))) i)
        have h2 := congrArg CommaMorphism.left (Limits.Pi.lift_comp_π
          (fun j ↦ L.e_Y n₂ (carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z (p₂.marked j))) i)
        exact h1.trans ((hi i).trans h2.symm)
      exact congrArg CommaMorphism.left h_eq
  rw [hdatum_iff]
  constructor
  · rintro ⟨hη, hi⟩
    obtain ⟨γ, k, hz, hg⟩ := (L.h_orbit_iff p₁.z p₂.z p₁.g p₂.g).mpr hη
    refine ⟨γ, k, hz, hg, fun i ↦ ?_⟩
    have hlat_iff := carayolCanonTorusIso_mem_lattice hindef 𝒪 d pkg.P_pel.α Q pkg.b p₂.g p₂.z
      (p₂.marked i - carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i))
    refine hlat_iff.mp ((L.e_Y_ker n₂ _).mp ?_)
    rw [ContinuousLinearEquiv.map_sub, map_sub, sub_eq_zero]
    apply Over.OverMorphism.ext
    have heq := (L.e_Y_eq_of_simil hz hg (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked i))).2
    rw [carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d p₁.g p₂.g γ p₁.z (p₁.marked i)] at heq
    have hcomp : carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z
        (carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i)) =
        carayolCanonTorusIso hindef hindef.1 d p₂.g (carayolSimilActUHP τ₀ hindef.1 γ p₁.z)
          (carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i)) := by rw [hz]
    rw [hcomp, ← heq, hi i]
  · rintro ⟨γ, k, hz, hg, hmark⟩
    have hη := (L.h_orbit_iff p₁.z p₂.z p₁.g p₂.g).mp ⟨γ, k, hz, hg⟩
    refine ⟨hη, fun i ↦ ?_⟩
    have heq := (L.e_Y_eq_of_simil hz hg (carayolCanonTorusIso hindef hindef.1 d p₁.g p₁.z (p₁.marked i))).2
    rw [heq, carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d p₁.g p₂.g γ p₁.z (p₁.marked i)]
    have hlat_iff := carayolCanonTorusIso_mem_lattice hindef 𝒪 d pkg.P_pel.α Q pkg.b p₂.g p₂.z
      (p₂.marked i - carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i))
    have hdiff := (L.e_Y_ker n₂ _).mpr (hlat_iff.mpr (hmark i))
    rw [ContinuousLinearEquiv.map_sub, map_sub, sub_eq_zero] at hdiff
    have hcomp : carayolCanonTorusIso hindef hindef.1 d p₂.g (carayolSimilActUHP τ₀ hindef.1 γ p₁.z)
        (carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i)) =
        carayolCanonTorusIso hindef hindef.1 d p₂.g p₂.z
          (carayolCanonRightMul hindef hindef.1 d γ p₁.z (p₁.marked i)) := by rw [hz]
    rw [hcomp]
    exact (congrArg CommaMorphism.left hdiff).symm

/-- `K_Y`-invariance of `L.datumPt ν` under right `G'(𝔸_f)`-translation. -/
theorem CarayolLevelCoverDatum.datumPt_act_mem_KY (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    {ν : ℕ} (pt : CarayolSimilModuliPoint F D d ν)
    {k : carayolSimilAdelic D d}
    (hk : k ∈ carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a) :
    L.datumPt hR_alg ν (pt.act k) = L.datumPt hR_alg ν pt := by
  symm
  rw [L.datumPt_eq_iff hR_alg]
  refine ⟨1, ⟨k, hk⟩, carayolSimilActUHP_one τ₀ hindef.1 d pt.z, by simp [CarayolSimilModuliPoint.act],
    fun i ↦ ?_⟩
  simp [CarayolSimilModuliPoint.act, carayolCanonRightMul_one]

/-- Compatibility of `L.datumPt ν` with `actCM` (`2 * α i` CM multiplication on marked vectors). -/
theorem CarayolLevelCoverDatum.datumPt_actCM (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    {ν : ℕ} (pt : CarayolSimilModuliPoint F D d ν) (α : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    L.datumPt hR_alg ν (pt.actCM τ₀ 1 α) =
      L.datumPt hR_alg ν pt ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl α := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let X_Y := L.toThetaFamily
  have hact : pt.actCM τ₀ 1 α = ⟨pt.z, pt.g, fun i ↦ carayolCMActionLin τ₀ d pt.z (2 * α i) (pt.marked i)⟩ := by
    cases pt; simp [CarayolSimilModuliPoint.actCM, CarayolSimilModuliPoint.actMarked]
  rw [hact]; ext1
  dsimp only [CarayolLevelCoverDatum.datumPt, carayolSimilKugaSatoMulMap]
  simp only [Over.homMk_left, Over.comp_left, Over.map_map_left, Category.assoc]
  have h_inv : (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left ≫
      (carayolKugaSatoIso L.G_Y X_Y rfl ν).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  rw [← Category.assoc ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left), h_inv, Category.id_comp,
    ← Category.assoc _ _ ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left), ← Over.comp_left]
  refine congrArg (· ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left)
    (congrArg Over.Hom.left (Limits.Pi.hom_ext _ _ fun i ↦ ?_))
  rw [Category.assoc]
  have h1 := Limits.Pi.lift_comp_π (fun j : Fin ν ↦
    L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) pt.g pt.z)
      (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (carayolCMActionLin τ₀ d pt.z (2 * α j) (pt.marked j)))) i
  have h2 := Limits.Pi.lift_comp_π (fun j : Fin ν ↦
    Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) j ≫ ((2 * α j) • 𝟙 X_Y.total)) i
  have h3 := Limits.Pi.lift_comp_π (fun j : Fin ν ↦
    L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) pt.g pt.z)
      (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked j))) i
  refine h1.trans ?_
  rw [h2, ← Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ ((2 * α i) • 𝟙 X_Y.total)) h3).symm
  refine Eq.trans ?_ (New.ModuleObj.comp_smul (L.e_Y _ _) (2 * α i) (𝟙 X_Y.total)).symm
  refine Eq.trans ?_ (congrArg ((2 * α i) • ·) (Category.comp_id _)).symm
  refine Eq.trans ?_ (L.e_Y_smul _ _ _).symm
  exact congrArg (L.e_Y _) (carayolCanonTorusIso_cm hindef hindef.1 d pt.g pt.z (2 * α i) (pt.marked i))

/-- Density of the complex Kuga–Sato points `L.datumPt ν` inside `Y_ν`. -/
theorem CarayolLevelCoverDatum.datumPt_isDenseFamily (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    (ν : ℕ) :
    New.IsDenseFamily fun pt : CarayolSimilModuliPoint F D d ν ↦ (L.datumPt hR_alg ν pt).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let X_Y := L.toThetaFamily
  let e₀ := Classical.choice hindef.1
  let iso_KS := carayolKugaSatoIso L.G_Y X_Y rfl ν
  let proj_base : (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left ⟶ L.G_Y.base.left :=
    (kugaSatoFiberPower L.G_Y.base.left L.G_Y.univAb ν).hom
  have _ : Smooth proj_base := kugaSatoFiberPower_smooth L.G_Y.base.left L.G_Y.univAb ν
  have hdense_base : New.IsDenseFamily L.G_Y.complexPts :=
    L.h_dense.mono (by rintro _ ⟨i, rfl⟩; exact ⟨L.hκ_Y.symm.mp (L.j_Y i), rfl⟩)
  refine hdense_base.of_fibres proj_base proj_base.isOpenMap fun n y hy ↦ ?_
  let g := (L.hκ_Y.mp n).1; let w := (L.hκ_Y.mp n).2
  let z := (carayolFrameShift hindef d (e₀ := e₀) g).1 • w
  have hw_eq : carayolCanonZ hindef d (e₀ := e₀) g z = w := by simp [carayolCanonZ, z]
  have hgw : L.hκ_Y.symm.mp (g, w) = n := by simp [g, w]
  have hL_full : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g) w) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b _ _
  have hbase_hol : New.HolomorphicAt (fun u ↦ (pkg.e (pkg.hκ.symm.mp (g, w)) u).left) 0 := by
    have hcomp := (pkg.h_hol g w).2 0 |>.comp
      (g := fun u : carayolTangentSpace F ↦ ((w : ℂ), u)) (analyticAt_const.prod analyticAt_id)
    simpa [w.im_pos, Prod.mk.eta] using hcomp
  obtain ⟨u_base, hu_exp, -⟩ := carayol_exists_uniformisation pkg.X (pkg.G.complexPts (pkg.hκ.symm.mp (g, w)))
    (pkg.e (pkg.hκ.symm.mp (g, w))) (fun v ↦ by simpa using pkg.he_ker (pkg.hκ.symm.mp (g, w)) v) hbase_hol
  have he_surj : Function.Surjective (L.e_Y (g, w)) := by
    let eIso : (Over.map L.π_base).obj (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w)))) ≅
        Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp (g, w))) :=
      Over.isoMk (Iso.refl _) (by simpa [Over.map] using (L.hπ_pts (g, w)).symm)
    let xC : CarayolThetaObject pkg.X (Spec (CommRingCat.of ℂ)) := pkg.G.complexPts (pkg.hκ.symm.mp (g, w))
    let ptEq := xC.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    intro p
    obtain ⟨v, hv⟩ := u_base.surjective (ptEq.symm (eIso.inv ≫ L.h_gbc.pointEquiv p))
    refine ⟨v, L.h_gbc.pointEquiv.injective ?_⟩
    have hv' : u_base.expMap v = ptEq.symm (pkg.e (pkg.hκ.symm.mp (g, w)) v) := DFunLike.congr_fun hu_exp v
    have hp_eq : pkg.e (pkg.hκ.symm.mp (g, w)) v = eIso.inv ≫ L.h_gbc.pointEquiv p :=
      ptEq.symm.injective (hv'.symm.trans hv)
    have h_eY : L.h_gbc.pointEquiv (L.e_Y (g, w) v) = eIso.hom ≫ pkg.e (pkg.hκ.symm.mp (g, w)) v :=
      (L.h_gbc.pointEquiv (T := Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w))))).apply_symm_apply _
    rw [h_eY, hp_eq, ← Category.assoc, eIso.hom_inv_id, Category.id_comp]
  have hiso_w : iso_KS.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom = proj_base :=
    (carayolFibrePowerIso L.G_Y.base.left rfl ν).inv.w
  let y_fp : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w))) ⟶ X_Y.fibrePower (Fin ν) :=
    Over.homMk (y ≫ iso_KS.inv.left) (by
      rw [Category.assoc, hiso_w]; exact hy.trans (congrArg L.G_Y.complexPts hgw.symm))
  choose v hv using fun i : Fin ν ↦ he_surj (y_fp ≫ Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i)
  let u : Fin ν → carayolTangentSpace F := fun i ↦
    (carayolCanonTorusIso hindef hindef.1 d g z).symm (v i)
  refine ⟨⟨z, g, u⟩, ?_⟩
  have hfp_eq : (Limits.Pi.lift fun i ↦ L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z)
      (carayolCanonTorusIso hindef hindef.1 d g z (u i))).left = y ≫ iso_KS.inv.left := by
    have h1 : (Limits.Pi.lift fun i ↦ L.e_Y (g, w) (v i)) = y_fp :=
      Limits.Pi.hom_ext _ _ fun i ↦ (Limits.Pi.lift_comp_π (fun j ↦ L.e_Y (g, w) (v j)) i).trans (hv i)
    have h2 : ∀ (w' : UpperHalfPlane), w' = w →
        (Limits.Pi.lift fun i ↦ L.e_Y (g, w') (v i)).left =
          (Limits.Pi.lift fun i ↦ L.e_Y (g, w) (v i)).left := fun _ hww ↦ by subst hww; rfl
    have h3 : (fun i ↦ L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z)
        (carayolCanonTorusIso hindef hindef.1 d g z (u i))) =
        (fun i ↦ L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z) (v i)) :=
      funext fun i ↦ congrArg _ ((carayolCanonTorusIso hindef hindef.1 d g z).apply_symm_apply _)
    rw [h3, h2 _ hw_eq]
    exact congrArg CommaMorphism.left h1
  change (Limits.Pi.lift fun i ↦ L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z)
    (carayolCanonTorusIso hindef hindef.1 d g z (u i))).left ≫ iso_KS.hom.left = y
  have hinv_hom : iso_KS.inv.left ≫ iso_KS.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  rw [hfp_eq]
  exact (Category.assoc y iso_KS.inv.left iso_KS.hom.left).trans
    ((congrArg (y ≫ ·) hinv_hom).trans (Category.comp_id y))

end DatumPtProperties

end Lib.HilbertGalois.Carayol
