module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisAux
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolAux
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux

/-!
# Deep Torsion Datum Point (`L.deepDatumPt`)

Defines `L.deepFibrePower ν M hM`, `L.deepDatumPt`, `L.deepToKugaSato`, and proves:
1. `deepDatumPt_eq_iff`: exact orbit characterization cutting out `carayolDeepSubgroup ... hM`.
2. `deepFibrePower_proper_and_proj`: properness and projectivity over `Spec 𝓡` (without inverting `M`).
3. `carayolLevelCover_deepDatumPt_holomorphicAt`: joint holomorphy on `ℍ × V^ν`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane Filter Topology
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F}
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

/-- Chosen rational approximation `y_t(g) ∈ B` to `carayolDeepTorsionAdele M t` in frame `f_g`. -/
def carayolDeepTorsionApprox (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad) (M : ℕ)
    (g : carayolSimilAdelic D d) (t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M) :
    carayolAlg D (cmCompositum F d) :=
  (exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b
    (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g)
    (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t)).choose

lemma carayolDeepTorsionApprox_spec (M : ℕ)
    (g : carayolSimilAdelic D d) (t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M) :
    carayolDiagEmbE D (cmCompositum F d) (carayolDeepTorsionApprox pkg M g t) * g.val.val -
      carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
  let y := carayolDeepTorsionApprox pkg M g t
  have h : carayolDiagEmbE D (cmCompositum F d) y *
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val -
      carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ :=
    (exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g)
      (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t)).choose_spec
  have heq : carayolDiagEmbE D (cmCompositum F d) y * g.val.val -
      carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t =
      carayolDiagEmbE D (cmCompositum F d) y *
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val -
      carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t :=
    carayolAdelicAlg_ext fun w ↦ by
      dsimp only [carayolSignedFrameMulSimil, carayolSignedFrameOne]
      simp only [RingHom.map_sub, RingHom.map_mul, one_mul]
  exact heq.symm ▸ h

/-- Target scheme `(Over.map L.G_Y.base.hom).obj (X_Y.fibrePower (T_M ⊕ Fin ν))` over `Spec 𝓡`. -/
abbrev CarayolLevelCoverDatum.deepFibrePower (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) : Over (Spec (CommRingCat.of 𝓡)) :=
  letI := pkg.hfinJ; letI := pkg.hModI
  letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  (Over.map L.G_Y.base.hom).obj
    (L.toThetaFamily.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν))

/-- Deep `M`-torsion datum point into `L.deepFibrePower ν hM` over `Spec 𝓡`. -/
def CarayolLevelCoverDatum.deepDatumPt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν) :
    New.specOver 𝓡 ℂ ⟶ L.deepFibrePower ν hM :=
  letI := pkg.hfinJ; letI := pkg.hModI
  letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let e₀ := Classical.choice hindef.1
  let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
  let f_g := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt.g
  let X_Y := L.toThetaFamily
  let φ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶
      X_Y.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν) :=
    Limits.Pi.lift fun
      | Sum.inl t => (L.e_Y (pt.g, z') (carayolBetaPeriodMap f_g z' (carayolDeepTorsionApprox pkg M pt.g t)) :
          Over.mk _ ⟶ X_Y.total)
      | Sum.inr i => (L.e_Y (pt.g, z') (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i)) :
          Over.mk _ ⟶ X_Y.total)
  Over.homMk φ.left (by
    change φ.left ≫ (X_Y.fibrePower _).hom ≫ L.G_Y.base.hom = _
    rw [← Category.assoc, φ.w]
    exact (L.h_over _).trans (by simp [New.specOver, hR_alg]))

/-- Projection `L.deepFibrePower ν hM ⟶ kugaSato ν` forgetting the `T_M`-torsion coordinates. -/
def CarayolLevelCoverDatum.deepToKugaSato (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) :
    L.deepFibrePower ν hM ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
  letI := pkg.hfinJ; letI := pkg.hModI
  letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let X_Y := L.toThetaFamily
  let p_inr : X_Y.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν) ⟶
      X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i : Fin ν ↦
      Limits.Pi.π (fun _ : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)
  (Over.map L.G_Y.base.hom).map p_inr ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom

lemma CarayolLevelCoverDatum.deepDatumPt_comp_pi_inl (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν)
    (t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M) :
    letI := pkg.hfinJ; letI := pkg.hModI
    letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
    let e₀ := Classical.choice hindef.1
    let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
    let f_g := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt.g
    (L.deepDatumPt hR_alg ν hM pt).left ≫
        (Limits.Pi.π (fun _ : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν ↦
          L.toThetaFamily.total) (Sum.inl t)).left =
      (L.e_Y (pt.g, z') (carayolBetaPeriodMap f_g z' (carayolDeepTorsionApprox pkg M pt.g t))).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ ↦ L.toThetaFamily.total) _ (Sum.inl t))

lemma CarayolLevelCoverDatum.deepDatumPt_comp_pi_inr (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν) (i : Fin ν) :
    letI := pkg.hfinJ; letI := pkg.hModI
    letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
    let e₀ := Classical.choice hindef.1
    let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
    (L.deepDatumPt hR_alg ν hM pt).left ≫
        (Limits.Pi.π (fun _ : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν ↦
          L.toThetaFamily.total) (Sum.inr i)).left =
      (L.e_Y (pt.g, z') (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ ↦ L.toThetaFamily.total) _ (Sum.inr i))

lemma CarayolLevelCoverDatum.deepDatumPt_comp_toKugaSato (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν) :
    L.deepDatumPt hR_alg ν hM pt ≫ L.deepToKugaSato ν hM = L.datumPt hR_alg ν pt := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily; let e₀ := Classical.choice hindef.1
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
  apply Over.OverMorphism.ext
  let p_inr : X_Y.fibrePower (T_M ⊕ Fin ν) ⟶ X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i : Fin ν ↦ Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)
  let φ₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶ X_Y.fibrePower (Fin ν) :=
    Over.homMk ((L.deepDatumPt hR_alg ν hM pt).left ≫ p_inr.left)
      (by rw [Category.assoc, p_inr.w]; exact Over.w (Limits.Pi.lift _))
  let φ₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶ X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun i : Fin ν ↦ (L.e_Y (pt.g, z') (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i)) : Over.mk _ ⟶ X_Y.total)
  change ((L.deepDatumPt hR_alg ν hM pt).left ≫ p_inr.left) ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left =
    φ₂.left ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left
  congr 1
  change φ₁.left = φ₂.left
  refine congrArg CommaMorphism.left (Limits.Pi.hom_ext φ₁ φ₂ fun i ↦ Over.OverMorphism.ext ?_)
  change ((L.deepDatumPt hR_alg ν hM pt).left ≫ p_inr.left) ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left = _
  rw [Category.assoc, ← Over.comp_left]
  have hp : p_inr ≫ Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i =
      Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i) :=
    Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) _ i
  have hφ₂ : φ₂ ≫ Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i =
      (L.e_Y (pt.g, z') (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i)) : Over.mk _ ⟶ X_Y.total) :=
    Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) _ i
  rw [hp, hφ₂]; exact L.deepDatumPt_comp_pi_inr hR_alg ν hM pt i

/-- Characterization of `carayolDeepSubgroup`: fixing `carayolDeepTorsionAdele M t` mod `ℳ`. -/
lemma mem_carayolDeepSubgroup_iff {M : ℕ} (hM : 0 < M) (k : 𝒦) :
    k ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM ↔
      ∀ t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M,
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * k.1.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
  let E := cmCompositum F d
  rw [carayolDeepSubgroup, MonoidHom.mem_ker, Equiv.ext_iff]
  have hkill (t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M) :
      (M : ℕ) • (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * (k.1⁻¹ : _).val.val) ∈ ℳ := by
    rw [← smul_mul_assoc]
    refine (k⁻¹.2.1.2.1 _ ?_).1
    rw [carayolDeepTorsionAdele, nsmul_inv_adelic hM]
    have ht2 : carayolDiagEmbE D E t.out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := t.out.2
    simpa using ht2
  constructor
  · intro hk t
    have h1 : carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * (k.1⁻¹ : _).val.val -
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
      have hs := (carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM (hkill t)).choose_spec.1
      have hch : (carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM (hkill t)).choose = t := hk t
      simpa [hch] using hs
    convert (ℳ).neg_mem (k.2.1.2.1 _ h1).1 using 1
    refine carayolAdelicAlg_ext fun w ↦ ?_
    have hk_inv : carayolEvalAtE D (cmCompositum F d) w (k.1⁻¹ : _).val.val *
        carayolEvalAtE D (cmCompositum F d) w k.1.val.val = 1 := by
      rw [← RingHom.map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one, map_one]
    simp only [RingHom.map_sub, RingHom.map_mul, sub_mul, mul_assoc, hk_inv, mul_one, neg_sub]
  · intro hk t
    have h1 : carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * (k.1⁻¹ : _).val.val -
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
      convert (ℳ).neg_mem (k.2.1.2.1 _ (hk t)).2 using 1
      refine carayolAdelicAlg_ext fun w ↦ ?_
      have hinv_eq : (k.1.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val = (k.1⁻¹ : carayolSimilAdelic D d).val.val := rfl
      have hk_inv : carayolEvalAtE D (cmCompositum F d) w k.1.val.val *
          carayolEvalAtE D (cmCompositum F d) w (k.1⁻¹ : _).val.val = 1 := by
        rw [← RingHom.map_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Units.val_one, map_one]
      simp only [hinv_eq, RingHom.map_sub, RingHom.map_mul, sub_mul, mul_assoc, hk_inv, mul_one, neg_sub]
    exact ((carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM (hkill t)).choose_spec.2 t h1).symm

/-- Exact orbit equivalence for `L.deepDatumPt`: cuts out `N = carayolDeepSubgroup ... hM` exactly! -/
theorem CarayolLevelCoverDatum.deepDatumPt_eq_iff (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt₁ pt₂ : CarayolSimilModuliPoint F D d ν) :
    L.deepDatumPt hR_alg ν hM pt₁ = L.deepDatumPt hR_alg ν hM pt₂ ↔
      ∃ (γ : carayolSimilRatPos D d)
        (n : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
          (m_b := pkg.r ^ pkg.i_cut) (a := a) hM),
        carayolSimilActUHP τ₀ hindef.1 γ pt₁.z = pt₂.z ∧
        carayolSimilDiagEmb γ * pt₁.g * n.1.1 = pt₂.g ∧
        ∀ i, pt₂.marked i - carayolCanonRightMul hindef hindef.1 d γ pt₁.z (pt₁.marked i) ∈
          carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b pt₂.g pt₂.z := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let E := cmCompositum F d; let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let n₁ := (pt₁.g, carayolCanonZ hindef d (e₀ := e₀) pt₁.g pt₁.z)
  let n₂ := (pt₂.g, carayolCanonZ hindef d (e₀ := e₀) pt₂.g pt₂.z)
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt₁.g
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt₂.g
  have hmem_iff (γ : carayolSimilRatPos D d) (k : 𝒦)
      (hz : carayolSimilActUHP τ₀ hindef.1 γ pt₁.z = pt₂.z)
      (hg : carayolSimilDiagEmb γ * pt₁.g * k.1 = pt₂.g) (t : T_M) :
      (L.e_Y n₁ (carayolBetaPeriodMap f₁ n₁.2 (carayolDeepTorsionApprox pkg M pt₁.g t))).left =
        (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 (carayolDeepTorsionApprox pkg M pt₂.g t))).left ↔
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * k.1.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t ∈ ℳ := by
    have he := (L.e_Y_eq_of_simil (k := k) hz hg (carayolBetaPeriodMap f₁ n₁.2 (carayolDeepTorsionApprox pkg M pt₁.g t))).2
    have hmap := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d pt₁.g pt₂.g γ pt₁.z
      (carayolDeepTorsionApprox pkg M pt₁.g t)
    dsimp only at hmap; rw [hz] at hmap; rw [he, hmap]
    let y₁ := carayolDeepTorsionApprox pkg M pt₁.g t * (γ.1⁻¹ : _).val
    let y₂ := carayolDeepTorsionApprox pkg M pt₂.g t
    have hker : (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₁)).left =
        (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₂)).left ↔
        carayolDiagEmbE D E (y₁ - y₂) * pt₂.g.val.val ∈ ℳ := by
      have h1 : (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₁)).left =
          (L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₂)).left ↔
          L.e_Y n₂ (carayolBetaPeriodMap f₂ n₂.2 y₁ - carayolBetaPeriodMap f₂ n₂.2 y₂) = 0 := by
        rw [map_sub, sub_eq_zero]; exact ⟨Over.OverMorphism.ext, congrArg CommaMorphism.left⟩
      rw [h1, L.e_Y_ker, show carayolBetaPeriodMap f₂ n₂.2 y₁ - carayolBetaPeriodMap f₂ n₂.2 y₂ =
        carayolBetaPeriodMap f₂ n₂.2 (y₁ - y₂) from ((carayolBetaPeriodLin' hindef d f₂ n₂.2).map_sub y₁ y₂).symm]
      have hL_eq : carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₂ n₂.2 =
          (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f₂.x).map
            ((carayolBetaPeriodLin' hindef d f₂ n₂.2).restrictScalars ℤ) := by
        dsimp [carayolBetaPeriodLattice]
        rw [show carayolBetaPeriodMap f₂ n₂.2 = ⇑((carayolBetaPeriodLin' hindef d f₂ n₂.2).restrictScalars ℤ) from rfl,
          ← Submodule.map_span, Submodule.span_eq]
      rw [hL_eq, Submodule.mem_map]
      have hfx : f₂.x.val = pt₂.g.val.val := carayolAdelicAlg_ext fun w ↦ by
        dsimp only [f₂, carayolSignedFrameMulSimil, carayolSignedFrameOne]; rw [one_mul]
      exact ⟨fun ⟨r, hr, heq⟩ ↦ by
          have hr' := carayolBetaPeriodMap_injective hindef d f₂ n₂.2 heq; rw [← hr']
          change carayolDiagEmbE D E r * f₂.x.val ∈ ℳ at hr; rwa [hfx] at hr,
        fun h ↦ ⟨y₁ - y₂, by change carayolDiagEmbE D E (y₁ - y₂) * f₂.x.val ∈ ℳ; rwa [hfx], rfl⟩⟩
    rw [hker]
    have hdiff_eq : carayolDiagEmbE D E (y₁ - y₂) * pt₂.g.val.val -
        (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * k.1.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) =
        (carayolDiagEmbE D E (carayolDeepTorsionApprox pkg M pt₁.g t) * pt₁.g.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) * k.1.val.val -
        (carayolDiagEmbE D E (carayolDeepTorsionApprox pkg M pt₂.g t) * pt₂.g.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) := by
      refine carayolAdelicAlg_ext fun w ↦ ?_
      have hg_w : carayolEvalAtE D E w pt₂.g.val.val =
          carayolEvalAtE D E w (carayolDiagEmbE D E γ.1.val) *
            carayolEvalAtE D E w pt₁.g.val.val * carayolEvalAtE D E w k.1.val.val := by
        rw [← hg]; simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_mul]; rfl
      have hγ_inv : carayolEvalAtE D E w (carayolDiagEmbE D E (γ.1⁻¹ : _).val) *
          carayolEvalAtE D E w (carayolDiagEmbE D E γ.1.val) = 1 := by
        rw [← RingHom.map_mul, ← RingHom.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
      simp only [y₁, y₂, RingHom.map_sub, RingHom.map_mul, sub_mul]
      rw [hg_w]; simp only [← mul_assoc]
      rw [mul_assoc _ (carayolEvalAtE D E w (carayolDiagEmbE D E (γ.1⁻¹ : _).val)), hγ_inv, mul_one]; abel
    have herr : carayolDiagEmbE D E (y₁ - y₂) * pt₂.g.val.val -
        (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * k.1.val.val -
          carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) ∈ ℳ := by
      rw [hdiff_eq]
      exact (ℳ).sub_mem (k.2.1.2.1 _ (carayolDeepTorsionApprox_spec (pkg := pkg) M pt₁.g t)).1
        (carayolDeepTorsionApprox_spec (pkg := pkg) M pt₂.g t)
    exact ⟨fun h ↦ by simpa using (ℳ).sub_mem h herr, fun h ↦ by simpa using (ℳ).add_mem herr h⟩
  have hl_inl (pt : CarayolSimilModuliPoint F D d ν) (t : T_M) :
      (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)).left =
        (L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z)
          (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) pt.g)
            (carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z) (carayolDeepTorsionApprox pkg M pt.g t))).left :=
    congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t))
  constructor
  · intro heq
    have hks : L.datumPt hR_alg ν pt₁ = L.datumPt hR_alg ν pt₂ := by
      rw [← L.deepDatumPt_comp_toKugaSato hR_alg ν hM pt₁, ← L.deepDatumPt_comp_toKugaSato hR_alg ν hM pt₂, heq]
    obtain ⟨γ, k, hz, hg, hm⟩ := (L.datumPt_eq_iff hR_alg pt₁ pt₂).1 hks
    refine ⟨γ, ⟨k, (mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM k).mpr fun t ↦ (hmem_iff γ k hz hg t).mp ?_⟩, hz, hg, hm⟩
    exact (hl_inl pt₁ t).symm.trans ((congrArg (fun f : New.specOver 𝓡 ℂ ⟶ L.deepFibrePower ν hM ↦
      f.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)).left) heq).trans (hl_inl pt₂ t))
  · rintro ⟨γ, ⟨k, hk⟩, hz, hg, hm⟩
    have hbase : L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = L.G_Y.complexPts (L.hκ_Y.symm.mp n₂) :=
      (L.h_orbit_iff pt₁.z pt₂.z pt₁.g pt₂.g).mp ⟨γ, k, hz, hg⟩
    apply Over.OverMorphism.ext
    let p₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
      Over.homMk (L.deepDatumPt hR_alg ν hM pt₁).left ((Over.w (Limits.Pi.lift _)).trans hbase)
    let p₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₂)) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
      Over.homMk (L.deepDatumPt hR_alg ν hM pt₂).left (Over.w (Limits.Pi.lift _))
    change p₁.left = p₂.left
    refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun j ↦ Over.OverMorphism.ext ?_)
    cases j with
    | inl t =>
      exact (hl_inl pt₁ t).trans (((hmem_iff γ k hz hg t).mpr
        ((mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM k).mp hk t)).trans (hl_inl pt₂ t).symm)
    | inr i =>
      have hks : L.datumPt hR_alg ν pt₁ = L.datumPt hR_alg ν pt₂ :=
        (L.datumPt_eq_iff hR_alg pt₁ pt₂).2 ⟨γ, k, hz, hg, hm⟩
      let iso := carayolKugaSatoIso L.G_Y X_Y rfl ν
      have hinv : iso.hom.left ≫ iso.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
      have hl (pt : CarayolSimilModuliPoint F D d ν) :
          (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left =
            (L.datumPt hR_alg ν pt).left ≫ iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left := by
        have h1 : (L.deepDatumPt hR_alg ν hM pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left =
            (L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z)
              (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))).left :=
          congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))
        have h2 : (L.datumPt hR_alg ν pt).left ≫ iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left =
            (L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z)
              (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked i))).left := by
          dsimp only [CarayolLevelCoverDatum.datumPt]
          let φp : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z))) ⟶
              X_Y.fibrePower (Fin ν) :=
            Limits.Pi.lift fun k' ↦ L.e_Y (pt.g, carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z)
              (carayolCanonTorusIso hindef hindef.1 d pt.g pt.z (pt.marked k'))
          change (φp.left ≫ iso.hom.left) ≫ iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left = _
          rw [Category.assoc, ← Category.assoc iso.hom.left, hinv, Category.id_comp]
          exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) _ i)
        exact h1.trans h2.symm
      exact (hl pt₁).trans ((congrArg (fun f ↦ f.left ≫ _) hks).trans (hl pt₂).symm)

/-- Properness and projectivity of `L.deepFibrePower ν hM` over `Spec 𝓡`. -/
lemma CarayolLevelCoverDatum.deepFibrePower_proper_and_proj
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom] :
    IsProper (L.deepFibrePower ν hM).hom ∧ New.Variety.HasProjEmbedding (L.deepFibrePower ν hM).hom := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  have _ : New.Variety.HasProjEmbedding L.G_Y.base.hom := carayolLevelCover_hasProjEmbedding_base L (ν := ν)
  have _ : New.Variety.HasProjEmbedding X_Y.total.hom :=
    (New.Variety.hasProjEmbedding_iff X_Y.total.hom).2 ⟨_, _, inferInstance, X_Y.embeds⟩
  have _ : New.Variety.HasProjEmbedding (X_Y.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν)).hom :=
    New.Variety.HasProjEmbedding.of_isClosedImmersion_pi (𝟙 _)
  have hproj : New.Variety.HasProjEmbedding (L.deepFibrePower ν hM).hom := by
    dsimp only [CarayolLevelCoverDatum.deepFibrePower]; infer_instance
  exact ⟨inferInstance, hproj⟩

end Lib.HilbertGalois.Carayol
