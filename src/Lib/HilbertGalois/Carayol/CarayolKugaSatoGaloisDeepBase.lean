module

public import Lib.General.Geometry.GaloisCovers
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeep
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolCore
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Deep torsion graph-closure `CarayolDeepGraphClosure` and surjectivity

Constructs `CarayolDeepGraphClosure L hR_alg ν hM γ` inside
`L.deepFibrePower ν hM × ∏_{j : J} kugaSato ν` over `Spec 𝓡` and proves:
1. `isOpen_carayolDeepSubgroup`, `carayolDeepGraphClosure_isProper_and_projective`,
   `carayolDeepGraphClosure_holomorphicAt`, `carayolDeepGraphClosure_exists_finite_dense`.
2. `carayolDeepGraphClosure_point_surjective`: surjectivity of `C.point` (`pt_surj`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing Limits Filter Topology
open scoped Matrix NumberField ComplexOrder Quaternion Classical Cardinal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DeepGraphClosure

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

/-- Joint holomorphy of `(z, m) ↦ (L.deepDatumPt hR_alg ν hM ⟨z, g, m⟩).left`. -/
theorem carayolLevelCover_deepDatumPt_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (L.deepDatumPt hR_alg ν hM ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (L.deepDatumPt hR_alg ν hM ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  have _ : New.Variety.HasProjEmbedding L.G_Y.base.hom := carayolLevelCover_hasProjEmbedding_base L (ν := ν)
  have _ : IsProper (L.deepFibrePower ν hM).hom := (L.deepFibrePower_proper_and_proj ν hM).1
  obtain ⟨I_Y, P_Y, _, hPY⟩ := (New.Variety.hasProjEmbedding_iff L.G_Y.base.hom).1 ‹_›
  let _ : Fintype I_Y := Fintype.ofFinite I_Y
  let _ : Fintype (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) := Fintype.ofFinite _
  have _ : New.Variety.HasProjEmbedding ((Over.map L.G_Y.base.hom).obj X_Y.total).hom :=
    (New.Variety.hasProjEmbedding_iff _).2 ⟨_, _, inferInstance, X_Y.embeds.mul hPY⟩
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let fs := carayolFrameShift hindef d (e₀ := e₀) g
  have hfs_inv_pos : 0 < (fs.1⁻¹ : GL (Fin 2) ℝ).det.val := by simpa [map_inv] using inv_pos.mpr fs.2.1
  obtain ⟨hmob_an, hmob_ev, -⟩ := carayol_mobius_analyticAt fs.1⁻¹ hfs_inv_pos z₀
  let mob : ℂ → ℂ := fun w ↦ (((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 1 : ℂ)) /
    (((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 1 : ℂ))
  let w₀ := carayolCanonZ hindef d (e₀ := e₀) g z₀
  let f_g := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  have hmob0 : mob (z₀ : ℂ) = (w₀ : ℂ) := (hmob_ev.self_of_nhds).2
  let base_pt : ℂ × (Fin ν → carayolTangentSpace F) → (Spec (CommRingCat.of ℂ) ⟶ L.G_Y.base.left) := fun p ↦
    if hw : 0 < p.1.im then L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩))
    else L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w₀))
  let fib_pt (p : ℂ × (Fin ν → carayolTangentSpace F)) (j : T_M ⊕ Fin ν) : Over.mk (base_pt p) ⟶ X_Y.total :=
    if hw : 0 < p.1.im then
      match j with
      | Sum.inl t => Over.homMk (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩)
          (carayolBetaPeriodMap f_g (carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩) (carayolDeepTorsionApprox pkg M g t))).left
          (by rw [show base_pt p = _ from dite_eq_left_of_eq_true (eq_true hw)]; exact Over.w _)
      | Sum.inr i => Over.homMk (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩)
          (carayolCanonTorusIso hindef hindef.1 d g ⟨p.1, hw⟩ (p.2 i))).left
          (by rw [show base_pt p = _ from dite_eq_left_of_eq_true (eq_true hw)]; exact Over.w _)
    else
      match j with
      | Sum.inl t => Over.homMk (L.e_Y (g, w₀) (carayolBetaPeriodMap f_g w₀ (carayolDeepTorsionApprox pkg M g t))).left
          (by rw [show base_pt p = _ from dite_eq_right_of_eq_false (eq_false hw)]; exact Over.w _)
      | Sum.inr i => Over.homMk (L.e_Y (g, w₀) (carayolCanonTorusIso hindef hindef.1 d g z₀ (p.2 i))).left
          (by rw [show base_pt p = _ from dite_eq_right_of_eq_false (eq_false hw)]; exact Over.w _)
  have hbase_1 : New.HolomorphicAt (fun z : ℂ ↦
      if hw : 0 < z.im then L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩))
      else L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w₀))) (z₀ : ℂ) := by
    refine carayol_holomorphicAt_congr ((hmob0 ▸ L.h_hol g w₀).comp (g := mob) hmob_an)
      (hmob_ev.mono fun z ⟨hw, hmob_eq⟩ ↦ ?_)
    have hmob_z : mob z = ((fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) := hmob_eq
    have hw_mob : 0 < (mob z).im := hmob_z.symm ▸ (fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane)).im_pos
    simp only [hw, hw_mob, ↓reduceDIte]
    rw [show (⟨mob z, hw_mob⟩ : UpperHalfPlane) = carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩ from UpperHalfPlane.ext hmob_z]
  have htors_1 (t : T_M) : New.HolomorphicAt (fun z : ℂ ↦
      if hw : 0 < z.im then (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩)
        (carayolBetaPeriodMap f_g (carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩) (carayolDeepTorsionApprox pkg M g t))).left
      else (L.e_Y (g, w₀) (carayolBetaPeriodMap f_g w₀ (carayolDeepTorsionApprox pkg M g t))).left) (z₀ : ℂ) := by
    let β_fn : ℂ → carayolTangentSpace F := fun w ↦
      if hw : 0 < w.im then carayolBetaPeriodMap f_g ⟨w, hw⟩ (carayolDeepTorsionApprox pkg M g t) else 0
    have hβ_an : AnalyticAt ℂ β_fn (w₀ : ℂ) := carayolBetaPeriodMap_analyticAt f_g _ w₀
    let eval_t : ℂ → ℂ × carayolTangentSpace F := fun z ↦ (mob z, β_fn (mob z))
    have hev0 : eval_t (z₀ : ℂ) = ((w₀ : ℂ), carayolBetaPeriodMap f_g w₀ (carayolDeepTorsionApprox pkg M g t)) :=
      Prod.ext hmob0 (by dsimp only [eval_t, β_fn]; rw [hmob0, dite_eq_left_of_eq_true (eq_true (show 0 < (w₀ : ℂ).im from w₀.im_pos))])
    refine carayol_holomorphicAt_congr
      ((hev0 ▸ carayolLevelCover_e_Y_holomorphicAt L g w₀ _).comp (g := eval_t)
        (hmob_an.prod ((hmob0 ▸ hβ_an).comp hmob_an)))
      (hmob_ev.mono fun z ⟨hw, hmob_eq⟩ ↦ ?_)
    have hmob_z : mob z = ((fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) := hmob_eq
    have hw_mob : 0 < (mob z).im := hmob_z.symm ▸ (fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane)).im_pos
    dsimp only [eval_t, β_fn]; simp only [hw, hw_mob, ↓reduceDIte]
    rw [show (⟨mob z, hw_mob⟩ : UpperHalfPlane) = carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩ from UpperHalfPlane.ext hmob_z]
  have h1_base := carayol_holomorphicAt_comp_fst (W := Fin ν → carayolTangentSpace F) (w₀ := m₀) hbase_1
  have h2_inl (t : T_M) := carayol_holomorphicAt_comp_fst (W := Fin ν → carayolTangentSpace F) (w₀ := m₀) (htors_1 t)
  have h2_inr (i : Fin ν) := carayol_holomorphicAt_comp_proj (W := carayolTangentSpace F) (m₀ := m₀) i
    (carayolLevelCover_e_Y_canon_holomorphicAt L g z₀ (m₀ i))
  let e_fp : (Over.map L.G_Y.base.hom).obj (Limits.piObj fun _ : T_M ⊕ Fin ν ↦ X_Y.total) ≅
      L.deepFibrePower ν hM := Iso.refl _
  have hfp := carayol_fibrePower_holomorphicAt e_fp
    (Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val))) base_pt fib_pt
    (fun p ↦ by by_cases hw : 0 < p.1.im <;> [simp only [base_pt, hw, ↓reduceDIte]; simp only [base_pt, hw, ↓reduceDIte]] <;> exact L.h_over _)
    h1_base fun j ↦ by
      cases j with
      | inl t => exact carayol_holomorphicAt_congr (h2_inl t) (Filter.Eventually.of_forall fun p ↦ by
          by_cases hw : 0 < p.1.im <;> simp only [fib_pt, hw, ↓reduceDIte] <;> rfl)
      | inr i => exact carayol_holomorphicAt_congr (h2_inr i) (Filter.Eventually.of_forall fun p ↦ by
          by_cases hw : 0 < p.1.im <;> simp only [fib_pt, hw, ↓reduceDIte] <;> rfl)
  refine carayol_holomorphicAt_congr hfp (Filter.Eventually.of_forall fun p ↦ (Category.comp_id _).trans ?_)
  have hpt_eq (z₁ : UpperHalfPlane) (hb : base_pt p = L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z₁)))
      (hf_inl : ∀ t, (fib_pt p (Sum.inl t)).left = (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z₁)
        (carayolBetaPeriodMap f_g (carayolCanonZ hindef d (e₀ := e₀) g z₁) (carayolDeepTorsionApprox pkg M g t))).left)
      (hf_inr : ∀ i, (fib_pt p (Sum.inr i)).left = (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z₁)
        (carayolCanonTorusIso hindef hindef.1 d g z₁ (p.2 i))).left) :
      (Limits.Pi.lift (fib_pt p)).left = (L.deepDatumPt hR_alg ν hM ⟨z₁, g, p.2⟩).left := by
    let q₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z₁))) ⟶
        X_Y.fibrePower (T_M ⊕ Fin ν) := Over.homMk (Limits.Pi.lift (fib_pt p)).left ((Over.w _).trans hb)
    let q₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z₁))) ⟶
        X_Y.fibrePower (T_M ⊕ Fin ν) := Over.homMk (L.deepDatumPt hR_alg ν hM ⟨z₁, g, p.2⟩).left (Over.w (Limits.Pi.lift _))
    refine congrArg CommaMorphism.left (Limits.Pi.hom_ext q₁ q₂ fun j ↦ Over.OverMorphism.ext ?_)
    have h1 := congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (fib_pt p) j)
    cases j with
    | inl t => exact h1.trans ((hf_inl t).trans (L.deepDatumPt_comp_pi_inl hR_alg ν hM ⟨z₁, g, p.2⟩ t).symm)
    | inr i => exact h1.trans ((hf_inr i).trans (L.deepDatumPt_comp_pi_inr hR_alg ν hM ⟨z₁, g, p.2⟩ i).symm)
  by_cases hw : 0 < p.1.im
  · dsimp only; rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact hpt_eq ⟨p.1, hw⟩ (dite_eq_left_of_eq_true (eq_true hw)) (fun _ ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl) (fun _ ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl)
  · dsimp only; rw [dite_eq_right_of_eq_false (eq_false hw)]
    exact hpt_eq z₀ (dite_eq_right_of_eq_false (eq_false hw)) (fun _ ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl) (fun _ ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl)

/-- Target scheme family on `Option J`: `none ↦ deepFibrePower ν hM`, `some _ ↦ kugaSato ν`. -/
def carayolDeepTarget (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ) {M : ℕ}
    (hM : 0 < M) (J : Type) : Option J → Over (Spec (CommRingCat.of 𝓡))
  | none => L.deepFibrePower ν hM
  | some _ => L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν

/-- Complex point family on `Option J`: `none ↦ L.deepDatumPt`, `some j ↦ L.datumPt (·.act (γ j))`. -/
def carayolDeepPt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) {J : Type} (γ : J → carayolSimilAdelic D d) :
    ∀ o : Option J, CarayolSimilModuliPoint F D d ν →
      (New.specOver 𝓡 ℂ ⟶ carayolDeepTarget L ν hM J o)
  | none, x => L.deepDatumPt hR_alg ν hM x
  | some j, x => L.datumPt hR_alg ν (x.act (γ j))

/-- Deep torsion graph closure over `Spec 𝓡`. -/
abbrev CarayolDeepGraphClosure (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) {J : Type} [Finite J] (γ : J → carayolSimilAdelic D d) : Type 1 :=
  New.Variety.ReducedClosure (Z := carayolDeepTarget L ν hM J) (carayolDeepPt L hR_alg ν hM γ)

/-- Openness of `carayolDeepSubgroup ... hM` as a subgroup of `carayolSimilAdelic D d`. -/
lemma isOpen_carayolDeepSubgroup {M : ℕ} (hM : 0 < M)
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) :
    IsOpen (((carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM).map (𝒦).subtype : Subgroup (carayolSimilAdelic D d)) :
      Set (carayolSimilAdelic D d)) := by
  let N_sub := (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM).map (𝒦).subtype
  let U : Subgroup (carayolSimilAdelic D d) := 𝒦 ⊓ carayolCongruenceSimil 𝒪 d M
  have hU_open : IsOpen (U : Set (carayolSimilAdelic D d)) :=
    hK_open.inter (carayolCongruenceSimil_open_and_stab 𝒪 d pkg.P_pel.α Q pkg.b hM).1
  have hU_le : U ≤ N_sub := fun k ⟨hkK, hkM⟩ ↦ by
    refine ⟨⟨k, hkK⟩, (mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM ⟨k, hkK⟩).mpr fun t ↦ ?_, rfl⟩
    obtain ⟨r_ord, hr_ord, hk_eq⟩ := hkM.2.1
    have hsub : carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t * k.val.val -
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t =
        carayolDiagEmbE D (cmCompositum F d) t.out.1 * r_ord := by
      have hM_mul : (M : ℕ) • carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t =
          carayolDiagEmbE D (cmCompositum F d) t.out.1 := by
        rw [carayolDeepTorsionAdele, nsmul_inv_adelic hM]
      refine carayolAdelicAlg_ext fun w ↦ ?_
      have hMw : (M : carayolLocalAlg D (cmCompositum F d) w) *
          carayolEvalAtE D (cmCompositum F d) w (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t) =
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) t.out.1) := by
        rw [← hM_mul, map_nsmul, nsmul_eq_mul]
      rw [hk_eq, RingHom.map_sub, RingHom.map_mul, RingHom.map_add, map_one, map_zsmul, zsmul_eq_mul,
        Int.cast_natCast, mul_add, mul_one, add_sub_cancel_left, ← mul_assoc,
        (Nat.cast_commute M _).symm.eq, hMw, RingHom.map_mul]
    rw [hsub]
    have ht_mem : carayolDiagEmbE D (cmCompositum F d) t.out.1 ∈ ℳ := by
      have ht2 : carayolDiagEmbE D (cmCompositum F d) t.out.1 * (1 : carayolAdelicUnits D _).val ∈ ℳ := t.out.2
      simpa using ht2
    exact (carayolCongruenceSimil_open_and_stab 𝒪 d pkg.P_pel.α Q pkg.b Nat.one_pos).2.1 _ ht_mem _ hr_ord
  have hcont_mul (n : carayolSimilAdelic D d) : Continuous fun x : carayolSimilAdelic D d ↦ n⁻¹ * x := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · change Continuous fun x : carayolSimilAdelic D d ↦ (n⁻¹ : carayolSimilAdelic D d).val.val * x.val.val
      exact (carayolAdelicAlg_continuous_mul_left _).comp (Units.continuous_iff.mp continuous_subtypeVal).1
    · have hinv : (fun x : carayolSimilAdelic D d ↦ ((n⁻¹ * x).val⁻¹ : _).val) =
          fun x ↦ (x.val⁻¹ : _).val * n.val.val := funext fun x ↦ carayolAdelicAlg_ext fun w ↦ by
        change carayolEvalAtE D _ w ((n⁻¹ * x)⁻¹ : carayolSimilAdelic D d).val.val = _
        rw [_root_.mul_inv_rev, inv_inv]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, RingHom.map_mul]
      change Continuous fun x : carayolSimilAdelic D d ↦ ((n⁻¹ * x).val⁻¹ : _).val
      rw [hinv]
      exact (carayolAdelicAlg_continuous_mul_right _).comp (Units.continuous_iff.mp continuous_subtypeVal).2
  have hunion : (N_sub : Set (carayolSimilAdelic D d)) = ⋃ n ∈ N_sub, (fun x ↦ n⁻¹ * x) ⁻¹' (U : Set _) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨x, hx, by simp⟩,
      fun ⟨n, hn, hnx⟩ ↦ by simpa [mul_assoc] using N_sub.mul_mem hn (hU_le hnx)⟩
  rw [hunion]; exact isOpen_biUnion fun n _ ↦ hU_open.preimage (hcont_mul n)

/-- Properness and projectivity of `CarayolDeepGraphClosure` over `Spec 𝓡`. -/
lemma carayolDeepGraphClosure_isProper_and_projective (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ) :
    IsProper C.scheme.hom ∧ New.Variety.HasProjEmbedding C.scheme.hom := by
  have _ : ∀ o : Option J, New.Variety.HasProjEmbedding (carayolDeepTarget L ν hM J o).hom := fun o ↦ by
    cases o <;> [exact (L.deepFibrePower_proper_and_proj ν hM).2; (dsimp only [carayolDeepTarget]; infer_instance)]
  have h_emb : New.Variety.HasProjEmbedding C.scheme.hom := New.Variety.HasProjEmbedding.of_isClosedImmersion_pi C.incl
  exact ⟨inferInstance, h_emb⟩

/-- Joint holomorphy of `(z, m) ↦ (C.point ⟨z, g, m⟩).left` on `CarayolDeepGraphClosure`. -/
theorem carayolDeepGraphClosure_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ)
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (C.point ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  have _ : ∀ o : Option J, New.Variety.HasProjEmbedding (carayolDeepTarget L ν hM J o).hom := fun o ↦ by
    cases o <;> [exact (L.deepFibrePower_proper_and_proj ν hM).2; (dsimp only [carayolDeepTarget]; infer_instance)]
  refine New.HasGermAt.of_jointly_mono (b := (New.specOver 𝓡 ℂ).hom)
    (fun o : Option J ↦ C.proj o) (fun h ↦ C.hom_ext h) (fun o ↦ ?_) fun p ↦ by
      by_cases hw : 0 < p.1.im <;> [rw [dite_eq_left_of_eq_true (eq_true hw)]; rw [dite_eq_right_of_eq_false (eq_false hw)]] <;>
        exact (C.point _).w
  cases o with
  | none =>
    rw [show (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫ (C.proj none).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.deepDatumPt hR_alg ν hM ⟨⟨p.1, hw⟩, g, p.2⟩).left
          else (L.deepDatumPt hR_alg ν hM ⟨z₀, g, p.2⟩).left from funext fun p ↦ by
      by_cases hw : 0 < p.1.im
      · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨⟨p.1, hw⟩, g, p.2⟩ none)
      · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨z₀, g, p.2⟩ none)]
    exact carayolLevelCover_deepDatumPt_holomorphicAt L hR_alg ν hM g z₀ m₀
  | some j =>
    rw [show (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫ (C.proj (some j)).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g * γ j, p.2⟩).left
          else (L.datumPt hR_alg ν ⟨z₀, g * γ j, p.2⟩).left from funext fun p ↦ by
      by_cases hw : 0 < p.1.im
      · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨⟨p.1, hw⟩, g, p.2⟩ (some j))
      · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨z₀, g, p.2⟩ (some j))]
    exact carayolLevelCover_datumPt_holomorphicAt L hR_alg ν (g * γ j) z₀ m₀

/-- Finite dense complex point family on `CarayolDeepGraphClosure`. -/
theorem carayolDeepGraphClosure_exists_finite_dense (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ) :
    ∃ (ι : Type) (_ : Finite ι) (pts : ι → CarayolSimilModuliPoint F D d ν),
      New.IsDenseFamily fun i ↦ (C.point (pts i)).left := by
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  have _ : Countable 𝓡 := Subtype.countable
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  have _ : IsLocallyNoetherian C.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  let conj (h : carayolSimilAdelic D d) : carayolSimilAdelic D d →* carayolSimilAdelic D d := MulAut.conj h⁻¹
  have hconj_cont (h : carayolSimilAdelic D d) : Continuous (conj h) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · change Continuous fun x : carayolSimilAdelic D d ↦ (h⁻¹ : carayolSimilAdelic D d).val.val * x.val.val * h.val.val
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : carayolSimilAdelic D d).val.val).comp
          (Units.continuous_iff.mp continuous_subtypeVal).1)
    · have hinv : (fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val) =
          fun x ↦ (h⁻¹ : carayolSimilAdelic D d).val.val * (x.val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val * h.val.val :=
        funext fun x ↦ carayolAdelicAlg_ext fun w ↦ by
          change carayolEvalAtE D _ w ((h⁻¹ * x * h)⁻¹ : carayolSimilAdelic D d).val.val = _
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, RingHom.map_mul, mul_assoc]
      change Continuous fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val
      rw [hinv]
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : carayolSimilAdelic D d).val.val).comp
          (Units.continuous_iff.mp continuous_subtypeVal).2)
  let N_sub := (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM).map (𝒦).subtype
  let K' : Subgroup (carayolSimilAdelic D d) := N_sub ⊓ ⨅ j : J, (𝒦).comap (conj (γ j))
  have hK'_open : IsOpen (K' : Set (carayolSimilAdelic D d)) := by
    have hset : (K' : Set (carayolSimilAdelic D d)) =
        (N_sub : Set _) ∩ ⋂ j : J, (conj (γ j)) ⁻¹' (𝒦 : Set _) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        K', Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
    rw [hset]
    exact (isOpen_carayolDeepSubgroup hM hK_open).inter
      (isOpen_iInter_of_finite fun j ↦ hK_open.preimage (hconj_cont (γ j)))
  obtain ⟨S, hS⟩ := finite_doubleCoset_carayolSimil hF2 hindef 𝒪 d hK'_open
  let U : Set (ℂ × (Fin ν → carayolTangentSpace F)) := {p | 0 < p.1.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hU_conn : _root_.IsConnected U := by
    rw [show U = {z : ℂ | 0 < z.im} ×ˢ Set.univ by ext p; simp [U]]
    refine (Convex.isConnected (fun x hx y hy a b ha hb hab ↦ ?_) ⟨Complex.I, by simp⟩).prod isConnected_univ
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))
  let z_ref : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hgen (g : carayolSimilAdelic D d) : ∃ p ∈ U, ∀ q ∈ U,
      (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z_ref, g, p.2⟩).left)
        (IsLocalRing.closedPoint ℂ) ⤳
      (if hw : 0 < q.1.im then (C.point ⟨⟨q.1, hw⟩, g, q.2⟩).left else (C.point ⟨z_ref, g, q.2⟩).left)
        (IsLocalRing.closedPoint ℂ) := by
    refine New.Variety.exists_generic_member C.scheme.hom hU_open hU_conn fun p hp ↦ ?_
    exact carayol_holomorphicAt_congr (carayolDeepGraphClosure_holomorphicAt L hR_alg ν hM C g ⟨p.1, hp⟩ p.2)
      (Filter.mem_of_superset (hU_open.mem_nhds hp) fun q hq ↦ by
        change (if hw : 0 < q.1.im then _ else _) = (if hw : 0 < q.1.im then _ else _)
        rw [dite_eq_left (show 0 < q.1.im from hq), dite_eq_left (show 0 < q.1.im from hq)])
  choose p_g hp_g hspec_g using hgen
  let pts : S → CarayolSimilModuliPoint F D d ν := fun g ↦ ⟨⟨(p_g g.1).1, hp_g g.1⟩, g.1, (p_g g.1).2⟩
  refine ⟨S, inferInstance, pts, C.isSeparatingFamily.2.of_specializes fun a ↦ ?_⟩
  obtain ⟨γ_u, hγ_u, s₀, hs₀, k, ⟨⟨k_n, hk_n, rfl⟩, hk_j⟩, hg_eq⟩ := hS a.g
  let γ_pos : carayolSimilRatPos D d := ⟨γ_u, hγ_u⟩
  let z' : UpperHalfPlane := carayolSimilActUHP τ₀ hindef.1 γ_pos⁻¹ a.z
  let m' : Fin ν → carayolTangentSpace F := fun i ↦ carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i)
  have hz_eq : carayolSimilActUHP τ₀ hindef.1 γ_pos z' = a.z := by
    dsimp only [z']; rw [← carayolSimilActUHP_mul, mul_inv_cancel, carayolSimilActUHP_one]
  have hm_eq (i : Fin ν) : carayolCanonRightMul hindef hindef.1 d γ_pos z' (m' i) = a.marked i := by
    dsimp only [z', m']; let e₀ := Classical.choice hindef.1
    have htz₁ := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) a.z
    have hinv : carayolTangentInvMap τ₀ (fun _ ↦ -1) z'
        (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i) τ'')) =
        fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) a.z (fun τ'' ↦ Matrix.of (a.marked i τ'')) τ' *
          carayolRealEmb F d e₀ ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _).val τ' :=
      (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z').1 _
    ext τ a₁ b₁
    change carayolTangentMap τ₀ (fun _ ↦ -1) (carayolSimilActUHP τ₀ hindef.1 γ_pos z')
      (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z'
        (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i) τ'')) τ' *
        carayolRealEmb F d e₀ (γ_pos.1⁻¹ : _).val τ') τ a₁ b₁ = a.marked i τ a₁ b₁
    rw [hz_eq, hinv]
    have hmul (τ' : InfinitePlace F) : carayolRealEmb F d e₀ ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _).val τ' *
        carayolRealEmb F d e₀ (γ_pos.1⁻¹ : _).val τ' = 1 := by
      rw [← carayolRealEmb_mul hindef d, ← Units.val_mul,
        show ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _) * γ_pos.1⁻¹ = 1 from inv_mul_cancel _,
        Units.val_one, carayolRealEmb_one hindef d]
    simp only [mul_assoc, hmul, mul_one]; exact congrFun (congrFun (congrFun (htz₁.2.1 _) τ) a₁) b₁
  have hC_eq : C.point ⟨z', s₀, m'⟩ = C.point a := C.hom_ext fun o ↦ by
    rw [C.point_comp_proj, C.point_comp_proj]
    cases o with
    | none =>
      refine (L.deepDatumPt_eq_iff hR_alg ν hM _ _).2 ⟨γ_pos, ⟨k_n, hk_n⟩, hz_eq, hg_eq.symm, fun i ↦ ?_⟩
      rw [hm_eq i, sub_self]; exact Submodule.zero_mem _
    | some j =>
      refine (L.datumPt_eq_iff hR_alg _ _).2 ⟨γ_pos, ⟨(γ j)⁻¹ * k_n.1 * γ j, (Subgroup.mem_iInf.mp hk_j) j⟩,
        hz_eq, ?_, fun i ↦ by dsimp only [CarayolSimilModuliPoint.act]; rw [hm_eq i, sub_self]; exact Submodule.zero_mem _⟩
      change carayolSimilDiagEmb γ_pos * (s₀ * γ j) * ((γ j)⁻¹ * k_n.1 * γ j) = a.g * γ j
      rw [hg_eq]; change _ = (carayolSimilDiagEmb γ_pos * s₀ * k_n.1) * γ j; group
  refine ⟨⟨s₀, hs₀⟩, ?_⟩
  rw [← hC_eq]
  have hsp := hspec_g s₀ ((z' : ℂ), m') z'.im_pos
  rw [dite_eq_left (show 0 < (p_g s₀).1.im from hp_g s₀), dite_eq_left (show 0 < ((z' : ℂ), m').1.im from z'.im_pos)] at hsp
  exact hsp

end DeepGraphClosure
end Lib.HilbertGalois.Carayol
