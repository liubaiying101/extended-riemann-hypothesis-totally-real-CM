module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpec
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisPerm
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Unconditional Split-Place Kuga–Sato Galois Covers (`CarayolSimilSplitCoverGeom`)

Proves unconditionally (zero `h_neat` and zero `h_surj` hypotheses):
1. `CarayolSplitPlaceDatum` and its leg stability/scale/annihilation/deep-core lemmas.
2. `carayolDeepGraphClosure_splitCoverGeom` & `carayolLevelCover_splitCoverGeom_uncond`:
   unconditional `CarayolSimilSplitCoverGeom` on `C_w : CarayolDeepGraphClosure` at any good
   split place `w` with `Δ = 𝒦 ⧸ carayolDeepSubgroup hM`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitPlaceDatum

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}

/-- Packaged split-place data for constructing `CarayolSimilSplitCoverGeom` at level `𝒦`. -/
structure CarayolSplitPlaceDatum (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    (s : ℕ) (a : Fin s → carayolAdelicAlg D (cmCompositum F d)) where
  w : New.FinPlace (cmCompositum F d)
  p : ℕ
  f : ℕ
  b₀ : ℤ
  hp : p.Prime
  hf : 1 ≤ f
  hdvd : (p : 𝓞 (cmCompositum F d)) ∣
    (carayolHalfInt F d - (b₀ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₀ : 𝓞 _))
  hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 _)) (star (carayolHalfInt F d) - (b₀ : 𝓞 _))
  hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal
  hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal
  hstar : star w ≠ w
  hw_q : w.q = (w.below F).q
  hfin_w : Fintype (CarayolDim1Subspace w)
  hfin_v : Fintype (CarayolDim1Subspace (w.below F))
  φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))
  hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
    z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w
  hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
    z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
      carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w)
  hK_in : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
    (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w → w' ≠ star w →
      ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a,
        carayolEvalAtE D (cmCompositum F d) w' u.val.val = carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
    carayolEvalAtE D (cmCompositum F d) w u.val.val ∈ localCarayolOrder 𝒪 d w →
    carayolEvalAtE D (cmCompositum F d) w (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w →
    u ∈ carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a
  hK_out : ∀ k ∈ carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a,
    carayolEvalAtE D (cmCompositum F d) w k.val.val ∈ localCarayolOrder 𝒪 d w ∧
    carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w

attribute [instance] CarayolSplitPlaceDatum.hfin_w CarayolSplitPlaceDatum.hfin_v

abbrev CarayolSplitPlaceDatum.M_γ (sp : CarayolSplitPlaceDatum pkg s a) : ℕ := (sp.p ^ sp.f) ^ 2
lemma CarayolSplitPlaceDatum.hM_γ (sp : CarayolSplitPlaceDatum pkg s a) : 0 < sp.M_γ :=
  pow_pos (pow_pos sp.hp.pos sp.f) 2

abbrev CarayolSplitPlaceDatum.legs (sp : CarayolSplitPlaceDatum pkg s a) :
    CarayolLegIdx (CarayolDim1Subspace (sp.w.below F)) Unit → carayolSimilAdelic D d :=
  carayolIsogLegs (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v

lemma CarayolSplitPlaceDatum.legs_mem_order (sp : CarayolSplitPlaceDatum pkg s a)
    (i : CarayolLegIdx (CarayolDim1Subspace (sp.w.below F)) Unit) :
    (sp.legs i).val.val ∈ adelicCarayolOrder 𝒪 d := by
  rcases i with ⟨⟩ | L' | ⟨⟩
  · exact (adelicCarayolOrder 𝒪 d).one_mem
  · exact carayolHeckeIsogElem_mem_order sp.hp sp.hf sp.hdvd sp.hcop sp.w sp.hw_p sp.hβ_w sp.hstar sp.φ_v sp.hφ_w sp.hφ_st _
  · exact carayolHeckeIsogElem_mem_order sp.hp sp.hf sp.hdvd sp.hcop sp.w sp.hw_p sp.hβ_w sp.hstar sp.φ_v sp.hφ_w sp.hφ_st _

lemma CarayolSplitPlaceDatum.legs_inv_ann (sp : CarayolSplitPlaceDatum pkg s a)
    (i : CarayolLegIdx (CarayolDim1Subspace (sp.w.below F)) Unit) :
    sp.M_γ • ((sp.legs i)⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
  have hinv_isog : ∀ A : Submodule (New.ResField (sp.w.below F)) (Fin 2 → New.ResField (sp.w.below F)),
      sp.M_γ • ((carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v A)⁻¹ :
        carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := fun A w' ↦ by
    have h1 := (carayolHeckeIsogElem_inv_ann sp.hp sp.hf sp.hdvd sp.hcop sp.w sp.hw_p sp.hβ_w
      sp.hstar sp.φ_v sp.hφ_w sp.hφ_st A).1 w'
    rw [map_natCast] at h1
    rw [nsmul_eq_mul, RingHom.map_mul, map_natCast (carayolEvalAtE D (cmCompositum F d) w')]
    exact h1
  rcases i with ⟨⟩ | L' | ⟨⟩
  · change sp.M_γ • ((1 : carayolSimilAdelic D d)⁻¹).val.val ∈ _
    rw [inv_one]; exact (adelicCarayolOrder 𝒪 d).nsmul_mem (adelicCarayolOrder 𝒪 d).one_mem _
  · exact hinv_isog _
  · exact hinv_isog _

lemma CarayolSplitPlaceDatum.legs_stab (sp : CarayolSplitPlaceDatum pkg s a)
    (i : CarayolLegIdx (CarayolDim1Subspace (sp.w.below F)) Unit)
    (u : carayolAdelicAlg D (cmCompositum F d)) (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) :
    u * (sp.legs i).val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b :=
  carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hu (sp.legs_mem_order i)

lemma carayolSimil_scaleVal_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
  mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
    (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)

lemma CarayolSplitPlaceDatum.legs_scale (sp : CarayolSplitPlaceDatum pkg s a)
    (i : CarayolLegIdx (CarayolDim1Subspace (sp.w.below F)) Unit) :
    ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (sp.legs i) = (μ : ℚ) := by
  rcases i with ⟨⟩ | L' | ⟨⟩
  · exact ⟨1, one_pos, by dsimp only [CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]; exact carayolSimil_scaleVal_one (D := D) (d := d)⟩
  · exact ⟨(sp.p ^ sp.f) ^ Module.finrank (New.ResField (sp.w.below F)) L'.1, pow_pos (pow_pos sp.hp.pos sp.f) _,
      carayolHeckeIsogElem_scale sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v L'.1⟩
  · exact ⟨(sp.p ^ sp.f) ^ Module.finrank (New.ResField (sp.w.below F)) (⊤ : Submodule _ _),
      pow_pos (pow_pos sp.hp.pos sp.f) _,
      carayolHeckeIsogElem_scale sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤⟩

lemma CarayolSplitPlaceDatum.deep_le_legCore (sp : CarayolSplitPlaceDatum pkg s a)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) :
    let 𝒦 := carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a
    carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a)
      (Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev) ≤ carayolLegCore 𝒦 sp.legs := fun m hm q j ↦ by
  have hM := Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev
  have hm' := (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM).conj_mem m hm q⁻¹
  have hc := carayolDeepSubgroup_conj_mem 𝒪 d _ Q pkg.b sp.hM_γ hM_lev hlev_base hlev_extra
    (sp.legs j) ((adelicCarayolOrder 𝒪 d).nsmul_mem (sp.legs_mem_order j) _) (sp.legs_inv_ann j) hm'
  simpa [mul_assoc] using hc

end SplitPlaceDatum

section SplitCoverUncond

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

attribute [local instance] finite_quot_carayolDeepSubgroup

/-- Unconditional `CarayolSimilSplitCoverGeom` on `C_w : CarayolDeepGraphClosure` at `sp.w`. -/
theorem carayolDeepGraphClosure_splitCoverGeom (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (sp : CarayolSplitPlaceDatum pkg s a)
    (C_w : CarayolDeepGraphClosure L hR_alg ν (Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev)
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev)) sp.legs)) :
    ∃ (G : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp.w)
      (hW : G.W = C_w.scheme),
      (∀ pt, C_w.point pt ≫ (eqToHom hW.symm ≫ G.π₁) = L.datumPt hR_alg ν pt) ∧
      (∀ pt (L' : CarayolDim1Subspace (sp.w.below F)),
        C_w.point pt ≫ (eqToHom hW.symm ≫ G.uT (carayolSplitDim1Equiv sp.w sp.hw_q L')) =
          L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v L'.1))) ∧
      (∀ pt, C_w.point pt ≫ (eqToHom hW.symm ≫ G.uS ()) =
        L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤))) := by
  classical
  let hM := Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev
  let N := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM
  have _ : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM
  have _ : N.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM
  have _ : IsProper C_w.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C_w).1
  have _ : New.Variety.HasProjEmbedding C_w.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C_w).2
  have hN_le := sp.deep_le_legCore hM_lev hlev_base hlev_extra
  obtain ⟨deck, hdeck, hG⟩ := carayolDeepGraphClosure_isGaloisCovering hF2 L hR_alg ν hM hK_open
    hNeat hα_unit sp.legs_stab sp.legs_scale hN_le C_w
  let q₁ : 𝒦 ⧸ N := ⟦1⟧
  have hq₁ : q₁.out ∈ N := N.inv_mem_iff.mp <| by
    have hq := QuotientGroup.eq.mp (Quotient.out_eq q₁ : (⟦q₁.out⟧ : 𝒦 ⧸ N) = ⟦(1 : 𝒦)⟧)
    rwa [mul_one] at hq
  let e := carayolSplitDim1Equiv sp.w sp.hw_q
  let proj_none : C_w.scheme ⟶ L.deepFibrePower ν hM := C_w.proj none
  let π₁ : C_w.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν := proj_none ≫ L.deepToKugaSato ν hM
  let uT : CarayolDim1Subspace sp.w → (C_w.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) :=
    fun L' ↦ C_w.proj (some (q₁, .inr (.inl (e.symm L'))))
  let uS : Unit → (C_w.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) :=
    fun _ ↦ C_w.proj (some (q₁, .inr (.inr ())))
  have h_stab (pt : CarayolSimilModuliPoint F D d ν) {κ : 𝒦} :
      L.datumPt hR_alg ν (pt.act κ.1) = L.datumPt hR_alg ν pt := L.datumPt_act_mem_KY hR_alg pt κ.2
  have hπ (pt : CarayolSimilModuliPoint F D d ν) : C_w.point pt ≫ π₁ = L.datumPt hR_alg ν pt := by
    change C_w.point pt ≫ proj_none ≫ L.deepToKugaSato ν hM = _; rw [← Category.assoc]
    exact (congrArg (· ≫ L.deepToKugaSato ν hM) (C_w.point_comp_proj pt none)).trans
      (L.deepDatumPt_comp_toKugaSato hR_alg ν hM pt)
  have hu_raw (pt : CarayolSimilModuliPoint F D d ν) (idx) :
      (C_w.point pt ≫ C_w.proj (some (q₁, idx)) :
          New.specOver 𝓡 ℂ ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) =
        L.datumPt hR_alg ν (pt.act (sp.legs idx)) := by
    refine (C_w.point_comp_proj pt (some (q₁, idx))).trans ?_
    dsimp only [carayolDeepPt, carayolSimilTowerPairs]
    exact carayolSimil_deep_of_legCore h_stab pt idx (hN_le hq₁)
  have hinvT : ∀ g : (FiniteGrp.of (𝒦 ⧸ N)).toGrp,
      ∃ σ : CarayolDim1Subspace sp.w ≃ CarayolDim1Subspace sp.w, ∀ i, (deck g).asHom ≫ uT i = uT (σ i) := by
    refine Quotient.ind fun κ ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ := carayolLevelCover_maxCompact_left_perm sp.hp sp.hdvd sp.hcop sp.w sp.hstar
      sp.hw_q sp.φ_v sp.hφ_w sp.hK_in sp.hK_out κ⁻¹
    refine ⟨e.symm.trans (σ₀.trans e), fun L' ↦ C_w.isSeparatingFamily.hom_ext fun pt ↦ ?_⟩
    rw [← Category.assoc, hdeck κ pt]
    change C_w.point (pt.act κ⁻¹.1) ≫ uT L' = C_w.point pt ≫ uT (e (σ₀ (e.symm L')))
    dsimp only [uT]; rw [hu_raw, hu_raw]
    let k' : 𝒦 := ⟨_, hσ₀ (e.symm L')⟩
    have hmul : (pt.act κ⁻¹.1).act (sp.legs (.inr (.inl (e.symm L')))) =
        (pt.act (sp.legs (.inr (.inl (σ₀ (e.symm L')))))).act k'.1 := by
      simp [k', CarayolSimilModuliPoint.act, CarayolSplitPlaceDatum.legs, carayolGenLegToElem, mul_assoc]
      exact (mul_inv_cancel_left _ _).symm
    have heq : e.symm (e (σ₀ (e.symm L'))) = σ₀ (e.symm L') := e.symm_apply_apply _
    rw [heq, hmul]; exact h_stab _ (κ := k')
  have hinvS : ∀ g : (FiniteGrp.of (𝒦 ⧸ N)).toGrp, ∃ σ : Unit ≃ Unit, ∀ j, (deck g).asHom ≫ uS j = uS (σ j) := by
    refine Quotient.ind fun κ ↦ ⟨Equiv.refl Unit, fun ⟨⟩ ↦ C_w.isSeparatingFamily.hom_ext fun pt ↦ ?_⟩
    rw [← Category.assoc, hdeck κ pt]
    change C_w.point (pt.act κ⁻¹.1) ≫ uS () = C_w.point pt ≫ uS ()
    dsimp only [uS]; rw [hu_raw, hu_raw]
    change L.datumPt hR_alg ν ((pt.act κ⁻¹.1).act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤)) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤))
    rw [CarayolSimilModuliPoint.act_mul,
      carayolHeckeIsogElem_top_comm sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v κ⁻¹.1,
      ← CarayolSimilModuliPoint.act_mul]
    exact h_stab _ (κ := κ⁻¹)
  refine ⟨
    { hwE_q := sp.hw_q, W := C_w.scheme, Δ := FiniteGrp.of (𝒦 ⧸ N), deck := deck, π₁ := π₁
      uT := uT, uS := uS, hG := hG, hinvT := hinvT, hinvS := hinvS },
    rfl,
    fun pt ↦ (congrArg (C_w.point pt ≫ ·) (Category.id_comp π₁)).trans (hπ pt),
    fun pt L' ↦ (congrArg (C_w.point pt ≫ ·) (Category.id_comp (uT (e L')))).trans ?_,
    fun pt ↦ (congrArg (C_w.point pt ≫ ·) (Category.id_comp (uS ()))).trans (hu_raw pt (.inr (.inr ())))⟩
  dsimp only [uT]
  rw [show C_w.proj (some (q₁, .inr (.inl (e.symm (e L'))))) = C_w.proj (some (q₁, .inr (.inl L'))) from by
    rw [e.symm_apply_apply]]
  exact hu_raw pt (.inr (.inl L'))

private lemma sep_cast [Algebra 𝓡 ℂ] {S₁ S₂ : Over (Spec (CommRingCat.of 𝓡))} (h : S₂ = S₁)
    {ι : Type} {p : ι → (New.specOver 𝓡 ℂ ⟶ S₁)} (hp : New.IsSeparatingFamily (fun x ↦ (p x).left)) :
    New.IsSeparatingFamily (fun x ↦ (p x ≫ eqToHom h.symm).left) := by
  subst h; simpa using hp

/-- Unconditional existential `CarayolSimilSplitCoverGeom` at `sp.w` (zero `h_neat`/`h_surj`). -/
theorem carayolLevelCover_splitCoverGeom_uncond (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (sp : CarayolSplitPlaceDatum pkg s a) :
    ∃ (G : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp.w)
      (pt : CarayolSimilModuliPoint F D d ν → (New.specOver 𝓡 ℂ ⟶ G.W)),
      New.IsSeparatingFamily (fun x ↦ (pt x).left) ∧ (∀ x, pt x ≫ G.π₁ = L.datumPt hR_alg ν x) ∧
      (∀ x (L' : CarayolDim1Subspace (sp.w.below F)),
        pt x ≫ G.uT (carayolSplitDim1Equiv sp.w sp.hw_q L') =
          L.datumPt hR_alg ν (x.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v L'.1))) ∧
      (∀ x, pt x ≫ G.uS () =
        L.datumPt hR_alg ν (x.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤))) := by
  let hM := Nat.mul_pos (Nat.mul_pos sp.hM_γ sp.hM_γ) hM_lev
  let N := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM
  have _ : Finite (𝒦 ⧸ N) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM
  let C_w : CarayolDeepGraphClosure L hR_alg ν hM (carayolSimilTowerPairs 𝒦 N sp.legs) := Nonempty.some inferInstance
  obtain ⟨G, hW, hπ, huT, huS⟩ := carayolDeepGraphClosure_splitCoverGeom hF2 L hR_alg ν hK_open
    hNeat hα_unit hM_lev hlev_base hlev_extra sp C_w
  exact ⟨G, fun x ↦ C_w.point x ≫ eqToHom hW.symm, sep_cast hW C_w.isSeparatingFamily,
    fun x ↦ (Category.assoc _ _ _).trans (hπ x),
    fun x L' ↦ (Category.assoc _ _ _).trans (huT x L'),
    fun x ↦ (Category.assoc _ _ _).trans (huS x)⟩

end SplitCoverUncond

section SplitCommHelpers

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

lemma carayol_conj_shift_q_leg {N : Subgroup 𝒦} [N.Normal] {I : Type} {legs : I → carayolSimilAdelic D d}
    (hN_le : N ≤ carayolLegCore 𝒦 legs) {n : 𝒦} {γ_s : carayolSimilAdelic D d}
    (hshift : ∃ hmem : γ_s⁻¹ * n.1 * γ_s ∈ 𝒦, (⟨γ_s⁻¹ * n.1 * γ_s, hmem⟩ : 𝒦) ∈ N)
    (q : 𝒦 ⧸ N) (idx : I) :
    (γ_s * (q.out.1 * legs idx))⁻¹ * n.1 * (γ_s * (q.out.1 * legs idx)) ∈ 𝒦 := by
  obtain ⟨hmem, hm⟩ := hshift
  have hc := hN_le hm q.out idx
  rwa [show (q.out.1 * legs idx)⁻¹ * (⟨γ_s⁻¹ * n.1 * γ_s, hmem⟩ : 𝒦).1 * (q.out.1 * legs idx) =
      (γ_s * (q.out.1 * legs idx))⁻¹ * n.1 * (γ_s * (q.out.1 * legs idx)) from by
    simp only [_root_.mul_inv_rev, mul_assoc]] at hc

lemma carayol_corresp_eq_of_cover_iso {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev} [Algebra 𝓡 ℂ]
    (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {M : ℕ} (hM : 0 < M) (sp : CarayolSplitPlaceDatum pkg s a) {N : Subgroup 𝒦} [Finite (𝒦 ⧸ N)]
    (C₁ C₂ : CarayolDeepGraphClosure L hR_alg ν hM (carayolSimilTowerPairs 𝒦 N sp.legs))
    (G₁ G₂ : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp.w)
    (hW₁ : G₁.W = C₁.scheme) (hπ₁ : ∀ pt, C₁.point pt ≫ (eqToHom hW₁.symm ≫ G₁.π₁) = L.datumPt hR_alg ν pt)
    (hW₂ : G₂.W = C₂.scheme) (hπ₂ : ∀ pt, C₂.point pt ≫ (eqToHom hW₂.symm ≫ G₂.π₁) = L.datumPt hR_alg ν pt)
    {ι : Type} [Fintype ι] (γ : ι → carayolSimilAdelic D d)
    (u₁ : ι → (G₁.W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    (hu₁ : ∀ pt i, C₁.point pt ≫ (eqToHom hW₁.symm ≫ u₁ i) = L.datumPt hR_alg ν (pt.act (γ i)))
    (u₂ : ι → (G₂.W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    (hu₂ : ∀ pt i, C₂.point pt ≫ (eqToHom hW₂.symm ≫ u₂ i) = L.datumPt hR_alg ν (pt.act (γ i)))
    {n : ℕ} {T₁ T₂ : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
        (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hT₁ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₁.π₁ u₁ T₁)
    (hT₂ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G₂.π₁ u₂ T₂) :
    T₁ = T₂ := by
  have _ : IsProper C₁.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C₁).1
  have _ : IsProper C₂.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C₂).1
  have _ : IsProper G₁.W.hom := hW₁ ▸ ‹IsProper C₁.scheme.hom›
  have _ : IsProper G₂.W.hom := hW₂ ▸ ‹IsProper C₂.scheme.hom›
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : Countable 𝓡 := Subtype.countable
  obtain ⟨q₂, -, hq₂⟩ := C₂.exists_lift id (fun o ↦ C₁.proj o) (fun pt o ↦ C₁.point_comp_proj pt o)
  let q₂' : G₁.W ⟶ G₂.W := eqToHom hW₁ ≫ q₂ ≫ eqToHom hW₂.symm
  have hπ_eq : q₂' ≫ G₂.π₁ = G₁.π₁ := (cancel_epi (eqToHom hW₁.symm)).mp <| C₁.isSeparatingFamily.hom_ext fun pt ↦ by
    simp only [q₂', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (C₁.point pt) q₂, hq₂ pt]
    exact (hπ₂ pt).trans (hπ₁ pt).symm
  have hu_eq (i : ι) : q₂' ≫ u₂ i = u₁ i := (cancel_epi (eqToHom hW₁.symm)).mp <| C₁.isSeparatingFamily.hom_ext fun pt ↦ by
    simp only [q₂', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (C₁.point pt) q₂, hq₂ pt]
    exact (hu₂ pt i).trans (hu₁ pt i).symm
  ext x; apply carayol_galoisCover_ellAdicCohom_injective G₁.hG n
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n
  have h1 : (H.map G₁.π₁.op).hom (T₁ x) = ∑ i : ι, (H.map (u₁ i).op).hom x := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hT₁ x
  have h2 : (H.map G₂.π₁.op).hom (T₂ x) = ∑ i : ι, (H.map (u₂ i).op).hom x := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hT₂ x
  calc (H.map G₁.π₁.op).hom (T₁ x)
      = ∑ i : ι, (H.map (q₂' ≫ u₂ i).op).hom x := by rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_eq i]
    _ = (H.map q₂'.op).hom (∑ i : ι, (H.map (u₂ i).op).hom x) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    _ = (H.map G₁.π₁.op).hom (T₂ x) := by
      rw [← h2, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp, hπ_eq]

end SplitCommHelpers

end Lib.HilbertGalois.Carayol
