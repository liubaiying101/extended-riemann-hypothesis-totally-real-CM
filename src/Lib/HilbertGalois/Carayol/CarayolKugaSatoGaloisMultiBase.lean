module

public import Lib.General.Geometry.GaloisCovers
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeep
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolCore
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Multi-Deep-Leg Graph Closures: Conjugation, Base Properties & Surjectivity

Builds `CarayolMultiDeepClosure` over
`L.deepFibrePower ν hM_big × ∏_s L.deepFibrePower ν (hM_d s) × ∏_j kugaSato ν`:
1. `carayolDeepSubgroup_mono`, `carayolDeepSubgroup_conj_deep`.
2. `carayolMultiDeepClosure_isProper_and_projective`, `holomorphicAt`, `exists_finite_dense`.
3. `carayolMultiDeepClosure_point_surjective`: surjectivity of `C.point` onto all `ℂ`-points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing
open Limits Filter Topology MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical Cardinal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MultiDeepConj

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}

/-- Anti-monotonicity of `carayolDeepSubgroup`: `M₁ ∣ M₂ → N_{M₂} ≤ N_{M₁}`. -/
theorem carayolDeepSubgroup_mono (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂) :
    carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₂ ≤
      carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₁ := by
  intro k hk
  obtain ⟨c, hc⟩ := hdvd
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  rw [mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM₁]
  intro t
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ hM₂.ne' (by simp [hc, h0])
  let x := carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M₁ t
  let x' := ((c : ℚ)⁻¹ : E) • x
  have hM₂_x' : (M₂ : ℕ) • x' ∈ ℳ := by
    rw [hc, mul_comm, mul_nsmul, show (c : ℕ) • x' = x from nsmul_inv_adelic hc_pos (v := x)]
    dsimp only [x, carayolDeepTorsionAdele]; rw [nsmul_inv_adelic hM₁]
    have ht2 : carayolDiagEmbE D E t.out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := t.out.2
    simpa using ht2
  obtain ⟨t₂, ht₂_mem, -⟩ := carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hM₂ hM₂_x'
  let t₂_ad := carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M₂ t₂
  have hc_diff : (c : ℕ) • t₂_ad - x ∈ ℳ := by
    have heq : (c : ℕ) • t₂_ad - x = (c : ℕ) • (t₂_ad - x') := by rw [smul_sub, nsmul_inv_adelic hc_pos]
    rw [heq]; exact ℳ.nsmul_mem (by simpa using ℳ.neg_mem ht₂_mem) c
  have hk2 : t₂_ad * k.1.val.val - t₂_ad ∈ ℳ :=
    (mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM₂ k).mp hk t₂
  have hk_c : (c : ℕ) • t₂_ad * k.1.val.val - (c : ℕ) • t₂_ad ∈ ℳ := by
    have heq : (c : ℕ) • t₂_ad * k.1.val.val - (c : ℕ) • t₂_ad =
        (c : ℕ) • (t₂_ad * k.1.val.val - t₂_ad) := by rw [smul_mul_assoc, smul_sub]
    rw [heq]; exact ℳ.nsmul_mem hk2 c
  have hdiff_k : ((c : ℕ) • t₂_ad - x) * k.1.val.val - ((c : ℕ) • t₂_ad - x) ∈ ℳ :=
    ℳ.sub_mem (k.2.1.2.1 _ hc_diff).1 hc_diff
  have hsub_eq : x * k.1.val.val - x =
      ((c : ℕ) • t₂_ad * k.1.val.val - (c : ℕ) • t₂_ad) -
        (((c : ℕ) • t₂_ad - x) * k.1.val.val - ((c : ℕ) • t₂_ad - x)) := by
    rw [sub_mul]; abel
  rw [hsub_eq]; exact ℳ.sub_mem hk_c hdiff_k

/-- For `M = M₁ * M_γ ^ 2 * M_lev`, conjugating `n ∈ carayolDeepSubgroup hM` by `γ` lands in
`carayolDeepSubgroup hM₁` inside `𝒦`. -/
theorem carayolDeepSubgroup_conj_deep (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {M₁ M_γ M_lev : ℕ} (hM₁ : 0 < M₁) (hM_γ : 0 < M_γ) (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (γ : carayolSimilAdelic D d)
    (hγ_int : (M_γ : ℕ) • γ.val.val ∈ adelicCarayolOrder 𝒪 d)
    (hγinv_int : (M_γ : ℕ) • (γ⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d)
    {n : carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a}
    (hn : n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a)
      (Nat.mul_pos (Nat.mul_pos hM₁ (Nat.mul_pos hM_γ hM_γ)) hM_lev)) :
    ∃ hmem : γ⁻¹ * n.1 * γ ∈
        carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a,
      (⟨γ⁻¹ * n.1 * γ, hmem⟩ :
          carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a) ∈
        carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
          (m_b := pkg.r ^ pkg.i_cut) (a := a) hM₁ := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let M_big := M₁ * (M_γ * M_γ) * M_lev
  have hM_big : 0 < M_big := Nat.mul_pos (Nat.mul_pos hM₁ (Nat.mul_pos hM_γ hM_γ)) hM_lev
  have hM_sq : 0 < M_γ * M_γ * M_lev := Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev
  have hn_sq : n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_sq :=
    carayolDeepSubgroup_mono pkg hM_sq hM_big ⟨M₁, by dsimp [M_big]; ring⟩ hn
  have hK : γ⁻¹ * n.1 * γ ∈
      carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a :=
    carayolDeepSubgroup_conj_mem 𝒪 d pkg.P_pel.α Q pkg.b hM_γ hM_lev hlev_base hlev_extra
      γ hγ_int hγinv_int hn_sq
  refine ⟨hK, (mem_carayolDeepSubgroup_iff (pkg := pkg) (a := a) hM₁ ⟨γ⁻¹ * n.1 * γ, hK⟩).mpr fun t ↦ ?_⟩
  let u := carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M₁ t
  have hu_mem : (M₁ : ℕ) • u ∈ ℳ := by
    dsimp only [u, carayolDeepTorsionAdele]; rw [nsmul_inv_adelic hM₁]
    have ht2 : carayolDiagEmbE D E t.out.1 * (1 : carayolAdelicUnits D E).val ∈ ℳ := t.out.2
    simpa using ht2
  have hx_mem : (M₁ : ℕ) • u * ((M_γ : ℕ) • (γ⁻¹ : _).val.val) ∈ ℳ :=
    carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hu_mem hγinv_int
  obtain ⟨y, hy, hy_eq⟩ := carayolDeepSubgroup_sub_one_mem 𝒪 d pkg.P_pel.α Q pkg.b hM_big hn hx_mem
  have hz_mem : (M_lev : ℕ) • (y * ((M_γ : ℕ) • γ.val.val)) ∈ ℳ :=
    ℳ.nsmul_mem (carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hy hγ_int) M_lev
  have hscaled : (M₁ * M_γ : ℕ) • (u * (γ⁻¹ * n.1 * γ).val.val - u) =
      (M₁ * M_γ : ℕ) • ((M_lev : ℕ) • (y * ((M_γ : ℕ) • γ.val.val))) :=
    carayolAdelicAlg_ext fun w ↦ by
      have hyw := congrArg (· * carayolEvalAtE D E w γ.val.val) (congrArg (carayolEvalAtE D E w) hy_eq)
      have hgi : carayolEvalAtE D E w (γ⁻¹ : carayolSimilAdelic D d).val.val *
          carayolEvalAtE D E w γ.val.val = 1 := by
        rw [← RingHom.map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one, map_one]
      have hconj : carayolEvalAtE D E w (u * (γ⁻¹ * n.1 * γ).val.val - u) =
          carayolEvalAtE D E w u * carayolEvalAtE D E w (γ⁻¹ : _).val.val *
            carayolEvalAtE D E w (n.1.val.val - 1) * carayolEvalAtE D E w γ.val.val := by
        simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_sub, RingHom.map_mul, map_one,
          mul_sub, sub_mul, mul_one, mul_assoc, hgi]
      simp only [nsmul_eq_mul, map_mul, map_natCast, Nat.cast_mul, M_big] at hyw ⊢
      rw [hconj]
      rw [← mul_assoc (carayolEvalAtE D E w y), (Nat.cast_commute M_γ (carayolEvalAtE D E w y)).symm.eq,
        mul_assoc (M_γ : carayolLocalAlg D E w), ← mul_assoc (M_lev : carayolLocalAlg D E w),
        ← Nat.cast_mul M_lev M_γ, mul_comm M_lev M_γ, Nat.cast_mul]
      simp only [← mul_assoc] at hyw ⊢
      rw [mul_assoc (M₁ : carayolLocalAlg D E w) (M_γ : carayolLocalAlg D E w),
        (Nat.cast_commute M_γ (carayolEvalAtE D E w u)).eq,
        ← mul_assoc (M₁ : carayolLocalAlg D E w), hyw]
  have heq_sub : u * (γ⁻¹ * n.1 * γ).val.val - u = (M_lev : ℕ) • (y * ((M_γ : ℕ) • γ.val.val)) := by
    have h1 := congrArg (((((M₁ * M_γ : ℕ) : ℚ)⁻¹ : E)) • ·) hscaled
    rwa [inv_nsmul_adelic (Nat.mul_pos hM₁ hM_γ), inv_nsmul_adelic (Nat.mul_pos hM₁ hM_γ)] at h1
  rwa [heq_sub]

end MultiDeepConj

section MultiDeepClosure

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

/-- Target scheme family for a multi-deep-leg closure: base `deepFibrePower ν hM_big`, deep legs
`deepFibrePower ν (hM_d s)` (`inl s`), and Kuga–Sato legs `kugaSato ν` (`inr j`). -/
def carayolMultiTarget (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ)
    {M_big : ℕ} (hM_big : 0 < M_big) {J_deep J_leg : Type}
    {M_d : J_deep → ℕ} (hM_d : ∀ s, 0 < M_d s) :
    Option (J_deep ⊕ J_leg) → Over (Spec (CommRingCat.of 𝓡))
  | none => L.deepFibrePower ν hM_big
  | some (.inl s) => L.deepFibrePower ν (hM_d s)
  | some (.inr _) => L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν

/-- Complex point family on `Option (J_deep ⊕ J_leg)`. -/
def carayolMultiPt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big) {J_deep J_leg : Type}
    {M_d : J_deep → ℕ} (hM_d : ∀ s, 0 < M_d s)
    (γ_d : J_deep → carayolSimilAdelic D d) (γ_leg : J_leg → carayolSimilAdelic D d) :
    ∀ o : Option (J_deep ⊕ J_leg), CarayolSimilModuliPoint F D d ν →
      (New.specOver 𝓡 ℂ ⟶ carayolMultiTarget L ν hM_big hM_d o)
  | none, x => L.deepDatumPt hR_alg ν hM_big x
  | some (.inl s), x => L.deepDatumPt hR_alg ν (hM_d s) (x.act (γ_d s))
  | some (.inr j), x => L.datumPt hR_alg ν (x.act (γ_leg j))

/-- Reduced closure of multi-deep-leg and Kuga–Sato legs over `Spec 𝓡`. -/
abbrev CarayolMultiDeepClosure (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big) {J_deep J_leg : Type} [Finite J_deep] [Finite J_leg]
    {M_d : J_deep → ℕ} (hM_d : ∀ s, 0 < M_d s)
    (γ_d : J_deep → carayolSimilAdelic D d) (γ_leg : J_leg → carayolSimilAdelic D d) : Type 1 :=
  New.Variety.ReducedClosure (Z := carayolMultiTarget L ν hM_big hM_d)
    (carayolMultiPt L hR_alg ν hM_big hM_d γ_d γ_leg)

lemma carayolMultiDeepClosure_isProper_and_projective
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J_deep J_leg : Type} [Finite J_deep] [Finite J_leg]
    {M_d : J_deep → ℕ} {hM_d : ∀ s, 0 < M_d s}
    {γ_d : J_deep → carayolSimilAdelic D d} {γ_leg : J_leg → carayolSimilAdelic D d}
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big hM_d γ_d γ_leg) :
    IsProper C.scheme.hom ∧ New.Variety.HasProjEmbedding C.scheme.hom := by
  have _ : ∀ o : Option (J_deep ⊕ J_leg),
      New.Variety.HasProjEmbedding (carayolMultiTarget L ν hM_big hM_d (J_leg := J_leg) o).hom := fun o ↦ by
    cases o with
    | none => exact (L.deepFibrePower_proper_and_proj ν hM_big).2
    | some x => cases x with
      | inl s => exact (L.deepFibrePower_proper_and_proj ν (hM_d s)).2
      | inr j => dsimp only [carayolMultiTarget]; infer_instance
  have h_emb : New.Variety.HasProjEmbedding C.scheme.hom :=
    New.Variety.HasProjEmbedding.of_isClosedImmersion_pi C.incl
  exact ⟨inferInstance, h_emb⟩

theorem carayolMultiDeepClosure_holomorphicAt
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J_deep J_leg : Type} [Finite J_deep] [Finite J_leg]
    {M_d : J_deep → ℕ} {hM_d : ∀ s, 0 < M_d s}
    {γ_d : J_deep → carayolSimilAdelic D d} {γ_leg : J_leg → carayolSimilAdelic D d}
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big hM_d γ_d γ_leg)
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (C.point ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  have _ : IsProper C.scheme.hom := (carayolMultiDeepClosure_isProper_and_projective L hR_alg ν hM_big C).1
  have _ : ∀ o : Option (J_deep ⊕ J_leg),
      New.Variety.HasProjEmbedding (carayolMultiTarget L ν hM_big hM_d (J_leg := J_leg) o).hom := by
    rintro (_ | s | j)
    · exact (L.deepFibrePower_proper_and_proj ν hM_big).2
    · exact (L.deepFibrePower_proper_and_proj ν (hM_d s)).2
    · dsimp only [carayolMultiTarget]; infer_instance
  refine New.HasGermAt.of_jointly_mono (b := (New.specOver 𝓡 ℂ).hom)
    (fun o ↦ C.proj o) (fun h ↦ C.hom_ext h) (fun o ↦ ?_) fun p ↦ by
      by_cases hw : 0 < p.1.im <;> [rw [dite_eq_left_of_eq_true (eq_true hw)]; rw [dite_eq_right_of_eq_false (eq_false hw)]] <;>
        exact (C.point _).w
  rcases o with _ | s | j
  · rw [show (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫ (C.proj none).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.deepDatumPt hR_alg ν hM_big ⟨⟨p.1, hw⟩, g, p.2⟩).left
          else (L.deepDatumPt hR_alg ν hM_big ⟨z₀, g, p.2⟩).left from funext fun p ↦ by
      by_cases hw : 0 < p.1.im <;> [rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)];
          rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]] <;>
        exact congrArg CommaMorphism.left (C.point_comp_proj _ none)]
    exact carayolLevelCover_deepDatumPt_holomorphicAt L hR_alg ν hM_big g z₀ m₀
  · rw [show (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫
          (C.proj (some (.inl s))).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.deepDatumPt hR_alg ν (hM_d s) ⟨⟨p.1, hw⟩, g * γ_d s, p.2⟩).left
          else (L.deepDatumPt hR_alg ν (hM_d s) ⟨z₀, g * γ_d s, p.2⟩).left from funext fun p ↦ by
      by_cases hw : 0 < p.1.im <;> [rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)];
          rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]] <;>
        exact congrArg CommaMorphism.left (C.point_comp_proj _ (some (.inl s)))]
    exact carayolLevelCover_deepDatumPt_holomorphicAt L hR_alg ν (hM_d s) (g * γ_d s) z₀ m₀
  · rw [show (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫
          (C.proj (some (.inr j))).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g * γ_leg j, p.2⟩).left
          else (L.datumPt hR_alg ν ⟨z₀, g * γ_leg j, p.2⟩).left from funext fun p ↦ by
      by_cases hw : 0 < p.1.im <;> [rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)];
          rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]] <;>
        exact congrArg CommaMorphism.left (C.point_comp_proj _ (some (.inr j)))]
    exact carayolLevelCover_datumPt_holomorphicAt L hR_alg ν (g * γ_leg j) z₀ m₀

theorem carayolMultiDeepClosure_exists_finite_dense (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    {J_deep J_leg : Type} [Finite J_deep] [Finite J_leg]
    {M_d : J_deep → ℕ} {hM_d : ∀ s, 0 < M_d s}
    {γ_d : J_deep → carayolSimilAdelic D d} {γ_leg : J_leg → carayolSimilAdelic D d}
    (C : CarayolMultiDeepClosure L hR_alg ν hM_big hM_d γ_d γ_leg) :
    ∃ (ι : Type) (_ : Finite ι) (pts : ι → CarayolSimilModuliPoint F D d ν),
      New.IsDenseFamily fun i ↦ (C.point (pts i)).left := by
  have _ : IsProper C.scheme.hom := (carayolMultiDeepClosure_isProper_and_projective L hR_alg ν hM_big C).1
  have _ : Countable 𝓡 := Subtype.countable
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  have _ : IsLocallyNoetherian C.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  let conj (h : carayolSimilAdelic D d) : carayolSimilAdelic D d →* carayolSimilAdelic D d := MulAut.conj h⁻¹
  have hconj_cont (h : carayolSimilAdelic D d) : Continuous (conj h) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · change Continuous fun x : carayolSimilAdelic D d ↦ (h⁻¹ : _).val.val * x.val.val * h.val.val
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : _).val.val).comp
          (Units.continuous_iff.mp continuous_subtypeVal).1)
    · have hinv : (fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : _).val) =
          fun x ↦ (h⁻¹ : _).val.val * (x.val⁻¹ : _).val * h.val.val := funext fun x ↦ carayolAdelicAlg_ext fun w ↦ by
        change carayolEvalAtE D _ w ((h⁻¹ * x * h)⁻¹ : carayolSimilAdelic D d).val.val = _
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, RingHom.map_mul, mul_assoc]
      change Continuous fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : _).val
      rw [hinv]
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : _).val.val).comp
          (Units.continuous_iff.mp continuous_subtypeVal).2)
  let N_sub (M : ℕ) (hM : 0 < M) : Subgroup (carayolSimilAdelic D d) :=
    (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM).map (𝒦).subtype
  let K' : Subgroup (carayolSimilAdelic D d) :=
    N_sub M_big hM_big ⊓ (⨅ s : J_deep, (N_sub (M_d s) (hM_d s)).comap (conj (γ_d s))) ⊓
      ⨅ j : J_leg, (𝒦).comap (conj (γ_leg j))
  have hK'_open : IsOpen (K' : Set (carayolSimilAdelic D d)) := by
    have hset : (K' : Set (carayolSimilAdelic D d)) =
        ((N_sub M_big hM_big : Set _) ∩ ⋂ s : J_deep, (conj (γ_d s)) ⁻¹' (N_sub (M_d s) (hM_d s) : Set _)) ∩
          ⋂ j : J_leg, (conj (γ_leg j)) ⁻¹' (𝒦 : Set _) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        K', Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
    rw [hset]
    exact ((isOpen_carayolDeepSubgroup hM_big hK_open).inter
      (isOpen_iInter_of_finite fun s ↦ (isOpen_carayolDeepSubgroup (hM_d s) hK_open).preimage (hconj_cont (γ_d s)))).inter
      (isOpen_iInter_of_finite fun j ↦ hK_open.preimage (hconj_cont (γ_leg j)))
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
        (IsLocalRing.closedPoint ℂ) :=
    New.Variety.exists_generic_member C.scheme.hom hU_open hU_conn fun p hp ↦
      carayol_holomorphicAt_congr (carayolMultiDeepClosure_holomorphicAt L hR_alg ν hM_big C g ⟨p.1, hp⟩ p.2)
        (Filter.mem_of_superset (hU_open.mem_nhds hp) fun q hq ↦ by
          change (if hw : 0 < q.1.im then _ else _) = (if hw : 0 < q.1.im then _ else _)
          rw [dite_eq_left (show 0 < q.1.im from hq), dite_eq_left (show 0 < q.1.im from hq)])
  choose p_g hp_g hspec_g using hgen
  refine ⟨S, inferInstance, fun g ↦ ⟨⟨(p_g g.1).1, hp_g g.1⟩, g.1, (p_g g.1).2⟩,
    C.isSeparatingFamily.2.of_specializes fun a ↦ ?_⟩
  obtain ⟨γ_u, hγ_u, s₀, hs₀, k, ⟨⟨⟨k_n, hk_n, rfl⟩, hk_d⟩, hk_j⟩, hg_eq⟩ := hS a.g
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
    rcases o with _ | s₁ | j
    · refine (L.deepDatumPt_eq_iff hR_alg ν hM_big _ _).2 ⟨γ_pos, ⟨k_n, hk_n⟩, hz_eq, hg_eq.symm, fun i ↦ ?_⟩
      rw [hm_eq i, sub_self]; exact Submodule.zero_mem _
    · obtain ⟨ks, hks, hks_eq⟩ := (Subgroup.mem_iInf.mp hk_d) s₁
      refine (L.deepDatumPt_eq_iff hR_alg ν (hM_d s₁) _ _).2 ⟨γ_pos, ⟨ks, hks⟩, hz_eq, ?_, fun i ↦ ?_⟩
      · have hks' : ks.1 = (γ_d s₁)⁻¹ * k_n.1 * γ_d s₁ := hks_eq
        change carayolSimilDiagEmb γ_pos * (s₀ * γ_d s₁) * ks.1 = a.g * γ_d s₁
        rw [hks', hg_eq]; simp only [mul_assoc, mul_inv_cancel_left]; rfl
      · dsimp only [CarayolSimilModuliPoint.act]; rw [hm_eq i, sub_self]; exact Submodule.zero_mem _
    · refine (L.datumPt_eq_iff hR_alg _ _).2 ⟨γ_pos, ⟨(γ_leg j)⁻¹ * k_n.1 * γ_leg j, (Subgroup.mem_iInf.mp hk_j) j⟩,
        hz_eq, by change carayolSimilDiagEmb γ_pos * (s₀ * γ_leg j) * ((γ_leg j)⁻¹ * k_n.1 * γ_leg j) = a.g * γ_leg j
                  rw [hg_eq]; simp only [mul_assoc, mul_inv_cancel_left]; rfl,
        fun i ↦ by dsimp only [CarayolSimilModuliPoint.act]; rw [hm_eq i, sub_self]; exact Submodule.zero_mem _⟩
  refine ⟨⟨s₀, hs₀⟩, ?_⟩; rw [← hC_eq]
  have hsp := hspec_g s₀ ((z' : ℂ), m') z'.im_pos
  rw [dite_eq_left (show 0 < (p_g s₀).1.im from hp_g s₀), dite_eq_left (show 0 < ((z' : ℂ), m').1.im from z'.im_pos)] at hsp
  exact hsp

end MultiDeepClosure

end Lib.HilbertGalois.Carayol