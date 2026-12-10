module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpecAux
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruence
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisPerm
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal

/-!
# Split-place Kuga–Sato Hecke Galois cover of a level cover

Proves:
1. `CarayolSimilSplitCoverGeom` & `CarayolSimilSplitCoverGeom.toCoverData`: the geometric part of
   `CarayolSimilSplitCoverData` (all fields except the congruence relations).
2. `CarayolLevelCoverDatum.datumPt_fibre_of_int`: fibres of `L.datumPt` are `K_Y`-orbits on any
   `CarayolSimilGraphClosure` tower with `adelicCarayolOrder`-integral legs.
3. `carayolLevelCover_splitCoverGeom`: at a good split place `w`, the Kuga–Sato variety of a level
   cover `L` carries a `K_Y ⧸ carayolLegCore` Galois Hecke cover with integral isogeny legs
   `(1, h_L^{isog}, h_⊤^{isog})`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitCoverGeom

/-- Geometric part of `CarayolSimilSplitCoverData` at a split place `wE` (`wE.q = (wE.below F).q`):
a proper reduced projective Galois cover `π₁ : W ⟶ Y` with `Δ`-invariant legs `uT`, `uS`. -/
structure CarayolSimilSplitCoverGeom (F : Type) [Field F] [NumberField F]
    (R : Type) [CommRing R] (Y : Over (Spec (CommRingCat.of R)))
    {E : Type} [Field E] [NumberField E] [Algebra F E] (wE : New.FinPlace E)
    [Fintype (CarayolDim1Subspace wE)] where
  hwE_q : wE.q = (wE.below F).q
  W : Over (Spec (CommRingCat.of R))
  [isProperW : IsProper W.hom]
  [isReducedW : AlgebraicGeometry.IsReduced W.left]
  [projW : New.Variety.HasProjEmbedding W.hom]
  Δ : FiniteGrp.{0}
  deck : Δ.toGrp →* CategoryTheory.End W
  π₁ : W ⟶ Y
  uT : CarayolDim1Subspace wE → (W ⟶ Y)
  uS : Unit → (W ⟶ Y)
  hG : New.Variety.IsGaloisCovering π₁ deck
  hinvT : ∀ g : Δ.toGrp, ∃ σ : CarayolDim1Subspace wE ≃ CarayolDim1Subspace wE,
    ∀ i, (deck g).asHom ≫ uT i = uT (σ i)
  hinvS : ∀ g : Δ.toGrp, ∃ σ : Unit ≃ Unit, ∀ j, (deck g).asHom ≫ uS j = uS (σ j)

attribute [instance] CarayolSimilSplitCoverGeom.isProperW
  CarayolSimilSplitCoverGeom.isReducedW

/-- Completes `G : CarayolSimilSplitCoverGeom` at `wE` to `CarayolSimilSplitCoverData` at
`v = wE.below F` from the two congruence relations. -/
def CarayolSimilSplitCoverGeom.toCoverData {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R New.Ω]
    {Y : Over (Spec (CommRingCat.of R))} {E : Type} [Field E] [NumberField E] [Algebra F E]
    [Algebra E New.Ω] [IsScalarTower F E New.Ω] {wE : New.FinPlace E}
    [Fintype (CarayolDim1Subspace wE)]
    (G : CarayolSimilSplitCoverGeom F R Y wE)
    (h_cong_away : ∀ (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
      (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
      A.valuation p < 1 → (wE.below F).q = p ^ f →
      New.Variety.CongruenceRelation (carayolLegMult (p ^ f))
        (algebraMap (CommRingCat.of R) New.Ω ⁻¹' A.nonunits) p
        (fun idx ↦ carayolLegExp idx * f) (carayolLegMap G.π₁ G.uT G.uS))
    (h_cong_at_ell : ∀ (ℓ : ℕ) [New.ThePrime ℓ] (A : New.ClosurePlace), New.IsPlaceOver A wE →
      (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
      ∀ f : ℕ, wE.q = ℓ ^ f →
      New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
        {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
        ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap G.π₁ G.uT G.uS)) :
    CarayolSimilSplitCoverData (F := F) R Y E (wE.below F) where
  wE := wE
  hwE_below := rfl
  hwE_q := G.hwE_q
  W := G.W
  Δ := G.Δ
  deck := G.deck
  π₁ := G.π₁
  uT := G.uT
  uS := G.uS
  hG := G.hG
  hinvT := G.hinvT
  hinvS := G.hinvS
  h_cong_away := h_cong_away
  h_cong_at_ell := h_cong_at_ell

end SplitCoverGeom

/-- Integral polarized isogeny legs `(1, h_L^{isog}, h_⊤^{isog})` at a split place `w`. -/
abbrev carayolIsogLegs {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    CarayolLegIdx (CarayolDim1Subspace (w.below F)) Unit → carayolSimilAdelic D d :=
  carayolGenLegToElem (fun L : CarayolDim1Subspace (w.below F) ↦
    carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v L.1)
    (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v ⊤)

section LevelCoverSplitCover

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

private lemma canonPeriodLattice_le_mul (g t : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (ht : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b,
      u * t.val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) :
    carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b g z ≤
      carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b (g * t) z := by
  dsimp only [carayolCanonPeriodLattice]
  refine Submodule.span_mono (Set.image_mono fun y hy ↦ ?_)
  have hy' : carayolDiagEmbE D (cmCompositum F d) y *
      ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.val).val ∈ ℳ := hy
  change carayolDiagEmbE D (cmCompositum F d) y *
    ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * t).val).val ∈ ℳ
  rw [Subgroup.coe_mul, ← mul_assoc, Units.val_mul, ← mul_assoc]
  exact ht _ hy'

/-- Fibres of `L.datumPt` are `K_Y`-orbits on a `CarayolSimilGraphClosure` tower whose legs
`γ₀ i` lie in `adelicCarayolOrder` (so `ℳ · (q γ₀ i) ⊆ ℳ`). -/
theorem CarayolLevelCoverDatum.datumPt_fibre_of_int (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) {ν : ℕ}
    {N : Subgroup 𝒦} [Finite (𝒦 ⧸ N)] {I₀ : Type} [Finite I₀] {γ₀ : I₀ → carayolSimilAdelic D d}
    (hγ : ∀ i, (γ₀ i).val.val ∈ adelicCarayolOrder 𝒪 d)
    (C : CarayolSimilGraphClosure (L.datumPt hR_alg ν) (carayolSimilTowerPairs 𝒦 N γ₀))
    (x y : CarayolSimilModuliPoint F D d ν) (hxy : L.datumPt hR_alg ν x = L.datumPt hR_alg ν y) :
    ∃ κ : 𝒦, C.point (x.act κ⁻¹.1) = C.point y := by
  obtain ⟨γ, k, hz, hg, hm⟩ := (L.datumPt_eq_iff hR_alg x y).1 hxy
  refine ⟨k⁻¹, C.hom_ext fun j ↦ ?_⟩
  rw [C.point_comp_proj, C.point_comp_proj]
  have ht : ∀ u ∈ ℳ, u * (carayolSimilTowerPairs 𝒦 N γ₀ j).val.val ∈ ℳ := fun u hu ↦ by
    change u * (j.1.out.1 * γ₀ j.2 : carayolSimilAdelic D d).val.val ∈ ℳ
    rw [Subgroup.coe_mul, Units.val_mul, ← mul_assoc]
    exact carayolSelfDualAdelicLat_mul_right 𝒪 d _ Q pkg.b (j.1.out.2.1.2.1 u hu).1 (hγ j.2)
  refine (L.datumPt_eq_iff hR_alg _ _).2 ⟨γ, 1, hz, ?_, fun i ↦
    canonPeriodLattice_le_mul y.g _ y.z ht (hm i)⟩
  change carayolSimilDiagEmb γ * (x.g * (k⁻¹⁻¹ : 𝒦).1 * carayolSimilTowerPairs 𝒦 N γ₀ j) *
    (1 : 𝒦).1 = y.g * carayolSimilTowerPairs 𝒦 N γ₀ j
  rw [inv_inv, Subgroup.coe_one, mul_one, ← hg]
  simp only [mul_assoc]

/-- **Split-place Kuga–Sato Hecke Galois cover of a level cover** (Milestone B(a)): at a good split
place `w` (`star w ≠ w`, `w.q = (w.below F).q`, `K_Y` maximal compact at `{w, star w}`), the
Kuga–Sato variety `Y_ν` of `L` carries `G : CarayolSimilSplitCoverGeom` at `w` with
`Δ = K_Y ⧸ carayolLegCore K_Y (carayolIsogLegs …)`, whose legs are
`pt x ≫ π₁ = datumPt x`, `pt x ≫ uT (e L) = datumPt (x.act h_L^{isog})`,
`pt x ≫ uS () = datumPt (x.act h_⊤^{isog})` (`e = carayolSplitDim1Equiv w hw_q`). -/
theorem carayolLevelCover_splitCoverGeom (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q) [Fintype (CarayolDim1Subspace w)]
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈
            New.LocInt (star w))
    (hK_in : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w → w' ≠ star w →
        ∃ k₀ ∈ 𝒦, carayolEvalAtE D (cmCompositum F d) w' u.val.val =
          carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w u.val.val ∈ localCarayolOrder 𝒪 d w →
      carayolEvalAtE D (cmCompositum F d) w (u⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d w → u ∈ 𝒦)
    (hK_out : ∀ k ∈ 𝒦,
      carayolEvalAtE D (cmCompositum F d) w k.val.val ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D (cmCompositum F d) w (k⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    (h_neat : ∀ (y : CarayolSimilModuliPoint F D d ν)
      (i : CarayolLegIdx (CarayolDim1Subspace (w.below F)) Unit) (m : 𝒦),
      L.datumPt hR_alg ν (y.act (m.1 * carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v i)) =
        L.datumPt hR_alg ν (y.act (carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v i)) →
      (carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v i)⁻¹ * m.1 *
        carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v i ∈ 𝒦)
    (h_surj : ∀ [Finite (𝒦 ⧸ carayolLegCore 𝒦 (carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v))]
      (C : CarayolSimilGraphClosure (L.datumPt hR_alg ν)
      (carayolSimilTowerPairs 𝒦 (carayolLegCore 𝒦 (carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v))
        (carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v))), Function.Surjective C.point) :
    ∃ (G : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) w)
      (pt : CarayolSimilModuliPoint F D d ν → (New.specOver 𝓡 ℂ ⟶ G.W)),
      New.IsSeparatingFamily (fun x ↦ (pt x).left) ∧
      (∀ x, pt x ≫ G.π₁ = L.datumPt hR_alg ν x) ∧
      (∀ x (L' : CarayolDim1Subspace (w.below F)), pt x ≫ G.uT (carayolSplitDim1Equiv w hw_q L') =
        L.datumPt hR_alg ν (x.act (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v L'.1))) ∧
      (∀ x, pt x ≫ G.uS () =
        L.datumPt hR_alg ν (x.act (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v ⊤))) := by
  classical
  have : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  let legs := carayolIsogLegs (f := f) hp hdvd hcop w hstar φ_v
  have h_stab (x : CarayolSimilModuliPoint F D d ν) {κ : 𝒦} :
      L.datumPt hR_alg ν (x.act κ.1) = L.datumPt hR_alg ν x := L.datumPt_act_mem_KY hR_alg x κ.2
  have hint : ∀ i, (legs i).val.val ∈ adelicCarayolOrder 𝒪 d := by
    rintro (⟨⟩ | L' | ⟨⟩)
    · exact (adelicCarayolOrder 𝒪 d).one_mem
    · exact carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st _
    · exact carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st _
  have hinv_isog (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
      ((p ^ f) ^ 2 : ℕ) • ((carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A)⁻¹ :
        carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := fun w' ↦ by
    have h1 := (carayolHeckeIsogElem_inv_ann hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A).1 w'
    rw [map_natCast] at h1
    rw [nsmul_eq_mul, RingHom.map_mul, map_natCast (carayolEvalAtE D (cmCompositum F d) w')]
    exact h1
  have hinv : ∀ i, ((p ^ f) ^ 2 : ℕ) • ((legs i)⁻¹ : carayolSimilAdelic D d).val.val ∈
      adelicCarayolOrder 𝒪 d := by
    rintro (⟨⟩ | L' | ⟨⟩)
    · change ((p ^ f) ^ 2 : ℕ) • ((1 : carayolSimilAdelic D d)⁻¹).val.val ∈ _
      rw [inv_one]; exact (adelicCarayolOrder 𝒪 d).nsmul_mem (adelicCarayolOrder 𝒪 d).one_mem _
    · exact hinv_isog _
    · exact hinv_isog _
  have hM_γ : 0 < (p ^ f) ^ 2 := pow_pos (pow_pos hp.pos f) 2
  have hle : carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev) ≤
      carayolLegCore 𝒦 legs := fun m hm q j ↦ by
    have hm' := (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev)).conj_mem m hm q⁻¹
    have hc := carayolDeepSubgroup_conj_mem 𝒪 d _ Q pkg.b hM_γ hM_lev hlev_base hlev_extra (legs j)
      ((adelicCarayolOrder 𝒪 d).nsmul_mem (hint j) _) (hinv j) hm'
    convert hc using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group
  have := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) (Nat.mul_pos (Nat.mul_pos hM_γ hM_γ) hM_lev)
  have := finite_quot_carayolLegCore hle
  obtain ⟨W, hWp, hWr, hWe, pt, π₁, uT, uS, deck, hsep, hπ, huT, huS, hG, hinvT, hinvS⟩ :=
    carayolSimilLegCover_isGaloisCovering_and_invariant (L.datumPt hR_alg ν) 𝒦 (carayolLegCore 𝒦 legs)
      _ _ (fun g ↦ carayolHeckeIsogElem_top_comm hp hdvd hcop w hstar φ_v g)
      (L.datumPt_isDenseFamily hR_alg ν) h_stab
      (fun x i _ hn ↦ carayolSimil_deep_of_legCore h_stab x i hn) (fun C ↦ h_surj C)
      (fun C x y hxy ↦ L.datumPt_fibre_of_int hR_alg hint C x y hxy)
      (fun C ↦ carayolSimil_free_of_neat h_stab h_neat C)
      (fun κ ↦ carayolLevelCover_maxCompact_left_perm hp hdvd hcop w hstar hw_q φ_v hφ_w hK_in
        hK_out κ⁻¹)
  let e := carayolSplitDim1Equiv w hw_q
  refine ⟨
    { hwE_q := hw_q, W := W, Δ := FiniteGrp.of (𝒦 ⧸ carayolLegCore 𝒦 legs), deck := deck, π₁ := π₁
      uT := fun L' ↦ uT (e.symm L'), uS := uS, hG := hG, hinvT := fun g ↦ ?_, hinvS := hinvS },
    pt, hsep, hπ, fun x L' ↦ ?_, huS⟩
  · obtain ⟨σ, hσ⟩ := hinvT g
    exact ⟨e.symm.trans (σ.trans e), fun i ↦ by simp [hσ]⟩
  · simpa [e] using huT x L'

end LevelCoverSplitCover

end Lib.HilbertGalois.Carayol
