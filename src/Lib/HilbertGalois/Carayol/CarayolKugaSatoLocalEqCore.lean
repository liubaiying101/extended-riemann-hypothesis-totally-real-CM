module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpec
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCoreAux

/-!
# Carayol LocalEq Core: Congruence Relations for `CarayolSimilSplitCoverGeom` & `HeckeTowerAt`

1. `CarayolSimilSplitCoverDataAt`, `CarayolSimilSplitCoverGeom.toCoverDataAt`,
   `CarayolKugaSatoHeckeTowerAt`, and `carayolSimil_kugaSatoHeckeTowerAt`: split-place Galois
   cover and Hecke tower carrying `New.IsPlaceOver A wE` in `h_cong_away` / `es_away` as well as
   `h_cong_at_ell` (matching `CarayolSymplecticRealizationProp`).
2. `carayolSplitCoverGeom_congruenceRelation`: lifts any `G : CarayolSimilSplitCoverGeom`
   equipped with a finite dense complex family matching its legs via
   `New.exists_valuative_arc_of_isDenseFamily` + `carayolLevelCover_arc_factorsThrough_sup` +
   `carayol_kugaSato_congruenceRelation` to discharge both `h_cong_away` and `h_cong_at_ell`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Submodule
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

section CoverAndTowerAt

/-- Concrete split-place Galois cover & congruence package for `G'(𝔸_f)` Kuga–Sato `Y`, with
`New.IsPlaceOver A wE` in `h_cong_away` and `h_cong_at_ell`. -/
structure CarayolSimilSplitCoverDataAt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (R : Type) [CommRing R] [IsNoetherianRing R]
    [Algebra R New.Ω] (Y : Over (Spec (CommRingCat.of R)))
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω] (v : New.FinPlace F) where
  wE : New.FinPlace E
  hwE_below : wE.below F = v
  hwE_q : wE.q = v.q
  [fintypeSub : Fintype (CarayolDim1Subspace wE)]
  W : Over (Spec (CommRingCat.of R))
  [isProperW : IsProper W.hom]
  [isReducedW : AlgebraicGeometry.IsReduced W.left]
  Δ : FiniteGrp.{0}
  deck : Δ.toGrp →* CategoryTheory.End W
  π₁ : W ⟶ Y
  uT : CarayolDim1Subspace wE → (W ⟶ Y)
  uS : Unit → (W ⟶ Y)
  hG : New.Variety.IsGaloisCovering π₁ deck
  hinvT : ∀ g : Δ.toGrp, ∃ σ : CarayolDim1Subspace wE ≃ CarayolDim1Subspace wE,
    ∀ i, (deck g).asHom ≫ uT i = uT (σ i)
  hinvS : ∀ g : Δ.toGrp, ∃ σ : Unit ≃ Unit, ∀ j, (deck g).asHom ≫ uS j = uS (σ j)
  h_cong_away : ∀ (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace), New.IsPlaceOver A wE →
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    A.valuation p < 1 → v.q = p ^ f →
    New.Variety.CongruenceRelation (carayolLegMult (p ^ f))
      (algebraMap (CommRingCat.of R) New.Ω ⁻¹' A.nonunits) p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)
  h_cong_at_ell : ∀ (ℓ : ℕ) [New.ThePrime ℓ] (A : New.ClosurePlace), New.IsPlaceOver A wE →
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    ∀ f : ℕ, wE.q = ℓ ^ f →
    New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
      {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
      ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)

attribute [instance] CarayolSimilSplitCoverDataAt.fintypeSub
  CarayolSimilSplitCoverDataAt.isProperW CarayolSimilSplitCoverDataAt.isReducedW

/-- Completes `G : CarayolSimilSplitCoverGeom` at `wE` to `CarayolSimilSplitCoverDataAt` at
`v = wE.below F` from the two congruence relations (with `New.IsPlaceOver A wE`). -/
def CarayolSimilSplitCoverGeom.toCoverDataAt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R New.Ω]
    {Y : Over (Spec (CommRingCat.of R))} {E : Type} [Field E] [NumberField E] [Algebra F E]
    [Algebra E New.Ω] [IsScalarTower F E New.Ω] {wE : New.FinPlace E}
    [Fintype (CarayolDim1Subspace wE)]
    (G : CarayolSimilSplitCoverGeom F R Y wE)
    (h_cong_away : ∀ (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace), New.IsPlaceOver A wE →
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
    CarayolSimilSplitCoverDataAt (F := F) R Y E (wE.below F) where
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

/-- `CarayolKugaSatoHeckeTower` variant recording the split place `wE v` above `v` and carrying
`New.IsPlaceOver A (wE v)` in `es_away`. -/
structure CarayolKugaSatoHeckeTowerAt {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (ℓ : ℕ) [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    (R : Subalgebra (𝓞 E) E) [IsNoetherianRing R] (n : ℕ) where
  wE : New.FinPlace F → New.FinPlace E
  hwE_below : ∀ v, (wE v).below F = v
  hwE_q : ∀ v, (wE v).q = v.q
  Y : Over (Spec (CommRingCat.of R))
  [isProperY : IsProper Y.hom]
  [isChartedR : New.Variety.IsCharted Y (CommRingCat.of R)]
  [isChartedΩ : New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
  T_op : New.FinPlace F → Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))
  S_op : New.FinPlace F → Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))
  comm_galois : ∀ (v : New.FinPlace F) (g : Gal(New.Ω/E)),
    Commute (T_op v)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n g) ∧
    Commute (S_op v)
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y n g)
  es_away : ∀ (v : New.FinPlace F) (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
    New.IsPlaceOver A (wE v) →
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    IsUnit (ℓ : A) → A.valuation p < 1 → v.q = p ^ f →
    ∀ s : Gal(New.Ω/E), New.IsFrob A (p ^ f) s⁻¹ →
    ∀ x, New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y n (s ^ 2) x -
      T_op v (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y n s x) +
      ((v.q : ℕ) : ℚ_[ℓ]) • S_op v x = 0

attribute [instance] CarayolKugaSatoHeckeTowerAt.isProperY
  CarayolKugaSatoHeckeTowerAt.isChartedR CarayolKugaSatoHeckeTowerAt.isChartedΩ

/-- Concrete Kuga–Sato Hecke tower assembly from `CarayolSimilSplitCoverDataAt`: produces
`CarayolKugaSatoHeckeTowerAt`, Galois commutativity, away-from-`ℓ` Eichler–Shimura, and
crystalline `IsGoodAt` + `PolyKillsAt` at `wE u ∣ u ∣ ℓ`. -/
theorem carayolSimil_kugaSatoHeckeTowerAt {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν n : ℕ)
    [New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of R)]
    [New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of New.Ω)]
    {dY : ℕ} [SmoothOfRelativeDimension dY (G.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (cover : ∀ v : New.FinPlace F,
      CarayolSimilSplitCoverDataAt (F := F) R (G.toUniversalData.toIntegralCurve.kugaSato ν)
        (cmCompositum F d) v) :
    ∃ (H : CarayolKugaSatoHeckeTowerAt (F := F) ℓ (cmCompositum F d) R n)
      (hY : H.Y = G.toUniversalData.toIntegralCurve.kugaSato ν),
      H.wE = (fun v ↦ (cover v).wE) ∧
      (∀ v, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
          ((cover v).π₁ ≫ eqToHom hY.symm) (fun i ↦ (cover v).uT i ≫ eqToHom hY.symm) (H.T_op v) ∧
        IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
          ((cover v).π₁ ≫ eqToHom hY.symm) (fun j ↦ (cover v).uS j ≫ eqToHom hY.symm) (H.S_op v)) ∧
      (∀ (u : New.FinPlace F) (_hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal)
        (A : New.ClosurePlace) (_hA : New.IsPlaceOver A (cover u).wE),
        (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
        ∀ (N : ℕ) (r : New.GalRep ℓ (cmCompositum F d) (Fin N)) (aT aS : PadicAlgCl ℓ)
          (Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op H.Y) →ₗ[ℚ_[ℓ]]
            Fin N → PadicAlgCl ℓ),
          New.Variety.IsEigenQuotient
            (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
              (New.decompGroup Gal(New.Ω/cmCompositum F d) A) H.Y n)
            (fun _ : Unit ↦ carayolSlotOp (H.T_op u) (H.S_op u)) (carayolSlotVal aT aS)
            (r.comp (New.decompGroup Gal(New.Ω/cmCompositum F d) A).subtype) (fun _ : Unit ↦ Fmap) →
          New.GaloisRep.IsGoodAt r A ∧
          ∀ s : Gal(New.Ω/cmCompositum F d), New.IsFrob A (cover u).wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q aT aS)) := by
  have : IsProper (G.toUniversalData.toIntegralCurve.kugaSato ν).hom :=
    G.toUniversalData.toIntegralCurve.kugaSato_isProper ν
  choose T_op S_op hT hS h_away h_ell using fun v : New.FinPlace F ↦
    carayol_kugaSato_eichler_shimura_away_and_at_ell (F := F) (E := cmCompositum F d)
      (ℓ := ℓ) (d := dY) (cover v).π₁ (cover v).uT (cover v).uS (cover v).hG (cover v).hinvT
      (cover v).hinvS n
  have hcomm (v : New.FinPlace F) (g : Gal(New.Ω/cmCompositum F d)) :=
    let h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) (cover v).hG n
    And.intro
      (isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/cmCompositum F d) n
        (cover v).π₁ (cover v).uT h_inj (hT v) g)
      (isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/cmCompositum F d) n
        (cover v).π₁ (cover v).uS h_inj (hS v) g)
  refine ⟨⟨fun v ↦ (cover v).wE, fun v ↦ (cover v).hwE_below, fun v ↦ (cover v).hwE_q,
    G.toUniversalData.toIntegralCurve.kugaSato ν, T_op, S_op, hcomm,
    fun v p f _ A hA hR hℓ hp hvq s hs x ↦ by
      simpa [hvq] using h_away v p f A hR hℓ hp ((cover v).h_cong_away p f A hA hR hp hvq) s hs x⟩,
    rfl, rfl, fun v ↦ ⟨by simpa using hT v, by simpa using hS v⟩, fun u hu_ell A hA hR N r aT aS Fmap h_eig ↦
      h_ell u u hu_ell (cover u).wE (cover u).hwE_below (cover u).hwE_q A hA hR
        ((cover u).h_cong_at_ell ℓ A hA hR) N r aT aS Fmap h_eig⟩

end CoverAndTowerAt

section CongruenceRelationFromGeom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Main Milestone C theorem**: upgrades any `G : CarayolSimilSplitCoverGeom` at a good split
place `w` equipped with a finite dense complex family matching its legs to full
`CarayolSimilSplitCoverDataAt`, discharging both `h_cong_away` (with `New.IsPlaceOver A w`) and
`h_cong_at_ell`. -/
theorem carayolSplitCoverGeom_congruenceRelation {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    (ν : ℕ) {p₀ f₀ : ℕ} (hp₀ : p₀.Prime) (hf₀ : 1 ≤ f₀) {b₀ : ℤ}
    (hdvd₀ : (p₀ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop₀ : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p₀ : (p₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w₀ : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hw_q_pf₀ : w.q = p₀ ^ f₀) (hstar : star w ≠ w)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
        M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d (star w)
          ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    [Fintype (CarayolDim1Subspace w)]
    (G : CarayolSimilSplitCoverGeom F
      (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
      (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) w)
    {ι : Type} [Finite ι] (pts : ι → CarayolSimilModuliPoint F D d ν)
    (pt : ι → (New.specOver (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
      ℂ ⟶ G.W))
    (h_dense : New.IsDenseFamily (fun i ↦ (pt i).left))
    (hπ : ∀ i, pt i ≫ G.π₁ = L.datumPt hR_alg ν (pts i))
    (huT : ∀ i (L' : CarayolDim1Subspace (w.below F)),
      pt i ≫ G.uT (carayolSplitDim1Equiv w G.hwE_q L') =
        L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v L'.1)))
    (huS : ∀ i, pt i ≫ G.uS () =
      L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v ⊤))) :
    let R' := carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
    haveI : IsNoetherianRing R' := (carayolLevelLocRing_properties hw_lev).1
    Nonempty (CarayolSimilSplitCoverDataAt (F := F) R'
      (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) (cmCompositum F d) (w.below F)) := by
  let 𝓡 := carayolLevelLocRing D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  refine ⟨G.toCoverDataAt ?_ ?_⟩
  · intro p f _ A hA hR_A hval_p hvq
    exact carayolSplitCoverGeom_cong_common L hR_alg ν hp₀ hf₀ hdvd₀ hcop₀ w hw_p₀ hβ_w₀
      hw_q_pf₀ hstar hw_not_neg φ_v hmax_v hφ_w hφ_st hα_unit G pts pt h_dense hπ huT huS A hA
      hR_A hval_p (G.hwE_q.trans hvq) (algebraMap (CommRingCat.of 𝓡) New.Ω ⁻¹' A.nonunits)
      fun a_int ha ↦ by
        have hlt : A.valuation (algebraMap 𝓡 New.Ω (algebraMap (𝓞 (cmCompositum F d)) 𝓡 a_int)) < 1 := by
          rw [← IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) 𝓡 New.Ω,
            IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) (cmCompositum F d) New.Ω]
          exact (hA a_int).mpr ha
        exact A.mem_nonunits_iff.mpr hlt
  · intro ℓ _ A hA hR_A f hwq
    have h_ell_w : (ℓ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
      have hf_ne : f ≠ 0 := fun h0 ↦ w.one_lt_q.ne' (by rw [hwq, h0, pow_zero])
      have hpow : (ℓ : 𝓞 (cmCompositum F d)) ^ f ∈ w.asIdeal := by
        simpa [hwq] using Ideal.absNorm_mem w.asIdeal
      exact w.isPrime.mem_of_pow_mem f hpow
    have hval_ell : A.valuation ℓ < 1 := by simpa using (hA ℓ).mpr h_ell_w
    exact carayolSplitCoverGeom_cong_common L hR_alg ν hp₀ hf₀ hdvd₀ hcop₀ w hw_p₀ hβ_w₀
      hw_q_pf₀ hstar hw_not_neg φ_v hmax_v hφ_w hφ_st hα_unit G pts pt h_dense hπ huT huS A hA
      hR_A hval_ell hwq _ fun a_int ha ↦ by
        change A.valuation (algebraMap 𝓡 New.Ω (algebraMap (𝓞 (cmCompositum F d)) 𝓡 a_int)) < 1
        rw [← IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) 𝓡 New.Ω,
          IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) (cmCompositum F d) New.Ω]
        exact (hA a_int).mpr ha

end CongruenceRelationFromGeom

end Lib.HilbertGalois.Carayol
