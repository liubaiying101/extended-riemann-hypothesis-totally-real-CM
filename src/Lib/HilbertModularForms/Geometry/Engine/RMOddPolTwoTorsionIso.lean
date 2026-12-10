module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Mathlib.Tactic.Lemma

/-!
# Odd-Polarization Injectivity on `A[2]` and Free `A_U[2]`-Translation Map

1. Using `Odd (Nat.card (RMLevelIndex P e (r² n)))` (from `IsOddPolChoice`, `Odd n`, `Odd r`),
   proves that on any Noetherian local fiber with spanning theta coordinates — **at ALL primes,
   including `p = 2`** — a 2-torsion point `y ∈ A_t[2]` in the kernel of the polarization pairing
   `φ_{N_t}` vanishes (`rm_twoTorsion_pairing_eq_zero_imp_zero`).
2. Constructs the concrete level-translation morphism `rmTranslateLevelMap X` from
   `(rmTwoTorsion X).carrier` into the level ambient product `∏_ω (ℙ^T ⨯ Spec O)` sending
   `(x, y) ↦ ([θ_s(σ_ω(x) + y)]_s)_ω`, and proves `lift structureMap rmTranslateLevelMap` is a
   monomorphism at ALL primes including `p = 2`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

include he hn hr in
/-- `Nat.card (RMLevelIndex P e (r² n))` is odd (hence positive) under `IsOddPolChoice`, `Odd n`,
`Odd r`. -/
lemma odd_card_rmLevelIndex : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hcard : Nat.card (RMLevelIndex P e (r * r * n)) =
      ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
    obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ
    rw [← Nat.card_congr e1.toEquiv, card_rmDualTorsion P he hN0 τ]
  exact hcard ▸ (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow

/-- **Coprime-torsion polarization injectivity (valid at ALL primes including `p = 2`)**:
on any Noetherian local fiber with constant global functions and spanning theta coordinates,
an `m`-torsion point (`Nat.Coprime (Nat.card (RMLevelIndex P e (r² n))) m`) killed by the
polarization pairing `φ_{N_t}` is zero. -/
theorem rm_coprimeTorsion_pairing_eq_zero_imp_zero [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (t : Spec (.of B) ⟶ X.U_ab.toScheme)
    (hconst : HasConstFunctions (X.fiber t).hom)
    (hspan : Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback).isLinearSystem)) = ⊤)
    (y : 𝟙_ (Over (Spec (.of B))) ⟶ X.fiber t)
    {m : ℕ} (hm : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) m)
    (hym : m • y = 0)
    (hker : (X.fiberBundle t).picClass.pairing (toUnit (X.fiber t) ≫ y) (𝟙 (X.fiber t)) = 0) :
    y = 0 := by
  obtain ⟨_, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X t
    (isGroupBaseChange_counit (O := 𝓞 F) t)
  have h_card : Nat.card (RMLevelIndex P e (r * r * n)) • y = 0 :=
    h_theta.card_nsmul_eq_zero_of_isTranslationLift hconst hspan
      (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback)
      (exists_isTranslationLift_iff.mpr hker).choose_spec
  exact (nsmul_eq_zero_iff_of_coprime hm).mp ⟨h_card, hym⟩

/-- **Odd-polarization injectivity on `A[2]` (valid at ALL primes including `p = 2`)**: on any
Noetherian local fiber with constant global functions and spanning theta coordinates, a 2-torsion
point killed by the polarization pairing `φ_{N_t}` is zero. -/
theorem rm_twoTorsion_pairing_eq_zero_imp_zero [Fintype (RMLevelIndex P e (r * r * n))]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (t : Spec (.of B) ⟶ X.U_ab.toScheme)
    (hconst : HasConstFunctions (X.fiber t).hom)
    (hspan : Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback).isLinearSystem)) = ⊤)
    (y : 𝟙_ (Over (Spec (.of B))) ⟶ X.fiber t)
    (hy2 : (2 : ℕ) • y = 0)
    (hker : (X.fiberBundle t).picClass.pairing (toUnit (X.fiber t) ≫ y) (𝟙 (X.fiber t)) = 0) :
    y = 0 :=
  rm_coprimeTorsion_pairing_eq_zero_imp_zero hT X t hconst hspan y
    (odd_card_rmLevelIndex (F := F) (P := P) (e := e) (he := he) (hn := hn)
      (hr := hr)).coprime_two_right hy2 hker

/-- The canonical projective morphism `A_U ⟶ ProjSpace (RMLevelIndex P e (r² n)) ⨯ Spec O` over
`Spec O` defined by the linear system `X.N_U`. -/
def rmEmbedToProjOverO [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    Over.mk (X.A_U.hom ≫ X.U_ab.ι ≫ C.scheme.hom) ⟶
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  have hex := X.embeds.isLinearSystem.exists_hom_projSpace (X.A_U.hom ≫ X.U_ab.ι ≫ C.scheme.hom)
  Over.homMk hex.choose hex.choose_spec.1

theorem rmEmbedToProjOverO_pull [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    ((hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).pull
        (rmEmbedToProjOverO X).left = X.N_U :=
  (X.embeds.isLinearSystem.exists_hom_projSpace
    (X.A_U.hom ≫ X.U_ab.ι ≫ C.scheme.hom)).choose_spec.2

/-- Component `ω` of the 2-torsion translation map `A_U[2] ⟶ ℙ^T ⨯ Spec O`, sending
`(x, y) ↦ emb_{N_U}(σ_ω(x) + y)`. -/
def rmTranslateCoordMap [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    Over.mk ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom) ⟶
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  let shiftω : (rmTwoTorsion X).toOver ⟶ X.A_U :=
    toUnit (rmTwoTorsion X).toOver ≫ X.σ ω + rmTwoTorsionι X
  Over.homMk (shiftω.left ≫ (rmEmbedToProjOverO X).left) (by
    rw [Category.assoc, Over.w]; dsimp only [Over.mk_hom]; rw [Over.w_assoc]; rfl)

/-- The level-translation morphism `A_U[2] ⟶ ∏_ω (ℙ^T ⨯ Spec O)` over `Spec O`. -/
def rmTranslateLevelMap [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    Over.mk ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom) ⟶
      ∏ᶜ fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
        Over.mk (prod.snd :
          ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  Pi.lift (rmTranslateCoordMap X)

/-- **Freeness of 2-torsion translation at ALL primes including `p = 2`**: the pair
`(structureMap, rmTranslateLevelMap)` is a monomorphism (injective on `T`-points for every scheme
`T`, including non-reduced thickenings `Spec k[ε]` in char 2). -/
theorem mono_lift_rmTranslateLevelMap [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    Mono (prod.lift (rmTwoTorsion X).structureMap (rmTranslateLevelMap X).left) := by
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  have ha_base : a ≫ (rmTwoTorsion X).structureMap = b ≫ (rmTwoTorsion X).structureMap := by
    simpa using hab =≫ prod.fst
  have ha_lvl : a ≫ (rmTranslateLevelMap X).left = b ≫ (rmTranslateLevelMap X).left := by
    simpa using hab =≫ prod.snd
  have hπ : (rmTranslateLevelMap X).left ≫
      (Pi.π (fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
        Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)))
        0).left = (rmTranslateCoordMap X 0).left := by
    rw [← Over.comp_left]; exact congrArg Over.Hom.left (by simp [rmTranslateLevelMap])
  have ha0 : a ≫ (rmTranslateCoordMap X 0).left = b ≫ (rmTranslateCoordMap X 0).left := by
    rw [← hπ, ← Category.assoc, ha_lvl, Category.assoc]
  have hσ0 : X.σ 0 = 0 := (AddMonoidHom.mk' X.σ X.σ_add).map_zero
  have h0 : toUnit (rmTwoTorsion X).toOver ≫ X.σ 0 + rmTwoTorsionι X = rmTwoTorsionι X := by
    rw [hσ0, AddMonObj.comp_zero, zero_add]
  have hshift0 : (rmTranslateCoordMap X 0).left =
      (rmTwoTorsionι X).left ≫ (rmEmbedToProjOverO X).left := by
    change (toUnit (rmTwoTorsion X).toOver ≫ X.σ 0 + rmTwoTorsionι X).left ≫
      (rmEmbedToProjOverO X).left = _
    rw [h0]
  have ha0' : (a ≫ (rmTwoTorsionι X).left) ≫ (rmEmbedToProjOverO X).left =
      (b ≫ (rmTwoTorsionι X).left) ≫ (rmEmbedToProjOverO X).left := by
    simpa only [hshift0, Category.assoc] using ha0
  have h_pull : X.N_U.pull (a ≫ (rmTwoTorsionι X).left) =
      X.N_U.pull (b ≫ (rmTwoTorsionι X).left) := by
    rw [← rmEmbedToProjOverO_pull X]
    calc (((hyperplaneBundle _).pull prod.fst).pull (rmEmbedToProjOverO X).left).pull
            (a ≫ (rmTwoTorsionι X).left)
        = ((hyperplaneBundle _).pull prod.fst).pull
            ((a ≫ (rmTwoTorsionι X).left) ≫ (rmEmbedToProjOverO X).left) :=
          (LineBundle.pull_comp _ _ _).symm
      _ = ((hyperplaneBundle _).pull prod.fst).pull
            ((b ≫ (rmTwoTorsionι X).left) ≫ (rmEmbedToProjOverO X).left) := by rw [ha0']
      _ = (((hyperplaneBundle _).pull prod.fst).pull (rmEmbedToProjOverO X).left).pull
            (b ≫ (rmTwoTorsionι X).left) :=
          LineBundle.pull_comp _ _ _
  have h_over : (a ≫ (rmTwoTorsionι X).left) ≫ X.A_U.hom =
      (b ≫ (rmTwoTorsionι X).left) ≫ X.A_U.hom := by
    rw [Category.assoc, Category.assoc, Over.w]
    exact ha_base
  have h_ι : a ≫ (rmTwoTorsionι X).left = b ≫ (rmTwoTorsionι X).left :=
    X.embeds.ext h_pull h_over
  have : Mono (rmTwoTorsionι X) := mono_rmTwoTorsionι X
  let a' : Over.mk (a ≫ (rmTwoTorsion X).structureMap) ⟶ (rmTwoTorsion X).toOver :=
    Over.homMk a rfl
  let b' : Over.mk (a ≫ (rmTwoTorsion X).structureMap) ⟶ (rmTwoTorsion X).toOver :=
    Over.homMk b ha_base.symm
  exact congrArg Over.Hom.left ((cancel_mono (rmTwoTorsionι X)).1 (OverMorphism.ext h_ι :
    a' ≫ rmTwoTorsionι X = b' ≫ rmTwoTorsionι X))

theorem rmTranslateCoordMap_isHomogeneousCoords [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n)))
    (τ : HilbertHalfSpace F) (y : Spec (.of ℂ) ⟶ (rmTwoTorsion X).carrier)
    (hy : y ≫ (rmTwoTorsion X).structureMap = X.ηU τ)
    {v : RMComplexSpace F}
    (hv : (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap v) =
      Over.homMk (y ≫ (rmTwoTorsionι X).left) (by rw [Category.assoc, Over.w]; exact hy)) :
    ((hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords
      (y ≫ (rmTranslateCoordMap X ω).left)
      (fun s ↦ rmLevelThetaCoord P e n r τ s
        (rmLevelLift P e (r ^ i * (r * r * n)) τ ω + v)) := by
  let shiftω : (rmTwoTorsion X).toOver ⟶ X.A_U :=
    toUnit (rmTwoTorsion X).toOver ≫ X.σ ω + rmTwoTorsionι X
  have h_left : y ≫ (rmTranslateCoordMap X ω).left =
      (y ≫ shiftω.left) ≫ (rmEmbedToProjOverO X).left :=
    (Category.assoc y shiftω.left (rmEmbedToProjOverO X).left).symm
  rw [h_left, ← IsHomogeneousCoords.pull_iff, rmEmbedToProjOverO_pull X]
  let y_over : (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ (rmTwoTorsion X).toOver :=
    Over.homMk y (by simp [hy])
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  have h_pt : y_over ≫ shiftω =
      hbc.pointEquiv ((X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω + v)) := by
    have h_u : y_over ≫ toUnit (rmTwoTorsion X).toOver =
        toUnit ((Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ))))) :=
      Subsingleton.elim _ _
    have h_yι : y_over ≫ rmTwoTorsionι X =
        Over.homMk (y ≫ (rmTwoTorsionι X).left) (by rw [Category.assoc, Over.w]; exact hy) :=
      OverMorphism.ext rfl
    have h_σ : toUnit ((Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ))))) ≫ X.σ ω =
        hbc.pointEquiv ((X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
      rw [← X.σ_at ω τ]
      exact OverMorphism.ext (by simp)
    rw [comp_add, ← Category.assoc, h_u, h_yι, h_σ, ← hv, ← map_add, ← map_add]
  have h_pt_left : y ≫ shiftω.left =
      (hbc.pointEquiv ((X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω + v))).left := by
    rw [← h_pt]; rfl
  rw [h_pt_left]
  have h_th := (X.u_theta τ).hasFieldCoords (rmLevelLift P e (r ^ i * (r * r * n)) τ ω + v)
  rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h_th
  rwa [IsGroupBaseChange.pointEquiv_apply, Over.comp_left]

end Lib.HilbertModularForms.Geometry.Engine
