module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.LineBundlePow
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma

/-!
# Rigidified 2-Torsion Trivialization of `N^{⊗ 4}|_{A[2]}` and Section `f₀`

Constructs the rigidified global frame `rmRigidTwoFrame X` of `[2]^* N_U ⊗ π^* L₀^{⊗ 3} ⊗ N_U^{-⊗ 4}`
on `X.A_U.left` normalized to `1` along `X.σ 0`, evaluates it at complex uniformisation points via
Appell–Humbert constancy, and restricts to `rmTwoTorsion X` to produce `rmTwoTorsionTheta4Section X`,
a global section of `lineBundlePow (L₀.pull p₂) 4` with complex value `rmTwoTorsionTheta4 / θ_k(0)^4`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Topology
namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  (X : RMConcreteFamily P he hn hr hr1 i ιO C)

/-- The difference bundle `[2]^* N_U ⊗ π^* L₀^{⊗ 3} ⊗ N_U^{-⊗ 4}` on `X.A_U.left`. -/
def rmTwoPullBundle : New.LineBundle X.A_U.left
    ((RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r * r * n)) × RMLevelIndex P e (r * r * n)) :=
  ((X.N_U.pull ((2 : ℕ) • 𝟙 X.A_U).left).mul
    (lineBundlePow (((levelCoordBundle C 0).pull X.U_ab.ι).pull X.A_U.hom) 3)).mul
    (lineBundlePow X.N_U 4).inv

private lemma rmTwoPullBundle_opens (q) : (rmTwoPullBundle X).opens q =
    (((2 : ℕ) • 𝟙 X.A_U).left ⁻¹ᵁ X.N_U.opens q.1.1 ⊓
      X.A_U.hom ⁻¹ᵁ ((levelCoordBundle C 0).pull X.U_ab.ι).opens q.1.2) ⊓ X.N_U.opens q.2 := rfl

private lemma rmTwoPullBundle_transition (p q) (A : CommRingCat) (t : Spec A ⟶ X.A_U.left) :
    (rmTwoPullBundle X).transition p q A t =
      X.N_U.transition p.1.1 q.1.1 A (t ≫ ((2 : ℕ) • 𝟙 X.A_U).left) *
        (((levelCoordBundle C 0).pull X.U_ab.ι).transition p.1.2 q.1.2 A (t ≫ X.A_U.hom)) ^ 3 *
        (X.N_U.transition q.2 p.2 A t) ^ 4 := rfl

private lemma sigma_zero_eq_zero : X.σ 0 = 0 := (AddMonoidHom.mk' X.σ X.σ_add).map_zero
private lemma sigma_zero_comp_hom : (X.σ 0).left ≫ X.A_U.hom = 𝟙 X.U_ab.toScheme := (X.σ 0).w
private lemma twoTorsionι_comp_hom : (rmTwoTorsionι X).left ≫ X.A_U.hom = (rmTwoTorsion X).structureMap := (rmTwoTorsionι X).w

private lemma sigma_zero_comp_mul2 : (X.σ 0).left ≫ ((2 : ℕ) • 𝟙 X.A_U).left = (X.σ 0).left :=
  congrArg Over.Hom.left (show X.σ 0 ≫ ((2 : ℕ) • 𝟙 X.A_U) = X.σ 0 by
    rw [AddMonObj.comp_nsmul, Category.comp_id, sigma_zero_eq_zero, smul_zero])

private lemma twoTorsionι_comp_mul2 :
    (rmTwoTorsionι X).left ≫ ((2 : ℕ) • 𝟙 X.A_U).left = (rmTwoTorsion X).structureMap ≫ (X.σ 0).left :=
  congrArg Over.Hom.left (show rmTwoTorsionι X ≫ ((2 : ℕ) • 𝟙 X.A_U) = toUnit (rmTwoTorsion X).toOver ≫ X.σ 0 by
    rw [AddMonObj.comp_nsmul, Category.comp_id, rmTwoTorsionι_two_smul X, sigma_zero_eq_zero, AddMonObj.comp_zero])

/-- From the parallelogram law on `X.N_U`, `[2]^* N_U ⊗ π^* L₀^{⊗ 3} ≅ N_U^{⊗ 4}` on `X.A_U`. -/
theorem rmTwoPullBundle_isIsomorphic :
    ((X.N_U.pull ((2 : ℕ) • 𝟙 X.A_U).left).mul
      (lineBundlePow (((levelCoordBundle C 0).pull X.U_ab.ι).pull X.A_U.hom) 3)).IsIsomorphic
      (lineBundlePow X.N_U 4) := by
  rw [← New.LineBundle.picClass_eq_iff, LineBundle.picClass_mul, lineBundlePow_picClass, lineBundlePow_picClass]
  have hpar := X.parallelogram (T := X.A_U) (𝟙 X.A_U) (𝟙 X.A_U)
  have h0_eq : (0 : X.A_U ⟶ X.A_U) = toUnit X.A_U ≫ X.σ 0 := by rw [sigma_zero_eq_zero, AddMonObj.comp_zero]
  have h0_pic : X.N_U.picClass.atPoint (0 : X.A_U ⟶ X.A_U) =
      (((levelCoordBundle C 0).pull X.U_ab.ι).pull X.A_U.hom).picClass := by
    rw [Pic.atPoint, congrArg Over.Hom.left h0_eq, Over.comp_left, Over.toUnit_left,
      Pic.pull_picClass, LineBundle.pull_comp, X.σ_pull 0]
  have h2_pic : X.N_U.picClass.atPoint (𝟙 X.A_U + 𝟙 X.A_U) = (X.N_U.pull ((2 : ℕ) • 𝟙 X.A_U).left).picClass := by
    rw [← two_nsmul, Pic.atPoint, Pic.pull_picClass]
  rw [sub_self, h2_pic, h0_pic, show X.N_U.picClass.atPoint (𝟙 X.A_U) = X.N_U.picClass by
    rw [Pic.atPoint, Over.id_left, Pic.pull_id]] at hpar
  calc _ = (X.N_U.pull ((2 : ℕ) • 𝟙 X.A_U).left).picClass +
          (((levelCoordBundle C 0).pull X.U_ab.ι).pull X.A_U.hom).picClass +
          2 • (((levelCoordBundle C 0).pull X.U_ab.ι).pull X.A_U.hom).picClass := by abel
    _ = 2 • (X.N_U.picClass + X.N_U.picClass) := hpar
    _ = 4 • X.N_U.picClass := by abel

private lemma preimage_rmTwoPullBundle_zero (k : RMLevelIndex P e (r * r * n)) :
    (X.σ 0).left ⁻¹ᵁ (rmTwoPullBundle X).opens ((k, k), k) = ((levelCoordBundle C 0).pull X.U_ab.ι).opens k := by
  have hL0 : (X.σ 0).left ⁻¹ᵁ X.N_U.opens k = ((levelCoordBundle C 0).pull X.U_ab.ι).opens k :=
    congrArg (fun L : LineBundle X.U_ab.toScheme _ ↦ L.opens k) (X.σ_pull 0)
  rw [rmTwoPullBundle_opens, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, sigma_zero_comp_mul2, sigma_zero_comp_hom, Scheme.Hom.id_preimage, hL0, inf_idem, inf_idem]

/-- Existence of a rigidified global frame of `rmTwoPullBundle X` normalized to `1` along `X.σ 0`. -/
theorem exists_rmRigidTwoFrame :
    ∃ v : ((RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r * r * n)) ×
        RMLevelIndex P e (r * r * n)) → New.PointFn X.A_U.left,
      (rmTwoPullBundle X).IsFrame v ∧
      ∀ (k : RMLevelIndex P e (r * r * n)) (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme),
        New.LandsIn t (((levelCoordBundle C 0).pull X.U_ab.ι).opens k) →
        v ((k, k), k) A (t ≫ (X.σ 0).left) = 1 := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  obtain ⟨v_raw, hv_raw⟩ := rmTwoPullBundle_isIsomorphic X
  have hv_raw : (rmTwoPullBundle X).IsFrame v_raw := hv_raw
  have hlands_z {k} {A : CommRingCat} {t : Spec A ⟶ X.U_ab.toScheme} (ht : New.LandsIn t (L₀.opens k)) :
      New.LandsIn (t ≫ (X.σ 0).left) ((rmTwoPullBundle X).opens ((k, k), k)) := by
    rwa [← New.landsIn_preimage, preimage_rmTwoPullBundle_zero]
  have htrans_N (a b) (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme) :
      X.N_U.transition a b A (t ≫ (X.σ 0).left) = L₀.transition a b A t :=
    congrArg (fun L : LineBundle X.U_ab.toScheme _ ↦ L.transition a b A t) (X.σ_pull 0)
  have h_agree (a b) (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme)
      (ha : New.LandsIn t (L₀.opens a)) (hb : New.LandsIn t (L₀.opens b)) :
      v_raw ((a, a), a) A (t ≫ (X.σ 0).left) = v_raw ((b, b), b) A (t ≫ (X.σ 0).left) := by
    have htr := hv_raw.1.2 ((a, a), a) ((b, b), b) A (t ≫ (X.σ 0).left) (hlands_z ha) (hlands_z hb)
    rw [rmTwoPullBundle_transition, Category.assoc, Category.assoc, sigma_zero_comp_mul2,
      sigma_zero_comp_hom, Category.comp_id, htrans_N, htrans_N,
      show L₀.transition a b A t * L₀.transition a b A t ^ 3 * L₀.transition b a A t ^ 4 =
        (L₀.transition a b A t * L₀.transition b a A t) ^ 4 by ring,
      L₀.transition_mul_transition ha hb, one_pow, one_mul] at htr; exact htr
  obtain ⟨c, hc⟩ := New.PointFn.exists_ofSection_glue (𝟙 X.U_ab.toScheme) (U := ⊤) L₀.isOpenCover
    (fun k ↦ (v_raw ((k, k), k)).pull (X.σ 0).left)
    (fun k ↦ by have hrk := (hv_raw.1.1 ((k, k), k)).pull (X.σ 0).left; rw [preimage_rmTwoPullBundle_zero] at hrk; exact hrk.mono inf_le_right)
    (fun a b A t s hts _ ha hb ↦ by obtain rfl : t = s := (by simpa using hts); exact h_agree a b A t ha hb)
  obtain ⟨c_inv, hc_inv⟩ := New.PointFn.exists_ofSection_glue (𝟙 X.U_ab.toScheme) (U := ⊤) L₀.isOpenCover
    (fun k ↦ New.PointFn.pull (X.σ 0).left (fun A x ↦ Ring.inverse (v_raw ((k, k), k) A x)))
    (fun k ↦ by have hrk := (hv_raw.inv.1.1 ((k, k), k)).pull (X.σ 0).left; rw [LineBundle.inv_opens, preimage_rmTwoPullBundle_zero] at hrk; exact hrk.mono inf_le_right)
    (fun a b A t s hts _ ha hb ↦ by obtain rfl : t = s := (by simpa using hts); exact congrArg Ring.inverse (h_agree a b A t ha hb))
  have hc_mul_inv (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme) :
      New.PointFn.ofSection c_inv A t * New.PointFn.ofSection c A t = 1 :=
    (((New.PointFn.isRegularOn_ofSection c_inv).mul (New.PointFn.isRegularOn_ofSection c)).mono (by simp)).ext_of_dominant_of_isOpenCover
      (𝟙 X.U_ab.toScheme) (show (1 : New.PointFn X.U_ab.toScheme).IsRegularOn ⊤ from fun _ _ _ _ _ ↦ by simp)
      L₀.isOpenCover (fun k B x _ hk ↦ by
        simp only [Category.comp_id, Pi.mul_apply, Pi.one_apply]
        rw [show New.PointFn.ofSection c_inv B x = Ring.inverse (v_raw ((k, k), k) B (x ≫ (X.σ 0).left))
            by simpa using hc_inv k B x New.landsIn_top hk,
          show New.PointFn.ofSection c B x = v_raw ((k, k), k) B (x ≫ (X.σ 0).left) by simpa using hc k B x New.landsIn_top hk]
        exact Ring.inverse_mul_cancel _ (hv_raw.2 ((k, k), k) B _ (hlands_z hk))) A t New.landsIn_top
  refine ⟨fun idx ↦ (New.PointFn.ofSection c_inv).pull X.A_U.hom * v_raw idx,
    ⟨⟨fun idx ↦ (((New.PointFn.isRegularOn_ofSection c_inv).pull X.A_U.hom).mul (hv_raw.1.1 idx)).mono (by simp),
      fun idx idx' A x hx hx' ↦ by simp only [Pi.mul_apply, PointFn.pull]; rw [hv_raw.1.2 idx idx' A x hx hx']; ring⟩,
      fun idx A x hx ↦ (IsUnit.of_mul_eq_one _ (hc_mul_inv A (x ≫ X.A_U.hom))).mul (hv_raw.2 idx A x hx)⟩,
    fun k A t hk ↦ by
      simp only [Pi.mul_apply, PointFn.pull, Category.assoc, sigma_zero_comp_hom, Category.comp_id]
      rw [show New.PointFn.ofSection c_inv A t = Ring.inverse (v_raw ((k, k), k) A (t ≫ (X.σ 0).left))
        by simpa using hc_inv k A t New.landsIn_top hk]
      exact Ring.inverse_mul_cancel _ (hv_raw.2 ((k, k), k) A _ (hlands_z hk))⟩

/-- Rigidified global frame of `rmTwoPullBundle X` on `X.A_U.left`, normalized to `1` along `X.σ 0`. -/
def rmRigidTwoFrame : ((RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r * r * n)) ×
    RMLevelIndex P e (r * r * n)) → New.PointFn X.A_U.left := Classical.choose (exists_rmRigidTwoFrame X)

theorem rmRigidTwoFrame_isFrame : (rmTwoPullBundle X).IsFrame (rmRigidTwoFrame X) :=
  (Classical.choose_spec (exists_rmRigidTwoFrame X)).1

theorem rmRigidTwoFrame_zero (k : RMLevelIndex P e (r * r * n)) (A : CommRingCat)
    (t : Spec A ⟶ X.U_ab.toScheme) (ht : New.LandsIn t (((levelCoordBundle C 0).pull X.U_ab.ι).opens k)) :
    rmRigidTwoFrame X ((k, k), k) A (t ≫ (X.σ 0).left) = 1 :=
  (Classical.choose_spec (exists_rmRigidTwoFrame X)).2 k A t ht

/-- Complex exponential point in `X.A_U.left` attached to `(τ, z)`. -/
abbrev rmExpPt (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ X.A_U.left :=
  ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap z)).left

private lemma rmExpPt_eq_atGeneric_comp (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmExpPt X τ z = atGeneric (X.u τ).expMap z ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left := by
  rw [rmExpPt, (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv_apply]; rfl
private lemma rmExpPt_comp_hom (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : rmExpPt X τ z ≫ X.A_U.hom = X.ηU τ := by simp [rmExpPt]
private lemma rmExpPt_zero (τ : HilbertHalfSpace F) : rmExpPt X τ 0 = X.ηU τ ≫ (X.σ 0).left := by
  have h := congrArg Over.Hom.left (X.σ_at 0 τ); rw [rmLevelLift_zero] at h; exact h.symm
private lemma rmExpPt_comp_mul2 (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmExpPt X τ z ≫ ((2 : ℕ) • 𝟙 X.A_U).left = rmExpPt X τ ((2 : ℕ) • z) :=
  congrArg Over.Hom.left (show (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap z) ≫
      ((2 : ℕ) • 𝟙 X.A_U) = _ by rw [AddMonObj.comp_nsmul, Category.comp_id, map_nsmul, map_nsmul])
private lemma rmExpPt_add_lattice (τ : HilbertHalfSpace F) {l : RMComplexSpace F} (hl : l ∈ (X.u τ).lattice) (z : RMComplexSpace F) :
    rmExpPt X τ (z + l) = rmExpPt X τ z := by rw [rmExpPt, rmExpPt, map_add, ((X.u τ).eq_zero_iff l).mp hl, add_zero]
private lemma rmExpPt_hasCoords (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    X.N_U.IsHomogeneousCoords (rmExpPt X τ z) (fun s ↦ rmLevelThetaCoord P e n r τ s z) := by
  rw [rmExpPt_eq_atGeneric_comp]; exact (X.u_theta τ).hasFieldCoords z
private lemma etaU_hasCoords_L0 (τ : HilbertHalfSpace F) :
    ((levelCoordBundle C 0).pull X.U_ab.ι).IsHomogeneousCoords (X.ηU τ) (fun k ↦ rmLevelThetaCoord P e n r τ k 0) := by
  rw [← X.σ_pull 0, IsHomogeneousCoords.pull_iff, ← rmExpPt_zero]; exact rmExpPt_hasCoords X τ 0

/-- Exact complex evaluation of `rmRigidTwoFrame X` at uniformisation points `rmExpPt X τ z`. -/
theorem rmRigidTwoFrame_expPt (τ : HilbertHalfSpace F) (z : RMComplexSpace F)
    (s j k : RMLevelIndex P e (r * r * n))
    (hs : rmLevelThetaCoord P e n r τ s z ≠ 0) (hj : rmLevelThetaCoord P e n r τ j ((2 : ℕ) • z) ≠ 0)
    (hk : rmLevelThetaCoord P e n r τ k 0 ≠ 0) :
    rmRigidTwoFrame X ((j, k), s) (CommRingCat.of ℂ) (rmExpPt X τ z) =
      rmLevelThetaCoord P e n r τ s z ^ 4 /
        (rmLevelThetaCoord P e n r τ j ((2 : ℕ) • z) * rmLevelThetaCoord P e n r τ k 0 ^ 3) := by
  let θ := rmLevelThetaCoord P e n r τ; let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  have hlands (q) (w : RMComplexSpace F) : New.LandsIn (rmExpPt X τ w) ((rmTwoPullBundle X).opens q) ↔
      (θ q.1.1 ((2 : ℕ) • w) ≠ 0 ∧ θ q.1.2 0 ≠ 0) ∧ θ q.2 w ≠ 0 := by
    rw [rmTwoPullBundle_opens, New.landsIn_inf, New.landsIn_inf, New.landsIn_preimage, New.landsIn_preimage,
      rmExpPt_comp_mul2, rmExpPt_comp_hom, (rmExpPt_hasCoords X τ _).landsIn_iff_isUnit,
      (etaU_hasCoords_L0 X τ).landsIn_iff_isUnit, (rmExpPt_hasCoords X τ w).landsIn_iff_isUnit,
      isUnit_iff_ne_zero, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  choose p hp using fun w : RMComplexSpace F ↦ (rmTwoPullBundle X).exists_landsIn (rmExpPt X τ w)
  let g (w : RMComplexSpace F) : ℂ := rmRigidTwoFrame X (p w) (CommRingCat.of ℂ) (rmExpPt X τ w) *
    (θ (p w).1.1 ((2 : ℕ) • w) * θ (p w).1.2 0 ^ 3) / θ (p w).2 w ^ 4
  have hg_eq (q) (w : RMComplexSpace F) (hq : New.LandsIn (rmExpPt X τ w) ((rmTwoPullBundle X).opens q)) :
      g w = rmRigidTwoFrame X q (CommRingCat.of ℂ) (rmExpPt X τ w) *
        (θ q.1.1 ((2 : ℕ) • w) * θ q.1.2 0 ^ 3) / θ q.2 w ^ 4 := by
    obtain ⟨⟨h1p, h2p⟩, h3p⟩ := (hlands (p w) w).mp (hp w); obtain ⟨⟨h1q, h2q⟩, h3q⟩ := (hlands q w).mp hq
    have htr := (rmRigidTwoFrame_isFrame X).1.2 (p w) q (CommRingCat.of ℂ) (rmExpPt X τ w) (hp w) hq
    rw [rmTwoPullBundle_transition, rmExpPt_comp_mul2, rmExpPt_comp_hom,
      (rmExpPt_hasCoords X τ ((2 : ℕ) • w)).transition_eq_mul_inverse h1p.isUnit,
      (etaU_hasCoords_L0 X τ).transition_eq_mul_inverse h2p.isUnit,
      (rmExpPt_hasCoords X τ w).transition_eq_mul_inverse h3q.isUnit, Ring.inverse_eq_inv'] at htr
    dsimp only [g, θ] at h1p h2p h3p h1q h2q h3q htr ⊢; rw [htr]; field_simp [h1p, h2p, h3p, h1q, h2q, h3q]
  have hg_diff : Differentiable ℂ g := fun w₀ ↦ by
    have hhol : HolomorphicAt (rmExpPt X τ) w₀ := fun U f hf hU ↦ by
      simpa only [← rmExpPt_eq_atGeneric_comp] using ((X.u τ).holomorphicAt w₀).comp_hom
        ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left hf (by dsimp only; rwa [← rmExpPt_eq_atGeneric_comp])
    obtain ⟨h_near, h_an⟩ := hhol ((rmRigidTwoFrame_isFrame X).1.1 (p w₀)) (hp w₀)
    obtain ⟨⟨_, _⟩, h3p⟩ := (hlands (p w₀) w₀).mp (hp w₀)
    have hθj : DifferentiableAt ℂ (fun w : RMComplexSpace F ↦ θ (p w₀).1.1 ((2 : ℕ) • w)) w₀ :=
      ((X.u_theta τ).mem_thetaSpace (p w₀).1.1).1.differentiableAt.comp w₀
        ((differentiableAt_id.const_smul (2 : ℂ)).congr_of_eventuallyEq (.of_forall fun w ↦ (Nat.cast_smul_eq_nsmul ℂ 2 w).symm))
    have hθs : DifferentiableAt ℂ (fun w : RMComplexSpace F ↦ (θ (p w₀).2 w ^ 4)⁻¹) w₀ :=
      ((((X.u_theta τ).mem_thetaSpace (p w₀).2).1 w₀).fun_pow 4).fun_inv (pow_ne_zero 4 h3p)
    exact (show DifferentiableAt ℂ (fun w : RMComplexSpace F ↦ rmRigidTwoFrame X (p w₀) (CommRingCat.of ℂ) (rmExpPt X τ w) *
        (θ (p w₀).1.1 ((2 : ℕ) • w) * θ (p w₀).1.2 0 ^ 3) / θ (p w₀).2 w ^ 4) w₀ by
      simpa only [div_eq_mul_inv] using (h_an.differentiableAt.fun_mul (hθj.fun_mul (differentiableAt_const _))).fun_mul hθs).congr_of_eventuallyEq
      (h_near.mono fun w hw ↦ hg_eq (p w₀) w hw)
  have hg_per (l : RMComplexSpace F) (hl : l ∈ (X.u τ).lattice) (w : RMComplexSpace F) : g (w + l) = g w := by
    let B := rmAutomorphyForm e (r * r * n) τ; let χ := rmMultiplier e (r * r * n) τ
    have hχ_sq : χ l ^ 2 = 1 := rmMultiplier_sq_eq_one P he.1 (r * r * n) τ l (X.u_lattice τ ▸ hl)
    have hχ2 : χ ((2 : ℕ) • l) = 1 := by
      have hsc := (X.u_theta τ).isAppellHumbert.semicharacter l hl l hl
      change χ (l + l) = χ l * χ l * Complex.exp (Real.pi * Complex.I * (B.riemannForm l l : ℂ)) at hsc
      rw [two_nsmul, hsc, riemannForm_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← sq, hχ_sq]
    have hB4 (u : RMComplexSpace F) : B ((2 : ℕ) • l) ((2 : ℕ) • u) = 4 * B l u := by
      rw [map_nsmul B 2 l, _root_.smul_apply, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    have hθs_add : θ (p w).2 (w + l) = χ l * Complex.exp (B l w + B l l / 2) * θ (p w).2 w :=
      ((X.u_theta τ).mem_thetaSpace (p w).2).2 l hl w
    have hθj_add : θ (p w).1.1 ((2 : ℕ) • (w + l)) = Complex.exp (B l w + B l l / 2) ^ 4 * θ (p w).1.1 ((2 : ℕ) • w) := by
      have hmem := ((X.u_theta τ).mem_thetaSpace (p w).1.1).2 ((2 : ℕ) • l) (nsmul_mem hl 2) ((2 : ℕ) • w)
      change θ (p w).1.1 ((2 : ℕ) • w + (2 : ℕ) • l) = χ ((2 : ℕ) • l) *
        Complex.exp (B ((2 : ℕ) • l) ((2 : ℕ) • w) + B ((2 : ℕ) • l) ((2 : ℕ) • l) / 2) * θ (p w).1.1 ((2 : ℕ) • w) at hmem
      rw [smul_add, hmem, hχ2, one_mul, hB4 w, hB4 l, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [hg_eq (p w) (w + l) (by rw [rmExpPt_add_lattice X τ hl w]; exact hp w), rmExpPt_add_lattice X τ hl w, hθj_add, hθs_add]
    have hexp_ne : Complex.exp (B l w + B l l / 2) ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.exp_ne_zero _)
    have hχ4 : χ l ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hχ_sq, one_pow]
    dsimp only [g]; rw [mul_pow, mul_pow, hχ4, one_mul]; field_simp [hexp_ne]
  have hg_const : g z = g 0 := by
    have h0_AH : IsAppellHumbert (L := (X.u τ).lattice) (0 : ThetaTori.LatticeForm (X.u τ).lattice) 1 := by simp [isAppellHumbert_iff]
    simpa using h0_AH.apply_smul_of_nonpos ⟨hg_diff, fun l hl w ↦ by simpa using hg_per l hl w⟩ z (by simp) 1
  have hg_zero : g 0 = 1 := by
    obtain ⟨k₀, hk₀⟩ := L₀.exists_landsIn (X.ηU τ)
    have hθk₀ : θ k₀ 0 ≠ 0 := isUnit_iff_ne_zero.mp (((etaU_hasCoords_L0 X τ).landsIn_iff_isUnit k₀).mp hk₀)
    rw [hg_eq ((k₀, k₀), k₀) 0 ((hlands ((k₀, k₀), k₀) 0).mpr ⟨⟨by simpa using hθk₀, hθk₀⟩, hθk₀⟩),
      rmExpPt_zero, rmRigidTwoFrame_zero X k₀ _ _ hk₀, smul_zero, one_mul]; field_simp [hθk₀]
  have hgz : g z = 1 := hg_const.trans hg_zero
  rw [hg_eq ((j, k), s) z ((hlands ((j, k), s) z).mpr ⟨⟨hj, hk⟩, hs⟩)] at hgz
  dsimp only [θ] at hgz; rw [div_eq_iff (pow_ne_zero 4 hs), one_mul] at hgz
  rw [← hgz, mul_div_cancel_right₀ _ (mul_ne_zero hj (pow_ne_zero 3 hk))]

private lemma preimage_rmTwoPullBundle_twoTorsion (k j : RMLevelIndex P e (r * r * n)) :
    (rmTwoTorsionι X).left ⁻¹ᵁ (rmTwoPullBundle X).opens ((k, k), j) =
      (rmTwoTorsion X).structureMap ⁻¹ᵁ ((levelCoordBundle C 0).pull X.U_ab.ι).opens k ⊓
        (rmTwoTorsionι X).left ⁻¹ᵁ X.N_U.opens j := by
  have hL0 : (X.σ 0).left ⁻¹ᵁ X.N_U.opens k = ((levelCoordBundle C 0).pull X.U_ab.ι).opens k :=
    congrArg (fun L : LineBundle X.U_ab.toScheme _ ↦ L.opens k) (X.σ_pull 0)
  rw [rmTwoPullBundle_opens, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, twoTorsionι_comp_mul2, twoTorsionι_comp_hom,
    Scheme.Hom.comp_preimage (rmTwoTorsion X).structureMap (X.σ 0).left, hL0, inf_idem]

/-- Existence of the glued 2-torsion section over `p₂ ⁻¹ᵁ L₀.opens k`. -/
theorem exists_rmTwoTorsionTheta4Section (k : RMLevelIndex P e (r * r * n)) :
    ∃ s : Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ ((levelCoordBundle C 0).pull X.U_ab.ι).opens k),
      ∀ (j : RMLevelIndex P e (r * r * n)) (A : CommRingCat) (t : Spec A ⟶ (rmTwoTorsion X).carrier),
        New.LandsIn (t ≫ (rmTwoTorsion X).structureMap) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k) →
        New.LandsIn (t ≫ (rmTwoTorsionι X).left) (X.N_U.opens j) →
        New.PointFn.ofSection s A t =
          rmRigidTwoFrame X ((k, k), j) A (t ≫ (rmTwoTorsionι X).left) *
            (X.N_U.transition j 0 A (t ≫ (rmTwoTorsionι X).left)) ^ 4 := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι; let p₂ := (rmTwoTorsion X).structureMap; let ι₂ := (rmTwoTorsionι X).left
  have hreg (j : RMLevelIndex P e (r * r * n)) :
      ((rmRigidTwoFrame X ((k, k), j)).pull ι₂ * ((X.N_U.transition j 0).pull ι₂) ^ 4).IsRegularOn
        (𝟙 (rmTwoTorsion X).carrier ⁻¹ᵁ (p₂ ⁻¹ᵁ L₀.opens k) ⊓ (X.N_U.pull ι₂).opens j) := by
    have hr1 : ((rmRigidTwoFrame X ((k, k), j)).pull ι₂).IsRegularOn (p₂ ⁻¹ᵁ L₀.opens k ⊓ ι₂ ⁻¹ᵁ X.N_U.opens j) := by
      have h := ((rmRigidTwoFrame_isFrame X).1.1 ((k, k), j)).pull ι₂; rwa [preimage_rmTwoPullBundle_twoTorsion] at h
    have hr2 : (((X.N_U.transition j 0).pull ι₂) ^ 4).IsRegularOn (ι₂ ⁻¹ᵁ X.N_U.opens j) := fun _ _ φ t ht ↦ by
      simp only [Pi.pow_apply, map_pow]; rw [((X.embeds.isLinearSystem.isRegularOn_transition j 0).pull ι₂) φ t ht]
    exact (hr1.mul hr2).mono (by simp [LineBundle.pull_opens])
  obtain ⟨s, hs⟩ := New.PointFn.exists_ofSection_glue (𝟙 (rmTwoTorsion X).carrier) (U := p₂ ⁻¹ᵁ L₀.opens k)
    (X.N_U.pull ι₂).isOpenCover (fun j ↦ (rmRigidTwoFrame X ((k, k), j)).pull ι₂ * ((X.N_U.transition j 0).pull ι₂) ^ 4) hreg
    (fun a b A t s hts hk ha hb ↦ by
      obtain rfl : t = s := (by simpa using hts)
      have hk' : New.LandsIn (t ≫ p₂) (L₀.opens k) := by rw [Category.comp_id] at hk; exact hk
      have ha' : New.LandsIn (t ≫ ι₂) (X.N_U.opens a) := ha; have hb' : New.LandsIn (t ≫ ι₂) (X.N_U.opens b) := hb
      have htr := (rmRigidTwoFrame_isFrame X).1.2 ((k, k), a) ((k, k), b) A (t ≫ ι₂)
        (by rw [← New.landsIn_preimage, preimage_rmTwoPullBundle_twoTorsion, New.landsIn_inf]; exact ⟨hk', ha'⟩)
        (by rw [← New.landsIn_preimage, preimage_rmTwoPullBundle_twoTorsion, New.landsIn_inf]; exact ⟨hk', hb'⟩)
      have hsec : X.N_U.transition a 0 A (t ≫ ι₂) = X.N_U.transition a b A (t ≫ ι₂) * X.N_U.transition b 0 A (t ≫ ι₂) :=
        (X.embeds.isLinearSystem.isSection 0).2 a b A (t ≫ ι₂) ha' hb'
      have hkk1 : X.N_U.transition k k A ((t ≫ ι₂) ≫ ((2 : ℕ) • 𝟙 X.A_U).left) = 1 := by
        rw [Category.assoc, twoTorsionι_comp_mul2]
        exact X.N_U.transition_self k A _ (by change New.LandsIn (t ≫ p₂) ((X.N_U.pull (X.σ 0).left).opens k); rwa [X.σ_pull 0])
      have hkk2 : L₀.transition k k A ((t ≫ ι₂) ≫ X.A_U.hom) = 1 := by
        rw [Category.assoc, twoTorsionι_comp_hom]; exact L₀.transition_self k A _ hk'
      rw [rmTwoPullBundle_transition, hkk1, hkk2, one_pow, one_mul, one_mul] at htr
      change rmRigidTwoFrame X ((k, k), a) A (t ≫ ι₂) * X.N_U.transition a 0 A (t ≫ ι₂) ^ 4 = _
      rw [htr, hsec, mul_pow, show X.N_U.transition b a A (t ≫ ι₂) ^ 4 * rmRigidTwoFrame X ((k, k), b) A (t ≫ ι₂) *
          (X.N_U.transition a b A (t ≫ ι₂) ^ 4 * X.N_U.transition b 0 A (t ≫ ι₂) ^ 4) =
          (X.N_U.transition b a A (t ≫ ι₂) * X.N_U.transition a b A (t ≫ ι₂)) ^ 4 *
          (rmRigidTwoFrame X ((k, k), b) A (t ≫ ι₂) * X.N_U.transition b 0 A (t ≫ ι₂) ^ 4) by ring,
        X.N_U.transition_mul_transition hb' ha', one_pow, one_mul]; rfl)
  exact ⟨s, fun j A t hk hj ↦ by
    simpa only [Category.comp_id, Pi.mul_apply, Pi.pow_apply, PointFn.pull] using hs j A t (by rw [Category.comp_id]; exact hk) hj⟩

/-- Global section `f₀` of `lineBundlePow (L₀.pull p₂) 4` on `rmTwoTorsion X` over `p₂ ⁻¹ᵁ L₀.opens k`. -/
def rmTwoTorsionTheta4Section (k : RMLevelIndex P e (r * r * n)) :
    Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ ((levelCoordBundle C 0).pull X.U_ab.ι).opens k) :=
  Classical.choose (exists_rmTwoTorsionTheta4Section X k)

theorem rmTwoTorsionTheta4Section_eq_on_chart (k j : RMLevelIndex P e (r * r * n))
    (A : CommRingCat) (t : Spec A ⟶ (rmTwoTorsion X).carrier)
    (hk : New.LandsIn (t ≫ (rmTwoTorsion X).structureMap) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k))
    (hj : New.LandsIn (t ≫ (rmTwoTorsionι X).left) (X.N_U.opens j)) :
    New.PointFn.ofSection (rmTwoTorsionTheta4Section X k) A t =
      rmRigidTwoFrame X ((k, k), j) A (t ≫ (rmTwoTorsionι X).left) *
        (X.N_U.transition j 0 A (t ≫ (rmTwoTorsionι X).left)) ^ 4 :=
  Classical.choose_spec (exists_rmTwoTorsionTheta4Section X k) j A t hk hj

theorem rmTwoTorsionTheta4Section_transition :
    (lineBundlePow (((levelCoordBundle C 0).pull X.U_ab.ι).pull (rmTwoTorsion X).structureMap) 4).IsSection
      (fun k ↦ New.PointFn.ofSection (rmTwoTorsionTheta4Section X k)) := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι; let p₂ := (rmTwoTorsion X).structureMap; let ι₂ := (rmTwoTorsionι X).left
  refine ⟨fun k ↦ New.PointFn.isRegularOn_ofSection (rmTwoTorsionTheta4Section X k), fun k k' A t hk hk' ↦ ?_⟩
  refine ((New.PointFn.isRegularOn_ofSection _).mono inf_le_left).ext_of_dominant_of_isOpenCover
    (𝟙 (rmTwoTorsion X).carrier) ((((lineBundlePow (L₀.pull p₂) 4).regular k k').mul
      (New.PointFn.isRegularOn_ofSection _)).mono (le_inf le_rfl inf_le_right)) (X.N_U.pull ι₂).isOpenCover
    (fun j B x hx hj ↦ ?_) A t (New.landsIn_inf.mpr ⟨hk, hk'⟩)
  rw [Category.comp_id] at hx ⊢
  obtain ⟨hxk, hxk'⟩ := New.landsIn_inf.mp hx
  have hxk_p : New.LandsIn (x ≫ p₂) (L₀.opens k) := hxk; have hxk'_p : New.LandsIn (x ≫ p₂) (L₀.opens k') := hxk'
  have hxj : New.LandsIn (x ≫ ι₂) (X.N_U.opens j) := hj
  change New.PointFn.ofSection (rmTwoTorsionTheta4Section X k) B x =
    L₀.transition k k' B (x ≫ p₂) ^ 4 * New.PointFn.ofSection (rmTwoTorsionTheta4Section X k') B x
  rw [rmTwoTorsionTheta4Section_eq_on_chart X k j B x hxk_p hxj, rmTwoTorsionTheta4Section_eq_on_chart X k' j B x hxk'_p hxj]
  have htr := (rmRigidTwoFrame_isFrame X).1.2 ((k, k), j) ((k', k'), j) B (x ≫ ι₂)
    (by rw [← New.landsIn_preimage, preimage_rmTwoPullBundle_twoTorsion, New.landsIn_inf]; exact ⟨hxk_p, hxj⟩)
    (by rw [← New.landsIn_preimage, preimage_rmTwoPullBundle_twoTorsion, New.landsIn_inf]; exact ⟨hxk'_p, hxj⟩)
  have hN_mul2 : X.N_U.transition k k' B ((x ≫ ι₂) ≫ ((2 : ℕ) • 𝟙 X.A_U).left) = L₀.transition k k' B (x ≫ p₂) := by
    rw [Category.assoc, twoTorsionι_comp_mul2, ← Category.assoc]
    exact congrArg (fun L : LineBundle X.U_ab.toScheme _ ↦ L.transition k k' B (x ≫ p₂)) (X.σ_pull 0)
  rw [rmTwoPullBundle_transition, hN_mul2, Category.assoc, twoTorsionι_comp_hom,
    X.N_U.transition_self j B _ hxj, one_pow, mul_one] at htr
  rw [htr]; ring

theorem rmTwoTorsionTheta4Section_eval_complex (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P)
    (y : Spec (CommRingCat.of ℂ) ⟶ (rmTwoTorsion X).carrier)
    (hy_p : y ≫ (rmTwoTorsion X).structureMap = X.ηU τ)
    (hy_ι : y ≫ (rmTwoTorsionι X).left = rmExpPt X τ (rmTwoTorsionLift P τ δ))
    (k : RMLevelIndex P e (r * r * n)) (hk : New.LandsIn (X.ηU τ) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k)) :
    New.PointFn.ofSection (rmTwoTorsionTheta4Section X k) (CommRingCat.of ℂ) y =
      rmTwoTorsionTheta4 P e n r τ δ / rmLevelThetaCoord P e n r τ k 0 ^ 4 := by
  let a := rmTwoTorsionLift P τ δ
  have hθk : rmLevelThetaCoord P e n r τ k 0 ≠ 0 := isUnit_iff_ne_zero.mp (((etaU_hasCoords_L0 X τ).landsIn_iff_isUnit k).mp hk)
  obtain ⟨j, hj⟩ := X.N_U.exists_landsIn (rmExpPt X τ a)
  have hθj : rmLevelThetaCoord P e n r τ j a ≠ 0 := isUnit_iff_ne_zero.mp (((rmExpPt_hasCoords X τ a).landsIn_iff_isUnit j).mp hj)
  have h2a_pt : rmExpPt X τ ((2 : ℕ) • a) = rmExpPt X τ 0 := by
    simpa only [zero_add] using rmExpPt_add_lattice X τ ((X.u_lattice τ).symm ▸ two_smul_rmTwoTorsionLift_mem P τ δ) 0
  have hθk2 : rmLevelThetaCoord P e n r τ k ((2 : ℕ) • a) ≠ 0 :=
    isUnit_iff_ne_zero.mp (((rmExpPt_hasCoords X τ ((2 : ℕ) • a)).landsIn_iff_isUnit k).mp (by
      rw [h2a_pt, rmExpPt_zero]; change New.LandsIn (X.ηU τ) ((X.N_U.pull (X.σ 0).left).opens k); rwa [X.σ_pull 0]))
  rw [rmTwoTorsionTheta4Section_eq_on_chart X k j (CommRingCat.of ℂ) y (by rwa [hy_p]) (by rwa [hy_ι]),
    hy_ι, rmRigidTwoFrame_expPt X τ a j k k hθj hθk2 hθk,
    (rmExpPt_hasCoords X τ a).transition_eq_mul_inverse hθj.isUnit 0,
    Ring.inverse_eq_inv', rmTwoTorsionTheta4_eq_theta_div P he hn hr τ δ k hθk]
  dsimp only [a] at hθj hθk2 ⊢; field_simp [hθj, hθk, hθk2]

end Lib.HilbertModularForms.Geometry.Engine
