module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Sigma-Target Rigidity and Explicit-Map Möbius Isogeny Pairs (`Constants/MoebiusExpPair`)

1. `rm_eq_and_toFamily_of_complex_iso_sigma`: generalizes `rm_eq_and_toFamily_of_complex_iso` to
   target `specMap σ.toRingHom ≫ X.ηU τ₂`, yielding BOTH `X.ηU τ₁ = specMap σ ≫ X.ηU τ₂` AND
   `j.left ≫ (X.toFamily (specMap σ ≫ X.ηU τ₂)).left = (X.toFamily (X.ηU τ₁)).left`.
2. `exists_rm_moebius_isogeny_pair_exp`: same as `exists_rm_moebius_isogeny_pair`, additionally
   exposing the positive integer `s₁ ≠ 0` and the uniformization formula
   `(X₁.u τ).expMap z ≫ φ = (X₂.u (γ • τ)).expMap (rmMoebiusMap (s₁ : F) γ τ z)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.LineBundle New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section MoebiusExpPair

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Combined rigidity for `y₁ = X.ηU τ₁` and `y₂ = specMap σ ≫ X.ηU τ₂`: an additive morphism
preserving `fiberBundle.picClass` and all `fiberSections` forces BOTH `y₁ = y₂` AND
`j.left ≫ (X.toFamily y₂).left = (X.toFamily y₁).left`. -/
theorem rm_eq_and_toFamily_of_complex_iso_sigma
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ₁ τ₂ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ) (hσ_O : ∀ o : O, σ (ιO o) = ιO o)
    (j : X.fiber (X.ηU τ₁) ⟶ X.fiber (specMap σ.toRingHom ≫ X.ηU τ₂)) [IsAdditive j]
    (h_cls : (X.fiberBundle (X.ηU τ₁)).picClass =
      (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ₂)).picClass.pull j.left)
    (h_sec : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (X.ηU τ₁) ω ≫ j =
        X.fiberSections (specMap σ.toRingHom ≫ X.ηU τ₂) ω) :
    X.ηU τ₁ = specMap σ.toRingHom ≫ X.ηU τ₂ ∧
      j.left ≫ (X.toFamily (specMap σ.toRingHom ≫ X.ηU τ₂)).left =
        (X.toFamily (X.ηU τ₁)).left := by
  let y₁ := X.ηU τ₁; let y₂ := specMap σ.toRingHom ≫ X.ηU τ₂
  have h_struct₁ : y₁ ≫ X.U_ab.ι ≫ C.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    rw [← Category.assoc, X.ηU_eq, (C.point τ₁).w]; rfl
  have h_struct₂ : y₂ ≫ X.U_ab.ι ≫ C.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    rw [Category.assoc, ← Category.assoc (X.ηU τ₂), X.ηU_eq, (C.point τ₂).w]
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ιO) = _
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext o; exact hσ_O o
  have h_base : y₁ ≫ X.U_ab.ι ≫ C.scheme.hom = y₂ ≫ X.U_ab.ι ≫ C.scheme.hom :=
    h_struct₁.trans h_struct₂.symm
  have h_arc : ValuativeArc.genericPt (O := ℂ) ≫ y₁ = y₁ := by
    simp [ValuativeArc.genericPt_eq, specMap]
  have h_rig := rm_hasSpanningCoords_of_arc P he hn hr hr1 i ιO hT X h_arc (RingHom.id ℂ)
  have h_rig_eq : ∀ (t : Spec (.of ℂ) ⟶ X.U_ab.toScheme) (_ : t = y₁),
      (HasConstFunctions (X.fiber t).hom ∧
        Submodule.span ℂ (Set.range (coordSection
          (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback).isLinearSystem)) = ⊤) →
      HasConstFunctions (X.fiber y₁).hom ∧
        Submodule.span ℂ (Set.range (coordSection
          (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) y₁).isPullback).isLinearSystem)) = ⊤ := by
    rintro _ rfl h; exact h
  obtain ⟨h_const, h_span⟩ := h_rig_eq (𝟙 (Spec (.of ℂ)) ≫ specMap (RingHom.id ℂ) ≫ y₁)
    (by simp [specMap]) (h_rig (𝟙 (Spec (.of ℂ))))
  obtain ⟨_, h_theta₁⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X y₁
    (isGroupBaseChange_counit (O := 𝓞 F) y₁)
  obtain ⟨_, h_theta₂⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X y₂
    (isGroupBaseChange_counit (O := 𝓞 F) y₂)
  have h_odd : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
    have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
    obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ₁
    rw [← Nat.card_congr e1.toEquiv, card_rmDualTorsion P he hN0 τ₁]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have h_pull : (X.fiberBundle y₂).pull j.left = X.fiberBundle y₁ :=
    h_theta₁.pull_eq_of_picClass_eq h_const h_span h_theta₂ h_odd j (fun _ ↦ h_sec _) h_cls
  have h_eq : y₁ = y₂ := by
    refine rm_eq_of_level_coords_eq P he hn hr hr1 i ιO X y₁ y₂ h_base fun ω ↦ ?_
    have h_coord (z' : Spec (.of ℂ) ⟶ X.U_ab.toScheme) :
        X.N_U.pull (z' ≫ (X.σ ω).left) = (X.fiberBundle z').pull (X.fiberSections z' ω).left := by
      rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
      dsimp only [RMConcreteFamily.fiberSections]
      rw [(isGroupBaseChange_counit (O := 𝓞 F) z').pullSection_comp (X.σ ω)]
    rw [h_coord y₁, h_coord y₂, ← h_pull, ← LineBundle.pull_comp, ← Over.comp_left, h_sec ω]
  have h_w : (j.left ≫ (X.toFamily y₂).left) ≫ X.A_U.hom = (X.toFamily y₁).left ≫ X.A_U.hom := by
    rw [Category.assoc, (X.toFamily y₂).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, j.w, ← h_eq]
    exact (X.toFamily y₁).w.symm
  exact ⟨h_eq, X.embeds.ext ((LineBundle.pull_comp _ _ _).trans h_pull) h_w⟩

private lemma exists_nat_rmAutomorphyForm_moebius_aux
    {e₁ e₂ : F} (he₁ : NumberField.IsTotallyPositive e₁) (he₂ : NumberField.IsTotallyPositive e₂)
    {N₁ N₂ : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) {s : ℕ} (hs : s ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ u v : RMComplexSpace F,
        (q : ℝ) * (rmAutomorphyForm e₂ N₂ (γ • τ)).riemannForm
            (rmMoebiusMap (s : F) γ τ u) (rmMoebiusMap (s : F) γ τ v) =
          (rmAutomorphyForm e₁ N₁ τ).riemannForm (rmIntAction a u) v := by
  let lam : F := ((N₂ : F) * e₂ * (s : F) ^ 2) / ((N₁ : F) * e₁ * (γ.det : F))
  have hlam_pos : NumberField.IsTotallyPositive lam := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have h1 : 0 < realEmb w e₁ := NumberField.isTotallyPositive_iff.mp he₁ w hw
    have h2 : 0 < realEmb w e₂ := NumberField.isTotallyPositive_iff.mp he₂ w hw
    have hd : 0 < realEmb w (γ.det : F) :=
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw
    have hN1' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₁)
    have hN2' : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₂)
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    change 0 < realEmb w lam
    simp only [lam, map_div₀, map_mul, map_pow, map_natCast]; positivity
  obtain ⟨q, hq0, hq_mem⟩ :=
    natMul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) lam
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive (a : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hl := NumberField.isTotallyPositive_iff.mp hlam_pos w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F a)
    rw [ha, map_mul, map_natCast]; exact mul_pos hq_pos hl
  refine ⟨q, a, hq0, ha_pos, fun u v ↦ ?_⟩
  have hform (x y : RMComplexSpace F) :
      ((q : ℝ) : ℂ) * rmAutomorphyForm e₂ N₂ (γ • τ)
          (rmMoebiusMap (s : F) γ τ x) (rmMoebiusMap (s : F) γ τ y) =
        rmAutomorphyForm e₁ N₁ τ (rmIntAction a x) y := by
    simp only [rmAutomorphyForm_apply, rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdet_pos : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
    have hdet_eq : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    have him : ((γ • τ) w).im =
        realEmb w (γ.det : F) * (τ w).im /
          Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
    have hden_conj_ne : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
    have hns_ne : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden_ne).ne'
    have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have htau_ne : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have he1_ne : (realEmb w e₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (NumberField.isTotallyPositive_iff.mp he₁ w (IsTotallyReal.isReal w)).ne'
    have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
    have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁
    have ha_w : (realEmb w (a : F) : ℂ) =
        (q : ℂ) * (((N₂ : ℂ) * (realEmb w e₂ : ℂ) * (s : ℂ) ^ 2) /
          ((N₁ : ℂ) * (realEmb w e₁ : ℂ) * (realEmb w (γ.det : F) : ℂ))) := by
      have h1 := congrArg (realEmb w) ha
      simp only [lam, map_mul, map_div₀, map_pow, map_natCast] at h1
      exact_mod_cast h1
    rw [him, map_mul, map_div₀, map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_ofReal, ha_w]
    push_cast
    field_simp [hden_ne, hden_conj_ne, htau_ne, he1_ne, hdet_ne, hN1_ne, hns_ne]
    rw [← hns_eq]; ring
  rw [New.riemannForm_def, New.riemannForm_def, ← mul_div_assoc, ← Complex.im_ofReal_mul, mul_sub,
    hform u v, hform v u, rmAutomorphyForm_rmIntAction_adj e₁ N₁ τ a v u]

/-- Full Möbius isogeny pair `(φ, φ_dual)` between `X₁.fiber (X₁.ηU τ)` and
`X₂.fiber (X₂.ηU (γ • τ))` ALSO exposing `s₁ ≠ 0`, `hs₁_lat`, and `hφ_exp`. -/
theorem exists_rm_moebius_isogeny_pair_exp
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr3₂ : 3 ≤ r₂} (hpad₂ : RMHasPadding F r₂ 1) {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))]
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO C₂)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ)))
      (φ_dual : X₂.fiber (X₂.ηU (γ • τ)) ⟶ X₁.fiber (X₁.ηU τ))
      (s₁ M_ker q : ℕ) (a : 𝓞 F),
      s₁ ≠ 0 ∧ M_ker ≠ 0 ∧ q ≠ 0 ∧
      (∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
        (s₁ : F) • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) ∈
          polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) ∧
      IsAdditive φ ∧ IsAdditive φ_dual ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₁.fiber (X₁.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))))) ∧
      (∀ d : 𝓞 F,
        (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ)))) ≫ φ_dual = φ_dual ≫ (d • 𝟙 (X₁.fiber (X₁.ηU τ)))) ∧
      (∀ z : RMComplexSpace F,
        (X₁.u τ).expMap z ≫ φ = (X₂.u (γ • τ)).expMap (rmMoebiusMap (s₁ : F) γ τ z)) ∧
      φ ≫ φ_dual = M_ker • 𝟙 (X₁.fiber (X₁.ηU τ)) ∧
      φ_dual ≫ φ = M_ker • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) ∧
      (4 * q) • ((X₂.fiberBundle (X₂.ηU (γ • τ))).picClass.pull φ.left) +
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ))).left) +
        2 • (X₁.fiberBundle (X₁.ηU τ)).picClass =
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull
          ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ))).left) := by
  have hN1_0 : r₁ * r₁ * n₁ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁.pos.ne' hr₁.pos.ne') hn₁.pos.ne'
  have hN2_0 : r₂ * r₂ * n₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr₂.pos.ne' hr₂.pos.ne') hn₂.pos.ne'
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  obtain ⟨s₁, hs₁, hs₁_lat⟩ := natMul_mem_polarizationLattice P₁ P₂ γ
  obtain ⟨s₂, hs₂, hs₂_lat⟩ := natMul_mem_polarizationLattice P₂ P₁ γ⁻¹
  obtain ⟨q₁, a₁, hq₁, ha₁_pos, hriem₁⟩ :=
    exists_nat_rmAutomorphyForm_moebius_aux he₁.2.1 he₂.2.1 hN1_0 hN2_0 hs₁ hγ τ
  obtain ⟨q₂, a₂, hq₂, ha₂_pos, hriem₂⟩ :=
    exists_nat_rmAutomorphyForm_moebius_aux he₂.2.1 he₁.2.1 hN2_0 hN1_0 hs₂ hγ_inv (γ • τ)
  have hF1_lat := rmMoebiusMap_mem_rmLattice hγ τ hs₁_lat
  have hF2_lat : ∀ l ∈ rmLattice P₂ (γ • τ), rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) l ∈ rmLattice P₁ τ := by
    intro l hl; have := rmMoebiusMap_mem_rmLattice hγ_inv (γ • τ) hs₂_lat l hl; rwa [inv_smul_smul] at this
  obtain ⟨φ, hφ_add, hφ_lin, hφ_exp, hφ_pic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₁) hpad₁ hT₁ X₁ X₂ τ (γ • τ)
      (rmMoebiusMap (s₁ : F) γ τ) hF1_lat (rmMoebiusMap_smul _ _ _) hq₁ ha₁_pos hriem₁
  obtain ⟨φ_dual, hφd_add, hφd_lin, hφd_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₂) hpad₂ hT₂ X₂ X₁ (γ • τ) τ
      (rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ)) hF2_lat (rmMoebiusMap_smul _ _ _) hq₂ ha₂_pos
      (by simpa [inv_smul_smul] using hriem₂)
  have hunit {X : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have h12 : φ ≫ φ_dual = (s₁ * s₂) • 𝟙 (X₁.fiber (X₁.ηU τ)) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφ_exp, hφd_exp,
      show rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) (rmMoebiusMap (s₁ : F) γ τ z) = (s₁ * s₂) • z from
        funext fun w ↦ by rw [rmMoebiusMap_inv_comp _ _ hγ]; simp [nsmul_eq_mul],
      map_nsmul, comp_nsmul, Category.comp_id]
  have h21 : φ_dual ≫ φ = (s₁ * s₂) • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₂.u (γ • τ)).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφd_exp, hφ_exp,
      show rmMoebiusMap (s₁ : F) γ τ (rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) z) = (s₁ * s₂) • z from
        funext fun w ↦ by rw [rmMoebiusMap_comp_inv _ _ hγ]; simp [nsmul_eq_mul],
      map_nsmul, comp_nsmul, Category.comp_id]
  exact ⟨φ, φ_dual, s₁, s₁ * s₂, q₁, a₁, hs₁, mul_ne_zero hs₁ hs₂, hq₁, hs₁_lat,
    hφ_add, hφd_add, hφ_lin, hφd_lin, hφ_exp, h12, h21, hφ_pic⟩

end MoebiusExpPair

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
