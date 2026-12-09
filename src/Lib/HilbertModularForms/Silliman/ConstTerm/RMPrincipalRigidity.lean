module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Rigidity and Multiplier Helpers for Principal Congruence Invariance

Supporting rigidity and lattice-multiplier lemmas for `RMPrincipalInvariance`:
1. `rm_eq_and_toFamily_of_complex_iso`: an additive morphism preserving `fiberBundle.picClass`
   and all `fiberSections` forces both `X.ηU τ₁ = X.ηU τ₂` and `j.left ≫ toFamily = toFamily`.
2. `rm_fiber_dualLevel_translationLift`: every dual-lattice point has a `ℂ`-linear translation
   lift on `H⁰(fiberBundle)`.
3. `rmMultiplier_moebius_eq`: the Appell–Humbert semicharacter `rmMultiplier` is invariant under
   `rmPrincipalUnitCong`.
4. `rmLevelLift_vec_mul_mem`: `L * polDegree P e` scales `rmLevelLift` into `polarizationLattice`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section PrincipalRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Rigidity for two complex half-space points `τ₁, τ₂`: an additive morphism
`j : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU τ₂)` preserving `fiberBundle.picClass` and all
`fiberSections` forces BOTH `X.ηU τ₁ = X.ηU τ₂` AND
`j.left ≫ (X.toFamily (X.ηU τ₂)).left = (X.toFamily (X.ηU τ₁)).left`. -/
theorem rm_eq_and_toFamily_of_complex_iso
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ₁ τ₂ : HilbertHalfSpace F)
    (j : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU τ₂)) [IsAdditive j]
    (h_cls : (X.fiberBundle (X.ηU τ₁)).picClass =
      (X.fiberBundle (X.ηU τ₂)).picClass.pull j.left)
    (h_sec : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (X.ηU τ₁) ω ≫ j = X.fiberSections (X.ηU τ₂) ω) :
    X.ηU τ₁ = X.ηU τ₂ ∧
      j.left ≫ (X.toFamily (X.ηU τ₂)).left = (X.toFamily (X.ηU τ₁)).left := by
  let y₁ := X.ηU τ₁; let y₂ := X.ηU τ₂
  have h_struct (τ : HilbertHalfSpace F) :
      X.ηU τ ≫ X.U_ab.ι ≫ C.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    rw [← Category.assoc, X.ηU_eq, (C.point τ).w]; rfl
  have h_base : y₁ ≫ X.U_ab.ι ≫ C.scheme.hom = y₂ ≫ X.U_ab.ι ≫ C.scheme.hom :=
    (h_struct τ₁).trans (h_struct τ₂).symm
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

/-- Every dual-lattice point `a ∈ rmDualLattice P e (r * r * n) τ` has a `ℂ`-linear translation
lift on `H⁰(X.fiberBundle (X.ηU τ))`. -/
theorem rm_fiber_dualLevel_translationLift
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {a : RMComplexSpace F}
    (ha : a ∈ rmDualLattice P e (r * r * n) τ) :
    ∃ Φ : Module.End ℂ ((X.fiberBundle (X.ηU τ)).H0 ℂ),
      IsTranslationLift (X.fiberBundle (X.ηU τ)) ((X.u τ).expMap a) Φ := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  obtain ⟨_, h_th⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X (X.ηU τ)
    (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ))
  obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ
  let q_a : rmDualTorsion P e (r * r * n) τ := QuotientAddGroup.mk ⟨a, ha⟩
  have h_at (ω : RMLevelIndex P e (r * r * n)) :
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ)).pullSection (X.dualLevelSections ω) =
        (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ)).pointEquiv.injective
    let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
    have hdiff : rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω) -
        rmLevelLift P e (r * r * n) τ ω ∈ (X.u τ).lattice := by
      rw [X.u_lattice τ, (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
      exact rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ ω
    have hexp : (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω)) =
        (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) :=
      sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff]; exact hdiff)
    rw [← hexp, ← X.σ_at (ι_lvl ω) τ]
    apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.dualLevelSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ)).pullSection_comp (X.dualLevelSections ω)
  have h_exp_eq : ∃ ω : RMLevelIndex P e (r * r * n),
      (X.u τ).expMap a = (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := by
    let f_quot (ω : RMLevelIndex P e (r * r * n)) : rmDualTorsion P e (r * r * n) τ :=
      QuotientAddGroup.mk ⟨rmLevelLift P e (r * r * n) τ ω, rmLevelLift_mem_rmDualLattice P he hN0 τ ω⟩
    have hf_inj : Function.Injective f_quot := fun ω₁ ω₂ h ↦
      (rmLevelLift_sub_mem_iff P e (r * r * n) τ ω₁ ω₂).mp <| by
        have hq := (QuotientAddGroup.eq).mp h
        simpa [sub_eq_neg_add] using (rmLattice P τ).neg_mem hq
    have : Finite (rmDualTorsion P e (r * r * n) τ) := Finite.of_equiv _ e1.toEquiv.symm
    have hf_surj : Function.Surjective f_quot :=
      (Finite.injective_iff_surjective_of_equiv e1.toEquiv.symm).mp hf_inj
    obtain ⟨ω, hω⟩ := hf_surj q_a
    refine ⟨ω, ?_⟩
    have hsub : rmLevelLift P e (r * r * n) τ ω - a ∈ rmLattice P τ := by
      have hq := (QuotientAddGroup.eq).mp hω
      simpa [sub_eq_neg_add] using (rmLattice P τ).neg_mem hq
    exact (sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff, X.u_lattice τ]; exact hsub)).symm
  obtain ⟨ω, hω⟩ := h_exp_eq
  rw [hω, ← h_at ω]
  obtain ⟨Φ, hΦ, -⟩ := h_th.theta_law 1 ω
  exact ⟨Φ, by simpa using hΦ⟩

/-- The Appell-Humbert semicharacter `rmMultiplier` is invariant under `rmPrincipalUnitCong`. -/
theorem rmMultiplier_moebius_eq
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) {γ : GL (Fin 2) F} (hγ : γ ∈ rmPrincipalUnitCong P he hn hr i 𝔫)
    {v : (𝓞 F)ˣ} (hv_sub : (v : 𝓞 F) - 1 ∈ (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1)
    (τ : HilbertHalfSpace F) {l : RMComplexSpace F} (hl : l ∈ rmLattice (P.t c) τ) :
    rmMultiplier e (r * r * n) τ l =
      rmMultiplier e (r * r * n) (γ • τ) (rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ τ l) := by
  obtain ⟨u, hu, rfl⟩ := hl
  obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
    hγ hv_sub u (one_dvd _) (by simpa using hu)
  let u' := algebraMap (𝓞 F) F (v : (𝓞 F)ˣ) • (u ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F))
  have hu'_eq : u' = u + (rmPrincipalMod P e n r i 𝔫 c : F) • w := by
    have hsub' : u' - u = (rmPrincipalMod P e n r i 𝔫 c : F) • w := by
      simpa only [u', Nat.div_one] using hsub
    exact eq_add_of_sub_eq' hsub'
  rw [show ((v : (𝓞 F)ˣ) : F) = algebraMap (𝓞 F) F (v : (𝓞 F)ˣ) from rfl,
    rmMoebiusMap_rmPeriodMap _ hγ.1.1 τ u, rmMultiplier, rmMultiplier]
  have h_tr_int (x y : F) (hx : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (hy : y ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ k : ℤ, ∑ pl : InfinitePlace F, (realEmb pl (e * x * y) : ℝ) = k := by
    have hey : e * x * y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hxy := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul he.1 hx) hy
      rw [mul_one, periodIdeal, coe_polarizationCoordinateIdeal, ← mul_assoc,
        mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at hxy
      exact hxy
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hey 1
      (FractionalIdeal.one_mem_one _)
    refine ⟨k, ?_⟩
    rw [sum_realEmb_eq_trace, show e * x * y = (e * x * y) * 1 from (mul_one _).symm,
      ← Algebra.traceForm_apply, ← hk]; simp
  obtain ⟨k₁, hk₁⟩ := h_tr_int (u 0) (w 1) (mem_polarizationLattice.mp hu).1
    (by simpa [periodIdeal] using (mem_polarizationLattice.mp hw).2)
  obtain ⟨k₂, hk₂⟩ := h_tr_int (w 0) (u 1) (mem_polarizationLattice.mp hw).1
    (by simpa [periodIdeal] using (mem_polarizationLattice.mp hu).2)
  obtain ⟨k₃, hk₃⟩ := h_tr_int (w 0) (w 1) (mem_polarizationLattice.mp hw).1
    (by simpa [periodIdeal] using (mem_polarizationLattice.mp hw).2)
  let M_half : ℕ := (r ^ i * (r * r * n)) * polDegree (P.t c) e * Ideal.absNorm 𝔫.1
  have hM_two : (rmPrincipalMod P e n r i 𝔫 c : ℝ) = 2 * (M_half : ℝ) := by
    dsimp only [rmPrincipalMod, M_half]; push_cast; ring
  have hdiff_exp :
      Real.pi * Complex.I * ∑ pl : InfinitePlace F,
          (((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX (γ • τ) pl (rmPeriodMap (γ • τ) u') *
            rmCoordY (γ • τ) pl (rmPeriodMap (γ • τ) u') : ℂ) -
        Real.pi * Complex.I * ∑ pl : InfinitePlace F,
          (((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX τ pl (rmPeriodMap τ u) *
            rmCoordY τ pl (rmPeriodMap τ u) : ℂ) =
      (((r * r * n : ℤ) * (M_half : ℤ) * (k₁ + k₂ + (rmPrincipalMod P e n r i 𝔫 c : ℤ) * k₃) : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm (pl : InfinitePlace F) :
        (((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX (γ • τ) pl (rmPeriodMap (γ • τ) u') *
          rmCoordY (γ • τ) pl (rmPeriodMap (γ • τ) u') : ℂ) -
        (((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX τ pl (rmPeriodMap τ u) *
          rmCoordY τ pl (rmPeriodMap τ u) : ℂ) =
        ((2 * ((r * r * n : ℕ) : ℝ) * (M_half : ℝ) *
          (realEmb pl (e * u 0 * w 1) + realEmb pl (e * w 0 * u 1) +
            (rmPrincipalMod P e n r i 𝔫 c : ℝ) * realEmb pl (e * w 0 * w 1)) : ℝ) : ℂ) := by
      rw [(rmCoord_rmPeriodMap (γ • τ) u' pl).1, (rmCoord_rmPeriodMap (γ • τ) u' pl).2,
        (rmCoord_rmPeriodMap τ u pl).1, (rmCoord_rmPeriodMap τ u pl).2, hu'_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_natCast]
      have hM_twoC : (rmPrincipalMod P e n r i 𝔫 c : ℂ) = 2 * (M_half : ℂ) := by
        exact_mod_cast hM_two
      push_cast; rw [hM_twoC]; ring
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hk₁, hk₂, hk₃]
    push_cast; ring
  exact Complex.exp_eq_exp_iff_exists_int.mpr
    ⟨-((r * r * n : ℤ) * (M_half : ℤ) * (k₁ + k₂ + (rmPrincipalMod P e n r i 𝔫 c : ℤ) * k₃)),
      by
        have h' : Real.pi * Complex.I * ∑ pl : InfinitePlace F,
              ((((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX (γ • τ) pl (rmPeriodMap (γ • τ) u') *
                rmCoordY (γ • τ) pl (rmPeriodMap (γ • τ) u') : ℝ) : ℂ) -
            Real.pi * Complex.I * ∑ pl : InfinitePlace F,
              ((((r * r * n : ℕ) : ℝ) * realEmb pl e * rmCoordX τ pl (rmPeriodMap τ u) *
                rmCoordY τ pl (rmPeriodMap τ u) : ℝ) : ℂ) =
          (((r * r * n : ℤ) * (M_half : ℤ) * (k₁ + k₂ + (rmPrincipalMod P e n r i 𝔫 c : ℤ) * k₃) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I) := by simpa only [Complex.ofReal_mul] using hdiff_exp
        change _ = _ + _
        push_cast at h' ⊢
        linear_combination -h'⟩

/-- Coordinate vector of `rmLevelLift P e L τ ω`. -/
def rmLevelLiftVec (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (L : ℕ)
    (ω : RMLevelIndex P e L) : Fin 2 → F :=
  open Classical in
  ![if ω.1 = 0 then 0 else rmThetaLift P e L ω.1,
    if ω.2 = 0 then 0 else rmDualLift1 P e L ω.2]

theorem rmLevelLift_eq_rmPeriodMap (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (L : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e L) :
    rmLevelLift P e L τ ω = rmPeriodMap τ (rmLevelLiftVec P e L ω) := by
  classical
  ext pl
  simp [rmLevelLift, rmLevelLiftVec, rmPeriodMap]

/-- Scaling by `L * polDegree P e` sends every level-`L` lift vector into `polarizationLattice P`. -/
theorem rmLevelLift_vec_mul_mem
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {L : ℕ} (hL : L ≠ 0) (ω : RMLevelIndex P e L) :
    ((L * polDegree P e : ℕ) : F) • rmLevelLiftVec P e L ω ∈
      polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  have hpd := polDegree_mul_inv_e_P_le P he
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hLF : (L : F) ≠ 0 := Nat.cast_ne_zero.mpr hL
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · change ((L * polDegree P e : ℕ) : F) * (if ω.1 = 0 then 0 else rmThetaLift P e L ω.1) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F)
    split_ifs
    · simp
    · have hmem := rmThetaLift_mem P e L ω.1
      rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hmem
      obtain ⟨y, hyP, hy_eq⟩ := hmem
      have hmul : ((L * polDegree P e : ℕ) : F) * rmThetaLift P e L ω.1 =
          ((polDegree P e : F) * e⁻¹) * y := by rw [hy_eq]; push_cast; field_simp [hLF, he0]
      rw [hmul]
      exact hpd (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hyP)
  · dsimp only [Pi.smul_apply, smul_eq_mul, rmLevelLiftVec, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_zero]
    split_ifs
    · rw [mul_zero]; exact FractionalIdeal.zero_mem _
    · have hmem : rmDualLift1 P e L ω.2 ∈ rmDualIdeal1 e L := (Quotient.out ω.2).2
      rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hmem
      obtain ⟨y, hyD, hy_eq⟩ := hmem
      have hmul : ((L * polDegree P e : ℕ) : F) * rmDualLift1 P e L ω.2 =
          ((polDegree P e : F) * e⁻¹) * y := by rw [hy_eq]; push_cast; field_simp [hLF, he0]
      rw [hmul]
      have hleP : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) ≤
          (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹)
            = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) *
                ((P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
              rw [mul_inv_cancel₀ P.ne_zero, mul_one]
          _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) *
                (P : FractionalIdeal (𝓞 F)⁰ F)) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
              rw [mul_assoc]
          _ ≤ 1 * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :=
              FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul (hpd ha) hb
          _ = (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := one_mul _
      exact FractionalIdeal.mul_mem_mul (hleP (FractionalIdeal.mem_spanSingleton_self _ _)) hyD

end PrincipalRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm
