module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMPolarizedRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalRigidity
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Principal Congruence Unit Norm and Complex Fiber Transport

1. `rmPrincipalUnitCong_unit_norm_eq_one`: if `3 ≤ r`, `r ∣ M`, and `(v : 𝓞 F) - 1 ∈ (M)`, then
   `Algebra.norm ℤ (v : 𝓞 F) = 1`.
2. `rmPrincipalUnitCong_eqToHom_expMap`: for `γ_c ∈ rmPrincipalUnitCong` with `det γ_c = v²`, the
   definitional fiber transport `eqToHom (congrArg X.fiber hη.symm)` realizes `rmMoebiusMap v γ_c τ`.
3. `rmMoebiusMap_comp` & `rmMoebiusMap_scalar_mul`: Möbius composition and scalar rescaling.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section PrincipalUnitNorm

variable {F : Type} [Field F] [NumberField F]

/-- Any unit `v ∈ (𝓞 F)ˣ` congruent to `1` modulo a multiple of `r ≥ 3` has `ℤ`-norm `+1`. -/
theorem rmPrincipalUnitCong_unit_norm_eq_one {r M : ℕ} (hr3 : 3 ≤ r) (hrM : r ∣ M)
    (v : (𝓞 F)ˣ) (hv : (v : 𝓞 F) - 1 ∈ Ideal.span {(M : 𝓞 F)}) :
    Algebra.norm ℤ (v : 𝓞 F) = 1 := by
  classical
  have hu : IsUnit (Algebra.norm ℤ (v : 𝓞 F)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F), ?_⟩
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨k, rfl⟩ := hrM
  let s : 𝓞 F := (k : 𝓞 F) * t
  have hv_eq : (v : 𝓞 F) = 1 + (r : 𝓞 F) * s := by
    have : (v : 𝓞 F) - 1 = (r : 𝓞 F) * s := by simpa [s, Nat.cast_mul, mul_assoc] using ht
    exact eq_add_of_sub_eq' this
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  have hmat : Algebra.leftMulMatrix b (v : 𝓞 F) = 1 + (r : ℤ) • Algebra.leftMulMatrix b s := by
    rw [hv_eq, map_add, map_one]
    congr 1
    ext i j
    have hsm : (r : 𝓞 F) * s = (r : ℤ) • s := by simp [zsmul_eq_mul]
    rw [hsm, map_zsmul]
  have hmod : ((Algebra.norm ℤ (v : 𝓞 F) : ℤ) : ZMod r) = 1 := by
    rw [Algebra.norm_eq_matrix_det b (v : 𝓞 F)]
    change (Int.castRingHom (ZMod r)) ((Algebra.leftMulMatrix b (v : 𝓞 F)).det) = 1
    rw [RingHom.map_det]
    have hM1 : (Int.castRingHom (ZMod r)).mapMatrix (Algebra.leftMulMatrix b (v : 𝓞 F)) = 1 := by
      rw [hmat]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eq_intCast, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero]
      split_ifs <;> simp
    rw [hM1, Matrix.det_one]
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · exact h1
  · exfalso
    rw [hm1] at hmod
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by
      have : ((-1 : ℤ) : ZMod r) + 1 = (1 : ZMod r) + 1 := congrArg (· + 1) hmod
      simpa [show (1 : ZMod r) + 1 = ((2 : ℕ) : ZMod r) by norm_num] using this.symm
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega

end PrincipalUnitNorm

section PrincipalFiberTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmAutomorphyForm_moebius_sq_det (e : F) (N : ℕ) (s : F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hdet : (γ.det : F) = s ^ 2)
    (τ : HilbertHalfSpace F) (x y : RMComplexSpace F) :
    rmAutomorphyForm e N (γ • τ) (rmMoebiusMap s γ τ x) (rmMoebiusMap s γ τ y) =
      rmAutomorphyForm e N τ x y := by
  simp only [rmAutomorphyForm_apply, rmMoebiusMap, ContinuousLinearMap.pi_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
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
  have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
  have hs2 : (realEmb w (γ.det : F) : ℂ) = (realEmb w s : ℂ) ^ 2 := by
    exact_mod_cast (by simpa [map_pow] using congrArg (realEmb w) hdet)
  rw [him, map_mul, map_div₀, Complex.conj_ofReal]
  push_cast
  field_simp [hden_ne, hden_conj_ne, hns_ne, htau_ne, hdet_ne]
  rw [hs2, ← hns_eq]; ring

/-- For `γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫` (`3 ≤ r`) with `det γ_c = v²` and `v ≡ 1 mod M_θ`,
the definitional fiber equality transport `eqToHom (congrArg X.fiber hη.symm)` realizes the complex
linear map `rmMoebiusMap v γ_c τ`. -/
theorem rmPrincipalUnitCong_eqToHom_expMap
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {γ_c : GL (Fin 2) F} (hγ : γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫)
    {v : (𝓞 F)ˣ} (hv_det : (γ_c.det : F) = (v : F) ^ 2)
    (hv_sub : (v : 𝓞 F) - 1 ∈ (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1)
    (τ : HilbertHalfSpace F) (hη : X.ηU (γ_c • τ) = X.ηU τ) :
    ∀ z : RMComplexSpace F,
      (X.u τ).expMap z ≫ eqToHom (congrArg X.fiber hη.symm) =
        (X.u (γ_c • τ)).expMap (rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ_c τ z) := by
  have hγ_plus : γ_c ∈ GL2Plus F := hγ.1.1
  have hL0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let F_lin := rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ_c τ
  let F_inv := rmMoebiusMap ((v⁻¹ : (𝓞 F)ˣ) : F) γ_c⁻¹ (γ_c • τ)
  have hF_lat : ∀ l ∈ rmLattice (P.t c) τ, F_lin l ∈ rmLattice (P.t c) (γ_c • τ) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      hγ hv_sub u (one_dvd _) (by simpa using hu)
    rw [rmMoebiusMap_rmPeriodMap _ hγ_plus]
    have hu' : ((v : (𝓞 F)ˣ) : F) • (u ᵥ* (γ_c⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
        u + (rmPrincipalMod P e n r i 𝔫 c) • w := by
      have h1 := eq_add_of_sub_eq' hsub
      rwa [Nat.div_one, Nat.cast_smul_eq_nsmul] at h1
    rw [hu']
    exact ⟨_, (polarizationLattice _).add_mem hu ((polarizationLattice _).nsmul_mem hw _), rfl⟩
  have hriem_eq (z w : RMComplexSpace F) :
      (rmAutomorphyForm e (r * r * n) (γ_c • τ)).riemannForm (F_lin z) (F_lin w) =
        (rmAutomorphyForm e (r * r * n) τ).riemannForm z w := by
    simp only [New.riemannForm_def, F_lin,
      rmAutomorphyForm_moebius_sq_det e (r * r * n) _ hγ_plus hv_det τ]
  obtain ⟨φ, hφ_add, -, hφ_exp, hφ_pic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (γ_c • τ) F_lin hF_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) (fun z w ↦ by simpa [rmIntAction] using hriem_eq z w)
  have hvi_sub : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈
      (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1 := by
    have hsub : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - 1) := by
      rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
    rw [hsub]; exact Ideal.mul_mem_left _ _ hv_sub
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (γ_c • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      (inv_mem hγ) hvi_sub u (one_dvd _) (by simpa using hu)
    have hp := rmMoebiusMap_rmPeriodMap ((v⁻¹ : (𝓞 F)ˣ) : F) (inv_mem hγ_plus) (γ_c • τ) u
    rw [inv_smul_smul] at hp; rw [show F_inv (rmPeriodMap (γ_c • τ) u) = _ from hp]
    have h1 := eq_add_of_sub_eq' hsub; rw [Nat.div_one, Nat.cast_smul_eq_nsmul] at h1
    rw [h1]; exact ⟨_, (polarizationLattice _).add_mem hu ((polarizationLattice _).nsmul_mem hw _), rfl⟩
  have hdet_inv : ((γ_c⁻¹).det : F) = ((v⁻¹ : (𝓞 F)ˣ) : F) ^ 2 := by
    rw [map_inv, Units.val_inv_eq_inv_val, hv_det, ← inv_pow]
    congr 1; apply inv_eq_of_mul_eq_one_left
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  obtain ⟨φ_inv, -, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X (γ_c • τ) τ F_inv hF_inv_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1) (by simp) (fun z w ↦ by
        have h1 (a b : RMComplexSpace F) := rmAutomorphyForm_moebius_sq_det e (r * r * n)
          ((v⁻¹ : (𝓞 F)ˣ) : F) (inv_mem hγ_plus) hdet_inv (γ_c • τ) a b
        simp only [inv_smul_smul] at h1
        simp only [rmIntAction, map_one, Complex.ofReal_one, New.riemannForm_def, F_inv]
        rw [h1 z w, h1 w z]
        simp)
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ_c⁻¹) ((γ_c • τ) w) *
        UpperHalfPlane.denom (toGLReal w γ_c) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w γ_c) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ_plus w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ_c⁻¹) (toGLReal w γ_c) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have hvv (w : InfinitePlace F) : (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) *
      (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) = 1 := by
    exact_mod_cast (by rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp)
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_iso : IsIso φ := ⟨φ_inv,
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφi_exp, Category.comp_id]; congr 1
      ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (realEmb w _ : ℂ), hvv w, hcoc w, div_one, one_mul],
    (isSeparatingFamily_atGeneric_of_surjective (X.u (γ_c • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφ_exp, Category.comp_id]; congr 1
      ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [← mul_assoc, div_mul_div_comm, hvv w,
        mul_comm (UpperHalfPlane.denom (toGLReal w γ_c) _), hcoc w, div_one, one_mul]⟩
  let _ : IsAdditive φ := hφ_add
  let f₁ : X.fiber (X.ηU τ) ≅ X.fiber (X.ηU (γ_c • τ)) := asIso φ
  let f₂ : X.fiber (X.ηU τ) ≅ X.fiber (X.ηU (γ_c • τ)) := eqToIso (congrArg X.fiber hη.symm)
  have : IsAdditive f₂.hom := by
    have hadd : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (h : y₁ = y₂),
        IsAdditive (eqToIso (congrArg X.fiber h)).hom := by
      intro y₁ y₂ h; subst h; simpa using (inferInstance : IsAdditive (𝟙 (X.fiber y₁)))
    exact hadd hη.symm
  have hpic₁ : 4 • (X.fiberBundle (X.ηU (γ_c • τ))).picClass.pull f₁.hom.left =
      4 • (X.fiberBundle (X.ηU τ)).picClass := by
    have hPar₁ : (X.fiberBundle (X.ηU τ)).picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
      simpa only [RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have htwo : ((1 + 1 : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ))) = 2 • 𝟙 (X.fiber (X.ηU τ)) := by
      rw [add_smul, one_smul, two_smul]
    have hp2 := pull_nsmul_eq_sq_smul hPar₁ 2
    rw [htwo, one_smul, show (𝟙 (X.fiber (X.ηU τ)) : X.fiber (X.ηU τ) ⟶ _).left = 𝟙 _ from rfl,
      Pic.pull_id] at hφ_pic
    rw [hp2, mul_one] at hφ_pic
    have h4 : 4 • (X.fiberBundle (X.ηU (γ_c • τ))).picClass.pull φ.left +
        4 • (X.fiberBundle (X.ηU τ)).picClass =
        4 • (X.fiberBundle (X.ηU τ)).picClass + 4 • (X.fiberBundle (X.ηU τ)).picClass := by
      calc 4 • (X.fiberBundle (X.ηU (γ_c • τ))).picClass.pull φ.left +
            4 • (X.fiberBundle (X.ηU τ)).picClass
          = (4 * 1) • (X.fiberBundle (X.ηU (γ_c • τ))).picClass.pull φ.left +
              2 • (X.fiberBundle (X.ηU τ)).picClass + 2 • (X.fiberBundle (X.ηU τ)).picClass := by
              rw [mul_one, add_assoc, ← add_smul]
        _ = 2 • (2 ^ 2 • (X.fiberBundle (X.ηU τ)).picClass) := hφ_pic
        _ = 4 • (X.fiberBundle (X.ηU τ)).picClass + 4 • (X.fiberBundle (X.ηU τ)).picClass := by
              rw [← mul_smul, ← add_smul]; rfl
    exact add_right_cancel h4
  have hpic₂ : 4 • (X.fiberBundle (X.ηU (γ_c • τ))).picClass.pull f₂.hom.left =
      4 • (X.fiberBundle (X.ηU τ)).picClass := by
    have htr : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (h : y₁ = y₂),
        (X.fiberBundle y₂).picClass.pull (eqToIso (congrArg X.fiber h)).hom.left =
          (X.fiberBundle y₁).picClass := by
      intro y₁ y₂ h; subst h; exact Pic.pull_id _
    exact congrArg (4 • ·) (htr hη.symm)
  have hs₁ (ω : RMLevelIndex (P.t c) e (r ^ i * (r * r * n))) :
      X.fiberSections (X.ηU τ) ω ≫ f₁.hom = X.fiberSections (X.ηU (γ_c • τ)) ω := by
    rw [rm_fiberSection_eq_expMap_rmLevelLift X τ ω,
      rm_fiberSection_eq_expMap_rmLevelLift X (γ_c • τ) ω]
    change (X.u τ).expMap _ ≫ φ = _
    rw [hφ_exp]
    let u_ω : Fin 2 → F := rmLevelLiftVec (P.t c) e (r ^ i * (r * r * n)) ω
    have hdvd : r ^ i * (r * r * n) * polDegree (P.t c) e ∣ rmPrincipalMod P e n r i 𝔫 c :=
      ⟨2 * Ideal.absNorm 𝔫.1, by dsimp only [rmPrincipalMod]; ring⟩
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      hγ hv_sub u_ω hdvd (rmLevelLift_vec_mul_mem he hL0 ω)
    rw [rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap, rmMoebiusMap_rmPeriodMap _ hγ_plus]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ_c • τ)).eq_zero_iff, X.u_lattice (γ_c • τ), ← map_sub, hsub]
    exact ⟨_, by rw [Nat.cast_smul_eq_nsmul]; exact (polarizationLattice _).nsmul_mem hw _, rfl⟩
  have hs₂ (ω : RMLevelIndex (P.t c) e (r ^ i * (r * r * n))) :
      X.fiberSections (X.ηU τ) ω ≫ f₂.hom = X.fiberSections (X.ηU (γ_c • τ)) ω := by
    have htr : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (h : y₁ = y₂),
        X.fiberSections y₁ ω ≫ (eqToIso (congrArg X.fiber h)).hom = X.fiberSections y₂ ω := by
      intro y₁ y₂ h; subst h; exact Category.comp_id _
    exact htr hη.symm
  have hfeq : f₁ = f₂ :=
    rm_iso_unique_of_picPow_and_fiberSections X (γ_c • τ) f₁ f₂ (by decide)
      (hpic₁.trans hpic₂.symm) (X.fiberSections (X.ηU τ)) hs₁ hs₂
  intro z
  have hhom : eqToHom (congrArg X.fiber hη.symm) = φ := (congrArg Iso.hom hfeq).symm
  rw [hhom]
  exact hφ_exp z

/-- Composition law for `rmMoebiusMap` on `GL₂⁺(F)`. -/
theorem rmMoebiusMap_comp (s₁ s₂ : F) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmMoebiusMap s₂ γ₂ (γ₁ • τ) (rmMoebiusMap s₁ γ₁ τ z) =
      rmMoebiusMap (s₂ * s₁) (γ₂ * γ₁) τ z := by
  ext w
  simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hσ : UpperHalfPlane.σ (toGLReal w γ₁) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ₁ w)]
  have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ₂) (toGLReal w γ₁) (τ w)
  rw [← map_mul (toGLReal w), hσ, ContinuousAlgEquiv.refl_apply] at hc
  rw [hc, smul_apply, map_mul (realEmb w), Complex.ofReal_mul]; ring

/-- Scalar rescaling law for `rmMoebiusMap`. -/
theorem rmMoebiusMap_scalar_mul (s : F) (c : Fˣ) (γ : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmMoebiusMap s (Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ) τ z =
      rmMoebiusMap (s * (c : F)⁻¹) γ τ z := by
  ext w
  simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hmul : (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (realEmb w (c : F)) • (toGLReal w γ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [map_mul, Units.val_mul]
    have hsc : (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c) : Matrix (Fin 2) (Fin 2) ℝ) =
        (realEmb w (c : F)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [toGLReal, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rw [hsc, Matrix.smul_mul, Matrix.one_mul]
  have hden : UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ)) (τ w) =
      (realEmb w (c : F) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
    simp only [UpperHalfPlane.denom, hmul, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hc0 : (realEmb w (c : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr c.ne_zero)
  have hd0 : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [hden, map_mul (realEmb w), map_inv₀ (realEmb w), Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [hc0, hd0]

end PrincipalFiberTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
