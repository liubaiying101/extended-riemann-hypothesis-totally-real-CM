module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalRigidity
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Principal Congruence Invariance of `RMConcreteFamily` Points and `M_𝔫`-Torsion

Proves `rm_moebius_invariance_of_mem_rmPrincipalUnitCong`: every
`γ ∈ rmPrincipalUnitCong P he hn hr i 𝔫` fixes `X.ηU τ` and fixes every `absNorm 𝔫`-torsion point
`rmPeriodMap τ u` inside `X.A_U` via abelian-variety rigidity.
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

section PrincipalInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmAutomorphyForm_moebius_of_sq_eq_det (e : F) (N : ℕ) (s : F)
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
  have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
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
  rw [hs2, ← hns_eq]
  ring

/-- **Main Principal Invariance Theorem:** every `γ ∈ rmPrincipalUnitCong P he hn hr i 𝔫` fixes
BOTH `X.ηU τ` AND every `absNorm 𝔫`-torsion point `rmPeriodMap τ u` inside `X.A_U`. -/
theorem rm_moebius_invariance_of_mem_rmPrincipalUnitCong
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmPrincipalUnitCong P he hn hr i 𝔫) (τ : HilbertHalfSpace F) :
    X.ηU (γ • τ) = X.ηU τ ∧
      ∀ (u : Fin 2 → F),
        ((Ideal.absNorm 𝔫.1 : ℕ) : F) • u ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) →
        ((X.u (γ • τ)).expMap (rmPeriodMap (γ • τ) u)).left ≫ (X.toFamily (X.ηU (γ • τ))).left =
          ((X.u τ).expMap (rmPeriodMap τ u)).left ≫ (X.toFamily (X.ηU τ)).left := by
  obtain ⟨hγ_gp, v, hv_det, hv_sub⟩ := hγ
  have hγ_plus : γ ∈ GL2Plus F := hγ_gp.1
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hL0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let F_lin := rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ τ
  let F_inv := rmMoebiusMap ((v⁻¹ : (𝓞 F)ˣ) : F) γ⁻¹ (γ • τ)
  have hF_lat : ∀ l ∈ rmLattice (P.t c) τ, F_lin l ∈ rmLattice (P.t c) (γ • τ) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      ⟨hγ_gp, v, hv_det, hv_sub⟩ hv_sub u (one_dvd _) (by simpa using hu)
    rw [rmMoebiusMap_rmPeriodMap _ hγ_plus]
    have hu' : ((v : (𝓞 F)ˣ) : F) • (u ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
        u + (rmPrincipalMod P e n r i 𝔫 c) • w := by
      have h1 := eq_add_of_sub_eq' hsub
      rwa [Nat.div_one, Nat.cast_smul_eq_nsmul] at h1
    rw [hu']
    exact ⟨_, (polarizationLattice _).add_mem hu ((polarizationLattice _).nsmul_mem hw _), rfl⟩
  have hriem_eq (z w : RMComplexSpace F) :
      (rmAutomorphyForm e (r * r * n) (γ • τ)).riemannForm (F_lin z) (F_lin w) =
        (rmAutomorphyForm e (r * r * n) τ).riemannForm z w := by
    simp only [New.riemannForm_def, F_lin,
      rmAutomorphyForm_moebius_of_sq_eq_det e (r * r * n) _ hγ_plus hv_det τ]
  obtain ⟨φ, hφ_add, -, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (γ • τ) F_lin hF_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) (fun z w ↦ by simpa [rmIntAction] using hriem_eq z w)
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (γ • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨u, hu, rfl⟩
    have hγi : γ⁻¹ ∈ rmPrincipalUnitCong P he hn hr i 𝔫 := inv_mem ⟨hγ_gp, v, hv_det, hv_sub⟩
    have hvi_sub : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈
        (natIdeal F (rmPrincipalMod_ne_zero P he hn hr i 𝔫)).1 := by
      have hsub : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - 1) := by
        rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
      rw [hsub]; exact Ideal.mul_mem_left _ _ hv_sub
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      hγi hvi_sub u (one_dvd _) (by simpa using hu)
    have hp := rmMoebiusMap_rmPeriodMap ((v⁻¹ : (𝓞 F)ˣ) : F) (inv_mem hγ_plus) (γ • τ) u
    rw [inv_smul_smul] at hp; rw [show F_inv (rmPeriodMap (γ • τ) u) = _ from hp]
    have h1 := eq_add_of_sub_eq' hsub
    rw [Nat.div_one, Nat.cast_smul_eq_nsmul] at h1
    rw [h1]
    exact ⟨_, (polarizationLattice _).add_mem hu ((polarizationLattice _).nsmul_mem hw _), rfl⟩
  have hdet_inv : ((γ⁻¹).det : F) = ((v⁻¹ : (𝓞 F)ˣ) : F) ^ 2 := by
    rw [map_inv, Units.val_inv_eq_inv_val, hv_det, ← inv_pow]
    congr 1
    have hv_inv : algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F (v : (𝓞 F)ˣ) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    exact inv_eq_of_mul_eq_one_left hv_inv
  have hriem_inv (z w : RMComplexSpace F) :
      (rmAutomorphyForm e (r * r * n) τ).riemannForm (F_inv z) (F_inv w) =
        (rmAutomorphyForm e (r * r * n) (γ • τ)).riemannForm z w := by
    have h1 := rmAutomorphyForm_moebius_of_sq_eq_det e (r * r * n) ((v⁻¹ : (𝓞 F)ˣ) : F)
      (inv_mem hγ_plus) hdet_inv (γ • τ)
    simp only [inv_smul_smul] at h1
    simp only [New.riemannForm_def, F_inv, h1]
  obtain ⟨φ_inv, -, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X (γ • τ) τ F_inv hF_inv_lat
      (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) (fun z w ↦ by simpa [rmIntAction] using hriem_inv z w)
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ⁻¹) ((γ • τ) w) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ_plus w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ⁻¹) (toGLReal w γ) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have hvv (w : InfinitePlace F) : (realEmb w ((v : (𝓞 F)ˣ) : F) : ℂ) *
      (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) = 1 := by
    exact_mod_cast (by rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp)
  have h_inv_comp (z : RMComplexSpace F) : F_inv (F_lin z) = z := by
    ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← mul_assoc, div_mul_div_comm, mul_comm (realEmb w _ : ℂ), hvv w, hcoc w, div_one, one_mul]
  have h_comp_inv (z : RMComplexSpace F) : F_lin (F_inv z) = z := by
    ext w; simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← mul_assoc, div_mul_div_comm, hvv w,
      mul_comm (UpperHalfPlane.denom (toGLReal w γ) _), hcoc w, div_one, one_mul]
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_iso : IsIso φ := ⟨φ_inv,
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφi_exp, h_inv_comp, Category.comp_id],
    (isSeparatingFamily_atGeneric_of_surjective (X.u (γ • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφ_exp, h_comp_inv, Category.comp_id]⟩
  have h_cls : (X.fiberBundle (X.ηU τ)).picClass =
      (X.fiberBundle (X.ηU (γ • τ))).picClass.pull φ.left := by
    let u₁ := X.u τ; let N₁ := X.fiberBundle (X.ηU τ)
    let N₂ := (X.fiberBundle (X.ηU (γ • τ))).pull φ.left
    have hN₂_emb : N₂.IsProjEmbedding (X.fiber (X.ηU τ)).hom := by
      have hemb := X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ • τ))).isPullback
      have h_sq : IsPullback φ.left (X.fiber (X.ηU τ)).hom
          (X.fiber (X.ηU (γ • τ))).hom (𝟙 (Spec (.of ℂ))) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact φ.w⟩
      exact hemb.of_isPullback h_sq
    have hPar₁ : N₁.picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
      simpa only [N₁, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hPar₂ : N₂.picClass.ParallelogramLaw := fun T x y ↦ by
      have : IsAdditive φ := hφ_add
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ • τ))
      have hpy : (X.fiberBundle (X.ηU (γ • τ))).picClass.ParallelogramLaw := fun _ a b ↦ by
        simpa only [RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X.parallelogram (hbc.pointEquiv a) (hbc.pointEquiv b)
      have hat (w : T ⟶ X.fiber (X.ηU τ)) : N₂.picClass.atPoint w =
          (X.fiberBundle (X.ηU (γ • τ))).picClass.atPoint (w ≫ φ) := by
        simp only [N₂, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
      have h_add : (x + y) ≫ φ = x ≫ φ + y ≫ φ := add_comp x y φ
      have h_sub : (x - y) ≫ φ = x ≫ φ - y ≫ φ := AddGrpObj.sub_comp x y φ
      have h_zero : (0 : T ⟶ X.fiber (X.ηU τ)) ≫ φ = 0 := AddMonObj.zero_comp φ
      simpa only [hat, h_add, h_sub, h_zero] using hpy (x ≫ φ) (y ≫ φ)
    let B₁ : ThetaTori.LatticeForm u₁.lattice := rmAutomorphyForm e (r * r * n) τ
    have : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
    have h_th₂ := (X.u_theta (γ • τ)).pull (e' := atGeneric u₁.expMap) (f := φ.left) F_lin
      (fun z ↦ by rw [atGeneric_eq, atGeneric_eq, ← Over.comp_left, hφ_exp])
      (fun l hl ↦ (X.u_lattice (γ • τ)).symm ▸ hF_lat l (X.u_lattice τ ▸ hl))
    let n_tors := Nat.card (RMLevelIndex (P.t c) e (r * r * n))
    have hn_tors : n_tors ≠ 0 := by
      have : Nonempty (RMLevelIndex (P.t c) e (r * r * n)) := ⟨0⟩
      exact Nat.card_pos.ne'
    have h_tors_lift : ∀ a ∈ B₁.dualLattice,
        n_tors • a ∈ u₁.lattice ∧ ∃ Φ : Module.End ℂ (N₁.H0 ℂ),
          IsTranslationLift N₁ (u₁.expMap a) Φ := fun a ha ↦ by
      have ha' : a ∈ rmDualLattice (P.t c) e (r * r * n) τ := fun l hl ↦ ha l (by rwa [X.u_lattice τ])
      exact ⟨by rw [X.u_lattice τ]; exact card_rmLevelIndex_nsmul_mem_rmLattice (P.t c) he hN0 τ ha',
        rm_fiber_dualLevel_translationLift hT X τ ha'⟩
    rw [← Pic.pull_picClass]
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u₁ hN₂_emb hPar₁ hPar₂
      (X.u_theta τ) h_th₂ (LinearMap.ext₂ fun z w ↦ by
        simpa only [riemannForm_pullForm] using (hriem_eq z w).symm)
      (fun l hl ↦ rmMultiplier_moebius_eq P he hn hr i 𝔫 ⟨hγ_gp, v, hv_det, hv_sub⟩ hv_sub τ
        (X.u_lattice τ ▸ hl)) hn_tors h_tors_lift
  have h_fib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) e (r ^ i * (r * r * n))) :
      X.fiberSections (X.ηU τ') ω = (X.u τ').expMap (rmLevelLift (P.t c) e (r ^ i * (r * r * n)) τ' ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']
    apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)
  have h_sec (ω : RMLevelIndex (P.t c) e (r ^ i * (r * r * n))) :
      X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (γ • τ)) ω := by
    rw [h_fib_sec τ ω, h_fib_sec (γ • τ) ω, hφ_exp]
    let u_ω : Fin 2 → F := rmLevelLiftVec (P.t c) e (r ^ i * (r * r * n)) ω
    have hdvd : r ^ i * (r * r * n) * polDegree (P.t c) e ∣ rmPrincipalMod P e n r i 𝔫 c :=
      ⟨2 * Ideal.absNorm 𝔫.1, by dsimp only [rmPrincipalMod]; ring⟩
    obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
      ⟨hγ_gp, v, hv_det, hv_sub⟩ hv_sub u_ω hdvd (rmLevelLift_vec_mul_mem he hL0 ω)
    rw [rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap, rmMoebiusMap_rmPeriodMap _ hγ_plus]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ), ← map_sub, hsub]
    exact ⟨_, by rw [Nat.cast_smul_eq_nsmul]; exact (polarizationLattice _).nsmul_mem hw _, rfl⟩
  obtain ⟨hη_eq, hfam_eq⟩ := rm_eq_and_toFamily_of_complex_iso hT X τ (γ • τ) φ h_cls h_sec
  refine ⟨hη_eq.symm, fun u hu ↦ ?_⟩
  obtain ⟨w, hw, hsub⟩ := rmPrincipalUnitCong_vecMul_sub_mem P he hn hr i 𝔫
    ⟨hγ_gp, v, hv_det, hv_sub⟩ hv_sub u (dvd_mul_left _ _) hu
  have hexp_eq : (X.u (γ • τ)).expMap (F_lin (rmPeriodMap τ u)) =
      (X.u (γ • τ)).expMap (rmPeriodMap (γ • τ) u) := by
    rw [rmMoebiusMap_rmPeriodMap _ hγ_plus]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ), ← map_sub, hsub]
    exact ⟨_, by rw [Nat.cast_smul_eq_nsmul]; exact (polarizationLattice _).nsmul_mem hw _, rfl⟩
  have h1 := congrArg (fun f : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU (γ • τ)) ↦
    f.left ≫ (X.toFamily (X.ηU (γ • τ))).left) (hφ_exp (rmPeriodMap τ u))
  dsimp only [Over.comp_left] at h1
  rw [Category.assoc, hfam_eq, hexp_eq] at h1
  exact h1.symm

end PrincipalInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm
