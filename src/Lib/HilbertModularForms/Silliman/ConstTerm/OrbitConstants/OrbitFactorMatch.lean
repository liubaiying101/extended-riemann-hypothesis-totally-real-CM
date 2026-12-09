module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicDiffHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DetCongruence
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.SymmetricChar
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionLatticeInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DeltaIso
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.MoebiusExpPair
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitTorsionMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.Shimura.Uniformisation.AppellHumbert
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum

/-!
# Single Orbit-Factor `σ`-Matching (`Constants/OrbitFactorMatch`)

Proves `orbit_factor_sigma_match`: given the `σ`-conjugate fiber isomorphism `ψ : A_j ≅ A_j^σ` from
`OrbitIsoLift` and the `SL₂` approximation `δ₁` from `AdelicMatrix`, shows for `δ_j := γ' * δ₁ * γ'⁻¹`
and `τ_j := γ' • τ₁`:
1. `(M.X c_q).ηU (δ_j • τ_j) = specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j`, and
2. `(rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) (δ_j • τ_j)).left = specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) τ_j).left`
   for every `t : MuTorsIdx P 𝔫 c_q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.LineBundle New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitFactorMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Single orbit-factor `σ`-matching: matches both `(M.X c_q).ηU` and every `muLine` torsion point. -/
theorem orbit_factor_sigma_match (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₁ c_q : NarrowClassGroup F) (τ₁ : HilbertHalfSpace F)
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F) (σ : ℂ ≃+* ℂ)
    (hσ_O : ∀ o : M.OGlob, σ (M.ιO o) = M.ιO o)
    (hx : specMap σ.toRingHom ≫ (M.X c₁).ηU τ₁ = (M.X c₁).ηU τ₁)
    {s₁ M_ker q : ℕ} (hs₁ : s₁ ≠ 0) (hM_ker : M_ker ≠ 0) (hq : q ≠ 0)
    {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {s' : 𝔸ᶠ[𝓞 F, F]ˣ} (hu' : u' ∈ K1 𝔫)
    (hdecomp : diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹)
    (hs₁_lat : ∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))
    (φ : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)))
    (φ_dual : (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
    (ψ : (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)) ≅
      (M.X c_q).fiber (specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁)))
    (hφ_dual_add : IsAdditive φ_dual) (hψ_add : IsAdditive ψ.hom)
    (hφ_exp : ∀ z : RMComplexSpace F,
      ((M.X c₁).u τ₁).expMap z ≫ φ = ((M.X c_q).u (γ' • τ₁)).expMap (rmMoebiusMap (s₁ : F) γ' τ₁ z))
    (h_l : φ ≫ φ_dual = M_ker • 𝟙 ((M.X c₁).fiber ((M.X c₁).ηU τ₁)))
    (hψ_act : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁),
      ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection x ≫ φ) ≫ ψ.hom =
        (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
          (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁) =
            specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁))).pullSection (x ≫ φ))
    (h_pic_4q : (4 * q * M_ker ^ 2) •
        (((M.X c_q).fiberBundle (specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁))).pull ψ.hom.left).picClass =
      (4 * q * M_ker ^ 2) • ((M.X c_q).fiberBundle ((M.X c_q).ηU (γ' • τ₁))).picClass)
    {N_big : ℕ} (hN_big : N_big ≠ 0)
    (hN_2M : 2 * orbitMLcm M * M_ker ∣ N_big) (hN_n : torsNorm 𝔫 * M_ker ∣ N_big)
    {π₀ : F}
    (hπ₀_int : (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)) (d_inv : 𝓞 F) {δ₁ : GL (Fin 2) F} (hδ₁_det : δ₁.det = 1)
    (hM_act :
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![(N_big : F)⁻¹, 0])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 0 0 : F) / (N_big : F), (M_mat 0 1 : F) * π₀ / (N_big : F)]) ∧
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![0, (N_big : F)⁻¹ * π₀])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 1 0 : F) / (N_big : F), (M_mat 1 1 : F) * π₀ / (N_big : F)]))
    (hH₁_int : ∀ i j : Fin 2,
      (((componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hH₁_2M : ∀ i j : Fin 2,
      (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (M_mat i j) :
        integralAdeles (𝓞 F) F) ∈
        completedIdeal F (natIdeal F (mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M))).1)
    (hH₁_n : ∀ i j : Fin 2,
      (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)
        ((Matrix.diagonal ![d_inv, 1] * M_mat) i j) : integralAdeles (𝓞 F) F) ∈
        completedIdeal F 𝔫.1) :
    let δ_j := γ' * δ₁ * γ'⁻¹
    let τ_j := γ' • τ₁
    (M.X c_q).ηU (δ_j • τ_j) = specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j ∧
      ∀ t : MuTorsIdx P 𝔫 c_q,
        (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) (δ_j • τ_j)).left =
          specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) τ_j).left := by
  intro δ_j τ_j
  let X₂ := M.X c_q
  let hbc₂ := rmConcreteFamily_fiberMap_isGroupBaseChange X₂
    (rfl : specMap σ.toRingHom ≫ X₂.ηU τ_j = specMap σ.toRingHom ≫ X₂.ηU τ_j)
  have hδ_j_det : δ_j.det = 1 := by simp [δ_j, hδ₁_det]
  have hδ_j_plus : δ_j ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hδ_j_det, Units.val_one]; exact NumberField.isTotallyPositive_one
  have hδ_j_inv_plus : δ_j⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hδ_j_plus
  obtain ⟨hu'_int, hu'_inv_int, -, -⟩ := mem_level1_iff.mp hu'
  have hHj_int (i k : Fin 2) :
      (((componentRep P c_q)⁻¹ * diagEmb δ_j * componentRep P c_q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i k ∈ integralAdeles (𝓞 F) F := by
    let H₁_gl : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁
    have hγ'_eq : diagEmb γ' = componentRep P c_q * u' * (scalarGL s')⁻¹ * (componentRep P c₁)⁻¹ :=
      eq_mul_inv_of_mul_eq hdecomp
    have hγ'_inv : diagEmb γ'⁻¹ = componentRep P c₁ * scalarGL s' * u'⁻¹ * (componentRep P c_q)⁻¹ := by
      rw [map_inv, hγ'_eq]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hHj_eq : (componentRep P c_q)⁻¹ * diagEmb δ_j * componentRep P c_q = u' * H₁_gl * u'⁻¹ := by
      calc (componentRep P c_q)⁻¹ * diagEmb δ_j * componentRep P c_q
          = (componentRep P c_q)⁻¹ * (diagEmb γ' * diagEmb δ₁ * diagEmb γ'⁻¹) * componentRep P c_q := by
            simp only [δ_j, map_mul]
        _ = u' * ((scalarGL s')⁻¹ * H₁_gl * scalarGL s') * u'⁻¹ := by
            rw [hγ'_eq, hγ'_inv]
            simp only [H₁_gl, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        _ = u' * H₁_gl * u'⁻¹ := by
            congr 2; rw [← map_inv, scalarGL_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [hHj_eq, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem
      (mul_mem (add_mem (mul_mem (hu'_int i 0) (hH₁_int 0 0)) (mul_mem (hu'_int i 1) (hH₁_int 1 0)))
        (hu'_inv_int 0 k))
      (mul_mem (add_mem (mul_mem (hu'_int i 0) (hH₁_int 0 1)) (mul_mem (hu'_int i 1) (hH₁_int 1 1)))
        (hu'_inv_int 1 k))
  obtain ⟨φ_δ, hφ_δ_add, hF_inv_lat, hφ_δ_exp⟩ :=
    exists_delta_moebius_iso M c_q hδ_j_det τ_j hHj_int
  let : IsAdditive φ_δ.hom := hφ_δ_add
  let : IsAdditive ψ.hom := hψ_add
  let θ_j : X₂.fiber (X₂.ηU (δ_j • τ_j)) ≅ X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ_j) :=
    φ_δ ≪≫ ψ
  let : IsAdditive θ_j.hom := by change IsAdditive (φ_δ.hom ≫ ψ.hom); infer_instance
  have hθ_match (w : Fin 2 → F) (M_tor : ℕ) (hM_dvd : M_tor * M_ker ∣ N_big)
      (hw_tor : (M_tor : F) • w ∈ polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))
      (hdiff : ∀ i : Fin 2,
        (toAdel P c_q w ᵥ*
          (((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
            ((((componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
                Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) -
              M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) *
            ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) i ∈
          integralAdeles (𝓞 F) F) :
      (X₂.u (δ_j • τ_j)).expMap (rmPeriodMap (δ_j • τ_j) w) ≫ θ_j.hom =
        hbc₂.pullSection ((X₂.u τ_j).expMap (rmPeriodMap τ_j w)) :=
    theta_j_eq_pullSection_of_adelic_diff M 𝔫 c₁ c_q τ₁ hγ' σ hx hs₁ hM_ker hu' hdecomp hs₁_lat
      φ φ_dual ψ hφ_dual_add hψ_add hφ_exp h_l hψ_act hN_big hπ₀_int hπ₀_cong M_mat hδ₁_det
      hM_act φ_δ.hom hφ_δ_exp hM_dvd hw_tor hdiff
  let L_lev := M.r c_q ^ M.i c_q * (M.r c_q * M.r c_q * 1)
  have hN0 : M.r c_q * M.r c_q * 1 ≠ 0 := by simp [(M.hr c_q).pos.ne']
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c_q).pos.ne') hN0
  have h_fib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c_q) (M.e c_q) L_lev) :
      X₂.fiberSections (X₂.ηU τ') ω = (X₂.u τ').expMap (rmLevelLift (P.t c_q) (M.e c_q) L_lev τ' ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ')).pointEquiv.injective
    rw [← X₂.σ_at ω τ']; apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ')).pullSection_comp (X₂.σ ω)
  have h_sec (ω : RMLevelIndex (P.t c_q) (M.e c_q) L_lev) :
      X₂.fiberSections (X₂.ηU (δ_j • τ_j)) ω ≫ θ_j.hom =
        X₂.fiberSections (specMap σ.toRingHom ≫ X₂.ηU τ_j) ω := by
    rw [← pullSection_fiberSections X₂ τ_j σ ω, h_fib_sec (δ_j • τ_j) ω, h_fib_sec τ_j ω,
      rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap]
    have hM_odd_ne : orbitMOdd M c_q ≠ 0 :=
      mul_ne_zero hL0 (odd_polDegree_of_isOddPolChoice (M.he c_q)).pos.ne'
    have hM_dvd_2M : orbitMOdd M c_q ∣ 2 * orbitMLcm M :=
      (orbitMOdd_dvd_orbitMLcm M c_q).trans (dvd_mul_left _ 2)
    have hM_dvd_N : orbitMOdd M c_q * M_ker ∣ N_big :=
      (Nat.mul_dvd_mul_right hM_dvd_2M M_ker).trans hN_2M
    have hw_lev := rmLevelLift_vec_mul_mem (M.he c_q) hL0 ω
    exact hθ_match _ (orbitMOdd M c_q) hM_dvd_N hw_lev
      (adelic_diff_mem_of_dvd_two_mul_lcm M 𝔫 c_q hu' M_mat hH₁_int hH₁_2M hM_odd_ne
        hM_dvd_2M hw_lev)
  have h_cls : (X₂.fiberBundle (X₂.ηU (δ_j • τ_j))).picClass =
      (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ_j)).picClass.pull θ_j.hom.left := by
    let u_new := X₂.u (δ_j • τ_j)
    let N_new := X₂.fiberBundle (X₂.ηU (δ_j • τ_j))
    let N_old := X₂.fiberBundle (X₂.ηU τ_j)
    let N_σ := X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ_j)
    let L_pull := N_σ.pull θ_j.hom.left
    have hL_emb : L_pull.IsProjEmbedding (X₂.fiber (X₂.ηU (δ_j • τ_j))).hom := by
      have hemb := X₂.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (specMap σ.toRingHom ≫ X₂.ηU τ_j)).isPullback
      have h_sq : IsPullback θ_j.hom.left (X₂.fiber (X₂.ηU (δ_j • τ_j))).hom
          (X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ_j)).hom (𝟙 (Spec (.of ℂ))) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact θ_j.hom.w⟩
      exact hemb.of_isPullback h_sq
    have hPar_new : N_new.picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU (δ_j • τ_j))
      simpa only [N_new, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X₂.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hPar_pull : L_pull.picClass.ParallelogramLaw := fun T x y ↦ by
      have hpy : N_σ.picClass.ParallelogramLaw := fun _ a b ↦ by
        have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (specMap σ.toRingHom ≫ X₂.ηU τ_j)
        simpa only [N_σ, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X₂.parallelogram (hbc.pointEquiv a) (hbc.pointEquiv b)
      have hat (w : T ⟶ X₂.fiber (X₂.ηU (δ_j • τ_j))) : L_pull.picClass.atPoint w =
          N_σ.picClass.atPoint (w ≫ θ_j.hom) := by
        simp only [L_pull, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
      simpa only [hat, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp] using hpy (x ≫ θ_j.hom) (y ≫ θ_j.hom)
    obtain ⟨B_p, χ_p, θ_p, hθ_p, -⟩ := u_new.appell_humbert hL_emb hPar_pull
    have h_rf : (rmAutomorphyForm (M.e c_q) (M.r c_q * M.r c_q * 1) (δ_j • τ_j)).riemannForm =
        B_p.riemannForm := by
      let K_mult : ℕ := 4 * q * M_ker ^ 2
      have hK0 : K_mult ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero 2 hM_ker)
      have hpow : (L_pull.pow K_mult).picClass = ((N_old.pull φ_δ.hom.left).pow K_mult).picClass := by
        rw [picClass_pow, picClass_pow]
        have hp := congrArg (Pic.pull φ_δ.hom.left) h_pic_4q
        rw [map_nsmul, map_nsmul, Pic.pull_picClass, Pic.pull_picClass] at hp
        simpa only [K_mult, L_pull, N_σ, N_old, θ_j, Iso.trans_hom, Over.comp_left, LineBundle.pull_comp] using hp
      obtain ⟨w_fr, hw_fr⟩ := picClass_eq_iff.mp hpow
      have h_th_old := (X₂.u_theta τ_j).pull (e' := atGeneric u_new.expMap) (f := φ_δ.hom.left)
        (rmMoebiusMap (1 : F) δ_j⁻¹ (δ_j • τ_j))
        (fun z ↦ by rw [atGeneric_eq, atGeneric_eq, ← Over.comp_left, hφ_δ_exp])
        (fun l hl ↦ (X₂.u_lattice τ_j).symm ▸ hF_inv_lat l (X₂.u_lattice (δ_j • τ_j) ▸ hl))
      have h_u_per (l : RMComplexSpace F) (hl : l ∈ u_new.lattice) (z : RMComplexSpace F) :
          atGeneric u_new.expMap (z + l) = atGeneric u_new.expMap z := by
        rw [atGeneric, atGeneric, map_add, (u_new.eq_zero_iff l).1 hl, add_zero]
      obtain ⟨h_r, -, -⟩ := (hθ_p.pow K_mult).riemannForm_eq_of_isFrame (h_th_old.pow K_mult) hw_fr
        (fun z ↦ (u_new.immersive z).1) h_u_per
      refine LinearMap.ext₂ fun x y ↦ ?_
      let B_old_pull : RealComplexForm (RMComplexSpace F) :=
        (rmAutomorphyForm (M.e c_q) (M.r c_q * M.r c_q * 1) τ_j).pullForm
          (rmMoebiusMap (1 : F) δ_j⁻¹ (δ_j • τ_j))
      have h1 : (K_mult : ℝ) * B_p.riemannForm x y =
          (K_mult : ℝ) * B_old_pull.riemannForm x y := by
        have := congrArg (fun f : LinearMap.BilinForm ℝ (RMComplexSpace F) ↦ f x y) h_r
        simpa [map_nsmul, nsmul_eq_mul, B_old_pull] using this
      have h2 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hK0) h1
      rw [h2]
      dsimp only [B_old_pull]
      rw [riemannForm_pullForm, New.riemannForm_def, New.riemannForm_def]
      have h1a := rmAutomorphyForm_moebius_of_det_one (M.e c_q) (M.r c_q * M.r c_q * 1) hδ_j_inv_plus
        (by rw [map_inv, hδ_j_det, inv_one]) (δ_j • τ_j) x y
      have h2a := rmAutomorphyForm_moebius_of_det_one (M.e c_q) (M.r c_q * M.r c_q * 1) hδ_j_inv_plus
        (by rw [map_inv, hδ_j_det, inv_one]) (δ_j • τ_j) y x
      rw [inv_smul_smul] at h1a h2a
      rw [h1a, h2a]
    have h_char : ∀ l ∈ u_new.lattice,
        rmMultiplier (M.e c_q) (M.r c_q * M.r c_q * 1) (δ_j • τ_j) l = χ_p l := by
      intro l hl
      rw [X₂.u_lattice (δ_j • τ_j)] at hl
      obtain ⟨v, hv_lat, rfl⟩ := hl
      have hv_pol : v ∈ polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := hv_lat
      let w : Fin 2 → F := (2 : F)⁻¹ • v
      have h2w : (2 : F) • w = v := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      have h2w_n : 2 • rmPeriodMap (δ_j • τ_j) w = rmPeriodMap (δ_j • τ_j) v := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F 2 w]; exact congrArg _ (by simpa using h2w)
      have h2w_old : 2 • rmPeriodMap τ_j w = rmPeriodMap τ_j v := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F 2 w]; exact congrArg _ (by simpa using h2w)
      have hx2_new : 2 • u_new.expMap (rmPeriodMap (δ_j • τ_j) w) = 0 := by
        rw [← map_nsmul, h2w_n, ← u_new.eq_zero_iff, X₂.u_lattice (δ_j • τ_j)]; exact ⟨v, hv_pol, rfl⟩
      have hx2_old : 2 • (X₂.u τ_j).expMap (rmPeriodMap τ_j w) = 0 := by
        rw [← map_nsmul, h2w_old, ← (X₂.u τ_j).eq_zero_iff, X₂.u_lattice τ_j]; exact ⟨v, hv_pol, rfl⟩
      have hconst_id (τ' : HilbertHalfSpace F) : HasConstFunctions (X₂.fiber (X₂.ηU τ')).hom := by
        have h := rm_fiber_hasConstFunctions_sigma (M.isUnit_card_base c_q) X₂ τ' (RingHom.id ℂ)
        have hid : specMap (RingHom.id ℂ) ≫ X₂.ηU τ' = X₂.ηU τ' := by
          rw [specMap]; simp
        exact (show ∀ (t : Spec (.of ℂ) ⟶ X₂.U_ab.toScheme), t = X₂.ηU τ' →
          HasConstFunctions (X₂.fiber t).hom → HasConstFunctions (X₂.fiber (X₂.ηU τ')).hom from by
          rintro _ rfl h'; exact h') _ hid h
      have hconst_new := hconst_id (δ_j • τ_j)
      have hconst_old := hconst_id τ_j
      have hconst_σ := rm_fiber_hasConstFunctions_sigma (M.isUnit_card_base c_q) X₂ τ_j σ.toRingHom
      have h_sym_σ := rm_fiberBundle_isSymmetric X₂ (specMap σ.toRingHom ≫ X₂.ηU τ_j)
      have h_sym_old := rm_fiberBundle_isSymmetric X₂ (X₂.ηU τ_j)
      have h_sym_pull := picClass_pull_isSymmetric_of_isAdditive θ_j.hom N_σ h_sym_σ
      have hN_σ_eq : N_σ = N_old.pull (X₂.fiberMap (rfl : specMap σ.toRingHom ≫ X₂.ηU τ_j = _)).left := by
        dsimp only [N_σ, N_old, RMConcreteFamily.fiberBundle]
        rw [← LineBundle.pull_comp]
        congr 1
        exact ((isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU τ_j)).isPullback.lift_fst _ _ _).symm
      have h2_dvd_N : 2 * M_ker ∣ N_big :=
        (Nat.mul_dvd_mul_right (dvd_mul_right 2 (orbitMLcm M)) M_ker).trans hN_2M
      have hw2_pol : ((2 : ℕ) : F) • w ∈ polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [Nat.cast_ofNat, h2w]; exact hv_pol
      have hmatch2 := hθ_match w 2 h2_dvd_N hw2_pol
        (adelic_diff_mem_of_dvd_two_mul_lcm M 𝔫 c_q hu' M_mat hH₁_int hH₁_2M two_ne_zero
          (dvd_mul_right 2 _) hw2_pol)
      have h1 := (symQuadVal_eq_char_of_hasThetaCoords u_new hconst_new L_pull hθ_p h_sym_pull
        (rmPeriodMap (δ_j • τ_j) w) hx2_new).1
      rw [h2w_n] at h1
      have h2 := symQuadVal_pull_additive θ_j.hom hconst_new hconst_σ N_σ h_sym_σ hx2_new
      have h3 := (symQuadVal_eq_char_of_hasThetaCoords (X₂.u τ_j) hconst_old N_old (X₂.u_theta τ_j)
        h_sym_old (rmPeriodMap τ_j w) hx2_old).1
      rw [h2w_old] at h3
      have h4 : symQuadVal N_σ h_sym_σ (hbc₂.pullSection ((X₂.u τ_j).expMap (rmPeriodMap τ_j w))) =
          σ (symQuadVal N_old h_sym_old ((X₂.u τ_j).expMap (rmPeriodMap τ_j w))) := by
        have hbc_q := symQuadVal_baseChange hbc₂ hconst_σ hconst_old N_old h_sym_old hx2_old
        convert hbc_q using 2
      calc rmMultiplier (M.e c_q) (M.r c_q * M.r c_q * 1) (δ_j • τ_j) (rmPeriodMap (δ_j • τ_j) v)
          = σ (rmMultiplier (M.e c_q) (M.r c_q * M.r c_q * 1) τ_j (rmPeriodMap τ_j v)) :=
            (sigma_rmMultiplier_rmPeriodMap_eq (M.he c_q) _ σ τ_j (δ_j • τ_j) hv_pol).symm
        _ = σ (symQuadVal N_old h_sym_old ((X₂.u τ_j).expMap (rmPeriodMap τ_j w))) := by rw [h3]
        _ = symQuadVal N_σ h_sym_σ (hbc₂.pullSection ((X₂.u τ_j).expMap (rmPeriodMap τ_j w))) := h4.symm
        _ = symQuadVal N_σ h_sym_σ (u_new.expMap (rmPeriodMap (δ_j • τ_j) w) ≫ θ_j.hom) := by rw [hmatch2]
        _ = symQuadVal L_pull h_sym_pull (u_new.expMap (rmPeriodMap (δ_j • τ_j) w)) := h2.symm
        _ = χ_p (rmPeriodMap (δ_j • τ_j) v) := h1
    let B_new : ThetaTori.LatticeForm u_new.lattice :=
      rmAutomorphyForm (M.e c_q) (M.r c_q * M.r c_q * 1) (δ_j • τ_j)
    have : IsPosRiemann B_new := rmAutomorphyForm_isPosRiemann (M.he c_q).2.1 hN0 (δ_j • τ_j)
    let n_tors : ℕ := Nat.card (RMLevelIndex (P.t c_q) (M.e c_q) (M.r c_q * M.r c_q * 1))
    have hn_tors : n_tors ≠ 0 := by
      have : Nonempty (RMLevelIndex (P.t c_q) (M.e c_q) (M.r c_q * M.r c_q * 1)) := ⟨0⟩
      exact Nat.card_pos.ne'
    have h_tors_lift : ∀ b ∈ B_new.dualLattice,
        n_tors • b ∈ u_new.lattice ∧ ∃ Φ : Module.End ℂ (N_new.H0 ℂ),
          IsTranslationLift N_new (u_new.expMap b) Φ := fun b hb ↦ by
      have hb' : b ∈ rmDualLattice (P.t c_q) (M.e c_q) (M.r c_q * M.r c_q * 1) (δ_j • τ_j) :=
        fun l hl ↦ hb l (by rwa [X₂.u_lattice (δ_j • τ_j)])
      exact ⟨by rw [X₂.u_lattice (δ_j • τ_j)]
                exact card_rmLevelIndex_nsmul_mem_rmLattice (P.t c_q) (M.he c_q) hN0 (δ_j • τ_j) hb',
        rm_fiber_dualLevel_translationLift (M.isUnit_card_base c_q) X₂ (δ_j • τ_j) hb'⟩
    rw [← Pic.pull_picClass]
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u_new hL_emb hPar_new hPar_pull
      (X₂.u_theta (δ_j • τ_j)) hθ_p h_rf h_char hn_tors h_tors_lift
  obtain ⟨hη_eq, hfam_eq⟩ := rm_eq_and_toFamily_of_complex_iso_sigma (M.isUnit_card_base c_q)
    X₂ (δ_j • τ_j) τ_j σ hσ_O θ_j.hom h_cls h_sec
  refine ⟨hη_eq, fun t ↦ ?_⟩
  have hrep_sub : torsIdxRep (muTorsToTorsIdx P 𝔫 c_q t) - ![0, muTorsRep t] ∈
      polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c_q t)).choose_spec
    have hmem_z : ![(0 : F), muTorsRep t] ∈ torsSubmod P 𝔫 c_q := by
      rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.restrictScalars_mem, mem_polarizationLattice]
      refine ⟨by simp, ?_⟩
      have hm := muTorsRep_torsNorm_mem P 𝔫 c_q t
      change _ ∈ muTorsFracIdeal P c_q at hm; rw [muTorsFracIdeal] at hm; simpa using hm
    have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t], hmem_z⟩ : torsSubmod P 𝔫 c_q) =
        muTorsToTorsIdx P 𝔫 c_q t := by
      have hconv := congrArg (muTorsToTorsIdx P 𝔫 c_q) (muTorsRep_mk_sub_mem P 𝔫 c_q t)
      rw [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
      exact hconv
    exact (Submodule.Quotient.eq
      ((Submodule.restrictScalars ℤ (polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))).submoduleOf
        (torsSubmod P 𝔫 c_q))).mp (hq.trans hmk.symm)
  have hexp_eq (τ' : HilbertHalfSpace F) :
      (X₂.u τ').expMap (rmPeriodMap τ' (torsIdxRep (muTorsToTorsIdx P 𝔫 c_q t))) =
        (X₂.u τ').expMap (rmPeriodMap τ' ![0, muTorsRep t]) :=
    sub_eq_zero.mp (by
      rw [← map_sub, ← (X₂.u τ').eq_zero_iff, X₂.u_lattice τ', ← map_sub]
      exact ⟨_, hrep_sub, rfl⟩)
  have hw_tor : (torsNorm 𝔫 : F) • ![(0 : F), muTorsRep t] ∈
      polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mem_polarizationLattice]
    refine ⟨by simp, ?_⟩
    have hm := muTorsRep_torsNorm_mem P 𝔫 c_q t
    change _ ∈ muTorsFracIdeal P c_q at hm; rw [muTorsFracIdeal] at hm; simpa using hm
  have hexp_pt :
      (X₂.u (δ_j • τ_j)).expMap (rmPeriodMap (δ_j • τ_j) (torsIdxRep (muTorsToTorsIdx P 𝔫 c_q t))) ≫ θ_j.hom =
        hbc₂.pullSection ((X₂.u τ_j).expMap (rmPeriodMap τ_j (torsIdxRep (muTorsToTorsIdx P 𝔫 c_q t)))) := by
    rw [hexp_eq (δ_j • τ_j), hexp_eq τ_j]
    exact hθ_match ![0, muTorsRep t] (torsNorm 𝔫) hN_n hw_tor
      (adelic_diff_mem_of_muTorsRep P 𝔫 c_q hu' M_mat d_inv hH₁_int hH₁_n t)
  let t₀ := muTorsToTorsIdx P 𝔫 c_q t
  have hw_pt (τ' : HilbertHalfSpace F) :
      (rmTorsionComplexPt M 𝔫 c_q t₀ τ').left ≫ (rmMTorsion X₂ (torsNorm_ne_zero 𝔫)).toOver.hom =
        X₂.ηU τ' := by
    rw [← (rmMTorsionι X₂ (torsNorm_ne_zero 𝔫)).w, ← Category.assoc, rmTorsionComplexPt_comp_ι,
      Category.assoc, (X₂.toFamily (X₂.ηU τ')).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, Over.w]; exact Category.id_comp _
  let pt₁ : Over.mk (X₂.ηU (δ_j • τ_j)) ⟶ (rmMTorsion X₂ (torsNorm_ne_zero 𝔫)).toOver :=
    Over.homMk (rmTorsionComplexPt M 𝔫 c_q t₀ (δ_j • τ_j)).left (hw_pt (δ_j • τ_j))
  let pt₂ : Over.mk (X₂.ηU (δ_j • τ_j)) ⟶ (rmMTorsion X₂ (torsNorm_ne_zero 𝔫)).toOver :=
    Over.homMk (specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q t₀ τ_j).left)
      (by rw [Category.assoc, hw_pt τ_j, ← hη_eq]; rfl)
  have hcomp : pt₁ ≫ rmMTorsionι X₂ (torsNorm_ne_zero 𝔫) =
      pt₂ ≫ rmMTorsionι X₂ (torsNorm_ne_zero 𝔫) := by
    apply OverMorphism.ext
    change (rmTorsionComplexPt M 𝔫 c_q t₀ (δ_j • τ_j)).left ≫ (rmMTorsionι X₂ (torsNorm_ne_zero 𝔫)).left =
      (specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q t₀ τ_j).left) ≫
        (rmMTorsionι X₂ (torsNorm_ne_zero 𝔫)).left
    rw [Category.assoc, rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι, ← hfam_eq,
      ← Category.assoc, ← Over.comp_left, hexp_pt]
    have hfm : (X₂.fiberMap (rfl : specMap σ.toRingHom ≫ X₂.ηU τ_j = _)).left ≫
        (X₂.toFamily (X₂.ηU τ_j)).left = (X₂.toFamily (specMap σ.toRingHom ≫ X₂.ηU τ_j)).left :=
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU τ_j)).isPullback.lift_fst _ _ _
    rw [← hfm, ← Category.assoc, hbc₂.pullSection_comp, Category.assoc]
  exact congrArg CommaMorphism.left ((mono_rmMTorsionι X₂ (torsNorm_ne_zero 𝔫)).right_cancellation
    pt₁ pt₂ hcomp)

end OrbitFactorMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
