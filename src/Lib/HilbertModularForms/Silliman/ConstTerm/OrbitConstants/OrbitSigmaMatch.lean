module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitFactorMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.MuLine
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicLift
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicMatrix
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitIsoLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group

/-!
# Global Orbit-Point `σ`-Matching (`Constants/OrbitSigmaMatch`)

Combines `OrbitIsoLift`, `AdelicMatrix`, and `OrbitFactorMatch` across all finite factors
`j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫` to prove `exists_delta_sigma_point_eq`:
if `σ : ℂ ≃+* ℂ` fixes `M.KGlob` and fixes the single base factor `(M.X c₁).ηU τ₁`, then there
exists `δ ∈ GL2Plus F` such that
`specMap σ.toRingHom ≫ ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left = ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (δ • τ₀)).left`.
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
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitSigmaMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- If `σ : ℂ ≃+* ℂ` fixes `M.KGlob` and fixes the base abelian factor at `j₀`, then there is
`δ ∈ GL2Plus F` matching `specMap σ ≫ point τ₀` with `point (δ • τ₀)` on all of `U'_{c₀, muLine}`. -/
theorem exists_delta_sigma_point_eq (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (τ₀ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hσ_K : ∀ k : M.KGlob, σ (orbitKGlobToComplex M k) = orbitKGlobToComplex M k)
    (hx : specMap σ.toRingHom ≫ (M.X (orbitClass 𝔫 c₀ j₀.2)).ηU
        (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀) =
      (M.X (orbitClass 𝔫 c₀ j₀.2)).ηU (orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀)) :
    ∃ δ : GL (Fin 2) F, δ ∈ GL2Plus F ∧
      specMap σ.toRingHom ≫ ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (δ • τ₀)).left := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  have hσ_O (o : M.OGlob) : σ (M.ιO o) = M.ιO o := by
    have h1 := hσ_K (algebraMap M.OGlob M.KGlob o)
    have h2 : orbitKGlobToComplex M (algebraMap M.OGlob M.KGlob o) = M.ιO o :=
      IsFractionRing.lift_algebraMap M.hιO o
    rwa [h2] at h1
  let c₁ := orbitClass 𝔫 c₀ j₀.2
  let τ₁ := orbitElem M 𝔫 c₀ j₀.1 j₀.2 • τ₀
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  choose s₁ M_ker q u' s' φ φ_dual ψ hs₁ hM_ker hq hu' hdecomp hs₁_lat _hφ_add hφd_add hψ_add
    hφ_exp h_l _h_r hψ_act h_pic_4q using fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
      exists_orbit_moebius_sigma_iso M 𝔫 c₀ j₀ j τ₀ σ hx
  let M_all_ker : ℕ := ∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, M_ker j
  have hM_all_ker : M_all_ker ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hM_ker j
  let N_base : ℕ := 2 * orbitMLcm M * polDegree (P.t c₁) (M.e c₁) * (M.r c₁ * M.r c₁ * 1) * torsNorm 𝔫
  let N_big : ℕ := N_base * M_all_ker
  have hN_base : N_base ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M))
      (odd_polDegree_of_isOddPolChoice (M.he c₁)).pos.ne')
      (by simp [(M.hr c₁).pos.ne'])) (torsNorm_ne_zero 𝔫)
  have hN_big : N_big ≠ 0 := mul_ne_zero hN_base hM_all_ker
  have hdvd_N : 2 * orbitMLcm M * polDegree (P.t c₁) (M.e c₁) * (M.r c₁ * M.r c₁ * 1) *
      torsNorm 𝔫 ∣ N_big := dvd_mul_right _ _
  obtain ⟨π₀, hπ₀_mem, hπ₀_int, hπ₀_cong⟩ := exists_aligned_period_gen P c₁ hN_big
  obtain ⟨M_mat, d_inv, δ₁, hM_act, hδ₁_det, hH₁_int, hH₁_2M, hH₁_n⟩ :=
    exists_sl2_sigma_approx M 𝔫 c₁ τ₁ σ hσ_K hx hN_big hdvd_N hπ₀_mem hπ₀_int hπ₀_cong
  let δ : GL (Fin 2) F := (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹ * δ₁ * orbitElem M 𝔫 c₀ j₀.1 j₀.2
  have hδ_plus : δ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show δ.det = 1 by simp [δ, hδ₁_det], Units.val_one]
    exact NumberField.isTotallyPositive_one
  have hfactor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      let c_q := orbitClass 𝔫 c₀ j.2
      (M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • (δ • τ₀)) =
        specMap σ.toRingHom ≫ (M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) ∧
      ∀ t : MuTorsIdx P 𝔫 c_q,
        (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t)
            (orbitElem M 𝔫 c₀ j.1 j.2 • (δ • τ₀))).left =
          specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t)
            (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)).left := by
    let c_q := orbitClass 𝔫 c₀ j.2
    let γ' : GL (Fin 2) F := orbitElem M 𝔫 c₀ j.1 j.2 * (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹
    have hγ' : γ' ∈ GL2Plus F :=
      (GL2Plus F).mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2)
        ((GL2Plus F).inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j₀.1 j₀.2))
    have hτ_eq : orbitElem M 𝔫 c₀ j.1 j.2 • τ₀ = γ' • τ₁ := by
      dsimp only [γ', τ₁]; rw [← gl2_mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    have hδ_eq : orbitElem M 𝔫 c₀ j.1 j.2 • (δ • τ₀) = (γ' * δ₁ * γ'⁻¹) • (γ' • τ₁) := by
      dsimp only [γ', τ₁, δ]
      rw [← gl2_mul_smul, ← gl2_mul_smul, ← gl2_mul_smul]
      congr 1; group
    have hM_ker_dvd : M_ker j ∣ M_all_ker := Finset.dvd_prod_of_mem M_ker (Finset.mem_univ j)
    have hN_2M : 2 * orbitMLcm M * M_ker j ∣ N_big := by
      have h1 : 2 * orbitMLcm M ∣ N_base :=
        ⟨polDegree (P.t c₁) (M.e c₁) * (M.r c₁ * M.r c₁ * 1) * torsNorm 𝔫, by dsimp [N_base]; ring⟩
      exact mul_dvd_mul h1 hM_ker_dvd
    have hN_n : torsNorm 𝔫 * M_ker j ∣ N_big :=
      mul_dvd_mul (dvd_mul_left _ _) hM_ker_dvd
    have hmatch : ∀ τ_j' : HilbertHalfSpace F, τ_j' = γ' • τ₁ →
        ∀ (φ' : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU τ_j'))
          (φd' : (M.X c_q).fiber ((M.X c_q).ηU τ_j') ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
          (ψ' : (M.X c_q).fiber ((M.X c_q).ηU τ_j') ≅
            (M.X c_q).fiber (specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j')),
          IsAdditive φd' → IsAdditive ψ'.hom →
          (∀ z, ((M.X c₁).u τ₁).expMap z ≫ φ' = ((M.X c_q).u τ_j').expMap (rmMoebiusMap (s₁ j : F) γ' τ₁ z)) →
          φ' ≫ φd' = M_ker j • 𝟙 _ →
          (∀ x, ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection x ≫ φ') ≫ ψ'.hom =
            (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
              (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j' = specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j')).pullSection
              (x ≫ φ')) →
          (4 * q j * M_ker j ^ 2) •
              (((M.X c_q).fiberBundle (specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j')).pull ψ'.hom.left).picClass =
            (4 * q j * M_ker j ^ 2) • ((M.X c_q).fiberBundle ((M.X c_q).ηU τ_j')).picClass →
          (M.X c_q).ηU ((γ' * δ₁ * γ'⁻¹) • τ_j') = specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j' ∧
          ∀ t : MuTorsIdx P 𝔫 c_q,
            (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) ((γ' * δ₁ * γ'⁻¹) • τ_j')).left =
              specMap σ.toRingHom ≫ (rmTorsionComplexPt M 𝔫 c_q (muTorsToTorsIdx P 𝔫 c_q t) τ_j').left := by
      rintro _ rfl φ' φd' ψ' h1 h2 h3 h4 h5 h6
      exact orbit_factor_sigma_match M 𝔫 c₁ c_q τ₁ hγ' σ hσ_O hx (hs₁ j) (hM_ker j) (hq j)
        (hu' j) (hdecomp j) (hs₁_lat j) φ' φd' ψ' h1 h2 h3 h4 h5 h6 hN_big hN_2M hN_n
        hπ₀_int hπ₀_cong M_mat d_inv hδ₁_det hM_act hH₁_int hH₁_2M hH₁_n
    have hres := hmatch (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) hτ_eq (φ j) (φ_dual j) (ψ j)
      (hφd_add j) (hψ_add j) (hφ_exp j) (h_l j) (hψ_act j) (h_pic_4q j)
    have hδ_eq' : orbitElem M 𝔫 c₀ j.1 j.2 • (δ • τ₀) =
        (γ' * δ₁ * γ'⁻¹) • (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) := by rwa [← hτ_eq] at hδ_eq
    rwa [hδ_eq']
  let C := orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)
  let f₁ : Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ C.scheme := C.point (δ • τ₀)
  let f₂ : Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ C.scheme :=
    Over.homMk (specMap σ.toRingHom ≫ (C.point τ₀).left) (by
      rw [Category.assoc, (C.point τ₀).w]
      change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom M.ιO) = _
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext o; exact hσ_O o)
  have hfeq : f₁ = f₂ := C.hom_ext fun k ↦ by
    apply Over.OverMorphism.ext
    have hL : (f₁ ≫ C.proj k).left = (orbitK1Pts M 𝔫 c₀ (muLine P 𝔫) k (δ • τ₀)).left :=
      congrArg CommaMorphism.left (ReducedClosure.point_comp_proj C (δ • τ₀) k)
    have hR : (f₂ ≫ C.proj k).left = specMap σ.toRingHom ≫ (orbitK1Pts M 𝔫 c₀ (muLine P 𝔫) k τ₀).left := by
      change (specMap σ.toRingHom ≫ (C.point τ₀).left) ≫ (C.proj k).left = _
      rw [Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    rw [hL, hR]
    rcases k with j | ⟨j, ⟨_, ⟨t, rfl⟩⟩⟩
    · exact (hfactor j).1
    · exact (hfactor j).2 t
  exact ⟨δ, hδ_plus, (congrArg CommaMorphism.left hfeq).symm⟩

end OrbitSigmaMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
