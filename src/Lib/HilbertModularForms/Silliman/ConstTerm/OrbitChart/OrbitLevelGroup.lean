module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSpeiserDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TorsionSepForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionPoints
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspEscape
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspLimits
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.NullFiberCount
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Common Congruence Group `orbitΓ₁` (`OrbitLevelGroup`)

Constructs `orbitΓ₁ M 𝔫 c₀ := augThetaLevelGroup P c₀ (M.e c₀) 1 (orbitLevelNumber M 𝔫 c₀)`
containing all needed level, torsion, and conjugation ideals:
- `orbitΓ₁ ≤ Gamma P 𝔫 c₀` (`orbitΓ₁_le_gamma`);
- `HasSubpolyGrowth (orbitΓ₁ M 𝔫 c₀)` (`hasSubpolyGrowth_orbitΓ₁`);
- `FiniteIndex` in `GammaPrincipal P 1 c₀` (`finiteIndex_orbitΓ₁_in_one`);
- Normalized by `Gamma P 𝔫 c₀` (`conj_mem_orbitΓ₁`);
- Conjugates under `orbitElem j` lie in factor theta groups (`orbitΓ₁_conj_mem_rmThetaCong`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section OrbitLevelGroup

omit [NumberField.IsTotallyReal F] in
lemma rmThetaCongSubgroup_mono (P0 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {n r r' : ℕ}
    (hdvd : r ∣ r') :
    rmThetaCongSubgroup P0 e n r' ≤ rmThetaCongSubgroup P0 e n r := by
  intro γ hγ
  rcases hdvd with ⟨k, rfl⟩
  rcases hγ with ⟨v, hdet, ⟨a, d, ha, hd⟩, hb, hc⟩
  let M : ℕ := 8 * (r * r * n) * polDegree P0 e
  let M' : ℕ := 8 * (r * k * (r * k) * n) * polDegree P0 e
  have hM' : M' = M * (k * k) := by dsimp only [M, M']; ring
  refine ⟨v, hdet, ⟨(k * k : ℕ) * a, (k * k : ℕ) * d, ?_, ?_⟩, ?_, ?_⟩
  · change (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F v + (M : F) * algebraMap (𝓞 F) F ((k * k : ℕ) * a)
    have ha' : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F v + (M' : F) * algebraMap (𝓞 F) F a := ha
    rw [ha', hM']; push_cast; ring
  · change (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F v + (M : F) * algebraMap (𝓞 F) F ((k * k : ℕ) * d)
    have hd' : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F v + (M' : F) * algebraMap (𝓞 F) F d := hd
    rw [hd', hM']; push_cast; ring
  · rw [FractionalIdeal.mem_singleton_mul] at hb ⊢
    obtain ⟨y, hy, hy_eq⟩ := hb
    refine ⟨((k * k : ℕ) : 𝓞 F) • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [Algebra.smul_def, map_natCast, hy_eq]; push_cast; ring
  · rw [FractionalIdeal.mem_singleton_mul] at hc ⊢
    obtain ⟨y, hy, hy_eq⟩ := hc
    refine ⟨((k * k : ℕ) : 𝓞 F) • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [Algebra.smul_def, map_natCast, hy_eq]; push_cast; ring

lemma orbitFactorMNeZero (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    8 * (M.r c * M.r c * 1) * polDegree (P.t c) (M.e c) ≠ 0 := by
  have hr : M.r c ≠ 0 := (M.hr c).pos.ne'
  have hpol : polDegree (P.t c) (M.e c) ≠ 0 := (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
  positivity

def orbitConjIdeal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : Ideal (𝓞 F) :=
  let c_j := orbitClass 𝔫 c₀ j.2
  let hM_j := orbitFactorMNeZero M c_j
  let _h0 : (natIdeal F hM_j).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hM_j).2
  let h_j : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    (componentRep P c_j)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) * componentRep P c₀
  (exists_map_conj_principalLevel_le F h_j⁻¹ _h0).choose

lemma orbitConjIdeal_spec (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    let c_j := orbitClass 𝔫 c₀ j.2
    let hM_j := orbitFactorMNeZero M c_j
    let _h0 : (natIdeal F hM_j).1 ≠ ⊥ := by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hM_j).2
    let h_j : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      (componentRep P c_j)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) * componentRep P c₀
    orbitConjIdeal M 𝔫 c₀ j ≠ ⊥ ∧
      ∀ ⦃u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]⦄,
        u ∈ principalLevel F (Fin 2) (orbitConjIdeal M 𝔫 c₀ j) →
        h_j * u * h_j⁻¹ ∈ principalLevel F (Fin 2) (natIdeal F hM_j).1 := by
  let c_j := orbitClass 𝔫 c₀ j.2
  let hM_j := orbitFactorMNeZero M c_j
  let _h0 : (natIdeal F hM_j).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hM_j).2
  let h_j : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    (componentRep P c_j)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) * componentRep P c₀
  obtain ⟨hne, hmap⟩ := (exists_map_conj_principalLevel_le F h_j⁻¹ _h0).choose_spec
  refine ⟨hne, fun u hu ↦ ?_⟩
  have h1 := hmap (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩)
  change h_j * u * h_j⁻¹ ∈ _ at h1
  have h2 : h_j * u * h_j⁻¹ =
      (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) *
        componentRep P c₀ * u * ((componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ *
          diagEmb (orbitElem M 𝔫 c₀ j.1 j.2) * componentRep P c₀)⁻¹ := by
    dsimp only [h_j]
  exact h2 ▸ h1

def orbitLevelNumber (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ℕ :=
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  (M.r c₀ ^ M.i c₀ * M.r c₀) * torsNorm 𝔫 * Ideal.absNorm 𝔫.1 *
    (∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      Ideal.absNorm (orbitConjIdeal M 𝔫 c₀ j) * (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) *
        polDegree (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2))))

lemma orbitLevelNumber_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitLevelNumber M 𝔫 c₀ ≠ 0 := by
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  have h1 : M.r c₀ ^ M.i c₀ * M.r c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c₀).pos.ne') (M.hr c₀).pos.ne'
  have h2 : torsNorm 𝔫 ≠ 0 := torsNorm_ne_zero 𝔫
  have h3 : Ideal.absNorm 𝔫.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have h4 : (∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      Ideal.absNorm (orbitConjIdeal M 𝔫 c₀ j) * (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) *
        polDegree (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (orbitConjIdeal_spec M 𝔫 c₀ j).1)
      (mul_ne_zero (mul_ne_zero (M.hr _).pos.ne' (M.hr _).pos.ne')
        (odd_polDegree_of_isOddPolChoice (M.he _)).pos.ne')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

lemma orbitLevelMul_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    8 * (orbitLevelNumber M 𝔫 c₀ * orbitLevelNumber M 𝔫 c₀ * 1) *
      polDegree (P.t c₀) (M.e c₀) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (orbitLevelNumber_ne_zero M 𝔫 c₀)
    (orbitLevelNumber_ne_zero M 𝔫 c₀)) one_ne_zero))
    (odd_polDegree_of_isOddPolChoice (M.he c₀)).pos.ne'

/-- Common finite-index congruence group `orbitΓ₁ ≤ Gamma P 𝔫 c₀` normalized by `Gamma P 𝔫 c₀`
with subpolynomial growth. -/
def orbitΓ₁ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  augThetaLevelGroup P c₀ (M.e c₀) 1 (orbitLevelNumber M 𝔫 c₀) (orbitLevelMul_ne_zero M 𝔫 c₀)

lemma natIdeal_orbitΓ₁_le_ideal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    (natIdeal F (orbitLevelMul_ne_zero M 𝔫 c₀)).1 ≤ 𝔫.1 := by
  rw [natIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  have hd0 : Ideal.absNorm 𝔫.1 ∣ orbitLevelNumber M 𝔫 c₀ := by
    dsimp only [orbitLevelNumber]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd : Ideal.absNorm 𝔫.1 ∣ 8 * (orbitLevelNumber M 𝔫 c₀ * orbitLevelNumber M 𝔫 c₀ * 1) *
      polDegree (P.t c₀) (M.e c₀) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hd0 _) _) _) _
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔫.1)

lemma orbitΓ₁_le_gamma (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitΓ₁ M 𝔫 c₀ ≤ Gamma P 𝔫 c₀ :=
  inf_le_right.trans (gammaPrincipal_le_gamma P (natIdeal_orbitΓ₁_le_ideal M 𝔫 c₀) c₀)

lemma hasSubpolyGrowth_orbitΓ₁ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : HasSubpolyGrowth (orbitΓ₁ M 𝔫 c₀) :=
  hasSubpolyGrowth_augThetaLevelGroup P c₀ (M.e c₀) 1 (orbitLevelNumber M 𝔫 c₀)
    (orbitLevelMul_ne_zero M 𝔫 c₀)

lemma finiteIndex_orbitΓ₁_in_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
  finiteIndex_augThetaLevelGroup_in_one P c₀ (M.e c₀) 1 (orbitLevelNumber M 𝔫 c₀)
    (orbitLevelMul_ne_zero M 𝔫 c₀)

lemma conj_mem_orbitΓ₁ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g γ : GL (Fin 2) F} (hg : g ∈ Gamma P 𝔫 c₀)
    (hγ : γ ∈ orbitΓ₁ M 𝔫 c₀) : g * γ * g⁻¹ ∈ orbitΓ₁ M 𝔫 c₀ :=
  conj_mem_augThetaLevelGroup P c₀ (M.e c₀) 1 (orbitLevelNumber M 𝔫 c₀)
    (orbitLevelMul_ne_zero M 𝔫 c₀) (gamma_le_gammaPrincipal_one P 𝔫 c₀ hg) hγ

lemma orbitΓ₁_le_rmThetaCong_cut (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitΓ₁ M 𝔫 c₀ ≤ rmThetaCongSubgroup (P.t c₀) (M.e c₀) 1 (M.r c₀ ^ M.i c₀ * M.r c₀) :=
  inf_le_left.trans (rmThetaCongSubgroup_mono (P.t c₀) (M.e c₀)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))

lemma orbitΓ₁_conj_mem_rmThetaCong (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) {γ : GL (Fin 2) F}
    (hγ : γ ∈ orbitΓ₁ M 𝔫 c₀) :
    orbitElem M 𝔫 c₀ j.1 j.2 * γ * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ ∈
      rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
        (M.r (orbitClass 𝔫 c₀ j.2)) := by
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let c_j := orbitClass 𝔫 c₀ j.2
  let g_j := orbitElem M 𝔫 c₀ j.1 j.2
  let hM_j := orbitFactorMNeZero M c_j
  obtain ⟨v, hdet_v, hv_cong⟩ := exists_unit_of_mem_augThetaLevelGroup P c₀ (M.e c₀) 1
    (orbitLevelNumber M 𝔫 c₀) (orbitLevelMul_ne_zero M 𝔫 c₀) hγ
  have hg_pos : g_j ∈ GL2Plus F := orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2
  have hγ_pos : (g_j * γ * g_j⁻¹) ∈ GL2Plus F :=
    (GL2Plus F).mul_mem ((GL2Plus F).mul_mem hg_pos hγ.2.1) (inv_mem hg_pos)
  have hnat_sub_conj : (natIdeal F (orbitLevelMul_ne_zero M 𝔫 c₀)).1 ≤ orbitConjIdeal M 𝔫 c₀ j := by
    rw [natIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hd1 : Ideal.absNorm (orbitConjIdeal M 𝔫 c₀ j) ∣ orbitLevelNumber M 𝔫 c₀ := by
      dsimp only [orbitLevelNumber]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_of_dvd_left dvd_rfl _)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
    have hd : Ideal.absNorm (orbitConjIdeal M 𝔫 c₀ j) ∣
        8 * (orbitLevelNumber M 𝔫 c₀ * orbitLevelNumber M 𝔫 c₀ * 1) * polDegree (P.t c₀) (M.e c₀) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) _) _
    obtain ⟨m, hm⟩ := hd
    rw [hm, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨u, hu_pr, hu_eq⟩ := hγ.2.2
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hu_eq
  have hγ_pr : (componentRep P c₀)⁻¹ * diagEmb γ * componentRep P c₀ ∈
      principalLevel F (Fin 2) (orbitConjIdeal M 𝔫 c₀ j) := by
    have heq : (componentRep P c₀)⁻¹ * diagEmb γ * componentRep P c₀ = u := by
      rw [← hu_eq]; group
    rw [heq]; exact principalLevel_mono F (Fin 2) hnat_sub_conj hu_pr
  have hconj := (orbitConjIdeal_spec M 𝔫 c₀ j).2 hγ_pr
  have hconj_eq : ((componentRep P c_j)⁻¹ * diagEmb g_j * componentRep P c₀) *
      ((componentRep P c₀)⁻¹ * diagEmb γ * componentRep P c₀) *
      ((componentRep P c_j)⁻¹ * diagEmb g_j * componentRep P c₀)⁻¹ =
      (componentRep P c_j)⁻¹ * diagEmb (g_j * γ * g_j⁻¹) * componentRep P c_j := by
    simp only [map_mul, map_inv, mul_assoc]; group
  change ((componentRep P c_j)⁻¹ * diagEmb g_j * componentRep P c₀) *
      ((componentRep P c₀)⁻¹ * diagEmb γ * componentRep P c₀) *
      ((componentRep P c_j)⁻¹ * diagEmb g_j * componentRep P c₀)⁻¹ ∈ _ at hconj
  rw [hconj_eq] at hconj
  have hγ'_gp : g_j * γ * g_j⁻¹ ∈ GammaPrincipal P (natIdeal F hM_j) c_j :=
    ⟨hγ_pos, _, hconj, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; simp only [map_mul, map_inv]; group⟩
  have hdet' : ((g_j * γ * g_j⁻¹).det : F) = algebraMap (𝓞 F) F v ^ 2 := by
    have : (g_j * γ * g_j⁻¹).det = γ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm g_j.det γ.det, mul_assoc, mul_inv_cancel, mul_one]
    rw [this, hdet_v]
  have hnat_sub_j : (natIdeal F (orbitLevelMul_ne_zero M 𝔫 c₀)).1 ≤ (natIdeal F hM_j).1 := by
    rw [natIdeal, natIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hd_fac : M.r c_j * M.r c_j * polDegree (P.t c_j) (M.e c_j) ∣ orbitLevelNumber M 𝔫 c₀ := by
      dsimp only [orbitLevelNumber]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
    have hd_big : 8 * (M.r c_j * M.r c_j * 1) * polDegree (P.t c_j) (M.e c_j) ∣
        8 * (orbitLevelNumber M 𝔫 c₀ * orbitLevelNumber M 𝔫 c₀ * 1) * polDegree (P.t c₀) (M.e c₀) := by
      rw [show 8 * (M.r c_j * M.r c_j * 1) * polDegree (P.t c_j) (M.e c_j) =
        8 * (M.r c_j * M.r c_j * polDegree (P.t c_j) (M.e c_j)) by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 8
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_fac _) _)) _
    obtain ⟨m, hm⟩ := hd_big
    rw [hm, show ((8 * (M.r c_j * M.r c_j * 1) * polDegree (P.t c_j) (M.e c_j) * m : ℕ) : 𝓞 F) =
      ((8 * (M.r c_j * M.r c_j * 1) * polDegree (P.t c_j) (M.e c_j) : ℕ) : 𝓞 F) * (m : 𝓞 F) from
        Nat.cast_mul _ _]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  exact mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P (M.e c_j) 1 (M.r c_j) c_j hM_j
    hγ'_gp hdet' (hnat_sub_j hv_cong)

def gl2SlashHol (k : ℤ) (g : GL (Fin 2) F) (hg : g ∈ GL2Plus F)
    (φ : HolomorphicHalfSpaceRing F) : HolomorphicHalfSpaceRing F :=
  ⟨slash k g φ.1, φ.2.slash k hg⟩

lemma slash_finset_prod {ι : Type*} (T : Finset ι) (k : ℤ) (γ : GL (Fin 2) F)
    (f : ι → HilbertHalfSpace F → ℂ) (τ : HilbertHalfSpace F) :
    slash (T.card • k) γ (fun t ↦ ∏ j ∈ T, f j t) τ =
      ∏ j ∈ T, slash k γ (f j) τ := by
  induction T using Finset.induction_on with
  | empty => simp [slash_zero_one]
  | @insert a T ha ih =>
    have heq : (fun t ↦ ∏ j ∈ insert a T, f j t) = fun t ↦ f a t * ∏ j ∈ T, f j t :=
      funext fun t ↦ Finset.prod_insert ha
    rw [Finset.card_insert_of_notMem ha, add_smul, one_smul, add_comm (T.card • k) k, heq,
      slash_add_weight]
    simp only [Finset.prod_insert ha, ih]

end OrbitLevelGroup

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
