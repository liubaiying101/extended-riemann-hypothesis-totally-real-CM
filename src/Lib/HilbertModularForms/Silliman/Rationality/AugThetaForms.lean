module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaKoecherPkg
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteSheetCover
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Augmented Theta Coordinates as Subgroup Forms (`AugThetaForms`)

The exact invariance group available for the augmented theta-null coordinates is
`augThetaLevelGroup = rmThetaCongSubgroup ⊓ GammaPrincipal P (natIdeal F hM) cl`
(determinant a square `v²` with `v ≡ 1`), a proper finite-index subgroup of `GammaPrincipal`
in general. This file provides:

1. `mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq` and
   `exists_unit_of_mem_augThetaLevelGroup`: the determinant characterisation of the group.
2. `conj_mem_augThetaLevelGroup`, `finiteIndex_augThetaLevelGroup_in_one`: it is normalised by,
   and of finite index in, the full lattice stabiliser `GammaPrincipal P 1 cl`.
3. `hasSubpolyGrowth_augThetaLevelGroup`: finite-dimensionality and `o(N^{g+1})` growth of its
   forms (commutators of `GammaPrincipal` have determinant `1`).
4. `mem_classicalSubgroupForms_of_rmThetaCongSubgroup` (Koecher) and the concrete weight
   `2 · 2^g` forms `rmAugNullForm j` without common zero.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli TauCeti TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section LevelGroup

/-- The invariance group of the augmented theta coordinates on the component `cl`:
`rmThetaCongSubgroup (P.t cl) e n r ⊓ GammaPrincipal P (natIdeal F hM) cl`. -/
def augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F) (e : F) (n r : ℕ)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) : Subgroup (GL (Fin 2) F) :=
  rmThetaCongSubgroup (P.t cl) e n r ⊓ GammaPrincipal P (natIdeal F hM) cl

omit [NumberField.IsTotallyReal F] in
/-- An element of `GammaPrincipal P (natIdeal F hM) cl` whose determinant is the square of a unit
`v ≡ 1` lies in `rmThetaCongSubgroup`. -/
theorem mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq (P : PolarizationData F)
    (e : F) (n r : ℕ) (cl : NarrowClassGroup F)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P (natIdeal F hM) cl) {v : (𝓞 F)ˣ}
    (hv_det : (γ.det : F) = algebraMap (𝓞 F) F v ^ 2)
    (hv_cong : (v : 𝓞 F) - 1 ∈ (natIdeal F hM).1) :
    γ ∈ rmThetaCongSubgroup (P.t cl) e n r := by
  let 𝔪 := natIdeal F hM
  obtain ⟨_, _, h00s, h01, h10, _, h11s, _⟩ := (mem_GammaPrincipal_iff P 𝔪 cl).mp hγ
  have hM_eq : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
    dsimp only [𝔪]; rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hper : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal]
  have hper_inv : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹ := by
    rw [hper, mul_inv, inv_inv]
  have hdiag (x : F) (hxs : x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ a₀ : 𝓞 F, x = algebraMap (𝓞 F) F v +
        ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ := by
    have hvF : algebraMap (𝓞 F) F v - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_coeIdeal]; exact ⟨(v : 𝓞 F) - 1, hv_cong, by simp⟩
    have hdiff : x - algebraMap (𝓞 F) F v ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰
          ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
      rw [← hM_eq, show x - algebraMap (𝓞 F) F v = (x - 1) - (algebraMap (𝓞 F) F v - 1) by ring]
      exact ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hxs hvF
    rw [FractionalIdeal.mem_spanSingleton] at hdiff; obtain ⟨a₀, ha₀⟩ := hdiff
    exact ⟨a₀, by rw [Algebra.smul_def] at ha₀; linear_combination -ha₀⟩
  obtain ⟨a₀, ha₀⟩ := hdiag _ h00s; obtain ⟨d₀, hd₀⟩ := hdiag _ h11s
  exact ⟨v, hv_det, ⟨a₀, d₀, ha₀, hd₀⟩,
    by rwa [hper, hM_eq, mul_comm] at h01, by rwa [hper_inv, hM_eq, mul_comm] at h10⟩

omit [NumberField.IsTotallyReal F] in
/-- Elements of `augThetaLevelGroup` have determinant `v²` for a unit `v ≡ 1`. -/
theorem exists_unit_of_mem_augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {γ : GL (Fin 2) F}
    (hγ : γ ∈ augThetaLevelGroup P cl e n r hM) :
    ∃ v : (𝓞 F)ˣ, (γ.det : F) = algebraMap (𝓞 F) F v ^ 2 ∧
      (v : 𝓞 F) - 1 ∈ (natIdeal F hM).1 := by
  obtain ⟨⟨v, hdet, ⟨a₀, d₀, ha₀, -⟩, -, -⟩, hγG⟩ := hγ
  obtain ⟨-, -, h00s, -⟩ := (mem_GammaPrincipal_iff P (natIdeal F hM) cl).mp hγG
  refine ⟨v, hdet, ?_⟩
  have hMa : ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ ∈
      ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : 𝓞 F) * a₀,
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), by rw [map_mul, map_natCast]⟩
  have hv : algebraMap (𝓞 F) F ((v : 𝓞 F) - 1) ∈
      ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hsub := (((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem
      h00s hMa
    have heq : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 -
        ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ =
        algebraMap (𝓞 F) F ((v : 𝓞 F) - 1) := by
      rw [map_sub, map_one]
      linear_combination ha₀
    rwa [heq] at hsub
  rw [FractionalIdeal.mem_coeIdeal] at hv
  obtain ⟨x, hx, hxv⟩ := hv
  rwa [IsFractionRing.injective (𝓞 F) F hxv] at hx

omit [NumberField.IsTotallyReal F] in
/-- The full lattice stabiliser `GammaPrincipal P 1 cl` normalises `augThetaLevelGroup`. -/
theorem conj_mem_augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {g γ : GL (Fin 2) F}
    (hg : g ∈ GammaPrincipal P 1 cl) (hγ : γ ∈ augThetaLevelGroup P cl e n r hM) :
    g * γ * g⁻¹ ∈ augThetaLevelGroup P cl e n r hM := by
  obtain ⟨v, hdet, hv⟩ := exists_unit_of_mem_augThetaLevelGroup P cl e n r hM hγ
  have hconj := conj_mem_gammaPrincipal P (natIdeal F hM) cl hg hγ.2
  have hdet' : ((g * γ * g⁻¹).det : F) = algebraMap (𝓞 F) F v ^ 2 := by
    have : (g * γ * g⁻¹).det = γ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm g.det γ.det, mul_assoc, mul_inv_cancel, mul_one]
    rw [this, hdet]
  exact ⟨mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P e n r cl hM hconj hdet' hv, hconj⟩

omit [NumberField.IsTotallyReal F] in
/-- Commutators of `GammaPrincipal P (natIdeal F hM) cl` lie in `augThetaLevelGroup`. -/
theorem commutator_mem_augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {g h : GL (Fin 2) F}
    (hg : g ∈ GammaPrincipal P (natIdeal F hM) cl) (hh : h ∈ GammaPrincipal P (natIdeal F hM) cl) :
    g * h * g⁻¹ * h⁻¹ ∈ augThetaLevelGroup P cl e n r hM := by
  have hmem : g * h * g⁻¹ * h⁻¹ ∈ GammaPrincipal P (natIdeal F hM) cl :=
    mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)
  have hdet : ((g * h * g⁻¹ * h⁻¹).det : F) = algebraMap (𝓞 F) F ((1 : (𝓞 F)ˣ) : 𝓞 F) ^ 2 := by
    have : (g * h * g⁻¹ * h⁻¹).det = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm g.det h.det, mul_assoc h.det,
        mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [this]; simp
  exact ⟨mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P e n r cl hM hmem hdet (by simp), hmem⟩

instance finiteIndex_augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    ((augThetaLevelGroup P cl e n r hM).subgroupOf
      (GammaPrincipal P (natIdeal F hM) cl)).FiniteIndex := by
  rw [augThetaLevelGroup, Subgroup.inf_subgroupOf_right]
  exact finiteIndex_rmThetaCongSubgroup_in_GammaPrincipal P e n r cl hM

/-- `augThetaLevelGroup` has finite index in the full lattice stabiliser. -/
instance finiteIndex_augThetaLevelGroup_in_one (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    ((augThetaLevelGroup P cl e n r hM).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex := by
  have h1 := (finiteIndex_augThetaLevelGroup P cl e n r hM).index_ne_zero
  have h2 := (finiteIndex_gammaPrincipal_in_one P (natIdeal F hM) cl).index_ne_zero
  refine ⟨?_⟩
  change (augThetaLevelGroup P cl e n r hM).relIndex (GammaPrincipal P 1 cl) ≠ 0
  rw [← Subgroup.relIndex_mul_relIndex (augThetaLevelGroup P cl e n r hM)
    (GammaPrincipal P (natIdeal F hM) cl) (GammaPrincipal P 1 cl) inf_le_right
    (gammaPrincipal_le_one P (natIdeal F hM) cl)]
  exact mul_ne_zero h1 h2

omit [NumberField.IsTotallyReal F] in
theorem augThetaLevelGroup_le_one (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    augThetaLevelGroup P cl e n r hM ≤ GammaPrincipal P 1 cl :=
  inf_le_right.trans (gammaPrincipal_le_one P (natIdeal F hM) cl)

/-- Forms for `augThetaLevelGroup` are finite-dimensional with `o(N^{g+1})` growth. -/
theorem hasSubpolyGrowth_augThetaLevelGroup (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    HasSubpolyGrowth (augThetaLevelGroup P cl e n r hM) :=
  hasSubpolyGrowth_of_commutator_le P (natIdeal F hM) cl
    (Γ₁ := augThetaLevelGroup P cl e n r hM) (Γ := augThetaLevelGroup P cl e n r hM) inf_le_right
    (fun _ hg _ hh ↦ commutator_mem_augThetaLevelGroup P cl e n r hM hg hh) le_rfl

end LevelGroup

section Forms

/-- **Koecher:** for `2 ≤ [F : ℚ]`, a holomorphic `rmThetaCongSubgroup`-invariant function of
weight `k` is a `ClassicalSubgroupForms` element for `augThetaLevelGroup`. -/
theorem mem_classicalSubgroupForms_of_rmThetaCongSubgroup (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {k : ℤ} {e : F} {n r : ℕ}
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ rmThetaCongSubgroup (P.t cl) e n r, slash k γ φ = φ) :
    φ ∈ ClassicalSubgroupForms (augThetaLevelGroup P cl e n r hM) k :=
  mem_classicalSubgroupForms_iff.mpr ⟨fun γ hγ ↦ hinv γ hγ.1, hhol,
    koecher_isBigO_slash_of_rmThetaCongSubgroup hF P cl hM hhol hinv⟩

variable (P : PolarizationData F) (cl : NarrowClassGroup F) {p0 : ℕ} {e : F}
  (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)

/-- The augmented theta-null coordinate `j` as a holomorphic function on `ℍ^F`. -/
def rmAugNullForm (j : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit) :
    HolomorphicHalfSpaceRing F :=
  ⟨fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j, by
    cases j with
    | inl s => exact (rmLevelThetaCoord_zero_isHolomorphic (P.t cl) he hn.pos.ne' s).pow _
    | inr u => exact fun z hz ↦
        (analyticAt_rmAugE0 (P.t cl) he hn hr hz).differentiableAt.differentiableWithinAt⟩

/-- Each augmented theta-null coordinate is a weight-`2 · 2^g` form for `augThetaLevelGroup`. -/
theorem rmAugNullForm_mem (hF : 2 ≤ Module.finrank ℚ F) (hr1 : 1 < r)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0)
    (j : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit) :
    rmAugNullForm P cl he hn hr j ∈ classicalSubgroupSubmodule (augThetaLevelGroup P cl e n r hM)
      (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
  mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM (rmAugNullForm P cl he hn hr j).2
    fun _ hγ ↦ slash_rmAugNullCoords (P.t cl) he hn hr hr1 hγ j

/-- The augmented theta-null coordinates have no common zero on `ℍ^F`. -/
theorem exists_rmAugNullForm_ne_zero (hr1 : 1 < r) (τ : HilbertHalfSpace F) :
    ∃ j, (rmAugNullForm P cl he hn hr j).1 τ ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) he hn hr τ hr1 0
  exact ⟨Sum.inl s, pow_ne_zero _ hs⟩

end Forms

end Lib.HilbertModularForms.Silliman.Rationality
