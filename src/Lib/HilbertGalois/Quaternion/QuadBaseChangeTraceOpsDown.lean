module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsInert
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamProj
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsSub
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsUp
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsIdeal
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Base-field generator test functions `qbcGenTestFnDown` and commutativity

Provides:
* `gl2Conv_smul_left`, `gl2Conv_smul_right`, `isGL2TestFn_smul`.
* `splitHeckeTestFnDown`, `qbcGenBasePlace`, `qbcGenTestFnDown`.
* `split_not_mem_quadRamSet`, `not_split_and_nonSplit`, `qbcGenTestFnDown_eq_single_pureTensor`,
  `isGL2TestFn_qbcGenTestFnDown`, `gl2Conv_ramProjTestFn_comm_qbcGenTestFnDown`,
  `gl2Conv_qbcGenTestFnDown_comm`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section DownTestFns

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gl2Conv_smul_left {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (c : ℂ)
    (φ₁ φ₂ : GL (Fin 2) (New.𝔸f F) → ℂ) :
    gl2Conv K (c • φ₁) φ₂ = c • gl2Conv K φ₁ φ₂ := by
  ext g; simp only [gl2Conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gl2Conv_smul_right {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (c : ℂ)
    (φ₁ φ₂ : GL (Fin 2) (New.𝔸f F) → ℂ) :
    gl2Conv K φ₁ (c • φ₂) = c • gl2Conv K φ₁ φ₂ := by
  ext g; simp only [gl2Conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma isGL2TestFn_smul {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (c : ℂ)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn K φ) :
    IsGL2TestFn K (c • φ) :=
  ⟨fun u hu g ↦ by simp only [Pi.smul_apply, smul_eq_mul, hφ.1 u hu g],
   fun u hu g ↦ by simp only [Pi.smul_apply, smul_eq_mul, hφ.2.1 u hu g],
   hφ.2.2.subset fun _ hq ↦ right_ne_zero_of_mul hq⟩

/-- Single split-place Hecke test function `heckeNormFactor k v • pureTensor {v} (localHeckeK1 𝔫 v)`
at level `quadRamBaseSubgroup F d 𝔫`. -/
def splitHeckeTestFnDown (d k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  heckeNormFactor (k : ℤ) (primeIdeal0 v) •
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)

/-- Underlying finite place of `F` for each `QBCGen` generator. -/
def qbcGenBasePlace {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QBCGen F d ℓ 𝔫 → New.FinPlace F
  | .splitTAdd v _ _ _ | .splitTMul v _ _ _
  | .splitUAdd v _ _ _ | .splitUMul v _ _ _ => v
  | .nonSplitT w _ => w.below F

/-- Base-field test function on `GL₂(𝔸_F^f)` matching each `QBCGen` generator at level
`quadRamBaseSubgroup F d 𝔫`. -/
def qbcGenTestFnDown (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    QBCGen F d ℓ 𝔫 → (GL (Fin 2) (New.𝔸f F) → ℂ)
  | .splitTAdd v _ _ _ | .splitUAdd v _ _ _ =>
      (2 : ℂ) • splitHeckeTestFnDown F d k 𝔫 v
  | .splitTMul v _ _ _ | .splitUMul v _ _ _ =>
      gl2Conv (quadRamBaseSubgroup F d 𝔫)
        (splitHeckeTestFnDown F d k 𝔫 v) (splitHeckeTestFnDown F d k 𝔫 v)
  | .nonSplitT w _ =>
      if hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w then
        if w.q = (w.below F).q then
          heckeNormFactor (k : ℤ) (primeIdeal0 (w.below F)) • ramHeckePowTestFn F d 𝔫 w hwσ 1
        else inertBaseTestFn F d k 𝔫 (w.below F)
      else 0

omit [NumberField.IsTotallyReal F] in
lemma split_not_mem_quadRamSet {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v) :
    v ∉ quadRamSet F d :=
  fun hv ↦ hne (eq_of_below_eq_of_ram F h2 hv hb₁ hb₂)

omit [NumberField.IsTotallyReal F] in
lemma not_split_and_nonSplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {v : New.FinPlace F} {w₁ w₂ w : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hw₁₂ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (hb : w.below F = v)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) : False := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₁
  rw [hb₁, h2] at hmul
  have hfin := finite_places_above F h2 v
  have hsub : ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) ⊆ {u | u.below F = v} := by
    rintro u (rfl | rfl) <;> assumption
  have hge2 : 2 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard :=
    Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub hfin
  have hef_pos : 0 < w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hcard2 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 2 := by nlinarith
  have heq_set : ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) = {u | u.below F = v} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne, hcard2]) hfin
  have hw_mem : w ∈ ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) := by rw [heq_set]; exact hb
  rcases hw_mem with rfl | rfl
  · exact hne (hwσ.symm.trans hw₁₂)
  · have := comap_quadExtGalAut_sq F hσ w₁
    rw [hw₁₂, hwσ] at this; exact hne this.symm

omit [NumberField.IsTotallyReal F] in
lemma isGL2TestFn_splitHeckeTestFnDown {d k : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv_nram : v ∉ quadRamSet F d) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (splitHeckeTestFnDown F d k 𝔫 v) := by
  refine isGL2TestFn_smul F _ (isGL2TestFn_pureTensorGL2
    (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) {v} fun u hu ↦ ?_)
  rw [Finset.mem_singleton.mp hu, localQuadRamSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram]
  exact isLocalTestFn_localHeckeK1 𝔫 v

omit [NumberField.IsTotallyReal F] in
lemma qbcGenTestFnDown_eq_single_pureTensor {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid) :
    ∃ (c : ℂ) (fv : GL (Fin 2) (New.LocField (qbcGenBasePlace F g)) → ℂ),
      IsLocalTestFn (localQuadRamSubgroup F d 𝔫 (qbcGenBasePlace F g)) fv ∧
      qbcGenTestFnDown F d ℓ k 𝔫 g =
        c • pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {qbcGenBasePlace F g}
          (singlePlaceFn (qbcGenBasePlace F g) fv) := by
  cases g with
  | splitTAdd v _ w₁ w₂ | splitUAdd v _ w₁ w₂ =>
    have hv_nram := split_not_mem_quadRamSet F h2 hg.1 hg.2.1 hg.2.2.1
    refine ⟨(2 : ℂ) * heckeNormFactor (k : ℤ) (primeIdeal0 v), localHeckeK1 𝔫 v, ?_, ?_⟩
    · dsimp only [qbcGenBasePlace]
      rw [localQuadRamSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram]
      exact isLocalTestFn_localHeckeK1 𝔫 v
    · ext x; simp only [qbcGenTestFnDown, splitHeckeTestFnDown, qbcGenBasePlace, Pi.smul_apply,
        smul_eq_mul, pureTensorGL2, Finset.prod_singleton, singlePlaceFn_self]; split_ifs <;> ring
  | splitTMul v _ w₁ w₂ | splitUMul v _ w₁ w₂ =>
    have hv_nram := split_not_mem_quadRamSet F h2 hg.1 hg.2.1 hg.2.2.1
    have hloc : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by
      simp [localQuadRamSubgroup, hv_nram]
    have hT_loc : IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (localHeckeK1 𝔫 v) := by
      rw [hloc]; exact isLocalTestFn_localHeckeK1 𝔫 v
    refine ⟨heckeNormFactor (k : ℤ) (primeIdeal0 v) * heckeNormFactor (k : ℤ) (primeIdeal0 v),
      localConv v (localQuadRamSubgroup F d 𝔫 v) (localHeckeK1 𝔫 v) (localHeckeK1 𝔫 v),
      isLocalTestFn_localConv hT_loc hT_loc, ?_⟩
    rw [qbcGenTestFnDown, splitHeckeTestFnDown, gl2Conv_smul_left, gl2Conv_smul_right, smul_smul,
      gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) {v}
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hT_loc)
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hT_loc)]
    ext x; simp only [qbcGenBasePlace, Pi.smul_apply, smul_eq_mul, pureTensorGL2,
      Finset.prod_singleton, singlePlaceFn_self]
  | nonSplitT w hw =>
    have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := hg
    have hv_ndvd := not_dvd_below_of_not_dvd_quadExtLevel F hw
    rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, hram, hv_ram⟩ | ⟨_, hqne, _, hv_nram⟩
    · refine ⟨heckeNormFactor (k : ℤ) (primeIdeal0 (w.below F)) * ramNormCoeff (w.below F),
        localRamHeckeTPow F d w hwσ 1, ?_, ?_⟩
      · dsimp only [qbcGenBasePlace]
        rw [localQuadRamSubgroup, ite_eq_left_iff.mpr fun h ↦ absurd hv_ram h]
        exact isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram 1
      · simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hq, ↓reduceIte, ramHeckePowTestFn,
          smul_smul, qbcGenBasePlace]
    · refine ⟨((w.below F).q : ℂ) ^ (k - 2), localInertBaseFn (w.below F), ?_, ?_⟩
      · dsimp only [qbcGenBasePlace]
        rw [localQuadRamSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram,
          localK1_eq_localIntGL_of_not_dvd 𝔫 hv_ndvd]
        exact isLocalTestFn_localInertBaseFn (w.below F)
      · simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hqne, ↓reduceIte, inertBaseTestFn,
          qbcGenBasePlace]

omit [NumberField.IsTotallyReal F] in
lemma isGL2TestFn_qbcGenTestFnDown {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g) := by
  obtain ⟨c, fv, hfv, heq⟩ := qbcGenTestFnDown_eq_single_pureTensor F hd hd8 h2 hσ 𝔫 hsplit_n hg
  rw [heq]
  exact isGL2TestFn_smul F c (isGL2TestFn_pureTensorGL2
    (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) _ fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu, singlePlaceFn_self]; exact hfv)

omit [NumberField.IsTotallyReal F] in
lemma gl2Conv_ramProjTestFn_comm_qbcGenTestFnDown {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g) =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g) (ramProjTestFn F d h2 𝔫) := by
  by_cases hram_v : qbcGenBasePlace F g ∈ quadRamSet F d
  · cases g with
    | splitTAdd v _ w₁ w₂ | splitTMul v _ w₁ w₂ | splitUAdd v _ w₁ w₂ | splitUMul v _ w₁ w₂ =>
      exact absurd hram_v (split_not_mem_quadRamSet F h2 hg.1 hg.2.1 hg.2.2.1)
    | nonSplitT w _ =>
      have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := hg
      rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, hram, _⟩ | ⟨_, _, _, hnram⟩
      · simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hq, ↓reduceIte]
        rw [gl2Conv_smul_right, gl2Conv_smul_left,
          gl2Conv_ramProjTestFn_comm_ramHeckePow F hd hd8 h2 hσ 𝔫 hsplit_n w hwσ hram 1]
      · exact absurd hram_v hnram
  · obtain ⟨c, fv, hfv, heq⟩ := qbcGenTestFnDown_eq_single_pureTensor F hd hd8 h2 hσ 𝔫 hsplit_n hg
    rw [heq, gl2Conv_smul_right, gl2Conv_smul_left, ramProjTestFn]
    have hdisj : Disjoint (quadRamSet_finite F d).toFinset {qbcGenBasePlace F g} :=
      Finset.disjoint_singleton_right.mpr ((quadRamSet_finite F d).mem_toFinset.not.mpr hram_v)
    rw [gl2Conv_pureTensorGL2_disjoint_comm
      (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) hdisj
      (fun u hu ↦ isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp hu))
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu, singlePlaceFn_self]; exact hfv)]

omit [NumberField.IsTotallyReal F] in
lemma gl2Conv_qbcGenTestFnDown_comm {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g₁ g₂ : QBCGen F d ℓ 𝔫} (hg₁ : g₁.IsValid) (hg₂ : g₂.IsValid) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₁) (qbcGenTestFnDown F d ℓ k 𝔫 g₂) =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 g₂) (qbcGenTestFnDown F d ℓ k 𝔫 g₁) := by
  by_cases hne : qbcGenBasePlace F g₁ ≠ qbcGenBasePlace F g₂
  · obtain ⟨c₁, f₁, hf₁, heq₁⟩ := qbcGenTestFnDown_eq_single_pureTensor F hd hd8 h2 hσ 𝔫 hsplit_n hg₁
    obtain ⟨c₂, f₂, hf₂, heq₂⟩ := qbcGenTestFnDown_eq_single_pureTensor F hd hd8 h2 hσ 𝔫 hsplit_n hg₂
    rw [heq₁, heq₂, gl2Conv_smul_left, gl2Conv_smul_right, gl2Conv_smul_left, gl2Conv_smul_right,
      smul_smul, smul_smul, mul_comm c₁ c₂,
      gl2Conv_pureTensorGL2_disjoint_comm (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
        (Finset.disjoint_singleton.mpr hne)
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu, singlePlaceFn_self]; exact hf₁)
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu, singlePlaceFn_self]; exact hf₂)]
  · rw [not_ne_iff] at hne
    have hsplit_comm (v : New.FinPlace F) (hv : v ∉ quadRamSet F d) :
        let T := splitHeckeTestFnDown F d k 𝔫 v
        gl2Conv (quadRamBaseSubgroup F d 𝔫) T (gl2Conv (quadRamBaseSubgroup F d 𝔫) T T) =
          gl2Conv (quadRamBaseSubgroup F d 𝔫) (gl2Conv (quadRamBaseSubgroup F d 𝔫) T T) T := by
      have hT := isGL2TestFn_splitHeckeTestFnDown F (k := k) h2 𝔫 hsplit_n hv
      exact (gl2Conv_assoc F hT hT hT).symm
    cases g₁ with
    | splitTAdd v₁ _ a₁ b₁ | splitTMul v₁ _ a₁ b₁ | splitUAdd v₁ _ a₁ b₁ | splitUMul v₁ _ a₁ b₁ =>
      cases g₂ with
      | splitTAdd v₂ _ c₁ d₁ | splitTMul v₂ _ c₁ d₁ | splitUAdd v₂ _ c₁ d₁ | splitUMul v₂ _ c₁ d₁ =>
        have hv : v₁ = v₂ := hne; subst hv
        have hnram := split_not_mem_quadRamSet F h2 hg₁.1 hg₁.2.1 hg₁.2.2.1
        simp only [qbcGenTestFnDown, gl2Conv_smul_left, gl2Conv_smul_right, hsplit_comm v₁ hnram]
      | nonSplitT w₂ _ =>
        exact absurd (not_split_and_nonSplit F h2 hσ hg₁.1 hg₁.2.1 hg₁.2.2.1 hg₁.2.2.2.1 hne.symm hg₂) id
    | nonSplitT w₁ _ =>
      cases g₂ with
      | splitTAdd v₂ _ c₁ d₁ | splitTMul v₂ _ c₁ d₁ | splitUAdd v₂ _ c₁ d₁ | splitUMul v₂ _ c₁ d₁ =>
        exact absurd (not_split_and_nonSplit F h2 hσ hg₂.1 hg₂.2.1 hg₂.2.2.1 hg₂.2.2.2.1 hne hg₁) id
      | nonSplitT w₂ _ =>
        have heq_w : w₁ = w₂ := by
          rcases ram_or_inert_of_nonSplit F h2 hσ hg₁ with ⟨_, _, hv_ram⟩ | ⟨_, _, _, _⟩
          · exact eq_of_below_eq_of_ram F h2 hv_ram rfl hne.symm
          · have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
            obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F) (L := quadExtField F d) hne
            let pb : PowerBasis F (quadExtField F d) :=
              IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
            have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) =
                quadExtSqrtMem F d := Subtype.ext rfl
            have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
              rw [← map_pow, show (quadExtSqrtMem F d) ^ 2 = algebraMap F (quadExtField F d) (d : F) from
                Subtype.ext (by simpa [quadExtSqrtMem] using Rational.realQuadSqrt_sq d), τ.commutes]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · have h1 : τ = AlgEquiv.refl :=
                AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen] using h))
              rw [h1] at hτ; exact (HeightOneSpectrum.ext (Ideal.comap_id _)).symm.trans hτ
            · have h2' : τ = quadExtGalAut F d :=
                AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen, hσ] using h))
              rw [h2'] at hτ; exact (hg₁ : New.FinPlace.comap _ w₁ = w₁).symm.trans hτ
        subst heq_w; rfl

end DownTestFns

end Lib.HilbertGalois
