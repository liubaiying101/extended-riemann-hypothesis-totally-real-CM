module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLoc
import Mathlib.Tactic.Lemma

/-!
# Pure-tensor normal form for `ramProjTestFn ⋆ qbcWordTestFnDown`

Proves `gl2Conv_ramProj_qbcWordTestFnDown_eq_pureTensor`: expresses
`gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)`
as `((2 ^ qbcWordAddCount) * qbcWordScalar) • pureTensorGL2 (qbcDownPlaces) (qbcDownLocFactor m)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section DownPureTensor

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma localConv_qbcDownLocFactor {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (m₁ m₂ : New.FinPlace F → ℕ) (v : New.FinPlace F) :
    localConv v (localQuadRamSubgroup F d 𝔫 v)
        (qbcDownLocFactor F h2 𝔫 m₁ v) (qbcDownLocFactor F h2 𝔫 m₂ v) =
      qbcDownLocFactor F h2 𝔫 (fun u ↦ m₁ u + m₂ u) v := by
  dsimp only [qbcDownLocFactor]
  split_ifs with hv hinert
  · obtain ⟨w, rfl, hram, hwσ, -⟩ := ramPlaceAbove F h2 hv
    have hloc : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
      simp [localQuadRamSubgroup, hv]
    rw [hloc, localRamHeckeTPowAt_eq F h2 hwσ hram, localRamHeckeTPowAt_eq F h2 hwσ hram,
      localRamHeckeTPowAt_eq F h2 hwσ hram]
    ext g
    have hsm : localConv (w.below F) (localRamBaseSubgroup (w.below F))
          (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ (m₁ (w.below F)))
          (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ (m₂ (w.below F))) g =
        (ramNormCoeff (w.below F) * ramNormCoeff (w.below F)) *
          localConv (w.below F) (localRamBaseSubgroup (w.below F))
            (localRamHeckeTPow F d w hwσ (m₁ (w.below F)))
            (localRamHeckeTPow F d w hwσ (m₂ (w.below F))) g := by
      simp only [localConv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
    rw [hsm, mul_assoc]
    exact congrArg (ramNormCoeff (w.below F) * ·)
      (congrFun (localConvNorm_localRamHeckeTPow_add hd hd8 hσ w hwσ hram
        (m₁ (w.below F)) (m₂ (w.below F))) g)
  · obtain ⟨w, hwb, hq⟩ := hinert
    have hloc : localQuadRamSubgroup F d 𝔫 v = New.localIntGL (Fin 2) v := by
      simp [localQuadRamSubgroup, hv,
        localK1_eq_localIntGL_of_not_dvd 𝔫 (not_dvd_of_inert F h2 hsplit_n hwb hq)]
    rw [hloc, localConvPow_add (isLocalTestFn_localInertBaseFn v)]
  · have hloc : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hv]
    rw [hloc, localConvPow_add (isLocalTestFn_localHeckeK1 𝔫 v)]

private lemma qbcGenTestFnDown_eq_pureTensor_in {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid) {S : Finset (New.FinPlace F)}
    (hS : qbcGenBasePlace F g ∈ S) :
    let fv : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) → ℂ := fun v ↦
      if v = qbcGenBasePlace F g then qbcDownLocFactor F h2 𝔫 (qbcGenExpDown F g) v
      else fun x ↦ if x ∈ localQuadRamSubgroup F d 𝔫 v then 1 else 0
    (∀ v ∈ S, IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (fv v)) ∧
    qbcGenTestFnDown F d ℓ k 𝔫 g =
      (((2 : ℂ) ^ qbcGenAddCount F g) * qbcGenScalar F k 𝔫 g) •
        pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S fv := by
  intro fv
  refine ⟨fun v _ ↦ by
    dsimp only [fv]; split_ifs
    · exact isLocalTestFn_qbcDownLocFactor F hd hd8 h2 hσ 𝔫 hsplit_n _ v
    · exact isLocalTestFn_localUnit v _, ?_⟩
  rw [pureTensorGL2_mono (localQuadRamSubgroup F d 𝔫) (Finset.singleton_subset_iff.mpr hS) fv
      fun v _ hv x ↦ by simp [fv, Finset.mem_singleton.not.mp hv],
    show pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {qbcGenBasePlace F g} fv =
      pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {qbcGenBasePlace F g}
        (singlePlaceFn (qbcGenBasePlace F g)
          (qbcDownLocFactor F h2 𝔫 (qbcGenExpDown F g) (qbcGenBasePlace F g))) from by
      ext x; simp only [pureTensorGL2, Finset.prod_singleton, fv, ↓reduceIte, singlePlaceFn_self]]
  have hsplitAdd (v : New.FinPlace F) {w₁ w₂ : New.FinPlace (quadExtField F d)}
      (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v) :
      (2 : ℂ) • splitHeckeTestFnDown F d k 𝔫 v =
        (((2 : ℂ) ^ 1) * heckeNormFactor (k : ℤ) (primeIdeal0 v)) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
            (singlePlaceFn v (qbcDownLocFactor F h2 𝔫 (fun u ↦ if u = v then 1 else 0) v)) := by
    have hnram := split_not_mem_quadRamSet F h2 hne hb₁ hb₂
    have hni : ¬ ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2 :=
      fun ⟨w, hwb, hqw⟩ ↦ not_inert_of_split F h2 hne hb₁ hb₂ hwb hqw
    have hloc : qbcDownLocFactor F h2 𝔫 (fun u ↦ if u = v then 1 else 0) v = localHeckeK1 𝔫 v := by
      simp only [qbcDownLocFactor, hnram, ↓reduceDIte, hni, ↓reduceIte]
      exact localConvPow_one (isLocalTestFn_localHeckeK1 𝔫 v)
    simp only [splitHeckeTestFnDown, pow_one, hloc, smul_smul]
    congr 1; ext x; simp only [pureTensorGL2, Finset.prod_singleton, singlePlaceFn_self]
  have hsplitMul (v : New.FinPlace F) {w₁ w₂ : New.FinPlace (quadExtField F d)}
      (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v) :
      gl2Conv (quadRamBaseSubgroup F d 𝔫)
          (splitHeckeTestFnDown F d k 𝔫 v) (splitHeckeTestFnDown F d k 𝔫 v) =
        (((2 : ℂ) ^ 0) * (heckeNormFactor (k : ℤ) (primeIdeal0 v) *
            heckeNormFactor (k : ℤ) (primeIdeal0 v))) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
            (singlePlaceFn v (qbcDownLocFactor F h2 𝔫 (fun u ↦ if u = v then 2 else 0) v)) := by
    have hnram := split_not_mem_quadRamSet F h2 hne hb₁ hb₂
    have hni : ¬ ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2 :=
      fun ⟨w, hwb, hqw⟩ ↦ not_inert_of_split F h2 hne hb₁ hb₂ hwb hqw
    have hK : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hnram]
    have hT : IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (localHeckeK1 𝔫 v) := by
      rw [hK]; exact isLocalTestFn_localHeckeK1 𝔫 v
    have hloc : qbcDownLocFactor F h2 𝔫 (fun u ↦ if u = v then 2 else 0) v =
        localConv v (localQuadRamSubgroup F d 𝔫 v) (localHeckeK1 𝔫 v) (localHeckeK1 𝔫 v) := by
      simp only [qbcDownLocFactor, hnram, ↓reduceDIte, hni, ↓reduceIte, hK]
      rw [localConvPow, localConvPow_one (isLocalTestFn_localHeckeK1 𝔫 v)]
    simp only [splitHeckeTestFnDown, gl2Conv_smul_left, gl2Conv_smul_right, smul_smul,
      gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) {v}
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hT)
        (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hT),
      pow_zero, one_mul, hloc]
    congr 1; ext x; simp only [pureTensorGL2, Finset.prod_singleton, singlePlaceFn_self]
  cases g with
  | splitTAdd v _ w₁ w₂ => exact hsplitAdd v hg.1 hg.2.1 hg.2.2.1
  | splitUAdd v _ w₁ w₂ => exact hsplitAdd v hg.1 hg.2.1 hg.2.2.1
  | splitTMul v _ w₁ w₂ => exact hsplitMul v hg.1 hg.2.1 hg.2.2.1
  | splitUMul v _ w₁ w₂ => exact hsplitMul v hg.1 hg.2.1 hg.2.2.1
  | nonSplitT w hw =>
    have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := hg
    rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, hram, hv_ram⟩ | ⟨hq, hqne, _, hv_nram⟩
    · have hloc : qbcDownLocFactor F h2 𝔫 (qbcGenExpDown F (ℓ := ℓ) (.nonSplitT w hw)) (w.below F) =
          ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ 1 := by
        simp only [qbcDownLocFactor, hv_ram, ↓reduceDIte, qbcGenExpDown, ↓reduceIte,
          localRamHeckeTPowAt_eq F h2 hwσ hram]
      simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hq, ↓reduceIte, ramHeckePowTestFn,
        qbcGenBasePlace, qbcGenAddCount, qbcGenScalar, pow_zero, one_mul, hloc]
      ext x; simp only [Pi.smul_apply, smul_eq_mul, pureTensorGL2, Finset.prod_singleton,
        singlePlaceFn_self]; split_ifs <;> ring
    · have hinert : ∃ u : New.FinPlace (quadExtField F d), u.below F = w.below F ∧ u.q = (w.below F).q ^ 2 :=
        ⟨w, rfl, hq⟩
      have hloc : qbcDownLocFactor F h2 𝔫 (qbcGenExpDown F (ℓ := ℓ) (.nonSplitT w hw)) (w.below F) =
          localInertBaseFn (w.below F) := by
        simp only [qbcDownLocFactor, hv_nram, ↓reduceDIte, hinert, ↓reduceIte, qbcGenExpDown]
        exact localConvPow_one (isLocalTestFn_localInertBaseFn (w.below F))
      simp only [qbcGenTestFnDown, hwσ, ↓reduceDIte, hqne, ↓reduceIte, inertBaseTestFn,
        qbcGenBasePlace, qbcGenAddCount, qbcGenScalar, pow_zero, one_mul, hloc]

theorem gl2Conv_ramProj_qbcWordTestFnDown_eq_pureTensor [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L) =
      (((2 : ℂ) ^ qbcWordAddCount F g₀.1 L) * qbcWordScalar F k 𝔫 g₀.1 L) •
        pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
          (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L)) := by
  let S := qbcDownPlaces F d g₀.1 L
  have hram_eq : ramProjTestFn F d h2 𝔫 =
      pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (qbcDownLocFactor F h2 𝔫 (fun _ ↦ 0)) := by
    rw [ramProjTestFn]
    have h0 : pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (quadRamSet_finite F d).toFinset (ramProjLoc F h2) =
        pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (quadRamSet_finite F d).toFinset
          (qbcDownLocFactor F h2 𝔫 (fun _ ↦ 0)) := by
      ext g; simp only [pureTensorGL2]; split_ifs
      · exact Finset.prod_congr rfl fun v hv ↦ by
          simp [ramProjLoc, qbcDownLocFactor, (quadRamSet_finite F d).mem_toFinset.mp hv]
      · rfl
    rw [h0]
    refine (pureTensorGL2_mono (localQuadRamSubgroup F d 𝔫) Finset.subset_union_left _
      fun v _ hv x ↦ ?_).symm
    have hnram : v ∉ quadRamSet F d := fun hm ↦ hv ((quadRamSet_finite F d).mem_toFinset.mpr hm)
    dsimp only [qbcDownLocFactor]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnram]
    by_cases hinert : ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2
    · obtain ⟨w, hwb, hq⟩ := hinert
      have hloc : localQuadRamSubgroup F d 𝔫 v = New.localIntGL (Fin 2) v := by
        simp [localQuadRamSubgroup, hnram,
          localK1_eq_localIntGL_of_not_dvd 𝔫 (not_dvd_of_inert F h2 hsplit_n hwb hq)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨w, hwb, hq⟩ h, localConvPow, ← hloc]
    · have hloc : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hnram]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hinert, localConvPow, ← hloc]
  have hstep : ∀ (m : New.FinPlace F → ℕ) (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid}),
      qbcGenBasePlace F g.1 ∈ S →
      gl2Conv (quadRamBaseSubgroup F d 𝔫)
          (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (qbcDownLocFactor F h2 𝔫 m))
          (qbcGenTestFnDown F d ℓ k 𝔫 g.1) =
        (((2 : ℂ) ^ qbcGenAddCount F g.1) * qbcGenScalar F k 𝔫 g.1) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S
            (qbcDownLocFactor F h2 𝔫 fun u ↦ m u + qbcGenExpDown F g.1 u) := by
    intro m g hgS
    obtain ⟨hfv, heq⟩ := qbcGenTestFnDown_eq_pureTensor_in F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2 hgS
    rw [heq, gl2Conv_smul_right, gl2Conv_pureTensorGL2
      (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) S
      (fun v _ ↦ isLocalTestFn_qbcDownLocFactor F hd hd8 h2 hσ 𝔫 hsplit_n m v) hfv]
    congr 1; ext x; simp only [pureTensorGL2]; split_ifs
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v = qbcGenBasePlace F g.1
      · subst hv; simp only [↓reduceIte]
        exact congrFun (localConv_qbcDownLocFactor F hd hd8 h2 hσ 𝔫 hsplit_n m (qbcGenExpDown F g.1)
          (qbcGenBasePlace F g.1)) _
      · simp only [hv, ↓reduceIte]
        have hexp : qbcGenExpDown F g.1 v = 0 := by
          cases hg_eq : g.1 with
          | splitTAdd u _ _ _ | splitTMul u _ _ _ | splitUAdd u _ _ _ | splitUMul u _ _ _ =>
            have hne : v ≠ u := by rw [hg_eq] at hv; exact hv
            simp [qbcGenExpDown, hne]
          | nonSplitT w _ =>
            have hne : v ≠ w.below F := by rw [hg_eq] at hv; exact hv
            simp [qbcGenExpDown, hne]
        have hloc_eq : qbcDownLocFactor F h2 𝔫 (fun u ↦ m u + qbcGenExpDown F g.1 u) v =
            qbcDownLocFactor F h2 𝔫 m v := by
          simp only [qbcDownLocFactor, show m v + qbcGenExpDown F g.1 v = m v by simp [hexp]]
        rw [congrFun (localConv_unit_right
          (isLocalTestFn_qbcDownLocFactor F hd hd8 h2 hσ 𝔫 hsplit_n m v)) _, hloc_eq]
    · rfl
  have hlist : ∀ (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      (a : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (m : New.FinPlace F → ℕ),
      qbcGenBasePlace F a.1 ∈ S → (∀ g ∈ M, qbcGenBasePlace F g.1 ∈ S) →
      gl2Conv (quadRamBaseSubgroup F d 𝔫)
          (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (qbcDownLocFactor F h2 𝔫 m))
          (gl2ConvNonempty (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 a.1)
            (M.map fun g ↦ qbcGenTestFnDown F d ℓ k 𝔫 g.1)) =
        (((2 : ℂ) ^ (qbcGenAddCount F a.1 + (M.map fun g ↦ qbcGenAddCount F g.1).sum)) *
            (qbcGenScalar F k 𝔫 a.1 * (M.map fun g ↦ qbcGenScalar F k 𝔫 g.1).prod)) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S
            (qbcDownLocFactor F h2 𝔫 fun u ↦
              m u + (qbcGenExpDown F a.1 u + (M.map fun g ↦ qbcGenExpDown F g.1 u).sum)) := by
    intro M
    induction M with
    | nil => intro a m haS _; simpa [gl2ConvNonempty] using hstep m a haS
    | cons b rest ih =>
      intro a m haS hbr
      have hbS : qbcGenBasePlace F b.1 ∈ S := hbr b List.mem_cons_self
      have hrestS : ∀ g ∈ rest, qbcGenBasePlace F g.1 ∈ S := fun g hg ↦
        hbr g (List.mem_cons_of_mem b hg)
      have hm_test : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫)
          (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (qbcDownLocFactor F h2 𝔫 m)) :=
        isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) S
          fun v _ ↦ isLocalTestFn_qbcDownLocFactor F hd hd8 h2 hσ 𝔫 hsplit_n m v
      have htail_test : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫)
          (gl2ConvNonempty (quadRamBaseSubgroup F d 𝔫) (qbcGenTestFnDown F d ℓ k 𝔫 b.1)
            (rest.map fun g ↦ qbcGenTestFnDown F d ℓ k 𝔫 g.1)) :=
        isGL2TestFn_gl2ConvNonempty _
          (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n b.2) fun φ hφ ↦ by
            obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ
            exact isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g.2
      simp only [List.map_cons, gl2ConvNonempty]
      rw [← gl2Conv_assoc F hm_test
          (isGL2TestFn_qbcGenTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n a.2) htail_test,
        hstep m a haS, gl2Conv_smul_left,
        ih b (fun u ↦ m u + qbcGenExpDown F a.1 u) hbS hrestS, smul_smul]
      congr 1
      · simp only [List.sum_cons, List.prod_cons, pow_add]; ring
      · congr 2; ext u; simp only [List.sum_cons]; omega
  rw [hram_eq, qbcWordTestFnDown]
  have hres := hlist L g₀ (fun _ ↦ 0) (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    fun g hg ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨g, hg, rfl⟩)))
  dsimp only [S] at hres
  simp_rw [Nat.zero_add] at hres
  exact hres

end DownPureTensor

end Lib.HilbertGalois
