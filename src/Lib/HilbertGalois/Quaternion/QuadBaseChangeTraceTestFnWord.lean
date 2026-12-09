module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDown
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamT
import Mathlib.Tactic.Lemma

/-!
# Pure-tensor finite-sum expansion for `qbcWordTestFnUp`

Proves `qbcWordTestFnUp_eq_sum_pureTensor`: expresses `qbcWordTestFnUp` as `qbcWordScalar` times
the sum over `qbcWordUpExps` of `pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces) (qbcUpLocFactor n)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section UpPureTensor

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma gl2Conv_add_left {K : Type} [Field K] [NumberField K]
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))} {φ₁ φ₂ ψ : GL (Fin 2) (New.𝔸f K) → ℂ}
    (h₁ : IsGL2TestFn L φ₁) (h₂ : IsGL2TestFn L φ₂) :
    gl2Conv L (φ₁ + φ₂) ψ = gl2Conv L φ₁ ψ + gl2Conv L φ₂ ψ := by
  ext g; simp only [gl2Conv, Pi.add_apply]
  let S := h₁.2.2.toFinset ∪ h₂.2.2.toFinset
  have h01 {q} (hq : q ∉ S) : φ₁ q.out = 0 :=
    Classical.byContradiction fun h ↦ hq (Finset.mem_union_left _ (h₁.2.2.mem_toFinset.mpr h))
  have h02 {q} (hq : q ∉ S) : φ₂ q.out = 0 :=
    Classical.byContradiction fun h ↦ hq (Finset.mem_union_right _ (h₂.2.2.mem_toFinset.mpr h))
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [h01 hq, h02 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h01 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h02 hq], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma gl2Conv_add_right {K : Type} [Field K] [NumberField K]
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))} {φ ψ₁ ψ₂ : GL (Fin 2) (New.𝔸f K) → ℂ}
    (hφ : IsGL2TestFn L φ) :
    gl2Conv L φ (ψ₁ + ψ₂) = gl2Conv L φ ψ₁ + gl2Conv L φ ψ₂ := by
  ext g; simp only [gl2Conv, Pi.add_apply]
  let S := hφ.2.2.toFinset
  have h0 {q} (hq : q ∉ S) : φ q.out = 0 :=
    Classical.byContradiction fun h ↦ hq (hφ.2.2.mem_toFinset.mpr h)
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [h0 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h0 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h0 hq], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma isGL2TestFn_zero_fn {K : Type} [Field K] [NumberField K]
    (L : Subgroup (GL (Fin 2) (New.𝔸f K))) : IsGL2TestFn L (0 : GL (Fin 2) (New.𝔸f K) → ℂ) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp⟩

private lemma isGL2TestFn_list_sum {K : Type} [Field K] [NumberField K]
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))} (xs : List (GL (Fin 2) (New.𝔸f K) → ℂ))
    (hxs : ∀ φ ∈ xs, IsGL2TestFn L φ) : IsGL2TestFn L xs.sum := by
  induction xs with
  | nil => exact isGL2TestFn_zero_fn L
  | cons a rest ih =>
    simp only [List.sum_cons]
    exact isGL2TestFn_add_pair L (hxs a List.mem_cons_self)
      (ih fun φ hφ ↦ hxs φ (List.mem_cons_of_mem a hφ))

private lemma gl2Conv_list_sum_left {K : Type} [Field K] [NumberField K]
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))} (xs : List (GL (Fin 2) (New.𝔸f K) → ℂ))
    (hxs : ∀ φ ∈ xs, IsGL2TestFn L φ) (ψ : GL (Fin 2) (New.𝔸f K) → ℂ) :
    gl2Conv L xs.sum ψ = (xs.map fun φ ↦ gl2Conv L φ ψ).sum := by
  induction xs with
  | nil => ext g; simp [gl2Conv]
  | cons a rest ih =>
    have hrest : ∀ φ ∈ rest, IsGL2TestFn L φ := fun φ hφ ↦ hxs φ (List.mem_cons_of_mem a hφ)
    simp only [List.sum_cons, List.map_cons]
    rw [gl2Conv_add_left (hxs a List.mem_cons_self) (isGL2TestFn_list_sum rest hrest), ih hrest]

private lemma gl2Conv_list_sum_right {K : Type} [Field K] [NumberField K]
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))} {φ : GL (Fin 2) (New.𝔸f K) → ℂ}
    (hφ : IsGL2TestFn L φ) (ys : List (GL (Fin 2) (New.𝔸f K) → ℂ)) :
    gl2Conv L φ ys.sum = (ys.map fun ψ ↦ gl2Conv L φ ψ).sum := by
  induction ys with
  | nil => ext g; simp [gl2Conv]
  | cons b rest ih =>
    simp only [List.sum_cons, List.map_cons, gl2Conv_add_right hφ, ih]

private lemma qbcGenTestFnUp_eq_sum {d ℓ k : ℕ} (hk2 : 2 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {g : QBCGen F d ℓ 𝔫} (hg : g.IsValid)
    {S₀ : Finset (New.FinPlace (quadExtField F d))} (hS₀ : qbcGenUpPlaces F g ⊆ S₀) :
    qbcGenTestFnUp F d ℓ k 𝔫 g =
      qbcGenScalar F k 𝔫 g •
        ((qbcGenUpExps F g).map fun n ↦
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) S₀ (qbcUpLocFactor F d 𝔫 n)).sum := by
  let 𝔫₀ := quadExtLevel F d 𝔫
  have hsingle (w : New.FinPlace (quadExtField F d)) (hw : w ∈ S₀) :
      pureTensorGL2 (localK1 𝔫₀) {w} (fun u ↦ localHeckeK1 𝔫₀ u) =
        pureTensorGL2 (localK1 𝔫₀) S₀ (qbcUpLocFactor F d 𝔫 fun u ↦ if u = w then 1 else 0) := by
    rw [pureTensorGL2_qbcUpLocFactor_mono F 𝔫 (Finset.singleton_subset_iff.mpr hw)
      fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_singleton.not.mp hu)]
    ext x; simp only [pureTensorGL2, Finset.prod_singleton, qbcUpLocFactor, ↓reduceIte]
    split_ifs
    · exact (congrFun (localConvPow_one (isLocalTestFn_localHeckeK1 𝔫₀ w)) _).symm
    · rfl
  have hadd (v : New.FinPlace F) (w₁ w₂ : New.FinPlace (quadExtField F d))
      (hw₁S : w₁ ∈ S₀) (hw₂S : w₂ ∈ S₀) (hq₁ : w₁.q = v.q) (hq₂ : w₂.q = v.q) :
      heckeTestFn (k : ℤ) 𝔫₀ (primeIdeal0 w₁) + heckeTestFn (k : ℤ) 𝔫₀ (primeIdeal0 w₂) =
        heckeNormFactor (k : ℤ) (primeIdeal0 v) •
          (pureTensorGL2 (localK1 𝔫₀) S₀ (qbcUpLocFactor F d 𝔫 fun w ↦ if w = w₁ then 1 else 0) +
            pureTensorGL2 (localK1 𝔫₀) S₀ (qbcUpLocFactor F d 𝔫 fun w ↦ if w = w₂ then 1 else 0)) := by
    simp only [smul_add,
      heckeTestFn_eq_pureTensorGL2 (k := (k : ℤ)) 𝔫₀ w₁,
      heckeTestFn_eq_pureTensorGL2 (k := (k : ℤ)) 𝔫₀ w₂,
      heckeNormFactor_eq_of_q_eq (k : ℤ) hq₁, heckeNormFactor_eq_of_q_eq (k : ℤ) hq₂,
      hsingle w₁ hw₁S, hsingle w₂ hw₂S]
  have hmul (v : New.FinPlace F) (w₁ w₂ : New.FinPlace (quadExtField F d))
      (hne : w₁ ≠ w₂) (hw₁S : w₁ ∈ S₀) (hw₂S : w₂ ∈ S₀) (hq₁ : w₁.q = v.q) (hq₂ : w₂.q = v.q) :
      gl2Conv (K1 𝔫₀) (heckeTestFn (k : ℤ) 𝔫₀ (primeIdeal0 w₁))
          (heckeTestFn (k : ℤ) 𝔫₀ (primeIdeal0 w₂)) =
        (heckeNormFactor (k : ℤ) (primeIdeal0 v) * heckeNormFactor (k : ℤ) (primeIdeal0 v)) •
          pureTensorGL2 (localK1 𝔫₀) S₀
            (qbcUpLocFactor F d 𝔫 fun w ↦ (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0)) := by
    rw [heckeTestFn_eq_pureTensorGL2 (k := (k : ℤ)) 𝔫₀ w₁,
      heckeTestFn_eq_pureTensorGL2 (k := (k : ℤ)) 𝔫₀ w₂,
      heckeNormFactor_eq_of_q_eq (k : ℤ) hq₁, heckeNormFactor_eq_of_q_eq (k : ℤ) hq₂,
      gl2Conv_smul_left, gl2Conv_smul_right, smul_smul,
      gl2Conv_pureTensorGL2_disjoint (mem_K1_iff_forall_evalAt 𝔫₀) (Finset.disjoint_singleton.mpr hne)
        (fun u _ ↦ isLocalTestFn_localHeckeK1 𝔫₀ u) (fun u _ ↦ isLocalTestFn_localHeckeK1 𝔫₀ u)]
    congr 1
    rw [pureTensorGL2_qbcUpLocFactor_mono F 𝔫 (Finset.union_subset
        (Finset.singleton_subset_iff.mpr hw₁S) (Finset.singleton_subset_iff.mpr hw₂S))
      fun u _ hu ↦ by simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hu; simp [hu.1, hu.2]]
    ext x; simp only [pureTensorGL2]; split_ifs
    · refine Finset.prod_congr rfl fun u hu ↦ ?_
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · obtain rfl := Finset.mem_singleton.mp hu1
        simp only [qbcUpLocFactor, hne, ↓reduceIte, add_zero, ite_self]
        exact (congrFun (localConvPow_one (isLocalTestFn_localHeckeK1 𝔫₀ u)) _).symm
      · obtain rfl := Finset.mem_singleton.mp hu2
        simp only [qbcUpLocFactor, hne.symm, ↓reduceIte, zero_add, ite_self]
        exact (congrFun (localConvPow_one (isLocalTestFn_localHeckeK1 𝔫₀ u)) _).symm
    · rfl
  cases g with
  | splitTAdd v _ w₁ w₂ =>
    simpa only [qbcGenTestFnUp, qbcGenScalar, qbcGenUpExps, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, 𝔫₀] using
      hadd v w₁ w₂ (hS₀ (Finset.mem_insert_self w₁ {w₂}))
        (hS₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))) hg.2.2.2.2.1 hg.2.2.2.2.2
  | splitUAdd v _ w₁ w₂ =>
    simpa only [qbcGenTestFnUp, qbcGenScalar, qbcGenUpExps, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, 𝔫₀] using
      hadd v w₁ w₂ (hS₀ (Finset.mem_insert_self w₁ {w₂}))
        (hS₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))) hg.2.2.2.2.1 hg.2.2.2.2.2
  | splitTMul v _ w₁ w₂ =>
    simpa only [qbcGenTestFnUp, qbcGenScalar, qbcGenUpExps, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, 𝔫₀] using
      hmul v w₁ w₂ hg.1 (hS₀ (Finset.mem_insert_self w₁ {w₂}))
        (hS₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))) hg.2.2.2.2.1 hg.2.2.2.2.2
  | splitUMul v _ w₁ w₂ =>
    simpa only [qbcGenTestFnUp, qbcGenScalar, qbcGenUpExps, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, 𝔫₀] using
      hmul v w₁ w₂ hg.1 (hS₀ (Finset.mem_insert_self w₁ {w₂}))
        (hS₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))) hg.2.2.2.2.1 hg.2.2.2.2.2
  | nonSplitT w hw =>
    have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := hg
    rw [qbcGenTestFnUp, heckeTestFn_eq_pureTensorGL2 (k := (k : ℤ)) 𝔫₀ w,
      hsingle w (hS₀ (Finset.mem_singleton_self w))]
    simp only [qbcGenScalar, hwσ, qbcGenUpExps, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, -⟩ | ⟨hq, hqne, -⟩
    · simp only [hq, ↓reduceIte, heckeNormFactor_eq_of_q_eq (k : ℤ) hq]; rfl
    · simp only [hqne, ↓reduceIte, heckeNormFactor_inert_eq hk2 hq]; rfl

theorem qbcWordTestFnUp_eq_sum_pureTensor {d ℓ k : ℕ} (hk2 : 2 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    qbcWordTestFnUp F d ℓ k 𝔫 g₀ L =
      qbcWordScalar F k 𝔫 g₀.1 L •
        ((qbcWordUpExps F g₀.1 L).map fun n ↦
          pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
            (qbcUpLocFactor F d 𝔫 n)).sum := by
  let 𝔫₀ := quadExtLevel F d 𝔫
  let S₀ := qbcUpPlaces F g₀.1 L
  let pt (n : New.FinPlace (quadExtField F d) → ℕ) :=
    pureTensorGL2 (localK1 𝔫₀) S₀ (qbcUpLocFactor F d 𝔫 n)
  have hpt_test (n : New.FinPlace (quadExtField F d) → ℕ) : IsGL2TestFn (K1 𝔫₀) (pt n) :=
    isGL2TestFn_pureTensorGL2 (mem_K1_iff_forall_evalAt 𝔫₀) S₀
      fun w _ ↦ isLocalTestFn_qbcUpLocFactor F d 𝔫 n w
  have hconv_pt (n₁ n₂ : New.FinPlace (quadExtField F d) → ℕ) :
      gl2Conv (K1 𝔫₀) (pt n₁) (pt n₂) = pt (fun w ↦ n₁ w + n₂ w) := by
    rw [gl2Conv_pureTensorGL2 (mem_K1_iff_forall_evalAt 𝔫₀) S₀
      (fun w _ ↦ isLocalTestFn_qbcUpLocFactor F d 𝔫 n₁ w)
      (fun w _ ↦ isLocalTestFn_qbcUpLocFactor F d 𝔫 n₂ w)]
    ext x; simp only [pt, pureTensorGL2]; split_ifs
    · exact Finset.prod_congr rfl fun w _ ↦
        congrFun (localConvPow_add (isLocalTestFn_localHeckeK1 𝔫₀ w) (n₁ w) (n₂ w)) _
    · rfl
  have hconv_sums (xs ys : List (New.FinPlace (quadExtField F d) → ℕ)) :
      gl2Conv (K1 𝔫₀) (xs.map pt).sum (ys.map pt).sum = ((addExpLists xs ys).map pt).sum := by
    rw [gl2Conv_list_sum_left (xs.map pt) (fun φ hφ ↦ by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hφ; exact hpt_test n)]
    induction xs with
    | nil => simp [addExpLists]
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, addExpLists, List.flatMap_cons, List.map_append,
        List.sum_append] at ih ⊢
      rw [ih, gl2Conv_list_sum_right (hpt_test x) (ys.map pt), List.map_map]
      congr 1; simp only [List.map_map, Function.comp_def, hconv_pt]
  have hadd_zero (xs : List (New.FinPlace (quadExtField F d) → ℕ)) :
      addExpLists xs [fun _ ↦ 0] = xs := by
    induction xs <;> simp [addExpLists, *]
  have hlist : ∀ (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (a : {g : QBCGen F d ℓ 𝔫 // g.IsValid}),
      qbcGenUpPlaces F a.1 ⊆ S₀ → (∀ g ∈ M, qbcGenUpPlaces F g.1 ⊆ S₀) →
      gl2ConvNonempty (K1 𝔫₀) (qbcGenTestFnUp F d ℓ k 𝔫 a.1)
          (M.map fun g ↦ qbcGenTestFnUp F d ℓ k 𝔫 g.1) =
        (qbcGenScalar F k 𝔫 a.1 * (M.map fun g ↦ qbcGenScalar F k 𝔫 g.1).prod) •
          ((addExpLists (qbcGenUpExps F a.1) (qbcListUpExps F M)).map pt).sum := by
    intro M
    induction M with
    | nil =>
      intro a haS _
      simp only [List.map_nil, gl2ConvNonempty, List.prod_nil, mul_one, qbcListUpExps, hadd_zero]
      exact qbcGenTestFnUp_eq_sum F hk2 h2 hσ 𝔫 a.2 haS
    | cons b rest ih =>
      intro a haS hbr
      simp only [List.map_cons, gl2ConvNonempty]
      rw [qbcGenTestFnUp_eq_sum F hk2 h2 hσ 𝔫 a.2 haS,
        ih b (hbr b List.mem_cons_self) fun g hg ↦ hbr g (List.mem_cons_of_mem b hg),
        gl2Conv_smul_left, gl2Conv_smul_right, smul_smul, hconv_sums]
      simp only [List.prod_cons]
      rfl
  have hLS₀ : ∀ g ∈ L, qbcGenUpPlaces F g.1 ⊆ S₀ := by
    have hall : ∀ (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid}),
        g ∈ M → qbcGenUpPlaces F g.1 ⊆ (M.map fun g ↦ qbcGenUpPlaces F g.1).foldr (· ∪ ·) ∅ := by
      intro M g hg
      induction M with
      | nil => cases hg
      | cons c rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact Finset.subset_union_left
        · exact (ih hmem).trans Finset.subset_union_right
    exact fun g hg ↦ (hall L g hg).trans Finset.subset_union_right
  exact hlist L g₀ Finset.subset_union_left hLS₀

end UpPureTensor

end Lib.HilbertGalois
