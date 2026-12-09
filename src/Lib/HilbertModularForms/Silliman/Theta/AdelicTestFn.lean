module

public import Lib.HilbertModularForms.Silliman.Theta.AdelicUnimodularLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition
import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Test Functions `TestFn F n` and Haar Measure `muVec n` on `𝔸ᶠ^n`

Defines the space `TestFn F n` of locally constant compactly supported `ℂ`-valued functions on
`Fin n → 𝔸ᶠ[𝓞 F, F]`, proves the box-indicator spanning theorem `exists_eq_sum_boxIndicator`
(with centers in `Fin n → F`), shows stability under `GL_n(𝔸ᶠ)`, locally constant characters,
and `1_{L_{t,f}}`, and proves `GL_n(Ô)` invariance of the product Haar measure `muVec n`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors Topology

namespace Lib.HilbertModularForms.Silliman.Theta

section TestFunctionSpace

variable (F : Type) [Field F] [NumberField F]

/-- Space of locally constant compactly supported functions on `(Fin n → 𝔸ᶠ[𝓞 F, F])`. -/
def TestFn (n : ℕ) : Submodule ℂ ((Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ) where
  carrier := { Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ }
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c Φ h := ⟨by
    change IsLocallyConstant ((c * ·) ∘ Φ)
    exact IsLocallyConstant.comp h.1 (c * ·), h.2.smul_left⟩

variable {F}

theorem mem_TestFn_iff {n : ℕ} {Φ : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ} :
    Φ ∈ TestFn F n ↔ IsLocallyConstant Φ ∧ HasCompactSupport Φ := Iff.rfl

/-- Box indicator `∏ i, 1_{b i + I Ô}(x i)` centered at `b : Fin n → F`. -/
def boxIndicator {n : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : Fin n → F) :
    (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ ∏ i : Fin n,
    (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator 1 (x i - algebraMap F 𝔸ᶠ[𝓞 F, F] (b i))

private theorem isLocallyConstant_finset_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x ↦ ∏ i ∈ (∅ : Finset ι), f i x) = fun _ ↦ (1 : ℂ) from
      funext fun _ ↦ Finset.prod_empty]
    exact IsLocallyConstant.const 1
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul : (fun x ↦ f a x * ∏ i ∈ s, f i x) = f a * (fun x ↦ ∏ i ∈ s, f i x) := rfl
    simp_rw [Finset.prod_insert ha, hmul]
    exact ha'.mul hs'

theorem isLocallyConstant_finiteAdelicIdeal_indicator (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : 𝔸ᶠ[𝓞 F, F]) :
    IsLocallyConstant (fun x : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (x - y)) :=
  OpenAddSubgroup.isLocallyConstant_indicator_sub
    ⟨(finiteAdelicIdeal I).toAddSubgroup, isOpen_finiteAdelicIdeal I⟩ y

theorem boxIndicator_mem_TestFn {n : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : Fin n → F) :
    boxIndicator I b ∈ TestFn F n := by
  rw [mem_TestFn_iff]
  refine ⟨isLocallyConstant_finset_prod Finset.univ _ fun i _ ↦ ?_, ?_⟩
  · exact (isLocallyConstant_finiteAdelicIdeal_indicator I
      (algebraMap F 𝔸ᶠ[𝓞 F, F] (b i))).comp_continuous (continuous_apply i)
  · let K : Fin n → Set 𝔸ᶠ[𝓞 F, F] := fun i ↦
      { x | x - algebraMap F 𝔸ᶠ[𝓞 F, F] (b i) ∈ finiteAdelicIdeal I }
    have hK_cpt : ∀ i, IsCompact (K i) := fun i ↦ by
      have hpre : K i = (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x + algebraMap F 𝔸ᶠ[𝓞 F, F] (b i)) ''
          (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]) := by
        ext x; simp only [K, Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun h ↦ ⟨x - algebraMap F 𝔸ᶠ[𝓞 F, F] (b i), h, sub_add_cancel _ _⟩,
          fun ⟨w, hw, hwx⟩ ↦ by rw [← hwx, add_sub_cancel_right]; exact hw⟩
      rw [hpre]
      exact (Units.isCompact_finiteAdelicIdeal I).image (continuous_id.add continuous_const)
    have hsupp : Function.support (boxIndicator I b) ⊆ Set.univ.pi K := by
      intro x hx
      rw [Function.mem_support] at hx
      intro i _
      by_contra hni
      apply hx
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [K] at hni
      simp [Set.indicator_of_notMem hni]
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hK_cpt) hsupp

/-- Every function in `TestFn F n` is a finite `ℂ`-linear combination of `boxIndicator I b`
with `b : Fin n → F`. -/
theorem exists_eq_sum_boxIndicator {n : ℕ} {Φ : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΦ : Φ ∈ TestFn F n) :
    ∃ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (s : Finset (Fin n → F)) (c : (Fin n → F) → ℂ),
      ∀ x, Φ x = ∑ b ∈ s, c b * boxIndicator I b x := by
  classical
  rw [mem_TestFn_iff] at hΦ
  have hopen := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hΦ.1 hΦ.2
  have hnhds : (TauCeti.addRightTranslationStabilizer Φ : Set (Fin n → 𝔸ᶠ[𝓞 F, F])) ∈
      nhds (0 : Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    hopen.mem_nhds (zero_mem _)
  rw [nhds_pi] at hnhds
  obtain ⟨Ifin, U, hU, hU_sub⟩ := Filter.mem_pi'.mp hnhds
  let V : Fin n → Set 𝔸ᶠ[𝓞 F, F] := fun i ↦ if hi : i ∈ Ifin then U i else Set.univ
  have hV : ∀ i, V i ∈ nhds (0 : 𝔸ᶠ[𝓞 F, F]) := fun i ↦ by
    dsimp [V]; split_ifs with hi
    · exact hU i
    · exact Filter.univ_mem
  have hinter : (⋂ i : Fin n, V i) ∈ nhds (0 : 𝔸ᶠ[𝓞 F, F]) :=
    Filter.iInter_mem.mpr hV
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero hinter
  let I := toFractionalIdeal t
  let L_sub : AddSubgroup (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    { carrier := Set.univ.pi (fun _ : Fin n ↦ (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]))
      zero_mem' := fun i _ ↦ (finiteAdelicIdeal I).zero_mem
      add_mem' := fun hx hy i hi ↦ (finiteAdelicIdeal I).add_mem (hx i hi) (hy i hi)
      neg_mem' := fun hx i hi ↦ (finiteAdelicIdeal I).neg_mem (hx i hi) }
  let L : OpenAddSubgroup (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    ⟨L_sub, isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_finiteAdelicIdeal I⟩
  have hper : ∀ (x : Fin n → 𝔸ᶠ[𝓞 F, F]), x ∈ Function.support Φ → ∀ u ∈ L, Φ (x + u) = Φ x := by
    intro x _ u hu
    have huH : u ∈ TauCeti.addRightTranslationStabilizer Φ :=
      hU_sub fun i hi ↦ by
        have hmem := Set.mem_iInter.mp (ht (hu i (Set.mem_univ i))) i
        change u i ∈ if h : i ∈ Ifin then U i else Set.univ at hmem
        split_ifs at hmem with hi'
        · exact hmem
        · exact absurd (Finset.mem_coe.mp hi) hi'
    exact TauCeti.mem_addRightTranslationStabilizer.mp huH x
  have hsupp_cpt : IsCompact (ContinuousMap.id (Fin n → 𝔸ᶠ[𝓞 F, F]) '' Function.support Φ) := by
    rw [ContinuousMap.coe_id, Set.image_id]
    exact (LocallyConstant.hasCompactSupport_iff_isCompact_support
      (f := ⟨Φ, hΦ.1⟩)).mp hΦ.2
  obtain ⟨s₀, -, -, hs₀⟩ := L.exists_eq_sum_indicator_sub_mem (f := Φ) hper (ContinuousMap.id _)
    (fun x ↦ by simp [L]) hsupp_cpt
  have hdense : ∀ (y : Fin n → 𝔸ᶠ[𝓞 F, F]) (i : Fin n),
      ∃ bi : F, algebraMap F 𝔸ᶠ[𝓞 F, F] bi - y i ∈ finiteAdelicIdeal I := fun y i ↦
    (denseRange_algebraMap (𝓞 F) F).exists_mem_open
      ((isOpen_finiteAdelicIdeal I).preimage (continuous_sub_right (y i))) ⟨y i, by simp⟩
  choose b_y hb_y using hdense
  have hind : ∀ y (x : Fin n → 𝔸ᶠ[𝓞 F, F]),
      (L : Set (Fin n → 𝔸ᶠ[𝓞 F, F])).indicator (fun _ ↦ Φ y) (x - y) =
        Φ y * boxIndicator I (b_y y) x := fun y x ↦ by
    have hiff : x - y ∈ L ↔ ∀ i : Fin n, x i - algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i) ∈
        finiteAdelicIdeal I := by
      refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
      · have hi := h i (Set.mem_univ i)
        have hsub : x i - algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i) =
            (x i - y i) - (algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i) - y i) := by ring
        rw [hsub]
        exact (finiteAdelicIdeal I).sub_mem hi (hb_y y i)
      · have hadd : x i - y i =
            (x i - algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i)) +
              (algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i) - y i) := by ring
        change x i - y i ∈ finiteAdelicIdeal I
        rw [hadd]
        exact (finiteAdelicIdeal I).add_mem (h i) (hb_y y i)
    by_cases hxL : x - y ∈ L
    · have hxB : ∀ i : Fin n, x i - algebraMap F 𝔸ᶠ[𝓞 F, F] (b_y y i) ∈ finiteAdelicIdeal I :=
        hiff.mp hxL
      rw [Set.indicator_of_mem hxL]
      simp [boxIndicator, Set.indicator_of_mem (hxB _)]
    · rw [Set.indicator_of_notMem hxL]
      obtain ⟨i, hi⟩ := not_forall.mp (mt hiff.mpr hxL)
      symm; refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp [Set.indicator_of_notMem hi]
  refine ⟨I, s₀.image b_y, fun b ↦ ∑ y ∈ s₀.filter (fun y ↦ b_y y = b), Φ y, fun x ↦ ?_⟩
  have hind' : ∀ y, (if x - y ∈ L then Φ y else 0) = Φ y * boxIndicator I (b_y y) x := fun y ↦ by
    have h1 := hind y x
    rwa [Set.indicator_apply] at h1
  rw [hs₀ x]
  simp_rw [hind']
  rw [← Finset.sum_fiberwise_of_maps_to (s := s₀) (t := s₀.image b_y) (g := b_y)
    (f := fun y ↦ Φ y * boxIndicator I (b_y y) x)
    (fun y hy ↦ Finset.mem_image_of_mem b_y hy)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- Continuous linear automorphism of `(Fin n → 𝔸ᶠ)` induced by `M : GL (Fin n) 𝔸ᶠ`. -/
def mulVecHomeomorph {n : ℕ} (M : GL (Fin n) 𝔸ᶠ[𝓞 F, F]) :
    (Fin n → 𝔸ᶠ[𝓞 F, F]) ≃ₜ+ (Fin n → 𝔸ᶠ[𝓞 F, F]) where
  toFun x := M.val.mulVec x
  invFun x := M⁻¹.val.mulVec x
  left_inv x := by
    change M⁻¹.val.mulVec (M.val.mulVec x) = x
    rw [Matrix.mulVec_mulVec, M.inv_mul, Matrix.one_mulVec]
  right_inv x := by
    change M.val.mulVec (M⁻¹.val.mulVec x) = x
    rw [Matrix.mulVec_mulVec, M.mul_inv, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add M.val x y
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem TestFn_precomp_GL {n : ℕ} (M : GL (Fin n) 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F n) :
    (fun x ↦ Φ (M.val.mulVec x)) ∈ TestFn F n := by
  rw [mem_TestFn_iff] at hΦ ⊢
  exact ⟨hΦ.1.comp_continuous (mulVecHomeomorph M).continuous,
    hΦ.2.comp_homeomorph (mulVecHomeomorph M).toHomeomorph⟩

theorem isLocallyConstant_finiteAdeleAddChar :
    IsLocallyConstant (fun x : 𝔸ᶠ[𝓞 F, F] ↦ (finiteAdeleAddChar F x : ℂ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Filter.eventually_of_mem
    ((isOpen_integralAdeles (𝓞 F) F).preimage (continuous_sub_right x) |>.mem_nhds
      (by simp : x - x ∈ integralAdeles (𝓞 F) F))
    fun y hy ↦ ?_
  have hdiff : y = x + (y - x) := by ring
  rw [hdiff, AddChar.map_add_eq_mul, Circle.coe_mul,
    finiteAdeleAddChar_apply_of_mem_integralAdeles hy, Circle.coe_one, mul_one]

theorem TestFn_mul_addChar_quad (β : F) {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    (fun x ↦ (finiteAdeleAddChar F (algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_E8 x) : ℂ) * Φ x) ∈
      TestFn F 8 := by
  rw [mem_TestFn_iff] at hΦ ⊢
  have hQ_cont : Continuous (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦
      algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_E8 x) := by
    unfold Q_E8; fun_prop
  have hχ : IsLocallyConstant (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_E8 x) : ℂ)) :=
    isLocallyConstant_finiteAdeleAddChar.comp_continuous hQ_cont
  exact ⟨hχ.mul hΦ.1, hΦ.2.mul_left⟩

theorem L_adelic_indicator_mem_TestFn (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator (1 : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) ∈
      TestFn F 8 := by
  let S₀ : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F]) := Set.univ.pi fun i : Fin 8 ↦
    if i.1 < 4 then (finiteAdelicIdeal (splitA t) : Set 𝔸ᶠ[𝓞 F, F])
    else (finiteAdelicIdeal (splitA t * splitB t) : Set 𝔸ᶠ[𝓞 F, F])
  have hS₀_open : IsOpen S₀ := isOpen_set_pi Set.finite_univ fun i _ ↦ by
    split_ifs <;> exact isOpen_finiteAdelicIdeal _
  have hS₀_cpt : IsCompact S₀ := isCompact_univ_pi fun i ↦ by
    split_ifs <;> exact Units.isCompact_finiteAdelicIdeal _
  have hsymm : ∀ x, (mulVecHomeomorph (U_adelic_GL_A (F := F))).symm x =
      (U_adelic_GL_A (F := F))⁻¹.val.mulVec x := fun _ ↦ rfl
  have hL_pre : (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])) =
      (mulVecHomeomorph (U_adelic_GL_A (F := F))).symm ⁻¹' S₀ := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, hsymm, S₀, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    change (∀ j : Fin 4, _) ∧ (∀ j : Fin 4, _) ↔ ∀ i : Fin 8, _
    refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · rcases lt_or_ge i.1 4 with hi | hi
      · simpa [hi] using h.1 ⟨i.1, hi⟩
      · let k : Fin 4 := ⟨i.1 - 4, by omega⟩
        have hj : i = Fin.natAdd 4 k := Fin.ext (by simp [Fin.natAdd, k]; omega)
        rw [hj]
        simpa [Fin.natAdd, show ¬ (4 + k.1 < 4) by omega] using h.2 k
    · simpa [Fin.castAdd] using h (Fin.castAdd 4 j)
    · simpa [Fin.natAdd, show ¬ (4 + j.1 < 4) by omega] using h (Fin.natAdd 4 j)
  have hL_open : IsOpen (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])) := by
    rw [hL_pre]; exact hS₀_open.preimage (mulVecHomeomorph _).symm.continuous
  have hL_cpt : IsCompact (L_adelic t : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])) := by
    rw [hL_pre]
    exact (mulVecHomeomorph _).symm.toHomeomorph.isCompact_preimage.mpr hS₀_cpt
  rw [mem_TestFn_iff]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hL_cpt Set.support_indicator_subset⟩
  · have hloc := OpenAddSubgroup.isLocallyConstant_indicator_sub
        (M := ℂ) ⟨(L_adelic t).toAddSubgroup, hL_open⟩ 0
    convert hloc using 1
    exact funext fun x ↦ by rw [sub_zero]; rfl

end TestFunctionSpace

section MeasureVec

variable (F : Type) [Field F] [NumberField F]

/-- Product Haar measure `μ_f^n` on `Fin n → 𝔸ᶠ[𝓞 F, F]`. -/
def muVec (n : ℕ) : Measure (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
  Measure.pi fun _ ↦ finiteAdeleHaar F

instance isAddHaarMeasure_muVec (n : ℕ) : (muVec F n).IsAddHaarMeasure := by
  dsimp [muVec]; infer_instance

variable {F}

@[simp]
theorem muVec_integralAdeles_pi (n : ℕ) :
    muVec F n (Set.univ.pi fun _ : Fin n ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])) = 1 := by
  simp [muVec, Measure.pi_pi]

theorem measurePreserving_mulVec_GL_integral {n : ℕ} (M : GL (Fin n) (integralAdeles (𝓞 F) F)) :
    MeasurePreserving
      (fun x : Fin n → 𝔸ᶠ[𝓞 F, F] ↦
        (Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) M).val.mulVec x)
      (muVec F n) (muVec F n) := by
  let MA := Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) M
  let e := mulVecHomeomorph MA
  have hm : Measurable e := e.continuous.measurable
  refine ⟨hm, ?_⟩
  let ν : Measure (Fin n → 𝔸ᶠ[𝓞 F, F]) := Measure.map e (muVec F n)
  have : ν.IsAddLeftInvariant := ⟨fun g ↦ by
    rw [show ν = Measure.map e (muVec F n) from rfl,
      Measure.map_map (measurable_const_add g) hm]
    have hcomp : ((fun x ↦ g + x) ∘ e) = e ∘ (fun y ↦ e.symm g + y) :=
      funext fun y ↦ by simp [map_add]
    rw [hcomp, ← Measure.map_map hm (measurable_const_add (e.symm g)),
      map_add_left_eq_self (muVec F n) (e.symm g)]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply hm hK.measurableSet]
    exact (e.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top⟩
  have : ν.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    rw [Measure.map_apply hm hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero _ (hUne.preimage e.surjective)⟩
  have hHaar : ν.IsAddHaarMeasure := {}
  let O_n : Set (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have hpre : e ⁻¹' O_n = O_n := by
    ext x
    simp only [Set.mem_preimage, O_n, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx i
      have hx' : x = MA⁻¹.val.mulVec (e x) := by
        change x = MA⁻¹.val.mulVec (MA.val.mulVec x)
        rw [Matrix.mulVec_mulVec, MA.inv_mul, Matrix.one_mulVec]
      rw [hx']
      change (∑ j : Fin n, (MA⁻¹.val i j) * e x j) ∈ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
      refine SetLike.mem_coe.mpr (Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ ?_ (hx j))
      have hinv : MA⁻¹ = Matrix.GeneralLinearGroup.map
          (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) M⁻¹ := (map_inv _ _).symm
      rw [hinv]
      exact (M⁻¹.val i j).2
    · intro hx i
      change (∑ j : Fin n, (MA.val i j) * x j) ∈ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
      exact SetLike.mem_coe.mpr
        (Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ (M.val i j).2 (hx j))
  have hm_eq : ν O_n = muVec F n O_n := by
    rw [show ν = Measure.map e (muVec F n) from rfl,
      Measure.map_apply hm (MeasurableSet.univ_pi fun _ ↦
        (isClosed_integralAdeles (𝓞 F) F).measurableSet), hpre]
  exact isAddLeftInvariant_eq_of_apply_eq ν (muVec F n)
    (by simp [O_n]) (by simp [O_n]) hm_eq

theorem TestFn.integrable {n : ℕ} {Φ : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F n) :
    Integrable Φ (muVec F n) := by
  rw [mem_TestFn_iff] at hΦ
  exact hΦ.1.continuous.integrable_of_hasCompactSupport hΦ.2

end MeasureVec

end Lib.HilbertModularForms.Silliman.Theta
