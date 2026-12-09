module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP06
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP07
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma localConv_finite_cosets {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₂_right : ∀ g, ∀ k ∈ New.localIntGL (Fin 2) v, φ₂ (g * k) = φ₂ g)
    (h₁ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₁ r.out ≠ 0}.Finite)
    (h₂ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₂ r.out ≠ 0}.Finite) :
    {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v |
      localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ r.out ≠ 0}.Finite := by
  classical
  let K_v := New.localIntGL (Fin 2) v
  refine Set.Finite.subset
    (h₁.biUnion fun r₁ _ ↦
      h₂.image fun r₂ ↦ ((r₁.out * r₂.out : GL (Fin 2) (New.LocField v)) :
        GL (Fin 2) (New.LocField v) ⧸ K_v)) ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  have h_ex : ∃ r₁ : GL (Fin 2) (New.LocField v) ⧸ K_v,
      φ₁ r₁.out * φ₂ (r₁.out⁻¹ * r.out) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hr (by simp [localConv, h_all])
  obtain ⟨r₁, hr₁⟩ := h_ex
  have h1 : φ₁ r₁.out ≠ 0 := left_ne_zero_of_mul hr₁
  have h2 : φ₂ (r₁.out⁻¹ * r.out) ≠ 0 := right_ne_zero_of_mul hr₁
  let r₂ : GL (Fin 2) (New.LocField v) ⧸ K_v := (r₁.out⁻¹ * r.out : GL (Fin 2) (New.LocField v))
  have hk : (r₁.out⁻¹ * r.out)⁻¹ * r₂.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq r₂).symm
  have h2' : φ₂ r₂.out ≠ 0 := by
    have heq : r₂.out = (r₁.out⁻¹ * r.out) * ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out) := by group
    rw [heq, hφ₂_right _ _ hk]
    exact h2
  refine Set.mem_iUnion₂.mpr ⟨r₁, h1, r₂, h2', ?_⟩
  have hmem : (r₁.out * r₂.out)⁻¹ * r.out ∈ K_v := by
    have heq : (r₁.out * r₂.out)⁻¹ * r.out = ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out)⁻¹ := by group
    rw [heq]; exact K_v.inv_mem hk
  exact (QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq r)

lemma localConv_biInv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : ∀ u ∈ New.localIntGL (Fin 2) v, ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ₁ (u * g * k) = φ₁ g)
    (hφ₂ : ∀ u ∈ New.localIntGL (Fin 2) v, ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ₂ (u * g * k) = φ₂ g)
    {u k : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (hk : k ∈ New.localIntGL (Fin 2) v) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ (u * g * k) =
      localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ g := by
  let K_v := New.localIntGL (Fin 2) v
  let eL : (GL (Fin 2) (New.LocField v) ⧸ K_v) ≃ (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
    Equiv.ofBijective
      (Quotient.map' (fun x ↦ u * x) fun x y h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        simp [mul_assoc, h])
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientGroup.induction_on with | _ a =>
        induction q₂ using QuotientGroup.induction_on with | _ b =>
        change ((u * a : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) =
          (u * b : GL (Fin 2) (New.LocField v)) at h
        have hab : (u * a)⁻¹ * (u * b) ∈ K_v := QuotientGroup.eq.mp h
        apply QuotientGroup.eq.mpr
        simpa [mul_assoc] using hab,
      fun q ↦ by
        induction q using QuotientGroup.induction_on with | _ b =>
        refine ⟨(u⁻¹ * b : GL (Fin 2) (New.LocField v)), QuotientGroup.eq.mpr ?_⟩
        simp [K_v.one_mem]⟩
  rw [localConv, localConv, ← Equiv.tsum_eq eL]
  refine tsum_congr fun r ↦ ?_
  have hr : eL r = ((u * r.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) := by
    nth_rw 1 [← Quotient.out_eq r]; rfl
  have hk_out : (u * r.out)⁻¹ * (eL r).out ∈ K_v := QuotientGroup.eq.mp (hr ▸ (Quotient.out_eq (eL r)).symm)
  have h_eq : (eL r).out = u * r.out * ((u * r.out)⁻¹ * (eL r).out) := by group
  rw [h_eq, hφ₁ u hu ((u * r.out)⁻¹ * (eL r).out) hk_out r.out]
  congr 1
  have h_arg : (u * r.out * ((u * r.out)⁻¹ * (eL r).out))⁻¹ * (u * g * k) =
      ((u * r.out)⁻¹ * (eL r).out)⁻¹ * (r.out⁻¹ * g) * k := by group
  rw [h_arg, hφ₂ _ (K_v.inv_mem hk_out) k hk]

lemma localConv_add_right {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ φ₃ : GL (Fin 2) (New.LocField v) → ℂ)
    (h₁ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₁ r.out ≠ 0}.Finite)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) φ₁ (fun x ↦ φ₂ x + φ₃ x) g =
      localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ g +
        localConv v (New.localIntGL (Fin 2) v) φ₁ φ₃ g := by
  classical
  have hs : ∀ f : GL (Fin 2) (New.LocField v) → ℂ,
      Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v ↦
        φ₁ r.out * f (r.out⁻¹ * g)) := fun f ↦
    summable_of_ne_finset_zero (s := h₁.toFinset) fun r hr ↦ by
      simp [show φ₁ r.out = 0 from by_contra fun hne ↦ hr (h₁.mem_toFinset.mpr hne)]
  simp only [localConv, mul_add]
  exact (hs φ₂).tsum_add (hs φ₃)

lemma localConv_sub_left {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ φ₃ : GL (Fin 2) (New.LocField v) → ℂ)
    (h₁ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₁ r.out ≠ 0}.Finite)
    (h₂ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₂ r.out ≠ 0}.Finite)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (fun x ↦ φ₁ x - φ₂ x) φ₃ g =
      localConv v (New.localIntGL (Fin 2) v) φ₁ φ₃ g -
        localConv v (New.localIntGL (Fin 2) v) φ₂ φ₃ g := by
  classical
  have hs₁ : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v ↦
      φ₁ r.out * φ₃ (r.out⁻¹ * g)) :=
    summable_of_ne_finset_zero (s := h₁.toFinset) fun r hr ↦ by
      simp [show φ₁ r.out = 0 from by_contra fun hne ↦ hr (h₁.mem_toFinset.mpr hne)]
  have hs₂ : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v ↦
      φ₂ r.out * φ₃ (r.out⁻¹ * g)) :=
    summable_of_ne_finset_zero (s := h₂.toFinset) fun r hr ↦ by
      simp [show φ₂ r.out = 0 from by_contra fun hne ↦ hr (h₂.mem_toFinset.mpr hne)]
  simp only [localConv, sub_mul]
  exact hs₁.tsum_sub hs₂

lemma localConv_smul_left {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (fun x ↦ c * φ₁ x) φ₂ g =
      c * localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ g := by
  simp only [localConv, mul_assoc, tsum_mul_left]

lemma localConv_smul_right {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) φ₁ (fun x ↦ c * φ₂ x) g =
      c * localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ g := by
  simp only [localConv, mul_left_comm, tsum_mul_left]

lemma localConv_assoc {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ φ₃ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₂ : ∀ u ∈ New.localIntGL (Fin 2) v, ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ₂ (u * g * k) = φ₂ g)
    (hφ₃_left : ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ₃ (k * g) = φ₃ g)
    (h₁ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₁ r.out ≠ 0}.Finite)
    (h₂ : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | φ₂ r.out ≠ 0}.Finite)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂) φ₃ g =
      localConv v (New.localIntGL (Fin 2) v) φ₁ (localConv v (New.localIntGL (Fin 2) v) φ₂ φ₃) g := by
  classical
  let K_v := New.localIntGL (Fin 2) v
  let S₁ := h₁.toFinset
  let S₂ := h₂.toFinset
  let S := S₁.biUnion fun r₁ ↦ S₂.image fun r₂ ↦
    ((r₁.out * r₂.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v)
  have h_conv12 (x : GL (Fin 2) (New.LocField v)) :
      localConv v K_v φ₁ φ₂ x = ∑ r₁ ∈ S₁, φ₁ r₁.out * φ₂ (r₁.out⁻¹ * x) := by
    refine tsum_eq_sum fun r₁ hr₁ ↦ ?_
    simp [show φ₁ r₁.out = 0 from by_contra fun hne ↦ hr₁ (h₁.mem_toFinset.mpr hne)]
  have h_conv23 (x : GL (Fin 2) (New.LocField v)) :
      localConv v K_v φ₂ φ₃ x = ∑ r₂ ∈ S₂, φ₂ r₂.out * φ₃ (r₂.out⁻¹ * x) := by
    refine tsum_eq_sum fun r₂ hr₂ ↦ ?_
    simp [show φ₂ r₂.out = 0 from by_contra fun hne ↦ hr₂ (h₂.mem_toFinset.mpr hne)]
  have h_supp_lhs : ∀ r : GL (Fin 2) (New.LocField v) ⧸ K_v, r ∉ S →
      localConv v K_v φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g) = 0 := by
    intro r hr
    by_contra hne
    have h12 : localConv v K_v φ₁ φ₂ r.out ≠ 0 := left_ne_zero_of_mul hne
    rw [h_conv12] at h12
    obtain ⟨r₁, hr₁, hr₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h12
    have h2' : φ₂ (r₁.out⁻¹ * r.out) ≠ 0 := right_ne_zero_of_mul hr₁_ne
    let r₂ : GL (Fin 2) (New.LocField v) ⧸ K_v := (r₁.out⁻¹ * r.out : GL (Fin 2) (New.LocField v))
    have hk : (r₁.out⁻¹ * r.out)⁻¹ * r₂.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq r₂).symm
    have hr₂ : r₂ ∈ S₂ := h₂.mem_toFinset.mpr <| by
      rw [Set.mem_ofPred_eq]
      have heq : r₂.out = (r₁.out⁻¹ * r.out) * ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out) := by group
      have h2_eq := hφ₂ 1 K_v.one_mem _ hk
      simp only [one_mul] at h2_eq
      rw [heq, h2_eq]
      exact h2'
    apply hr
    refine Finset.mem_biUnion.mpr ⟨r₁, hr₁, Finset.mem_image.mpr ⟨r₂, hr₂, ?_⟩⟩
    have hmem : (r₁.out * r₂.out)⁻¹ * r.out ∈ K_v := by
      have heq : (r₁.out * r₂.out)⁻¹ * r.out = ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out)⁻¹ := by group
      rw [heq]; exact K_v.inv_mem hk
    exact (QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq r)
  change (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_v,
      localConv v K_v φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g)) =
    ∑' r₁ : GL (Fin 2) (New.LocField v) ⧸ K_v, φ₁ r₁.out * localConv v K_v φ₂ φ₃ (r₁.out⁻¹ * g)
  rw [tsum_eq_sum h_supp_lhs]
  rw [tsum_eq_sum (s := S₁) fun r₁ hr₁ ↦ by
    simp [show φ₁ r₁.out = 0 from by_contra fun hne ↦ hr₁ (h₁.mem_toFinset.mpr hne)]]
  simp_rw [h_conv12, h_conv23, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
  let f_mul : (GL (Fin 2) (New.LocField v) ⧸ K_v) ≃ (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
    Equiv.ofBijective
      (Quotient.map' (fun x ↦ r₁.out * x) fun x y h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢; simp [mul_assoc, h])
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientGroup.induction_on with | _ a =>
        induction q₂ using QuotientGroup.induction_on with | _ b =>
        change ((r₁.out * a : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) =
          (r₁.out * b : GL (Fin 2) (New.LocField v)) at h
        apply QuotientGroup.eq.mpr
        simpa [mul_assoc] using QuotientGroup.eq.mp h,
      fun q ↦ by
        induction q using QuotientGroup.induction_on with | _ b =>
        exact ⟨(r₁.out⁻¹ * b : GL (Fin 2) (New.LocField v)),
          QuotientGroup.eq.mpr (by simp [K_v.one_mem])⟩⟩
  have h_bij : ∀ r₂ ∈ S₂, f_mul r₂ ∈ S := fun r₂ hr₂ ↦ by
    have hf : f_mul r₂ =
        ((r₁.out * r₂.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) := by
      nth_rw 1 [← Quotient.out_eq r₂]; rfl
    rw [hf]
    exact Finset.mem_biUnion.mpr ⟨r₁, hr₁, Finset.mem_image.mpr ⟨r₂, hr₂, rfl⟩⟩
  have h_extra : ∀ r ∈ S, r ∉ Finset.image f_mul S₂ →
      φ₁ r₁.out * φ₂ (r₁.out⁻¹ * r.out) * φ₃ (r.out⁻¹ * g) = 0 := by
    intro r _ hr_nmem
    have h20 : φ₂ (r₁.out⁻¹ * r.out) = 0 := by
      by_contra hne
      let r₂ : GL (Fin 2) (New.LocField v) ⧸ K_v := (r₁.out⁻¹ * r.out : GL (Fin 2) (New.LocField v))
      have hk : (r₁.out⁻¹ * r.out)⁻¹ * r₂.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq r₂).symm
      have hr₂ : r₂ ∈ S₂ := h₂.mem_toFinset.mpr <| by
        rw [Set.mem_ofPred_eq]
        have heq : r₂.out = (r₁.out⁻¹ * r.out) * ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out) := by group
        have h2_eq := hφ₂ 1 K_v.one_mem _ hk
        simp only [one_mul] at h2_eq
        rw [heq, h2_eq]
        exact hne
      apply hr_nmem
      refine Finset.mem_image.mpr ⟨r₂, hr₂, ?_⟩
      have hf2 : f_mul r₂ =
          ((r₁.out * r₂.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) := by
        nth_rw 1 [← Quotient.out_eq r₂]; rfl
      rw [hf2]
      have hmem : (r₁.out * r₂.out)⁻¹ * r.out ∈ K_v := by
        have heq2 : (r₁.out * r₂.out)⁻¹ * r.out = ((r₁.out⁻¹ * r.out)⁻¹ * r₂.out)⁻¹ := by group
        rw [heq2]; exact K_v.inv_mem hk
      exact (QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq r)
    rw [h20, mul_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr h_bij) h_extra,
    Finset.sum_image (fun a _ b _ hab ↦ f_mul.injective hab)]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hf : f_mul r₂ =
      ((r₁.out * r₂.out : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) := by
    nth_rw 1 [← Quotient.out_eq r₂]; rfl
  have hk : (r₁.out * r₂.out)⁻¹ * (f_mul r₂).out ∈ K_v :=
    QuotientGroup.eq.mp (hf ▸ (Quotient.out_eq (f_mul r₂)).symm)
  have heq : (f_mul r₂).out = (r₁.out * r₂.out) * ((r₁.out * r₂.out)⁻¹ * (f_mul r₂).out) := by group
  rw [heq]
  have h2_arg : r₁.out⁻¹ * (r₁.out * r₂.out * ((r₁.out * r₂.out)⁻¹ * (f_mul r₂).out)) =
      1 * r₂.out * ((r₁.out * r₂.out)⁻¹ * (f_mul r₂).out) := by group
  have h3_arg : (r₁.out * r₂.out * ((r₁.out * r₂.out)⁻¹ * (f_mul r₂).out))⁻¹ * g =
      ((r₁.out * r₂.out)⁻¹ * (f_mul r₂).out)⁻¹ * (r₂.out⁻¹ * (r₁.out⁻¹ * g)) := by group
  rw [h2_arg, hφ₂ 1 K_v.one_mem _ hk r₂.out, h3_arg, hφ₃_left _ (K_v.inv_mem hk), mul_assoc]

lemma S_fn_finite_cosets {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | S_fn v r.out ≠ 0}.Finite := by
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let K_v := New.localIntGL (Fin 2) v
  refine Set.Finite.subset (Set.finite_singleton (s_v : GL (Fin 2) (New.LocField v) ⧸ K_v)) ?_
  intro r hr
  rw [Set.mem_ofPred_eq, S_fn_eq_mem_left] at hr
  change (if s_v⁻¹ * r.out ∈ K_v then (1 : ℂ) else 0) ≠ 0 at hr
  have hmem : s_v⁻¹ * r.out ∈ K_v := by
    split_ifs at hr with h'; exact h'; exact absurd rfl hr
  exact Set.mem_singleton_iff.mpr ((Quotient.out_eq r).symm.trans (QuotientGroup.eq.mpr hmem).symm)

lemma J_fn_finite_cosets {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) :
    {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | J_fn v m r.out ≠ 0}.Finite := by
  let K_v := New.localIntGL (Fin 2) v
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hterm (j : ℕ) : {r : GL (Fin 2) (New.LocField v) ⧸ K_v |
      I_fn v (2 * (m - j)) (s_v⁻¹ ^ j * r.out) ≠ 0}.Finite := by
    let eShift : (GL (Fin 2) (New.LocField v) ⧸ K_v) ≃ (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
      Equiv.ofBijective
        (Quotient.map' (fun x ↦ s_v ^ j * x) fun x y h ↦ by
          rw [QuotientGroup.leftRel_apply] at h ⊢; simpa [mul_assoc] using h)
        ⟨fun q₁ q₂ h ↦ by
          induction q₁ using QuotientGroup.induction_on with | _ a =>
          induction q₂ using QuotientGroup.induction_on with | _ b =>
          change ((s_v ^ j * a : GL (Fin 2) (New.LocField v)) : GL (Fin 2) (New.LocField v) ⧸ K_v) =
            (s_v ^ j * b : GL (Fin 2) (New.LocField v)) at h
          apply QuotientGroup.eq.mpr
          simpa [mul_assoc] using QuotientGroup.eq.mp h,
        fun q ↦ by
          induction q using QuotientGroup.induction_on with | _ b =>
          refine ⟨(s_v⁻¹ ^ j * b : GL (Fin 2) (New.LocField v)), QuotientGroup.eq.mpr ?_⟩
          have h1 : (s_v ^ j * (s_v⁻¹ ^ j * b))⁻¹ * b = 1 := by group
          rw [h1]; exact K_v.one_mem⟩
    refine Set.Finite.subset
      ((localConv_I_fn_finite_cosets v (2 * (m - j))).image eShift) ?_
    intro r hr
    rw [Set.mem_ofPred_eq] at hr
    let q : GL (Fin 2) (New.LocField v) ⧸ K_v := (s_v⁻¹ ^ j * r.out : GL (Fin 2) (New.LocField v))
    have hk : (s_v⁻¹ ^ j * r.out)⁻¹ * q.out ∈ K_v := QuotientGroup.eq.mp (Quotient.out_eq q).symm
    have hq_eq : q.out = (s_v⁻¹ ^ j * r.out) * ((s_v⁻¹ ^ j * r.out)⁻¹ * q.out) := by group
    refine ⟨q, by rw [Set.mem_ofPred_eq, hq_eq, I_fn_mul_right v (2 * (m - j)) hk]; exact hr, ?_⟩
    have heq : eShift q = ((s_v ^ j * q.out : GL (Fin 2) (New.LocField v)) :
        GL (Fin 2) (New.LocField v) ⧸ K_v) := by nth_rw 1 [← Quotient.out_eq q]; rfl
    rw [heq]
    have hk2 : (s_v ^ j * q.out)⁻¹ * r.out ∈ K_v := by
      have heq2 : (s_v ^ j * q.out)⁻¹ * r.out = ((s_v⁻¹ ^ j * r.out)⁻¹ * q.out)⁻¹ := by group
      rw [heq2]; exact K_v.inv_mem hk
    exact (QuotientGroup.eq.mpr hk2).trans (Quotient.out_eq r)
  refine Set.Finite.subset ((Finset.range (m + 1)).finite_toSet.biUnion fun j _ ↦ hterm j) ?_
  intro r hr
  rw [Set.mem_ofPred_eq, J_fn] at hr
  obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  exact Set.mem_iUnion₂.mpr ⟨j, hj, right_ne_zero_of_mul hj_ne⟩

lemma localInertBaseFn_biInv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {u k : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (hk : k ∈ New.localIntGL (Fin 2) v) (g : GL (Fin 2) (New.LocField v)) :
    localInertBaseFn v (u * g * k) = localInertBaseFn v g := by
  have hT : ∀ a ∈ New.localIntGL (Fin 2) v, ∀ b ∈ New.localIntGL (Fin 2) v, ∀ x,
      localSphericalHeckeT v (a * x * b) = localSphericalHeckeT v x := fun a ha b hb x ↦ by
    rw [(heckeT_coset_cover_and_eq_I_fn v).1, (heckeT_coset_cover_and_eq_I_fn v).1]
    exact I_fn_biInv v 1 ha hb x
  have h1 := localConv_biInv v (localSphericalHeckeT v) (localSphericalHeckeT v) hT hT hu hk g
  have h2 := S_fn_biInv v hu hk g
  change localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) (localSphericalHeckeT v) (u * g * k) -
      2 * (v.q : ℂ) * S_fn v (u * g * k) =
    localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) (localSphericalHeckeT v) g -
      2 * (v.q : ℂ) * S_fn v g
  rw [h1, h2]

lemma localInertBaseFn_finite_cosets {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v | localInertBaseFn v r.out ≠ 0}.Finite := by
  have hT_fin : {r : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v |
      localSphericalHeckeT v r.out ≠ 0}.Finite := by
    simpa [(heckeT_coset_cover_and_eq_I_fn v).1] using localConv_I_fn_finite_cosets v 1
  have hTT_fin := localConv_finite_cosets v (localSphericalHeckeT v) (localSphericalHeckeT v)
    (fun x k hk ↦ by
      rw [(heckeT_coset_cover_and_eq_I_fn v).1, (heckeT_coset_cover_and_eq_I_fn v).1]
      exact I_fn_mul_right v 1 hk x) hT_fin hT_fin
  refine Set.Finite.subset (hTT_fin.union (S_fn_finite_cosets v)) ?_
  intro r hr
  rw [Set.mem_ofPred_eq, localInertBaseFn] at hr
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : localConv v (New.localIntGL (Fin 2) v) (localSphericalHeckeT v)
      (localSphericalHeckeT v) r.out = 0 := by
    by_contra hne; exact hnot.1 hne
  have h2 : S_fn v r.out = 0 := by
    by_contra hne; exact hnot.2 hne
  apply hr
  change _ - 2 * (v.q : ℂ) * S_fn v r.out = 0
  rw [h1, h2, mul_zero, sub_zero]

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
