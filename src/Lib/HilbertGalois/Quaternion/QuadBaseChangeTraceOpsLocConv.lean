module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Mathlib.Tactic.Lemma

/-!
# Local convolution algebra for `IsLocalTestFn`

Proves closure, unit laws, associativity, and power laws for `localConv` and `localConvPow`,
together with `IsLocalTestFn` for `localSphericalUnit`, `localSphericalHeckeT`, and
`localInertBaseFn`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {K : Type} [Field K] [NumberField K]

section LocalConvAlgebra

lemma isLocalTestFn_localUnit (v : New.FinPlace K)
    (U : Subgroup (GL (Fin 2) (New.LocField v))) :
    IsLocalTestFn U (fun g ↦ if g ∈ U then (1 : ℂ) else 0) := by
  refine ⟨fun u hu g ↦ by simp only [U.mul_mem_cancel_left hu],
    fun u hu g ↦ by simp only [U.mul_mem_cancel_right hu],
    (Set.finite_singleton (QuotientGroup.mk (s := U) 1)).subset fun q hq ↦ ?_⟩
  have hmem : q.out ∈ U := Classical.byContradiction fun h ↦ hq (by simp [h])
  rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' q]
  exact QuotientGroup.eq.mpr (by simpa using U.inv_mem hmem)

lemma isLocalTestFn_smul {v : New.FinPlace K} {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (c : ℂ) (hφ : IsLocalTestFn U φ) :
    IsLocalTestFn U (fun g ↦ c * φ g) :=
  ⟨fun u hu g ↦ by simp only [hφ.1 u hu g], fun u hu g ↦ by simp only [hφ.2.1 u hu g],
    hφ.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩

lemma isLocalTestFn_add {v : New.FinPlace K} {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ}
    (h₁ : IsLocalTestFn U φ₁) (h₂ : IsLocalTestFn U φ₂) :
    IsLocalTestFn U (fun g ↦ φ₁ g + φ₂ g) :=
  ⟨fun u hu g ↦ by simp only [h₁.1 u hu g, h₂.1 u hu g],
    fun u hu g ↦ by simp only [h₁.2.1 u hu g, h₂.2.1 u hu g],
    (h₁.2.2.union h₂.2.2).subset fun q hq ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hq (by simp [hnot.1, hnot.2])⟩

lemma isLocalTestFn_sub {v : New.FinPlace K} {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ}
    (h₁ : IsLocalTestFn U φ₁) (h₂ : IsLocalTestFn U φ₂) :
    IsLocalTestFn U (fun g ↦ φ₁ g - φ₂ g) := by
  simpa [sub_eq_add_neg] using isLocalTestFn_add h₁ (isLocalTestFn_smul (-1) h₂)

lemma isLocalTestFn_localConv {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ}
    (h₁ : IsLocalTestFn U φ₁) (h₂ : IsLocalTestFn U φ₂) :
    IsLocalTestFn U (localConv v U φ₁ φ₂) := by
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, ?_⟩
  · simpa using QBCR.localConv_left_equivariant v U (fun _ ↦ 1) (fun _ _ _ _ ↦ by simp)
      (fun _ _ ↦ by simp) φ₁ φ₂ (fun a x ha ↦ by simpa using h₁.1 a ha x)
      (fun x a ha ↦ by simpa using h₁.2.1 a ha x) (fun a x ha ↦ by simpa using h₂.1 a ha x) u g hu
  · refine tsum_congr fun r ↦ ?_
    rw [← mul_assoc, h₂.2.1 u hu]
  · let S₁ := h₁.2.2.toFinset; let S₂ := h₂.2.2.toFinset
    let f : (GL (Fin 2) (New.LocField v) ⧸ U) × (GL (Fin 2) (New.LocField v) ⧸ U) →
        GL (Fin 2) (New.LocField v) ⧸ U := fun p ↦ QuotientGroup.mk (p.1.out * p.2.out)
    refine ((S₁ ×ˢ S₂).image f).finite_toSet.subset fun q hq ↦ ?_
    have hex : ∃ r : GL (Fin 2) (New.LocField v) ⧸ U, φ₁ r.out * φ₂ (r.out⁻¹ * q.out) ≠ 0 := by
      by_contra! h0; exact hq (by simp [localConv, h0])
    obtain ⟨r, hr⟩ := hex
    let r₂ : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk (r.out⁻¹ * q.out)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (r.out⁻¹ * q.out)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r, r₂), Finset.mem_product.mpr
      ⟨h₁.2.2.mem_toFinset.mpr (left_ne_zero_of_mul hr),
       h₂.2.2.mem_toFinset.mpr (by
         change φ₂ r₂.out ≠ 0; dsimp only [r₂]; rw [hk, h₂.2.1 k.1 k.2]
         exact right_ne_zero_of_mul hr)⟩, ?_⟩)
    dsimp only [f]; rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.mpr ?_
    rw [show r₂.out = r.out⁻¹ * q.out * k.1 from hk]
    simp [mul_assoc]

lemma isLocalTestFn_localConvPow {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) (n : ℕ) :
    IsLocalTestFn U (localConvPow v U φ n) := by
  induction n with
  | zero => exact isLocalTestFn_localUnit v U
  | succ n ih => exact isLocalTestFn_localConv hφ ih

lemma localConv_unit_left {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) :
    localConv v U (fun g ↦ if g ∈ U then (1 : ℂ) else 0) φ = φ := by
  ext g
  let q₀ : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk 1
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul U (1 : GL (Fin 2) (New.LocField v))
  rw [localConv, tsum_eq_single q₀ fun q hq ↦ ?_]
  · have hmem : q₀.out ∈ U := by rw [show q₀.out = 1 * k₀.1 from hk₀, one_mul]; exact k₀.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_mul, hφ.1 _ (U.inv_mem hmem)]
  · have hnot : q.out ∉ U := fun h ↦ hq (by
      rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa using U.inv_mem h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

lemma localConv_unit_right {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) :
    localConv v U φ (fun g ↦ if g ∈ U then (1 : ℂ) else 0) = φ := by
  ext g
  let q₀ : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk g
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [localConv, tsum_eq_single q₀ fun q hq ↦ ?_]
  · have hmem : q₀.out⁻¹ * g ∈ U := by
      rw [show q₀.out = g * k₀.1 from hk₀]; simp [mul_assoc]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one,
      show q₀.out = g * k₀.1 from hk₀, hφ.2.1 k₀.1 k₀.2]
  · have hnot : q.out⁻¹ * g ∉ U := fun h ↦ hq (by
      rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]

lemma localConv_assoc {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ₁ φ₂ φ₃ : GL (Fin 2) (New.LocField v) → ℂ}
    (h₁ : IsLocalTestFn U φ₁) (h₂ : IsLocalTestFn U φ₂) (h₃ : IsLocalTestFn U φ₃) :
    localConv v U (localConv v U φ₁ φ₂) φ₃ = localConv v U φ₁ (localConv v U φ₂ φ₃) := by
  ext g
  let S₁ := h₁.2.2.toFinset; let S₂ := h₂.2.2.toFinset
  let f : (GL (Fin 2) (New.LocField v) ⧸ U) × (GL (Fin 2) (New.LocField v) ⧸ U) →
      GL (Fin 2) (New.LocField v) ⧸ U := fun p ↦ QuotientGroup.mk (p.1.out * p.2.out)
  let S_r := (S₁ ×ˢ S₂).image f
  have hzero_out (a : GL (Fin 2) (New.LocField v) ⧸ U) (r : GL (Fin 2) (New.LocField v) ⧸ U)
      (hr : r ∉ S_r) : φ₁ a.out * φ₂ (a.out⁻¹ * r.out) = 0 := by
    by_contra hne
    let b : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk (a.out⁻¹ * r.out)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (a.out⁻¹ * r.out)
    apply hr; refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨h₁.2.2.mem_toFinset.mpr (left_ne_zero_of_mul hne),
       h₂.2.2.mem_toFinset.mpr (by
         change φ₂ b.out ≠ 0; dsimp only [b]; rw [hk, h₂.2.1 k.1 k.2]
         exact right_ne_zero_of_mul hne)⟩, ?_⟩
    dsimp only [f]; rw [← QuotientGroup.out_eq' r]
    refine QuotientGroup.eq.mpr ?_
    rw [show b.out = a.out⁻¹ * r.out * k.1 from hk]; simp [mul_assoc]
  have hlhs : localConv v U (localConv v U φ₁ φ₂) φ₃ g =
      ∑ r ∈ S_r, ∑ a ∈ S₁, φ₁ a.out * φ₂ (a.out⁻¹ * r.out) * φ₃ (r.out⁻¹ * g) := by
    rw [localConv, tsum_eq_sum (s := S_r) fun r hr ↦ by
      have h0 : localConv v U φ₁ φ₂ r.out = 0 := by
        simp [localConv, fun a ↦ hzero_out a r hr]
      simp [h0]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [localConv, tsum_eq_sum (s := S₁) fun a ha ↦ by
      have h0 : φ₁ a.out = 0 := Classical.byContradiction fun hne ↦ ha (h₁.2.2.mem_toFinset.mpr hne)
      simp [h0], Finset.sum_mul]
  rw [hlhs, Finset.sum_comm, localConv, tsum_eq_sum (s := S₁) fun a ha ↦ by
    have h0 : φ₁ a.out = 0 := Classical.byContradiction fun hne ↦ ha (h₁.2.2.mem_toFinset.mpr hne)
    simp [h0]]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [localConv, tsum_eq_sum (s := S₂) fun b hb ↦ by
    have h0 : φ₂ b.out = 0 := Classical.byContradiction fun hne ↦ hb (h₂.2.2.mem_toFinset.mpr hne)
    simp [h0], Finset.mul_sum]
  let mulA : (GL (Fin 2) (New.LocField v) ⧸ U) ≃ (GL (Fin 2) (New.LocField v) ⧸ U) :=
    { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (a.out * x)) fun x y h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
      invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (a.out⁻¹ * x)) fun x y h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
      left_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (a.out⁻¹ * (a.out * x)) = _; simp
      right_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (a.out * (a.out⁻¹ * x)) = _; simp }
  have hmulA_eq (b : GL (Fin 2) (New.LocField v) ⧸ U) : mulA b = f (a, b) := by
    conv_lhs => rw [← QuotientGroup.out_eq' b]
    rfl
  have hsub : S₂.image mulA ⊆ S_r := fun r hr ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, (hmulA_eq b).symm⟩
  rw [← Finset.sum_subset hsub fun r _ hnot ↦ ?_,
    Finset.sum_image fun _ _ _ _ h ↦ mulA.injective h]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (a.out * b.out)
    have hout : (mulA b).out = a.out * b.out * k.1 := by simpa [hmulA_eq, f] using hk
    rw [hout, show a.out⁻¹ * (a.out * b.out * k.1) = b.out * k.1 by group,
      show (a.out * b.out * k.1)⁻¹ * g = k.1⁻¹ * (b.out⁻¹ * (a.out⁻¹ * g)) by group,
      h₂.2.1 k.1 k.2, h₃.1 k.1⁻¹ (U.inv_mem k.2), mul_assoc]
  · have h2' : φ₂ (a.out⁻¹ * r.out) = 0 := by
      by_contra hne
      let b : GL (Fin 2) (New.LocField v) ⧸ U := QuotientGroup.mk (a.out⁻¹ * r.out)
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (a.out⁻¹ * r.out)
      apply hnot
      refine Finset.mem_image.mpr ⟨b, h₂.2.2.mem_toFinset.mpr (by
        change φ₂ b.out ≠ 0; dsimp only [b]; rw [hk, h₂.2.1 k.1 k.2]; exact hne), ?_⟩
      change QuotientGroup.mk (a.out * (a.out⁻¹ * r.out)) = r
      rw [mul_inv_cancel_left, QuotientGroup.out_eq']
    simp [h2']

lemma localConvPow_one {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) :
    localConvPow v U φ 1 = φ :=
  localConv_unit_right hφ

lemma localConvPow_add {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) (m n : ℕ) :
    localConv v U (localConvPow v U φ m) (localConvPow v U φ n) = localConvPow v U φ (m + n) := by
  induction m with
  | zero => rw [zero_add, localConvPow]; exact localConv_unit_left (isLocalTestFn_localConvPow hφ n)
  | succ m ih =>
    rw [Nat.succ_add, localConvPow, localConvPow,
      localConv_assoc hφ (isLocalTestFn_localConvPow hφ m) (isLocalTestFn_localConvPow hφ n), ih]

lemma localConvPow_comm {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) (m n : ℕ) :
    localConv v U (localConvPow v U φ m) (localConvPow v U φ n) =
      localConv v U (localConvPow v U φ n) (localConvPow v U φ m) := by
  rw [localConvPow_add hφ, localConvPow_add hφ, add_comm]

lemma isLocalTestFn_localSphericalUnit (v : New.FinPlace K) :
    IsLocalTestFn (New.localIntGL (Fin 2) v) (localSphericalUnit v) :=
  isLocalTestFn_localUnit v (New.localIntGL (Fin 2) v)

lemma isLocalTestFn_localSphericalHeckeT (v : New.FinPlace K) :
    IsLocalTestFn (New.localIntGL (Fin 2) v) (localSphericalHeckeT v) := by
  obtain ⟨hbi, S, hSc, hSs⟩ := QBCR.localSphericalHeckeT_biinv_support v
  refine ⟨fun u hu g ↦ by simpa using hbi g u 1 hu (New.localIntGL (Fin 2) v).one_mem,
    fun u hu g ↦ by simpa using hbi g 1 u (New.localIntGL (Fin 2) v).one_mem hu,
    (QBCR.finite_coset_of_isCompact_isOpen (New.localIntGL (Fin 2) v)
      (New.isOpen_localIntGL v) hSc).subset fun q hq ↦
        ⟨1, (New.localIntGL (Fin 2) v).one_mem, by simpa using hSs q.out hq⟩⟩

lemma isLocalTestFn_localInertBaseFn (v : New.FinPlace K) :
    IsLocalTestFn (New.localIntGL (Fin 2) v) (localInertBaseFn v) := by
  let U := New.localIntGL (Fin 2) v
  let s_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hs : IsLocalTestFn U (fun g ↦ if g ∈ DoubleCoset.doubleCoset s_v (U : Set _) U then 1 else 0) := by
    have hL (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ U) (g : GL (Fin 2) (New.LocField v)) :
        u * g ∈ DoubleCoset.doubleCoset s_v (U : Set _) U ↔
          g ∈ DoubleCoset.doubleCoset s_v (U : Set _) U :=
      ⟨fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
        DoubleCoset.mem_doubleCoset.mpr ⟨u⁻¹ * a, U.mul_mem (U.inv_mem hu) ha, b, hb, by
          rw [← inv_mul_cancel_left u g, he]; group⟩,
       fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
        DoubleCoset.mem_doubleCoset.mpr ⟨u * a, U.mul_mem hu ha, b, hb, by rw [he]; group⟩⟩
    have hR (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ U) (g : GL (Fin 2) (New.LocField v)) :
        g * u ∈ DoubleCoset.doubleCoset s_v (U : Set _) U ↔
          g ∈ DoubleCoset.doubleCoset s_v (U : Set _) U :=
      ⟨fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
        DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u⁻¹, U.mul_mem hb (U.inv_mem hu), by
          rw [← mul_inv_cancel_right g u, he]; group⟩,
       fun h ↦ let ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp h
        DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * u, U.mul_mem hb hu, by rw [he]; group⟩⟩
    refine ⟨fun u hu g ↦ by simp only [hL u hu g], fun u hu g ↦ by simp only [hR u hu g],
      (QBCR.finite_coset_of_isCompact_isOpen U (New.isOpen_localIntGL v)
        (QBCR.doubleCoset_isCompact s_v (New.isCompact_localIntGL v))).subset fun q hq ↦
          ⟨1, U.one_mem, by
            simpa using Classical.byContradiction fun hnot ↦
              hq (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)⟩⟩
  exact isLocalTestFn_sub
    (isLocalTestFn_localConv (isLocalTestFn_localSphericalHeckeT v) (isLocalTestFn_localSphericalHeckeT v))
    (isLocalTestFn_smul (2 * (v.q : ℂ)) hs)

end LocalConvAlgebra

end Lib.HilbertGalois
