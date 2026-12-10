module

public import Lib.HilbertGalois.Quaternion.DetTwistConv
public import Lib.HilbertGalois.Quaternion.DetTwistForms
public import Lib.HilbertGalois.Quaternion.GL2SubLevelFiniteDim
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Spectral trace reduction from `quadRamBaseSubgroup` to `quadRamCore`

* `quadRamConjAvg`, `sum_quadRamTestProj`: unnormalized `K₁(𝔪)/K''`-conjugation average and
  its decomposition into `(ψ, ψ)`-bi-isotypic parts.
* `gl2ConvOp_mem_cuspForms_of_isGL2TestFn`, `gl2ConvOp_sum`: convolution preserves `CuspForms k K`
  for any subgroup `K`, and is additive over finite sums of test functions.
* `trace_quadRamBase_eq_trace_quadRamCore`:
  `[K_ram : K''] * Tr_{K_ram}(φ) = Tr_{K''}(φ)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
/-- Unnormalized `K₁(𝔪)`-conjugation average over `K₁(𝔪) / quadRamCore F d 𝔫`. -/
def quadRamConjAvg (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) :
    GL (Fin 2) (New.𝔸f F) → ℂ := fun x ↦
  ∑ᶠ u : QuadRamQuot F d 𝔫, φ (u.out.1 * x * u.out.1⁻¹)

omit [NumberField.IsTotallyReal F] in
theorem quadRamConjAvg_eq_sum {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Fintype (QuadRamQuot F d 𝔫)]
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ) (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamConjAvg F d 𝔫 φ x = ∑ u : QuadRamQuot F d 𝔫, φ (u.out.1 * x * u.out.1⁻¹) :=
  finsum_eq_sum_of_fintype _

omit [NumberField.IsTotallyReal F] in
theorem sum_quadRamTestProj {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (x : GL (Fin 2) (New.𝔸f F)) :
    ∑ ψ : QuadRamChar F d 𝔫, quadRamTestProj F d 𝔫 ψ φ x =
      ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) * quadRamConjAvg F d 𝔫 φ x := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  rw [quadRamConjAvg_eq_sum]
  simp only [quadRamTestProj]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hq12 (q₁ : QuadRamQuot F d 𝔫) :
      ∑ ψ : QuadRamChar F d 𝔫, ∑ q₂ : QuadRamQuot F d 𝔫,
          ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1) =
        (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * φ (q₁.out.1 * x * q₁.out.1⁻¹) := by
    rw [Finset.sum_comm]
    have hq2 (q₂ : QuadRamQuot F d 𝔫) :
        ∑ ψ : QuadRamChar F d 𝔫,
            ψ (Additive.ofMul q₁) * ψ (Additive.ofMul q₂) * φ (q₁.out.1 * x * q₂.out.1) =
          (if q₁ * q₂ = 1 then (Fintype.card (QuadRamQuot F d 𝔫) : ℂ) else 0) *
            φ (q₁.out.1 * x * q₂.out.1) := by
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [← AddChar.map_add_eq_mul, ← ofMul_mul]
      exact sum_quadRamChar_eq_ite F (q₁ * q₂)
    simp_rw [hq2]
    have huniq : ∀ q₂ : QuadRamQuot F d 𝔫, q₁ * q₂ = 1 ↔ q₂ = q₁ := fun q₂ ↦ by
      have hinv : q₁⁻¹ = q₁ :=
        inv_eq_of_mul_eq_one_right (by simpa [sq] using quadRamQuot_sq_eq_one F q₁)
      exact ⟨fun h ↦ by rw [← hinv, eq_inv_of_mul_eq_one_right h],
        fun h ↦ by rw [h]; simpa [sq] using quadRamQuot_sq_eq_one F q₁⟩
    simp only [huniq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Nat.card_eq_fintype_card]
    congr 1
    have hsq : q₁.out.1 ^ 2 ∈ quadRamCore F d 𝔫 := sq_mem_quadRamCore F d 𝔫 q₁.out.2
    rw [show q₁.out.1 * x * q₁.out.1 = (q₁.out.1 * x * q₁.out.1⁻¹) * (q₁.out.1 ^ 2) by
      rw [sq]; group, hφ.2.1 _ hsq]
  simp_rw [hq12, ← Finset.mul_sum]
  have hcard : (Nat.card (QuadRamQuot F d 𝔫) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
theorem isGL2TestFn_sum {K : Subgroup (GL (Fin 2) (New.𝔸f F))} {ι : Type*} (s : Finset ι)
    {φ : ι → GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : ∀ i ∈ s, IsGL2TestFn K (φ i)) :
    IsGL2TestFn K (fun x ↦ ∑ i ∈ s, φ i x) := by
  refine ⟨fun u hu x ↦ Finset.sum_congr rfl fun i hi ↦ (hφ i hi).1 u hu x,
    fun u hu x ↦ Finset.sum_congr rfl fun i hi ↦ (hφ i hi).2.1 u hu x, ?_⟩
  refine (s.finite_toSet.biUnion fun i hi ↦ (hφ i hi).2.2).subset fun q hq ↦ ?_
  by_contra hnone
  apply hq
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_contra hne
  exact hnone (Set.mem_biUnion hi hne)

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
theorem gl2ConvOp_sum {K : Subgroup (GL (Fin 2) (New.𝔸f F))} {ι : Type*} (s : Finset ι)
    {φ : ι → GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : ∀ i ∈ s, IsGL2TestFn K (φ i))
    (f : AdelicFn F) :
    gl2ConvOp K (fun x ↦ ∑ i ∈ s, φ i x) f = ∑ i ∈ s, gl2ConvOp K (φ i) f := by
  classical
  let S : Finset (GL (Fin 2) (New.𝔸f F) ⧸ K) := s.biUnion fun i ↦
    if hi : i ∈ s then (hφ i hi).2.2.toFinset else ∅
  ext z g
  have hS_sum : gl2ConvOp K (fun x ↦ ∑ i ∈ s, φ i x) f z g =
      ∑ q ∈ S, (∑ i ∈ s, φ i q.out) * f z (g * q.out) := by
    rw [gl2ConvOp]
    refine tsum_eq_sum fun q hq ↦ ?_
    have h0 : ∀ i ∈ s, φ i q.out = 0 := fun i hi ↦ by
      by_contra hne
      exact hq (Finset.mem_biUnion.mpr ⟨i, hi, by simp [hi, hne]⟩)
    simp [Finset.sum_eq_zero h0]
  have hS_i (i : ι) (hi : i ∈ s) :
      gl2ConvOp K (φ i) f z g = ∑ q ∈ S, φ i q.out * f z (g * q.out) := by
    rw [gl2ConvOp]
    refine tsum_eq_sum fun q hq ↦ ?_
    have h0 : φ i q.out = 0 := by
      by_contra hne
      exact hq (Finset.mem_biUnion.mpr ⟨i, hi, by simp [hi, hne]⟩)
    simp [h0]
  rw [hS_sum, Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i hi ↦ hS_i i hi, Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_mul _ _ _

omit [Algebra F New.Ω] in
theorem gl2ConvOp_mem_cuspForms_of_isGL2TestFn {K : Subgroup (GL (Fin 2) (New.𝔸f F))}
    {k : ℤ} {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn K φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms k K) :
    gl2ConvOp K φ f ∈ CuspForms k K := by
  have hsum : gl2ConvOp K φ f = ∑ q ∈ hφ.2.2.toFinset, φ q.out • rightTranslate q.out f := by
    ext z g
    rw [gl2ConvOp, tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
      simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]]
    simp [Finset.sum_apply, rightTranslate]
  have hmem (S : Submodule ℂ (AdelicFn F))
      (hS : ∀ q : GL (Fin 2) (New.𝔸f F) ⧸ K, rightTranslate q.out f ∈ S) :
      gl2ConvOp K φ f ∈ S := by
    rw [hsum]; exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hS q)
  have haut : gl2ConvOp K φ f ∈ automorphicSubmodule k := hmem _ fun q ↦ by
    rw [mem_automorphicSubmodule_iff]; intro γ hγ x
    simpa [rightTranslate, mul_assoc] using
      mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (x * q.out)
  have hinv : gl2ConvOp K φ f ∈ invariantSubmodule K := by
    rw [mem_invariantSubmodule_iff]; intro u hu z g; simp only [gl2ConvOp]
    refine (tsum_congr fun q : GL (Fin 2) (New.𝔸f F) ⧸ K ↦ ?_).trans
      (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K)) _)
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (u * q.out)
    have hmk : (QuotientGroup.mk (s := K) (u * q.out) : GL (Fin 2) (New.𝔸f F) ⧸ K) =
        (⟨u, hu⟩ : K) • q := by
      change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := K) q.out : GL (Fin 2) (New.𝔸f F) ⧸ K) = _
      rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K) q).out : GL (Fin 2) (New.𝔸f F)) =
        u * q.out * k₀ := by simpa [MulAction.toPerm_apply, hmk] using hk₀
    rw [hout, hφ.2.1 k₀ k₀.2, hφ.1 u hu,
      show g * (u * q.out * k₀) = (g * u * q.out) * k₀ by group,
      mem_invariantSubmodule_iff.mp hf.1.1.1.2 k₀ k₀.2]
  exact ⟨⟨⟨⟨haut, hinv⟩, hmem _ fun q g ↦ hf.1.1.2 _⟩, hmem _ fun q g ↦ hf.1.2 _⟩,
    hmem _ fun q g ↦ hf.2 _⟩

private lemma gl2ConvOp_quadRamCore_mem_quadRamBase {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamCore F d 𝔫)) :
    gl2ConvOp (quadRamCore F d 𝔫) φ f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫) := by
  have hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  have hf'' := gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ'' hf
  refine ⟨⟨⟨⟨hf''.1.1.1.1, mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩, hf''.1.1.2⟩,
    hf''.1.2⟩, hf''.2⟩
  simp only [gl2ConvOp]
  refine (tsum_congr fun q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 ↦ ?_).trans
    (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : quadRamBaseSubgroup F d 𝔫)) _)
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (u * q.out)
  have hmk : (QuotientGroup.mk (s := quadRamCore F d 𝔫) (u * q.out) :
      GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) = (⟨u, hu⟩ : quadRamBaseSubgroup F d 𝔫) • q := by
    change (⟨u, hu⟩ : quadRamBaseSubgroup F d 𝔫) •
      (QuotientGroup.mk (s := quadRamCore F d 𝔫) q.out : _) = _
    rw [QuotientGroup.out_eq']
  have hout : ((MulAction.toPerm (⟨u, hu⟩ : quadRamBaseSubgroup F d 𝔫) q).out :
      GL (Fin 2) (New.𝔸f F)) = u * q.out * k₀ := by simpa [MulAction.toPerm_apply, hmk] using hk₀
  rw [hout, hφ''.2.1 k₀ k₀.2, hφ.1 u hu,
    show g * (u * q.out * k₀) = (g * u * q.out) * k₀ by group,
    mem_invariantSubmodule_iff.mp hf.1.1.1.2 k₀ k₀.2]

private def cosetBaseEquiv (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    (GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫) ×
      (quadRamBaseSubgroup F d 𝔫 ⧸ (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) ≃
      GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 where
  toFun p := QuotientGroup.mk (p.1.out * p.2.out.1)
  invFun q :=
    let q₁ : GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫 := QuotientGroup.mk q.out
    (q₁, QuotientGroup.mk ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩)
  left_inv p := by
    have hq₁ : (QuotientGroup.mk (s := quadRamBaseSubgroup F d 𝔫)
        (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out) = p.1 := by
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
      rw [hk₀]
      conv_rhs => rw [← QuotientGroup.out_eq' p.1]
      exact QuotientGroup.eq.mpr (by
        rw [show (p.1.out * p.2.out.1 * k₀.1)⁻¹ * p.1.out = (p.2.out.1 * k₀.1)⁻¹ by group]
        exact (quadRamBaseSubgroup F d 𝔫).inv_mem
          ((quadRamBaseSubgroup F d 𝔫).mul_mem p.2.out.2 (quadRamCore_le F d 𝔫 k₀.2)))
    refine Prod.ext hq₁ ?_
    dsimp only
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
    conv_rhs => rw [← QuotientGroup.out_eq' p.2]
    apply QuotientGroup.eq.mpr
    change (((QuotientGroup.mk (s := quadRamBaseSubgroup F d 𝔫)
        (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out).out⁻¹ *
      (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out)⁻¹ * p.2.out.1) ∈
      quadRamCore F d 𝔫
    rw [hq₁, hk₀, show (p.1.out⁻¹ * (p.1.out * p.2.out.1 * k₀.1))⁻¹ * p.2.out.1 = k₀.1⁻¹ by group]
    exact (quadRamCore F d 𝔫).inv_mem k₀.2
  right_inv q := by
    dsimp only
    let q₁ : GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫 := QuotientGroup.mk q.out
    let u := QuotientGroup.mk
      (s := (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫))
      ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul
      ((quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫))
      ⟨q₁.out⁻¹ * q.out, QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁)⟩
    have hk₀' : u.out.1 = q₁.out⁻¹ * q.out * k₀.1.1 := congrArg Subtype.val hk₀
    change QuotientGroup.mk (s := quadRamCore F d 𝔫) (q₁.out * u.out.1) = q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.mpr ?_
    rw [hk₀', show (q₁.out * (q₁.out⁻¹ * q.out * k₀.1.1))⁻¹ * q.out = k₀.1.1⁻¹ by group]
    exact (quadRamCore F d 𝔫).inv_mem k₀.2

private lemma gl2ConvOp_quadRamCore_eq_relIndex_smul {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫)) :
    gl2ConvOp (quadRamCore F d 𝔫) φ f =
      ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) •
        gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ f := by
  have : Finite (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) :=
    finite_quadRamBaseQuot F d 𝔫
  let _ := Fintype.ofFinite (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫))
  ext z g
  change ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫, φ q.out * f z (g * q.out) =
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) *
      ∑' q₁ : GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫, φ q₁.out * f z (g * q₁.out)
  rw [← (cosetBaseEquiv F d 𝔫).tsum_eq]
  have hp_eq (p : (GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫) ×
      (quadRamBaseSubgroup F d 𝔫 ⧸ (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫))) :
      φ (cosetBaseEquiv F d 𝔫 p).out * f z (g * (cosetBaseEquiv F d 𝔫 p).out) =
        φ p.1.out * f z (g * p.1.out) := by
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (p.1.out * p.2.out.1)
    change φ (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out *
        f z (g * (QuotientGroup.mk (s := quadRamCore F d 𝔫) (p.1.out * p.2.out.1)).out) = _
    rw [hk₀]
    have hmem : p.2.out.1 * k₀.1 ∈ quadRamBaseSubgroup F d 𝔫 :=
      (quadRamBaseSubgroup F d 𝔫).mul_mem p.2.out.2 (quadRamCore_le F d 𝔫 k₀.2)
    rw [mul_assoc p.1.out, hφ.2.1 _ hmem, ← mul_assoc g,
      mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hmem]
  simp_rw [hp_eq]
  have hsumm_prod : Summable fun p : (GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫) ×
      (quadRamBaseSubgroup F d 𝔫 ⧸ (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) ↦
      φ p.1.out * f z (g * p.1.out) :=
    summable_of_ne_finset_zero (s := hφ.2.2.toFinset ×ˢ Finset.univ) fun p hp ↦ by
      have hp1 : p.1 ∉ hφ.2.2.toFinset := fun h ↦ hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      simp [show φ p.1.out = 0 by simpa [Set.Finite.mem_toFinset] using hp1]
  rw [hsumm_prod.tsum_prod' fun _ ↦ Summable.of_finite]
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have hsumm₁ : Summable fun q₁ : GL (Fin 2) (New.𝔸f F) ⧸ quadRamBaseSubgroup F d 𝔫 ↦
      φ q₁.out * f z (g * q₁.out) :=
    summable_of_ne_finset_zero (s := hφ.2.2.toFinset) fun q₁ hq₁ ↦ by
      simp [show φ q₁.out = 0 by simpa [Set.Finite.mem_toFinset] using hq₁]
  rw [hsumm₁.tsum_mul_left]
  congr 1

theorem trace_quadRamBase_eq_trace_quadRamCore {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hpres : ∀ f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫),
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫)) :
    haveI := finiteDimensional_cuspForms_quadRamBase F d k 𝔫
    haveI := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
    let hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) *
      LinearMap.trace ℂ (CuspForms k (quadRamBaseSubgroup F d 𝔫))
        ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict hpres) =
    LinearMap.trace ℂ (CuspForms k (quadRamCore F d 𝔫))
      ((gl2ConvLin (quadRamCore F d 𝔫) hφ'').restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ'' hf)) := by
  have := finiteDimensional_cuspForms_quadRamBase F d k 𝔫
  have := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
  let hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  have hle : CuspForms (F := F) k (quadRamBaseSubgroup F d 𝔫) ≤ CuspForms k (quadRamCore F d 𝔫) :=
    inf_le_inf_right _ (ModularForms_antitone k (quadRamCore_le F d 𝔫))
  let i := Submodule.inclusion hle
  let P : CuspForms k (quadRamCore F d 𝔫) →ₗ[ℂ] CuspForms k (quadRamBaseSubgroup F d 𝔫) :=
    { toFun := fun f ↦ ⟨gl2ConvOp (quadRamCore F d 𝔫) φ f.1,
        gl2ConvOp_quadRamCore_mem_quadRamBase F hφ f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((gl2ConvLin (quadRamCore F d 𝔫) hφ'').map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((gl2ConvLin (quadRamCore F d 𝔫) hφ'').map_smul c f.1) }
  have hiP : (gl2ConvLin (quadRamCore F d 𝔫) hφ'').restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ'' hf) = i.comp P := by
    ext f z g; rfl
  have hPi : P.comp i = ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) •
      (gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict hpres := by
    ext f z g
    exact congrFun (congrFun (gl2ConvOp_quadRamCore_eq_relIndex_smul F hφ f.2) z) g
  dsimp only
  rw [hiP, LinearMap.trace_comp_comm', hPi, map_smul, smul_eq_mul]

end Lib.HilbertGalois
