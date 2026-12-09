module

public import Lib.HilbertGalois.Quaternion.QuadRamLevel
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Isotypic decomposition of `M_k(quadRamCore)` and `S_k(quadRamCore)`

For `K₁ = K₁(𝔪)` and `K'' = quadRamCore F d 𝔫`, `K''` is normal in `K₁` with finite elementary
abelian `2`-quotient `QuadRamQuot F d 𝔫 = K₁ ⧸ K''`.

* `QuadRamQuot`, `QuadRamChar`: the finite quotient `K₁ / K''` and its characters.
* `rightTranslate_mem_modularForms_quadRamCore`, `rightTranslate_mem_cuspForms_quadRamCore`.
* `ModularFormsIso`, `CuspFormsIso`, `quadRamProj`: isotypic subspaces and orthogonal projectors.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section QuotientAndChars

omit [Algebra F New.Ω] in
theorem finite_quotient_of_isOpen_isCompact {U K : Subgroup (GL (Fin 2) (New.𝔸f F))}
    (hopen : IsOpen (U : Set (GL (Fin 2) (New.𝔸f F))))
    (hcpt : IsCompact (K : Set (GL (Fin 2) (New.𝔸f F)))) :
    Finite (K ⧸ U.subgroupOf K) := by
  have : DiscreteTopology (GL (Fin 2) (New.𝔸f F) ⧸ U) :=
    QuotientGroup.discreteTopology hopen
  let S := (QuotientGroup.mk : GL (Fin 2) (New.𝔸f F) → _ ⧸ U) '' (K : Set (GL (Fin 2) (New.𝔸f F)))
  have : Finite S := ((hcpt.image QuotientGroup.continuous_mk).finite_of_discrete).to_subtype
  refine Finite.of_injective
    (fun q : K ⧸ U.subgroupOf K ↦ (⟨QuotientGroup.mk (q.out : GL (Fin 2) (New.𝔸f F)),
      (q.out : GL (Fin 2) (New.𝔸f F)), q.out.2, rfl⟩ : S))
    fun q₁ q₂ h ↦ ?_
  have hq := QuotientGroup.eq.mp (congrArg Subtype.val h)
  rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
  exact hq

instance instNormal_quadRamCore_subgroupOf (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ((quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫))).Normal where
  conj_mem n hn g := by
    change g.1 * n.1 * g.1⁻¹ ∈ quadRamCore F d 𝔫
    exact quadRamCore_conj_mem F d 𝔫 g.2 hn

/-- The finite elementary abelian `2`-group `K₁(𝔪) ⧸ quadRamCore F d 𝔫`. -/
abbrev QuadRamQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  K1 (quadRamModulus F d 𝔫) ⧸ (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫))

theorem quadRamQuot_sq_eq_one {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (q : QuadRamQuot F d 𝔫) :
    q ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (u ^ 2) = QuotientGroup.mk 1
  rw [QuotientGroup.eq, mul_one]
  exact (quadRamCore F d 𝔫).inv_mem (sq_mem_quadRamCore F d 𝔫 u.2)

instance instCommGroup_quadRamQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    CommGroup (QuadRamQuot F d 𝔫) where
  mul_comm a b := by
    have hsq (x : QuadRamQuot F d 𝔫) : x⁻¹ = x :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using quadRamQuot_sq_eq_one F x)
    calc a * b = (a * b)⁻¹ := (hsq (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hsq a, hsq b]

instance instFinite_quadRamQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (QuadRamQuot F d 𝔫) :=
  finite_quotient_of_isOpen_isCompact F (isOpen_quadRamCore F d 𝔫)
    (isCompact_level1 F (quadRamModulus F d 𝔫).1)

theorem finite_quadRamBaseQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) :=
  finite_quotient_of_isOpen_isCompact F (isOpen_quadRamCore F d 𝔫)
    (isCompact_quadRamBaseSubgroup F d 𝔫)

/-- Complex characters of `QuadRamQuot F d 𝔫`. -/
abbrev QuadRamChar (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  AddChar (Additive (QuadRamQuot F d 𝔫)) ℂ

theorem quadRamChar_sq_eq_one {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) (q : QuadRamQuot F d 𝔫) :
    ψ (Additive.ofMul q) ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, ← ofMul_mul, ← sq, quadRamQuot_sq_eq_one F q, ofMul_one,
    AddChar.map_zero_eq_one]

theorem quadRamChar_eq_one_or_neg_one {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) (q : QuadRamQuot F d 𝔫) :
    ψ (Additive.ofMul q) = 1 ∨ ψ (Additive.ofMul q) = -1 :=
  sq_eq_one_iff.mp (quadRamChar_sq_eq_one F ψ q)

theorem quadRamChar_inv_eq {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) (q : QuadRamQuot F d 𝔫) :
    (ψ (Additive.ofMul q))⁻¹ = ψ (Additive.ofMul q) := by
  rcases quadRamChar_eq_one_or_neg_one F ψ q with h | h <;> simp [h]

/-- Evaluate a character `ψ : QuadRamChar F d 𝔫` on `u ∈ K₁(𝔪)`. -/
def evalQuadRamChar {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    (u : K1 (quadRamModulus F d 𝔫)) : ℂ :=
  ψ (Additive.ofMul (QuotientGroup.mk u : QuadRamQuot F d 𝔫))

@[simp]
theorem evalQuadRamChar_one {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫) :
    evalQuadRamChar F ψ 1 = 1 := by
  simp [evalQuadRamChar]

theorem evalQuadRamChar_mul {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    (u v : K1 (quadRamModulus F d 𝔫)) :
    evalQuadRamChar F ψ (u * v) = evalQuadRamChar F ψ u * evalQuadRamChar F ψ v := by
  simp [evalQuadRamChar, QuotientGroup.mk_mul, ofMul_mul, AddChar.map_add_eq_mul]

theorem evalQuadRamChar_inv {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    (u : K1 (quadRamModulus F d 𝔫)) :
    evalQuadRamChar F ψ u⁻¹ = evalQuadRamChar F ψ u := by
  have h : evalQuadRamChar F ψ u * evalQuadRamChar F ψ u⁻¹ = 1 := by
    rw [← evalQuadRamChar_mul, mul_inv_cancel, evalQuadRamChar_one]
  rcases quadRamChar_eq_one_or_neg_one F ψ (QuotientGroup.mk u) with h1 | h1
  · change evalQuadRamChar F ψ u = 1 at h1; simpa [h1] using h
  · change evalQuadRamChar F ψ u = -1 at h1
    rw [h1, neg_one_mul, neg_eq_iff_eq_neg] at h; rw [h, h1]

theorem evalQuadRamChar_eq_one_of_mem {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    {u : K1 (quadRamModulus F d 𝔫)} (hu : u.1 ∈ quadRamCore F d 𝔫) :
    evalQuadRamChar F ψ u = 1 := by
  have hmk : (QuotientGroup.mk u : QuadRamQuot F d 𝔫) = 1 := by
    change QuotientGroup.mk u = QuotientGroup.mk 1
    rw [QuotientGroup.eq, mul_one]
    exact (quadRamCore F d 𝔫).inv_mem hu
  rw [evalQuadRamChar, hmk, ofMul_one, AddChar.map_zero_eq_one]

theorem sum_quadRamChar_eq_ite {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Fintype (QuadRamQuot F d 𝔫)]
    (q : QuadRamQuot F d 𝔫) :
    ∑ ψ : QuadRamChar F d 𝔫, ψ (Additive.ofMul q) =
      if q = 1 then (Fintype.card (QuadRamQuot F d 𝔫) : ℂ) else 0 := by
  have hcard : @Fintype.card (Additive (QuadRamQuot F d 𝔫)) Additive.fintype =
      Fintype.card (QuadRamQuot F d 𝔫) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr Additive.ofMul.symm
  have h1 := AddChar.sum_apply_eq_ite (Additive.ofMul q : Additive (QuadRamQuot F d 𝔫))
  rw [hcard] at h1
  simpa using h1

theorem sum_quadRamQuot_mul_eq_ite {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    [Fintype (QuadRamQuot F d 𝔫)] (ψ₁ ψ₂ : QuadRamChar F d 𝔫) :
    ∑ q : QuadRamQuot F d 𝔫, ψ₁ (Additive.ofMul q) * ψ₂ (Additive.ofMul q) =
      if ψ₁ = ψ₂ then (Fintype.card (QuadRamQuot F d 𝔫) : ℂ) else 0 := by
  by_cases h : ψ₁ = ψ₂
  · subst h
    simp [← sq, quadRamChar_sq_eq_one]
  · have hne : ψ₁ + (-ψ₂) ≠ 0 :=
      fun h0 ↦ h (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0))
    have hsum : ∑ x : Additive (QuadRamQuot F d 𝔫), (ψ₁ + (-ψ₂)) x = 0 := by
      rw [AddChar.sum_eq_ite]; simp [hne]
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), ← hsum]
    refine Finset.sum_bij (fun q _ ↦ Additive.ofMul q) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Additive.ofMul.injective h)
      (fun x _ ↦ ⟨Additive.toMul x, Finset.mem_univ _, rfl⟩) fun q _ ↦ ?_
    simp only [AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv, quadRamChar_inv_eq]

end QuotientAndChars

section IsotypicSpaces

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
theorem quadRamCore_map_conj {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) (New.𝔸f F)}
    (hu : u ∈ K1 (quadRamModulus F d 𝔫)) :
    (quadRamCore F d 𝔫).map (MulAut.conj u).toMonoidHom = quadRamCore F d 𝔫 := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ quadRamCore_conj_mem F d 𝔫 hu hy,
    fun hx ↦ ⟨u⁻¹ * x * u, ?_, by group⟩⟩
  simpa [inv_inv] using quadRamCore_conj_mem F d 𝔫 ((K1 _).inv_mem hu) hx

theorem rightTranslate_mem_modularForms_quadRamCore {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {u : GL (Fin 2) (New.𝔸f F)} (hu : u ∈ K1 (quadRamModulus F d 𝔫))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (quadRamCore F d 𝔫)) :
    rightTranslate u f ∈ ModularForms k (quadRamCore F d 𝔫) := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun v hv z x ↦ ?_⟩, fun x ↦ hf.1.2 (x * u)⟩,
    fun x ↦ hf.2 (x * u)⟩
  · simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (x * u)
  · change f z (x * v * u) = f z (x * u)
    rw [show x * v * u = (x * u) * (u⁻¹ * v * u) by group]
    exact mem_invariantSubmodule_iff.mp hf.1.1.2 (u⁻¹ * v * u)
      (by simpa [inv_inv] using quadRamCore_conj_mem F d 𝔫 ((K1 _).inv_mem hu) hv) z (x * u)

theorem rightTranslate_mem_cuspForms_quadRamCore {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {u : GL (Fin 2) (New.𝔸f F)} (hu : u ∈ K1 (quadRamModulus F d 𝔫))
    {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamCore F d 𝔫)) :
    rightTranslate u f ∈ CuspForms k (quadRamCore F d 𝔫) :=
  ⟨rightTranslate_mem_modularForms_quadRamCore F hu hf.1, fun x ↦ hf.2 (x * u)⟩

theorem rightTranslate_eq_of_mk_eq {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (quadRamCore F d 𝔫))
    {u₁ u₂ : K1 (quadRamModulus F d 𝔫)}
    (h : (QuotientGroup.mk u₁ : QuadRamQuot F d 𝔫) = QuotientGroup.mk u₂) :
    rightTranslate u₁.1 f = rightTranslate u₂.1 f := by
  have hmem : u₁.1⁻¹ * u₂.1 ∈ quadRamCore F d 𝔫 := by
    have hsub : u₁⁻¹ * u₂ ∈ (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)) :=
      QuotientGroup.eq.mp h
    exact hsub
  ext z g
  change f z (g * u₁.1) = f z (g * u₂.1)
  rw [show g * u₂.1 = (g * u₁.1) * (u₁.1⁻¹ * u₂.1) by group,
    mem_invariantSubmodule_iff.mp hf _ hmem]

/-- The `ψ`-isotypic subspace of `ModularForms k (quadRamCore F d 𝔫)`. -/
def ModularFormsIso (k : ℤ) (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : QuadRamChar F d 𝔫) :
    Submodule ℂ (AdelicFn F) :=
  ModularForms k (quadRamCore F d 𝔫) ⊓
    ⨅ u : K1 (quadRamModulus F d 𝔫),
      LinearMap.ker (rightTranslate u.1 - evalQuadRamChar F ψ u • LinearMap.id)

/-- The `ψ`-isotypic subspace of `CuspForms k (quadRamCore F d 𝔫)`. -/
def CuspFormsIso (k : ℤ) (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : QuadRamChar F d 𝔫) :
    Submodule ℂ (AdelicFn F) :=
  ModularFormsIso F k d 𝔫 ψ ⊓ zeroAtCuspsSubmodule

theorem modularFormsIso_le {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫) :
    ModularFormsIso F k d 𝔫 ψ ≤ ModularForms k (quadRamCore F d 𝔫) :=
  inf_le_left

theorem cuspFormsIso_le {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫) :
    CuspFormsIso F k d 𝔫 ψ ≤ CuspForms k (quadRamCore F d 𝔫) :=
  inf_le_inf_right _ inf_le_left

theorem mem_modularFormsIso_iff {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {f : AdelicFn F} :
    f ∈ ModularFormsIso F k d 𝔫 ψ ↔
      f ∈ ModularForms k (quadRamCore F d 𝔫) ∧
      ∀ u : K1 (quadRamModulus F d 𝔫), rightTranslate u.1 f = evalQuadRamChar F ψ u • f := by
  simp [ModularFormsIso, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem mem_cuspFormsIso_iff {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : QuadRamChar F d 𝔫} {f : AdelicFn F} :
    f ∈ CuspFormsIso F k d 𝔫 ψ ↔
      f ∈ CuspForms k (quadRamCore F d 𝔫) ∧
      ∀ u : K1 (quadRamModulus F d 𝔫), rightTranslate u.1 f = evalQuadRamChar F ψ u • f := by
  simp only [CuspFormsIso, CuspForms, Submodule.mem_inf, mem_modularFormsIso_iff]
  tauto

/-- Orthogonal projector `e_ψ` onto the `ψ`-isotypic component. -/
def quadRamProj (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : QuadRamChar F d 𝔫) :
    AdelicFn F →ₗ[ℂ] AdelicFn F :=
  haveI := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) •
    ∑ q : QuadRamQuot F d 𝔫, ψ (Additive.ofMul q) • rightTranslate q.out.1

omit [NumberField.IsTotallyReal F] in
theorem quadRamProj_apply {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Fintype (QuadRamQuot F d 𝔫)]
    (ψ : QuadRamChar F d 𝔫) (f : AdelicFn F) :
    quadRamProj F d 𝔫 ψ f =
      ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) •
        ∑ q : QuadRamQuot F d 𝔫, ψ (Additive.ofMul q) • rightTranslate q.out.1 f := by
  simp only [quadRamProj, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  convert rfl

theorem quadRamProj_mem_modularFormsIso {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) {f : AdelicFn F} (hf : f ∈ ModularForms k (quadRamCore F d 𝔫)) :
    quadRamProj F d 𝔫 ψ f ∈ ModularFormsIso F k d 𝔫 ψ := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  rw [mem_modularFormsIso_iff]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [quadRamProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (rightTranslate_mem_modularForms_quadRamCore F q.out.2 hf))
  · rw [quadRamProj_apply, map_smul, map_sum, smul_comm]
    congr 1
    let q₀ : QuadRamQuot F d 𝔫 := QuotientGroup.mk u
    have hterm (q : QuadRamQuot F d 𝔫) :
        rightTranslate u.1 (ψ (Additive.ofMul q) • rightTranslate q.out.1 f) =
          ψ (Additive.ofMul q) • rightTranslate (q₀ * q).out.1 f := by
      rw [map_smul]; congr 1
      have hcomp : rightTranslate u.1 (rightTranslate q.out.1 f) =
          rightTranslate (u.1 * q.out.1) f := by ext z g; simp [rightTranslate, mul_assoc]
      rw [hcomp]
      refine rightTranslate_eq_of_mk_eq F hf.1.1.2 (u₁ := u * q.out) (u₂ := (q₀ * q).out) ?_
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    simp_rw [hterm]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft q₀) _ _ fun q ↦ ?_
    rw [Equiv.coe_mulLeft, smul_smul, ofMul_mul, AddChar.map_add_eq_mul, evalQuadRamChar]
    congr 1
    have hq₀ : ψ (Additive.ofMul q₀) ^ 2 = 1 := quadRamChar_sq_eq_one F ψ q₀
    linear_combination -ψ (Additive.ofMul q) * hq₀

theorem quadRamProj_mem_cuspFormsIso {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamCore F d 𝔫)) :
    quadRamProj F d 𝔫 ψ f ∈ CuspFormsIso F k d 𝔫 ψ := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  refine ⟨quadRamProj_mem_modularFormsIso F ψ hf.1, ?_⟩
  rw [quadRamProj_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (rightTranslate_mem_cuspForms_quadRamCore F q.out.2 hf).2)

theorem quadRamProj_eq_ite_of_mem {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ₁ ψ₂ : QuadRamChar F d 𝔫) {f : AdelicFn F} (hf : f ∈ ModularFormsIso F k d 𝔫 ψ₂) :
    quadRamProj F d 𝔫 ψ₁ f = if ψ₁ = ψ₂ then f else 0 := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  rw [mem_modularFormsIso_iff] at hf
  rw [quadRamProj_apply]
  have hterm (q : QuadRamQuot F d 𝔫) :
      ψ₁ (Additive.ofMul q) • rightTranslate q.out.1 f =
        (ψ₁ (Additive.ofMul q) * ψ₂ (Additive.ofMul q)) • f := by
    rw [hf.2 q.out, smul_smul, evalQuadRamChar, QuotientGroup.out_eq']
  simp_rw [hterm, ← Finset.sum_smul, sum_quadRamQuot_mul_eq_ite, Nat.card_eq_fintype_card]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · simp

theorem sum_quadRamProj_eq_self {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (quadRamCore F d 𝔫)) :
    ∑ ψ : QuadRamChar F d 𝔫, quadRamProj F d 𝔫 ψ f = f := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  simp_rw [quadRamProj_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm (q : QuadRamQuot F d 𝔫) :
      ∑ ψ : QuadRamChar F d 𝔫, ψ (Additive.ofMul q) • rightTranslate q.out.1 f =
        (if q = 1 then (Fintype.card (QuadRamQuot F d 𝔫) : ℂ) else 0) •
          rightTranslate q.out.1 f := by
    rw [← Finset.sum_smul]
    exact congrArg (· • _) (sum_quadRamChar_eq_ite F q)
  simp_rw [hterm, ite_smul, zero_smul, Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ _) hn), Nat.card_eq_fintype_card,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have h1 : (1 : QuadRamQuot F d 𝔫).out.1 ∈ quadRamCore F d 𝔫 := by
    have hmem : (1 : QuadRamQuot F d 𝔫).out⁻¹ * 1 ∈
        (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' 1)
    rw [mul_one] at hmem
    simpa using (quadRamCore F d 𝔫).inv_mem hmem
  ext z g
  exact mem_invariantSubmodule_iff.mp hf.1.1.2 _ h1 z g

end IsotypicSpaces

end Lib.HilbertGalois
