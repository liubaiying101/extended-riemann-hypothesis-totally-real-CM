module

public import Lib.HilbertModularForms.Geometry.Engine.RMShimuraRatClause1Dia
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Concrete Galois-Model Assembly for `RMShimuraGaloisModelData` (`g ≥ 2`)

Derives the linear-algebraic and arithmetic fields of `RMShimuraGaloisModelData F P k 𝔫`
from minimal geometric inputs over a Galois number field `K / ℚ` (including cyclotomic
`K = CyclotomicField m ℚ` and integral `ℤ[1/N, ζ_m]` models):
1. `qExpTensorMap` & `qExpTensorMap_injective_of_injective`: canonical `K`-linear extension
   `(K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K` and automatic injectivity from `Function.Injective qL`.
2. `hbdd_of_bounded_nat_pow`: bounded `ℤ`-denominators `hbdd_L` from bounded `N^r`-denominators
   over `𝓞 K` (`ℤ[1/N, ζ_m]`).
3. `tensorGalAct` & `galAct_qExp_of_qL`: lifts an `𝓞 K`-semilinear `Gal(K/ℚ)`-action on `L` to
   `K ⊗[𝓞 K] L` compatibly with `QExpansion.map σ`.
4. `RMConcreteGaloisModelInput` / `RMConcreteCyclotomicModelInput` → `RMShimuraGaloisModelData` →
   `HMFClause1Prop F ∧ HMFDiamondRatProp F` via
   `RMShimuraRatClause1Dia.clause1_and_diamondRat_of_galoisModelData`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TensorProduct Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section GaloisHelpers

/-- Restrict an automorphism `σ : K ≃ₐ[ℚ] K` of a number field to `𝓞 K ≃+* 𝓞 K`. -/
def ringOfIntegersAlgEquiv {K : Type} [Field K] [NumberField K] (σ : Gal(K/ℚ)) :
    𝓞 K ≃+* 𝓞 K where
  toFun a := ⟨σ a, (a.2).map σ.toAlgHom⟩
  invFun a := ⟨σ.symm a, (a.2).map σ.symm.toAlgHom⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply (a : K))
  right_inv a := Subtype.ext (σ.apply_symm_apply (a : K))
  map_mul' a b := Subtype.ext (map_mul σ (a : K) (b : K))
  map_add' a b := Subtype.ext (map_add σ (a : K) (b : K))

@[simp]
theorem ringOfIntegersAlgEquiv_coe {K : Type} [Field K] [NumberField K] (σ : Gal(K/ℚ))
    (a : 𝓞 K) : ((ringOfIntegersAlgEquiv σ a : 𝓞 K) : K) = σ (a : K) := rfl

variable {F : Type} [Field F] [NumberField F]

/-- Canonical `K`-linear `q`-expansion extension `(K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K` from
an `𝓞 K`-linear map `qL : L →ₗ[𝓞 K] QExpansion F K`. -/
def qExpTensorMap {K L : Type} [Field K] [NumberField K] [AddCommGroup L] [Module (𝓞 K) L]
    (qL : L →ₗ[𝓞 K] QExpansion F K) : (K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K :=
  AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun l ↦ c • qL l
          map_add' := fun l₁ l₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun r l ↦ by
            simp only [RingHom.id_apply, map_smul]
            change c • ((algebraMap (𝓞 K) K r) • qL l) = (r : K) • (c • qL l)
            rw [smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun l ↦ add_smul c₁ c₂ (qL l)
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun l ↦ smul_eq_mul c₁ c₂ ▸ mul_smul c₁ c₂ (qL l) }

@[simp]
theorem qExpTensorMap_tmul {K L : Type} [Field K] [NumberField K] [AddCommGroup L]
    [Module (𝓞 K) L] (qL : L →ₗ[𝓞 K] QExpansion F K) (c : K) (l : L) :
    qExpTensorMap qL (c ⊗ₜ[𝓞 K] l) = c • qL l := by
  simp [qExpTensorMap]

private lemma exists_single_tmul_of_fractionRing {K L : Type} [Field K] [NumberField K]
    [AddCommGroup L] [Module (𝓞 K) L] (z : K ⊗[𝓞 K] L) :
    ∃ (d : (𝓞 K)⁰) (l : L), z = ((d.1 : K)⁻¹) ⊗ₜ[𝓞 K] l := by
  induction z using TensorProduct.inductionOn with
  | tmul c l =>
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) c
    refine ⟨⟨den, hden⟩, num • l, ?_⟩
    rw [div_eq_mul_inv, ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨d₁, l₁, rfl⟩ := hz₁
    obtain ⟨d₂, l₂, rfl⟩ := hz₂
    refine ⟨d₁ * d₂, d₂.1 • l₁ + d₁.1 • l₂, ?_⟩
    have hd₁ : (d₁.1 : K) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (nonZeroDivisors.ne_zero d₁.2)
    have hd₂ : (d₂.1 : K) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (nonZeroDivisors.ne_zero d₂.2)
    have hmul₁ : (((d₁ * d₂ : (𝓞 K)⁰).1 : K)⁻¹) * (d₂.1 : K) = (d₁.1 : K)⁻¹ := by
      push_cast; field_simp [hd₁, hd₂]
    have hmul₂ : (((d₁ * d₂ : (𝓞 K)⁰).1 : K)⁻¹) * (d₁.1 : K) = (d₂.1 : K)⁻¹ := by
      push_cast; field_simp [hd₁, hd₂]
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, mul_comm ((d₂.1 : K)), hmul₁,
      mul_comm ((d₁.1 : K)), hmul₂]

/-- Injectivity of `qL : L →ₗ[𝓞 K] QExpansion F K` propagates to `qExpTensorMap qL`. -/
theorem qExpTensorMap_injective_of_injective {K L : Type} [Field K] [NumberField K]
    [AddCommGroup L] [Module (𝓞 K) L] {qL : L →ₗ[𝓞 K] QExpansion F K}
    (hqL : Function.Injective qL) :
    Function.Injective (qExpTensorMap qL) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨d, l, rfl⟩ := exists_single_tmul_of_fractionRing z
  rw [qExpTensorMap_tmul, smul_eq_zero] at hz
  have hd : (d.1 : K)⁻¹ ≠ 0 := inv_ne_zero
    ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr
      (nonZeroDivisors.ne_zero d.2))
  have hl : qL l = 0 := hz.resolve_left hd
  rw [hqL (hl.trans (map_zero qL).symm), TensorProduct.tmul_zero]

/-- Bounded `N^r`-denominators over `𝓞 K` (`ℤ[1/N, ζ_m]`) yield bounded `ℤ`-denominators
`hbdd_L`. -/
theorem hbdd_of_bounded_nat_pow {K L : Type} [Field K] [NumberField K]
    (N : ℕ) (hN : N ≠ 0) (qL : L → QExpansion F K)
    (h : ∀ l : L, ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (N : K) ^ r * (qL l).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (N : K) ^ r * (qL l).2 cl)) :
    ∀ l : L, ∃ d : ℤ, d ≠ 0 ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).2 cl) := by
  intro l
  obtain ⟨r, h1, h2⟩ := h l
  exact ⟨(N : ℤ) ^ r, pow_ne_zero r (Int.natCast_ne_zero.mpr hN),
    fun 𝔪 ↦ by simpa using h1 𝔪, fun cl ↦ by simpa using h2 cl⟩

/-- Lift a `Gal(K/ℚ)`-semilinear additive action on `L` to `K ⊗[𝓞 K] L`. -/
def tensorGalAct {K L : Type} [Field K] [NumberField K] [AddCommGroup L] [Module (𝓞 K) L]
    (galL : Gal(K/ℚ) → L →+ L)
    (hsmul : ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : L),
      galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l)
    (σ : Gal(K/ℚ)) : (K ⊗[𝓞 K] L) →+ (K ⊗[𝓞 K] L) :=
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun l ↦ σ c ⊗ₜ[𝓞 K] galL σ l
          map_zero' := by simp
          map_add' := fun l₁ l₂ ↦ by simp [map_add, TensorProduct.tmul_add] }
      map_zero' := by ext l; simp
      map_add' := fun c₁ c₂ ↦ by ext l; simp [map_add, TensorProduct.add_tmul] }
    fun a c l ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsmul]
      rw [Algebra.smul_def, map_mul, show algebraMap (𝓞 K) K a = (a : K) from rfl,
        ← ringOfIntegersAlgEquiv_coe σ a, ← Algebra.smul_def, TensorProduct.smul_tmul]

@[simp]
theorem tensorGalAct_tmul {K L : Type} [Field K] [NumberField K] [AddCommGroup L] [Module (𝓞 K) L]
    (galL : Gal(K/ℚ) → L →+ L)
    (hsmul : ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : L),
      galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l)
    (σ : Gal(K/ℚ)) (c : K) (l : L) :
    tensorGalAct galL hsmul σ (c ⊗ₜ[𝓞 K] l) = σ c ⊗ₜ[𝓞 K] galL σ l := by
  simp [tensorGalAct]

/-- Compatibility of `tensorGalAct` and `qExpTensorMap` with `QExpansion.map σ`. -/
theorem galAct_qExp_of_qL {K L : Type} [Field K] [NumberField K] [AddCommGroup L] [Module (𝓞 K) L]
    (qL : L →ₗ[𝓞 K] QExpansion F K)
    (galL : Gal(K/ℚ) → L →+ L)
    (hsmul : ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : L),
      galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l)
    (hgal_qL : ∀ (σ : Gal(K/ℚ)) (l : L),
      qL (galL σ l) = QExpansion.map σ.toRingEquiv.toRingHom (qL l))
    (σ : Gal(K/ℚ)) (m : K ⊗[𝓞 K] L) :
    qExpTensorMap qL (tensorGalAct galL hsmul σ m) =
      QExpansion.map σ.toRingEquiv.toRingHom (qExpTensorMap qL m) := by
  induction m using TensorProduct.inductionOn with
  | tmul c l =>
    rw [tensorGalAct_tmul, qExpTensorMap_tmul, qExpTensorMap_tmul, hgal_qL]
    ext 𝔪 <;> simp [QExpansion.map, map_mul]
  | add m₁ m₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add, map_add]

end GaloisHelpers

section ConcreteModel

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Minimal geometric-Galois input over a Galois number field `K / ℚ` (e.g. `K = ℚ(ζ_m)` on a
proper model over `ℤ[1/N, ζ_m]`) discharging `RMShimuraGaloisModelData`. -/
structure RMConcreteGaloisModelInput (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) : Type 2 where
  K : Type
  [instFieldK : Field K]
  [instNFK : NumberField K]
  [instGaloisK : IsGalois ℚ K]
  [instAlgKC : Algebra K ℂ]
  N : ℕ
  hN : N ≠ 0
  L : Type
  [instAddL : AddCommGroup L]
  [instModL : Module (𝓞 K) L]
  qL : L →ₗ[𝓞 K] QExpansion F K
  hqL_inj : Function.Injective qL
  hqL_bdd : ∀ l : L, ∃ r : ℕ,
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (N : K) ^ r * (qL l).1 𝔪) ∧
    (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (N : K) ^ r * (qL l).2 cl)
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module K C]
  cM : (K ⊗[𝓞 K] L) →ₗ[K] C
  an : (ℂ ⊗[K] (K ⊗[𝓞 K] L)) →ₗ[ℂ] ModularForms (F := F) k (K1 𝔫)
  han_surj : Function.Surjective an
  han_qExp : ∀ (c : ℂ) (m : K ⊗[𝓞 K] L),
    qExp P k (an (c ⊗ₜ[K] m)).1 =
      c • QExpansion.map (algebraMap K ℂ) (qExpTensorMap qL m)
  han_cusp : ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] L),
    (an z).1 ∈ CuspForms k (K1 𝔫) → LinearMap.lTensor ℂ cM z = 0
  hker_cusp : ∀ m ∈ cM.ker, (an (1 ⊗ₜ[K] m)).1 ∈ CuspForms k (K1 𝔫)
  diaK : idealsPrimeTo (narrowRayModulus 𝔫) → (K ⊗[𝓞 K] L) →ₗ[K] (K ⊗[𝓞 K] L)
  han_diamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (m : K ⊗[𝓞 K] L),
    diamond 𝔫 𝔞 (an (1 ⊗ₜ[K] m)).1 = (an (1 ⊗ₜ[K] diaK 𝔞 m)).1
  galL : Gal(K/ℚ) → L →+ L
  hgal_smul : ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : L),
    galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l
  hgal_qL : ∀ (σ : Gal(K/ℚ)) (l : L),
    qL (galL σ l) = QExpansion.map σ.toRingEquiv.toRingHom (qL l)
  hgal_cusp : ∀ (σ : Gal(K/ℚ)) (m : K ⊗[𝓞 K] L),
    m ∈ cM.ker → tensorGalAct galL hgal_smul σ m ∈ cM.ker
  hgal_diamond : ∀ (σ : Gal(K/ℚ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (m : K ⊗[𝓞 K] L),
    diaK 𝔞 (tensorGalAct galL hgal_smul σ m) = tensorGalAct galL hgal_smul σ (diaK 𝔞 m)

attribute [instance] RMConcreteGaloisModelInput.instFieldK RMConcreteGaloisModelInput.instNFK
  RMConcreteGaloisModelInput.instGaloisK RMConcreteGaloisModelInput.instAlgKC
  RMConcreteGaloisModelInput.instAddL RMConcreteGaloisModelInput.instModL
  RMConcreteGaloisModelInput.instAddC RMConcreteGaloisModelInput.instModC

/-- Assemble `RMShimuraGaloisModelData F P k 𝔫` from `RMConcreteGaloisModelInput F P k 𝔫`. -/
def RMConcreteGaloisModelInput.toShimuraGaloisModelData {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (G : RMConcreteGaloisModelInput F P k 𝔫) : RMShimuraGaloisModelData F P k 𝔫 where
  K := G.K
  L := G.L
  qL := G.qL
  hbdd_L := hbdd_of_bounded_nat_pow G.N G.hN G.qL G.hqL_bdd
  qM := qExpTensorMap G.qL
  hqM := qExpTensorMap_tmul G.qL
  hqM_inj := qExpTensorMap_injective_of_injective G.hqL_inj
  C := G.C
  cM := G.cM
  an := G.an
  han_surj := G.han_surj
  han_qExp := G.han_qExp
  han_cusp := G.han_cusp
  hker_cusp := G.hker_cusp
  diaK := G.diaK
  han_diamond := G.han_diamond
  galAct := fun σ m ↦ tensorGalAct G.galL G.hgal_smul σ m
  galAct_qExp := galAct_qExp_of_qL G.qL G.galL G.hgal_smul G.hgal_qL
  galAct_cusp := G.hgal_cusp
  galAct_diamond := G.hgal_diamond

/-- Specialized cyclotomic minimal geometric input over `K = CyclotomicField m ℚ` (`0 < m`)
and `ℤ[1/N, ζ_m]`. -/
structure RMConcreteCyclotomicModelInput {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (m : ℕ) [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ] : Type 2 where
  N : ℕ
  hN : N ≠ 0
  L : Type
  [instAddL : AddCommGroup L]
  [instModL : Module (𝓞 (CyclotomicField m ℚ)) L]
  qL : L →ₗ[𝓞 (CyclotomicField m ℚ)] QExpansion F (CyclotomicField m ℚ)
  hqL_inj : Function.Injective qL
  hqL_bdd : ∀ l : L, ∃ r : ℕ,
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
      (a : CyclotomicField m ℚ) = (N : CyclotomicField m ℚ) ^ r * (qL l).1 𝔪) ∧
    (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
      (a : CyclotomicField m ℚ) = (N : CyclotomicField m ℚ) ^ r * (qL l).2 cl)
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module (CyclotomicField m ℚ) C]
  cM : (CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L) →ₗ[CyclotomicField m ℚ] C
  an : (ℂ ⊗[CyclotomicField m ℚ] (CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L)) →ₗ[ℂ]
    ModularForms (F := F) k (K1 𝔫)
  han_surj : Function.Surjective an
  han_qExp : ∀ (c : ℂ) (x : CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L),
    qExp P k (an (c ⊗ₜ[CyclotomicField m ℚ] x)).1 =
      c • QExpansion.map (algebraMap (CyclotomicField m ℚ) ℂ) (qExpTensorMap qL x)
  han_cusp : ∀ z : ℂ ⊗[CyclotomicField m ℚ] (CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L),
    (an z).1 ∈ CuspForms k (K1 𝔫) → LinearMap.lTensor ℂ cM z = 0
  hker_cusp : ∀ x ∈ cM.ker, (an (1 ⊗ₜ[CyclotomicField m ℚ] x)).1 ∈ CuspForms k (K1 𝔫)
  diaK : idealsPrimeTo (narrowRayModulus 𝔫) →
    (CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L) →ₗ[CyclotomicField m ℚ]
      (CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L)
  han_diamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (x : CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L),
    diamond 𝔫 𝔞 (an (1 ⊗ₜ[CyclotomicField m ℚ] x)).1 =
      (an (1 ⊗ₜ[CyclotomicField m ℚ] diaK 𝔞 x)).1
  galL : Gal(CyclotomicField m ℚ/ℚ) → L →+ L
  hgal_smul : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (a : 𝓞 (CyclotomicField m ℚ)) (l : L),
    galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l
  hgal_qL : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : L),
    qL (galL σ l) = QExpansion.map σ.toRingEquiv.toRingHom (qL l)
  hgal_cusp : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ))
      (x : CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L),
    x ∈ cM.ker → tensorGalAct galL hgal_smul σ x ∈ cM.ker
  hgal_diamond : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (x : CyclotomicField m ℚ ⊗[𝓞 (CyclotomicField m ℚ)] L),
    diaK 𝔞 (tensorGalAct galL hgal_smul σ x) =
      tensorGalAct galL hgal_smul σ (diaK 𝔞 x)

attribute [instance] RMConcreteCyclotomicModelInput.instAddL RMConcreteCyclotomicModelInput.instModL
  RMConcreteCyclotomicModelInput.instAddC RMConcreteCyclotomicModelInput.instModC

/-- Convert cyclotomic geometric input over `CyclotomicField m ℚ` to
`RMConcreteGaloisModelInput`. -/
def RMConcreteCyclotomicModelInput.toConcreteGaloisModelInput {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {m : ℕ} [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    (G : RMConcreteCyclotomicModelInput P k 𝔫 m) : RMConcreteGaloisModelInput F P k 𝔫 :=
  letI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  letI : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  { K := CyclotomicField m ℚ
    N := G.N
    hN := G.hN
    L := G.L
    qL := G.qL
    hqL_inj := G.hqL_inj
    hqL_bdd := G.hqL_bdd
    C := G.C
    cM := G.cM
    an := G.an
    han_surj := G.han_surj
    han_qExp := G.han_qExp
    han_cusp := G.han_cusp
    hker_cusp := G.hker_cusp
    diaK := G.diaK
    han_diamond := G.han_diamond
    galL := G.galL
    hgal_smul := G.hgal_smul
    hgal_qL := G.hgal_qL
    hgal_cusp := G.hgal_cusp
    hgal_diamond := G.hgal_diamond }

/-- Discharge `HMFClause1Prop F ∧ HMFDiamondRatProp F` from `RMConcreteGaloisModelInput`. -/
theorem clause1_and_diamondRat_of_concreteGaloisModel {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (hG : ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ 𝔫 : (Ideal (𝓞 F))⁰,
      RMConcreteGaloisModelInput F P k 𝔫) :
    HMFClause1Prop F ∧ HMFDiamondRatProp F :=
  clause1_and_diamondRat_of_galoisModelData fun P k hk 𝔫 ↦
    (hG P k hk 𝔫).toShimuraGaloisModelData

end ConcreteModel

end Lib.HilbertModularForms.Geometry.Engine
