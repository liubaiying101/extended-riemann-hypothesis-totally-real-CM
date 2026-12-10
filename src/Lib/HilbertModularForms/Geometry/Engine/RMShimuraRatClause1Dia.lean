module

public import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
public import Lib.HilbertModularForms.Geometry.Engine.RMGeometricPackageAssembler
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelMuNGAGABridge
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext

/-!
# Shimura Rationality: `HMFClause1Prop` (`hClause1_ge2`) and `HMFDiamondRatProp` (`hDiaRat_ge2`)

Connects GAGA (`ℂ ⊗[K] M_K ≃ ModularForms k (K1 𝔫)`) and `Gal(K/ℚ)`-equivariant algebraic
models (`M_K = K ⊗[𝓞 K] L`) over a Galois number field `K / ℚ` (e.g. `K = ℚ(ζ_m)` or `K = ℚ`)
with `RMFlatBridgeAndShimura` to prove:
1. `clause1_of_galoisModelData` (`HMFClause1Prop F` / `hClause1_ge2` for `2 ≤ [F : ℚ]`), via
   `RMFlatBridgeAndShimura.integralLatticeFull_and_cuspFormsOver_of_galois_model`;
2. `diamondRat_of_galoisModelData` (`HMFDiamondRatProp F` / `hDiaRat_ge2` for `2 ≤ [F : ℚ]`), via
   `RMFlatBridgeAndShimura.exists_descent_of_qExp_in_field` and Galois fixed-field descent
   `IntermediateField.fixedField ⊤ = ⊥`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Galois-equivariant algebraic model + GAGA package at `(F, P, k, 𝔫)` over a Galois number
field `K / ℚ` (including `K = ℚ` or cyclotomic `K = ℚ(ζ_m)`). -/
structure RMShimuraGaloisModelData (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) : Type 2 where
  K : Type
  [instFieldK : Field K]
  [instNFK : NumberField K]
  [instGaloisK : IsGalois ℚ K]
  [instAlgKC : Algebra K ℂ]
  L : Type
  [instAddL : AddCommGroup L]
  [instModL : Module (𝓞 K) L]
  qL : L →ₗ[𝓞 K] QExpansion F K
  hbdd_L : ∀ l : L, ∃ d : ℤ, d ≠ 0 ∧
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).1 𝔪) ∧
    (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * (qL l).2 cl)
  qM : (K ⊗[𝓞 K] L) →ₗ[K] QExpansion F K
  hqM : ∀ (c : K) (l : L), qM (c ⊗ₜ[𝓞 K] l) = c • qL l
  hqM_inj : Function.Injective qM
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module K C]
  cM : (K ⊗[𝓞 K] L) →ₗ[K] C
  an : (ℂ ⊗[K] (K ⊗[𝓞 K] L)) →ₗ[ℂ] ModularForms (F := F) k (K1 𝔫)
  han_surj : Function.Surjective an
  han_qExp : ∀ (c : ℂ) (m : K ⊗[𝓞 K] L),
    qExp P k (an (c ⊗ₜ[K] m)).1 = c • QExpansion.map (algebraMap K ℂ) (qM m)
  han_cusp : ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] L),
    (an z).1 ∈ CuspForms k (K1 𝔫) → LinearMap.lTensor ℂ cM z = 0
  hker_cusp : ∀ m ∈ cM.ker, (an (1 ⊗ₜ[K] m)).1 ∈ CuspForms k (K1 𝔫)
  diaK : idealsPrimeTo (narrowRayModulus 𝔫) → (K ⊗[𝓞 K] L) →ₗ[K] (K ⊗[𝓞 K] L)
  han_diamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (m : K ⊗[𝓞 K] L),
    diamond 𝔫 𝔞 (an (1 ⊗ₜ[K] m)).1 = (an (1 ⊗ₜ[K] diaK 𝔞 m)).1
  galAct : Gal(K/ℚ) → (K ⊗[𝓞 K] L) → (K ⊗[𝓞 K] L)
  galAct_qExp : ∀ (σ : Gal(K/ℚ)) (m : K ⊗[𝓞 K] L),
    qM (galAct σ m) = QExpansion.map σ.toRingEquiv.toRingHom (qM m)
  galAct_cusp : ∀ (σ : Gal(K/ℚ)) (m : K ⊗[𝓞 K] L), m ∈ cM.ker → galAct σ m ∈ cM.ker
  galAct_diamond : ∀ (σ : Gal(K/ℚ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (m : K ⊗[𝓞 K] L),
    diaK 𝔞 (galAct σ m) = galAct σ (diaK 𝔞 m)

attribute [instance] RMShimuraGaloisModelData.instFieldK RMShimuraGaloisModelData.instNFK
  RMShimuraGaloisModelData.instGaloisK RMShimuraGaloisModelData.instAlgKC
  RMShimuraGaloisModelData.instAddL RMShimuraGaloisModelData.instModL
  RMShimuraGaloisModelData.instAddC RMShimuraGaloisModelData.instModC

/-- **`S10` Clause 1 (`hClause1_ge2` at fixed `P, k, 𝔫`):** any `RMShimuraGaloisModelData` yields
`IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ`. -/
theorem clause1_of_galoisModelData {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (G : RMShimuraGaloisModelData F P k 𝔫) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  refine integralLatticeFull_and_cuspFormsOver_of_galois_model P k 𝔫 G.qL G.hbdd_L G.qM G.hqM
    G.cM G.an G.han_surj G.han_qExp G.han_cusp ?_ ?_
  · intro m σ
    refine ⟨⟨(G.an (1 ⊗ₜ[G.K] G.galAct σ m)).1,
      ModularForms_le_holomorphic k (K1 𝔫) (G.an (1 ⊗ₜ[G.K] G.galAct σ m)).2⟩,
      (G.an (1 ⊗ₜ[G.K] G.galAct σ m)).2, ?_⟩
    change qExp P k (G.an (1 ⊗ₜ[G.K] G.galAct σ m)).1 = _
    rw [G.han_qExp 1 (G.galAct σ m), one_smul, G.galAct_qExp σ m, ← QExpansion.map_comp]
  · intro m hm σ
    have hc := G.hker_cusp (G.galAct σ m) (G.galAct_cusp σ m hm)
    refine ⟨⟨(G.an (1 ⊗ₜ[G.K] G.galAct σ m)).1,
      ModularForms_le_holomorphic k (K1 𝔫) (CuspForms_le_ModularForms k (K1 𝔫) hc)⟩, hc, ?_⟩
    change qExp P k (G.an (1 ⊗ₜ[G.K] G.galAct σ m)).1 = _
    rw [G.han_qExp 1 (G.galAct σ m), one_smul, G.galAct_qExp σ m, ← QExpansion.map_comp]

private theorem qExp_descend_to_rat_of_galois_invariant {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (q : QExpansion F K)
    (hq : ∀ σ : Gal(K/ℚ), QExpansion.map σ.toRingEquiv.toRingHom q = q) :
    ∃ q₀ : QExpansion F ℚ, QExpansion.map (algebraMap ℚ K) q₀ = q := by
  have hmem : ∀ x : K, (∀ σ : Gal(K/ℚ), σ x = x) → ∃ r : ℚ, algebraMap ℚ K r = x := fun x hx ↦
    IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr hx)
  have h1 : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ r : ℚ, algebraMap ℚ K r = q.1 𝔪 := fun 𝔪 ↦
    hmem (q.1 𝔪) fun σ ↦ congrArg (fun e : QExpansion F K ↦ e.1 𝔪) (hq σ)
  have h2 : ∀ cl : NarrowClassGroup F, ∃ r : ℚ, algebraMap ℚ K r = q.2 cl := fun cl ↦
    hmem (q.2 cl) fun σ ↦ congrArg (fun e : QExpansion F K ↦ e.2 cl) (hq σ)
  choose q1 hq1 using h1
  choose q2 hq2 using h2
  exact ⟨(q1, q2), Prod.ext (funext hq1) (funext hq2)⟩

/-- **`S10` Diamond Rationality (`hDiaRat_ge2` at fixed `P, k, 𝔫`):** if `f ∈ CuspForms k (K1 𝔫)`
has `ℤ`-integral `q`-expansion, `exists_descent_of_qExp_in_field` + Galois fixed-field descent
imply `qExp P k (diamond 𝔫 𝔞 f)` is `ℚ`-rational. -/
theorem diamondRat_of_galoisModelData {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (G : RMShimuraGaloisModelData F P k 𝔫)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) :
    ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f) := by
  obtain ⟨c, hc_eq⟩ := hc
  obtain ⟨z, hz⟩ := G.han_surj ⟨f, hf.1⟩
  let qK : QExpansion F G.K := QExpansion.map (Int.castRingHom G.K) c
  let qC : (ℂ ⊗[G.K] (G.K ⊗[𝓞 G.K] G.L)) →ₗ[ℂ] QExpansion F ℂ :=
    { toFun := fun w ↦ qExp P k (G.an w).1
      map_add' := fun w₁ w₂ ↦ by
        have h1 : (G.an (w₁ + w₂)).1 = (G.an w₁).1 + (G.an w₂).1 := by
          rw [map_add]; rfl
        rw [h1]
        exact (qExpLinear P k).map_add
          ⟨(G.an w₁).1, ModularForms_le_holomorphic k (K1 𝔫) (G.an w₁).2⟩
          ⟨(G.an w₂).1, ModularForms_le_holomorphic k (K1 𝔫) (G.an w₂).2⟩
      map_smul' := fun a w ↦ by
        have h1 : (G.an (a • w)).1 = a • (G.an w).1 := by
          rw [map_smul]; rfl
        rw [h1]
        exact (qExpLinear P k).map_smul a
          ⟨(G.an w).1, ModularForms_le_holomorphic k (K1 𝔫) (G.an w).2⟩ }
  have hqC : ∀ (a : ℂ) (m : G.K ⊗[𝓞 G.K] G.L),
      qC (a ⊗ₜ[G.K] m) = a • QExpansion.map (algebraMap G.K ℂ) (G.qM m) :=
    G.han_qExp
  have hq_eq : qC z = QExpansion.map (algebraMap G.K ℂ) qK := by
    have hcomp : (algebraMap G.K ℂ).comp (Int.castRingHom G.K) = Int.castRingHom ℂ := by
      ext; simp
    have hz1 : qC z = qExp P k f := by simp [qC, hz]
    rw [hz1, ← hc_eq, ← QExpansion.map_comp, hcomp]
  obtain ⟨m, ⟨hm_tmul, hm_q⟩, -⟩ := exists_descent_of_qExp_in_field G.qM G.hqM_inj qC hqC hq_eq
  have hf_eq : f = (G.an (1 ⊗ₜ[G.K] m)).1 := by
    rw [hm_tmul, hz]
  have hgal_m : ∀ σ : Gal(G.K/ℚ), G.galAct σ m = m := fun σ ↦ by
    apply G.hqM_inj
    rw [G.galAct_qExp σ m, hm_q, ← QExpansion.map_comp]
    have hcomp : σ.toRingEquiv.toRingHom.comp (Int.castRingHom G.K) = Int.castRingHom G.K := by
      ext; simp
    rw [hcomp]
  have hgal_dia : ∀ σ : Gal(G.K/ℚ),
      QExpansion.map σ.toRingEquiv.toRingHom (G.qM (G.diaK 𝔞 m)) = G.qM (G.diaK 𝔞 m) := fun σ ↦ by
    rw [← G.galAct_qExp σ (G.diaK 𝔞 m), ← G.galAct_diamond σ 𝔞 m, hgal_m σ]
  obtain ⟨q₀, hq₀⟩ := qExp_descend_to_rat_of_galois_invariant (G.qM (G.diaK 𝔞 m)) hgal_dia
  refine ⟨q₀, ?_⟩
  rw [hf_eq, G.han_diamond 𝔞 m]
  have h1 := G.han_qExp 1 (G.diaK 𝔞 m)
  rw [one_smul] at h1
  rw [h1, ← hq₀, ← QExpansion.map_comp, IsScalarTower.algebraMap_eq ℚ G.K ℂ]

/-- Discharge both `HMFClause1Prop F` and `HMFDiamondRatProp F` for `2 ≤ Module.finrank ℚ F` from
Galois-equivariant algebraic GAGA models `RMShimuraGaloisModelData F P k 𝔫`. -/
theorem clause1_and_diamondRat_of_galoisModelData {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (hG : ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ 𝔫 : (Ideal (𝓞 F))⁰,
      RMShimuraGaloisModelData F P k 𝔫) :
    HMFClause1Prop F ∧ HMFDiamondRatProp F :=
  ⟨fun P k hk 𝔫 ↦ clause1_of_galoisModelData (hG P k hk 𝔫),
   fun P k hk 𝔫 𝔞 _ hf hc ↦ diamondRat_of_galoisModelData (hG P k hk 𝔫) 𝔞 hf hc⟩

end Lib.HilbertModularForms.Geometry.Engine
