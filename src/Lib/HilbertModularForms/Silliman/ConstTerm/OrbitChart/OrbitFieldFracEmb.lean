module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicFracAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Complex Meromorphic Embeddings of `K(orbitK1Scheme)` (`OrbitFieldFracEmb`)

Embeds `K(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))` into `Frac(HolomorphicHalfSpaceRing F)` via
`OrbitK1QExpData.hqExp_eval_W` (`orbitK1ChartToFracℂ`, `orbitK1ToFracℂ`), compatibly with
`orbitK1ConstHom` (`orbitK1ToFracℂ_comp_constHom`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section OrbitK1Emb

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def stdBaseG (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : GL (Fin 2) F := (orbitElem M 𝔫 c₀ 1 1)⁻¹

lemma stdBaseG_mem_GL2Plus (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : stdBaseG M 𝔫 c₀ ∈ GL2Plus F :=
  inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ 1 1)

def stdBaseCP (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitCuspParams M 𝔫 c₀ (stdBaseG M 𝔫 c₀) :=
  (exists_orbitCuspParams M 𝔫 c₀ fun k ↦ isPUnramCuspMat_orbitElem_mul_inv M 𝔫 c₀ k (1, 1)).some

def stdBaseQD (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitK1QExpData M 𝔫 c₀ (stdBaseCP M 𝔫 c₀) :=
  (exists_orbitK1QExpData M 𝔫 c₀ (stdBaseG_mem_GL2Plus M 𝔫 c₀) (stdBaseCP M 𝔫 c₀)).some

theorem exists_hol_pair_of_section {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams M 𝔫 c₀ g} (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) :
    ∃ fN fD : HolomorphicHalfSpaceRing F, fD ≠ 0 ∧
      ∀ τ : HilbertHalfSpace F,
        LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left qd.ch.W_K1 →
        fD.1 τ ≠ 0 ∧ fN.1 τ = fD.1 τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left := by
  obtain ⟨N, D, -, -, -, -, fN, fD, hfN, hfD, hev⟩ := qd.hqExp_eval_W b
  let gN := gl2SmulHol (inv_mem hg) ⟨fN, differentiableOn_of_isConvergentQSeries hfN⟩
  let gD := gl2SmulHol (inv_mem hg) ⟨fD, differentiableOn_of_isConvergentQSeries hfD⟩
  have hlands : ∀ τ, LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left qd.ch.W_K1 →
      gD.1 τ ≠ 0 ∧ gN.1 τ = gD.1 τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left := by
    intro τ hτ
    have h1 := hev (g⁻¹ • τ) (by rwa [← gl2_mul_smul, mul_inv_cancel, one_smul])
    simpa only [gN, gD, gl2SmulHol, RingEquiv.coe_mk, Equiv.coe_fn_mk, ← gl2_mul_smul,
      mul_inv_cancel, one_smul] using h1
  exact ⟨gN, gD, fun h0 ↦ (hlands qd.ch.τ₀ qd.ch.hW_K1_pt).1 (by rw [h0]; rfl), hlands⟩

theorem chartHolPair (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1)) :
    ∃ fN fD : HolomorphicHalfSpaceRing F, fD ≠ 0 ∧
      ∀ τ : HilbertHalfSpace F,
        LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left (stdBaseQD M 𝔫 c₀).ch.W_K1 →
        fD.1 τ ≠ 0 ∧ fN.1 τ = fD.1 τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left :=
  exists_hol_pair_of_section (stdBaseG_mem_GL2Plus M 𝔫 c₀) (stdBaseQD M 𝔫 c₀) b

def chartHolNum (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1)) :
    HolomorphicHalfSpaceRing F := (chartHolPair M 𝔫 c₀ b).choose

def chartHolDen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1)) :
    HolomorphicHalfSpaceRing F := (chartHolPair M 𝔫 c₀ b).choose_spec.choose

theorem chartHolDen_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1)) :
    chartHolDen M 𝔫 c₀ b ≠ 0 := (chartHolPair M 𝔫 c₀ b).choose_spec.choose_spec.1

theorem chartHol_eval (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1))
    (τ : HilbertHalfSpace F)
    (hτ : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left (stdBaseQD M 𝔫 c₀).ch.W_K1) :
    (chartHolDen M 𝔫 c₀ b).1 τ ≠ 0 ∧
      (chartHolNum M 𝔫 c₀ b).1 τ = (chartHolDen M 𝔫 c₀ b).1 τ *
        ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left :=
  (chartHolPair M 𝔫 c₀ b).choose_spec.choose_spec.2 τ hτ

/-- Chart-level meromorphic embedding `Γ(orbitK1Scheme, W_K1) →+* Frac(HolomorphicHalfSpaceRing F)`. -/
def orbitK1ChartToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1) →+*
      FractionRing (HolomorphicHalfSpaceRing F) :=
  let qd := stdBaseQD M 𝔫 c₀
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  let fN := chartHolNum M 𝔫 c₀
  let fD := chartHolDen M 𝔫 c₀
  have hfD_ne (b) : ιH (fD b) ≠ 0 :=
    (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr (chartHolDen_ne_zero M 𝔫 c₀ b)
  have hev := chartHol_eval M 𝔫 c₀
  have huniq : ∀ (a₁ d₁ a₂ d₂ : HolomorphicHalfSpaceRing F), d₁ ≠ 0 → d₂ ≠ 0 →
      (∀ τ, LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left qd.ch.W_K1 →
        a₁.1 τ * d₂.1 τ = a₂.1 τ * d₁.1 τ) →
      ιH a₁ / ιH d₁ = ιH a₂ / ιH d₂ := fun a₁ d₁ a₂ d₂ hd₁ hd₂ hτ ↦ by
    rw [div_eq_div_iff ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hd₁)
      ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hd₂), ← ιH.map_mul, ← ιH.map_mul]
    congr 1; rw [← sub_eq_zero]
    refine holomorphic_eq_zero_of_nhd (τ₀ := qd.ch.τ₀) ?_
    filter_upwards [qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt] with z hz
    exact sub_eq_zero.mpr (hτ _ hz)
  { toFun := fun b ↦ ιH (chartHolNum M 𝔫 c₀ b) / ιH (chartHolDen M 𝔫 c₀ b)
    map_one' := by
      rw [← div_one (1 : FractionRing (HolomorphicHalfSpaceRing F)), ← ιH.map_one]
      exact huniq _ _ 1 1 (chartHolDen_ne_zero M 𝔫 c₀ 1) one_ne_zero fun τ hτ ↦ by
        have h := (hev 1 τ hτ).2
        have h1 : ofSection (1 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) (.of ℂ)
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left = 1 := by
          rw [show (1 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) = qd.ch.π_K1 1 from
            qd.ch.π_K1.map_one.symm, qd.ch.hπ_K1_eval_one τ hτ 1, MvPolynomial.eval₂_one]
        rw [h1] at h; simpa using h
    map_mul' := fun b₁ b₂ ↦ by
      rw [div_mul_div_comm, ← ιH.map_mul, ← ιH.map_mul]
      exact huniq _ _ (fN b₁ * fN b₂) (fD b₁ * fD b₂) (chartHolDen_ne_zero M 𝔫 c₀ (b₁ * b₂))
        (mul_ne_zero (chartHolDen_ne_zero M 𝔫 c₀ b₁) (chartHolDen_ne_zero M 𝔫 c₀ b₂)) fun τ hτ ↦ by
          obtain ⟨Q₁, rfl⟩ := qd.ch.hπ_K1_surj b₁; obtain ⟨Q₂, rfl⟩ := qd.ch.hπ_K1_surj b₂
          have h12 := (hev (qd.ch.π_K1 (Q₁ * Q₂)) τ hτ).2
          have h1 := (hev (qd.ch.π_K1 Q₁) τ hτ).2; have h2 := (hev (qd.ch.π_K1 Q₂) τ hτ).2
          rw [qd.ch.hπ_K1_eval_one τ hτ (Q₁ * Q₂), MvPolynomial.eval₂_mul] at h12
          rw [qd.ch.hπ_K1_eval_one τ hτ Q₁] at h1
          rw [qd.ch.hπ_K1_eval_one τ hτ Q₂] at h2
          dsimp only [fN, fD]; rw [← qd.ch.π_K1.map_mul]
          change (chartHolNum M 𝔫 c₀ (qd.ch.π_K1 (Q₁ * Q₂))).1 τ *
              ((chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₁)).1 τ * (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₂)).1 τ) =
            ((chartHolNum M 𝔫 c₀ (qd.ch.π_K1 Q₁)).1 τ * (chartHolNum M 𝔫 c₀ (qd.ch.π_K1 Q₂)).1 τ) *
              (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 (Q₁ * Q₂))).1 τ
          rw [h12, h1, h2]; ring
    map_zero' := by
      rw [← zero_div (1 : FractionRing (HolomorphicHalfSpaceRing F)), ← ιH.map_zero, ← ιH.map_one]
      exact huniq _ _ 0 1 (chartHolDen_ne_zero M 𝔫 c₀ 0) one_ne_zero fun τ hτ ↦ by
        have h := (hev 0 τ hτ).2
        have h0 : ofSection (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) (.of ℂ)
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left = 0 := by
          rw [show (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) = qd.ch.π_K1 0 from
            qd.ch.π_K1.map_zero.symm, qd.ch.hπ_K1_eval_one τ hτ 0, MvPolynomial.eval₂_zero]
        rw [h0] at h; simpa using h
    map_add' := fun b₁ b₂ ↦ by
      rw [div_add_div _ _ (hfD_ne b₁) (hfD_ne b₂), ← ιH.map_mul, ← ιH.map_mul, ← ιH.map_add, ← ιH.map_mul]
      exact huniq _ _ (fN b₁ * fD b₂ + fD b₁ * fN b₂) (fD b₁ * fD b₂)
        (chartHolDen_ne_zero M 𝔫 c₀ (b₁ + b₂))
        (mul_ne_zero (chartHolDen_ne_zero M 𝔫 c₀ b₁) (chartHolDen_ne_zero M 𝔫 c₀ b₂)) fun τ hτ ↦ by
          obtain ⟨Q₁, rfl⟩ := qd.ch.hπ_K1_surj b₁; obtain ⟨Q₂, rfl⟩ := qd.ch.hπ_K1_surj b₂
          have h12 := (hev (qd.ch.π_K1 (Q₁ + Q₂)) τ hτ).2
          have h1 := (hev (qd.ch.π_K1 Q₁) τ hτ).2; have h2 := (hev (qd.ch.π_K1 Q₂) τ hτ).2
          rw [qd.ch.hπ_K1_eval_one τ hτ (Q₁ + Q₂), MvPolynomial.eval₂_add] at h12
          rw [qd.ch.hπ_K1_eval_one τ hτ Q₁] at h1
          rw [qd.ch.hπ_K1_eval_one τ hτ Q₂] at h2
          dsimp only [fN, fD]; rw [← qd.ch.π_K1.map_add]
          change (chartHolNum M 𝔫 c₀ (qd.ch.π_K1 (Q₁ + Q₂))).1 τ *
              ((chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₁)).1 τ * (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₂)).1 τ) =
            ((chartHolNum M 𝔫 c₀ (qd.ch.π_K1 Q₁)).1 τ * (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₂)).1 τ +
              (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 Q₁)).1 τ * (chartHolNum M 𝔫 c₀ (qd.ch.π_K1 Q₂)).1 τ) *
              (chartHolDen M 𝔫 c₀ (qd.ch.π_K1 (Q₁ + Q₂))).1 τ
          rw [h12, h1, h2]; ring }

theorem orbitK1ChartToFracℂ_eval (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1))
    {fN fD : HolomorphicHalfSpaceRing F} (hfD : fD ≠ 0)
    (heq : orbitK1ChartToFracℂ M 𝔫 c₀ b =
      algebraMap (HolomorphicHalfSpaceRing F) _ fN / algebraMap (HolomorphicHalfSpaceRing F) _ fD)
    (τ : HilbertHalfSpace F)
    (hτ : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left (stdBaseQD M 𝔫 c₀).ch.W_K1) :
    fN.1 τ = fD.1 τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left := by
  have hτ_g := chartHol_eval M 𝔫 c₀ b τ hτ
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  have hdiv : ιH (chartHolNum M 𝔫 c₀ b) / ιH (chartHolDen M 𝔫 c₀ b) = ιH fN / ιH fD := heq
  rw [div_eq_div_iff ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr (chartHolDen_ne_zero M 𝔫 c₀ b))
      ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hfD), ← ιH.map_mul, ← ιH.map_mul] at hdiv
  have hpt : (chartHolNum M 𝔫 c₀ b).1 τ * fD.1 τ = fN.1 τ * (chartHolDen M 𝔫 c₀ b).1 τ :=
    congrFun (congrArg Subtype.val (IsFractionRing.injective _ _ hdiv)) τ
  rw [hτ_g.2] at hpt; exact mul_left_cancel₀ hτ_g.1 (by linear_combination -hpt)

theorem orbitK1ChartToFracℂ_injective (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Function.Injective (orbitK1ChartToFracℂ M 𝔫 c₀) := by
  let qd := stdBaseQD M 𝔫 c₀; let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : NeZero (stdBaseCP M 𝔫 c₀).D := ⟨(stdBaseCP M 𝔫 c₀).hD_pos.ne'⟩
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  rw [injective_iff_map_eq_zero]; intro b hb
  obtain ⟨N, D, -, -, -, hqE, fN, fD, hfN, -, hev⟩ := qd.hqExp_eval_W b
  have hb0 : orbitK1ChartToFracℂ M 𝔫 c₀ b =
      algebraMap (HolomorphicHalfSpaceRing F) _ 0 / algebraMap (HolomorphicHalfSpaceRing F) _ 1 := by
    rw [hb, map_zero, zero_div]
  have hfN0 : ∀ τ, LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (stdBaseG M 𝔫 c₀ • τ)).left qd.ch.W_K1 →
      fN τ = 0 := fun τ hτ ↦ by
    have h1 := orbitK1ChartToFracℂ_eval M 𝔫 c₀ b one_ne_zero hb0 (stdBaseG M 𝔫 c₀ • τ) hτ
    have hof0 : ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (stdBaseG M 𝔫 c₀ • τ)).left = 0 := by
      simpa using h1.symm
    rw [(hev τ hτ).2, hof0, mul_zero]
  let τ₁ := (stdBaseG M 𝔫 c₀)⁻¹ • qd.ch.τ₀
  have hN0 : N = 0 := by
    refine formalQSeries_eq_zero_of_isConvergentQSeries_nhd (τ₀ := τ₁)
      (bigCycToComplex M 𝔫 (stdBaseCP M 𝔫 c₀).D (stdBaseCP M 𝔫 c₀).hD_div).injective hfN ?_
    obtain ⟨hd, _⟩ := differentiableOn_gl2Smul_map (stdBaseG_mem_GL2Plus M 𝔫 c₀)
    have hcont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦ fun w ↦
        ((stdBaseG M 𝔫 c₀ • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ)) (fun w ↦ (τ₁ w : ℂ)) :=
      (hd.continuousOn _ fun w ↦ (τ₁ w).im_pos).continuousAt (isOpen_halfSpaceSet.mem_nhds fun w ↦ (τ₁ w).im_pos)
    have hgt1 : (fun w ↦ ((stdBaseG M 𝔫 c₀ • (fun v ↦ UpperHalfPlane.ofComplex ((τ₁ v : ℂ)))) w : ℂ)) =
        fun w ↦ (qd.ch.τ₀ w : ℂ) := by
      funext w
      have h1 : (fun v ↦ UpperHalfPlane.ofComplex ((τ₁ v : ℂ))) = τ₁ :=
        funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ v).im_pos
      rw [h1]; dsimp only [τ₁]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    filter_upwards [hcont.tendsto.eventually (hgt1.symm ▸ qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt)] with z hz
    have heqτ : (fun w ↦ UpperHalfPlane.ofComplex (((stdBaseG M 𝔫 c₀ •
        (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ))) =
        stdBaseG M 𝔫 c₀ • (fun v ↦ UpperHalfPlane.ofComplex (z v)) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
    rw [heqτ] at hz; exact hfN0 _ hz
  exact U'.germToFunctionField_injective qd.ch.W_K1 (qd.qExp.injective
    ((hqE.trans (by rw [hN0, map_zero, zero_div])).trans
      ((congrArg qd.qExp (map_zero (U'.germToFunctionField qd.ch.W_K1).hom)).trans (map_zero qd.qExp)).symm))

/-- Field embedding `K(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) →+* Frac(HolomorphicHalfSpaceRing F)`. -/
def orbitK1ToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →+* FractionRing (HolomorphicHalfSpaceRing F) :=
  let qd := stdBaseQD M 𝔫 c₀; let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  letI : IsDomain Γ(U', qd.ch.W_K1) :=
    Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
  letI : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  letI : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  IsLocalization.lift (M := (Γ(U', qd.ch.W_K1))⁰) (g := orbitK1ChartToFracℂ M 𝔫 c₀) fun y ↦
    ((map_ne_zero_iff _ (orbitK1ChartToFracℂ_injective M 𝔫 c₀)).mpr (nonZeroDivisors.ne_zero y.2)).isUnit

theorem orbitK1ToFracℂ_germ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), (stdBaseQD M 𝔫 c₀).ch.W_K1)) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Nonempty (stdBaseQD M 𝔫 c₀).ch.W_K1 :=
      ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (stdBaseQD M 𝔫 c₀).ch.τ₀).left (IsLocalRing.closedPoint ℂ),
        (stdBaseQD M 𝔫 c₀).ch.hW_K1_pt trivial⟩⟩
    orbitK1ToFracℂ M 𝔫 c₀ ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField (stdBaseQD M 𝔫 c₀).ch.W_K1 b) =
      orbitK1ChartToFracℂ M 𝔫 c₀ b := by
  let qd := stdBaseQD M 𝔫 c₀; let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let : IsDomain Γ(U', qd.ch.W_K1) :=
    Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
  let : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  let : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  exact IsLocalization.lift_eq _ b

theorem orbitK1ToFracℂ_comp_constHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (k : M.KGlob) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    orbitK1ToFracℂ M 𝔫 c₀ (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k) =
      algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (orbitKGlobToComplex M k) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let qd := stdBaseQD M 𝔫 c₀
  let : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  have hO (o : M.OGlob) : orbitK1ToFracℂ M 𝔫 c₀ (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) (algebraMap M.OGlob M.KGlob o)) =
      algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (M.ιO o) := by
    have hconst : orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) (algebraMap M.OGlob M.KGlob o) =
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1 (qd.ch.π_K1 (MvPolynomial.C o)) := by
      rw [orbitK1ConstHom, schemeConstFieldHom_algebraMap, qd.ch.hπ_K1_C o]; dsimp only [schemeConstRingHom]
      exact (ConcreteCategory.congr_hom ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.germ_res
        (homOfLE le_top) (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem qd.ch.W_K1)) _).symm
    rw [hconst, orbitK1ToFracℂ_germ]
    let fN := chartHolNum M 𝔫 c₀ (qd.ch.π_K1 (MvPolynomial.C o))
    let fD := chartHolDen M 𝔫 c₀ (qd.ch.π_K1 (MvPolynomial.C o))
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    have hval : orbitK1ChartToFracℂ M 𝔫 c₀ (qd.ch.π_K1 (MvPolynomial.C o)) = ιH fN / ιH fD := rfl
    rw [hval, show algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (M.ιO o) =
        ιH (algebraMap ℂ (HolomorphicHalfSpaceRing F) (M.ιO o)) / ιH 1 from by
          rw [ιH.map_one, div_one]; rfl]
    rw [div_eq_div_iff ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr
        (chartHolDen_ne_zero M 𝔫 c₀ _)) (by rw [ιH.map_one]; exact one_ne_zero),
      ← ιH.map_mul, ← ιH.map_mul]; congr 1; rw [← sub_eq_zero]
    refine holomorphic_eq_zero_of_nhd (τ₀ := qd.ch.τ₀) ?_
    filter_upwards [qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt] with z hz
    have hev := (chartHol_eval M 𝔫 c₀ (qd.ch.π_K1 (MvPolynomial.C o)) _ hz).2
    rw [qd.ch.hπ_K1_eval_one _ hz (MvPolynomial.C o), MvPolynomial.eval₂_C] at hev
    exact sub_eq_zero.mpr (by simpa [mul_comm] using hev)
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.mk'_surjective (M.OGlob)⁰ k
  have hmk : k = algebraMap M.OGlob M.KGlob a / algebraMap M.OGlob M.KGlob b.1 := by
    rw [← hb]; exact IsFractionRing.mk'_eq_div b
  have hK (x : M.OGlob) : orbitKGlobToComplex M (algebraMap M.OGlob M.KGlob x) = M.ιO x :=
    IsLocalization.lift_eq _ x
  rw [hmk, map_div₀, map_div₀, map_div₀, map_div₀, hO a, hO b.1, hK a, hK b.1]

end OrbitK1Emb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
