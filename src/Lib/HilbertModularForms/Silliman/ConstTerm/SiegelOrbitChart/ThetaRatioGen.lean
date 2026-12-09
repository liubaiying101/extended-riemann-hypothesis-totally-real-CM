module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGenAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# `Γ_core`-Modular Forms for `OrbitK1GenIdx` (`ThetaRatioGen`)

Constructs `OrbitK1ModFormData` (weight `4 * weightMult idx` `ClassicalModularForm Γ_core` pairs
`(numFn idx, denFn idx)` with convergent `q`-series `(numS idx, denS idx)` in
`FormalQSeries F cp.M_big ℂ`), and proves `qExp_gen_eq_modFormFrac`: `bigCycToComplex` of
`td.qExp (germ (ch.π_K1 (X idx)))` equals `numS idx / denS idx`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section OrbitK1ModForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Modular-form generators and `ℂ`-valued convergent `q`-series matching `OrbitK1GenIdx`. -/
structure OrbitK1ModFormData (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀)
    {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F) where
  weightMult : OrbitK1GenIdx U.G 𝔫 c₀ → ℕ
  numS : OrbitK1GenIdx U.G 𝔫 c₀ → FormalQSeries F cp.M_big ℂ
  denS : OrbitK1GenIdx U.G 𝔫 c₀ → FormalQSeries F cp.M_big ℂ
  numFn : OrbitK1GenIdx U.G 𝔫 c₀ → HilbertHalfSpace F → ℂ
  denFn : OrbitK1GenIdx U.G 𝔫 c₀ → HilbertHalfSpace F → ℂ
  hnum_mod : ∀ idx, ClassicalModularForm (GammaPrincipal P M_core c_star)
    ((4 * weightMult idx : ℕ) : ℤ) (numFn idx)
  hden_mod : ∀ idx, ClassicalModularForm (GammaPrincipal P M_core c_star)
    ((4 * weightMult idx : ℕ) : ℤ) (denFn idx)
  hden_ne : ∀ idx, denFn idx ≠ 0
  hdenS_ne : ∀ idx, denS idx ≠ 0
  hnum_conv : ∀ idx, IsConvergentQSeries (numS idx) (numFn idx)
  hden_conv : ∀ idx, IsConvergentQSeries (denS idx) (denFn idx)
  heval : ∀ idx (τ : HilbertHalfSpace F),
    LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left ch.W_K1 →
    denFn idx τ ≠ 0 ∧ numFn idx τ = denFn idx τ * orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ) idx

private def genWeightMult (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀) : OrbitK1GenIdx U.G 𝔫 c₀ → ℕ
  | .ab j _ => Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2))
  | .abInv j => (ch.uab j).P_r.totalDegree * Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2))
  | .tors _ _ _ => 1

private def genFgProdS (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)]
    (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ j.2) → OrbitT U.G (orbitClass 𝔫 c₀ j.2)) :
    FormalQSeries F cp.M_big ℂ := ∏ ω, levSeriesℂ U 𝔫 c₀ cp j ω (fg ω)

private def genFgProdF (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ j.2) → OrbitT U.G (orbitClass 𝔫 c₀ j.2))
    (τ : HilbertHalfSpace F) : ℂ := ∏ ω, levFnℂ U 𝔫 c₀ cp j ω (fg ω) τ

private def genNumS (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀) {g_q : GL (Fin 2) F}
    (cp : OrbitCuspParams U.G 𝔫 c₀ g_q) [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)] :
    OrbitK1GenIdx U.G 𝔫 c₀ → FormalQSeries F cp.M_big ℂ
  | .ab j fg => genFgProdS U 𝔫 c₀ cp j fg * genFgProdS U 𝔫 c₀ cp j (ch.uab j).s₀ ^ 7
  | .abInv j => genFgProdS U 𝔫 c₀ cp j (ch.uab j).s₀ ^ (8 * (ch.uab j).P_r.totalDegree)
  | .tors j t s => torsSeriesℂ U 𝔫 c₀ cp j t s * torsSeriesℂ U 𝔫 c₀ cp j t (ch.tors j t).s₀ ^ 7

private def genDenS (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀) {g_q : GL (Fin 2) F}
    (cp : OrbitCuspParams U.G 𝔫 c₀ g_q) [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)] :
    OrbitK1GenIdx U.G 𝔫 c₀ → FormalQSeries F cp.M_big ℂ
  | .ab j _ => genFgProdS U 𝔫 c₀ cp j (ch.uab j).s₀ ^ 8
  | .abInv j => homogEval (FormalQSeries.constHom.comp U.G.ιO) (ch.uab j).P_r.totalDegree
      (genFgProdS U 𝔫 c₀ cp j (ch.uab j).s₀) (genFgProdS U 𝔫 c₀ cp j) (ch.uab j).P_r *
      genFgProdS U 𝔫 c₀ cp j (ch.uab j).s₀ ^ (7 * (ch.uab j).P_r.totalDegree)
  | .tors j t _ => torsSeriesℂ U 𝔫 c₀ cp j t (ch.tors j t).s₀ ^ 8

private def genNumFn (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀) {g_q : GL (Fin 2) F}
    (cp : OrbitCuspParams U.G 𝔫 c₀ g_q) : OrbitK1GenIdx U.G 𝔫 c₀ → HilbertHalfSpace F → ℂ
  | .ab j fg => fun τ ↦ genFgProdF U 𝔫 c₀ cp j fg τ * genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ ^ 7
  | .abInv j => fun τ ↦ genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ ^ (8 * (ch.uab j).P_r.totalDegree)
  | .tors j t s => fun τ ↦ torsFnℂ U 𝔫 c₀ cp j t s τ * torsFnℂ U 𝔫 c₀ cp j t (ch.tors j t).s₀ τ ^ 7

private def genDenFn (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀) {g_q : GL (Fin 2) F}
    (cp : OrbitCuspParams U.G 𝔫 c₀ g_q) : OrbitK1GenIdx U.G 𝔫 c₀ → HilbertHalfSpace F → ℂ
  | .ab j _ => fun τ ↦ genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ ^ 8
  | .abInv j => fun τ ↦ homogEval U.G.ιO (ch.uab j).P_r.totalDegree
      (genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ) (fun fg ↦ genFgProdF U 𝔫 c₀ cp j fg τ) (ch.uab j).P_r *
      genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ ^ (7 * (ch.uab j).P_r.totalDegree)
  | .tors j t _ => fun τ ↦ torsFnℂ U 𝔫 c₀ cp j t (ch.tors j t).s₀ τ ^ 8

private lemma automorphyFactor_four_mul (n : ℕ) (δ : GL (Fin 2) F) (τ : HilbertHalfSpace F)
    {lam : ℂ} (ha : automorphyFactor 4 δ τ * lam ^ 8 = 1) :
    automorphyFactor ((4 * n : ℕ) : ℤ) δ τ * lam ^ (8 * n) = 1 := by
  rw [show ((4 * n : ℕ) : ℤ) = (n : ℤ) * 4 by push_cast; ring,
    automorphyFactor_nsmul, pow_mul, ← mul_pow, ha, one_pow]

private lemma mul_pair_pow_cancel {a b x y : ℂ} {m k n : ℕ}
    (hpow : b ^ m * b ^ (n * m) = b ^ (k * m)) (ha : a * b ^ (k * m) = 1) :
    a * ((b ^ m * x) * (b ^ m * y) ^ n) = x * y ^ n := by
  rw [mul_pow, ← pow_mul]; calc a * ((b ^ m * x) * (b ^ (m * n) * y ^ n))
      = (a * (b ^ m * b ^ (n * m))) * (x * y ^ n) := by rw [mul_comm n m]; ring
    _ = x * y ^ n := by rw [hpow, ha, one_mul]

private lemma mul_homog_pow_cancel {a b x y : ℂ} {m d : ℕ} (ha : a * b ^ (8 * (d * m)) = 1) :
    a * (((b ^ m) ^ d * x) * (b ^ m * y) ^ (7 * d)) = x * y ^ (7 * d) := by
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc a * ((b ^ (m * d) * x) * (b ^ (m * (7 * d)) * y ^ (7 * d)))
      = (a * (b ^ (m * d) * b ^ (m * (7 * d)))) * (x * y ^ (7 * d)) := by ring
    _ = (a * b ^ (8 * (d * m))) * (x * y ^ (7 * d)) := by
        rw [← pow_add, show m * d + m * (7 * d) = 8 * (d * m) by ring]
    _ = x * y ^ (7 * d) := by rw [ha, one_mul]

private lemma genFgProd_smul (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) {δ : GL (Fin 2) F} {τ : HilbertHalfSpace F} {lam : ℂ}
    (hlev : ∀ ω s, levFnℂ U 𝔫 c₀ cp j ω s (δ • τ) = lam * levFnℂ U 𝔫 c₀ cp j ω s τ)
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ j.2) → OrbitT U.G (orbitClass 𝔫 c₀ j.2)) :
    genFgProdF U 𝔫 c₀ cp j fg (δ • τ) =
      lam ^ Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2)) * genFgProdF U 𝔫 c₀ cp j fg τ := by
  dsimp only [genFgProdF]; simp_rw [hlev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma genPair_slash (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀)
    {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (hcore : ∀ δ ∈ GammaPrincipal P M_core c_star, ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
      (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)) * δ *
        (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q))⁻¹ ∈
          rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2)) 1
            (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2)))
    (idx : OrbitK1GenIdx U.G 𝔫 c₀) {δ : GL (Fin 2) F} (hδ : δ ∈ GammaPrincipal P M_core c_star) :
    slash ((4 * genWeightMult U 𝔫 c₀ ch idx : ℕ) : ℤ) δ (genNumFn U 𝔫 c₀ ch cp idx) =
      genNumFn U 𝔫 c₀ ch cp idx ∧
    slash ((4 * genWeightMult U 𝔫 c₀ ch idx : ℕ) : ℤ) δ (genDenFn U 𝔫 c₀ ch cp idx) =
      genDenFn U 𝔫 c₀ ch cp idx := by
  cases idx with
  | ab j fg =>
    constructor <;> ext τ <;> simp only [slash, genNumFn, genDenFn, genWeightMult]
    · obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [genFgProd_smul U 𝔫 c₀ cp j hlev fg, genFgProd_smul U 𝔫 c₀ cp j hlev (ch.uab j).s₀]
      exact mul_pair_pow_cancel (b := lam) (k := 8) (n := 7) (by rw [← pow_add]; congr 1; ring)
        (automorphyFactor_four_mul _ δ τ hlam8)
    · obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [genFgProd_smul U 𝔫 c₀ cp j hlev (ch.uab j).s₀, mul_pow, ← pow_mul, mul_comm _ 8, ← mul_assoc,
        automorphyFactor_four_mul _ δ τ hlam8, one_mul]
  | abInv j =>
    constructor <;> ext τ <;> simp only [slash, genNumFn, genDenFn, genWeightMult]
    · obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [genFgProd_smul U 𝔫 c₀ cp j hlev (ch.uab j).s₀, mul_pow, ← pow_mul,
        show Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2)) * (8 * (ch.uab j).P_r.totalDegree) =
          8 * ((ch.uab j).P_r.totalDegree * Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2))) by ring,
        ← mul_assoc, automorphyFactor_four_mul _ δ τ hlam8, one_mul]
    · obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      have hfg := fun f ↦ genFgProd_smul U 𝔫 c₀ cp j hlev f
      have hhom : homogEval U.G.ιO (ch.uab j).P_r.totalDegree
            (genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ (δ • τ))
            (fun f ↦ genFgProdF U 𝔫 c₀ cp j f (δ • τ)) (ch.uab j).P_r =
          (lam ^ Fintype.card (OrbitΩ U.G (orbitClass 𝔫 c₀ j.2))) ^ (ch.uab j).P_r.totalDegree *
            homogEval U.G.ιO (ch.uab j).P_r.totalDegree (genFgProdF U 𝔫 c₀ cp j (ch.uab j).s₀ τ)
              (fun f ↦ genFgProdF U 𝔫 c₀ cp j f τ) (ch.uab j).P_r := by
        simp_rw [hfg]; exact homogEval_smul U.G.ιO _ _ _ _ _ le_rfl
      rw [hhom, hfg (ch.uab j).s₀]
      exact mul_homog_pow_cancel (automorphyFactor_four_mul _ δ τ hlam8)
  | tors j t s =>
    constructor <;> ext τ <;> simp only [slash, genNumFn, genDenFn, genWeightMult]
    · obtain ⟨lam, -, hlam8, -, htors⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [htors, htors, Nat.mul_one, Nat.cast_ofNat]
      simpa only [pow_one] using mul_pair_pow_cancel (b := lam) (k := 8) (m := 1) (n := 7)
        (by ring) (by simpa only [Nat.mul_one] using hlam8)
    · obtain ⟨lam, -, hlam8, -, htors⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [htors, mul_pow, Nat.mul_one, Nat.cast_ofNat, ← mul_assoc, hlam8, one_mul]

private lemma gen_eval (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀)
    {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (idx : OrbitK1GenIdx U.G 𝔫 c₀) (τ : HilbertHalfSpace F)
    (hlands : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left ch.W_K1) :
    genDenFn U 𝔫 c₀ ch cp idx τ ≠ 0 ∧
      genNumFn U 𝔫 c₀ ch cp idx τ =
        genDenFn U 𝔫 c₀ ch cp idx τ * orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ) idx := by
  have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have h1 : LandsIn (((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left ≫
      (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom) ch.W_K1 := by rwa [hone, Category.comp_id]
  let γ' (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  have hcore := orbitK1Gen_eval_core U.G 𝔫 c₀ ch one_ne_zero 1 τ h1 γ'
    (fun k ↦ (cp.hγ'_pu k).1) cp.hγ'_00 (fun k ↦ by
      simpa only [γ', gl2_mul_smul] using e12Shift_fiber_invariance U.G 𝔫 (orbitClass 𝔫 c₀ k.2)
        (cp.hm_shift k) ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ))
  cases idx with
  | ab j fg =>
    have hc := hcore (.ab j fg); simp only [one_mul, γ'] at hc ⊢
    refine ⟨pow_ne_zero 8 hc.1, by dsimp only [genNumFn, genDenFn, genFgProdF, levFnℂ]; rw [hc.2]; ring⟩
  | abInv j =>
    have hc := hcore (.abInv j); have hcab := hcore (.ab j (ch.uab j).s₀)
    simp only [one_mul, γ'] at hc hcab ⊢
    refine ⟨mul_ne_zero hc.1 (pow_ne_zero _ hcab.1), by
      dsimp only [genNumFn, genDenFn, genFgProdF, levFnℂ]
      rw [show 8 * (ch.uab j).P_r.totalDegree = (ch.uab j).P_r.totalDegree +
          7 * (ch.uab j).P_r.totalDegree by ring, pow_add, hc.2]; ring⟩
  | tors j t s =>
    have hc := hcore (.tors j t s)
    simp only [one_mul, map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one, γ'] at hc
    refine ⟨pow_ne_zero 8 hc.1, by dsimp only [genNumFn, genDenFn, torsFnℂ]; rw [hc.2]; ring⟩

private lemma lev_conv_an (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    [Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)})] [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)] (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (ω s) :
    IsConvergentQSeries (levSeriesℂ U 𝔫 c₀ cp k ω s) (levFnℂ U 𝔫 c₀ cp k ω s) ∧
      AnalyticOnNhd ℂ (fun z ↦ levFnℂ U 𝔫 c₀ cp k ω s (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (halfSpaceSet F) :=
  ⟨isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (U.G.he _)
      odd_one (U.G.hr _) cp.hM0 cp.hMW _ _ s (cp.hMs k) (cp.hm_le k) (cp.hlev_hb k ω s)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 k 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.hlev_hc_cross k 1 ω s r₀) (cp.hlev_ha k ω s),
    fun _ hz ↦ analyticAt_bruhatLevelThetaFn (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (U.G.he _) _ _ _ s hz⟩

private lemma tors_conv_an (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    [Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)})] [Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W)] (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (t s) :
    IsConvergentQSeries (torsSeriesℂ U 𝔫 c₀ cp k t s) (torsFnℂ U 𝔫 c₀ cp k t s) ∧
      AnalyticOnNhd ℂ (fun z ↦ torsFnℂ U 𝔫 c₀ cp k t s (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (halfSpaceSet F) :=
  ⟨isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (U.G.he _)
      odd_one (U.G.hr _) cp.hM0 cp.hMW 0 (muTorsRep t) s (cp.hMs k) (cp.hm_le k) (cp.htors_hb k t s)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 k 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.htors_hc_cross k 1 t s r₀) (cp.htors_ha k s),
    fun _ hz ↦ analyticAt_bruhatLevelThetaFn (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (U.G.he _) _ _ _ s hz⟩

omit [NumberField.IsTotallyReal F] [Fact p.Prime] [NeZero m_aux] in
private lemma fin_quot_pos (M : ℕ) (hM : 0 < M) : Finite (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :=
  Nat.finite_of_card_ne_zero (by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hM.ne')))

/-- Constructs `OrbitK1ModFormData` for any `GammaPrincipal P M_core c_star`. -/
theorem exists_orbitK1ModFormData (hF : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData U.G 𝔫 c₀)
    {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F)
    (hcore : ∀ δ ∈ GammaPrincipal P M_core c_star, ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
      (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)) * δ *
        (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q))⁻¹ ∈
          rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2)) 1
            (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2))) :
    Nonempty (OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star) := by
  classical
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) := @Fintype.ofFinite _ (fin_quot_pos cp.M₀ cp.hM0)
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) := @Fintype.ofFinite _ (fin_quot_pos cp.M_W cp.hMW)
  let : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := @Fintype.ofFinite _ (finite_dualOne_quot F cp.hMW)
  have hfg_c (j fg) : IsConvergentQSeries (genFgProdS U 𝔫 c₀ cp j fg) (genFgProdF U 𝔫 c₀ cp j fg) :=
    isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ (lev_conv_an U 𝔫 c₀ cp j ω (fg ω)).1
  have hfg_a (j fg) : AnalyticOnNhd ℂ (fun z ↦ genFgProdF U 𝔫 c₀ cp j fg (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (halfSpaceSet F) := analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ (lev_conv_an U 𝔫 c₀ cp j ω (fg ω)).2
  have hnum_c (idx) : IsConvergentQSeries (genNumS U 𝔫 c₀ ch cp idx) (genNumFn U 𝔫 c₀ ch cp idx) := by
    cases idx with
    | ab j fg => exact hasSum_formalQSeries_mul (hfg_c j fg) (isConvergentQSeries_pow (hfg_c j _) 7)
    | abInv j => exact isConvergentQSeries_pow (hfg_c j _) _
    | tors j t s =>
      exact hasSum_formalQSeries_mul (tors_conv_an U 𝔫 c₀ cp j t s).1
        (isConvergentQSeries_pow (tors_conv_an U 𝔫 c₀ cp j t _).1 7)
  have hden_c (idx) : IsConvergentQSeries (genDenS U 𝔫 c₀ ch cp idx) (genDenFn U 𝔫 c₀ ch cp idx) := by
    cases idx with
    | ab j _ => exact isConvergentQSeries_pow (hfg_c j _) 8
    | abInv j =>
      exact hasSum_formalQSeries_mul
        (isConvergentQSeries_homogEval U.G.ιO (ch.uab j).P_r.totalDegree (hfg_c j _) (hfg_c j) (ch.uab j).P_r)
        (isConvergentQSeries_pow (hfg_c j _) _)
    | tors j t _ => exact isConvergentQSeries_pow (tors_conv_an U 𝔫 c₀ cp j t _).1 8
  have hnum_a (idx) : AnalyticOnNhd ℂ (fun z ↦ genNumFn U 𝔫 c₀ ch cp idx (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
    cases idx with
    | ab j fg => exact fun z hz ↦ (hfg_a j fg z hz).mul ((hfg_a j _ z hz).pow 7)
    | abInv j => exact fun z hz ↦ (hfg_a j _ z hz).pow _
    | tors j t s => exact fun z hz ↦ ((tors_conv_an U 𝔫 c₀ cp j t s).2 z hz).mul (((tors_conv_an U 𝔫 c₀ cp j t _).2 z hz).pow 7)
  have hden_a (idx) : AnalyticOnNhd ℂ (fun z ↦ genDenFn U 𝔫 c₀ ch cp idx (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
    cases idx with
    | ab j _ => exact fun z hz ↦ (hfg_a j _ z hz).pow 8
    | abInv j => exact fun z hz ↦ (analyticOnNhd_homogEval_complex U.G.ιO (ch.uab j).P_r.totalDegree
        (hfg_a j _) (hfg_a j) (ch.uab j).P_r z hz).mul ((hfg_a j _ z hz).pow _)
    | tors j t _ => exact fun z hz ↦ ((tors_conv_an U 𝔫 c₀ cp j t _).2 z hz).pow 8
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • ch.τ₀
  have hgtg : g_q • τ_g = ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hden_ne (idx) : genDenFn U 𝔫 c₀ ch cp idx ≠ 0 := fun h0 ↦
    (gen_eval U 𝔫 c₀ ch cp idx τ_g (hgtg ▸ ch.hW_K1_pt)).1 (congrFun h0 τ_g)
  have hdenS_ne (idx) : genDenS U 𝔫 c₀ ch cp idx ≠ 0 := fun h0 ↦ by
    have hs := (hden_c idx τ_g).2; rw [h0] at hs
    exact (gen_eval U 𝔫 c₀ ch cp idx τ_g (hgtg ▸ ch.hW_K1_pt)).1 (hs.unique <|
      (show (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ_g) =
        fun _ ↦ 0 from funext fun _ ↦ zero_mul _) ▸ hasSum_zero)
  exact ⟨⟨genWeightMult U 𝔫 c₀ ch, genNumS U 𝔫 c₀ ch cp, genDenS U 𝔫 c₀ ch cp, genNumFn U 𝔫 c₀ ch cp, genDenFn U 𝔫 c₀ ch cp,
    fun idx ↦ classicalModularForm_of_gammaPrincipal_hol hF P _ M_core c_star (hnum_a idx) fun δ hδ ↦ (genPair_slash U 𝔫 c₀ ch cp hcore idx hδ).1,
    fun idx ↦ classicalModularForm_of_gammaPrincipal_hol hF P _ M_core c_star (hden_a idx) fun δ hδ ↦ (genPair_slash U 𝔫 c₀ ch cp hcore idx hδ).2,
    hden_ne, hdenS_ne, hnum_c, hden_c, fun idx τ hl ↦ gen_eval U 𝔫 c₀ ch cp idx τ hl⟩⟩

/-- Matches `td.qExp (germ (td.ch.π_K1 (.X idx)))` to `numS idx / denS idx` via analytic uniqueness. -/
theorem qExp_gen_eq_modFormFrac (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} (td : OrbitK1QExpData U.G 𝔫 c₀ cp)
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ td.ch cp M_core c_star) (idx : OrbitK1GenIdx U.G 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    letI : Nonempty td.ch.W_K1 := ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.ch.τ₀).left
      (IsLocalRing.closedPoint ℂ), td.ch.hW_K1_pt trivial⟩⟩
    mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective
      (td.qExp ((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.ch.W_K1
        (td.ch.π_K1 (MvPolynomial.X idx)))) =
      algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.numS idx) /
        algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.denS idx) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : Nonempty td.ch.W_K1 := ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.ch.τ₀).left
    (IsLocalRing.closedPoint ℂ), td.ch.hW_K1_pt trivial⟩⟩
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  obtain ⟨N₀, D₀, hD0_ne, -, -, hq₀, fN₀, fD₀, hcN₀, hcD₀, hev₀⟩ := td.hqExp_eval_W (td.ch.π_K1 (MvPolynomial.X idx))
  rw [hq₀, map_div₀, mapFracFormalQSeries_algebraMap, mapFracFormalQSeries_algebraMap]
  have hD0_inj : algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ))
      (TateCuspData.mapFormalQSeries ιℂ D₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F cp.M_big ℂ) _)).mpr fun h0 ↦
      hD0_ne (FormalQSeries.ext (funext fun ν ↦ ιℂ.injective
        ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans (map_zero ιℂ).symm)))
  have hden_inj : algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ))
      (mf.denS idx) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mf.hdenS_ne idx)
  rw [div_eq_div_iff hD0_inj hden_inj]
  let diffS := TateCuspData.mapFormalQSeries ιℂ N₀ * mf.denS idx - mf.numS idx * TateCuspData.mapFormalQSeries ιℂ D₀
  have h1c := hasSum_formalQSeries_mul hcN₀ (mf.hden_conv idx)
  have h2c := hasSum_formalQSeries_mul (mf.hnum_conv idx) hcD₀
  have hdiff_c : IsConvergentQSeries diffS (fun τ ↦ fN₀ τ * mf.denFn idx τ - mf.numFn idx τ * fD₀ τ) := fun τ ↦
    ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
      change ‖(_ - _) * eF ν.1 τ‖ ≤ _
      rw [sub_mul]; exact norm_sub_le _ _) ((h1c τ).1.add (h2c τ).1),
     by convert (h1c τ).2.sub (h2c τ).2 using 1; ext ν; change (_ - _) * eF ν.1 τ = _; ring⟩
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • td.ch.τ₀
  have hgtg : g_q • τ_g = td.ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hnhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ_g w : ℂ)), LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
      (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left td.ch.W_K1 := by
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) := fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
    have hcont := (analyticAt_gl2Plus_mobius hg_pos (fun w ↦ (τ_g w).im_pos)).continuousAt
    have hmob_eq : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ (td.ch.τ₀ w : ℂ) := by
      ext w; dsimp only [mob]
      rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
        funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos, hgtg]
    filter_upwards [hcont.eventually (hmob_eq.symm ▸ td.ch.hW_K1_nhd td.ch.τ₀ td.ch.hW_K1_pt)] with z hz
    rwa [show (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) from
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos] at hz
  have hdiff0 : diffS = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_nhd
      (φ := RingHom.id ℂ) Function.injective_id
      (show IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) diffS) _ by
        rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) diffS = diffS from FormalQSeries.ext (funext fun _ ↦ rfl)]
        exact hdiff_c) <| by
    filter_upwards [hnhd] with z hz
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have h1 := (hev₀ τ hz).2; have h2 := (mf.heval idx τ hz).2
    have h3 : ofSection (td.ch.π_K1 (MvPolynomial.X idx)) (.of ℂ) ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left =
        orbitK1GenVal U.G 𝔫 c₀ td.ch.uab td.ch.tors 1 (g_q • τ) idx := by
      simpa only [MvPolynomial.eval₂_X] using td.ch.hπ_K1_eval_one (g_q • τ) hz (MvPolynomial.X idx)
    rw [h3] at h1; rw [h1, h2]; ring
  rw [← map_mul, ← map_mul]; exact congrArg (algebraMap (FormalQSeries F cp.M_big ℂ) _) (sub_eq_zero.mp hdiff0)

end OrbitK1ModForms

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
