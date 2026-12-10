module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelBridge
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Classical–Adelic Constant-Term and Diamond Bridge over `ℚ` (`g = 1`, `#14`)

Relates `constTermMap ratDefaultPolData p k 𝔫 (ratFunToAdelic k 𝔫 Fcl)` at `p`-unramified cusps
to the classical constant term (`atImInfty` limit / `qExpansion N` constant coefficient) of
`Fcl ∣[k] A` for `A ∈ SL(2, ℤ)` (normalization factor `1` at `sl2zToAdelicGL A`, and
`borelSign k ℂ b` at a general double-coset representative `g = diagEmb b * sl2zToAdelicGL A * u`).
Also identifies adelic `diamond 𝔫 𝔞` on `ModularForms k (K1 𝔫)` with classical `TauCeti.diamondOp`
at `ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Matrix.SpecialLinearGroup NumberField TauCeti TauCeti.GlobalNumberFields UpperHalfPlane
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ConstTermBridge

lemma rat_diffNormFactor_eq_one (k : ℤ) : diffNormFactor ℚ k = 1 := by
  simp [diffNormFactor, rat_dual_one_eq_one]

lemma rat_normConstTerm_sl2zToCuspRep {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (f : AdelicFn ℚ) (A : SL(2, ℤ)) :
    normConstTerm ratDefaultPolData k 𝔫 f (sl2zToCuspRep A) =
      rawConstTerm 𝔫 f (sl2zToAdelicGL A) := by
  unfold normConstTerm rawConstTerm
  rw [cuspRepToGL_sl2zToCuspRep, cuspB_sl2zToCuspRep]
  have hnf : normFactor ratDefaultPolData k (sl2zToCuspRep A).cl = 1 := by
    simp [normFactor, ratDefaultPolData, sl2zToCuspRep]
  have hdet : detNormFactor k (sl2zToCuspRep A).mat = 1 := by
    simp [detNormFactor, sl2zToCuspRep]
  rw [hnf, hdet]; simp

lemma rat_normConstTermAdelic_sl2zToAdelicGL {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (A : SL(2, ℤ)) :
    normConstTermAdelic ratDefaultPolData k 𝔫 f (sl2zToAdelicGL A) =
      rawConstTerm 𝔫 f (sl2zToAdelicGL A) := by
  rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm ratDefaultPolData hf,
    ← cuspRepToGL_sl2zToCuspRep, ← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm,
    rat_normConstTerm_sl2zToCuspRep, cuspRepToGL_sl2zToCuspRep]

lemma rat_slash_sl2z_eq (k : ℤ) (Fcl : ℍ → ℂ) (A : SL(2, ℤ)) (z : HilbertHalfSpace ℚ) :
    slash k (mapGL ℚ A) (fun w ↦ Fcl (w Rat.infinitePlace)) z =
      (Fcl ∣[k] A) (z Rat.infinitePlace) := by
  have hprod : ∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w (mapGL ℚ A)) (z w)) ^ (-k) =
      (UpperHalfPlane.denom (mapGL ℝ A) (z Rat.infinitePlace)) ^ (-k) :=
    (Finset.prod_eq_single Rat.infinitePlace
      (fun w _ hw ↦ absurd (rat_infinitePlace_uniq w) hw)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by rw [rat_toGLReal_mapGL])
  rw [slash, automorphyFactor, show detNormFactor k (mapGL ℚ A) = 1 by simp [detNormFactor],
    one_mul, hprod, smul_apply, rat_toGLReal_mapGL, mul_comm, _root_.ModularForm.SL_slash_apply]
  rfl

lemma rat_component_eq_fun_of_default (f : AdelicFn ℚ) :
    component ratDefaultPolData 1 f =
      fun w ↦ ratComponentToFun ratDefaultPolData f (w Rat.infinitePlace) := by
  funext w
  exact congrArg (fun z ↦ f z (componentRep ratDefaultPolData 1))
    (funext fun v ↦ congrArg w (rat_infinitePlace_uniq v))

lemma rat_apply_sl2zToAdelicGL {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (A : SL(2, ℤ)) (z : HilbertHalfSpace ℚ) :
    f z (sl2zToAdelicGL A) =
      (ratComponentToFun ratDefaultPolData f ∣[k] A) (z Rat.infinitePlace) := by
  have hA : (mapGL ℚ A)⁻¹ ∈ GL2Plus ℚ := inv_mem (by simp [mem_GL2Plus_iff])
  have h := apply_eq_slash_inv_component ratDefaultPolData hf (c := 1) hA (one_mem _)
    (g := sl2zToAdelicGL A) (by simp [sl2zToAdelicGL, rat_componentRep_default]) z
  rw [inv_inv, rat_component_eq_fun_of_default, rat_slash_sl2z_eq] at h
  exact h

private lemma ratFunToAdelic_gamma_inv {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    ∀ c, ∀ γ ∈ Gamma ratDefaultPolData 𝔫 c,
      slash k γ (fun z ↦ Fcl (z Rat.infinitePlace)) = fun z ↦ Fcl (z Rat.infinitePlace) := by
  intro c γ hγ
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1] at hγ
  obtain ⟨g, hg, hgl⟩ := (rat_mem_gamma_iff_mem_gamma1 ratDefaultPolData rfl 𝔫 γ).mp hγ
  rw [rat_mapGL_eq_of_toGLReal_eq hgl]
  funext z
  rw [rat_slash_sl2z_eq, _root_.ModularForm.SL_slash]
  exact congrFun (Fcl.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hg)) (z Rat.infinitePlace)

lemma ratComponentToFun_ratFunToAdelic {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    ratComponentToFun ratDefaultPolData (ratFunToAdelic k 𝔫 Fcl) = (Fcl : ℍ → ℂ) := by
  funext τ
  change component ratDefaultPolData 1 (ratFunToAdelic k 𝔫 Fcl) (fun _ ↦ τ) = Fcl τ
  rw [ratFunToAdelic, component_ofComponents ratDefaultPolData (ratFunToAdelic_gamma_inv Fcl) 1]

lemma ratFunToAdelic_ratAdelicToClassicalMF {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) :
    ratFunToAdelic k 𝔫 (ratAdelicToClassicalMF hf) = f := by
  refine component_injective ratDefaultPolData k 𝔫
    (ratModularFormToAdelic_mem (ratAdelicToClassicalMF hf)) hf (funext fun c ↦ ?_)
  dsimp only
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1,
    ratFunToAdelic,
    component_ofComponents ratDefaultPolData (ratFunToAdelic_gamma_inv (ratAdelicToClassicalMF hf)) 1]
  exact (rat_component_eq_fun_of_default f).symm

lemma ratFunToAdelic_apply_sl2zToAdelicGL {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (A : SL(2, ℤ)) (z : HilbertHalfSpace ℚ) :
    ratFunToAdelic k 𝔫 Fcl z (sl2zToAdelicGL A) =
      ((Fcl : ℍ → ℂ) ∣[k] A) (z Rat.infinitePlace) := by
  rw [rat_apply_sl2zToAdelicGL (ratModularFormToAdelic_mem Fcl) A z,
    ratComponentToFun_ratFunToAdelic Fcl]

lemma rat_tendsto_atImInfty_eval :
    Tendsto (fun z : HilbertHalfSpace ℚ ↦ z Rat.infinitePlace)
      Lib.HilbertModularForms.atImInfty UpperHalfPlane.atImInfty :=
  Filter.tendsto_comap_iff.mpr ((Filter.tendsto_pi.mp
    (Filter.tendsto_comap (f := fun z : HilbertHalfSpace ℚ ↦ fun w ↦ (z w).im))) Rat.infinitePlace)

lemma rat_tendsto_const_atImInfty :
    Tendsto (fun τ : ℍ ↦ (fun _ : InfinitePlace ℚ ↦ τ))
      UpperHalfPlane.atImInfty Lib.HilbertModularForms.atImInfty := by
  rw [UpperHalfPlane.atImInfty, Lib.HilbertModularForms.atImInfty, Filter.tendsto_comap_iff]
  exact Filter.tendsto_pi.mpr fun w ↦ by
    simpa [rat_infinitePlace_uniq w] using Filter.tendsto_comap (f := UpperHalfPlane.im)

lemma rat_tendsto_slash_rawConstTerm_adelic {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (A : SL(2, ℤ)) :
    Tendsto (ratComponentToFun ratDefaultPolData f ∣[k] A) UpperHalfPlane.atImInfty
      (𝓝 (rawConstTerm 𝔫 f (sl2zToAdelicGL A))) :=
  ((tendsto_rawConstTerm hf (sl2zToAdelicGL A)).comp rat_tendsto_const_atImInfty).congr fun τ ↦
    rat_apply_sl2zToAdelicGL hf A (fun _ ↦ τ)

lemma rat_rawConstTerm_adelic_eq_of_tendsto {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (A : SL(2, ℤ)) {c : ℂ}
    (hc : Tendsto (ratComponentToFun ratDefaultPolData f ∣[k] A) UpperHalfPlane.atImInfty (𝓝 c)) :
    rawConstTerm 𝔫 f (sl2zToAdelicGL A) = c :=
  rawConstTerm_eq_of_tendsto hf <|
    (hc.comp rat_tendsto_atImInfty_eval).congr fun z ↦ (rat_apply_sl2zToAdelicGL hf A z).symm

lemma rat_tendsto_slash_qExpansion_coeff_zero {N : ℕ} [NeZero N] {k : ℤ}
    (Fcl : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (A : SL(2, ℤ)) :
    Tendsto ((Fcl : ℍ → ℂ) ∣[k] A) UpperHalfPlane.atImInfty
      (𝓝 ((UpperHalfPlane.qExpansion N ((Fcl : ℍ → ℂ) ∣[k] A)).coeff 0)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper := TauCeti.natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (Gamma_le_Gamma1 N)) A
  have htr : ((Fcl : ℍ → ℂ) ∣[k] A) = ⇑(_root_.ModularForm.translate Fcl (mapGL ℝ A)) := by
    rw [_root_.ModularForm.coe_translate, _root_.ModularForm.SL_slash]; rfl
  have hana : AnalyticAt ℂ (cuspFunction N ((Fcl : ℍ → ℂ) ∣[k] A)) 0 := by
    rw [htr]
    exact ModularFormClass.analyticAt_cuspFunction_zero
      (_root_.ModularForm.translate Fcl (mapGL ℝ A)) hN_pos hper
  have hper_fun : Function.Periodic (((Fcl : ℍ → ℂ) ∣[k] A) ∘ ofComplex) (N : ℝ) := by
    rw [htr]
    exact SlashInvariantFormClass.periodic_comp_ofComplex
      (_root_.ModularForm.translate Fcl (mapGL ℝ A)) hper
  have hc0 : (UpperHalfPlane.qExpansion N ((Fcl : ℍ → ℂ) ∣[k] A)).coeff 0 =
      cuspFunction N ((Fcl : ℍ → ℂ) ∣[k] A) 0 := by
    rw [← HahnSeries.ofPowerSeries_apply_coeff (R := ℂ) (Γ := ℤ) _ 0,
      ← UpperHalfPlane.laurentQExpansion_of_analyticAt hana, Nat.cast_zero,
      UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt hana]
  rw [hc0]
  exact (hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hN_pos)).congr fun τ ↦
    eq_cuspFunction τ hN_pos.ne' hper_fun

lemma rat_constTermMap_adelic_sl2z_of_tendsto {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (A : SL(2, ℤ))
    (hA : mkAdelicCusp 𝔫 (sl2zToAdelicGL A) ∈ CuspPUnram p 𝔫) {c : ℂ}
    (hc : Tendsto (ratComponentToFun ratDefaultPolData f ∣[k] A) UpperHalfPlane.atImInfty (𝓝 c)) :
    constTermMap ratDefaultPolData p k 𝔫 f (sl2zToAdelicGL A) = c := by
  classical
  simp only [constTermMap, hA, ↓reduceIte]
  rw [rat_normConstTermAdelic_sl2zToAdelicGL hf A]
  exact rat_rawConstTerm_adelic_eq_of_tendsto hf A hc

lemma rat_constTermMap_ratFunToAdelic_sl2z_of_tendsto {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) (A : SL(2, ℤ))
    (hA : mkAdelicCusp 𝔫 (sl2zToAdelicGL A) ∈ CuspPUnram p 𝔫) {c : ℂ}
    (hc : Tendsto ((Fcl : ℍ → ℂ) ∣[k] A) UpperHalfPlane.atImInfty (𝓝 c)) :
    constTermMap ratDefaultPolData p k 𝔫 (ratFunToAdelic k 𝔫 Fcl) (sl2zToAdelicGL A) = c :=
  rat_constTermMap_adelic_sl2z_of_tendsto (ratModularFormToAdelic_mem Fcl) A hA
    (by rwa [ratComponentToFun_ratFunToAdelic Fcl])

/-- At a `p`-unramified `SL(2, ℤ)` representative `A`, `constTermMap` of `ratFunToAdelic k 𝔫 Fcl`
equals the classical constant Fourier coefficient of `Fcl ∣[k] A` (with normalization factor `1`). -/
theorem rat_constTermMap_ratFunToAdelic_sl2z {p pe m : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    constTermMap ratDefaultPolData p k 𝔫 (ratFunToAdelic k 𝔫 Fcl) (sl2zToAdelicGL A) =
      (UpperHalfPlane.qExpansion (Ideal.absNorm 𝔫.1) ((Fcl : ℍ → ℂ) ∣[k] A)).coeff 0 := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  exact rat_constTermMap_ratFunToAdelic_sl2z_of_tendsto Fcl A
    ((mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop hN A).mpr hA10)
    (rat_tendsto_slash_qExpansion_coeff_zero Fcl A)

/-- At an arbitrary adelic representative `g` of a `p`-unramified cusp, written as
`g = diagEmb b * sl2zToAdelicGL (cuspLabelEquiv⁻¹ [g]).rep * u` (`b ∈ B⁺(ℚ)`, `u ∈ K₁(𝔫)`),
`constTermMap` of `ratFunToAdelic k 𝔫 Fcl` equals `borelSign k ℂ b` times the classical constant
coefficient of `Fcl ∣[k] (cuspLabelEquiv⁻¹ [g]).rep`. -/
theorem rat_constTermMap_ratFunToAdelic_of_decomp {p pe m : ℕ} [NeZero pe] [NeZero m]
    {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    {b : GL (Fin 2) ℚ} (hb : b ∈ BorelPlus ℚ) {u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]} (hu : u ∈ K1 𝔫)
    (hbu : g = diagEmb b *
      sl2zToAdelicGL ((cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩).rep * u) :
    constTermMap ratDefaultPolData p k 𝔫 (ratFunToAdelic k 𝔫 Fcl) g =
      borelSign k ℂ b *
        (UpperHalfPlane.qExpansion (Ideal.absNorm 𝔫.1)
          ((Fcl : ℍ → ℂ) ∣[k]
            ((cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩).rep)).coeff 0 := by
  have hmem := constTermMap_mem_C_pkSpace ratDefaultPolData p (ratModularFormToAdelic_mem Fcl)
  conv_lhs => rw [hbu]
  rw [hmem.2.1 _ u hu, hmem.2.2 _ b hb,
    rat_constTermMap_ratFunToAdelic_sl2z hpe_pow hcop hN Fcl _
      ((cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩).hrep]

/-- Existential form of `rat_constTermMap_ratFunToAdelic_of_decomp` for any `p`-unramified `g`. -/
theorem rat_constTermMap_ratFunToAdelic {p pe m : ℕ} [NeZero pe] [NeZero m]
    {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫) :
    ∃ (b : GL (Fin 2) ℚ) (u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]),
      b ∈ BorelPlus ℚ ∧ u ∈ K1 𝔫 ∧
      g = diagEmb b *
        sl2zToAdelicGL ((cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩).rep * u ∧
      constTermMap ratDefaultPolData p k 𝔫 (ratFunToAdelic k 𝔫 Fcl) g =
        borelSign k ℂ b *
          (UpperHalfPlane.qExpansion (Ideal.absNorm 𝔫.1)
            ((Fcl : ℍ → ℂ) ∣[k]
              ((cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩).rep)).coeff 0 := by
  set z := (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩
  have hmk : mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep) = mkAdelicCusp 𝔫 g := by
    rw [← cuspLabelEquiv_apply hpe_pow hcop hN z, Equiv.apply_symm_apply]
  obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact hmk
  exact ⟨b, u, hb, hu, hbu,
    rat_constTermMap_ratFunToAdelic_of_decomp hpe_pow hcop hN Fcl g hg hb hu hbu⟩

/-- Two elements of `C_pkSpace p k 𝔫 R` coincide if they agree on all `sl2zToAdelicGL z.rep`. -/
lemma C_pkSpace_ext_sl2zToAdelicGL {p pe m : ℕ} [NeZero pe] [NeZero m]
    {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {R : Type*} [CommRing R]
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R}
    (h₁ : φ₁ ∈ C_pkSpace p k 𝔫 R) (h₂ : φ₂ ∈ C_pkSpace p k 𝔫 R)
    (heq : ∀ z : Gamma1CuspsUnram pe m, φ₁ (sl2zToAdelicGL z.rep) = φ₂ (sl2zToAdelicGL z.rep)) :
    φ₁ = φ₂ := by
  funext g
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · set z := (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩
    have hmk : mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep) = mkAdelicCusp 𝔫 g := by
      rw [← cuspLabelEquiv_apply hpe_pow hcop hN z, Equiv.apply_symm_apply]
    obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact hmk
    rw [hbu, h₁.2.1 _ u hu, h₂.2.1 _ u hu, h₁.2.2 _ b hb, h₂.2.2 _ b hb, heq z]
  · rw [h₁.1 g hg, h₂.1 g hg]

/-- Exact identification of the adelic diamond operator `diamond 𝔫 𝔞` on `ModularForms k (K1 𝔫)`
with the classical slash action by any `γ ∈ Γ₀(N)` satisfying `γ 1 1 ≡ ratNarrowRayEquivZMod 𝔫 [𝔞]`. -/
theorem rat_diamond_component_eq_slash {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫))
    {γ : SL(2, ℤ)} (hγ10 : ((γ 1 0 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 0)
    (hγ11 : ((γ 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) =
      (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ZMod (Ideal.absNorm 𝔫.1))) :
    ratComponentToFun ratDefaultPolData (diamond 𝔫 𝔞 f) =
      (ratComponentToFun ratDefaultPolData f) ∣[k] γ := by
  obtain ⟨r, w, hr_pos, _, hpr, hK1⟩ := rat_primeToIdele_decomp 𝔫 𝔞
  have hu : diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫 := hK1 γ hγ10 hγ11
  let s : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.scalar (Fin 2) r
  have hs_pos : s ∈ GL2Plus ℚ := (scalar_mem_BorelPlus_rat r).1
  have hγ_pos : (mapGL ℚ γ)⁻¹ ∈ GL2Plus ℚ := inv_mem (by simp [mem_GL2Plus_iff])
  have hdec : componentRep ratDefaultPolData 1 * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (s * (mapGL ℚ γ)⁻¹) * componentRep ratDefaultPolData 1 *
        (diagEmb (mapGL ℚ γ) * scalarGL w) := by
    dsimp only [s]
    rw [rat_componentRep_default, one_mul, mul_one, hpr, map_mul, ← diagEmb_scalar_eq_scalarGL_rat,
      map_mul, map_inv]; group
  have hsl_s : ∀ ψ : HilbertHalfSpace ℚ → ℂ, slash k s⁻¹ ψ = ψ := fun ψ ↦ by
    funext z
    have hri_pos : (0 : ℚ) < (r⁻¹ : ℚˣ) := by simpa using inv_pos.mpr hr_pos
    rw [show s⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) r⁻¹ from (map_inv _ _).symm,
      slash, automorphyFactor_scalar, Algebra.norm_self, MonoidHom.id_apply,
      ite_eq_left hri_pos, one_mul]
    congr 1; funext v
    change toGLReal v (Matrix.GeneralLinearGroup.scalar (Fin 2) r⁻¹) • z v = z v
    have htr (q : ℚˣ) : toGLReal v (Matrix.GeneralLinearGroup.scalar (Fin 2) q) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (realEmb v q) (by simp)) := by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [toGLReal]
    rw [htr r⁻¹]; exact UpperHalfPlane.glScalar_smul _ _
  funext τ
  change f (fun _ ↦ τ) (componentRep ratDefaultPolData 1 * scalarGL (primeToIdele 𝔫 𝔞)) = _
  rw [apply_eq_slash_inv_component ratDefaultPolData hf (mul_mem hs_pos hγ_pos) hu hdec (fun _ ↦ τ),
    mul_inv_rev, inv_inv, slash_mul k (by simp [mem_GL2Plus_iff]) (inv_mem hs_pos),
    hsl_s, rat_component_eq_fun_of_default, rat_slash_sl2z_eq]

lemma rat_diamond_mem_ModularForms {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) :
    diamond 𝔫 𝔞 f ∈ ModularForms k (K1 𝔫) :=
  ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by
      simpa [diamond, rightTranslate, mul_assoc] using
        mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL (primeToIdele 𝔫 𝔞)),
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ by
      change f z (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = f z (g * scalarGL (primeToIdele 𝔫 𝔞))
      rw [mul_assoc, scalarGL_comm_rat, ← mul_assoc]
      exact mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z _⟩,
    fun g ↦ hf.1.2 _⟩, fun g ↦ hf.2 _⟩

/-- Exact bridge `diamond 𝔫 𝔞 (ratFunToAdelic k 𝔫 Fcl) = ratFunToAdelic k 𝔫 (diamondOp k a Fcl)`. -/
theorem rat_diamond_ratFunToAdelic {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    [NeZero (Ideal.absNorm 𝔫.1)] (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    diamond 𝔫 𝔞 (ratFunToAdelic k 𝔫 Fcl) =
      ratFunToAdelic k 𝔫
        (TauCeti.diamondOp k (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)) Fcl) := by
  set a := ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  obtain ⟨γ₀, hγ₀⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective a
  have h10 : ((γ₀.1 1 0 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 0 := Gamma0_mem.mp γ₀.2
  have h11 : ((γ₀.1 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = (a : ZMod _) := by
    simpa [Gamma0Map_apply] using congrArg Units.val hγ₀
  refine component_injective ratDefaultPolData k 𝔫
    (rat_diamond_mem_ModularForms 𝔞 (ratModularFormToAdelic_mem Fcl))
    (ratModularFormToAdelic_mem (TauCeti.diamondOp k a Fcl)) (funext fun c ↦ ?_)
  dsimp only
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1,
    rat_component_eq_fun_of_default, rat_component_eq_fun_of_default,
    rat_diamond_component_eq_slash 𝔞 (ratModularFormToAdelic_mem Fcl) h10 h11,
    ratComponentToFun_ratFunToAdelic Fcl, ratComponentToFun_ratFunToAdelic,
    TauCeti.coe_diamondOp k a γ₀ hγ₀ Fcl, _root_.ModularForm.SL_slash]
  rfl

end ConstTermBridge

end Lib.HilbertModularForms.Silliman.DegreeOne
