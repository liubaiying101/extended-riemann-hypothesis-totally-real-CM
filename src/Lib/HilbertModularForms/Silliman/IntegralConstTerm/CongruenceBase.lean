module

public import Lib.HilbertModularForms.Silliman.CuspInftyVec
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.HasseLiftBS2
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.AnalyticConstTerm

/-!
# Base Level-1 Lift, Product, Vanishing, and Mod-`x` Helpers (`CongruenceBase`)

Shared pure-algebra `lift_levelOne_V`, `prod_W1_V_spec`, `diff_constTerm_vanish`, and
`diff_coeffModEq` helpers for `CongruenceCore` and `OddCase1Engine`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

section CongruenceBase

/-- Lift a level-`1` integral form `V ∈ formsOverChar P k' 1 ℤ_[p] 1` to any level `𝔫` at any
`ℂ`-specialization `φ : R →+* ℂ`, preserving `normConstTerm`. -/
theorem lift_levelOne_V {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (k' : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (V : QExpansion F ℤ_[p]) (cV : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])
    (hV_forms : V ∈ formsOverChar P k' 1 ℤ_[p] 1)
    (hcV_const : ∀ (φ : ℤ_[p] →+* ℂ), ∀ f ∈ ModularFormsChar k' 1 1,
      qExp P k' f = QExpansion.map φ V →
      ∀ 𝒜 : CuspRep F, normConstTerm P k' 1 f 𝒜 = φ (cV (cuspRepToGL P 𝒜)))
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : R →+* ℂ) :
    let φZ : ℤ_[p] →+* ℂ := φ.comp (algebraMap ℤ_[p] R)
    ∃ fV ∈ ModularFormsChar k' 𝔫 1,
      qExp P k' fV = QExpansion.map φZ V ∧
      ∀ 𝒜 : CuspRep F, normConstTerm P k' 𝔫 fV 𝒜 = φZ (cV (cuspRepToGL P 𝒜)) := by
  intro φZ
  have hV_inf : V ∈ ⨅ φ : ℤ_[p] →+* ℂ,
      Submodule.comap (QExpansion.mapSemilinear φ)
        (qExpImage P k' (ModularFormsChar k' 1 ((Units.map φ.toMonoidHom).comp 1))) := hV_forms.2
  rw [Submodule.mem_iInf] at hV_inf
  have hV_spec := hV_inf φZ
  have h1_char :
      ((Units.map φZ.toMonoidHom).comp (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℤ_[p]ˣ)) =
        (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :=
    MonoidHom.ext fun _ ↦ Units.ext (by simp)
  rw [Submodule.mem_comap, QExpansion.mapSemilinear_apply, h1_char] at hV_spec
  obtain ⟨fV_hol, hfV_char, hfV_q⟩ := Submodule.mem_map.mp hV_spec
  let fV : AdelicFn F := fV_hol.1
  change fV ∈ ModularFormsChar k' 1 1 at hfV_char
  have hfV_q' : qExp P k' fV = QExpansion.map φZ V := hfV_q
  have hfV_mod1 : fV ∈ ModularForms k' (K1 1) := ModularFormsChar_le k' 1 1 hfV_char
  have hfV_mod : fV ∈ ModularForms k' (K1 𝔫) :=
    ModularForms_antitone k' (K1_antitone_of_dvd (one_dvd 𝔫.1)) hfV_mod1
  have hfV_char_𝔫 : fV ∈ ModularFormsChar k' 𝔫 1 := by
    refine ⟨hfV_mod, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      MonoidHom.one_apply, Units.val_one, one_smul, sub_eq_zero]
    let x_a := primeToIdele 𝔫 𝔞
    have hx_eq : toFractionalIdeal x_a = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
      toFractionalIdeal_primeToIdele 𝔫 𝔞
    have hx1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x_a : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
      fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞 hv
    let 𝔞₁ : idealsPrimeTo (narrowRayModulus 1) :=
      ⟨𝔞.1, TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
        absurd ((Modulus.mem_support_iff _ v).mp hv) (fun h ↦ v.isPrime.ne_top
          (top_unique (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using h))))⟩
    have hx_eq1 : toFractionalIdeal x_a = (𝔞₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := hx_eq
    have hx1_1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ (1 : Ideal (𝓞 F)) → (x_a : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
      fun v hv ↦ absurd hv (fun h ↦ v.isPrime.ne_top
        (top_unique (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using h))))
    rw [← diamond_eq_rightTranslate_scalarGL 𝔞 hx_eq hx1 hfV_mod,
      diamond_eq_rightTranslate_scalarGL 𝔞₁ hx_eq1 hx1_1 hfV_mod1]
    have hd1 := (Submodule.mem_iInf _).1 hfV_char.2 𝔞₁
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      MonoidHom.one_apply, Units.val_one, one_smul, sub_eq_zero] at hd1
    exact hd1
  refine ⟨fV, hfV_char_𝔫, hfV_q', fun 𝒜 ↦ ?_⟩
  rw [normConstTerm_eq_of_dvd P (one_dvd 𝔫.1) hfV_mod1 𝒜]
  exact hcV_const φZ fV hfV_char hfV_q' 𝒜

theorem prod_W1_V_spec {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    {𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hdiv : 𝔠.1 ∣ (wkLevel 𝔠 T ∅ .one).1) (h𝔫 : wkLevel 𝔠 T ∅ .one ≠ 1)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] (ψR : NarrowRayClassGroup 𝔠 →* Rˣ)
    {x : R} {k' : ℕ} (V : QExpansion F ℤ_[p]) (cV : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℤ_[p])
    (hV_forms : V ∈ formsOverChar P k' 1 ℤ_[p] 1)
    (hcV_Cpk : cV ∈ C_pkSpace p k' 1 ℤ_[p])
    (hcV_const : ∀ (φ : ℤ_[p] →+* ℂ), ∀ f ∈ ModularFormsChar k' 1 1,
      qExp P k' f = QExpansion.map φ V →
      ∀ 𝒜 : CuspRep F, normConstTerm P k' 1 f 𝒜 = φ (cV (cuspRepToGL P 𝒜)))
    (hW1_spec : ∀ φ : R →+* ℂ,
      ∃ fW1 ∈ ModularFormsChar 1 (wkLevel 𝔠 T ∅ .one)
          ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψR)),
        qExp P 1 fW1 = QExpansion.map φ (wkCoeff 1 𝔠 T ∅ ψR .one, fun _ ↦ x) ∧
        ∀ g, constTermMap P p 1 (wkLevel 𝔠 T ∅ .one) fW1 g =
          φ (x * cuspInftyCharVec P hdiv h𝔫 R ψR g)) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    let ψₙ := wkChar 𝔠 T ∅ .one ψR
    let qW₁ : QExpansion F R := (wkCoeff 1 𝔠 T ∅ ψR .one, fun _ ↦ x)
    let P_q : QExpansion F R := QExpansion.mul P qW₁ (QExpansion.map (algebraMap ℤ_[p] R) V)
    ∀ φ : R →+* ℂ,
      ∃ fP ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ),
        qExp P (1 + k') fP = QExpansion.map φ P_q ∧
        constTermMap P p (1 + k') 𝔫 fP =
          φ x • (φ ∘ fun g ↦ cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g)) := by
  intro 𝔫 ψₙ qW₁ P_q φ
  classical
  let φZ : ℤ_[p] →+* ℂ := φ.comp (algebraMap ℤ_[p] R)
  obtain ⟨fW1, hfW1_char, hqW1_map, hW1_const⟩ := hW1_spec φ
  obtain ⟨fV, hfV_char, hfV_q, hV_const'⟩ := lift_levelOne_V P p k' 𝔫 V cV hV_forms hcV_const R φ
  let fP := mulFn fW1 fV
  have hfP_char : fP ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) := by
    simpa only [mul_one] using mulFn_mem_ModularFormsChar hfW1_char hfV_char
  have hqP : qExp P (1 + k') fP = QExpansion.map φ P_q := by
    dsimp only [fP, P_q, qW₁]
    rw [qExp_mulFn P hfW1_char.1 hfV_char.1, hqW1_map, hfV_q, QExpansion.map_mul, QExpansion.map_comp]
  have hP_const : constTermMap P p (1 + k') 𝔫 fP =
      φ x • (φ ∘ fun g ↦ cuspInftyCharVec P hdiv h𝔫 R ψR g * algebraMap ℤ_[p] R (cV g)) := by
    funext g
    dsimp only [constTermMap, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [map_mul (f := φ) (cuspInftyCharVec P hdiv h𝔫 R ψR g),
      show φ (algebraMap ℤ_[p] R (cV g)) = φZ (cV g) from rfl]
    by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
    · rw [ite_eq_left hg, normConstTermAdelic]
      dsimp only [fP]
      rw [normConstTerm_mulFn P hfW1_char.1 hfV_char.1 (cuspRepOfGL P 𝔫 g)]
      have hW1_g : normConstTerm P 1 𝔫 fW1 (cuspRepOfGL P 𝔫 g) =
          φ (x * cuspInftyCharVec P hdiv h𝔫 R ψR g) := by
        have := hW1_const g
        change (if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
          normConstTerm P 1 𝔫 fW1 (cuspRepOfGL P 𝔫 g) else 0) = _ at this
        rwa [ite_eq_left hg] at this
      have hcV_g : cV (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) = cV g := by
        obtain ⟨_, hu, hg_eq⟩ := componentDecomp_spec P 𝔫 g
        have hrep : g = cuspRepToGL P (cuspRepOfGL P 𝔫 g) * (componentDecomp P 𝔫 g).2.2 := by
          simpa [cuspRepToGL, cuspRepOfGL] using hg_eq
        conv_rhs => rw [hrep]
        exact (hcV_Cpk.2.1 _ _ (K1_antitone_of_dvd (one_dvd 𝔫.1) hu)).symm
      rw [hW1_g, hV_const' (cuspRepOfGL P 𝔫 g), hcV_g, map_mul]; ring
    · rw [ite_eq_right hg]
      have hW1_0 := hW1_const g
      change (if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
        normConstTerm P 1 𝔫 fW1 (cuspRepOfGL P 𝔫 g) else 0) = _ at hW1_0
      rw [ite_eq_right hg, map_mul] at hW1_0
      calc (0 : ℂ) = 0 * φZ (cV g) := (zero_mul _).symm
        _ = (φ x * φ (cuspInftyCharVec P hdiv h𝔫 R ψR g)) * φZ (cV g) := by rw [hW1_0]
        _ = _ := by ring
  exact ⟨fP, hfP_char, hqP, hP_const⟩

theorem diff_constTerm_vanish {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) {R : Type} [CommRing R]
    (ψₙ : NarrowRayClassGroup 𝔫 →* Rˣ) (x : R) {k' : ℕ}
    (P_q G_k : QExpansion F R) (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R)
    (hspec_P : ∀ φ : R →+* ℂ,
      ∃ fP ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ),
        qExp P (1 + k') fP = QExpansion.map φ P_q ∧
        constTermMap P p (1 + k') 𝔫 fP = φ x • (φ ∘ v))
    (hGk_forms : G_k ∈ formsOverChar P (1 + k') 𝔫 R ψₙ)
    (hGk_const : ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) →
      qExp P (1 + k') f = QExpansion.map φ G_k →
      constTermMap P p (1 + k') 𝔫 f = φ ∘ v) :
    ∀ (φ : R →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) →
      qExp P (1 + k') f = QExpansion.map φ (P_q - x • G_k) →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
        normConstTerm P (1 + k') 𝔫 f 𝒜 = 0 := by
  intro φ f hf_char hqf 𝒜 h𝒜_unram
  obtain ⟨fP, hfP_char, hqP, hP_const⟩ := hspec_P φ
  have hG_inf : G_k ∈ ⨅ φ : R →+* ℂ,
      Submodule.comap (QExpansion.mapSemilinear φ)
        (qExpImage P (1 + k') (ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ))) :=
    hGk_forms.2
  rw [Submodule.mem_iInf] at hG_inf
  have hG_C := hG_inf φ
  rw [Submodule.mem_comap, QExpansion.mapSemilinear_apply] at hG_C
  obtain ⟨fG_hol, hfG_char, hfG_q⟩ := Submodule.mem_map.mp hG_C
  let fG : AdelicFn F := fG_hol.1
  change fG ∈ ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ) at hfG_char
  have hfG_q' : qExp P (1 + k') fG = QExpansion.map φ G_k := hfG_q
  have hdiff_q : qExp P (1 + k') (fP - φ x • fG) = qExp P (1 + k') f := by
    have h1 : qExp P (1 + k') (fP - φ x • fG) =
        qExp P (1 + k') fP - φ x • qExp P (1 + k') fG := by
      let fP_hol : holomorphicSubmodule := ⟨fP, ModularForms_le_holomorphic _ _ hfP_char.1⟩
      have hsub : (⟨fP - φ x • fG, ModularForms_le_holomorphic _ _
          ((ModularForms (1 + k') (K1 𝔫)).sub_mem hfP_char.1
            ((ModularForms (1 + k') (K1 𝔫)).smul_mem (φ x) hfG_char.1))⟩ :
          holomorphicSubmodule) = fP_hol - φ x • fG_hol := rfl
      simpa [qExpLinear, LinearMap.map_sub, LinearMap.map_smul] using
        congrArg (qExpLinear P (1 + k')) hsub
    rw [h1, hqP, hfG_q', hqf]
    ext 𝔪
    · change φ (P_q.1 𝔪) - φ x * φ (G_k.1 𝔪) = φ (P_q.1 𝔪 - x * G_k.1 𝔪)
      rw [φ.map_sub, φ.map_mul x (G_k.1 𝔪)]
    · change φ (P_q.2 𝔪) - φ x * φ (G_k.2 𝔪) = φ (P_q.2 𝔪 - x * G_k.2 𝔪)
      rw [φ.map_sub, φ.map_mul x (G_k.2 𝔪)]
  have hf_eq : f = fP - φ x • fG := by
    have hmod := (ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ)).sub_mem
      hfP_char ((ModularFormsChar (1 + k') 𝔫 ((Units.map φ.toMonoidHom).comp ψₙ)).smul_mem (φ x) hfG_char)
    exact qExp_injOn P (1 + k') 𝔫 hf_char.1 hmod.1 hdiff_q.symm
  have hf_sub : f = fP + (-φ x) • fG := by
    have h1 : fP + (-φ x) • fG = fP - φ x • fG := by ext z g; simp [sub_eq_add_neg]
    exact hf_eq.trans h1.symm
  have hsmulG : (-φ x) • fG ∈ ModularForms (1 + k') (K1 𝔫) :=
    (ModularForms (1 + k') (K1 𝔫)).smul_mem (-φ x) hfG_char.1
  rw [hf_sub, normConstTerm_add P hfP_char.1 hsmulG 𝒜,
    normConstTerm_smul P (-φ x) hfG_char.1 𝒜]
  have hconst_eq : ∀ {h : AdelicFn F}, h ∈ ModularForms (1 + k') (K1 𝔫) →
      normConstTerm P (1 + k') 𝔫 h 𝒜 =
        constTermMap P p (1 + k') 𝔫 h (cuspRepToGL P 𝒜) := fun {h} hh ↦ by
    have hg_unram : mkAdelicCusp 𝔫 (cuspRepToGL P 𝒜) ∈ CuspPUnram p 𝔫 := h𝒜_unram
    rw [constTermMap, ite_eq_left hg_unram, normConstTermAdelic,
      normConstTerm_eq_diff_mul_adelicNormConstTerm,
      normConstTerm_eq_diff_mul_adelicNormConstTerm]
    obtain ⟨_, hu, hg_eq⟩ := componentDecomp_spec P 𝔫 (cuspRepToGL P 𝒜)
    have hrep : cuspRepToGL P 𝒜 =
        cuspRepToGL P (cuspRepOfGL P 𝔫 (cuspRepToGL P 𝒜)) *
          (componentDecomp P 𝔫 (cuspRepToGL P 𝒜)).2.2 := by
      simpa [cuspRepToGL, cuspRepOfGL] using hg_eq
    conv_lhs => rw [hrep]
    rw [adelicNormConstTerm_mul_K1 hh hu]
  rw [hconst_eq hfP_char.1, hconst_eq hfG_char.1, hP_const, hGk_const φ fG hfG_char hfG_q]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

theorem diff_coeffModEq {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] (ψR : NarrowRayClassGroup 𝔠 →* Rˣ)
    {x : R} {m : ℕ} (hm : (p : R) ^ m ∈ Ideal.span {x})
    (V : QExpansion F ℤ_[p])
    (hV_c : ∀ 𝔪, (p : ℤ_[p]) ^ m ∣ V.coeff 𝔪)
    (hV_0 : ∀ c, (p : ℤ_[p]) ^ m ∣ V.const c - 1)
    (G_k : QExpansion F R) :
    let qW₁ : QExpansion F R := (wkCoeff 1 𝔠 T ∅ ψR .one, fun _ ↦ x)
    let P_q : QExpansion F R := QExpansion.mul P qW₁ (QExpansion.map (algebraMap ℤ_[p] R) V)
    QExpansion.CoeffModEq (Ideal.span {x}) (P_q - x • G_k)
      (coeffQExp (wkCoeff 1 𝔠 T ∅ ψR .one)) := by
  intro qW₁ P_q
  obtain ⟨qR, hqR_eq, hqR_mod⟩ := qExp_mul_hasseLift_coeffModEq (p := p) (P := P) (R := R) (E := R)
    (RingHom.id R) (fun _ ↦ rfl) (m := m) (d := 0) (W := qW₁)
    (wR := wkCoeff 1 𝔠 T ∅ ψR .one) (w0R := fun _ ↦ x)
    (fun _ ↦ rfl) (fun _ ↦ by change x = ((p : ℕ) : R) ^ 0 * x; rw [pow_zero, one_mul])
    (V := V) (by simpa using hV_c) (by simpa using hV_0)
  intro 𝔪
  have hP_coeff : P_q.coeff 𝔪 = qR 𝔪 := by
    change (QExpansion.mul P qW₁ (QExpansion.map (algebraMap ℤ_[p] R) V)).coeff 𝔪 = _
    exact (hqR_eq 𝔪).symm
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hqR_mod 𝔪)
  have h1 : P_q.coeff 𝔪 - wkCoeff 1 𝔠 T ∅ ψR .one 𝔪 ∈ Ideal.span {x} :=
    Ideal.mem_span_singleton.mpr ⟨t * s, by rw [hP_coeff, hs, ht]; ring⟩
  have h2 : (x • G_k).coeff 𝔪 ∈ Ideal.span {x} :=
    Ideal.mem_span_singleton.mpr ⟨G_k.coeff 𝔪, rfl⟩
  have heq : (P_q - x • G_k).coeff 𝔪 - (coeffQExp (wkCoeff 1 𝔠 T ∅ ψR .one)).coeff 𝔪 =
      (P_q.coeff 𝔪 - wkCoeff 1 𝔠 T ∅ ψR .one 𝔪) - (x • G_k).coeff 𝔪 := by
    simp only [coeffQExp, QExpansion.coeff, Prod.fst_sub, Pi.sub_apply]; ring
  rw [heq]; exact Ideal.sub_mem _ h1 h2

end CongruenceBase

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
