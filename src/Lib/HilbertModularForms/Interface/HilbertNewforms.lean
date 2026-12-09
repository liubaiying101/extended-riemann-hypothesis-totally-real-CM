module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Hecke.Operators
import Mathlib.Tactic.TypeStar

/-!
# Hilbert newform theory, Petersson inner product, and Casselman principal series

Defines `HilbertNewformProp`, bundling Petersson inner product data (`PeterssonData`), newforms and
Strong Multiplicity One (`oldSpace`, `IsNormalizedNewform`, `oldSpanOfNewform`), reducedness of
ordinary Hecke algebras (`OrdinaryHeckeReducedOddProp` and `OrdinaryHeckeReducedDyadicProp`),
finite-adele identifications (`finiteAdeleEquiv` and `gl2FiniteAdeleEquiv`), Hecke-algebra eigenform
lifting (`exists_eigenform_of_heckeAlgHom`), the Siegel coefficient bound (`siegel_coeff_bound`), and
local `GL₂(F_𝔭)` Casselman principal series (`LocalPrincipalSeries`,
`casselman_ordinary_principalSeries`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### Item (iv): Bridge `FiniteAdeleRing (𝓞 F) F ≃+* New.𝔸f F` -/

/-- Canonical ring isomorphism identifying Mathlib's `FiniteAdeleRing (𝓞 F) F` with `New.𝔸f F`. -/
def finiteAdeleEquiv (F : Type*) [Field F] [NumberField F] :
    FiniteAdeleRing (𝓞 F) F ≃+* New.𝔸f F := RingEquiv.refl _

/-- Induced group isomorphism `GL₂(𝔸ᶠ[𝓞 F, F]) ≃* GL₂(New.𝔸f F)`. -/
def gl2FiniteAdeleEquiv (F : Type*) [Field F] [NumberField F] :
    GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) ≃* GL (Fin 2) (New.𝔸f F) := MulEquiv.refl _

/-- Narrow ray class transition map `G_𝔫^+ →* G_𝔪^+` for `𝔪 ∣ 𝔫`. -/
def narrowClassMap {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (h : 𝔪.1 ∣ 𝔫.1) :
    NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup 𝔪 :=
  classMap (𝔪 := narrowRayModulus 𝔪) (𝔫 := narrowRayModulus 𝔫)
    (Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩)

/-! ### Item (i): Petersson inner product data -/

theorem diamond_mem_CuspForms [NumberField.IsTotallyReal F] {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    diamond 𝔫 𝔞 f ∈ CuspForms k (K1 𝔫) := by
  have hcent : ∀ x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      x * scalarGL (primeToIdele 𝔫 𝔞) = scalarGL (primeToIdele 𝔫 𝔞) * x := fun x ↦ by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm]
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
      mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩,
      fun g ↦ hf.1.1.2 (g * scalarGL (primeToIdele 𝔫 𝔞))⟩,
      fun g ↦ hf.1.2 (g * scalarGL (primeToIdele 𝔫 𝔞))⟩,
      fun g ↦ hf.2 (g * scalarGL (primeToIdele 𝔫 𝔞))⟩
  · simpa [diamond, rightTranslate, mul_assoc] using
      mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * scalarGL (primeToIdele 𝔫 𝔞))
  · have h := mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (g * scalarGL (primeToIdele 𝔫 𝔞))
    change f z (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = f z (g * scalarGL (primeToIdele 𝔫 𝔞))
    rw [mul_assoc, hcent u, ← mul_assoc]; exact h

/-- Hermitian Petersson inner product on `S_k(K₁(𝔫))` (linear in the second argument), with
unitary diamond operators and `⟨𝔮⟩`-adjoint good Hecke operators `T_𝔮` (`𝔮 ∤ 𝔫`). -/
structure PeterssonData (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) where
  inner : CuspForms k (K1 𝔫) → CuspForms k (K1 𝔫) → ℂ
  inner_add_right : ∀ f g₁ g₂, inner f (g₁ + g₂) = inner f g₁ + inner f g₂
  inner_smul_right : ∀ (a : ℂ) f g, inner f (a • g) = a * inner f g
  conj_symm : ∀ f g, starRingEnd ℂ (inner f g) = inner g f
  pos_def : ∀ f, f ≠ 0 → 0 < (inner f f).re ∧ (inner f f).im = 0
  diamond_unitary : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (f g : CuspForms k (K1 𝔫)),
    inner ⟨diamond 𝔫 𝔞 f.1, diamond_mem_CuspForms 𝔞 f.2⟩
      ⟨diamond 𝔫 𝔞 g.1, diamond_mem_CuspForms 𝔞 g.2⟩ = inner f g
  heckeT_adjoint : ∀ (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔮 : HeightOneSpectrum (𝓞 F)),
    ¬ 𝔮.asIdeal ∣ 𝔫.1 → ∀ (f g : AdelicFn F)
      (hf : f ∈ CuspFormsChar k 𝔫 χ) (hg : g ∈ CuspFormsChar k 𝔫 χ),
    inner ⟨heckeT k 𝔫 (primeIdeal0 𝔮) f, heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hf)⟩
      ⟨g, CuspFormsChar_le_CuspForms k 𝔫 χ hg⟩ =
      (charOnIdeal χ 𝔮.asIdeal)⁻¹ *
        inner ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ hf⟩
          ⟨heckeT k 𝔫 (primeIdeal0 𝔮) g, heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hg)⟩

/-! ### Items (ii) & (v): Newforms, oldspaces, and Hecke-algebra generators -/

section NewformDefs

variable [NumberField.IsTotallyReal F]

/-- The oldspace `S_k^{\mathrm{old}}(𝔫, χ) ≤ S_k(𝔫, χ)` spanned by level-raised cusp forms from
proper divisors `𝔪 ∣ 𝔫`. -/
def oldSpace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    Submodule ℂ (AdelicFn F) :=
  ⨆ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (_hne : 𝔪 ≠ 𝔫)
    (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ) (_hχ : χ₀.comp (narrowClassMap hdiv) = χ)
    (𝔡 : (Ideal (𝓞 F))⁰) (_h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1),
    (CuspFormsChar k 𝔪 χ₀).map (levelRaise k 𝔡)

/-- A normalized Hilbert cuspidal newform `f ∈ S_k(𝔫, χ)` with `c(1, f) = 1`. -/
def IsNormalizedNewform (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (f : AdelicFn F) : Prop :=
  f ∈ CuspFormsChar k 𝔫 χ ∧ (qExp P k f).coeff 1 = 1 ∧
    (∀ v : HeightOneSpectrum (𝓞 F),
      heckeT k 𝔫 (primeIdeal0 v) f = (qExp P k f).coeff (primeIdeal0 v) • f) ∧
    (∀ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1), 𝔪 ≠ 𝔫 →
      ∀ (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ), χ₀.comp (narrowClassMap hdiv) = χ →
        ∀ g ∈ CuspFormsChar k 𝔪 χ₀, g ≠ 0 →
          (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
            heckeT k 𝔪 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g) →
          False)

/-- The oldclass `V_f(𝔫) = span_ℂ { f |_𝔡 : 𝔪 𝔡 ∣ 𝔫 }` attached to a newform `f` of level `𝔪`. -/
def oldSpanOfNewform (k : ℤ) (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (f : AdelicFn F) :
    Submodule ℂ (AdelicFn F) :=
  Submodule.span ℂ {g | ∃ 𝔡 : (Ideal (𝓞 F))⁰, (𝔪 * 𝔡).1 ∣ 𝔫.1 ∧ g = levelRaise k 𝔡 f}

end NewformDefs

/-- Canonical generator `T_v` (or `U_v`) inside `Lib.BrumerStark.heckeAlgebraOn`. -/
def heckeAlgGen {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M) (v : S) :
    Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM :=
  ⟨(heckeQ k 𝔫 ψ (primeIdeal0 v.1)).restrict (hM v.1 v.2), Algebra.subset_adjoin ⟨v, rfl⟩⟩

/-! ### Item (vii): Local `GL₂(F_𝔭)` embedding and principal-series representations -/

/-- Matrix in `M₂(𝔸ᶠ)` equal to `M` at `𝔭` and `1` at all other finite places. -/
def singlePlaceMatrix (𝔭 : HeightOneSpectrum (𝓞 F))
    (M : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) :
    Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  open Classical in
  Matrix.of fun i j ↦
    ⟨fun v ↦ if h : v = 𝔭 then h ▸ M i j else if i = j then 1 else 0,
      Filter.eventually_cofinite.mpr <|
        (Set.finite_singleton 𝔭).subset fun v hv ↦ by
          classical
          by_contra hne
          have hne' : v ≠ 𝔭 := Set.mem_singleton_iff.not.mp hne
          apply hv
          change (if h : v = 𝔭 then h ▸ M i j else if i = j then 1 else 0) ∈
            v.adicCompletionIntegers F
          rw [dite_eq_right hne']
          split_ifs <;> simp [one_mem, zero_mem]⟩

theorem singlePlaceMatrix_one (𝔭 : HeightOneSpectrum (𝓞 F)) :
    singlePlaceMatrix 𝔭 1 = 1 := by
  classical
  apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  change (if h : v = 𝔭 then h ▸ (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j
    else if i = j then 1 else 0) = ((1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v
  by_cases h : v = 𝔭
  · subst h; simp only [↓reduceDIte, Matrix.one_apply]; split_ifs <;> rfl
  · rw [dite_eq_right h]; simp only [Matrix.one_apply]; split_ifs <;> rfl

private theorem singlePlaceMatrix_apply (𝔭 : HeightOneSpectrum (𝓞 F))
    (M : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) (i j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    (singlePlaceMatrix 𝔭 M i j) v =
      open Classical in if h : v = 𝔭 then h ▸ M i j else if i = j then 1 else 0 := rfl

theorem singlePlaceMatrix_mul (𝔭 : HeightOneSpectrum (𝓞 F))
    (M N : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) :
    singlePlaceMatrix 𝔭 (M * N) = singlePlaceMatrix 𝔭 M * singlePlaceMatrix 𝔭 N := by
  classical
  apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  change (singlePlaceMatrix 𝔭 (M * N) i j) v = ((singlePlaceMatrix 𝔭 M * singlePlaceMatrix 𝔭 N) i j) v
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_two]
  change _ = (singlePlaceMatrix 𝔭 M i 0) v * (singlePlaceMatrix 𝔭 N 0 j) v +
    (singlePlaceMatrix 𝔭 M i 1) v * (singlePlaceMatrix 𝔭 N 1 j) v
  simp only [singlePlaceMatrix_apply]
  by_cases h : v = 𝔭
  · subst h; simp only [↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> simp [h]

/-- Embedding `GL₂(F_𝔭) →* GL₂(𝔸ᶠ)` acting at `𝔭` and as `1` at all other finite places. -/
def singlePlaceGL (𝔭 : HeightOneSpectrum (𝓞 F)) :
    GL (Fin 2) (New.LocField 𝔭) →* GL (Fin 2) 𝔸ᶠ[𝓞 F, F] where
  toFun g := ⟨singlePlaceMatrix 𝔭 g.1, singlePlaceMatrix 𝔭 g.2,
    by rw [← singlePlaceMatrix_mul, g.3, singlePlaceMatrix_one],
    by rw [← singlePlaceMatrix_mul, g.4, singlePlaceMatrix_one]⟩
  map_one' := Units.ext (singlePlaceMatrix_one 𝔭)
  map_mul' g₁ g₂ := Units.ext (singlePlaceMatrix_mul 𝔭 g₁.1 g₂.1)

/-- The `GL₂(F_𝔭)`-subrepresentation of `AdelicFn F` generated by right translations of `f`. -/
def localSubrep (𝔭 : HeightOneSpectrum (𝓞 F)) (f : AdelicFn F) : Submodule ℂ (AdelicFn F) :=
  Submodule.span ℂ (Set.range fun g : GL (Fin 2) (New.LocField 𝔭) ↦
    rightTranslate (singlePlaceGL 𝔭 g) f)

theorem rightTranslate_mem_localSubrep (𝔭 : HeightOneSpectrum (𝓞 F)) (f : AdelicFn F)
    (g : GL (Fin 2) (New.LocField 𝔭)) {v : AdelicFn F} (hv : v ∈ localSubrep 𝔭 f) :
    rightTranslate (singlePlaceGL 𝔭 g) v ∈ localSubrep 𝔭 f := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨h, rfl⟩
    have hmul : rightTranslate (singlePlaceGL 𝔭 g) (rightTranslate (singlePlaceGL 𝔭 h) f) =
        rightTranslate (singlePlaceGL 𝔭 (g * h)) f := by ext z x; simp [rightTranslate, map_mul, mul_assoc]
    rw [hmul]; exact Submodule.subset_span ⟨g * h, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Unramified local character predicate on `F_𝔭ˣ`. -/
def IsUnramifiedLocChar (𝔭 : HeightOneSpectrum (𝓞 F)) (μ : (New.LocField 𝔭)ˣ →* ℂˣ) : Prop :=
  ∀ u : (New.LocInt 𝔭)ˣ, μ (Units.map (New.LocInt 𝔭).subtype.toMonoidHom u) = 1
/-- Normalized `𝔭`-adic absolute value `|x|_𝔭 = q_𝔭^{-ord_𝔭(x)}` on `F_𝔭ˣ`. -/
def locAbsVal (𝔭 : HeightOneSpectrum (𝓞 F)) (x : (New.LocField 𝔭)ˣ) : ℝ :=
  (New.FinPlace.q 𝔭 : ℝ) ^ (WithZero.log (Valued.v (x : New.LocField 𝔭)))
/-- Local component `ψ_𝔭 : F_𝔭ˣ →* ℂˣ` of a narrow ray class character `ψ : G_𝔫^+ →* ℂˣ`. -/
def localCentralChar {𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : (New.LocField 𝔭)ˣ →* ℂˣ :=
  (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) ψ).toMonoidHom.comp
    (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F 𝔭)
/-- Smooth normalized principal-series representation `Ind_B^{GL₂(F_𝔭)}(μ₁, μ₂)`. -/
def LocalPrincipalSeries (𝔭 : HeightOneSpectrum (𝓞 F)) (μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ) :
    Submodule ℂ (GL (Fin 2) (New.LocField 𝔭) → ℂ) where
  carrier := {φ | (∃ U : Subgroup (GL (Fin 2) (New.LocField 𝔭)),
      IsOpen (U : Set (GL (Fin 2) (New.LocField 𝔭))) ∧ ∀ u ∈ U, ∀ g, φ (g * u) = φ g) ∧
    (∀ (a d : (New.LocField 𝔭)ˣ) (b : New.LocField 𝔭) (g : GL (Fin 2) (New.LocField 𝔭)),
      φ (TauCeti.diagGL ![a, d] * Matrix.GeneralLinearGroup.upperRightHom b * g) =
        (μ₁ a : ℂ) * (μ₂ d : ℂ) * ((locAbsVal 𝔭 (a * d⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ g)}
  zero_mem' := ⟨⟨⊤, isOpen_univ, fun _ _ _ ↦ rfl⟩, fun _ _ _ _ ↦ by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    rcases h₁.1 with ⟨U₁, hU₁, hinv₁⟩; rcases h₂.1 with ⟨U₂, hU₂, hinv₂⟩
    refine ⟨⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun u hu g ↦ by simp [hinv₁ u hu.1 g, hinv₂ u hu.2 g]⟩,
      fun a d b g ↦ by rw [Pi.add_apply, Pi.add_apply, h₁.2 a d b g, h₂.2 a d b g]; ring⟩
  smul_mem' c {φ} h := by
    rcases h.1 with ⟨U, hU, hinv⟩
    refine ⟨⟨U, hU, fun u hu g ↦ by simp [hinv u hu g]⟩,
      fun a d b g ↦ by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h.2 a d b g]; ring⟩

/-! ### `HilbertNewformProp` -/

/-- **Frozen seam `S-#5`** (`T-NEWF`, Phase II Wave 0): unified newform, Petersson, reducedness,
Hecke-lifting, Siegel-bound, and local Casselman contract shared by `SillimanPillar` and
`GaloisPillar`. -/
structure HilbertNewformProp : Prop where
  /-- (i) Existence of the Petersson inner product on `S_k(K₁(𝔫))` (`k ≥ 2`). -/
  petersson :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰), Nonempty (PeterssonData F k 𝔫)
  /-- (ii) Strong Multiplicity One for normalized newforms. -/
  strongMultiplicityOne :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
        (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (f₁ f₂ : AdelicFn F),
        IsNormalizedNewform P k 𝔫₁ χ₁ f₁ → IsNormalizedNewform P k 𝔫₂ χ₂ f₂ →
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫₁.1 → ¬ v.asIdeal ∣ 𝔫₂.1 →
          charOnIdeal χ₁ v.asIdeal = charOnIdeal χ₂ v.asIdeal) →
        (∃ S : Finset (HeightOneSpectrum (𝓞 F)),
          ∀ v ∉ S, (qExp P k f₁).coeff (primeIdeal0 v) = (qExp P k f₂).coeff (primeIdeal0 v)) →
        𝔫₁ = 𝔫₂ ∧ f₁ = f₂
  /-- (ii) Atkin–Lehner–Miyake–Casselman direct-sum decomposition `S_k(𝔫, χ) = ⨁ V_{f_i}`. -/
  directSumDecomp :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ),
        ∃ (ι : Type) (_ : Fintype ι) (𝔪 : ι → (Ideal (𝓞 F))⁰)
          (hdiv : ∀ i, (𝔪 i).1 ∣ 𝔫.1) (χ₀ : ∀ i, NarrowRayClassGroup (𝔪 i) →* ℂˣ)
          (f : ι → AdelicFn F),
          (∀ i, (χ₀ i).comp (narrowClassMap (hdiv i)) = χ) ∧
          (∀ i, IsNormalizedNewform P k (𝔪 i) (χ₀ i) (f i)) ∧
          (∀ i j, i ≠ j → f i ≠ f j) ∧
          (iSupIndep fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (f i)) ∧
          (⨆ i, oldSpanOfNewform k 𝔫 (𝔪 i) (f i)) = CuspFormsChar k 𝔫 χ
  /-- (ii) Annihilating polynomial of `U_𝔭` on the oldclass `V_f(𝔫)`. -/
  heckeU_charpoly_on_oldSpan :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (_hdiv : 𝔪.1 ∣ 𝔫.1) (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ)
        (f : AdelicFn F), IsNormalizedNewform P k 𝔪 χ₀ f →
      ∀ (𝔭 : HeightOneSpectrum (𝓞 F)), 𝔭.asIdeal ∣ 𝔫.1 →
        let U : Module.End ℂ (AdelicFn F) := heckeU k 𝔫 (primeIdeal0 𝔭)
        let b := (narrowRayModulus 𝔫).exponent 𝔭
        let a := (narrowRayModulus 𝔪).exponent 𝔭
        let c𝔭 := (qExp P k f).coeff (primeIdeal0 𝔭)
        ∀ g ∈ oldSpanOfNewform k 𝔫 𝔪 f,
          (𝔭.asIdeal ∣ 𝔪.1 →
            (U ^ (b - a) * (U - c𝔭 • (1 : Module.End ℂ (AdelicFn F)))) g = 0) ∧
          (¬ 𝔭.asIdeal ∣ 𝔪.1 →
            (U ^ (b - 1) * (U ^ 2 - c𝔭 • U +
              (charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat) •
                (1 : Module.End ℂ (AdelicFn F)))) g = 0)
  /-- (iii) Frozen Contract `#7(d-odd)`: reducedness of odd-`ℓ` ordinary Hecke algebras. -/
  ordinaryHeckeReducedOdd : Lib.BrumerStark.OrdinaryHeckeReducedOddProp
  /-- (iii) Frozen Contract `#7(d-dy)`: reducedness of dyadic ordinary Hecke algebras. -/
  ordinaryHeckeReducedDyadic : Lib.BrumerStark.OrdinaryHeckeReducedDyadicProp
  /-- (v) Lifting any complex specialization `φ : heckeAlgebraOn ... →+* ℂ` to a nonzero
  simultaneous eigenform `f ∈ CuspFormsChar k 𝔫 ψ_φ`. -/
  exists_eigenform_of_heckeAlgHom :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k →
      ∀ (𝔫 : (Ideal (𝓞 F))⁰)
        (O R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
        [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R]
        (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
        (M : Submodule R (QExpansion F R)) [Module.Finite R M],
        M ≤ cuspFormsOverChar P k 𝔫 R ψ →
        ∀ (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
          (φ : Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM →+* ℂ),
          let φR : R →+* ℂ := φ.comp (algebraMap R _)
          ∃ f ∈ CuspFormsChar k 𝔫 ((Units.map φR.toMonoidHom).comp ψ),
            f ≠ 0 ∧ ∀ v : S,
              heckeT k 𝔫 (primeIdeal0 v.1) f = φ (heckeAlgGen k 𝔫 ψ S M hM v) • f
  /-- (vi) Siegel-domain cusp-form coefficient bound `‖c(𝔪, f)‖ ≤ C · (N 𝔪)^{k/2}`. -/
  siegel_coeff_bound :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 1 ≤ k →
      ∀ (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (f : AdelicFn F),
        f ∈ CuspFormsChar k 𝔫 χ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔪 : (Ideal (𝓞 F))⁰,
          ‖(qExp P k f).coeff 𝔪‖ ≤ C * (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k : ℝ) / 2)
  /-- (vii) Local `GL₂(F_𝔭)` Casselman principal-series characterization of `ℓ`-ordinary
  simultaneous eigenforms of weight `k ≥ 3`. -/
  casselman_ordinary_principalSeries :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (k : ℤ), 3 ≤ k →
      ∀ (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
        (𝔭 : HeightOneSpectrum (𝓞 F)), (ℓ : 𝓞 F) ∈ 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔫.1 →
      ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
        [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (ι : O →+* ℂ) (u : Oˣ)
        (f : AdelicFn F), f ∈ CuspFormsChar k 𝔫 ψ → f ≠ 0 →
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
          ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f) →
        heckeU k 𝔫 (primeIdeal0 𝔭) f = ι (u : O) • f →
        ∃ (μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ)
          (e : localSubrep 𝔭 f ≃ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂),
          Continuous μ₁ ∧ Continuous μ₂ ∧ IsUnramifiedLocChar 𝔭 μ₁ ∧
          (μ₁ (New.uniformizer 𝔭) : ℂ) *
            (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) = ι (u : O) ∧
          μ₁ * μ₂ = localCentralChar ψ 𝔭 ∧
          ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f),
            (e ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
              rightTranslate_mem_localSubrep 𝔭 f g v.2⟩).1 = fun x ↦ (e v).1 (x * g)

end Lib.HilbertModularForms
