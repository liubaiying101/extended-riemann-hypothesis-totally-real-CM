module

public import Lib.HilbertGalois.Quaternion.BergmanKernelTranslate
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
public import Lib.HilbertGalois.Quaternion.QuadSigmaArch
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Data.Matrix.Countable

/-!
# The twisted action of `PΓ_c(𝔫₀)` on `GL₂⁺(F₀)/Z` and invariance of the twisted summand

* `QuadTwistedQuot F d 𝔫`: the set `GL₂⁺(F₀)/Z_{K₁(𝔫₀)}` with the twisted action
  `δ ⋆ γ = σ(δ) γ δ⁻¹` of `projGamma P₀ 𝔫₀ c`.
* `quadTwistedTerm`: the summand `φ(σ(g_c)⁻¹ γ g_c) K_k(σ z, γ z) conj j_k(γ, z) (Im z)^k` of the
  twisted diagonal kernel.
* `quadTwistedTerm_conj_smul`, `quadTwistedTerm_out_smul`: its invariance under
  `(γ, z) ↦ (δ ⋆ γ, δ z)`, the hypothesis of orbit unfolding.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- `GL₂⁺(F)/Z_{K₁(𝔫)}` is countable. -/
theorem countable_GL2PlusQuot {F : Type*} [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) :
    Countable (GL2PlusQuot 𝔫) := by
  have hF : Countable F := by
    let b := Module.Basis.ofVectorSpace ℚ F
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ F) := Module.Finite.finite_basis b
    exact Function.Injective.countable b.equivFun.injective
  have hM : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstance
  have hGL : Countable (GL (Fin 2) F) :=
    Function.Injective.countable (f := fun g : GL (Fin 2) F ↦ (g.1, g⁻¹.1))
      fun g₁ g₂ h ↦ Units.ext (Prod.ext_iff.mp h).1
  exact Quotient.countable

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ}

omit [NumberField F] in
theorem quadSigmaGL2_scalar (a : (quadExtField F d)ˣ) :
    quadSigmaGL2 F d (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadSigmaGL2, Matrix.GeneralLinearGroup.map_apply,
      Matrix.GeneralLinearGroup.coe_scalar]

/-- `σ` preserves the central units of `K₁(𝔫₀)`. -/
theorem quadSigmaGL2_mem_gl2CenterUnitsIn (𝔫 : (Ideal (𝓞 F))⁰)
    {a : GL (Fin 2) (quadExtField F d)} (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    quadSigmaGL2 F d a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
  obtain ⟨⟨α, rfl⟩, haK⟩ := ha
  refine ⟨⟨Units.map (quadExtGalAut F d).toRingHom.toMonoidHom α,
    (quadSigmaGL2_scalar F α).symm⟩, ?_⟩
  change diagEmb (quadSigmaGL2 F d _) ∈ K1 (quadExtLevel F d 𝔫)
  rw [← quadSigmaGL2Adele_diagEmb]
  exact quadSigmaGL2Adele_mem_K1 F 𝔫 haK

/-- Well-definedness of the twisted action modulo central units. -/
theorem quadTwistedConj_rel (𝔫 : (Ideal (𝓞 F))⁰) {δ₁ δ₂ γ₁ γ₂ : GL (Fin 2) (quadExtField F d)}
    (ha : δ₁⁻¹ * δ₂ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫))
    (hb : γ₁⁻¹ * γ₂ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    (quadSigmaGL2 F d δ₁ * γ₁ * δ₁⁻¹)⁻¹ * (quadSigmaGL2 F d δ₂ * γ₂ * δ₂⁻¹) ∈
      gl2CenterUnitsIn (quadExtLevel F d 𝔫) := by
  have hσa := quadSigmaGL2_mem_gl2CenterUnitsIn F 𝔫 ha
  rw [map_mul, map_inv] at hσa
  rw [← QuotientGroup.eq_one_iff] at ha hb hσa ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at ha hb hσa ⊢
  rw [← ha, ← hb, ← hσa]

/-- `GL₂⁺(F₀)/Z_{K₁(𝔫₀)}`, carrying the twisted action of `projGamma P₀ 𝔫₀ c`. -/
def QuadTwistedQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  GL2PlusQuot (quadExtLevel F d 𝔫)

instance instCountableQuadTwistedQuot (𝔫 : (Ideal (𝓞 F))⁰) : Countable (QuadTwistedQuot F d 𝔫) :=
  countable_GL2PlusQuot (quadExtLevel F d 𝔫)

/-- The class of `γ ∈ GL₂⁺(F₀)`. -/
def QuadTwistedQuot.mk (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL2Plus (quadExtField F d)) :
    QuadTwistedQuot F d 𝔫 :=
  (QuotientGroup.mk γ : GL2PlusQuot (quadExtLevel F d 𝔫))

/-- A representative in `GL₂⁺(F₀)`. -/
def QuadTwistedQuot.out {𝔫 : (Ideal (𝓞 F))⁰} (y : QuadTwistedQuot F d 𝔫) :
    GL2Plus (quadExtField F d) :=
  Quotient.out (y : GL2PlusQuot (quadExtLevel F d 𝔫))

theorem QuadTwistedQuot.mk_out {𝔫 : (Ideal (𝓞 F))⁰} (y : QuadTwistedQuot F d 𝔫) :
    QuadTwistedQuot.mk F 𝔫 (QuadTwistedQuot.out F y) = y :=
  QuotientGroup.out_eq' (y : GL2PlusQuot (quadExtLevel F d 𝔫))

variable [NumberField.IsTotallyReal (quadExtField F d)]

/-- `σ(δ) γ δ⁻¹` as an element of `GL₂⁺(F₀)`. -/
def quadTwistedConjPlus (δ γ : GL2Plus (quadExtField F d)) : GL2Plus (quadExtField F d) :=
  ⟨quadSigmaGL2 F d δ.1 * γ.1 * δ.1⁻¹,
    mul_mem (mul_mem (quadSigmaGL2_mem_GL2Plus F δ.2) γ.2) (inv_mem δ.2)⟩

/-- Twisted action `δ ⋆ γ = σ(δ) γ δ⁻¹` of `projGamma P₀ 𝔫₀ c` on `QuadTwistedQuot F d 𝔫`. -/
instance instMulActionProjGammaQuadTwistedQuot (P₀ : PolarizationData (quadExtField F d))
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) :
    MulAction (projGamma P₀ (quadExtLevel F d 𝔫) c) (QuadTwistedQuot F d 𝔫) where
  smul q y := Quotient.liftOn₂' q (y : GL2PlusQuot (quadExtLevel F d 𝔫))
    (fun (δ : Gamma P₀ (quadExtLevel F d 𝔫) c) (γ : GL2Plus (quadExtField F d)) ↦
      QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ γ))
    (fun δ₁ γ₁ δ₂ γ₂ hδ hγ ↦ QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
      (quadTwistedConj_rel F 𝔫
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hδ))
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hγ)))))
  one_smul y := by
    obtain ⟨γ, rfl⟩ : ∃ γ, QuadTwistedQuot.mk F 𝔫 γ = y := ⟨_, QuadTwistedQuot.mk_out F y⟩
    change QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨1, _⟩ γ) = QuadTwistedQuot.mk F 𝔫 γ
    congr 1; apply Subtype.ext
    change quadSigmaGL2 F d 1 * γ.1 * 1⁻¹ = γ.1
    rw [map_one, one_mul, inv_one, mul_one]
  mul_smul q₁ q₂ y := by
    obtain ⟨γ, rfl⟩ : ∃ γ, QuadTwistedQuot.mk F 𝔫 γ = y := ⟨_, QuadTwistedQuot.mk_out F y⟩
    induction q₁ using QuotientGroup.induction_on with | H δ₁ =>
    induction q₂ using QuotientGroup.induction_on with | H δ₂ =>
    rw [← QuotientGroup.mk_mul]
    change QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨δ₁.1 * δ₂.1, _⟩ γ) =
      QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨δ₁.1, _⟩
        (quadTwistedConjPlus F ⟨δ₂.1, _⟩ γ))
    congr 1; apply Subtype.ext
    change quadSigmaGL2 F d (δ₁.1 * δ₂.1) * γ.1 * (δ₁.1 * δ₂.1)⁻¹ =
      quadSigmaGL2 F d δ₁.1 * (quadSigmaGL2 F d δ₂.1 * γ.1 * δ₂.1⁻¹) * δ₁.1⁻¹
    rw [map_mul]; group

omit [NumberField.IsTotallyReal (quadExtField F d)] in
theorem quadTwisted_mk_smul (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d)) (δ : Gamma P₀ (quadExtLevel F d 𝔫) c)
    (γ : GL2Plus (quadExtField F d)) :
    (QuotientGroup.mk δ : projGamma P₀ (quadExtLevel F d 𝔫) c) • QuadTwistedQuot.mk F 𝔫 γ =
      QuadTwistedQuot.mk F 𝔫 (quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ γ) :=
  rfl

/-- The summand of the twisted diagonal kernel, with the weight factor `(Im z)^k`. -/
def quadTwistedTerm (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d))
    (γ : GL (Fin 2) (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
  bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
    (quadSigmaHalfSpace F d z) z γ * ((prodIm z) ^ k : ℂ)

theorem quadTwistedTerm_mul_center (P₀ : PolarizationData (quadExtField F d)) {k : ℕ}
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    {γ a : GL (Fin 2) (quadExtField F d)} (hγ : γ ∈ GL2Plus (quadExtField F d))
    (ha : a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedTerm F P₀ k φ c (γ * a) z = quadTwistedTerm F P₀ k φ c γ z := by
  simp only [quadTwistedTerm]
  rw [bergmanTranslateTerm_mul_center P₀ (quadExtLevel F d 𝔫) hZ₀ hφ _ c _ z hγ ha]

private lemma twisted_algebra_aux (φv B' B a ca c1 c2 c3 P : ℂ) (h1 : B' * a * c1 = B)
    (h2 : c3 * ca = 1) : φv * B' * (c1 * c2 * c3) * (a * ca * P) = φv * B * c2 * P := by
  linear_combination (φv * c2 * P * c3 * ca) * h1 + (φv * B * c2 * P) * h2

/-- **Invariance of the twisted summand** under `(γ, z) ↦ (σ(δ) γ δ⁻¹, δ z)`, `δ ∈ Γ_c(𝔫₀)`. -/
theorem quadTwistedTerm_conj_smul
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    {δ γ : GL (Fin 2) (quadExtField F d)} (hδ : δ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c)
    (hγ : γ ∈ GL2Plus (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedTerm F P₀ k φ c (quadSigmaGL2 F d δ * γ * δ⁻¹) (δ • z) =
      quadTwistedTerm F P₀ k φ c γ z := by
  have hδ_pos : δ ∈ GL2Plus (quadExtField F d) := hδ.1
  have hσδ : quadSigmaGL2 F d δ ∈ GL2Plus (quadExtField F d) := quadSigmaGL2_mem_GL2Plus F hδ_pos
  obtain ⟨u, hu, hu_eq⟩ := hδ.2
  have h1 : componentRep P₀ c * u * (componentRep P₀ c)⁻¹ = diagEmb δ := hu_eq
  have h2 : diagEmb (quadSigmaGL2 F d δ) = quadSigmaGL2Adele F d (componentRep P₀ c) *
      quadSigmaGL2Adele F d u * (quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ := by
    rw [← quadSigmaGL2Adele_diagEmb, ← h1, map_mul, map_mul, map_inv]
  have h3 : diagEmb δ⁻¹ = componentRep P₀ c * u⁻¹ * (componentRep P₀ c)⁻¹ := by
    rw [map_inv, ← h1]; group
  have hφ' : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
        diagEmb (quadSigmaGL2 F d δ * γ * δ⁻¹) * componentRep P₀ c) =
      φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) := by
    have harg : (quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (quadSigmaGL2 F d δ * γ * δ⁻¹) * componentRep P₀ c =
        quadSigmaGL2Adele F d u * ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ *
          componentRep P₀ c) * u⁻¹ := by
      rw [map_mul, map_mul, h2, h3]; group
    rw [harg, hφ.2.1 _ (inv_mem hu), hφ.1 _ (quadSigmaGL2Adele_mem_K1 F 𝔫 hu)]
  have hsmul : (quadSigmaGL2 F d δ * γ * δ⁻¹) • (δ • z) = quadSigmaGL2 F d δ • (γ • z) := by
    rw [← mul_smul, show quadSigmaGL2 F d δ * γ * δ⁻¹ * δ = quadSigmaGL2 F d δ * γ by group,
      mul_smul]
  have hB := bergmanKernel_smul k hσδ (quadSigmaHalfSpace F d z) (γ • z)
  rw [automorphyFactor_quadSigma F hσ] at hB
  have hinv : conj (automorphyFactor (k : ℤ) δ⁻¹ (δ • z)) *
      conj (automorphyFactor (k : ℤ) δ z) = 1 := by
    rw [← map_mul, automorphyFactor_inv_smul_mul (k : ℤ) hδ_pos, map_one]
  simp only [quadTwistedTerm, bergmanTranslateTerm]
  rw [hφ', hsmul, quadSigmaHalfSpace_smul F,
    automorphyFactor_mul_of_mem (k : ℤ) (mul_mem hσδ hγ) (inv_mem hδ_pos) (δ • z), inv_smul_smul,
    automorphyFactor_mul_of_mem (k : ℤ) hσδ hγ z, map_mul, map_mul, prodIm_smul_eq k hδ_pos z]
  exact twisted_algebra_aux _ _ _ _ _ _ _ _ _ hB hinv

/-- Invariance of the twisted summand on `QuadTwistedQuot`, in the form used by orbit unfolding. -/
theorem quadTwistedTerm_out_smul
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫)
    (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F (q • y)).1 (q • z) =
      quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z := by
  have hq_smul : q • z = q.out.1 • z := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  set γ' : GL2Plus (quadExtField F d) :=
    quadTwistedConjPlus F ⟨q.out.1, q.out.2.1⟩ (QuadTwistedQuot.out F y) with hγ'
  have hqy : q • y = QuadTwistedQuot.mk F 𝔫 γ' := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuadTwistedQuot.mk_out F y]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
    ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ'
  have ha_mem : a.1.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := Subgroup.mem_subgroupOf.mp a.2
  have hout : (QuadTwistedQuot.out F (q • y)).1 = γ'.1 * a.1.1 := by
    rw [hqy]; exact congrArg Subtype.val ha
  rw [hq_smul, hout, quadTwistedTerm_mul_center F P₀ 𝔫 hZ₀ hφ c γ'.2 ha_mem]
  exact quadTwistedTerm_conj_smul F hσ P₀ k 𝔫 hφ c q.out.2 (QuadTwistedQuot.out F y).2 z

end Lib.HilbertGalois
