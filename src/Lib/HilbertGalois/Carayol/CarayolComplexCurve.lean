module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Complex uniformization of the Carayol Shimura curve `Sh_K(Dˣ)(ℂ)`

Constructs the complex Shimura curve quotient `QuatCurve D τ₀ hsplit K = Dˣ⁺ \ (ℍ × Dˣ(𝔸_F^f)) / K`,
its decomposition into connected components `Γ_g \ ℍ` indexed by the double-coset set
`Dˣ⁺ \ Dˣ(𝔸_F^f) / K`, neatness (`IsNeatQuatLevel`), the cocycle laws for `indefSlash`, and the
componentwise description of `IndefQuatForms`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Equivalence relation on `UpperHalfPlane × D.QuatAdelic` defining the complex Shimura curve
`Dˣ⁺ \ (ℍ × Dˣ(𝔸_F^f)) / K`. -/
def quatCurveSetoid (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) : Setoid (UpperHalfPlane × D.QuatAdelic) where
  r p q := ∃ (γ : D.plusGroup τ₀) (u : K),
    D.toGL2Real τ₀ hsplit γ.1 • p.1 = q.1 ∧ D.diagEmb γ.1 * p.2 * u.1 = q.2
  iseqv :=
    { refl p := ⟨1, 1, by simp, by simp⟩
      symm := by
        rintro ⟨z₁, g₁⟩ ⟨z₂, g₂⟩ ⟨γ, u, hz, hg⟩
        dsimp only at hz hg
        refine ⟨γ⁻¹, u⁻¹, ?_, ?_⟩
        · rw [← hz, Subgroup.coe_inv, map_inv, ← mul_smul, inv_mul_cancel, one_smul]
        · rw [← hg, Subgroup.coe_inv, Subgroup.coe_inv, map_inv]
          simp [mul_assoc]
      trans := by
        rintro ⟨z₁, g₁⟩ ⟨z₂, g₂⟩ ⟨z₃, g₃⟩ ⟨γ₁, u₁, hz₁, hg₁⟩ ⟨γ₂, u₂, hz₂, hg₂⟩
        refine ⟨γ₂ * γ₁, u₁ * u₂, ?_, ?_⟩
        · simpa [mul_smul, hz₁] using hz₂
        · calc D.diagEmb (γ₂ * γ₁).1 * g₁ * (u₁ * u₂).1
              = D.diagEmb γ₂.1 * (D.diagEmb γ₁.1 * g₁ * u₁.1) * u₂.1 := by
                  simp [map_mul, mul_assoc]
            _ = g₃ := by rw [hg₁, hg₂] }

/-- The complex Shimura curve `Sh_K(Dˣ)(ℂ) = Dˣ⁺ \ (ℍ × Dˣ(𝔸_F^f)) / K`. -/
def QuatCurve (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) : Type _ :=
  Quotient (quatCurveSetoid D τ₀ hsplit K)

/-- Double-coset equivalence relation on `D.QuatAdelic` for `Dˣ⁺ \ Dˣ(𝔸_F^f) / K`. -/
def quatDoubleCosetSetoid (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    Setoid D.QuatAdelic where
  r g₁ g₂ := ∃ (γ : D.plusGroup τ₀) (u : K), D.diagEmb γ.1 * g₁ * u.1 = g₂
  iseqv :=
    { refl g := ⟨1, 1, by simp⟩
      symm := by
        rintro g₁ g₂ ⟨γ, u, hg⟩
        exact ⟨γ⁻¹, u⁻¹, by simp [← hg, mul_assoc]⟩
      trans := by
        rintro g₁ g₂ g₃ ⟨γ₁, u₁, hg₁⟩ ⟨γ₂, u₂, hg₂⟩
        refine ⟨γ₂ * γ₁, u₁ * u₂, ?_⟩
        calc D.diagEmb (γ₂ * γ₁).1 * g₁ * (u₁ * u₂).1
            = D.diagEmb γ₂.1 * (D.diagEmb γ₁.1 * g₁ * u₁.1) * u₂.1 := by
                simp [map_mul, mul_assoc]
          _ = g₃ := by rw [hg₁, hg₂] }

/-- Set of connected-component labels `Dˣ⁺ \ Dˣ(𝔸_F^f) / K`. -/
def QuatCurveComponents (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    Type _ :=
  Quotient (quatDoubleCosetSetoid D τ₀ K)

/-- Arithmetic Fuchsian stabilizer subgroup `Γ_g = Dˣ⁺ ∩ g K g⁻¹` attached to `g ∈ Dˣ(𝔸_F^f)`. -/
def gammaStab (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) : Subgroup (D.plusGroup τ₀) where
  carrier := {γ | g⁻¹ * D.diagEmb γ.1 * g ∈ K}
  one_mem' := by simp
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    show g⁻¹ * D.diagEmb (γ₁ * γ₂).1 * g ∈ K
    have h : g⁻¹ * D.diagEmb (γ₁ * γ₂).1 * g =
        (g⁻¹ * D.diagEmb γ₁.1 * g) * (g⁻¹ * D.diagEmb γ₂.1 * g) := by
      simp [map_mul, mul_assoc]
    rw [h]
    exact K.mul_mem h₁ h₂
  inv_mem' {γ} hγ := by
    show g⁻¹ * D.diagEmb (γ⁻¹ : D.plusGroup τ₀).1 * g ∈ K
    have h : g⁻¹ * D.diagEmb (γ⁻¹ : D.plusGroup τ₀).1 * g = (g⁻¹ * D.diagEmb γ.1 * g)⁻¹ := by
      simp [mul_assoc]
    rw [h]
    exact K.inv_mem hγ

/-- Equivalence relation on `UpperHalfPlane` for the connected component `Γ_g \ ℍ`. -/
def componentCurveSetoid (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) : Setoid UpperHalfPlane where
  r z₁ z₂ := ∃ γ : gammaStab D τ₀ K g, D.toGL2Real τ₀ hsplit γ.1.1 • z₁ = z₂
  iseqv :=
    { refl z := ⟨1, by simp⟩
      symm := by
        rintro z₁ z₂ ⟨γ, hz⟩
        exact ⟨γ⁻¹, by simp [← hz, ← mul_smul]⟩
      trans := by
        rintro z₁ z₂ z₃ ⟨γ₁, hz₁⟩ ⟨γ₂, hz₂⟩
        exact ⟨γ₂ * γ₁, by simpa [mul_smul, hz₁] using hz₂⟩ }

/-- A level subgroup `K ≤ Dˣ(𝔸_F^f)` is neat (free on `ℍ`) if every element of `Γ_g` fixing a
point of `UpperHalfPlane` acts as the identity on `UpperHalfPlane`. -/
def IsNeatQuatLevel (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) : Prop :=
  ∀ (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (z : UpperHalfPlane),
    D.toGL2Real τ₀ hsplit γ.1.1 • z = z →
    ∀ w : UpperHalfPlane, D.toGL2Real τ₀ hsplit γ.1.1 • w = w

/-- Canonical map from the disjoint union of components `⨆_c Γ_{c.out} \ ℍ` to `QuatCurve`. -/
def componentUnionToQuatCurve (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) :
    (Σ c : QuatCurveComponents D τ₀ K,
      Quotient (componentCurveSetoid D τ₀ hsplit K c.out)) →
    QuatCurve D τ₀ hsplit K :=
  fun ⟨c, qz⟩ ↦
    Quotient.liftOn qz (fun z ↦ ⟦(z, c.out)⟧) fun z₁ z₂ ⟨γ, hz⟩ ↦
      Quotient.sound ⟨γ.1, ⟨(c.out⁻¹ * D.diagEmb γ.1.1 * c.out)⁻¹, K.inv_mem γ.2⟩,
        hz, by simp [mul_assoc]⟩

/-- The canonical map from the disjoint union of component curves `Γ_{c.out} \ ℍ` to
`QuatCurve D τ₀ hsplit K` is bijective. -/
theorem componentUnionToQuatCurve_bijective (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) :
    Function.Bijective (componentUnionToQuatCurve D τ₀ hsplit K) := by
  constructor
  · rintro ⟨c₁, qz₁⟩ ⟨c₂, qz₂⟩ h
    induction qz₁ using Quotient.ind with | _ z₁ =>
    induction qz₂ using Quotient.ind with | _ z₂ =>
    obtain ⟨γ, u, hz, hg⟩ := Quotient.exact h
    dsimp only at hz hg
    have hc : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound ⟨γ, u, hg⟩
    subst hc
    have hγ : γ ∈ gammaStab D τ₀ K c₁.out := by
      change c₁.out⁻¹ * D.diagEmb γ.1 * c₁.out ∈ K
      have hu : c₁.out⁻¹ * D.diagEmb γ.1 * c₁.out = u.1⁻¹ := by
        calc c₁.out⁻¹ * D.diagEmb γ.1 * c₁.out
            = c₁.out⁻¹ * (D.diagEmb γ.1 * c₁.out * u.1) * u.1⁻¹ := by simp [mul_assoc]
          _ = c₁.out⁻¹ * c₁.out * u.1⁻¹ := by rw [hg]
          _ = u.1⁻¹ := by simp
      rw [hu]
      exact K.inv_mem u.2
    exact congrArg (Sigma.mk c₁) (Quotient.sound ⟨⟨γ, hγ⟩, hz⟩)
  · intro q
    induction q using Quotient.ind with | _ p =>
    let c : QuatCurveComponents D τ₀ K := ⟦p.2⟧
    obtain ⟨γ, u, hg⟩ := Quotient.exact (Quotient.out_eq c)
    refine ⟨⟨c, ⟦(D.toGL2Real τ₀ hsplit γ.1)⁻¹ • p.1⟧⟩, Quotient.sound ⟨γ, u, ?_, hg⟩⟩
    simp [← mul_smul]

/-- Changing `g` within its double coset conjugates the arithmetic stabilizer `Γ_g`. -/
theorem gammaStab_conj (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (δ : D.plusGroup τ₀) (u : K) (γ : D.plusGroup τ₀) :
    γ ∈ gammaStab D τ₀ K (D.diagEmb δ.1 * g * u.1) ↔
      δ⁻¹ * γ * δ ∈ gammaStab D τ₀ K g := by
  change (D.diagEmb δ.1 * g * u.1)⁻¹ * D.diagEmb γ.1 * (D.diagEmb δ.1 * g * u.1) ∈ K ↔
    g⁻¹ * D.diagEmb (δ⁻¹ * γ * δ).1 * g ∈ K
  have h : (D.diagEmb δ.1 * g * u.1)⁻¹ * D.diagEmb γ.1 * (D.diagEmb δ.1 * g * u.1) =
      u.1⁻¹ * (g⁻¹ * D.diagEmb (δ⁻¹ * γ * δ).1 * g) * u.1 := by
    simp [mul_inv_rev, map_mul, mul_assoc]
  rw [h, K.mul_mem_cancel_right u.2, K.mul_mem_cancel_left (K.inv_mem u.2)]

private lemma algEquiv_det_eq_quatNrd {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : QuaternionAlgebra ℝ a 0 b) :
    (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨r, i, j, k⟩
    ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH
    simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : QuaternionAlgebra ℝ a 0 b) :=
      φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr]
    simp [quatNrd, pow_two]

private lemma toGL2Real_det_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ} (hγ : γ ∈ D.plusGroup τ₀) :
    0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
  have hdet : ((D.toGL2Real τ₀ hsplit γ).det : ℝ) =
      (Classical.choice hsplit (quatMap (realEmb τ₀) γ.val)).det := rfl
  rw [hdet, algEquiv_det_eq_quatNrd]
  have hnrd : quatNrd (quatMap (realEmb τ₀) γ.val) = realEmb τ₀ (D.nrd γ.val) := by
    simp [quatNrd, quatMap]
  rw [hnrd]
  exact hγ

/-- Identity law for the indefinite weight-`w` slash operator. -/
theorem indefSlash_one (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (w : QuatWeight F) (φ : UpperHalfPlane → IndefWeightSpace F τ₀ w) (z : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w 1 φ z = φ z := by
  let _ := ‹NumberField F›
  simp [indefSlash]

/-- Right-action cocycle law for `indefSlash` on `D.plusGroup τ₀`:
`indefSlash (γ₁ * γ₂) φ z = indefSlash γ₂ (indefSlash γ₁ φ) z`. -/
theorem indefSlash_mul (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (w : QuatWeight F) {γ₁ γ₂ : D.Carrierˣ}
    (h₁ : γ₁ ∈ D.plusGroup τ₀) (h₂ : γ₂ ∈ D.plusGroup τ₀)
    (φ : UpperHalfPlane → IndefWeightSpace F τ₀ w) (z : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w (γ₁ * γ₂) φ z =
      indefSlash D τ₀ hsplit w γ₂ (indefSlash D τ₀ hsplit w γ₁ φ) z := by
  let _ := h₁
  have hσ : UpperHalfPlane.σ (D.toGL2Real τ₀ hsplit γ₂) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (toGL2Real_det_pos D τ₀ hsplit h₂)]
  simp only [indefSlash, map_mul, Units.val_mul, Complex.ofReal_mul, mul_zpow,
    UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply]
  have hact : (D.toGL2Real τ₀ hsplit γ₁ * D.toGL2Real τ₀ hsplit γ₂) • z =
      D.toGL2Real τ₀ hsplit γ₁ • D.toGL2Real τ₀ hsplit γ₂ • z := mul_smul _ _ _
  rw [hact]
  conv_rhs => rw [smul_smul]
  congr 1
  ring

/-- Restriction of an indefinite quaternionic modular form `f ∈ IndefQuatForms` to the
`g`-component transforms under `Γ_g = gammaStab D τ₀ K g` by `D.indefWeightRep τ₀ w`. -/
theorem indefQuatForms_component_transform (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K)
    (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (z : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w γ.1.1 (fun u ↦ f u g) z = D.indefWeightRep τ₀ w γ.1.1 (f z g) := by
  have hgu : (fun u ↦ f u g) = (fun u ↦ f u (D.diagEmb γ.1.1 * g)) := by
    ext u
    have hmem : g⁻¹ * D.diagEmb γ.1.1 * g ∈ K := γ.2
    have hmul : g * (g⁻¹ * D.diagEmb γ.1.1 * g) = D.diagEmb γ.1.1 * g := by simp [mul_assoc]
    rw [← hmul, hf.2.1 _ hmem u g]
  rw [hgu]
  exact hf.1 γ.1.1 γ.1.2 g z

/-- An element `f ∈ IndefQuatForms D τ₀ hsplit w K` vanishes identically iff its restriction
to every chosen double-coset representative `c.out` vanishes. -/
theorem indefQuatForms_eq_zero_iff_components (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
    f = 0 ↔ ∀ (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane), f z c.out = 0 := by
  refine ⟨by rintro rfl _ _; rfl, fun hcomp ↦ funext fun z ↦ funext fun g ↦ ?_⟩
  let c : QuatCurveComponents D τ₀ K := ⟦g⟧
  obtain ⟨γ, u, hg⟩ := Quotient.exact (Quotient.out_eq c)
  let z₀ : UpperHalfPlane := (D.toGL2Real τ₀ hsplit γ.1)⁻¹ • z
  have hslash := hf.1 γ.1 γ.2 c.out z₀
  rw [hcomp c z₀, map_zero] at hslash
  dsimp only [indefSlash] at hslash
  have hnz1 : (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (1 - w.detPow τ₀) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2))
  have hnz2 : (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) z₀) ^ (-(w.k τ₀ : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)
  have hfz : f (D.toGL2Real τ₀ hsplit γ.1 • z₀) (D.diagEmb γ.1 * c.out) = 0 :=
    (smul_eq_zero.mp hslash).resolve_left (mul_ne_zero hnz1 hnz2)
  have hzz : D.toGL2Real τ₀ hsplit γ.1 • z₀ = z := by simp [z₀, ← mul_smul]
  rw [hzz] at hfz
  rw [← hg, hf.2.1 u.1 u.2 z (D.diagEmb γ.1 * c.out), hfz]
  rfl

end Lib.HilbertGalois.Carayol
