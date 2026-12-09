module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Interface
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowRootDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Valuation
import Mathlib.Tactic.TypeStar

/-!
# Integral Hodge Trivialization from Section-Expansion Comparison

Let `L` be an invertible sheaf on an integral normal scheme `Y` (in the application
`Y = U_formal`, `L = ι^* ω`). We are given:

* a trivialisation `e : L^{⊗N} ≅ 𝒪_Y` (`N > 0`), coming from the key formula and the unit
  theta-null;
* a family of sections `s i` of `L` (the theta-Jacobian minors `s_S`) and functions `h i`
  (their explicit `q`-expansions `h_S ∈ T` relative to `dlog t₁ ∧ … ∧ dlog t_g`), with
  cross-relations `h j • s i = h i • s j`;
* the comparison `ϖ^{aN} · e(s_i^{⊗N}) = u_i · (ϖ^b · h_i)^N` with units `u_i`;
* a point `η` with `ϖ(η) = 0` at which some `s_{i₂}` generates `L` and some `h_{i₃}` is a unit.

Then `exists_normalised_generator` gives a global generator `σ` with `s i = h i • σ` for all `i`,
i.e. `σ = dlog t₁ ∧ … ∧ dlog t_g` trivialises `L` integrally. `exists_tateFormalHodgeTriv_of_bypass`
packages this as the `TateFormalHodgeTriv` `ofGenerator ι σ`, giving `h_i` as the weight-one
`q`-expansion of every `s_i`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

universe u

section Abstract

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] (L : Y.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L]

omit [IsIntegral Y] [IsNormalScheme Y] [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L] in
/-- `e((r • t)^{⊗N}) = r^N * e(t^{⊗N})`. -/
theorem tensorPow_app_smul {N : ℕ} (e : TauCeti.tensorPow L N ≅ (𝟙_ Y.Modules : Y.Modules))
    (r : Γ(Y, ⊤)) (t : Γ(L, ⊤)) :
    (show Γ(Y, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (r • t) N)) =
      r ^ N * (show Γ(Y, ⊤) from
        Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection t N)) := by
  rw [Scheme.Modules.tensorPowSection_smul, Scheme.Modules.Hom.app_smul]
  rfl

/-- **Integral-closure bypass, abstract assembly.** -/
theorem exists_normalised_generator {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow L N ≅ (𝟙_ Y.Modules : Y.Modules)) {ι : Type*}
    (s : ι → Γ(L, ⊤)) (h : ι → Γ(Y, ⊤)) (hrel : ∀ i j, h j • s i = h i • s j)
    {ϖ : Γ(Y, ⊤)} (hϖ : ϖ ≠ 0) {a b : ℕ} (uu : ι → Γ(Y, ⊤)ˣ)
    (he : ∀ i, ϖ ^ (a * N) * (show Γ(Y, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (s i) N)) =
        uu i * (ϖ ^ b * h i) ^ N)
    (i₂ i₃ : ι) (hh₂ : h i₂ ≠ 0) {η : Y} (hϖη : η ∉ Y.basicOpen ϖ)
    (hgen₂ : η ∈ L.nonvanishingLocus (s i₂)) (hunit₃ : η ∈ Y.basicOpen (h i₃)) :
    ∃ σ : Γ(L, ⊤), L.nonvanishingLocus σ = ⊤ ∧ ∀ i, s i = h i • σ := by
  have hh₃ : h i₃ ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.basicOpen_zero] at hunit₃
    exact hunit₃
  -- `§1` for each index with nonzero `h`.
  have hroot (i : ι) (hi : h i ≠ 0) :
      ∃ σ : Γ(L, ⊤), L.nonvanishingLocus σ = ⊤ ∧ (ϖ ^ b * h i) • σ = ϖ ^ a • s i := by
    refine exists_generator_of_tensorPow_eq_mul_pow L hN e (ϖ ^ a • s i) (ϖ ^ b * h i)
      (mul_ne_zero (pow_ne_zero _ hϖ) hi) (uu i) ?_
    rw [tensorPow_app_smul, ← pow_mul, he i]
  obtain ⟨σ, hσ, hσ₂⟩ := hroot i₂ hh₂
  obtain ⟨σ₃, -, hσ₃⟩ := hroot i₃ hh₃
  -- The two generators agree (cross-relation, cancel `ϖ^b h₂ h₃ ≠ 0`).
  have hσσ₃ : σ₃ = σ := by
    apply eq_of_smul_eq_of_ne_zero L (mul_ne_zero (mul_ne_zero (pow_ne_zero b hϖ) hh₂) hh₃)
    calc (ϖ ^ b * h i₂ * h i₃) • σ₃ = h i₂ • ((ϖ ^ b * h i₃) • σ₃) := by
            rw [smul_smul]; ring_nf
      _ = h i₂ • (ϖ ^ a • s i₃) := by rw [hσ₃]
      _ = ϖ ^ a • (h i₂ • s i₃) := smul_comm _ _ _
      _ = ϖ ^ a • (h i₃ • s i₂) := by rw [hrel i₃ i₂]
      _ = h i₃ • (ϖ ^ a • s i₂) := smul_comm _ _ _
      _ = h i₃ • ((ϖ ^ b * h i₂) • σ) := by rw [hσ₂]
      _ = (ϖ ^ b * h i₂ * h i₃) • σ := by rw [smul_smul]; ring_nf
  rw [hσσ₃] at hσ₃
  -- Valuation sandwich: `a = b` and `s₂ = h₂ • σ`.
  obtain ⟨-, hs₂, -⟩ := smul_eq_of_sandwich L hσ hϖ hϖη hσ₂.symm hgen₂ hσ₃.symm hunit₃
  refine ⟨σ, hσ, fun i ↦ ?_⟩
  apply eq_of_smul_eq_of_ne_zero L hh₂
  rw [hrel i i₂, hs₂, smul_smul, smul_smul, mul_comm]

end Abstract

section Tate

variable {X : Scheme.{0}} {ω : AlgebraicGeometry.InvertibleSheaf X} {T : Type} [CommRing T]
  {I : Ideal T}

/-- **The bypass as a formal Tate trivialisation.** On `U_formal` (integral and normal), the
abstract assembly applied to `L = ι^* ω` yields a `TateFormalHodgeTriv` together with the
normalisation `trivSections₁ (s_i) = h_i` for every minor whose pullback is `s i`. -/
theorem exists_tateFormalHodgeTriv_of_bypass [IsIntegral (formalPunctured T I).toScheme]
    [IsNormalScheme (formalPunctured T I).toScheme]
    (ι : (formalPunctured T I).toScheme ⟶ X) {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj N ≅
      (𝟙_ (formalPunctured T I).toScheme.Modules : (formalPunctured T I).toScheme.Modules))
    {κ : Type*} (s : κ → Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤))
    (h : κ → Γ((formalPunctured T I).toScheme, ⊤)) (hrel : ∀ i j, h j • s i = h i • s j)
    {ϖ : Γ((formalPunctured T I).toScheme, ⊤)} (hϖ : ϖ ≠ 0) {a b : ℕ}
    (uu : κ → Γ((formalPunctured T I).toScheme, ⊤)ˣ)
    (he : ∀ i, ϖ ^ (a * N) * (show Γ((formalPunctured T I).toScheme, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (s i) N)) =
        uu i * (ϖ ^ b * h i) ^ N)
    (i₂ i₃ : κ) (hh₂ : h i₂ ≠ 0) {η : (formalPunctured T I).toScheme}
    (hϖη : η ∉ (formalPunctured T I).toScheme.basicOpen ϖ)
    (hgen₂ : η ∈ ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj.nonvanishingLocus
      (s i₂))
    (hunit₃ : η ∈ (formalPunctured T I).toScheme.basicOpen (h i₃)) :
    ∃ (σ : Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤))
      (hσ : ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj.nonvanishingLocus σ = ⊤),
      ∀ (V : X.Opens) (hV : ⊤ ≤ ι ⁻¹ᵁ V) (sV : Γ(ω.obj, V)) (i : κ),
        (TateFormalHodgeTriv.ofGenerator (ω := ω) ι σ hσ).pullbackSection₁ V hV sV = s i →
          (TateFormalHodgeTriv.ofGenerator (ω := ω) ι σ hσ).trivSections₁ V hV sV = h i := by
  obtain ⟨σ, hσ, hsσ⟩ := exists_normalised_generator _ hN e s h hrel hϖ uu he i₂ i₃ hh₂ hϖη
    hgen₂ hunit₃
  refine ⟨σ, hσ, fun V hV sV i hi ↦ ?_⟩
  exact TateFormalHodgeTriv.ofGenerator_trivSections₁ ι σ hσ V hV sV (h i) (hi.trans (hsσ i))

end Tate

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
