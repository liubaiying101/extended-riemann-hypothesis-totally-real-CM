module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSumAux
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps

/-!
# Matching the Orbit-Cover Hypotheses with the Concrete `G'` Objects (`CarayolKugaSatoFiberSumMatch`)

Bridges between the abstract hypotheses of `carayol_woodsHoleRealizationE_of_orbitCover` and the
concrete `G'` Shimura-curve objects:

* `carayolAbstractHeckeWeight_eq_gPrimeHeckeWeight` and
  `carayolAbstractHeckeWeight_right_mul_of_gPrime`: the abstract Hecke weight of the finitely
  supported kernel `β = a|_I` is `gPrimeHeckeWeight`, and inherits its right-`K'`-invariance.
* `carayolSimilActUHP_fixedPt_unique`: an elliptic `γ = e • ι(d₀) ∈ G'(ℚ)⁺` has the unique fixed
  point `fixedPt (toGL2Real d₀)` on `ℍ` (hypotheses `hzJ`, `hzJ_uniq`).
* `CarayolLevelCoverDatum.datumPt_triple_eq_iff`: the `dat_eq_iff` field of `CarayolOrbitCover`
  for `dat = L.datumPt`, with `K' = carayolExtraLevelStab …`, `ρ = carayolCanonRightMul` and
  `Λ = carayolCanonPeriodLattice`.
-/

@[expose] public section

noncomputable section

open NumberField UpperHalfPlane
open scoped Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Weight

variable {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

/-- The abstract Hecke weight of the kernel `β = a|_I` equals `gPrimeHeckeWeight D K' I a h`. -/
theorem carayolAbstractHeckeWeight_eq_gPrimeHeckeWeight (K' : Subgroup (carayolSimilAdelic D d))
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (β : ι →₀ ℂ)
    (hβ : ∀ q, β q = if q ∈ I then a q else 0) (x : carayolSimilAdelic D d) :
    carayolAbstractHeckeWeight K' h β x = gPrimeHeckeWeight D K' I a h x := by
  unfold carayolAbstractHeckeWeight gPrimeHeckeWeight
  have hsub : β.support ⊆ I := fun q hq ↦ by
    by_contra hqI
    exact Finsupp.mem_support_iff.mp hq (by simp only [hβ, hqI, ↓reduceIte])
  rw [Finset.sum_subset hsub fun q _ hq ↦ by
    simp only [Finsupp.notMem_support_iff.mp hq, ite_self]]
  exact Finset.sum_congr rfl fun q hq ↦ by simp only [hβ, hq, ↓reduceIte]

/-- Right-`K'`-invariance of the abstract Hecke weight from that of `gPrimeHeckeWeight`. -/
theorem carayolAbstractHeckeWeight_right_mul_of_gPrime (K' : Subgroup (carayolSimilAdelic D d))
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (β : ι →₀ ℂ)
    (hβ : ∀ q, β q = if q ∈ I then a q else 0)
    (hW : ∀ x, ∀ u ∈ K', gPrimeHeckeWeight D K' I a h (x * u) = gPrimeHeckeWeight D K' I a h x)
    (x : carayolSimilAdelic D d) (k : carayolSimilAdelic D d) (hk : k ∈ K') :
    carayolAbstractHeckeWeight K' h β (x * k) = carayolAbstractHeckeWeight K' h β x := by
  rw [carayolAbstractHeckeWeight_eq_gPrimeHeckeWeight K' I a h β hβ,
    carayolAbstractHeckeWeight_eq_gPrimeHeckeWeight K' I a h β hβ, hW x k hk]

/-- Support of the kernel `β = a|_I`. -/
lemma carayol_mem_support_iff_of_restrict {ι : Type} (I : Finset ι) (a : ι → ℂ) (β : ι →₀ ℂ)
    (hβ : ∀ q, β q = if q ∈ I then a q else 0) (q : ι) :
    q ∈ β.support ↔ q ∈ I ∧ a q ≠ 0 := by
  rw [Finsupp.mem_support_iff, hβ]
  by_cases hq : q ∈ I <;> simp [hq]

/-- An elliptic `γ = e • ι(d₀) ∈ G'(ℚ)⁺` fixes exactly `fixedPt (toGL2Real d₀)` on `ℍ`. -/
theorem carayolSimilActUHP_fixedPt_unique {τ₀ : InfinitePlace F} (hsplit : D.IsSplitAtInfPlace τ₀)
    (γ : carayolSimilRatPos D d) {d₀ : D.Carrierˣ} {e : (cmCompositum F d)ˣ}
    (hγ : γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val)
    (hdet : 0 < (D.toGL2Real τ₀ hsplit d₀).det.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀).IsElliptic) :
    carayolSimilActUHP τ₀ hsplit γ (UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit d₀) hell) =
        UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit d₀) hell ∧
      ∀ z, carayolSimilActUHP τ₀ hsplit γ z = z →
        z = UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit d₀) hell := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [carayolSimilActUHP_eq τ₀ hsplit γ hγ]
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet hell).mpr rfl
  · rw [carayolSimilActUHP_eq τ₀ hsplit γ hγ] at hz
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet hell).mp hz

end Weight

section DatEqIff

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

/-- **`dat_eq_iff` for `L.datumPt`**: the orbit criterion of `CarayolOrbitCover` at level
`K' = carayolExtraLevelStab …` with `ρ = carayolCanonRightMul`, `Λ = carayolCanonPeriodLattice`
and `ι = carayolSimilDiagEmb`, on moduli triples `(z, g, m)`. -/
theorem CarayolLevelCoverDatum.datumPt_triple_eq_iff
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
        α_lev hw_lev).val.toRingHom)
    {ν : ℕ}
    (a₁ a₂ : UpperHalfPlane × carayolSimilAdelic D d × (Fin ν → carayolTangentSpace F)) :
    L.datumPt hR_alg ν ⟨a₁.1, a₁.2.1, a₁.2.2⟩ = L.datumPt hR_alg ν ⟨a₂.1, a₂.2.1, a₂.2.2⟩ ↔
      ∃ (γ : carayolSimilRatPos D d) (k : carayolSimilAdelic D d),
        k ∈ carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
          (pkg.r ^ pkg.i_cut) s a ∧
        carayolSimilActUHP τ₀ hindef.1 γ a₁.1 = a₂.1 ∧
        carayolSimilDiagEmb γ * a₁.2.1 * k = a₂.2.1 ∧
        ∀ i : Fin ν,
          a₂.2.2 i - carayolCanonRightMul hindef hindef.1 d γ a₁.1 (a₁.2.2 i) ∈
            (carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b a₂.2.1 a₂.1).toAddSubgroup := by
  rw [L.datumPt_eq_iff hR_alg]
  constructor
  · rintro ⟨γ, k, hz, hg, hm⟩
    exact ⟨γ, k.1, k.2, hz, hg, hm⟩
  · rintro ⟨γ, k, hk, hz, hg, hm⟩
    exact ⟨γ, ⟨k, hk⟩, hz, hg, hm⟩

end DatEqIff

end Lib.HilbertGalois.Carayol
