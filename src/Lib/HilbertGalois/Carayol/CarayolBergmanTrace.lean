module

public import Lib.HilbertGalois.Carayol.CarayolOrbital1D
public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Lib.HilbertGalois.Carayol.CarayolHyperbolicEval
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.HilbertGalois.Carayol.CarayolOrbitalEval
import Lib.HilbertGalois.Carayol.CarayolOrbitalSummable
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cocompact Bergman Orbital Trace Formula on `IndefQuatForms`

Assembles the cocompact Bergman kernel trace formula (`cocompact_bergman_trace_formula`) for
any finite linear combination of right-translation / Hecke operators `indefHeckeSum D τ₀ w I a h`
preserving `IndefQuatForms` with right-`K`-invariant `heckeWeight`:
1. Parabolic non-central orbits do not exist (`no_noncentral_parabolic_of_indefinite` / central).
2. Central (`discr = 0`) orbits evaluate to constant × volume (`central_orbital_integral_eq`).
3. Elliptic (`discr < 0`) orbits evaluate to `|stab|⁻¹ * tr(ρ_w(δ⁻¹)) * ... / (1 - ζ⁻¹)`
   (`elliptic_orbital_integral_eq_carayol`).
4. Hyperbolic (`0 < discr`) orbits vanish identically (`hyperbolic_orbital_integral_eq_zero_carayol`).
5. Specializes to a single double-coset Hecke operator (`cocompact_bergman_trace_formula_heckeOp`)
   via `heckeOpWeight_right_mul`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section BergmanTrace

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central (`discr = 0`) conjugacy orbit predicate on `ConjOrbit D τ₀ K c_rep`. -/
def IsCentralConjOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (c_rep : D.QuatAdelic) (o : ConjOrbit D τ₀ K c_rep) : Prop :=
  (D.toGL2Real τ₀ hsplit o.out.out.1).val.discr = 0

/-- Elliptic (`discr < 0`) conjugacy orbit predicate on `ConjOrbit D τ₀ K c_rep`. -/
def IsEllipticConjOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (c_rep : D.QuatAdelic) (o : ConjOrbit D τ₀ K c_rep) : Prop :=
  (D.toGL2Real τ₀ hsplit o.out.out.1).IsElliptic

/-- Hyperbolic (`0 < discr`) conjugacy orbit predicate on `ConjOrbit D τ₀ K c_rep`. -/
def IsHyperbolicConjOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (K : Subgroup D.QuatAdelic) (c_rep : D.QuatAdelic) (o : ConjOrbit D τ₀ K c_rep) : Prop :=
  (D.toGL2Real τ₀ hsplit o.out.out.1).IsHyperbolic

/-- Explicit central orbit contribution for `c` and `o`. -/
def centralOrbitTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (c_w : ℤ)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → D.QuatAdelic) (c : QuatCurveComponents D τ₀ K)
    (o : ConjOrbit D τ₀ K c.out) : ℂ :=
  let δ := o.out.out
  let M := D.toGL2Real τ₀ hsplit δ.1
  let s := realEmb τ₀ (D.trd δ.1.1 / 2)
  heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
    (((w.k τ₀ : ℂ) - 1) / (4 * (Real.pi : ℂ)) * (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹) *
      ((if 0 < s then (1 : ℂ) else -1) ^ (w.k τ₀))) *
    ((volume (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)).toReal : ℂ)

/-- Explicit elliptic orbit contribution for `c` and `o`. -/
def ellipticOrbitTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (c_w : ℤ)
    (K : Subgroup D.QuatAdelic) {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → D.QuatAdelic) (c : QuatCurveComponents D τ₀ K)
    (o : ConjOrbit D τ₀ K c.out) (hell : IsEllipticConjOrbit D τ₀ hsplit K c.out o) : ℂ :=
  let δ := o.out.out
  let M := D.toGL2Real τ₀ hsplit δ.1
  let z₀ := UpperHalfPlane.fixedPt M hell
  let ζ := ellipticMultiplier M z₀
  (Nat.card (MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out) : ℂ)⁻¹ *
    heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) *
    ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
    (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
      (1 - ζ⁻¹))

private lemma conjOrbit_summable_norm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (c : QuatCurveComponents D τ₀ K) (o : ConjOrbit D τ₀ K c.out) :
    Summable fun r : GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb o.out.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ o.out
            (barSmul D τ₀ hsplit K c.out r.out⁻¹ z)‖ := by
  have hsum_all := orbitalUnfold_summable_norm D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
    𝒪 hKo hK hZ I a h c
  have hsum_sig := (plusBarEquivSigmaOrbit D τ₀ K c.out).summable_iff.mpr hsum_all
  have hinj : Function.Injective (fun r :
      GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out ↦ (⟨o, r⟩ :
        Σ o' : ConjOrbit D τ₀ K c.out, GammaBar D τ₀ K c.out ⧸
          MulAction.stabilizer (GammaBar D τ₀ K c.out) o'.out)) := by
    intro r₁ r₂ h; cases h; rfl
  refine (hsum_sig.comp_injective hinj).congr fun r ↦ ?_
  change ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
      ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb
          (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩).out.1 * c.out) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ
          (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩) z‖ = _
  refine setIntegral_congr_fun
    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun z _ ↦ ?_
  rw [sigmaOrbitToPlusBar_apply, orbitalTerm_barConj_eq D τ₀ hsplit hw_ge hw_par K hZ I a h hRight]

open Classical in
/-- **Cocompact Bergman Orbital Trace Formula** on `IndefQuatForms`:
only central (`discr = 0`) and elliptic (`discr < 0`) `Γ_c`-conjugacy classes contribute;
all non-central parabolic orbits are absent and all hyperbolic (`0 < discr`) orbits vanish. -/
theorem cocompact_bergman_trace_formula (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (hT : ∀ f ∈ IndefQuatForms D τ₀ hsplit w K,
      indefHeckeSum D τ₀ w I a h f ∈ IndefQuatForms D τ₀ hsplit w K) :
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefHeckeSum D τ₀ w I a h).restrict hT) =
      ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∑' o : ConjOrbit D τ₀ K c.out,
          if IsCentralConjOrbit D τ₀ hsplit K c.out o then
            centralOrbitTerm D τ₀ hF hindef hsplit w c_w 𝒪 hKo hK I a h c o
          else if hEll : IsEllipticConjOrbit D τ₀ hsplit K c.out o then
            ellipticOrbitTerm D τ₀ hsplit w c_w K I a h c o hEll
          else 0 := by
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  rw [petersson_trace_eq_tsum_conjOrbit D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h
    hRight hT]
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun o ↦ ?_
  have hsum := conjOrbit_summable_norm D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h
    hRight c o
  split_ifs with hCent hEll
  · exact (central_orbital_integral_eq D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK hZ I a h c
      o.out hCent).2.2
  · exact elliptic_orbital_integral_eq_carayol D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ
      I a h c o.out hEll hsum
  · have hHyp : IsHyperbolicConjOrbit D τ₀ hsplit K c.out o := by
      rcases lt_trichotomy (D.toGL2Real τ₀ hsplit o.out.out.1).val.discr 0 with hlt | heq | hgt
      · exact False.elim (hEll hlt)
      · exact False.elim (hCent heq)
      · exact hgt
    exact hyperbolic_orbital_integral_eq_zero_carayol D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
      𝒪 hKo hK hZ I a h c o.out hHyp hsum

lemma centralOrbitTerm_eq_zero_of_disjoint (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (c_w : ℤ)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (h : ι → D.QuatAdelic) (c : QuatCurveComponents D τ₀ K) (o : ConjOrbit D τ₀ K c.out)
    (hcent : IsCentralConjOrbit D τ₀ hsplit K c.out o)
    (hdisj : ∀ z : Fˣ, heckeWeight D K I a h (D.diagEmb (centralUnit D z)) = 0) :
    centralOrbitTerm D τ₀ hF hindef hsplit w c_w 𝒪 hKo hK I a h c o = 0 := by
  let δ := o.out.out
  obtain ⟨htr, hdet⟩ := toGL2Real_trace_and_det D τ₀ hsplit δ.1
  have htr_sq : D.trd δ.1.1 ^ 2 = 4 * D.nrd δ.1.1 := (realEmb τ₀).injective (by
    have hd : realEmb τ₀ (D.trd δ.1.1 ^ 2 - 4 * D.nrd δ.1.1) = 0 := by
      rw [map_sub, map_pow, map_mul, map_ofNat, ← htr, ← hdet,
        (D.toGL2Real τ₀ hsplit δ.1).val_det_apply, ← Matrix.discr_fin_two]; exact hcent
    exact sub_eq_zero.mp (by simpa [map_sub, map_pow, map_mul, map_ofNat] using hd))
  have hc_eq := eq_algebraMap_of_trd_sq_eq_four_mul_nrd hF hindef htr_sq
  have hne : D.trd δ.1.1 / 2 ≠ 0 := fun h0 ↦ by
    have h1 : δ.1.1 = 0 := by rw [hc_eq, h0, map_zero]
    exact Units.ne_zero δ.1 h1
  let z : Fˣ := Units.mk0 (D.trd δ.1.1 / 2) hne
  have hδz : δ.1 = centralUnit D z := Units.ext hc_eq
  have hconj : c.out⁻¹ * D.diagEmb δ.1 * c.out = D.diagEmb (centralUnit D z) := by
    rw [hδz]; exact centralUnit_comm D z c.out
  dsimp only [centralOrbitTerm]
  change heckeWeight D K I a h (c.out⁻¹ * D.diagEmb δ.1 * c.out) * _ * _ = 0
  rw [hconj, hdisj z, zero_mul, zero_mul]

open Classical in
/-- Specialization of `cocompact_bergman_trace_formula` to a single double-coset Hecke operator
`indefHeckeSum D τ₀ w Finset.univ (fun _ ↦ 1) (fun v ↦ v.out * g)`. -/
theorem cocompact_bergman_trace_formula_heckeOp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    (g : D.QuatAdelic) [Fintype (DoubleCoset.DecompQuotient K K g)]
    (hT : ∀ f ∈ IndefQuatForms D τ₀ hsplit w K,
      indefHeckeSum D τ₀ w Finset.univ (fun _ ↦ 1)
        (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g) f ∈
          IndefQuatForms D τ₀ hsplit w K) :
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefHeckeSum D τ₀ w Finset.univ (fun _ ↦ 1)
          (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g)).restrict hT) =
      ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∑' o : ConjOrbit D τ₀ K c.out,
          if IsCentralConjOrbit D τ₀ hsplit K c.out o then
            centralOrbitTerm D τ₀ hF hindef hsplit w c_w 𝒪 hKo hK Finset.univ (fun _ ↦ 1)
              (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g) c o
          else if hEll : IsEllipticConjOrbit D τ₀ hsplit K c.out o then
            ellipticOrbitTerm D τ₀ hsplit w c_w K Finset.univ (fun _ ↦ 1)
              (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g) c o hEll
          else 0 :=
  cocompact_bergman_trace_formula D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ
    Finset.univ (fun _ ↦ 1)
    (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g)
    (fun _ hu x ↦ heckeOpWeight_right_mul D K g hu x) hT

end BergmanTrace

end Lib.HilbertGalois.Carayol
