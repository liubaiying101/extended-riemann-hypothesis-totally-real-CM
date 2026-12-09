module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Assembly
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.CuspThetaZDeriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianVoronoi
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorComplexEval
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorRel
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Interface
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Mathlib.Tactic.Ring

/-!
# Chart ↔ Fourier Jacobian Bridge (`TateScheme.FourierEval.Main`)

Constructs `TateFormalHodgeTriv` at all primes `p` (including `p = 2`) from chart–Fourier
compatibility:
1. `exists_tateFormalHodgeTriv_of_chart_qexp`: general `RMChartQExpCompat` together with an
   invertible-unit witness `i₃` produces `D : TateFormalHodgeTriv (rmHodgeLine X) T I` with
   `D.ι = ι_f` and `D.trivSections₁ ctx.V' ctx.htop_V' (ctx.localMinor j) = puncturedFun T I (compat.h_T j)`.
2. `exists_tateFormalHodgeTriv_stdInfty_of_chart_qexp`: specialization to standard `∞` via
   `rmThetaRawJacDet_voronoi_hP5` and `exists_rmJacobian_det_not_mem_span`.
3. `exists_tateFormalHodgeTriv_cusp_of_chart_qexp`: specialization to arbitrary `p`-unramified
   cusps `𝔟` via `exists_cuspJacobian_det_not_mem_span`.
4. `trivSections₁_complex_eq_dlog`: explicit `ℂ`-normalization relating `ctx.localMinor m` to
   `dlog t₁ ∧ … ∧ dlog t_g = (2πi)^g det(w_j(e_k^*)) dz₁ ∧ … ∧ dz_g` (with `rmCoordSign F`
   and no `√N(I)` factor).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section P3Main

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- **Core `P3` → `TateFormalHodgeTriv` bridge:** given `RMChartQExpCompat X ctx`, an integral
Hodge–Theta isomorphism `e_iso : ω^{⊗ N} ≅ L₀^{⊗ (2N)}`, and a P5 witness `i₃` where
`compat.h_T i₃` is a unit at `η_{(ϖ)}`, constructs `D : TateFormalHodgeTriv (rmHodgeLine X) T I`
with `D.ι = ι_f` and `D.trivSections₁ ctx.V' ctx.htop_V' (ctx.localMinor j) = puncturedFun (compat.h_T j)`. -/
theorem exists_tateFormalHodgeTriv_of_chart_qexp
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (hF : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    {N : ℕ} (hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (hunit₃ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
          (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme.basicOpen
          (puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₃))) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine X) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ ctx.V' (hι.symm ▸ ctx.htop_V') (ctx.localMinor j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  have : IsIntegral (formalPunctured T I).toScheme := isIntegral_formalPunctured T I _ h_mem
  have : IsNormalScheme (formalPunctured T I).toScheme := isNormalScheme_formalPunctured T I
  let η : (formalPunctured T I).toScheme := ⟨_, h_mem⟩
  have hi₃_punct : puncturedFun T I (compat.h_T i₃) ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.basicOpen_zero] at hunit₃
    exact hunit₃
  have hi₃ : compat.h_T i₃ ≠ 0 := fun h0 ↦ hi₃_punct (by rw [h0, puncturedFun, map_zero, map_zero])
  let e := formalHodgePowTriv X ctx e_iso
  obtain ⟨d₀, n₀, hd₀, hn₀, u_θ, he_pow⟩ :=
    exists_koecherPowRel_of_compat X hF ctx compat hN e_iso i₃ hi₃
  obtain ⟨i₂, hgen₂⟩ := ctx.exists_globalMinor_nonvanishing_at_point η
  have hh₂ : puncturedFun T I (compat.h_T i₂) ≠ 0 :=
    compat_h_T_ne_zero_of_nonvanishing ϖ hϖ hL_pos ctx compat hN e_iso hd₀ u_θ he_pow hgen₂
  have hrel := exists_minor_cross_rel_of_compat X ϖ hϖ hL_pos ctx compat i₂ hgen₂ hh₂
  obtain ⟨uu, huu⟩ := exists_trivial_pow_relation_of_dvr_sandwich ϖ hϖ I h_mem
    ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj hN e
    (fun j ↦ ctx.globalMinor j) (fun j ↦ puncturedFun T I (compat.h_T j))
    u_θ hd₀ hn₀ he_pow i₂ i₃ hgen₂ hunit₃
  let ϖ_f : Γ((formalPunctured T I).toScheme, ⊤) :=
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr ϖ)
  have hϖ_ne : ϖ_f ≠ 0 := puncturedFun_ne_zero _ h_mem (constHom_ne_zero hϖ.ne_zero)
  have hϖη : η ∉ (formalPunctured T I).toScheme.basicOpen ϖ_f := by
    dsimp only [ϖ_f, η]
    erw [mem_basicOpen_puncturedFun, specialFiberPointOfDVR_asIdeal]
    exact fun hmem ↦ hmem (Ideal.subset_span rfl)
  have huu' : ∀ j, ϖ_f ^ (0 * N) *
        (show Γ((formalPunctured T I).toScheme, ⊤) from
          Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)) =
      uu j * (ϖ_f ^ 0 * puncturedFun T I (compat.h_T j)) ^ N := fun j ↦ by
    simp only [Nat.zero_mul, pow_zero, one_mul, huu j]
  obtain ⟨σ, hσ, htriv⟩ := exists_tateFormalHodgeTriv_of_bypass ι_f hN e
    (fun j ↦ ctx.globalMinor j) (fun j ↦ puncturedFun T I (compat.h_T j))
    hrel hϖ_ne uu huu' i₂ i₃ hh₂ hϖη hgen₂ hunit₃
  refine ⟨TateFormalHodgeTriv.ofGenerator (ω := rmHodgeLine X) ι_f σ hσ, rfl, fun j ↦ ?_⟩
  exact htriv ctx.V' ctx.htop_V' (ctx.localMinor j) j rfl

/-- **Standard `∞` cusp specialization:** from `RMChartQExpCompat`, `e_iso`, and Voronoi realization
of `rmThetaRawJacDet` inside `compat.h_T` (up to an `O_unrˣ` unit `u_det`), produces
`D : TateFormalHodgeTriv (rmHodgeLine X) T I` at ALL primes `p` (including `p = 2`). -/
theorem exists_tateFormalHodgeTriv_stdInfty_of_chart_qexp
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (hF : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_hi : M_hi = rmThetaQLattice (P.t cl) he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    {p : ℕ} (hp : p.Prime) (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p : ℤ) ∣ z)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    {N : ℕ} (hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (hP5_std :
      ∀ (c : Fin (Module.finrank ℚ F) →
            ((invMulP (P.t cl) he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
        (∀ k, (c k : F) ∈ voronoiSet
          (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
          (((invMulP (P.t cl) he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
          (traceForm e_pol) (r * n : ℕ)) →
        ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
          (ζ : O_unrˣ) (u_det : O_unr),
          IsUnit u_det ∧
          ∀ μ : PosSupport M_hi,
            (compat.h_T i₃).1.1.coeff μ =
              u_det * (hM_hi ▸ rmThetaRawJacDet (P.t cl) he hn hr
                (voronoiLevelIndex (P.t cl) he hn hr c) ζ).coeff μ) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine X) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ ctx.V' (hι.symm ▸ ctx.htop_V') (ctx.localMinor j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  obtain ⟨c, hc_vor, hc_det⟩ := exists_rmJacobian_det_not_mem_span (P.t cl) he hn hr hr1 hp hJ
  obtain ⟨i₃, ζ, u_det, hu_det, hdet_eq⟩ := hP5_std c hc_vor
  obtain ⟨A, ν, u, _, _, hν, hsupp, hu, hlead, hA_det⟩ :=
    rmThetaRawJacDet_voronoi_hP5 (P.t cl) he hn hr hM_hi ζ c hc_vor
  obtain ⟨μ, hμ⟩ := hc_det A ν hν hsupp u hu hlead
  have hμ_i₃ : (compat.h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    rw [hdet_eq μ, ← hA_det μ, Ideal.unit_mul_mem_iff_mem (Ideal.span {ϖ}) hu_det]
    exact hμ
  have hunit₃ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩ :
          (formalPunctured T I).toScheme) ∈
        (formalPunctured T I).toScheme.basicOpen (puncturedFun T I (compat.h_T i₃)) :=
    mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem I ϖ hϖ h_mem (compat.h_T i₃) ⟨μ, hμ_i₃⟩
  exact exists_tateFormalHodgeTriv_of_chart_qexp X hF ϖ hϖ hL_pos ctx compat hN e_iso i₃ hunit₃

/-- **General `p`-unramified cusp specialization:** for ANY cusp lattice `𝔟`, from
`RMChartQExpCompat`, `e_iso`, and Voronoi realization of `compat.h_T` against `cuspPairing P he 𝔟`,
produces `D : TateFormalHodgeTriv (rmHodgeLine X) T I` at ALL primes `p` (including `p = 2`). -/
theorem exists_tateFormalHodgeTriv_cusp_of_chart_qexp
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (hF : 2 ≤ Module.finrank ℚ F)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    {p : ℕ} (hp : p.Prime) (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p : ℤ) ∣ z)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMChartMinorCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (compat : RMChartQExpCompat X ctx)
    {N : ℕ} (hN : 0 < N)
    (e_iso : TauCeti.tensorPow (rmHodgeLine X) N ≅ TauCeti.tensorPow (rmThetaNullLine X) (2 * N))
    (hP5_cusp :
      ∀ (c : Fin (Module.finrank ℚ F) →
            ((cuspInvMulP (P.t cl) he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F).restrictScalars ℤ),
        (∀ k, (c k : F) ∈ voronoiSet (cuspLat0 𝔟)
          (((cuspInvMulP (P.t cl) he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
            Submodule (𝓞 F) F).restrictScalars ℤ) (traceForm e_pol) (r * n : ℕ)) →
        ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
          (A : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
            (FormalQSeries F M_hi O_unr))
          (ν : Fin (Module.finrank ℚ F) → PosSupport M_hi)
          (u : Fin (Module.finrank ℚ F) → O_unr)
          (u_det : O_unr),
          IsUnit u_det ∧
          (∀ k, (ν k).1 = ((n : ℚ) / 2) • e_pol * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F)) ^ 2) ∧
          (∀ k l (μ : PosSupport M_hi), (A k l).coeff μ ≠ 0 →
            ∃ x ∈ cuspLat0 𝔟,
              μ.1 = ((n : ℚ) / 2) • e_pol * (((r * n : ℕ) : ℚ)⁻¹ • (c k : F) + x) ^ 2) ∧
          (∀ k, IsUnit (u k)) ∧
          (∀ k l, (A k l).coeff (ν k) =
            u k * ((pairingMatrix (cuspPairing (P.t cl) he 𝔟) c
              (cuspDualBasis (P.t cl) he 𝔟)).map (Int.castRingHom O_unr)) k l) ∧
          (∀ μ : PosSupport M_hi, (compat.h_T i₃).1.1.coeff μ = u_det * (A.det).coeff μ)) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine X) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ ctx.V' (hι.symm ▸ ctx.htop_V') (ctx.localMinor j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  obtain ⟨c, hc_vor, hc_det⟩ :=
    exists_cuspJacobian_det_not_mem_span (P.t cl) he 𝔟 hn hr hr1 hp hJ
  obtain ⟨i₃, A, ν, u, u_det, hu_det, hν, hsupp, hu, hlead, hdet_coeff⟩ := hP5_cusp c hc_vor
  obtain ⟨μ, hμ⟩ := hc_det A ν hν hsupp u hu hlead
  have hμ_i₃ : (compat.h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    rw [hdet_coeff μ, Ideal.unit_mul_mem_iff_mem (Ideal.span {ϖ}) hu_det]
    exact hμ
  have hunit₃ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩ :
          (formalPunctured T I).toScheme) ∈
        (formalPunctured T I).toScheme.basicOpen (puncturedFun T I (compat.h_T i₃)) :=
    mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem I ϖ hϖ h_mem (compat.h_T i₃) ⟨μ, hμ_i₃⟩
  exact exists_tateFormalHodgeTriv_of_chart_qexp X hF ϖ hϖ hL_pos ctx compat hN e_iso i₃ hunit₃

/-- **Complex `dlog` normalization (`dlog t₁ ∧ … ∧ dlog t_g = (2πi)^g det(w_j(e_k^*)) dz₁ ∧ … ∧ dz_g`,
with NO `√N(I)` factor):** relates the `dz`-evaluation of `ctx.localMinor m` (whose Tate
trivialization coordinate is `compat.h_T m`) to `(2πi)^g * det(rmThetaDualBasisMatrix P he)`
times the formal `q`-series Jacobian determinant `rmThetaRawJacDet`. -/
theorem trivSections₁_complex_eq_dlog
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (hm₀ : ctx.m₀ = 0) (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) ctx.V')
    (hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0 ≠ 0) :
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    (rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
            ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (ctx.localMinor m)))) =
    (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
      (rmThetaDualBasisMatrix (P.t cl) he).det *
      ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
        (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
  dsimp only
  rw [ctx.hodgeLinePowComplexEval_localMinor m τ hτ, hm₀]
  have hdet := det_fderiv_thetaRatio_eq_twoPiI_detDualBasis (P.t cl) he hn hr τ m hθ₀
  calc (rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
        ((RMChartMinorCtx.rmCoordSign F : ℂ) *
          Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
            fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
              rmLevelThetaCoord (P.t cl) e_pol n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)))
      = (RMChartMinorCtx.rmCoordSign F : ℂ) *
          ((rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
            Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
              fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
                rmLevelThetaCoord (P.t cl) e_pol n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1))) := by
          ring
    _ = (RMChartMinorCtx.rmCoordSign F : ℂ) * ((2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
          (rmThetaDualBasisMatrix (P.t cl) he).det *
          ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
            (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ) := by rw [hdet]
    _ = (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
          (rmThetaDualBasisMatrix (P.t cl) he).det *
          ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
            (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by ring

end P3Main

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
