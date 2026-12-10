module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.CuspThetaZDeriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianVoronoi
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.AffineCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRel
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Assembly
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso

/-!
# Unramified-Curve `TateFormalHodgeTriv` Construction

Constructs `TateFormalHodgeTriv (rmHodgeLine (U.G.X c)) T I` over
`rmThetaOpen (U.G.X c) ctx.m₀` using `RMThetaChartCtx`, `RMThetaQExpCompat`, `RMThetaUnrQExpCompat`,
and `AffineCuspChart` (establishing `hrel` via `exists_thetaMinor_cross_rel` and local nonvanishing
via `exists_gluedGlobalMinor_nonvanishing_at_point`):
- `exists_tateFormalHodgeTriv_of_unramified_thetaChart` (general unit witness `i₃`);
- `exists_tateFormalHodgeTriv_stdInfty_of_unramified_thetaChart` (standard `∞`, all `p` incl. `p = 2`);
- `exists_tateFormalHodgeTriv_cusp_of_unramified_thetaChart` (general `p`-unramified cusp `𝔟`, all `p`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section BypassAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Main Option-C unramified-curve `P3` → `TateFormalHodgeTriv` bypass** (valid for ALL primes `p` incl. `p = 2`). -/
theorem exists_tateFormalHodgeTriv_of_unramified_thetaChart (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx)
    (compat_unr : RMThetaUnrQExpCompat U c ctx compat)
    (Ych : AffineCuspChart (U.G.X c) ctx compat)
    (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (hunit₃ :
      (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
          (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr)).toScheme) ∈
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr)).toScheme.basicOpen
          (puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
            (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T i₃))) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine (U.G.X c))
        (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ (rmThetaOpen (U.G.X c) ctx.m₀) (hι.symm ▸ ctx.htop_Dθ)
          (gluedLocalMinor (U.G.X c) ctx.m₀ j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have h_mem : specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ ∈ formalPunctured T I :=
    specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
  have : IsIntegral (formalPunctured T I).toScheme := isIntegral_formalPunctured T I _ h_mem
  have : IsNormalScheme (formalPunctured T I).toScheme := isNormalScheme_formalPunctured T I
  let η : (formalPunctured T I).toScheme := ⟨_, h_mem⟩
  have hi₃_punct : puncturedFun T I (compat.h_T i₃) ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.basicOpen_zero] at hunit₃; exact hunit₃
  have hi₃ : compat.h_T i₃ ≠ 0 := fun h0 ↦ hi₃_punct (by rw [h0, puncturedFun, map_zero, map_zero])
  let N := unramifiedHodgeThetaExp hg U c
  have hN := unramifiedHodgeThetaExp_pos hg U c
  let e := formalHodgePowTriv_of_unramified_thetaCtx hg U c compat_unr.ι_unr compat_unr.hfac ctx
  obtain ⟨d₀, n₀, hd₀, hn₀, u_θ, he_pow⟩ :=
    exists_koecherPowRel_of_unramified_compat hg U c ctx compat compat_unr i₃ hi₃
  obtain ⟨i₂, hgen₂⟩ := exists_gluedGlobalMinor_nonvanishing_at_point ctx η
  have hh₂ : puncturedFun T I (compat.h_T i₂) ≠ 0 :=
    compat_h_T_ne_zero_of_nonvanishing_unr hg U c ϖ hϖ hL_pos ctx compat compat_unr hd₀ u_θ he_pow hgen₂
  have hrel := exists_thetaMinor_cross_rel (U.G.X c) ϖ hϖ hL_pos ctx compat Ych i₂ hgen₂ hh₂
  obtain ⟨uu, huu⟩ := exists_trivial_pow_relation_of_dvr_sandwich ϖ hϖ I h_mem
    ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))).obj hN e
    (fun j ↦ ctx.globalMinor j) (fun j ↦ puncturedFun T I (compat.h_T j))
    u_θ hd₀ hn₀ he_pow i₂ i₃ hgen₂ hunit₃
  let ϖ_f : Γ((formalPunctured T I).toScheme, ⊤) :=
    puncturedFun T I (FormalRingQ0Lat.constHom O_unr ϖ)
  have hϖ_ne : ϖ_f ≠ 0 := puncturedFun_ne_zero _ h_mem (constHom_ne_zero hϖ.ne_zero)
  have hϖη : η ∉ (formalPunctured T I).toScheme.basicOpen ϖ_f := by
    change (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ, h_mem⟩ :
      (formalPunctured T I).toScheme) ∉ (formalPunctured T I).toScheme.basicOpen _
    rw [mem_basicOpen_puncturedFun _ h_mem]
    intro hmem
    apply hmem
    change FormalRingQ0Lat.constHom O_unr ϖ ∈
      (specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ).asIdeal
    rw [specialFiberPointOfDVR_asIdeal]
    exact Ideal.subset_span rfl
  have huu' : ∀ j, ϖ_f ^ (0 * N) *
        (show Γ((formalPunctured T I).toScheme, ⊤) from
          Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (ctx.globalMinor j) N)) =
      uu j * (ϖ_f ^ 0 * puncturedFun T I (compat.h_T j)) ^ N := fun j ↦ by
    rw [Nat.zero_mul, pow_zero, one_mul, one_mul]
    exact huu j
  obtain ⟨σ, hσ, htriv⟩ := exists_tateFormalHodgeTriv_of_bypass ι_f hN e
    (fun j ↦ ctx.globalMinor j) (fun j ↦ puncturedFun T I (compat.h_T j))
    hrel hϖ_ne uu huu' i₂ i₃ hh₂ hϖη hgen₂ hunit₃
  refine ⟨TateFormalHodgeTriv.ofGenerator (ω := rmHodgeLine (U.G.X c)) ι_f σ hσ, rfl, fun j ↦ ?_⟩
  exact htriv (rmThetaOpen (U.G.X c) ctx.m₀) ctx.htop_Dθ (gluedLocalMinor (U.G.X c) ctx.m₀ j) j rfl

/-- Standard-`∞` specialization of `exists_tateFormalHodgeTriv_of_unramified_thetaChart` (all `p` incl. `p = 2`). -/
theorem exists_tateFormalHodgeTriv_stdInfty_of_unramified_thetaChart (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_hi : M_hi = rmThetaQLattice (P.t c) (U.G.he c).2.1
      (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero))
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    {p_prime : ℕ} (hp : p_prime.Prime) (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p_prime : ℤ) ∣ z)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx)
    (compat_unr : RMThetaUnrQExpCompat U c ctx compat)
    (Ych : AffineCuspChart (U.G.X c) ctx compat)
    (hP5_std :
      ∀ (c_v : Fin (Module.finrank ℚ F) →
            ((invMulP (P.t c) (U.G.he c) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
        (∀ k, (c_v k : F) ∈ voronoiSet
          (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
          (((invMulP (P.t c) (U.G.he c) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
          (traceForm (U.G.e c)) (U.G.r c * 1 : ℕ)) →
        ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
          (ζ : O_unrˣ) (u_det : O_unr),
          IsUnit u_det ∧
          ∀ μ : PosSupport M_hi,
            (compat.h_T i₃).1.1.coeff μ =
              u_det * (hM_hi ▸ rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c)
                (voronoiLevelIndex (P.t c) (U.G.he c) odd_one (U.G.hr c) c_v) ζ).coeff μ) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine (U.G.X c))
        (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ (rmThetaOpen (U.G.X c) ctx.m₀) (hι.symm ▸ ctx.htop_Dθ)
          (gluedLocalMinor (U.G.X c) ctx.m₀ j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have h_mem := specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos (M_hi := M_hi)
    (hL_hi := hL_hi) (U := U_grp) (hU := hU) (hUL := hUL)
  have hr1 : 1 < U.G.r c := by have := U.G.hr3 c; omega
  obtain ⟨c_v, hc_vor, hc_det⟩ :=
    exists_rmJacobian_det_not_mem_span (P.t c) (U.G.he c) odd_one (U.G.hr c) hr1 hp hJ
  obtain ⟨i₃, ζ, u_det, hu_det, hdet_eq⟩ := hP5_std c_v hc_vor
  obtain ⟨A, ν, u, _, _, hν, hsupp, hu, hlead, hA_det⟩ :=
    rmThetaRawJacDet_voronoi_hP5 (P.t c) (U.G.he c) odd_one (U.G.hr c) hM_hi ζ c_v hc_vor
  obtain ⟨μ, hμ⟩ := hc_det A ν hν hsupp u hu hlead
  have hμ_i₃ : (compat.h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    rw [hdet_eq μ, ← hA_det μ, Ideal.unit_mul_mem_iff_mem (Ideal.span {ϖ}) hu_det]; exact hμ
  exact exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U c ϖ hϖ hL_pos ctx compat compat_unr
    Ych i₃
    (mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem I ϖ hϖ h_mem (compat.h_T i₃) ⟨μ, hμ_i₃⟩)

/-- General-cusp specialization of `exists_tateFormalHodgeTriv_of_unramified_thetaChart` (all `p` incl. `p = 2`). -/
theorem exists_tateFormalHodgeTriv_cusp_of_unramified_thetaChart (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    {p_prime : ℕ} (hp : p_prime.Prime) (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p_prime : ℤ) ∣ z)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx)
    (compat_unr : RMThetaUnrQExpCompat U c ctx compat)
    (Ych : AffineCuspChart (U.G.X c) ctx compat)
    (hP5_cusp :
      ∀ (c_v : Fin (Module.finrank ℚ F) →
            ((cuspInvMulP (P.t c) (U.G.he c) 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F).restrictScalars ℤ),
        (∀ k, (c_v k : F) ∈ voronoiSet (cuspLat0 𝔟)
          (((cuspInvMulP (P.t c) (U.G.he c) 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
            Submodule (𝓞 F) F).restrictScalars ℤ) (traceForm (U.G.e c)) (U.G.r c * 1 : ℕ)) →
        ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
          (A : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) (FormalQSeries F M_hi O_unr))
          (ν : Fin (Module.finrank ℚ F) → PosSupport M_hi)
          (u : Fin (Module.finrank ℚ F) → O_unr)
          (u_det : O_unr),
          IsUnit u_det ∧
          (∀ k, (ν k).1 = ((1 : ℚ) / 2) • U.G.e c * (((U.G.r c * 1 : ℕ) : ℚ)⁻¹ • (c_v k : F)) ^ 2) ∧
          (∀ k l (μ : PosSupport M_hi), (A k l).coeff μ ≠ 0 →
            ∃ x ∈ cuspLat0 𝔟,
              μ.1 = ((1 : ℚ) / 2) • U.G.e c * (((U.G.r c * 1 : ℕ) : ℚ)⁻¹ • (c_v k : F) + x) ^ 2) ∧
          (∀ k, IsUnit (u k)) ∧
          (∀ k l, (A k l).coeff (ν k) =
            u k * ((pairingMatrix (cuspPairing (P.t c) (U.G.he c) 𝔟) c_v
              (cuspDualBasis (P.t c) (U.G.he c) 𝔟)).map (Int.castRingHom O_unr)) k l) ∧
          (∀ μ : PosSupport M_hi, (compat.h_T i₃).1.1.coeff μ = u_det * (A.det).coeff μ)) :
    ∃ (D : TateFormalHodgeTriv (rmHodgeLine (U.G.X c))
        (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr)) (hι : D.ι = ι_f),
      ∀ j, D.trivSections₁ (rmThetaOpen (U.G.X c) ctx.m₀) (hι.symm ▸ ctx.htop_Dθ)
          (gluedLocalMinor (U.G.X c) ctx.m₀ j) =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (compat.h_T j) := by
  let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  let I : Ideal T := FormalRingQ0Lat.augIdeal O_unr
  have h_mem := specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos (M_hi := M_hi)
    (hL_hi := hL_hi) (U := U_grp) (hU := hU) (hUL := hUL)
  have hr1 : 1 < U.G.r c := by have := U.G.hr3 c; omega
  obtain ⟨c_v, hc_vor, hc_det⟩ :=
    exists_cuspJacobian_det_not_mem_span (P.t c) (U.G.he c) 𝔟 odd_one (U.G.hr c) hr1 hp hJ
  obtain ⟨i₃, A, ν, u, u_det, hu_det, hν, hsupp, hu, hlead, hdet_coeff⟩ := hP5_cusp c_v hc_vor
  obtain ⟨μ, hμ⟩ := hc_det A ν hν hsupp u hu hlead
  have hμ_i₃ : (compat.h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    rw [hdet_coeff μ, Ideal.unit_mul_mem_iff_mem (Ideal.span {ϖ}) hu_det]; exact hμ
  exact exists_tateFormalHodgeTriv_of_unramified_thetaChart hg U c ϖ hϖ hL_pos ctx compat compat_unr
    Ych i₃
    (mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem I ϖ hϖ h_mem (compat.h_T i₃) ⟨μ, hμ_i₃⟩)

end BypassAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
