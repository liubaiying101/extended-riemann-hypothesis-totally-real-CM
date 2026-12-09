module

public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspBase
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspJoin
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonAugLevelQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Analytic & `C0` Helpers for General-Cusp `Z0JoinGlob` `q`-Expansions

Provides:
1. `open_dense_landsIn_of_isIntegral`: for an integral scheme with holomorphic separating family
   and nonempty open `W`, `{z ∈ halfSpaceSet F | LandsIn (pt (ofComplex ∘ z)) W}` is open and
   dense in `halfSpaceSet F`.
2. `holomorphicAt_Z0JoinGlob_left`: holomorphicity of `(Z0JoinGlob ...).point` into `Z0`.
3. `exists_zetaLevelComplex_in_s7OGlob`: lifts `zetaLevelComplex` into `(U.G.OGlob)ˣ`.
4. `rmAugNullChart_convergent_eval` & `v2_nonempty_rmAugC0Bundle`: cleared-denominator convergent
   `q`-series evaluation on `(rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.LineBundle New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpAnalyticHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Open density of `LandsIn (pt (ofComplex ∘ z)) W` inside `halfSpaceSet F` for any nonempty open
`W` on an integral scheme `Z` with holomorphic separating family `pt`. -/
theorem open_dense_landsIn_of_isIntegral {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    {pt : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ Z)}
    (hhol : ∀ z₀ ∈ halfSpaceSet F,
      HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀)
    (hsep : IsSeparatingFamily pt) {W : Z.Opens} (hW_ne : Nonempty W) :
    let S : Set (InfinitePlace F → ℂ) :=
      {z ∈ halfSpaceSet F | LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) W}
    IsOpen S ∧ ∀ U₀ : Set (InfinitePlace F → ℂ), IsOpen U₀ → U₀ ⊆ halfSpaceSet F →
      U₀.Nonempty → (U₀ ∩ S).Nonempty := by
  intro S
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z₀ ⟨hz₀_half, hz₀_lands⟩
    have h1 := ((hhol z₀ hz₀_half) (isRegularOn_ofSection (0 : Γ(Z, W))) hz₀_lands).1
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀_half, h1] with z hz_half hz_lands
    exact ⟨hz_half, hz_lands⟩
  refine ⟨hS_open, fun U₀ hU₀_open hU₀_sub ⟨z₀, hz₀_U⟩ ↦ ?_⟩
  by_contra h_empty
  have hnotS : ∀ z ∈ U₀, ¬ LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) W :=
    fun z hzU hzL ↦ h_empty ⟨z, hzU, hU₀_sub hzU, hzL⟩
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₀ w)
  have hz₀_half : z₀ ∈ halfSpaceSet F := hU₀_sub hz₀_U
  obtain ⟨V, hV_aff, hV_lands⟩ := exists_isAffineOpen_landsIn (pt τ₀)
  have hV_ne : (V : Set Z).Nonempty := ⟨(pt τ₀) (closedPoint ℂ), hV_lands trivial⟩
  have hWV_ne : ((W ⊓ V : Z.Opens) : Set Z).Nonempty := by
    obtain ⟨y, -, hyW, hyV⟩ := (IrreducibleSpace.isIrreducible_univ (X := Z)).isPreirreducible
      W.carrier V.carrier W.isOpen V.isOpen ⟨hW_ne.some.1, trivial, hW_ne.some.2⟩
      ⟨(pt τ₀) (closedPoint ℂ), trivial, hV_lands trivial⟩
    exact ⟨y, hyW, hyV⟩
  obtain ⟨y, hyW, hyV⟩ := hWV_ne
  obtain ⟨f, hf_le, hyf⟩ := hV_aff.exists_basicOpen_le ⟨y, hyW⟩ hyV
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by
    have : y ∈ Z.basicOpen (0 : Γ(Z, V)) := h0 ▸ hyf
    rw [Scheme.basicOpen_zero] at this
    exact this
  have hV_near : ∀ᶠ z in 𝓝 z₀, LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) V :=
    ((hhol z₀ hz₀_half) (isRegularOn_ofSection (0 : Γ(Z, V))) hV_lands).1
  have hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      ∃ _h : LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) V,
        ofSection f (.of ℂ) (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) = 0 := by
    have hz₀_eq : (fun w ↦ (τ₀ w : ℂ)) = z₀ := funext fun w ↦
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz₀_half w))
    rw [hz₀_eq]
    filter_upwards [hU₀_open.mem_nhds hz₀_U, hV_near] with z hzU hzV
    refine ⟨hzV, ?_⟩
    by_contra hof_ne
    let p := pt (fun w ↦ UpperHalfPlane.ofComplex (z w))
    have hfac : Spec.map (evalSection p hzV) ≫ hV_aff.fromSpec = p := by
      dsimp only [evalSection]
      rw [Spec.map_comp, Category.assoc,
        hV_aff.SpecMap_appLE_fromSpec p (isAffineOpen_top (Spec (.of ℂ))) hzV, ← Category.assoc,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
        Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    have hpt : Spec.map (evalSection p hzV) (closedPoint ℂ) =
        hV_aff.primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩ := by
      apply hV_aff.fromSpec.isOpenEmbedding.injective
      change (Spec.map (evalSection p hzV) ≫ hV_aff.fromSpec) (closedPoint ℂ) =
        hV_aff.fromSpec (hV_aff.primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩)
      rw [hfac, hV_aff.fromSpec_primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩]
    have hf_not : f ∉ (hV_aff.primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩).asIdeal := by
      rw [← hpt]
      change (evalSection p hzV).hom f ∉ (closedPoint ℂ).asIdeal
      rw [show (closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
        Ideal.mem_bot, ← ofSection_eq hzV f]
      exact hof_ne
    let _ : Algebra Γ(Z, V) (Z.presheaf.stalk (p (closedPoint ℂ))) :=
      (Z.presheaf.germ V (p (closedPoint ℂ)) (hzV trivial)).hom.toAlgebra
    have _ : IsLocalization (hV_aff.primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩).asIdeal.primeCompl
        (Z.presheaf.stalk (p (closedPoint ℂ))) :=
      hV_aff.isLocalization_stalk ⟨p (closedPoint ℂ), hzV trivial⟩
    have hunit_germ : IsUnit (Z.presheaf.germ V (p (closedPoint ℂ)) (hzV trivial) f) :=
      IsLocalization.map_units (Z.presheaf.stalk (p (closedPoint ℂ)))
        (⟨f, hf_not⟩ : (hV_aff.primeIdealOf ⟨p (closedPoint ℂ), hzV trivial⟩).asIdeal.primeCompl)
    have hp_mem : p (closedPoint ℂ) ∈ Z.basicOpen f :=
      (Scheme.mem_basicOpen Z f (p (closedPoint ℂ)) (hzV trivial)).mpr hunit_germ
    exact hnotS z hzU fun x _ ↦ by
      rw [Subsingleton.elim x (closedPoint ℂ)]; exact hf_le hp_mem
  exact hf_ne0 (analytic_zero_on_ball_implies_vanish hhol hsep hV_aff f hev)

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complex-analytic holomorphicity of `(Z0JoinGlob ...).point` into `Z0`. -/
theorem holomorphicAt_Z0JoinGlob_left (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (Z0JoinGlob M 𝔫 c₀ c_q g_q).incl
    (fun _ ↦ Over.w _) fun i ↦ ?_
  let γ := joinMat M 𝔫 c₀ g_q i
  have hγ : γ ∈ GL2Plus F := joinMat_mem_GL2Plus M 𝔫 c₀ hg i
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((Z0JoinGlob M 𝔫 c₀ c_q g_q).incl ≫ Pi.π _ i).left) =
      (fun τ : InfinitePlace F → ℂ ↦
        ((M.C0_aug (joinClass c₀ c_q i)).point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
    funext z; rw [← Over.comp_left]
    change ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point _ ≫ (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj i).left = _
    rw [ReducedClosure.point_comp_proj]
    dsimp only [joinZ0Pts, Function.comp_apply, mob]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
  rw [hcomp]
  have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
  exact (holomorphicAt_rmAugNullClosure_point (M.C0_aug (joinClass c₀ c_q i)) hmem).comp (g := mob)
    (analyticAt_gl2Plus_mobius hγ hτ₀)

/-- Lifts `zetaLevelComplex (P.t c) (M.e c) 1 (M.r c)` into `(M.OGlob)ˣ`. -/
theorem exists_zetaLevelComplex_in_s7OGlob (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    ∃ ζ_T : (M.OGlob)ˣ,
      M.ιO ζ_T = (zetaLevelComplex (P.t c) (M.e c) 1 (M.r c) : ℂ) := by
  let D := M.M_glob * m_aux
  let K := CyclotomicField D ℚ
  have : NeZero (D : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne D)⟩
  have : IsCyclotomicExtension {D} ℚ K := CyclotomicField.isCyclotomicExtension D ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton D) (NeZero.ne D)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne D), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ D = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζO D).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 K)ˣ :=
    ⟨ζO, ζO ^ (D - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow]⟩
  let ιL := cyclotomicComplexAlgHom D
  have hζC : IsPrimitiveRoot (ιL ((ζO_u : 𝓞 K) : K)) D :=
    hζ.map_of_injective ιL.toRingHom.injective
  let M_T := Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
  have hpowT : (zetaLevelComplex (P.t c) (M.e c) 1 (M.r c) : ℂ) ^ M_T = 1 := by
    dsimp only [zetaLevelComplex, M_T]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hMT0 : (Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hMT0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := (M.hM_dvd_base c).trans (dvd_mul_right M.M_glob m_aux)
  have hpowD : (zetaLevelComplex (P.t c) (M.e c) 1 (M.r c) : ℂ) ^ D = 1 := by
    dsimp only [D]; rw [hq, pow_mul, hpowT, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowD
  refine ⟨Units.map (algebraMap (𝓞 K) M.OGlob).toMonoidHom (ζO_u ^ a), ?_⟩
  rw [M.hιO_eq, cycAwayComplexHom, RingHom.comp_apply]
  erw [awayLift_algebraMap (m := D) D (NeZero.ne D)]
  push_cast; rw [map_pow]; exact ha

private lemma clear_denom_eval₂_C0 {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (P_pol : MvPolynomial σ R) :
    u ^ P_pol.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P_pol =
      ∑ s ∈ P_pol.support, φ (P_pol.coeff s) * u ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ P_pol.totalDegree =
      u ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ P_pol.totalDegree * (φ (P_pol.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
      (φ (P_pol.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) =
      φ (P_pol.coeff s) * u ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- Cleared-denominator convergent `q`-series evaluation on `(rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)`. -/
theorem rmAugNullChart_convergent_eval (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (ζ_T : (M.OGlob)ˣ)
    (hζ_T : M.ιO ζ_T = (zetaLevelComplex (P.t c) (M.e c) 1 (M.r c) : ℂ))
    (t : Γ((M.C0_aug c).scheme.left, (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0))) :
    let C0 := M.C0_aug c
    let L_lat := rmAugQLattice (P.t c) (M.he c) odd_one (M.hr c)
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    ∃ N_C0 D_C0 : FormalQSeries F L_lat M.OGlob, D_C0 ≠ 0 ∧
      (rmAugNullChartToFormalRingQ0 M.hιO ζ_T hζ_T C0 t).1 * D_C0 = N_C0 ∧
      ∃ fN fD : HilbertHalfSpace F → ℂ,
        IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO N_C0) fN ∧
        IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO D_C0) fD ∧
        ∀ τ : HilbertHalfSpace F,
          LandsIn (C0.point τ).left ((rmAugC0Bundle C0).opens (Sum.inl 0)) →
          fD τ ≠ 0 ∧ fN τ = fD τ * ofSection t (.of ℂ) (C0.point τ).left := by
  let C0 := M.C0_aug c
  let L_lat := rmAugQLattice (P.t c) (M.he c) odd_one (M.hr c)
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F L_lat M.OGlob) := isDomain_formalQSeries
  have hr1 : 1 < M.r c := by have := M.hr3 c; omega
  have : Finite (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) := inferInstance
  let hch := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let π₀ := Classical.choose hch
  let hπ₀ := Classical.choose_spec hch
  obtain ⟨Q, rfl⟩ := hπ₀.1 t
  let num := fun j ↦ rmAugNullNumQSeries (P.t c) (M.he c) odd_one (M.hr c) j ζ_T
  let denom := rmAugNullDenomQSeries (P.t c) (M.he c) odd_one (M.hr c) ζ_T
  let uinv : FormalQSeries F L_lat M.OGlob :=
    ↑((isUnit_rmAugNullDenomQSeries (P.t c) (M.he c) odd_one (M.hr c) ζ_T).unit⁻¹)
  have hu : denom * uinv = 1 :=
    (isUnit_rmAugNullDenomQSeries (P.t c) (M.he c) odd_one (M.hr c) ζ_T).mul_val_inv
  let Q_hom : FormalQSeries F L_lat M.OGlob :=
    ∑ s ∈ Q.support, FormalQSeries.constHom (Q.coeff s) *
      denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  let D_C0 : FormalQSeries F L_lat M.OGlob := denom ^ Q.totalDegree
  have hden_ne : denom ≠ 0 :=
    (isUnit_rmAugNullDenomQSeries (P.t c) (M.he c) odd_one (M.hr c) ζ_T).ne_zero
  have hD_ne : D_C0 ≠ 0 := pow_ne_zero _ hden_ne
  have hmul : (rmAugNullChartToFormalRingQ0 M.hιO ζ_T hζ_T C0 (π₀ Q)).1 * D_C0 = Q_hom := by
    have h1 : (rmAugNullChartToFormalRingQ0 M.hιO ζ_T hζ_T C0 (π₀ Q)).1 =
        MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ num j * uinv) Q := by
      change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ Q) = _
      rw [affineChartQSeriesHom_apply]; rfl
    change _ * D_C0 = Q_hom
    rw [h1, mul_comm]
    exact clear_denom_eval₂_C0 FormalQSeries.constHom num denom uinv hu Q
  have hζ_u : Units.map M.ιO.toMonoidHom ζ_T =
      zetaLevelComplex (P.t c) (M.e c) 1 (M.r c) := Units.ext hζ_T
  have hnum_c (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO (num j))
      (fun τ ↦ rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ j) := by
    dsimp only [num]; rw [rmAugNullNumQSeries.eq_def]
    rcases j with s | ⟨⟩
    · rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map, hζ_u]
      exact (isConvergentQSeries_rmLevelThetaNull_aug (P.t c) (M.he c) odd_one (M.hr c) s).pow _
    · rw [rmAugE0QSeries_map]
      exact isConvergentQSeries_rmAugNullNum (P.t c) (M.he c) odd_one (M.hr c) (Sum.inr ())
  have hconst (a : M.OGlob) : TateCuspData.mapFormalQSeries (M := L_lat) M.ιO
      (FormalQSeries.constHom a) = FormalQSeries.constHom (M.ιO a) := by
    classical ext ν
    change M.ιO (if ν = PosSupport.zero _ then a else 0) =
      if ν = PosSupport.zero _ then M.ιO a else 0
    split_ifs <;> simp
  have hmapN : TateCuspData.mapFormalQSeries M.ιO Q_hom =
      ∑ s ∈ Q.support, FormalQSeries.constHom (M.ιO (Q.coeff s)) *
        (TateCuspData.mapFormalQSeries M.ιO (num (Sum.inl 0))) ^
          (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, (TateCuspData.mapFormalQSeries M.ιO (num j)) ^ s j := by
    dsimp [Q_hom, denom, num, rmAugNullDenomQSeries, rmAugNullNumQSeries]
    simp [map_sum, map_mul, map_pow, map_prod, hconst]
  let fN (τ : HilbertHalfSpace F) : ℂ :=
    ∑ s ∈ Q.support, M.ιO (Q.coeff s) *
      rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ (Sum.inl 0) ^
        (Q.totalDegree - s.sum fun _ k ↦ k) *
      ∏ j ∈ s.support, rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ j ^ s j
  let fD (τ : HilbertHalfSpace F) : ℂ :=
    (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ (Sum.inl 0)) ^ Q.totalDegree
  have hfN_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO Q_hom) fN := by
    rw [hmapN]
    exact isConvergentQSeries_sum Q.support fun s _ ↦
      hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
        (isConvergentQSeries_constHom (M.ιO (Q.coeff s))) ((hnum_c (Sum.inl 0)).pow _))
        (isConvergentQSeries_prod s.support fun j _ ↦ (hnum_c j).pow _)
  have hfD_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries M.ιO D_C0) fD := by
    dsimp only [D_C0, denom, rmAugNullDenomQSeries]
    rw [map_pow]
    exact (hnum_c (Sum.inl 0)).pow Q.totalDegree
  refine ⟨Q_hom, D_C0, hD_ne, hmul, fN, fD, hfN_c, hfD_c, fun τ hlands ↦ ?_⟩
  have hcoords : (rmAugC0Bundle C0).IsHomogeneousCoords (C0.point τ).left
      (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ) := by
    dsimp only [rmAugC0Bundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
    exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (M.he c) odd_one (M.hr c) hr1 M.ιO τ
  have hunit0 : IsUnit (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ (Sum.inl 0)) :=
    (hcoords.landsIn_iff_isUnit (Sum.inl 0)).mp hlands
  refine ⟨pow_ne_zero _ hunit0.ne_zero, ?_⟩
  have hbase : CommRingCat.Hom.hom
      (Spec.preimage ((C0.point τ).left ≫ C0.scheme.hom)) = M.ιO := by
    rw [Over.w (C0.point τ)]
    change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom M.ιO))) = M.ιO
    rw [Spec.preimage_map]; rfl
  have hev := hπ₀.2.2 hlands Q
  have htrans : (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j (.of ℂ) (C0.point τ).left) =
      fun j ↦ rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ j *
        (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ (Sum.inl 0))⁻¹ :=
    funext fun j ↦ by
      simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hunit0 j
  rw [hev, hbase, htrans]
  exact (clear_denom_eval₂_C0 M.ιO (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ) _ _
    (mul_inv_cancel₀ hunit0.ne_zero) Q).symm

/-- Nonemptiness of the chart `V₂ := (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)`. -/
theorem v2_nonempty_rmAugC0Bundle (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    Nonempty ((rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)) := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ := M.charZero_OGlob
  have : 1 < M.r c := by have := M.hr3 c; omega
  have : Finite (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) := inferInstance
  let hV₂ : IsAffineOpen ((rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle (M.C0_aug c)).exists_affine_chart (Sum.inl 0))
  obtain ⟨ζ_T, hζ_T⟩ := exists_zetaLevelComplex_in_s7OGlob M c
  obtain ⟨b, hb⟩ := rmAugNullChartToFormalRingQ0_const_surj M.hιO ζ_T hζ_T (M.C0_aug c) (1 : M.OGlob)
  have hnt : Nontrivial Γ((M.C0_aug c).scheme.left, (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)) :=
    ⟨⟨b, 0, fun h0 ↦ by simp [h0] at hb⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ((M.C0_aug c).scheme.left, (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0))
  exact ⟨hV₂.isoSpec.inv ⟨m, hm.isPrime⟩⟩

end Z0QExpAnalyticHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
