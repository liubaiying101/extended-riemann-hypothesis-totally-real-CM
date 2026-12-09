module

public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugNullChart
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Injectivity and Base Compatibility of the `C0` Cusp Chart

Defines the shorthand `RMAugDualLatRing P he hn hr O` and proves for `C0 : RMAugNullClosure`:
1. `rmAugNullChartToFormalRingQ0_injective` and `rmAugNullChartToFormalRingQ0Lat_injective`
   (from complex analytic convergence and `C0.isSeparatingFamily.pointFn_ext`).
2. `rmAugNullStalkToFormalRingQ0Lat_injective` (localization of an injective hom into a domain).
3. `rmAugNullChartToFormalRingQ0Lat_base`: base `O`-algebra compatibility on `Γ(C0, V₀)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section C0CuspBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Shorthand for the true-lattice formal `q`-expansion ring `FormalRingQ0Lat (rmThetaDualLat ...)`.
-/
abbrev RMAugDualLatRing (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (O : Type*) [CommRing O] : Type _ :=
  FormalRingQ0Lat (rmThetaDualLat P e n r)
    (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
    (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O

private lemma clear_denom_eval₂' {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (P : MvPolynomial σ R) :
    u ^ P.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P =
      ∑ s ∈ P.support, φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) *
        ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ P.totalDegree =
      u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ P.totalDegree * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (P.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
      (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) =
      φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) *
        ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- The chart cusp-expansion map `rmAugNullChartToFormalRingQ0` on `Γ(C0, V₀)` is injective
whenever `ιO : O →+* ℂ` is injective. -/
theorem rmAugNullChartToFormalRingQ0_injective {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ)
    (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Injective (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0) := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  rw [injective_iff_map_eq_zero]
  intro b hb
  let L_C0 := rmAugC0Bundle C0
  let V₀ := L_C0.opens (Sum.inl 0)
  have hex := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)
  let hU : IsAffineOpen V₀ := Classical.choose hex
  let hch := Classical.choose_spec hex
  let π₀ := Classical.choose hch
  let hπ₀ := Classical.choose_spec hch
  obtain ⟨Q, rfl⟩ := hπ₀.1 b
  have hQ_eval : MvPolynomial.eval₂ FormalQSeries.constHom
      (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) Q = 0 := by
    have hb' := congrArg (fun x : FormalRingQ0 _ _ _ O ↦ x.1) hb
    change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ Q) = 0 at hb'
    rwa [affineChartQSeriesHom_apply] at hb'
  let num : RMLevelIndex P e (r * r * n) ⊕ Unit →
      FormalQSeries F (rmAugQLattice P he hn hr) O :=
    fun j ↦ rmAugNullNumQSeries P he hn hr j ζ
  let denom : FormalQSeries F (rmAugQLattice P he hn hr) O :=
    rmAugNullDenomQSeries P he hn hr ζ
  let uinv : FormalQSeries F (rmAugQLattice P he hn hr) O :=
    ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹)
  have hu : denom * uinv = 1 := (isUnit_rmAugNullDenomQSeries P he hn hr ζ).mul_val_inv
  have hQ_eval' : MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ num j * uinv) Q = 0 := by
    have hfun : (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) = fun j ↦ num j * uinv :=
      funext fun _ ↦ rfl
    rwa [hfun] at hQ_eval
  let Q_hom : FormalQSeries F (rmAugQLattice P he hn hr) O :=
    ∑ s ∈ Q.support, FormalQSeries.constHom (Q.coeff s) *
      denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  have hQ_hom_zero : Q_hom = 0 := by
    dsimp only [Q_hom]
    rw [← clear_denom_eval₂' FormalQSeries.constHom num denom uinv hu Q, hQ_eval', mul_zero]
  have hζ_u : Units.map ιO.toMonoidHom ζ = zetaLevelComplex P e n r := Units.ext hζ
  have hnum_c (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num j))
      (fun τ ↦ rmAugNullCoords P e n r τ j) := by
    dsimp only [num]; rw [rmAugNullNumQSeries.eq_def]
    rcases j with s | ⟨⟩
    · rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map, hζ_u]
      exact (isConvergentQSeries_rmLevelThetaNull_aug P he hn hr s).pow _
    · rw [rmAugE0QSeries_map]; exact isConvergentQSeries_rmAugNullNum P he hn hr (Sum.inr ())
  have hconst (a : O) : TateCuspData.mapFormalQSeries (M := rmAugQLattice P he hn hr) ιO
      (FormalQSeries.constHom a) = FormalQSeries.constHom (ιO a) := by
    classical
    ext ν
    change ιO (if ν = PosSupport.zero _ then a else 0) =
      if ν = PosSupport.zero _ then ιO a else 0
    split_ifs <;> simp
  have hmap : TateCuspData.mapFormalQSeries ιO Q_hom =
      ∑ s ∈ Q.support, FormalQSeries.constHom (ιO (Q.coeff s)) *
        (TateCuspData.mapFormalQSeries ιO (num (Sum.inl 0))) ^
          (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, (TateCuspData.mapFormalQSeries ιO (num j)) ^ s j := by
    dsimp [Q_hom, denom, num, rmAugNullDenomQSeries, rmAugNullNumQSeries]
    simp [map_sum, map_mul, map_pow, map_prod, hconst]
  let Fval (τ : HilbertHalfSpace F) : ℂ :=
    ∑ s ∈ Q.support, ιO (Q.coeff s) *
      rmAugNullCoords P e n r τ (Sum.inl 0) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
      ∏ j ∈ s.support, rmAugNullCoords P e n r τ j ^ s j
  have hsum : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO Q_hom) Fval := by
    rw [hmap]
    exact isConvergentQSeries_sum Q.support fun s _ ↦
      hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
        (isConvergentQSeries_constHom (ιO (Q.coeff s))) ((hnum_c (Sum.inl 0)).pow _))
        (isConvergentQSeries_prod s.support fun j _ ↦ (hnum_c j).pow _)
  have hFval_zero (τ : HilbertHalfSpace F) : Fval τ = 0 := by
    have hs1 : HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦
        (0 : FormalQSeries F (rmAugQLattice P he hn hr) ℂ).coeff ν * eF ν.1 τ) (Fval τ) := by
      simpa [hQ_hom_zero] using (hsum τ).2
    have hs0 : HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦
        (0 : FormalQSeries F (rmAugQLattice P he hn hr) ℂ).coeff ν * eF ν.1 τ) 0 := by
      have hfun : (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦
          (0 : FormalQSeries F (rmAugQLattice P he hn hr) ℂ).coeff ν * eF ν.1 τ) = 0 :=
        funext fun _ ↦ zero_mul _
      rw [hfun]
      exact hasSum_zero
    exact hs1.unique hs0
  have hagree (τ : HilbertHalfSpace F) (hlands : New.LandsIn (C0.point τ).left V₀) :
      New.PointFn.ofSection (π₀ Q) (CommRingCat.of ℂ) (C0.point τ).left =
        New.PointFn.ofSection (0 : Γ(C0.scheme.left, V₀)) (CommRingCat.of ℂ)
          (C0.point τ).left := by
    have hcoords : L_C0.IsHomogeneousCoords (C0.point τ).left (rmAugNullCoords P e n r τ) := by
      dsimp only [L_C0, rmAugC0Bundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ
    have hunit0 : IsUnit (rmAugNullCoords P e n r τ (Sum.inl 0)) :=
      (hcoords.landsIn_iff_isUnit (Sum.inl 0)).mp hlands
    have hne0 : rmAugNullCoords P e n r τ (Sum.inl 0) ≠ 0 := hunit0.ne_zero
    have hbase : CommRingCat.Hom.hom
        (Spec.preimage ((C0.point τ).left ≫ C0.scheme.hom)) = ιO := by
      rw [Over.w (C0.point τ)]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
      rw [Spec.preimage_map]; rfl
    have hev := hπ₀.2.2 hlands Q
    have htrans : (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j (.of ℂ) (C0.point τ).left) =
        fun j ↦ rmAugNullCoords P e n r τ j * (rmAugNullCoords P e n r τ (Sum.inl 0))⁻¹ :=
      funext fun j ↦ by
        simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hunit0 j
    rw [hev, hbase, htrans]
    have h0 : New.PointFn.ofSection (0 : Γ(C0.scheme.left, V₀)) (CommRingCat.of ℂ)
        (C0.point τ).left = 0 := by
      rw [← map_zero π₀, hπ₀.2.2 hlands 0, map_zero]
    rw [h0]
    refine mul_left_cancel₀ (pow_ne_zero Q.totalDegree hne0) ?_
    rw [mul_zero]
    change rmAugNullCoords P e n r τ (Sum.inl 0) ^ Q.totalDegree *
      MvPolynomial.eval₂ ιO (fun j ↦ rmAugNullCoords P e n r τ j *
        (rmAugNullCoords P e n r τ (Sum.inl 0))⁻¹) Q = 0
    rw [clear_denom_eval₂' ιO (rmAugNullCoords P e n r τ) _ _ (mul_inv_cancel₀ hne0) Q]
    exact hFval_zero τ
  have h_ext := C0.isSeparatingFamily.pointFn_ext
    (New.PointFn.isRegularOn_ofSection (π₀ Q))
    (New.PointFn.isRegularOn_ofSection (0 : Γ(C0.scheme.left, V₀)))
    hagree Γ(C0.scheme.left, V₀) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
  rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id,
    New.PointFn.ofSection_map_fromSpec, New.PointFn.ofSection_map_fromSpec] at h_ext

/-- `rmAugNullChartToFormalRingQ0Lat` is injective on `Γ(C0, V₀)`. -/
theorem rmAugNullChartToFormalRingQ0Lat_injective {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ)
    (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Injective (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0) := by
  intro a b hab
  apply rmAugNullChartToFormalRingQ0_injective hιO ζ hζ C0
  refine Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))
  have hle := rmAugQLattice_le_rmThetaCongDualLat P he hn hr
  have hcoeff := congrArg (fun f : RMAugDualLatRing P he hn hr O ↦
    f.1.1.coeff ⟨ν.1, hle ν.2.1, ν.2.2⟩) hab
  change (formalRingQ0OfLe hle _ _ O (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 a)).1.coeff
      ⟨ν.1, hle ν.2.1, ν.2.2⟩ =
    (formalRingQ0OfLe hle _ _ O (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 b)).1.coeff
      ⟨ν.1, hle ν.2.1, ν.2.2⟩ at hcoeff
  simpa [formalRingQ0OfLe, formalQSeriesOfLe, ν.2.1] using hcoeff

/-- `rmAugNullStalkToFormalRingQ0Lat` is injective on `Localization.AtPrime c₀`. -/
theorem rmAugNullStalkToFormalRingQ0Lat_injective {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Injective (rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0) := by
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
  have : c₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective c₀.primeCompl x
  dsimp only at hmk
  have hsp : x * algebraMap _ (Localization.AtPrime c₀) s.1 =
      algebraMap _ (Localization.AtPrime c₀) a := by
    have := IsLocalization.mk'_spec (S := Localization.AtPrime c₀) a s; rwa [hmk] at this
  have ha0 : rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a = 0 := by
    have hmap := congrArg (rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0) hsp
    rw [map_mul, hx, zero_mul] at hmap
    have ha_eq : rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
        (algebraMap _ (Localization.AtPrime c₀) a) =
        rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a :=
      Subtype.ext <| Subtype.ext <| by
        change (rmAugToCongDualQ0 P he hn hr O (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0
          (algebraMap _ _ a))).1 = _
        rw [show rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ a) =
            rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 a from Subtype.ext (by
          change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ a) = _
          exact localizedQSeriesHom_algebraMap _ c₀ _ a)]; rfl
    exact ha_eq.symm.trans hmap.symm
  have ha_zero : a = 0 := rmAugNullChartToFormalRingQ0Lat_injective hιO ζ hζ C0
    (ha0.trans (map_zero _).symm)
  rw [← hmk, ha_zero, IsLocalization.mk'_zero]

/-- Base `O`-compatibility on `Γ(C0, V₀)`. -/
theorem rmAugNullChartToFormalRingQ0Lat_base {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ)
    (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) (o : O) :
    rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0
        (C0.scheme.hom.appLE ⊤ ((rmAugC0Bundle C0).opens (Sum.inl 0)) le_top
          ((Scheme.ΓSpecIso (.of O)).inv o)) =
      FormalRingQ0Lat.constHom O o := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have hex := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)
  let hU : IsAffineOpen V₀ := Classical.choose hex
  let hch := Classical.choose_spec hex
  let π₀ := Classical.choose hch
  let hπ₀ := Classical.choose_spec hch
  have hspec : Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) =
      Spec.map ((Scheme.ΓSpecIso (.of O)).inv ≫ C0.scheme.hom.appLE ⊤ V₀ le_top) := by
    change New.specMap (π₀.comp MvPolynomial.C) = _
    rw [hπ₀.2.1]
    have hcomp := (isAffineOpen_top (Spec (.of O))).SpecMap_appLE_fromSpec C0.scheme.hom hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hcomp
    exact hcomp.symm
  have hsec : π₀ (MvPolynomial.C o) =
      C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o) :=
    congrArg (fun φ : CommRingCat.of O ⟶ Γ(C0.scheme.left, V₀) ↦ φ o) (Spec.map_inj.mp hspec)
  rw [← hsec]
  refine Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ ?_
  change (rmAugToCongDualQ0 P he hn hr O (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0
    (π₀ (MvPolynomial.C o)))).1.coeff ν = (FormalQSeries.constHom o).coeff ν
  have hC : rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (π₀ (MvPolynomial.C o)) =
      ⟨FormalQSeries.constHom o, constHom_mem_formalRingQ0 _ _ _ o⟩ := Subtype.ext <| by
    change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.C o)) = _
    rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C]
  rw [hC]
  classical
  change (if h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) then
      (FormalQSeries.constHom o).coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if ν = PosSupport.zero _ then o else 0
  by_cases hν : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
  · simp only [hν, ↓reduceDIte]
    by_cases hz : ν.1 = 0
    · have h1 : (⟨ν.1, hν, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) = PosSupport.zero _ :=
        Subtype.ext hz
      have h2 : ν = PosSupport.zero _ := Subtype.ext hz
      change (if (⟨ν.1, hν, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) =
          PosSupport.zero _ then o else 0) = if ν = PosSupport.zero _ then o else 0
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
    · have h1 : (⟨ν.1, hν, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) ≠ PosSupport.zero _ :=
        fun h ↦ hz (congrArg Subtype.val h)
      have h2 : ν ≠ PosSupport.zero _ := fun h ↦ hz (congrArg Subtype.val h)
      change (if (⟨ν.1, hν, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) =
          PosSupport.zero _ then o else 0) = if ν = PosSupport.zero _ then o else 0
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
  · have hz : ν.1 ≠ 0 := by
      intro h
      rw [h] at hν
      exact hν (FractionalIdeal.zero_mem _)
    have h2 : ν ≠ PosSupport.zero _ := fun h ↦ hz (congrArg Subtype.val h)
    simp [hν, h2]

end C0CuspBase

end Lib.HilbertModularForms.Geometry.Engine
