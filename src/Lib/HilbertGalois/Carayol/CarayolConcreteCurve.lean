module

public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.CarayolGoodReductionRing
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.HilbertGalois.Carayol.CarayolExpandingNorm
import Lib.HilbertGalois.Carayol.CarayolSmoothCurveAssembly
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Carayol good-reduction ring, smooth charted Kuga–Sato `A^ν`, and curve assembly

Constructs smooth proper charted Kuga–Sato varieties `A^ν` and the Carayol good-reduction datum:
* `exists_carayol_good_ring_at_split_prime`: constructs `s : 𝓞 E_d` (`s ≠ 0`, `s ∉ wE.asIdeal`)
  inverting all bad primes in `S`, level integer `r`, dual-torsion order `#T`, and `star β_d - β_d`,
  yielding a Noetherian integrally closed `R = carayolGoodRing E_d s` mapping into `New.ClosurePlace`
  at `wE`,
* `carayol_kugaSato_smoothOfRelativeDimension_and_charted`: proves `A^ν → Spec R` is smooth of
  relative dimension `ν * 4g + 1`, proper, and `New.Variety.IsCharted` over both `R` and `New.Ω`,
* `exists_carayol_goodReductionDatum_of_complexData`: combines `CarayolThetaClosure`,
  `CarayolUniversalAbelian`, and `CarayolSmoothCurveAssembly` into `CarayolGoodReductionDatum`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ConcreteCurve

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Given `d` prime `≡ 7 [MOD 8]`, a rational prime `p` with `New.chiK d p = 1`, a finite bad set
`S` of places of `F`, a split place `u ∉ S` over `p` with a sibling `HasSiblingPlace u`, a place
`wE` of `E_d` over `u`, and auxiliary integers `r, N_T : ℕ` prime to `p`, there exists `s ≠ 0` in
`𝓞 E_d` (`s ∉ wE.asIdeal`) whose localization `R = carayolGoodRing E_d s` is a Noetherian normal
domain mapping into every `New.ClosurePlace` over `wE`, in which `r`, `N_T`, and
`star (carayolHalfInt F d) - carayolHalfInt F d` are units. -/
theorem exists_carayol_good_ring_at_split_prime {d p : ℕ} [New.PrimeSevenModEight d]
    [Fact p.Prime] [NumberField.IsCMField (cmCompositum F d)]
    (hchi : New.chiK d p = 1)
    (S : Finset (New.FinPlace F)) {u : New.FinPlace F} (hu_p : (p : 𝓞 F) ∈ u.asIdeal)
    (hu_S : u ∉ S) (hsib : HasSiblingPlace u)
    {wE : New.FinPlace (cmCompositum F d)} (hwE_below : wE.below F = u)
    {r N_T : ℕ} (hr : ¬ p ∣ r) (hNT : ¬ p ∣ N_T) :
    ∃ s : 𝓞 (cmCompositum F d),
      s ≠ 0 ∧
      s ∉ wE.asIdeal ∧
      IsNoetherianRing (carayolGoodRing (cmCompositum F d) s) ∧
      IsIntegrallyClosed (carayolGoodRing (cmCompositum F d) s) ∧
      IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodRing (cmCompositum F d) s) r) ∧
      IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodRing (cmCompositum F d) s) N_T) ∧
      IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodRing (cmCompositum F d) s)
        (star (carayolHalfInt F d) - carayolHalfInt F d)) ∧
      (∀ v ∈ S, ∀ a : 𝓞 F, a ∈ v.asIdeal → a ∉ u.asIdeal →
        ∃ t : 𝓞 (cmCompositum F d), t ∈ Ideal.map (algebraMap (𝓞 F) (𝓞 (cmCompositum F d))) v.asIdeal ∧
          IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodRing (cmCompositum F d) s) t)) ∧
      (∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
        ∀ x : carayolGoodRing (cmCompositum F d) s,
          algebraMap (carayolGoodRing (cmCompositum F d) s) New.Ω x ∈ A) := by
  classical
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  have hp : p.Prime := Fact.out
  have hp_wE : (p : 𝓞 E) ∈ wE.asIdeal := by
    have h : (p : 𝓞 F) ∈ (New.FinPlace.comap (algebraMap F E) wE).asIdeal := by
      change (p : 𝓞 F) ∈ (wE.below F).asIdeal
      rw [hwE_below]
      exact hu_p
    simpa using (New.FinPlace.mem_comap (algebraMap F E) (w := wE) (x := (p : 𝓞 F))).mp h
  have hnotMem_nat : ∀ {n : ℕ}, ¬ p ∣ n → (n : 𝓞 E) ∉ wE.asIdeal := by
    intro n hn hn_mem
    have hcop : IsCoprime (p : 𝓞 E) (n : 𝓞 E) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hn)).map
        (Int.castRingHom (𝓞 E))
    obtain ⟨x, y, hxy⟩ := hcop
    have h1 : (1 : 𝓞 E) ∈ wE.asIdeal := by
      rw [← hxy]
      exact wE.asIdeal.add_mem (wE.asIdeal.mul_mem_left x hp_wE) (wE.asIdeal.mul_mem_left y hn_mem)
    exact wE.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨b, -, -, -, -, hb_wE, -, hcop_β⟩ :=
    exists_carayol_split_beta_and_second_prime hchi hu_p hsib hwE_below
  have hstar_β_notMem : star β - β ∉ wE.asIdeal := by
    intro hmem
    have hmem' : star β - (b : 𝓞 E) ∈ wE.asIdeal := by
      have : star β - (b : 𝓞 E) = (star β - β) + (β - (b : 𝓞 E)) := by ring
      rw [this]
      exact wE.asIdeal.add_mem hmem hb_wE
    obtain ⟨x, y, hxy⟩ := hcop_β
    have h1 : (1 : 𝓞 E) ∈ wE.asIdeal := by
      rw [← hxy]
      exact wE.asIdeal.add_mem (wE.asIdeal.mul_mem_left x hb_wE) (wE.asIdeal.mul_mem_left y hmem')
    exact wE.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have h_ex : ∀ v : New.FinPlace F, v ∈ S → ∃ a : 𝓞 F, a ∈ v.asIdeal ∧ a ∉ u.asIdeal := by
    intro v hv
    by_contra hle
    push Not at hle
    have hv_eq : v = u := v.ext (v.isMaximal.eq_of_le u.isPrime.ne_top hle)
    exact hu_S (hv_eq ▸ hv)
  let a : New.FinPlace F → 𝓞 F := fun v ↦
    if hv : v ∈ S then (h_ex v hv).choose else 1
  have ha_v : ∀ v ∈ S, a v ∈ v.asIdeal := fun v hv ↦ by
    dsimp [a]; split_ifs
    exact (h_ex v hv).choose_spec.1
  have ha_u : ∀ v ∈ S, algebraMap (𝓞 F) (𝓞 E) (a v) ∉ wE.asIdeal := by
    intro v hv hmem
    change RingOfIntegers.mapRingHom (algebraMap F E) (a v) ∈ wE.asIdeal at hmem
    have h1 : a v ∈ (New.FinPlace.comap (algebraMap F E) wE).asIdeal :=
      (New.FinPlace.mem_comap (algebraMap F E) (w := wE) (x := a v)).mp hmem
    change a v ∈ (wE.below F).asIdeal at h1
    rw [hwE_below] at h1
    dsimp [a] at h1; split_ifs at h1
    exact (h_ex v hv).choose_spec.2 h1
  let s : 𝓞 E := (r : 𝓞 E) * (N_T : 𝓞 E) * (star β - β) *
    ∏ v ∈ S, algebraMap (𝓞 F) (𝓞 E) (a v)
  have hprod_notMem : (∏ v ∈ S, algebraMap (𝓞 F) (𝓞 E) (a v)) ∉ wE.asIdeal := by
    rw [wE.isPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact ha_u v hv hmem
  have hsw : s ∉ wE.asIdeal := by
    refine wE.isPrime.mul_notMem (wE.isPrime.mul_notMem (wE.isPrime.mul_notMem
      (hnotMem_nat hr) (hnotMem_nat hNT)) hstar_β_notMem) hprod_notMem
  have hs : s ≠ 0 := fun h0 ↦ hsw (h0 ▸ wE.asIdeal.zero_mem)
  obtain ⟨hloc, hnoeth, hic⟩ := carayolGoodRing_isLocalization_and_normal hs
  have hs_unit : IsUnit (algebraMap (𝓞 E) (carayolGoodRing E s) s) :=
    IsLocalization.Away.algebraMap_isUnit s
  have unit_of_dvd : ∀ {t : 𝓞 E}, t ∣ s → IsUnit (algebraMap (𝓞 E) (carayolGoodRing E s) t) := by
    rintro t ⟨u', hu'⟩
    exact isUnit_of_mul_isUnit_left (by rw [← map_mul, ← hu']; exact hs_unit)
  refine ⟨s, hs, hsw, hnoeth, hic,
    unit_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
    unit_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
    unit_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    fun v hv _ _ _ ↦ ⟨algebraMap (𝓞 F) (𝓞 E) (a v),
      Ideal.mem_map_of_mem _ (ha_v v hv),
      unit_of_dvd (dvd_trans (Finset.dvd_prod_of_mem (fun v ↦ algebraMap (𝓞 F) (𝓞 E) (a v)) hv)
        (dvd_mul_left _ _))⟩,
    fun A hAw x ↦ (carayolGoodRing_maps_into_closurePlace hs hsw hAw).2 x⟩

/-- For any `CarayolGoodReductionDatum` over a Noetherian ring `R ⊆ E_d` and any exponent `ν : ℕ`,
the Kuga–Sato variety `G.toUniversalData.toIntegralCurve.kugaSato ν` is smooth of relative
dimension `ν * carayolAbelianDim F + 1`, proper over `Spec R`, and `New.Variety.IsCharted` over
both `CommRingCat.of R` and `CommRingCat.of New.Ω`. -/
theorem carayol_kugaSato_smoothOfRelativeDimension_and_charted {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν : ℕ) :
    let Y := G.toUniversalData.toIntegralCurve.kugaSato ν
    SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1) Y.hom ∧
    IsProper Y.hom ∧
    New.Variety.IsCharted Y (CommRingCat.of R) ∧
    New.Variety.IsCharted Y (CommRingCat.of New.Ω) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hpow_smooth : ∀ n : ℕ,
      SmoothOfRelativeDimension (n * carayolAbelianDim F)
        (kugaSatoFiberPower G.base.left G.univAb n).hom := by
    intro n
    induction n with
    | zero =>
      dsimp [kugaSatoFiberPower]
      rw [zero_mul]
      exact inferInstance
    | succ n ih =>
      have : SmoothOfRelativeDimension (carayolAbelianDim F) G.univAb.hom := G.smooth_univAb
      have hcomp : SmoothOfRelativeDimension (carayolAbelianDim F + n * carayolAbelianDim F)
          (Limits.pullback.fst (kugaSatoFiberPower G.base.left G.univAb n).hom G.univAb.hom ≫
            (kugaSatoFiberPower G.base.left G.univAb n).hom) :=
        inferInstance
      rw [show carayolAbelianDim F + n * carayolAbelianDim F = (n + 1) * carayolAbelianDim F by
        ring] at hcomp
      exact hcomp
  have : SmoothOfRelativeDimension 1 G.base.hom := G.smooth_base
  have : SmoothOfRelativeDimension (ν * carayolAbelianDim F)
      (kugaSatoFiberPower G.base.left G.univAb ν).hom := hpow_smooth ν
  have hY_smooth : SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1)
      (G.toUniversalData.toIntegralCurve.kugaSato ν).hom := by
    change SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1)
      ((kugaSatoFiberPower G.base.left G.univAb ν).hom ≫ G.base.hom)
    infer_instance
  have hY_proper : IsProper (G.toUniversalData.toIntegralCurve.kugaSato ν).hom :=
    G.toUniversalData.toIntegralCurve.kugaSato_isProper ν
  have hY_charted_R :
      New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of R) :=
    ⟨New.Variety.HasAtlas.exists_isCharting
      (New.Variety.hasAtlas_algPointsOf (ν * carayolAbelianDim F + 1))⟩
  have hY_charted_Ω :
      New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of New.Ω) :=
    ⟨New.Variety.HasAtlas.exists_isCharting
      (New.Variety.hasAtlas_algPointsOf (ν * carayolAbelianDim F + 1))⟩
  exact ⟨hY_smooth, hY_proper, hY_charted_R, hY_charted_Ω⟩

/-- End-to-end Wave `3C-2` → `3C-3` curve & Kuga–Sato assembly: from a flat projective reduced
base `M → Spec R` (`R` Noetherian normal domain) carrying dense complex points, a `4g`-dim
`𝓞 E_d`-abelian scheme `A → M`, and the arc + 1-parameter holomorphic immersion + tangent-bound
covering hypothesis, produces a `CarayolGoodReductionDatum` whose Kuga–Sato varieties `A^ν` are
smooth of relative dimension `ν * 4g + 1`, proper, and charted over `R` and `New.Ω`. -/
theorem exists_carayol_goodReductionDatum_with_charted_kugaSato {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (C : CarayolFlatClosureDatum F (cmCompositum F d) R)
    (emb : CommRingCat.of R ⟶ CommRingCat.of ℂ) (hemb : Function.Injective emb)
    (h_cover : ∀ s : C.base.left,
      ∃ (w₀ : Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ C.base.left))
        (V : ValuationSubring ℂ) (arc : Spec (CommRingCat.of V) ⟶ C.base.left)
        (k : Type) (_ : Field k) (ϑ : V →+* k) (_ : IsLocalHom ϑ),
        s ⤳ arc (closedPoint (CommRingCat.of V)) ∧
        New.IsHolomorphicImmersionAt φ w₀ ∧
        New.specMap V.subtype ≫ arc = φ w₀ ∧
        (∀ w : Fin 1 → ℂ, φ w ≫ C.base.hom = Spec.map emb) ∧
        (∀ᶠ w : Fin 1 → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ)) ∧
        (∀ (T : ModuleCat k) (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ C.base.left),
          let t := New.specMap ϑ ≫ arc
          New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t →
          τ ≫ C.base.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ C.base.hom →
          (∀ l : T,
            New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
              New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t →
            l = 0) →
          Module.finrank k T ≤ 1)) :
    ∃ G : CarayolGoodReductionDatum F (cmCompositum F d) R,
      G.toCarayolFlatClosureDatum = C ∧
      ∀ ν : ℕ,
        let Y := G.toUniversalData.toIntegralCurve.kugaSato ν
        SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1) Y.hom ∧
        IsProper Y.hom ∧
        New.Variety.IsCharted Y (CommRingCat.of R) ∧
        New.Variety.IsCharted Y (CommRingCat.of New.Ω) := by
  have hsmooth : SmoothOfRelativeDimension 1 C.base.hom :=
    carayol_smoothOfRelativeDimension_one_of_arcs C.base emb hemb h_cover
  obtain ⟨G, hG, -⟩ := exists_carayol_goodReductionDatum_and_kugaSato C hsmooth
  exact ⟨G, hG, fun ν ↦ carayol_kugaSato_smoothOfRelativeDimension_and_charted G ν⟩

end ConcreteCurve

end Lib.HilbertGalois.Carayol
