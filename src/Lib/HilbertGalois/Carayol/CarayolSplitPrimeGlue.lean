module

public import Lib.HilbertGalois.Carayol.CarayolOddRankGlue
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.ClassField.Global.Chebotarev
import Lib.GaloisRep.Main.OddRank
import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet
import Mathlib.Algebra.Order.Star.Real

/-!
# `OddRank` gluing for split-prime Carayol realization (`CarayolSplitPrimeShimuraProp`)

Defines `CarayolSplitPrimeCurveGalRepData` and `CarayolSplitPrimeCMRealizationProp` (exact
split-prime analogues of `CarayolCurveGalRepData` and `CarayolCMRealizationProp`, carrying
`HasSiblingPlace` on `v` and `u` and `3 ≤ w.k τ₀`), and proves
`carayolSplitPrimeShimura_of_cmSplitPrimeRealization` via `New.GaloisRep.exists_attached_of_open_subgroups`.
To ensure the ramified auxiliary prime `P₀ ∣ d₀` also satisfies `HasSiblingPlace P₀`, `d₀` is chosen
via `New.chebotarev` at a degree-1 prime of `F` with Frobenius acting as complex conjugation on
`ζ_{8ℓ}`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Pointwise

namespace Lib.HilbertGalois.Carayol

/-- Split-prime 2-dimensional Galois representation output from `M_{D, E}` + Kuga–Sato `A^ν`
over a CM quadratic extension `E / F` (requiring `good_away` and `good_at_ell` only at places
with a sibling place over the same rational prime). -/
structure CarayolSplitPrimeCurveGalRepData (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (k : ℕ) (w : QuatWeight F)
    (S : Finset (New.FinPlace F)) (a_T a_S : New.FinPlace F → ℂ) where
  ρ : New.GalRep ℓ (cmCompositum F d) (Fin 2)
  continuous : Continuous ρ
  isTraceNondeg : New.IsTraceNondeg ρ
  good_away :
    ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v →
      New.chiK d v.q.minFac = 1 →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S v))
  good_at_ell :
    ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
      New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u → u ∉ S →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = u → star wE ≠ wE → wE.q = u.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          New.GaloisRep.IsGoodAt ρ A ∧
          (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
            HasJumpsAtEmb ρ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
          ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt ρ A s (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))

/-- **Split-prime Carayol CM realization contract**: exact split-prime analogue of
`CarayolCMRealizationProp`, carrying `3 ≤ w.k τ₀`, `HasSiblingPlace`, and good reduction at `u₀`. -/
def CarayolSplitPrimeCMRealizationProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k → ∀ (w : QuatWeight F), (∀ τ : InfinitePlace F, 2 ≤ w.k τ) → 3 ≤ w.k τ₀ →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic), IsOpen (K : Set D.QuatAdelic) → K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w), f_D ∈ IndefQuatForms D τ₀ hsplit w K → f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (f_D z) = a_S v • f_D z) →
    (New.inducedPrime (p := ℓ) τ₀.embedding ∉ S) →
    D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
    HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
    w.k τ₀ = k →
    ∀ (d : ℕ) [New.PrimeSevenModEight d], New.chiK d ℓ = 1 →
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    Nonempty (CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S)

section SplitPrimeGluing

private lemma isSplit_of_not_mem_ell' {ℓ : ℕ} {F : Type} [Field F] [NumberField F] {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : D.IsSplitAtFinPlace v := by
  by_contra hnot; have hmem : v ∈ D.ramFinPlaces := hnot
  rcases hram with h0 | ⟨v₀, hv₀, h1⟩
  · simp [h0] at hmem
  · rw [h1, Set.mem_singleton_iff] at hmem; exact hv (hmem ▸ hv₀)

private lemma not_mem_sq_of_not_dvd_different {F : Type} [Field F] [NumberField F]
    {v : New.FinPlace F} {p : ℕ} (hp : p.Prime) (hndvd : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (p : 𝓞 F) ∉ v.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ v.asIdeal 2 (by simp [hp.ne_zero])
    (by simp [Ideal.map_span, hsq] : v.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)))

private lemma split_place_of_decompGroup_le' {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {d : ℕ} [New.PrimeSevenModEight d]
    {v : New.FinPlace F} {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    (hdec : New.decompGroup Gal(New.Ω/F) A ≤ galCompositumSubgroup F d) :
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    ∃ wE : New.FinPlace (cmCompositum F d),
      New.IsPlaceOver A wE ∧ wE.below F = v ∧ star wE ≠ wE ∧ wE.q = v.q := by
  have : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
  obtain ⟨wE, hwE, hwE_below⟩ := hA.exists_above (L := cmCompositum F d)
  refine ⟨wE, hwE, hwE_below, fun hstar ↦ ?_, ?_⟩
  · have hd : d ≠ 0 := (Fact.out : d.Prime).ne_zero
    let f_lift := (IsScalarTower.toAlgHom F (cmCompositum F d) New.Ω).comp ({ toRingEquiv := starRingAut, commutes' := cmCompositum_star_algebraMap F d } : cmCompositum F d ≃ₐ[F] cmCompositum F d).toAlgHom
    let c₀ : Gal(New.Ω/F) := Normal.algHomEquivAut F New.Ω New.Ω (f_lift.liftNormal New.Ω)
    have hc₀ (x : cmCompositum F d) : c₀ (algebraMap _ New.Ω x) = algebraMap _ New.Ω (star x) :=
      (DFunLike.congr_fun ((Normal.algHomEquivAut F New.Ω New.Ω).symm_apply_apply (f_lift.liftNormal New.Ω)) (algebraMap _ New.Ω x)).trans (by simpa [f_lift] using AlgHom.liftNormal_commutes f_lift New.Ω x)
    have hstar_gen : star (sqrtNegDGen F d) = -sqrtNegDGen F d := by
      let φ : cmCompositum F d →+* ℂ := Classical.choice inferInstance
      have hre0 : (φ (sqrtNegDGen F d)).re = 0 := by
        have hsq : (φ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
        have him := congrArg Complex.im hsq; have hre := congrArg Complex.re hsq
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im, neg_zero] at him hre
        rcases mul_eq_zero.mp (by linarith : 2 * (φ (sqrtNegDGen F d)).re * (φ (sqrtNegDGen F d)).im = 0) with h1 | h2 <;> nlinarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)]
      exact φ.injective (by rw [New.map_star_complex, map_neg]; exact Complex.ext (by simp [hre0]) (by simp))
    have hc₀A : New.IsPlaceOver (c₀ • A) wE := fun x ↦ by
      have hc₀_inv : c₀⁻¹ • algebraMap (cmCompositum F d) New.Ω (x : cmCompositum F d) = algebraMap _ New.Ω (star (x : cmCompositum F d)) := by
        change c₀.symm _ = _; rw [AlgEquiv.symm_apply_eq]; simpa [star_star] using (hc₀ (star (x : cmCompositum F d))).symm
      have hsm := New.smul_apply_smul_lt_one_iff (A := A) c₀ (x := c₀⁻¹ • algebraMap (cmCompositum F d) New.Ω (x : cmCompositum F d))
      rw [smul_inv_smul, hc₀_inv] at hsm; change (c₀ • A).valuation (algebraMap _ New.Ω (x : cmCompositum F d)) < 1 ↔ x ∈ wE.asIdeal; rw [hsm, ← hstar]; simpa [New.valuationVia] using hwE (star x)
    obtain ⟨h, hh⟩ := hwE.exists_smul Gal(New.Ω / cmCompositum F d) hc₀A
    have hfix := hdec (by rw [MulAction.mem_stabilizer_iff, mul_smul]; change h⁻¹ • (c₀ • A) = A; rw [← hh, inv_smul_smul] : (galCompositumEquiv F d h⁻¹).1 * c₀ ∈ New.decompGroup Gal(New.Ω/F) A)
    change (galCompositumEquiv F d h⁻¹).1 (c₀ (sqrtNegDOmega d)) = sqrtNegDOmega d at hfix
    rw [show c₀ (sqrtNegDOmega d) = -sqrtNegDOmega d from by simpa [hstar_gen] using hc₀ (sqrtNegDGen F d), map_neg, (galCompositumEquiv F d h⁻¹).2] at hfix
    exact absurd (by linear_combination -hfix / 2 : sqrtNegDOmega d = 0) fun h0 ↦ hd <| by simpa [h0] using (sqrtNegDOmega_sq d).symm
  · have h_field : (New.fixedFieldOf (New.decompGroup Gal(New.Ω / cmCompositum F d) A)).toSubfield = (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)).toSubfield := by
      ext x; exact ⟨fun hx ⟨g, hg⟩ ↦ hx ⟨(galCompositumEquiv F d).symm ⟨g, hdec hg⟩, (New.mem_decompGroup_iff).mpr ((New.mem_decompGroup_iff).mp hg)⟩,
        fun hx ⟨g, hg⟩ ↦ hx ⟨(galCompositumEquiv F d g).1, (New.mem_decompGroup_iff).mpr ((New.mem_decompGroup_iff).mp hg)⟩⟩
    rw [← hwE.residueCard_fixedFieldOf_decompGroup Gal(New.Ω / cmCompositum F d), ← hA.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)]
    exact congrArg (fun S : Subfield New.Ω ↦ New.residueCard S A) h_field

/-- Choose a prime `d₀ > B` with `d₀ ≡ 7 [MOD 8]` and `chiK d₀ ℓ = 1` having a degree-1
unramified place `P₀ ∣ d₀` in `F` (hence `HasSiblingPlace P₀` when `[F : ℚ] ≥ 2`). -/
private theorem exists_primeSevenModEight_chebotarev (ℓ B : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) :
    ∃ (d₀ : ℕ) (P₀ : New.FinPlace F), d₀.Prime ∧ d₀ % 8 = 7 ∧ B < d₀ ∧
      (ℓ = 2 ∨ ℓ ∣ d₀ + 1) ∧ (d₀ : 𝓞 F) ∈ P₀.asIdeal ∧ (d₀ : 𝓞 F) ∉ P₀.asIdeal ^ 2 ∧
      HasSiblingPlace P₀ := by
  classical
  let m : ℕ := 8 * ℓ; have hm_pos : 0 < m := Nat.mul_pos (by decide) (Fact.out : ℓ.Prime).pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hdeg_cyc : (Polynomial.cyclotomic m New.Ω).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero m New.Ω), Polynomial.natDegree_cyclotomic]
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m New.Ω) hdeg_cyc
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff (n := m) (R := New.Ω)).mp hζ_root
  obtain ⟨c, hc_conj⟩ := New.exists_isComplexConj Gal(New.Ω/F) (IsTotallyReal.isReal (InfinitePlace.mk (Classical.arbitrary (F →+* ℂ))))
  have hc_zeta : c • ζ = ζ⁻¹ := by
    obtain ⟨j, hj⟩ := hc_conj; apply j.injective; rw [hj, map_inv₀]
    have h1 : (j ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have hn : ‖j ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp (by simpa using congrArg (‖·‖) h1)
    have hmul : j ζ * star (j ζ) = 1 := by change j ζ * (starRingEnd ℂ) (j ζ) = 1; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  let W : Set Gal(New.Ω/F) := {g | g • ζ = ζ⁻¹}
  have hW_open : IsOpen W := by
    have hW_eq : W = (fun g : Gal(New.Ω/F) ↦ c⁻¹ * g) ⁻¹' (MulAction.stabilizer Gal(New.Ω/F) ζ : Set Gal(New.Ω/F)) := by
      ext g; change g • ζ = ζ⁻¹ ↔ (c⁻¹ * g) • ζ = ζ
      rw [mul_smul, inv_smul_eq_iff, hc_zeta, eq_comm]
    exact hW_eq ▸ (New.IsProGalois.isOpen_stabilizer ζ).preimage (continuous_const.mul continuous_id)
  let D_F : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 F))
  have hD_F : 0 < D_F := Nat.pos_of_ne_zero (by simpa [D_F, Ideal.absNorm_eq_zero_iff] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  let N_bad : ℕ := m * (B + 1).factorial * D_F
  have hN_bad : N_bad ≠ 0 := mul_ne_zero (mul_ne_zero hm_pos.ne' (Nat.factorial_ne_zero _)) hD_F.ne'
  obtain ⟨P₀, hP₀_not_S, hP₀_prime, A₀, hA₀, σ, hσ_W, hσ_frob, -⟩ :=
    New.chebotarev hW_open ⟨c, hc_zeta⟩ (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN_bad)))
  let d₀ := P₀.q
  have hd₀_ndvd : ¬ d₀ ∣ N_bad := fun hdvd ↦ hP₀_not_S <| by
    change P₀.asIdeal ∣ Ideal.span {(N_bad : 𝓞 F)}; rw [Ideal.dvd_span_singleton]
    obtain ⟨t, ht⟩ := hdvd; rw [ht, Nat.cast_mul]; exact P₀.asIdeal.mul_mem_right _ (Ideal.absNorm_mem P₀.asIdeal)
  have hB_lt : B < d₀ := by
    by_contra hle; exact hd₀_ndvd (dvd_trans (Nat.dvd_factorial hP₀_prime.pos (by omega)) (dvd_trans (dvd_mul_left _ m) (dvd_mul_right _ D_F)))
  have hm_not_mem : (m : 𝓞 F) ∉ P₀.asIdeal := fun hmem ↦ hd₀_ndvd <| by
    obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.mpr hmem; have hnorm := congrArg Ideal.absNorm hJ
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank F, Int.natAbs_pow, Int.natAbs_natCast, map_mul] at hnorm
    exact dvd_trans (hP₀_prime.dvd_of_dvd_pow ⟨Ideal.absNorm J, hnorm⟩) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hζ_val : A₀.valuation ζ ≤ 1 := by
    by_contra hnot
    have hpow := one_lt_pow₀ (lt_of_not_ge hnot) hm_pos.ne'
    rw [← map_pow, hζ.pow_eq_one, map_one] at hpow; exact lt_irrefl 1 hpow
  have h_sub_lt : A₀.valuation (ζ ^ (d₀ + 1) - 1) < 1 := by
    have hfrob := hσ_frob.2 ζ hζ_val; rw [show σ • ζ = ζ⁻¹ from hσ_W] at hfrob
    rw [show ζ ^ (d₀ + 1) - 1 = -ζ * (ζ⁻¹ - ζ ^ d₀) by
      rw [neg_mul, mul_sub, mul_inv_cancel₀ (hζ.ne_zero hm_pos.ne'), ← pow_succ']; ring, map_mul, Valuation.map_neg]
    rw [mul_comm]; exact mul_lt_one_of_lt_of_le hfrob hζ_val
  have hζ_pow_one : ζ ^ (d₀ + 1) = 1 := by
    by_contra hne; let ω := ζ ^ (d₀ + 1)
    have hωm : ω ^ m = 1 := by dsimp [ω]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hsum0 : ∑ i ∈ Finset.range m, ω ^ i = 0 :=
      (mul_eq_zero.mp (by rw [geom_sum_mul, hωm, sub_self])).resolve_right (sub_ne_zero.mpr hne)
    have hm_eq : (m : New.Ω) = ∑ i ∈ Finset.range m, (1 - ω ^ i) := by simp [Finset.sum_sub_distrib, hsum0]
    have hω_le : A₀.valuation ω ≤ 1 := by rw [show ω = ζ ^ (d₀ + 1) from rfl, map_pow]; exact pow_le_one' hζ_val _
    have hterm_lt : ∀ i ∈ Finset.range m, A₀.valuation (1 - ω ^ i) < 1 := fun i _ ↦ by
      rw [show (1 - ω ^ i : New.Ω) = -(ω - 1) * ∑ j ∈ Finset.range i, ω ^ j by rw [neg_mul, mul_comm (ω - 1), geom_sum_mul]; ring,
        map_mul, Valuation.map_neg]
      exact mul_lt_one_of_lt_of_le h_sub_lt (A₀.valuation.map_sum_le fun j _ ↦ by rw [map_pow]; exact pow_le_one' hω_le _)
    exact hm_not_mem (hA₀.valuation_natCast_lt_one_iff.mp (hm_eq ▸ Valuation.map_sum_lt A₀.valuation one_ne_zero hterm_lt))
  have hm_dvd : m ∣ d₀ + 1 := hζ.dvd_of_pow_eq_one (d₀ + 1) hζ_pow_one
  have hd₀_unram : (d₀ : 𝓞 F) ∉ P₀.asIdeal ^ 2 := not_mem_sq_of_not_dvd_different hP₀_prime fun h ↦ hP₀_not_S <|
    h.trans (Ideal.dvd_span_singleton.mpr (by rw [show (N_bad : 𝓞 F) = (m * (B + 1).factorial : 𝓞 F) * D_F by simp [N_bad]]; exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)))
  exact ⟨d₀, P₀, hP₀_prime, by have : 8 ∣ d₀ + 1 := dvd_trans (dvd_mul_right 8 ℓ) hm_dvd; omega,
    hB_lt, Or.inr (dvd_trans (dvd_mul_left ℓ 8) hm_dvd), Ideal.absNorm_mem P₀.asIdeal, hd₀_unram,
    hasSiblingPlace_of_prime_q_unramified hdeg hP₀_prime hd₀_unram⟩

lemma carayol_chiK_eq_one_of_q_eq_prime {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {wE : New.FinPlace (cmCompositum F d)} {p : ℕ} (hp : p.Prime) (hq : wE.q = p) (hd : (d : 𝓞 F) ∉ (wE.below F).asIdeal) :
    New.chiK d p = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩; let : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let u₀ : New.FinPlace (New.QuadField d) := wE.below (New.QuadField d)
  have hu₀_p : (p : 𝓞 (New.QuadField d)) ∈ u₀.asIdeal := by simpa [u₀, New.FinPlace.below, hq] using Ideal.absNorm_mem wE.asIdeal
  have : u₀.asIdeal.IsMaximal := u₀.isMaximal
  let : Field (𝓞 (New.QuadField d) ⧸ u₀.asIdeal) := Ideal.Quotient.field u₀.asIdeal
  let : Field (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Ideal.Quotient.field wE.asIdeal
  let f : 𝓞 (New.QuadField d) ⧸ u₀.asIdeal →+* 𝓞 (cmCompositum F d) ⧸ wE.asIdeal :=
    Ideal.quotientMap wE.asIdeal (algebraMap (𝓞 (New.QuadField d)) (𝓞 (cmCompositum F d))) le_rfl
  have : Finite (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact (hq ▸ hp.pos).ne')
  let : Fintype (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Fintype.ofFinite _; let : Fintype (𝓞 (New.QuadField d) ⧸ u₀.asIdeal) := Fintype.ofInjective f f.injective
  have hle : u₀.q ≤ p := by
    change u₀.asIdeal.absNorm ≤ p; rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective f f.injective).trans (by rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]; exact hq.le)
  have hne_neg : New.chiK d p ≠ -1 := (New.QuadField.q_eq_iff_chiK_ne_neg_one u₀ hu₀_p).mp (le_antisymm hle (carayol_prime_le_q_of_mem hu₀_p))
  have hpd : p ≠ d := fun h ↦ hd <| by simpa [h, New.FinPlace.below, hq] using Ideal.absNorm_mem wE.asIdeal
  rcases New.chiK_cases d p with ⟨h0, _⟩ | ⟨_, h1⟩ <;> [exact absurd h0 hpd; exact h1.resolve_right hne_neg]

/-- Any `CarayolSplitPrimeCurveGalRepData` over `cmCompositum F d` yields a representation of
`galCompositumSubgroup F d` attached to `carayolHeckePolySystem a_T a_S`. -/
theorem attached_galCompositum_of_carayolSplitPrimeData {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {d : ℕ} [New.PrimeSevenModEight d] [NumberField.IsCMField (cmCompositum F d)]
    (hdata : CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S) :
    New.GaloisRep.Attached (carayolHeckePolySystem a_T a_S)
      (hdata.ρ.comp (galCompositumEquiv F d).symm.toMonoidHom) (galCompositumSubgroup F d).subtype := by
  obtain ⟨hopen, _⟩ := galCompositumSubgroup_isOpen_and_normal F d
  have : IsClosed (galCompositumSubgroup F d : Set Gal(New.Ω/F)) := (galCompositumSubgroup F d).isClosed_of_isOpen hopen
  refine ⟨hdata.continuous.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl),
    hdata.isTraceNondeg.comp _ (by rw [MonoidHom.range_eq_top.mpr (galCompositumEquiv F d).symm.surjective]; infer_instance),
    hopen.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
  have h_most : ∀ᶠ y : New.FrobeniusDatum F in New.mostFrobenii F, y.place ∉ S ∧ (ℓ : 𝓞 F) ∉ y.place.asIdeal ∧
      (d : 𝓞 F) ∉ y.place.asIdeal ∧ ¬ y.place.asIdeal ∣ differentIdeal ℤ (𝓞 F) ∧
      New.inertiaGroup Gal(New.Ω/F) y.valuationSubring ≤ galCompositumSubgroup F d :=
    New.eventually_mostFrobenii (S.finite_toSet.eventually_cofinite_notMem.and ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and
      ((New.finite_natCast_mem d).eventually_cofinite_notMem.and
        ((Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).eventually_cofinite_notMem.and (New.finite_ramified hopen)))))
      fun y ⟨hS, hℓ, hd, hdiff, hI⟩ ↦ ⟨hS, hℓ, hd, hdiff, hI _ y.isPlaceOver⟩
  filter_upwards [h_most] with y ⟨hyS, hyℓ, hyd, hy_diff, hyI⟩ x hx i
  obtain ⟨wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_place_of_decompGroup_le' y.isPlaceOver
    (y.isPlaceOver.decompGroup_le y.isFrob_inv hopen hyI ((show x.val = y.frob from hx) ▸ (galCompositumSubgroup F d).inv_mem x.prop))
  let s : Gal(New.Ω / cmCompositum F d) := (galCompositumEquiv F d).symm x
  have hy_chi : New.chiK d y.place.q.minFac = 1 := by
    rw [y.prime_q.minFac_eq]; exact carayol_chiK_eq_one_of_q_eq_prime y.prime_q hwE_q (hwE_below ▸ hyd)
  obtain ⟨htr, hdet⟩ := (hdata.good_away y.place (isSplit_of_not_mem_ell' hram hyℓ) hyS hyℓ
    (hasSiblingPlace_of_prime_q_unramified hdeg y.prime_q (not_mem_sq_of_not_dvd_different y.prime_q hy_diff))
    hy_chi wE hwE_below hwE_star hwE_q y.valuationSubring hwE).2 s
    (by change New.IsFrob _ _ (x.val)⁻¹; rw [hwE_q, show x.val = y.frob from hx]; exact y.isFrob_inv)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change ‖((hdata.ρ s).val.charpoly - (carayolHeckePolySystem a_T a_S y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
  rw [matrix_fin2_charpoly_eq, htr, hdet, carayolHeckePolySystem, carayolHeckePoly_map, carayolHeckePoly]
  simp [map_mul, map_natCast]; exact hη.le

/-- **Split-prime Stage 2 Gluing Theorem**: `CarayolSplitPrimeCMRealizationProp` implies
`CarayolSplitPrimeShimuraProp` via `New.GaloisRep.exists_attached_of_open_subgroups`. -/
theorem carayolSplitPrimeShimura_of_cmSplitPrimeRealization
    (h : CarayolSplitPrimeCMRealizationProp) : CarayolSplitPrimeShimuraProp := by
  intro ℓ _ _ F _ _ _ _ hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt
  let D_F : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 F)); let B₀ : ℕ := max ℓ (max D_F (S.sup New.FinPlace.q))
  obtain ⟨d₀, P₀, hd₀_prime, hd₀_mod8, hd₀_gt, hd₀_ell, hd₀P₀, hd₀_unram, hP₀_sib⟩ := exists_primeSevenModEight_chebotarev ℓ B₀ F hdeg
  have : Fact d₀.Prime := ⟨hd₀_prime⟩; have : New.PrimeSevenModEight d₀ := ⟨hd₀_mod8⟩; have : NumberField.IsCMField (cmCompositum F d₀) := cmCompositum_isCMField F d₀
  have hchi₀_ell : New.chiK d₀ ℓ = 1 := chiK_eq_one_of_two_or_dvd_add_one hd₀_ell
  obtain ⟨hdata₀⟩ := h ℓ F hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt d₀ hchi₀_ell
  have hP₀_not_S : P₀ ∉ S := fun hmem ↦ by
    have := Finset.le_sup (f := New.FinPlace.q) hmem; have := carayol_prime_le_q_of_mem hd₀P₀; have := le_trans (le_max_right D_F _) (le_max_right ℓ (max D_F (S.sup New.FinPlace.q))); omega
  have hP₀_not_ell : (ℓ : 𝓞 F) ∉ P₀.asIdeal := fun hmem ↦ by
    have := Nat.le_of_dvd (Fact.out : ℓ.Prime).pos ((P₀.natCast_mem_iff_dvd hd₀P₀).mp hmem); have := le_max_left ℓ (max D_F (S.sup New.FinPlace.q)); omega
  let A₀ : New.ClosurePlace := New.placeOver P₀; have hA₀ : New.IsPlaceOver A₀ P₀ := P₀.isPlaceOver_placeOver
  obtain ⟨s₀, hs₀_in, hs₀_neg⟩ := cmCompositum_inertia_moves_sqrtNegDOmega F hd₀P₀ hd₀_unram hA₀
  choose d hd_prime hd_mod8 _ hd_dvd using fun T : ℕ ↦ exists_primeSevenModEight_congr_neg_one 0 (Finset.range (T + 1) ∪ {ℓ, d₀})
  have (T : ℕ) : Fact (d T).Prime := ⟨hd_prime T⟩; have (T : ℕ) : New.PrimeSevenModEight (d T) := ⟨hd_mod8 T⟩; have (T : ℕ) : NumberField.IsCMField (cmCompositum F (d T)) := cmCompositum_isCMField F (d T)
  have hchi_T (T p : ℕ) [Fact p.Prime] (hp : p ∈ Finset.range (T + 1) ∪ {ℓ, d₀}) : New.chiK (d T) p = 1 :=
    chiK_eq_one_of_two_or_dvd_add_one <| if h2 : p = 2 then .inl h2 else .inr (hd_dvd T p hp Fact.out h2)
  let hdata (T : ℕ) := (h ℓ F hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt (d T) (hchi_T T ℓ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).some
  let N₀ := galCompositumSubgroup F d₀; have : N₀.Normal := (galCompositumSubgroup_isOpen_and_normal F d₀).2
  let ρ₀ : N₀ →* GL (Fin 2) (PadicAlgCl ℓ) := hdata₀.ρ.comp (galCompositumEquiv F d₀).symm.toMonoidHom; have hρ₀ := attached_galCompositum_of_carayolSplitPrimeData hdeg hram hdata₀
  let N (T : ℕ) := galCompositumSubgroup F (d T); have (T : ℕ) : (N T).Normal := (galCompositumSubgroup_isOpen_and_normal F (d T)).2
  let ρ (T : ℕ) : N T →* GL (Fin 2) (PadicAlgCl ℓ) := (hdata T).ρ.comp (galCompositumEquiv F (d T)).symm.toMonoidHom; have hρ (T : ℕ) := attached_galCompositum_of_carayolSplitPrimeData hdeg hram (hdata T)
  have h_kill : ∀ s ∈ (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)),
      ∀ (c : Gal(New.Ω/F)) (T : ℕ), ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1 := fun s hs c T ↦ by
    have hchi₀ := hchi_T T d₀ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀ hd₀P₀ (hA₀.smul c)
    have hs' := New.IsFrob.conj hs c
    exact ⟨hdec hs'.1, ((hdata T).good_away P₀ (isSplit_of_not_mem_ell' hram hP₀_not_ell) hP₀_not_S hP₀_not_ell hP₀_sib ((carayol_minFac_eq_of_mem hd₀_prime hd₀P₀).symm ▸ hchi₀) wE hwE_below hwE_star hwE_q (c • A₀) hwE).1 _ hs'⟩
  have h_frob : ∀ (y : New.FinPlace F) (A : New.ClosurePlace) (s : Gal(New.Ω/F)),
      y.q.Prime → New.IsPlaceOver A y → New.IsFrob A y.q s → ∃ T : ℕ, s ∈ N T := fun y A s hy_prime hyA hs_frob ↦ by
    have : Fact y.q.Prime := ⟨hy_prime⟩; exact ⟨y.q, (split_decompGroup_le_galCompositumSubgroup
      (hchi_T y.q y.q (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))) (Ideal.absNorm_mem _) hyA).1 hs_frob.1⟩
  obtain ⟨R, hR⟩ := New.GaloisRep.exists_attached_of_open_subgroups hρ₀ (fun T ↦ (galCompositumSubgroup_isOpen_and_normal F (d T)).1)
    hρ (fun H hIH g ↦ coset_meet_of_neg_sqrtNegDOmega F hd₀_prime.ne_zero ⟨s₀, hs₀_in, hs₀_neg⟩ H hIH g) h_kill h_frob
  have hR_top : New.GaloisRep.Attached (carayolHeckePolySystem a_T a_S) (R.comp (⊤ : Subgroup Gal(New.Ω/F)).subtype) (⊤ : Subgroup Gal(New.Ω/F)).subtype :=
    ⟨hR.continuous.comp continuous_subtypeVal, hR.isTraceNondeg.comp _ (by rw [Subgroup.range_subtype]; infer_instance),
     (Subgroup.isOpen_mono le_top (galCompositumSubgroup_isOpen_and_normal F d₀).1).isOpenMap_subtypeVal,
     fun η hη ↦ (hR.eventually_norm_coeff_le hη).mono fun y hy x hx i ↦ hy x.val hx i⟩
  refine ⟨R, hR.continuous, hR.isTraceNondeg, ?_, ?_⟩
  · intro v hv_split hv_S hv_ell hv_sib A hA
    obtain ⟨p, -, -, hpv, hp_prime, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow; have : Fact p.Prime := ⟨hp_prime⟩
    have hchi_p := hchi_T v.q p (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (carayol_prime_le_q_of_mem hpv))))
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi_p hpv hA
    obtain ⟨Q, hQ⟩ := exists_conj_on_inf_of_attached (hρ v.q) hR_top
    have hconj (g : N v.q) : R g.1 = Q⁻¹ * (ρ v.q) g * Q := Units.ext <| by
      have h1 : ((ρ v.q) g).val * Q.val = Q.val * (R g.1).val := hQ ⟨g.1, g.2, Subgroup.mem_top _⟩
      simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) h1).symm
    have hgood := (hdata v.q).good_away v hv_split hv_S hv_ell hv_sib ((carayol_minFac_eq_of_mem hp_prime hpv).symm ▸ hchi_p) wE hwE_below hwE_star hwE_q A hwE
    refine ⟨fun g hg ↦ by rw [hconj ⟨g, hdec hg.1⟩, show (ρ v.q) ⟨g, hdec hg.1⟩ = 1 from by simpa [ρ] using hgood.1 _ hg, mul_one, inv_mul_cancel], fun s hs_frob ↦ ?_⟩
    have hsN : s ∈ N v.q := inv_mem_iff.mp (hdec hs_frob.1); let sE := (galCompositumEquiv F (d v.q)).symm ⟨s, hsN⟩
    obtain ⟨htr, hdet⟩ := hgood.2 sE (by change New.IsFrob A wE.q s⁻¹; rwa [hwE_q])
    rw [show (R s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * ((hdata v.q).ρ sE).val * Q.val from by simpa [ρ, sE] using congrArg Units.val (hconj ⟨s, hsN⟩)]
    exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩
  · intro u hu_ell hu_sib hu_ind hu_split hu_S hu_wt A hA
    obtain ⟨hdec₀, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀_ell hu_ell hA
    obtain ⟨Q₀, hQ₀⟩ := exists_conj_on_inf_of_attached hρ₀ hR_top
    let φ₀ : Gal(New.Ω / cmCompositum F d₀) →* Gal(New.Ω / F) := N₀.subtype.comp (galCompositumEquiv F d₀).toMonoidHom
    have hdec₀' : ∀ g ∈ New.decompGroup Gal(New.Ω/F) A, ∃ g' : Gal(New.Ω / cmCompositum F d₀), φ₀ g' = g := fun g hg ↦ ⟨(galCompositumEquiv F d₀).symm ⟨g, hdec₀ hg⟩, by simp [φ₀]⟩
    have hconj₀ : ∀ g : Gal(New.Ω / cmCompositum F d₀), (hdata₀.ρ g).val * Q₀.val = Q₀.val * (R (φ₀ g)).val := fun g ↦ by
      have h1 : (ρ₀ (galCompositumEquiv F d₀ g)).val * Q₀.val = Q₀.val * (R (φ₀ g)).val := hQ₀ ⟨(galCompositumEquiv F d₀ g).1, (galCompositumEquiv F d₀ g).2, Subgroup.mem_top _⟩
      simpa [ρ₀] using h1
    obtain ⟨hgood, -, hkills⟩ := hdata₀.good_at_ell u hu_ell hu_sib hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hwE
    have hR_good := isGoodAt_of_conj_on_split_decomp φ₀ (fun _ _ ↦ rfl) hdec₀' hconj₀ hgood
    refine ⟨hR_good, ?_, fun s hs_frob ↦ ?_⟩
    · let wE₁ := New.inducedPrime (p := ℓ) (cmEmbAt F d₀ τ₀)
      have hwE₁_bel : wE₁.below F = u := by
        ext x; change algebraMap (𝓞 F) (𝓞 (cmCompositum F d₀)) x ∈ wE₁.asIdeal ↔ x ∈ u.asIdeal
        rw [← hu_ind, New.mem_placeOfEmb, New.mem_placeOfEmb]
        have h1 : cmEmbAt F d₀ τ₀ (algebraMap F (cmCompositum F d₀) (x : F)) = τ₀.embedding (x : F) := by
          simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal τ₀)] using
            (cmEmbAt_spec (F := F) d₀ τ₀).1 (x : F)
        change ‖New.ιℓ (cmEmbAt F d₀ τ₀ (algebraMap F (cmCompositum F d₀) (x : F)))‖ < 1 ↔ _; rw [h1]; rfl
      let A₁ := New.placeOver wE₁
      have hA₁_u : New.IsPlaceOver A₁ u := fun x ↦ by
        have h1 := wE₁.isPlaceOver_placeOver (RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d₀)) x)
        rw [← hwE₁_bel]; exact h1
      obtain ⟨-, wE₁', hwE₁', hwE₁'_bel, hwE₁'_st, hwE₁'_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀_ell hu_ell hA₁_u
      have hwE₁'_eq : wE₁' = wE₁ := hwE₁'.unique wE₁.isPlaceOver_placeOver
      have hjumps₁ := (hdata₀.good_at_ell u hu_ell hu_sib hu_ind hu_split hu_S hu_wt wE₁' hwE₁'_bel hwE₁'_st hwE₁'_q A₁ hwE₁').2.1 hwE₁'_eq.symm
      exact hasJumpsAtEmb_of_cmCompositum_conj hk hchi₀_ell φ₀ (fun _ _ ↦ rfl) hconj₀ hu_ind hA hR_good wE₁.isPlaceOver_placeOver hjumps₁
    · obtain ⟨s', hs'⟩ := hdec₀' s (inv_mem_iff.mp hs_frob.1)
      have hpoly := (New.GaloisRep.polyKillsAt_of_retract (RingEquiv.refl New.Ω) (fun _ _ ↦ rfl) Filter.univ_mem
        (fun g _ ↦ hconj₀ g) Q₀.inv_val (Set.mem_univ s') (by
          rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
          exact hkills s' (by change New.IsFrob A wE.q (φ₀ s')⁻¹; rw [hs', hwE_q]; exact hs_frob)))
      rw [hs'] at hpoly; simpa [carayolHeckePoly, map_mul, map_natCast] using hpoly
end SplitPrimeGluing
end Lib.HilbertGalois.Carayol
