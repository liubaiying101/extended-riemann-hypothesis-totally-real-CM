module

public import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.GaloisRep.Main.OddRank
import Lib.GaloisRep.Main.QuadraticStep
import Mathlib.Algebra.Order.Star.Real

/-!
# `OddRank` gluing across auxiliary CM fields `E_{d_T} = F(√-d_T)` → `CarayolShimuraProp`

Glues the 2-dimensional representations `{ρ_{E_{d_T}}}` over the family of CM composita
`E_{d_T} = F(√-d_T)` (with `d_T` prime `≡ 7 [MOD 8]` splitting `ℓ` and all primes `≤ T`, and
`d₀` unramified in `F` supplying the inertia generator via `cmCompositum_inertia_moves_sqrtNegDOmega`)
using `New.GaloisRep.exists_attached_of_open_subgroups` (`OddRank.lean:400`), completely avoiding
`HasPrimitiveRoot5040` and `WeilData`, and reducing `CarayolShimuraProp` (`G-#3a`) cleanly to
`CarayolCMRealizationProp`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- The index-2 open normal subgroup `Gal(New.Ω / E_d) ≤ Gal(New.Ω / F)` fixing `sqrtNegDOmega d`. -/
def galCompositumSubgroup (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) :
    Subgroup Gal(New.Ω/F) where
  carrier := {g | g (sqrtNegDOmega d) = sqrtNegDOmega d}
  one_mem' := rfl
  mul_mem' {g₁ g₂} h₁ h₂ := by change g₁ (g₂ (sqrtNegDOmega d)) = _; rw [h₂, h₁]
  inv_mem' {g} hg := by
    change g.symm (sqrtNegDOmega d) = sqrtNegDOmega d
    exact g.symm_apply_eq.mpr hg.symm

/-- Canonical identification of `Gal(New.Ω / cmCompositum F d)` with `galCompositumSubgroup F d`. -/
def galCompositumEquiv (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) :
    Gal(New.Ω / cmCompositum F d) ≃* galCompositumSubgroup F d where
  toFun g :=
    ⟨g.restrictScalars F, by
      change g (sqrtNegDGen F d : New.Ω) = sqrtNegDGen F d
      exact g.commutes (sqrtNegDGen F d)⟩
  invFun g :=
    { toRingEquiv := g.1.toRingEquiv
      commutes' := fun x ↦ by
        obtain ⟨x, hx⟩ := x
        change g.1 x = x
        have hle : cmCompositum F d ≤ IntermediateField.fixedField (Subgroup.zpowers g.1) := by
          rw [cmCompositum, IntermediateField.adjoin_le_iff]
          rintro _ rfl ⟨_, ⟨k, rfl⟩⟩
          change (g.1 ^ k) (sqrtNegDOmega d) = sqrtNegDOmega d
          have hpow : ∀ n : ℤ, (g.1 ^ n) (sqrtNegDOmega d) = sqrtNegDOmega d := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
                rw [_root_.zpow_add_one, AlgEquiv.mul_apply, g.2, ih]
            | pred n ih =>
                rw [_root_.zpow_sub_one, AlgEquiv.mul_apply,
                  (galCompositumSubgroup F d).inv_mem g.2, ih]
          exact hpow k
        exact hle hx ⟨g.1, Subgroup.mem_zpowers g.1⟩ }
  left_inv g := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- **Carayol CM realization contract**: for any indefinite Shimura-curve eigenform `f_D` over `F`
and any prime `d ≡ 7 [MOD 8]` splitting `ℓ`, the Carayol PEL Shimura curve `M_{D, E_d}` +
Kuga–Sato `A^ν` produces `CarayolCurveGalRepData` over `E_d = cmCompositum F d`. -/
def CarayolCMRealizationProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (D.ramFinPlaces = ∅ ∨
      ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k →
    ∀ (w : QuatWeight F),
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic),
    IsOpen (K : Set D.QuatAdelic) →
    K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w),
    f_D ∈ IndefQuatForms D τ₀ hsplit w K →
    f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z) →
    ∀ (d : ℕ) [New.PrimeSevenModEight d],
    New.chiK d ℓ = 1 →
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    Nonempty (CarayolCurveGalRepData ℓ F (cmCompositum F d) D τ₀ k w S a_T a_S)

section GluingLemmas

open scoped Pointwise

/-- `galCompositumSubgroup F d` is an open normal subgroup of `Gal(New.Ω / F)`. -/
theorem galCompositumSubgroup_isOpen_and_normal (F : Type) [Field F] [NumberField F]
    [Algebra F New.Ω] (d : ℕ) :
    (galCompositumSubgroup F d).IsOpen ∧ (galCompositumSubgroup F d).Normal := by
  refine ⟨New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) (sqrtNegDOmega d), ⟨fun g hg c ↦ ?_⟩⟩
  change c (g (c⁻¹ (sqrtNegDOmega d))) = sqrtNegDOmega d
  have hsq : (c⁻¹ (sqrtNegDOmega d)) ^ 2 = sqrtNegDOmega d ^ 2 := by
    rw [← map_pow, sqrtNegDOmega_sq, map_neg, map_natCast]
  have hfix : ∀ x : New.Ω, c (c⁻¹ x) = x := fun x ↦ by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
  · conv_lhs => rw [h, hg, ← h, hfix]
  · conv_lhs => rw [h, map_neg, hg, ← h, hfix]

/-- Every element of `Gal(New.Ω/F)` sends `sqrtNegDOmega d` to `± sqrtNegDOmega d`; hence any
subgroup `H` containing an element `s` with `s (sqrtNegDOmega d) = -sqrtNegDOmega d` meets every
coset of `galCompositumSubgroup F d` (supplying `h_gen` for `exists_attached_of_open_subgroups`). -/
theorem coset_meet_of_neg_sqrtNegDOmega (F : Type) [Field F] [Algebra F New.Ω]
    {d : ℕ} (hd : d ≠ 0) {I : Set Gal(New.Ω/F)}
    (hs : ∃ s ∈ I, s (sqrtNegDOmega d) = -sqrtNegDOmega d)
    (H : Subgroup Gal(New.Ω/F)) (hIH : I ⊆ (H : Set Gal(New.Ω/F))) (g : Gal(New.Ω/F)) :
    ∃ h ∈ H, g * h ∈ galCompositumSubgroup F d := by
  have _ := hd
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow, sqrtNegDOmega_sq, map_neg, map_natCast] :
      (g (sqrtNegDOmega d)) ^ 2 = sqrtNegDOmega d ^ 2) with hg | hg
  · exact ⟨1, H.one_mem, by change (g * 1) (sqrtNegDOmega d) = _; simpa using hg⟩
  · obtain ⟨s, hsI, hss⟩ := hs
    exact ⟨s, hIH hsI, by change g (s (sqrtNegDOmega d)) = _; rw [hss, map_neg, hg, neg_neg]⟩

private lemma prime_le_q_of_mem {F : Type} [Field F] [NumberField F] {v : New.FinPlace F}
    {p : ℕ} [Fact p.Prime] (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ≤ v.q := by
  rw [v.q_eq_pow_inertiaDeg hpv]
  exact Nat.le_self_pow (fun h0 ↦ v.one_lt_q.ne' (by rw [v.q_eq_pow_inertiaDeg hpv, h0, pow_zero])) p

private lemma isSplit_of_not_mem_ell {ℓ : ℕ} {F : Type} [Field F] [NumberField F] {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : D.IsSplitAtFinPlace v := by
  by_contra hnot; have hmem : v ∈ D.ramFinPlaces := hnot
  rcases hram with h0 | ⟨v₀, hv₀, h1⟩
  · simp [h0] at hmem
  · rw [h1, Set.mem_singleton_iff] at hmem; exact hv (hmem ▸ hv₀)

private lemma split_place_of_decompGroup_le {F : Type} [Field F] [NumberField F]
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
    let f_lift := (IsScalarTower.toAlgHom F (cmCompositum F d) New.Ω).comp
      ({ toRingEquiv := starRingAut, commutes' := cmCompositum_star_algebraMap F d } : cmCompositum F d ≃ₐ[F] cmCompositum F d).toAlgHom
    let c₀ : Gal(New.Ω/F) := Normal.algHomEquivAut F New.Ω New.Ω (f_lift.liftNormal New.Ω)
    have hc₀ (x : cmCompositum F d) : c₀ (algebraMap _ New.Ω x) = algebraMap _ New.Ω (star x) :=
      (DFunLike.congr_fun ((Normal.algHomEquivAut F New.Ω New.Ω).symm_apply_apply (f_lift.liftNormal New.Ω))
        (algebraMap _ New.Ω x)).trans (by simpa [f_lift] using AlgHom.liftNormal_commutes f_lift New.Ω x)
    have hstar_gen : star (sqrtNegDGen F d) = -sqrtNegDGen F d := by
      let φ : cmCompositum F d →+* ℂ := Classical.choice inferInstance
      have hre0 : (φ (sqrtNegDGen F d)).re = 0 := by
        have hsq : (φ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
        have him := congrArg Complex.im hsq; have hre := congrArg Complex.re hsq
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im, neg_zero] at him hre
        rcases mul_eq_zero.mp (by linarith : 2 * (φ (sqrtNegDGen F d)).re * (φ (sqrtNegDGen F d)).im = 0) with h1 | h2 <;>
          nlinarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)]
      exact φ.injective (by rw [New.map_star_complex, map_neg]; exact Complex.ext (by simp [hre0]) (by simp))
    have hc₀A : New.IsPlaceOver (c₀ • A) wE := fun x ↦ by
      have hc₀_inv : c₀⁻¹ • algebraMap (cmCompositum F d) New.Ω (x : cmCompositum F d) = algebraMap _ New.Ω (star (x : cmCompositum F d)) := by
        change c₀.symm _ = _; rw [AlgEquiv.symm_apply_eq]; simpa [star_star] using (hc₀ (star (x : cmCompositum F d))).symm
      have hsm := New.smul_apply_smul_lt_one_iff (A := A) c₀ (x := c₀⁻¹ • algebraMap (cmCompositum F d) New.Ω (x : cmCompositum F d))
      rw [smul_inv_smul, hc₀_inv] at hsm
      change (c₀ • A).valuation (algebraMap _ New.Ω (x : cmCompositum F d)) < 1 ↔ x ∈ wE.asIdeal
      rw [hsm, ← hstar]; simpa [New.valuationVia] using hwE (star x)
    obtain ⟨h, hh⟩ := hwE.exists_smul Gal(New.Ω / cmCompositum F d) hc₀A
    have hfix := hdec (by rw [MulAction.mem_stabilizer_iff, mul_smul]; change h⁻¹ • (c₀ • A) = A; rw [← hh, inv_smul_smul] :
      (galCompositumEquiv F d h⁻¹).1 * c₀ ∈ New.decompGroup Gal(New.Ω/F) A)
    change (galCompositumEquiv F d h⁻¹).1 (c₀ (sqrtNegDOmega d)) = sqrtNegDOmega d at hfix
    rw [show c₀ (sqrtNegDOmega d) = -sqrtNegDOmega d from by simpa [hstar_gen] using hc₀ (sqrtNegDGen F d),
      map_neg, (galCompositumEquiv F d h⁻¹).2] at hfix
    exact absurd (by linear_combination -hfix / 2 : sqrtNegDOmega d = 0)
      fun h0 ↦ hd <| by simpa [h0] using (sqrtNegDOmega_sq d).symm
  · have h_field : (New.fixedFieldOf (New.decompGroup Gal(New.Ω / cmCompositum F d) A)).toSubfield =
        (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) A)).toSubfield := by
      ext x; exact ⟨fun hx ⟨g, hg⟩ ↦ hx ⟨(galCompositumEquiv F d).symm ⟨g, hdec hg⟩, (New.mem_decompGroup_iff).mpr ((New.mem_decompGroup_iff).mp hg)⟩,
        fun hx ⟨g, hg⟩ ↦ hx ⟨(galCompositumEquiv F d g).1, (New.mem_decompGroup_iff).mpr ((New.mem_decompGroup_iff).mp hg)⟩⟩
    rw [← hwE.residueCard_fixedFieldOf_decompGroup Gal(New.Ω / cmCompositum F d),
      ← hA.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)]
    exact congrArg (fun S : Subfield New.Ω ↦ New.residueCard S A) h_field

/-- If `New.chiK d p = 1` for a prime `d ≡ 7 [MOD 8]` and rational prime `p` below `v : FinPlace F`,
then for any `A : ClosurePlace` over `v`, the entire decomposition group `decompGroup Gal(Ω/F) A`
lies inside `galCompositumSubgroup F d`, and the place `wE` of `cmCompositum F d` below `A`
satisfies `wE.below F = v`, `star wE ≠ wE`, and `wE.q = v.q`. -/
theorem split_decompGroup_le_galCompositumSubgroup {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {d p : ℕ} [New.PrimeSevenModEight d] [Fact p.Prime] (hchi : New.chiK d p = 1)
    {v : New.FinPlace F} (hpv : (p : 𝓞 F) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    New.decompGroup Gal(New.Ω/F) A ≤ galCompositumSubgroup F d ∧
    ∃ wE : New.FinPlace (cmCompositum F d),
      New.IsPlaceOver A wE ∧ wE.below F = v ∧ star wE ≠ wE ∧ wE.q = v.q := by
  have hdec : New.decompGroup Gal(New.Ω/F) A ≤ galCompositumSubgroup F d := by
    intro g hg; change g (sqrtNegDOmega d) = sqrtNegDOmega d
    by_cases hp2 : p = 2
    · subst hp2
      rcases New.GaloisRep.apply_sqrt_eq_or_eq_neg g (c := sqrtNegDOmega d) (x := -(d : F)) (by simp [sqrtNegDOmega_sq]) with heq | hneg
      · exact heq
      · exfalso
        let a : New.Ω := (1 + sqrtNegDOmega d) / 2; let a' : New.Ω := (1 - sqrtNegDOmega d) / 2
        have ha_act : g • a = a' := by change g ((1 + sqrtNegDOmega d) / 2) = (1 - sqrtNegDOmega d) / 2; simp only [map_div₀, map_add, map_one, map_ofNat, hneg, sub_eq_add_neg]
        have hval : A.valuation a' = A.valuation a := by rw [← ha_act]; exact New.decompGroup.val_smul hg a
        have hd8 : d % 8 = 7 := New.PrimeSevenModEight.mod_eight
        have hprod : a * a' = (2 : New.Ω) * (((d + 1) / 8 : ℕ) : New.Ω) := by
          have hdiv : ((2 * ((d + 1) / 8) : ℕ) : New.Ω) * 4 = (1 + d : New.Ω) := by norm_cast; omega
          calc a * a' = (1 - sqrtNegDOmega d ^ 2) / 4 := by ring
            _ = (1 + (d : New.Ω)) / 4 := by rw [sqrtNegDOmega_sq]; ring
            _ = (2 : New.Ω) * (((d + 1) / 8 : ℕ) : New.Ω) := by rw [← hdiv]; push_cast; ring
        have hsq_lt : A.valuation a ^ 2 < 1 := calc
          A.valuation a ^ 2 = A.valuation (a * a') := by rw [sq, map_mul, hval]
          _ = A.valuation 2 * A.valuation (((d + 1) / 8 : ℕ) : New.Ω) := by rw [hprod, map_mul]
          _ ≤ A.valuation 2 * 1 := mul_le_mul_of_nonneg_left ((A.valuation_le_one_iff _).mpr (natCast_mem _ _)) zero_le
          _ < 1 := by simpa using hA.valuation_natCast_lt_one_iff.mpr hpv
        have h1 : A.valuation (a + a') < 1 := (A.valuation.map_add_le le_rfl hval.le).trans_lt
          (not_le.mp fun hle ↦ not_le.mpr hsq_lt (by simpa [sq] using mul_le_mul' hle hle))
        rw [show a + a' = 1 by simp only [a, a']; ring, map_one] at h1; exact lt_irrefl _ h1
    · have h4 : ((4 : ℕ) : 𝓞 F) ∉ v.asIdeal ^ 1 := fun h ↦ hp2 <|
        (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
          ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 2) (by simpa using (v.natCast_mem_iff_dvd hpv).mp (pow_one v.asIdeal ▸ h)))
      have hd_mod : d % 8 = 7 := New.PrimeSevenModEight.mod_eight
      have hd2 : d ≠ 2 := by omega
      have hd_half : d / 2 = 2 * (d / 4) + 1 := by omega
      have hleg : legendreSym p (-(d : ℤ)) = 1 := by
        have hchi' : legendreSym d p = 1 := by rw [← New.chiK_eq_legendreSym, hchi]
        rw [show -(d : ℤ) = (-1) * (d : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hp2,
          ZMod.χ₄_eq_neg_one_pow ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp2)]
        rw [legendreSym.quadratic_reciprocity' hp2 hd2, hd_half, mul_add, mul_one,
          show p / 2 * (2 * (d / 4)) = 2 * (p / 2 * (d / 4)) by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul] at hchi'
        exact hchi'
      have hnd_zmod : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
        have hdp0 : (d : ZMod p) = 0 := neg_eq_zero.mp (by simpa using h0)
        rw [ZMod.natCast_eq_zero_iff] at hdp0
        exact (fun hpd ↦ by rcases New.chiK_cases d p with ⟨_, h0⟩ | ⟨hne, _⟩ <;> [exact one_ne_zero (hchi ▸ h0); exact hne hpd])
          ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : d.Prime)).mp hdp0)
      obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hnd_zmod).mp hleg
      have hr0 : r ≠ 0 := fun h0 ↦ hnd_zmod (by simpa [h0] using hr)
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ 1 + (d : ℤ) * ((r⁻¹ : ZMod p).val : ℤ) ^ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp only [ZMod.natCast_zmod_val]
        calc (1 : ZMod p) + (d : ZMod p) * (r⁻¹) ^ 2 = 1 - (-(d : ZMod p)) * (r⁻¹) ^ 2 := by ring
          _ = 1 - (r * r⁻¹) * (r * r⁻¹) := by rw [show -(d : ZMod p) = r * r by simpa using hr]; ring
          _ = 0 := by rw [mul_inv_cancel₀ hr0]; ring
      have hm' : (1 : 𝓞 F) + (d : 𝓞 F) * (((r⁻¹ : ZMod p).val : 𝓞 F)) ^ 2 = (p : 𝓞 F) * (m : 𝓞 F) := by exact_mod_cast hm
      exact New.GaloisRep.apply_sqrt_eq_self_of_mem_pow hA h4 hg (x := -(d : 𝓞 F)) (u := ((r⁻¹ : ZMod p).val : 𝓞 F))
        (by simp [sqrtNegDOmega_sq]) (by rw [pow_one, show (1 - (-(d : 𝓞 F)) * (((r⁻¹ : ZMod p).val : 𝓞 F)) ^ 2 : 𝓞 F) =
          (p : 𝓞 F) * (m : 𝓞 F) by linear_combination hm']; exact v.asIdeal.mul_mem_right _ hpv)
  exact ⟨hdec, split_place_of_decompGroup_le hA hdec⟩

/-- Any `CarayolCurveGalRepData` over `cmCompositum F d` yields a representation of
`galCompositumSubgroup F d` attached to `carayolHeckePolySystem a_T a_S` along the subgroup
inclusion. -/
theorem attached_galCompositum_of_carayolData {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (hram : D.ramFinPlaces = ∅ ∨
      ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {d : ℕ} [New.PrimeSevenModEight d] [NumberField.IsCMField (cmCompositum F d)]
    (hdata : CarayolCurveGalRepData ℓ F (cmCompositum F d) D τ₀ k w S a_T a_S) :
    New.GaloisRep.Attached (carayolHeckePolySystem a_T a_S)
      (hdata.ρ.comp (galCompositumEquiv F d).symm.toMonoidHom)
      (galCompositumSubgroup F d).subtype := by
  obtain ⟨hopen, _⟩ := galCompositumSubgroup_isOpen_and_normal F d
  have : IsClosed (galCompositumSubgroup F d : Set Gal(New.Ω/F)) := (galCompositumSubgroup F d).isClosed_of_isOpen hopen
  refine ⟨hdata.continuous.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl),
    hdata.isTraceNondeg.comp _ (by rw [MonoidHom.range_eq_top.mpr (galCompositumEquiv F d).symm.surjective]; infer_instance),
    hopen.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
  have h_most : ∀ᶠ y : New.FrobeniusDatum F in New.mostFrobenii F, y.place ∉ S ∧ (ℓ : 𝓞 F) ∉ y.place.asIdeal ∧
      New.inertiaGroup Gal(New.Ω/F) y.valuationSubring ≤ galCompositumSubgroup F d :=
    New.eventually_mostFrobenii (S.finite_toSet.eventually_cofinite_notMem.and
        ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and (New.finite_ramified hopen)))
      fun y ⟨hS, hℓ, hI⟩ ↦ ⟨hS, hℓ, hI _ y.isPlaceOver⟩
  filter_upwards [h_most] with y ⟨hyS, hyℓ, hyI⟩ x hx i
  have hx' : x.val = y.frob := hx
  obtain ⟨wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_place_of_decompGroup_le y.isPlaceOver
    (y.isPlaceOver.decompGroup_le y.isFrob_inv hopen hyI (hx' ▸ (galCompositumSubgroup F d).inv_mem x.prop))
  let s : Gal(New.Ω / cmCompositum F d) := (galCompositumEquiv F d).symm x
  obtain ⟨htr, hdet⟩ := (hdata.good_away y.place (isSplit_of_not_mem_ell hram hyℓ) hyS hyℓ wE hwE_below hwE_star hwE_q
    y.valuationSubring hwE).2 s (by change New.IsFrob _ _ (x.val)⁻¹; rw [hwE_q, hx']; exact y.isFrob_inv)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change ‖((hdata.ρ s).val.charpoly - (carayolHeckePolySystem a_T a_S y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
  rw [matrix_fin2_charpoly_eq, htr, hdet, carayolHeckePolySystem, carayolHeckePoly_map, carayolHeckePoly]
  simp [map_mul, map_natCast]; exact hη.le

/-- **Main Stage 2 Gluing Theorem**: `CarayolCMRealizationProp` implies `CarayolShimuraProp`
(`G-#3a`) via `New.GaloisRep.exists_attached_of_open_subgroups` (`OddRank.lean:400`). -/
theorem carayolShimura_of_cmRealization (h : CarayolCMRealizationProp) : CarayolShimuraProp := by
  intro ℓ _ _ F _ _ _ _ hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S
  let D_F : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 F)); let B₀ : ℕ := max ℓ (max D_F (S.sup New.FinPlace.q))
  obtain ⟨d₀, hd₀_prime, hd₀_mod8, hd₀_gt, hd₀_dvd⟩ := exists_primeSevenModEight_congr_neg_one B₀ {ℓ}
  have : Fact d₀.Prime := ⟨hd₀_prime⟩; have : New.PrimeSevenModEight d₀ := ⟨hd₀_mod8⟩; have : NumberField.IsCMField (cmCompositum F d₀) := cmCompositum_isCMField F d₀
  have hchi₀_ell : New.chiK d₀ ℓ = 1 := chiK_eq_one_of_two_or_dvd_add_one <|
    if h2 : ℓ = 2 then .inl h2 else .inr (hd₀_dvd ℓ (Finset.mem_singleton_self ℓ) Fact.out h2)
  obtain ⟨hdata₀⟩ := h ℓ F hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S d₀ hchi₀_ell
  obtain ⟨P₀, hd₀P₀⟩ := New.FinPlace.exists_natCast_mem F d₀
  have hd₀_unram : (d₀ : 𝓞 F) ∉ P₀.asIdeal ^ 2 := fun hsq ↦ by
    have hdvd_diff : P₀.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
      simpa using pow_sub_one_dvd_differentIdeal ℤ P₀.asIdeal 2 (by simp [hd₀_prime.ne_zero]) (by simp [Ideal.map_span, hsq] : P₀.asIdeal ^ 2 ∣ (Ideal.span {(d₀ : ℤ)}).map (algebraMap ℤ (𝓞 F)))
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [D_F, Ideal.absNorm_eq_zero_iff] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
      ((P₀.natCast_mem_iff_dvd hd₀P₀).mp (Ideal.le_of_dvd hdvd_diff (Ideal.absNorm_mem _)))
    have := le_trans (le_max_left _ _) (le_max_right ℓ (max D_F (S.sup New.FinPlace.q))); omega
  have hP₀_not_S : P₀ ∉ S := fun hmem ↦ by have := Finset.le_sup (f := New.FinPlace.q) hmem; have := prime_le_q_of_mem hd₀P₀; have := le_trans (le_max_right D_F _) (le_max_right ℓ (max D_F (S.sup New.FinPlace.q))); omega
  have hP₀_not_ell : (ℓ : 𝓞 F) ∉ P₀.asIdeal := fun hmem ↦ by have := Nat.le_of_dvd (Fact.out : ℓ.Prime).pos ((P₀.natCast_mem_iff_dvd hd₀P₀).mp hmem); have := le_max_left ℓ (max D_F (S.sup New.FinPlace.q)); omega
  let A₀ : New.ClosurePlace := New.placeOver P₀; have hA₀ : New.IsPlaceOver A₀ P₀ := P₀.isPlaceOver_placeOver
  obtain ⟨s₀, hs₀_in, hs₀_neg⟩ := cmCompositum_inertia_moves_sqrtNegDOmega F hd₀P₀ hd₀_unram hA₀
  choose d hd_prime hd_mod8 _ hd_dvd using fun T : ℕ ↦ exists_primeSevenModEight_congr_neg_one 0 (Finset.range (T + 1) ∪ {ℓ, d₀})
  have (T : ℕ) : Fact (d T).Prime := ⟨hd_prime T⟩; have (T : ℕ) : New.PrimeSevenModEight (d T) := ⟨hd_mod8 T⟩; have (T : ℕ) : NumberField.IsCMField (cmCompositum F (d T)) := cmCompositum_isCMField F (d T)
  have hchi_T (T p : ℕ) [Fact p.Prime] (hp : p ∈ Finset.range (T + 1) ∪ {ℓ, d₀}) : New.chiK (d T) p = 1 :=
    chiK_eq_one_of_two_or_dvd_add_one <| if h2 : p = 2 then .inl h2 else .inr (hd_dvd T p hp Fact.out h2)
  let hdata (T : ℕ) := (h ℓ F hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S (d T) (hchi_T T ℓ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).some
  let N₀ := galCompositumSubgroup F d₀; have : N₀.Normal := (galCompositumSubgroup_isOpen_and_normal F d₀).2
  let ρ₀ : N₀ →* GL (Fin 2) (PadicAlgCl ℓ) := hdata₀.ρ.comp (galCompositumEquiv F d₀).symm.toMonoidHom; have hρ₀ := attached_galCompositum_of_carayolData hram hdata₀
  let N (T : ℕ) := galCompositumSubgroup F (d T); have (T : ℕ) : (N T).Normal := (galCompositumSubgroup_isOpen_and_normal F (d T)).2
  let ρ (T : ℕ) : N T →* GL (Fin 2) (PadicAlgCl ℓ) := (hdata T).ρ.comp (galCompositumEquiv F (d T)).symm.toMonoidHom; have hρ (T : ℕ) := attached_galCompositum_of_carayolData hram (hdata T)
  have h_kill : ∀ s ∈ (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)),
      ∀ (c : Gal(New.Ω/F)) (T : ℕ), ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1 := fun s hs c T ↦ by
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup
      (hchi_T T d₀ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hd₀P₀ (hA₀.smul c)
    have hs' := New.IsFrob.conj hs c
    exact ⟨hdec hs'.1, ((hdata T).good_away P₀ (isSplit_of_not_mem_ell hram hP₀_not_ell)
      hP₀_not_S hP₀_not_ell wE hwE_below hwE_star hwE_q (c • A₀) hwE).1 _ hs'⟩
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
  · intro v hv_split hv_S hv_ell A hA
    obtain ⟨p, -, -, hpv, hp_prime, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow; have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup
      (hchi_T v.q p (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (prime_le_q_of_mem hpv))))) hpv hA
    obtain ⟨Q, hQ⟩ := exists_conj_on_inf_of_attached (hρ v.q) hR_top
    have hconj (g : N v.q) : R g.1 = Q⁻¹ * (ρ v.q) g * Q := Units.ext <| by
      have h1 : ((ρ v.q) g).val * Q.val = Q.val * (R g.1).val := hQ ⟨g.1, g.2, Subgroup.mem_top _⟩
      calc (R g.1).val = Q.val⁻¹ * (Q.val * (R g.1).val) := by simp
        _ = (Q⁻¹ * (ρ v.q) g * Q).val := by rw [← h1]; simp [Matrix.mul_assoc]
    have hgood := (hdata v.q).good_away v hv_split hv_S hv_ell wE hwE_below hwE_star hwE_q A hwE
    refine ⟨fun g hg ↦ by rw [hconj ⟨g, hdec hg.1⟩, show (ρ v.q) ⟨g, hdec hg.1⟩ = 1 from by simpa [ρ] using hgood.1 _ hg, mul_one, inv_mul_cancel], fun s hs_frob ↦ ?_⟩
    have hsN : s ∈ N v.q := inv_mem_iff.mp (hdec hs_frob.1); let sE := (galCompositumEquiv F (d v.q)).symm ⟨s, hsN⟩
    obtain ⟨htr, hdet⟩ := hgood.2 sE (by change New.IsFrob A wE.q s⁻¹; rwa [hwE_q])
    rw [show (R s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * ((hdata v.q).ρ sE).val * Q.val from by simpa [ρ, sE] using congrArg Units.val (hconj ⟨s, hsN⟩)]
    exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩
  · intro u hu_ell hu_ind hu_split hu_S hu_wt A hA
    obtain ⟨hdec₀, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀_ell hu_ell hA
    obtain ⟨Q₀, hQ₀⟩ := exists_conj_on_inf_of_attached hρ₀ hR_top
    let φ₀ : Gal(New.Ω / cmCompositum F d₀) →* Gal(New.Ω / F) := N₀.subtype.comp (galCompositumEquiv F d₀).toMonoidHom
    have hdec₀' : ∀ g ∈ New.decompGroup Gal(New.Ω/F) A, ∃ g' : Gal(New.Ω / cmCompositum F d₀), φ₀ g' = g := fun g hg ↦ ⟨(galCompositumEquiv F d₀).symm ⟨g, hdec₀ hg⟩, by simp [φ₀]⟩
    have hconj₀ : ∀ g : Gal(New.Ω / cmCompositum F d₀), (hdata₀.ρ g).val * Q₀.val = Q₀.val * (R (φ₀ g)).val := fun g ↦ by
      have h1 : (ρ₀ (galCompositumEquiv F d₀ g)).val * Q₀.val = Q₀.val * (R (φ₀ g)).val :=
        hQ₀ ⟨(galCompositumEquiv F d₀ g).1, (galCompositumEquiv F d₀ g).2, Subgroup.mem_top _⟩
      simpa [ρ₀] using h1
    obtain ⟨hgood, hjumps, hkills⟩ := hdata₀.good_at_ell u hu_ell hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hwE
    refine ⟨isGoodAt_of_conj_on_split_decomp φ₀ (fun _ _ ↦ rfl) hdec₀' hconj₀ hgood, ?_, fun s hs_frob ↦ ?_⟩
    · obtain ⟨σ, hσ_frob⟩ := hA.exists_isFrob Gal(New.Ω/F); obtain ⟨σ', hσ'⟩ := hdec₀' σ⁻¹ (inv_mem hσ_frob.1)
      exact (jumps_and_polyKills_of_conj_on_split φ₀ (fun _ _ ↦ rfl) hconj₀ hjumps (hkills σ' (by change New.IsFrob A wE.q (φ₀ σ')⁻¹; rw [hσ', inv_inv, hwE_q]; exact hσ_frob))).1
    · obtain ⟨s', hs'⟩ := hdec₀' s (inv_mem_iff.mp hs_frob.1)
      have hpoly := (jumps_and_polyKills_of_conj_on_split φ₀ (fun _ _ ↦ rfl) hconj₀ hjumps (hkills s' (by change New.IsFrob A wE.q (φ₀ s')⁻¹; rw [hs', hwE_q]; exact hs_frob))).2
      rw [hs'] at hpoly; simpa [carayolHeckePoly, map_mul, map_natCast] using hpoly

end GluingLemmas

end Lib.HilbertGalois.Carayol