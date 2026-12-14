module

public import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.GaloisRep.Main.QuadraticStep
import Mathlib.Algebra.Order.Star.Real

/-!
# Galois subgroup and decomposition-group helpers for CM composita `E_d = F(√-d)`

Provides `galCompositumSubgroup`, `galCompositumEquiv`, `galCompositumSubgroup_isOpen_and_normal`,
`coset_meet_of_neg_sqrtNegDOmega`, `split_place_of_decompGroup_le`, and
`split_decompGroup_le_galCompositumSubgroup`, used by `CarayolSplitPrimeGlue` and
`CarayolGeomCoverConj`.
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

/-- If `decompGroup Gal(New.Ω/F) A ≤ galCompositumSubgroup F d`, then `v` splits in
`cmCompositum F d` with a place `wE` below `A` satisfying `star wE ≠ wE` and `wE.q = v.q`. -/
theorem split_place_of_decompGroup_le {F : Type} [Field F] [NumberField F]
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

end GluingLemmas

end Lib.HilbertGalois.Carayol