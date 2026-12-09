module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugNullQSeries
import Mathlib.Tactic.Lemma

/-!
# True-Lattice `FormalRingQ0Lat` Cusp Chart and Adic Lift at `C0 : RMAugNullClosure`

1. `rmAugNullChartToFormalRingQ0Lat` and `rmAugNullChartToFormalRingQ0Lat_const_surj`.
2. `rmAugNullStalkToFormalRingQ0Lat`, `isLocalHom_rmAugNullStalkToFormalRingQ0Lat`, and the
   continuous adic lift `rmAugNullAdicLiftToFormalRingQ0Lat`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TrueAugNullChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cusp chart homomorphism landing in `FormalRingQ0Lat (rmThetaDualLat ...) ... O`
for `C0 : RMAugNullClosure`. -/
def rmAugNullChartToFormalRingQ0Lat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ)
    (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O :=
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hch := Classical.choose_spec
    ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let π₀ := Classical.choose hch
  let hπ₀ := Classical.choose_spec hch
  have hζ_M : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1 := Units.ext <| hιO <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ, Units.val_one, map_one]
    dsimp [zetaLevelComplex]
    have hcard : (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := RMLevelIndex P e (r * r * n))).ne'
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hcard, Complex.exp_two_pi_mul_I]
  let Φbase := (rmAugToCongDualQ0 P he hn hr O).comp (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0)
  Φbase.codRestrict _ fun b ↦ by
    obtain ⟨Q, rfl⟩ := hπ₀.1 b
    change rmAugToCongDualQ0 P he hn hr O (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (π₀ Q)) ∈ _
    induction Q using MvPolynomial.induction_on with
    | C a =>
      have hC : rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (π₀ (MvPolynomial.C a)) =
          ⟨FormalQSeries.constHom a, constHom_mem_formalRingQ0 _ _ _ a⟩ :=
        Subtype.ext (by
          change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.C a)) = _
          rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C])
      rw [hC]
      intro ν hν
      classical
      have hzero : ν.1 ≠ 0 := fun hz ↦ by
        rw [hz] at hν
        exact hν (rmThetaDualLat P e n r).zero_mem
      by_cases h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
      · change (if h : _ then (FormalQSeries.constHom a).coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0
        rw [dite_eq_left_of_eq_true (eq_true h)]
        change (if (⟨ν.1, h, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) =
            PosSupport.zero _ then a else 0) = 0
        exact ite_eq_right_iff.mpr fun h0 ↦ absurd (congrArg Subtype.val h0) hzero
      · change (if h : _ then (FormalQSeries.constHom a).coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0
        exact dite_eq_right_iff.mpr fun hm ↦ absurd hm h
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact Subring.add_mem _ hp hq
    | mul_X p j hp =>
      have hX : rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (π₀ (MvPolynomial.X j)) =
          ⟨rmAugNullRatioQSeries P he hn hr j ζ,
            rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζ_M⟩ :=
        Subtype.ext (by
          change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.X j)) = _
          rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_X])
      rw [map_mul, map_mul, map_mul, hX]
      exact Subring.mul_mem _ hp (rmAugNullRatioQSeries_mem_trueDualLat P he hn hr j hζ_M)

private lemma rmAugNullChartToFormalRingQ0Lat_constCoeff {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO)
    (b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))) :
    FormalQSeries.constCoeffHom
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b).1.1 =
      FormalQSeries.constCoeffHom (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 b).1 := by
  change (rmAugToCongDualQ0 P he hn hr O
    (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 b)).1.coeff (PosSupport.zero _) = _
  dsimp [rmAugToCongDualQ0]
  exact formalRingQ0OfLe_constCoeff _ _ _ _

theorem rmAugNullChartToFormalRingQ0Lat_const_surj {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Surjective (FormalQSeries.constCoeffHom.comp
      ((FormalRingQ0 _ _ _ O).subtype.comp
        ((FormalRingQ0Lat _ _ _ _ _ _ O).subtype.comp
          (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0)))) := fun o ↦ by
  obtain ⟨b, hb⟩ := rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0 o
  refine ⟨b, ?_⟩
  change FormalQSeries.constCoeffHom
    (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b).1.1 = o
  rw [rmAugNullChartToFormalRingQ0Lat_constCoeff]
  exact hb

/-- Localized cusp stalk homomorphism `𝒪_{V₀, c₀} →+* FormalRingQ0Lat (rmThetaDualLat ...) ... O`
at the infinity cusp `c₀` of `C0 : RMAugNullClosure`. -/
def rmAugNullStalkToFormalRingQ0Lat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    let : Finite (RMLevelIndex P e (r * r * n)) :=
      finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
      Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
        (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
    have : c₀.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
    Localization.AtPrime c₀ →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O := by
  intro _ c₀ _
  let L_ring := FormalRingQ0Lat (rmThetaDualLat P e n r)
    (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne' (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
    (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O
  let Φbase := (rmAugToCongDualQ0 P he hn hr O).comp (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0)
  refine Φbase.codRestrict L_ring fun x ↦ ?_
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective c₀.primeCompl x
  let a_lat : L_ring := rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a
  let s_lat : L_ring := rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1
  have hs_unit : IsUnit s_lat := (isUnit_iff_constCoeff_formalRingQ0Lat s_lat).mpr (by
    have hs : s.1 ∉ c₀ := s.2
    rw [Ideal.mem_comap, RingHom.comp_apply, RingHom.comp_apply, Subring.coe_subtype,
      IsLocalRing.notMem_maximalIdeal] at hs
    change IsUnit (FormalQSeries.constCoeffHom s_lat.1.1)
    rw [show s_lat = rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1 from rfl,
      rmAugNullChartToFormalRingQ0Lat_constCoeff]
    exact hs)
  let s_inv : L_ring := ↑(hs_unit.unit⁻¹)
  have hxs_lat :
      Φbase (algebraMap _ (Localization.AtPrime c₀) s.1) = s_lat.1 := by
    change rmAugToCongDualQ0 P he hn hr O
      (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ s.1)) = _
    have hs_eq : rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ s.1) =
        rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 s.1 := Subtype.ext (by
      change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ s.1) = _
      exact localizedQSeriesHom_algebraMap _ c₀ _ s.1)
    rw [hs_eq]; rfl
  have hxa_lat :
      Φbase (algebraMap _ (Localization.AtPrime c₀) a) = a_lat.1 := by
    change rmAugToCongDualQ0 P he hn hr O
      (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ a)) = _
    have ha_eq : rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ a) =
        rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 a := Subtype.ext (by
      change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ a) = _
      exact localizedQSeriesHom_algebraMap _ c₀ _ a)
    rw [ha_eq]; rfl
  have hcancel : s_lat.1 * s_inv.1 = 1 := congrArg Subtype.val hs_unit.mul_val_inv
  have hmk : Φbase x * s_lat.1 = a_lat.1 := by
    have hsp : IsLocalization.mk' (Localization.AtPrime c₀) a s *
        algebraMap _ (Localization.AtPrime c₀) s.1 =
        algebraMap _ (Localization.AtPrime c₀) a :=
      IsLocalization.mk'_spec (S := Localization.AtPrime c₀) a s
    have hx' : IsLocalization.mk' (Localization.AtPrime c₀) a s = x := hx
    rw [hx'] at hsp
    have hfm := congrArg Φbase hsp
    rwa [map_mul, hxs_lat, hxa_lat] at hfm
  rw [show Φbase x = (a_lat * s_inv).1 from calc
    Φbase x = Φbase x * (s_lat.1 * s_inv.1) := by rw [hcancel, mul_one]
      _ = (Φbase x * s_lat.1) * s_inv.1 := by ring
      _ = a_lat.1 * s_inv.1 := by rw [hmk]
      _ = (a_lat * s_inv).1 := rfl]
  exact (a_lat * s_inv).2

instance isLocalHom_rmAugNullStalkToFormalRingQ0Lat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    let := isLocalRing_formalRingQ0Lat (F := F) (L := rmThetaDualLat P e n r)
      (M_hi := rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (hL_hi := rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (U := rmAugCuspUnitSubgroup P e n r) (hU := rmAugCuspUnitSubgroup_le_totPos P e n r)
      (hUL := rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) (R := O)
    IsLocalHom (rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0) := by
  intro _
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
  have : c₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
  constructor
  intro x hx
  have hx_c : IsUnit
      (((rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0) x).1.1.coeff (PosSupport.zero _)) :=
    (isUnit_iff_constCoeff_formalRingQ0Lat _).mp hx
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective c₀.primeCompl x
  have hmk' : IsLocalization.mk' (Localization.AtPrime c₀) a s = x := hmk
  have hsp : x * algebraMap _ (Localization.AtPrime c₀) s.1 =
      algebraMap _ (Localization.AtPrime c₀) a := by
    have hs0 := IsLocalization.mk'_spec (S := Localization.AtPrime c₀) a s
    rwa [hmk'] at hs0
  have hs : s.1 ∉ c₀ := s.2
  have ha : a ∉ c₀ := by
    intro hac
    let φs := rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
    have heq : φs x * φs (algebraMap _ _ s.1) = φs (algebraMap _ _ a) := by
      rw [← map_mul, hsp]
    have hs_eq : φs (algebraMap _ _ s.1) = rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1 :=
      Subtype.ext <| Subtype.ext <| by
        change (rmAugToCongDualQ0 P he hn hr O (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0
          (algebraMap _ _ s.1))).1 = _
        rw [show rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ s.1) =
            rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 s.1 from Subtype.ext (by
          change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ s.1) = _
          exact localizedQSeriesHom_algebraMap _ c₀ _ s.1)]; rfl
    have ha_eq : φs (algebraMap _ _ a) = rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a :=
      Subtype.ext <| Subtype.ext <| by
        change (rmAugToCongDualQ0 P he hn hr O (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0
          (algebraMap _ _ a))).1 = _
        rw [show rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ a) =
            rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 a from Subtype.ext (by
          change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ a) = _
          exact localizedQSeriesHom_algebraMap _ c₀ _ a)]; rfl
    rw [hs_eq, ha_eq] at heq
    let M_hi := rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne'
    let L_ring := FormalRingQ0Lat (F := F) (rmThetaDualLat P e n r) M_hi
      (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
      (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O
    let cHom : L_ring →+* O := (FormalQSeries.constCoeffHom (F := F) (M := M_hi) (R := O)).comp
      ((FormalRingQ0 M_hi (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) O).subtype.comp L_ring.subtype)
    have hce : cHom (φs x) * cHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1) =
        cHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a) := by
      rw [← map_mul, heq]
    have ha_m : cHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 a) ∈ maximalIdeal O := by
      dsimp [cHom]; rw [rmAugNullChartToFormalRingQ0Lat_constCoeff]; exact hac
    have hx_u : IsUnit (cHom (φs x)) := hx_c
    have hs_m : cHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1) ∈ maximalIdeal O := by
      have hm := Ideal.mul_mem_left (maximalIdeal O) ↑(hx_u.unit⁻¹) ha_m
      rw [← hce, ← mul_assoc, mul_comm ↑(hx_u.unit⁻¹) (cHom (φs x)),
        hx_u.mul_val_inv, one_mul] at hm
      exact hm
    apply hs
    change cHom (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 s.1) ∈ maximalIdeal O at hs_m
    dsimp [cHom] at hs_m
    rwa [rmAugNullChartToFormalRingQ0Lat_constCoeff] at hs_m
  let a' : c₀.primeCompl := ⟨a, ha⟩
  exact (IsUnit.mul_iff.mp (hsp.symm ▸ IsLocalization.map_units (Localization.AtPrime c₀) a')).1

/-- Continuous adic lift from `𝒪̂_{V₀, c₀}` to `FormalRingQ0Lat (rmThetaDualLat ...) ... O`. -/
def rmAugNullAdicLiftToFormalRingQ0Lat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ)
    (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    let : Finite (RMLevelIndex P e (r * r * n)) :=
      finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
      Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
        (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
    have : c₀.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
    AdicCompletion (maximalIdeal (Localization.AtPrime c₀)) (Localization.AtPrime c₀) →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O := by
  intro _ c₀ _
  let := isLocalHom_rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
  exact formalRingQ0LatAdicLiftHom (rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0)

end TrueAugNullChart

end Lib.HilbertModularForms.Geometry.Engine
