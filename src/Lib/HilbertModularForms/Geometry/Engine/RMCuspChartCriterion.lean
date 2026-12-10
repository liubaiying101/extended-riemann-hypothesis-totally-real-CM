module

public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.RegularLocalRing.GRing
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
public import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.SpecialFiberConnectedBridge
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.Nagata
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-!
# Cusp Chart Isomorphism Criterion and Mod-`p` Normality for Special Fibers

1. `ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj`: injective, integral,
   fraction-field-surjective ring hom from a normal domain to a domain is an isomorphism.
2. `adicCompletionLiftHom`: universal lift `AdicCompletion I R →+* S` for `I.map ψ ≤ J` and
   `[IsAdicComplete J S]`.
3. `ringEquiv_adicCompletion_of_isGRing`: isomorphism criterion `𝒪̂_{Y,x} ≃+* S` for a normal
   local G-ring `R` (using `AnalyticallyNormalOfGRing`).
4. `formalRingQ0_quot_equiv`, `isIntegrallyClosed_formalRingQ0_of_field`, and
   `isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0`: mod-`ϖ` quotient identification
   `Q_{C,0}(O) / (ϖ) ≃+* Q_{C,0}(O / (ϖ))`, normality of `Q_{C,0}(k)` over any field `k`,
   and special-fiber normality gluing.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section NormalDomainCriterion

/-- An injective, integral, fraction-field-surjective ring homomorphism from an integrally closed
domain `R` to a domain `S` is bijective. -/
theorem bijective_of_injective_isIntegral_normal_domain_of_frac_surj
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    (φ : R →+* S) (hinj : Function.Injective φ) (hint : φ.IsIntegral)
    (hfrac : ∀ s : S, ∃ a b : R, b ≠ 0 ∧ φ b * s = φ a) : Function.Bijective φ := by
  refine ⟨hinj, fun s ↦ ?_⟩
  obtain ⟨a, b, hb0, hba⟩ := hfrac s
  let K := FractionRing R; let L := FractionRing S
  have hg_inj : Function.Injective ((algebraMap S L).comp φ) :=
    (IsFractionRing.injective S L).comp hinj
  let ψ : K →+* L := IsFractionRing.lift hg_inj
  have hψ_map (r : R) : ψ (algebraMap R K r) = algebraMap S L (φ r) :=
    IsFractionRing.lift_algebraMap hg_inj r
  let z : K := IsLocalization.mk' K a ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩
  have hz_eq : algebraMap R K b * z = algebraMap R K a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec K a ⟨b, mem_nonZeroDivisors_of_ne_zero hb0⟩
  have hφb0 : algebraMap S L (φ b) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact fun h ↦ hb0 (hinj (h.trans (map_zero φ).symm))
  have hψz : ψ z = algebraMap S L s := by
    apply mul_left_cancel₀ hφb0
    calc algebraMap S L (φ b) * ψ z = ψ (algebraMap R K b * z) := by rw [map_mul, hψ_map]
      _ = ψ (algebraMap R K a) := by rw [hz_eq]
      _ = algebraMap S L (φ b * s) := by rw [hψ_map, hba]
      _ = algebraMap S L (φ b) * algebraMap S L s := map_mul _ _ _
  have hz_int : IsIntegral R z := by
    obtain ⟨p, hp, hpeval⟩ := hint s
    refine ⟨p, hp, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, show ψ.comp (algebraMap R K) = (algebraMap S L).comp φ from
      RingHom.ext hψ_map, hψz, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed R› hz_int
  refine ⟨r, IsFractionRing.injective S L ?_⟩
  rw [← hψ_map, hr, hψz]

/-- Explicit ring isomorphism from an injective, integral, fraction-field-surjective ring
homomorphism from a normal domain `R` to a domain `S`. -/
def ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    (φ : R →+* S) (hinj : Function.Injective φ) (hint : φ.IsIntegral)
    (hfrac : ∀ s : S, ∃ a b : R, b ≠ 0 ∧ φ b * s = φ a) : R ≃+* S :=
  RingEquiv.ofBijective φ
    (bijective_of_injective_isIntegral_normal_domain_of_frac_surj φ hinj hint hfrac)

end NormalDomainCriterion

section AdicCompletionCriterion

/-- Canonical ring homomorphism `AdicCompletion I R →+* S` lifting `ψ : R →+* S` whenever
`I.map ψ ≤ J` and `S` is `J`-adically complete. -/
def adicCompletionLiftHom {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (ψ : R →+* S) (hIJ : I.map ψ ≤ J) [IsAdicComplete J S] :
    AdicCompletion I R →+* S :=
  let fam : (n : ℕ) → AdicCompletion I R →+* S ⧸ J ^ n := fun n ↦
    (Ideal.quotientMap (J ^ n) ψ
      (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow ψ I n ▸ pow_le_pow_left' hIJ n))).comp
      (AdicCompletion.evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n)
  IsAdicComplete.liftRingHom J fam fun {m n} hle ↦ by
    ext x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) r := by
      rw [← AdicCompletion.factor_evalₐ hle x, ← hr]; rfl
    dsimp only [fam, RingHom.comp_apply, RingHom.coe_coe]
    rw [← hr, hm]; rfl

@[simp]
theorem adicCompletionLiftHom_of {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (ψ : R →+* S) (hIJ : I.map ψ ≤ J) [IsAdicComplete J S] (r : R) :
    adicCompletionLiftHom I J ψ hIJ (AdicCompletion.of I R r) = ψ r := by
  refine IsHausdorff.eq_iff_smodEq (I := J).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom]
  dsimp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [AdicCompletion.evalₐ_of]; rfl

theorem adicCompletionLiftHom_comp_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (ψ : R →+* S) (hIJ : I.map ψ ≤ J) [IsAdicComplete J S] :
    (adicCompletionLiftHom I J ψ hIJ).comp (algebraMap R (AdicCompletion I R)) = ψ :=
  RingHom.ext (adicCompletionLiftHom_of I J ψ hIJ)

/-- Isomorphism criterion `AdicCompletion (maximalIdeal R) R ≃+* S` for a normal local G-ring `R`
and a `J`-adically complete domain `S`. -/
def ringEquiv_adicCompletion_of_isGRing
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R]
    [CommRing S] [IsDomain S] (J : Ideal S) [IsAdicComplete J S] (ψ : R →+* S)
    (hJ : (maximalIdeal R).map ψ ≤ J)
    (hinj : Function.Injective (adicCompletionLiftHom (maximalIdeal R) J ψ hJ))
    (hint : (adicCompletionLiftHom (maximalIdeal R) J ψ hJ).IsIntegral)
    (hfrac : ∀ s : S, ∃ a b : AdicCompletion (maximalIdeal R) R, b ≠ 0 ∧
      adicCompletionLiftHom (maximalIdeal R) J ψ hJ b * s =
        adicCompletionLiftHom (maximalIdeal R) J ψ hJ a) :
    AdicCompletion (maximalIdeal R) R ≃+* S :=
  letI := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).1
  letI := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).2
  ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj
    (adicCompletionLiftHom (maximalIdeal R) J ψ hJ) hinj hint hfrac

theorem nonempty_ringEquiv_adicCompletion_of_isGRing
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R]
    [CommRing S] [IsDomain S] (J : Ideal S) [IsAdicComplete J S] (ψ : R →+* S)
    (hJ : (maximalIdeal R).map ψ ≤ J)
    (hinj : Function.Injective (adicCompletionLiftHom (maximalIdeal R) J ψ hJ))
    (hint : (adicCompletionLiftHom (maximalIdeal R) J ψ hJ).IsIntegral)
    (hfrac : ∀ s : S, ∃ a b : AdicCompletion (maximalIdeal R) R, b ≠ 0 ∧
      adicCompletionLiftHom (maximalIdeal R) J ψ hJ b * s =
        adicCompletionLiftHom (maximalIdeal R) J ψ hJ a) :
    Nonempty (AdicCompletion (maximalIdeal R) R ≃+* S) :=
  ⟨ringEquiv_adicCompletion_of_isGRing J ψ hJ hinj hint hfrac⟩

end AdicCompletionCriterion

section FormalRingQ0QuotientAndField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Ring homomorphism `FormalQSeries F M O →+* FormalQSeries F M k` induced by `π : O →+* k`. -/
def formalQSeriesMap {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {O k : Type*} [CommRing O] [CommRing k]
    (π : O →+* k) : FormalQSeries F M O →+* FormalQSeries F M k where
  toFun f := ⟨fun ν ↦ π (f.coeff ν)⟩
  map_zero' := by ext ν; change π 0 = 0; simp
  map_one' := by
    classical
    ext ν; change π (if ν = PosSupport.zero M then (1 : O) else 0) = if ν = PosSupport.zero M then 1 else 0
    split_ifs <;> simp
  map_add' _ _ := by ext; exact map_add π _ _
  map_mul' f g := by
    classical
    ext ν; change π (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) =
      ∑ p ∈ posPairs M ν, π (f.coeff p.1) * π (g.coeff p.2)
    simp [map_sum, map_mul]

/-- Constant `q`-series `constHom r` packaged as an element of `FormalRingQ0 M U hU R`. -/
def formalRingQ0Const (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) {R : Type*} [CommRing R] (r : R) :
    FormalRingQ0 M U hU R := ⟨FormalQSeries.constHom r, constHom_mem_formalRingQ0 M U hU r⟩

/-- Ring homomorphism `FormalRingQ0 M U hU O →+* FormalRingQ0 M U hU k` induced by `π : O →+* k`. -/
def formalRingQ0Map (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k) :
    FormalRingQ0 M U hU O →+* FormalRingQ0 M U hU k where
  toFun f := ⟨formalQSeriesMap π f.1, fun u ↦ by
    ext ν; change π (f.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν)) = π (f.1.coeff ν)
    exact congrArg π (congrArg (fun s : FormalQSeries F M O ↦ s.coeff ν) (f.2 u))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp]
lemma formalRingQ0Map_coeff (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k)
    (f : FormalRingQ0 M U hU O) (ν : PosSupport M) :
    (formalRingQ0Map M U hU π f).1.coeff ν = π (f.1.coeff ν) := rfl

private lemma formalQSeries_constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] (a : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom a * f).coeff ν = a * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 = a * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · rintro ⟨x, y⟩ hxy hne
    by_cases hx : x = PosSupport.zero M
    · exfalso; apply hne
      have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy; rw [hx] at hsum
      exact Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))
    · simp [hx]
  · intro hnot; exact (hnot (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero]))).elim

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma smulUnit_cancel {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u v : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (huv : u * v = 1) (ν : PosSupport M) :
    PosSupport.smulUnit u hu (PosSupport.smulUnit v hv ν) = ν := Subtype.ext <| by
  change ((u : 𝓞 F) : F) * (((v : 𝓞 F) : F) * ν.1) = ν.1
  rw [← mul_assoc, ← map_mul, ← Units.val_mul, huv, Units.val_one, map_one, one_mul]

private def posSupportSetoid (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) : Setoid (PosSupport M) where
  r ν₁ ν₂ := ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₁ = ν₂
  iseqv :=
    { refl := fun ν ↦ ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu]; exact smulUnit_cancel _ _ (inv_mul_cancel u.1) _⟩
      trans := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₂ * u₁, Subtype.ext (by
        rw [← h₂, ← h₁]; change (((u₂ * u₁ : (𝓞 F)ˣ) : 𝓞 F) : F) * _ = _; simp [PosSupport.smulUnit, mul_assoc])⟩ }

private lemma coeff_eq_of_posSupportRel {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {R : Type*} [CommRing R] (f : FormalRingQ0 M U hU R)
    {ν₁ ν₂ : PosSupport M} (h : (posSupportSetoid M U hU).r ν₁ ν₂) :
    f.1.coeff ν₁ = f.1.coeff ν₂ := by
  obtain ⟨u, hu⟩ := h; rw [← hu]
  have hf := congrArg (fun s : FormalQSeries F M R ↦ s.coeff (PosSupport.smulUnit u.1 (hU u.2) ν₁)) (f.2 u)
  change f.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) (PosSupport.smulUnit u.1 (hU u.2) ν₁)) = _ at hf
  rwa [smulUnit_cancel _ _ (inv_mul_cancel u.1)] at hf

private lemma orbit_lift_mem_formalRingQ0 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {R : Type*} [CommRing R] (c : Quotient (posSupportSetoid M U hU) → R) :
    (⟨fun ν ↦ c (Quotient.mk (posSupportSetoid M U hU) ν)⟩ : FormalQSeries F M R) ∈
      FormalRingQ0 M U hU R := fun u ↦ by
  ext ν; exact congrArg c (Quotient.sound ⟨u, smulUnit_cancel _ _ (mul_inv_cancel u.1) ν⟩)

/-- `formalRingQ0Map M U hU π` is surjective whenever `π : O →+* k` is surjective. -/
theorem formalRingQ0Map_surjective (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O k : Type*} [CommRing O] [CommRing k] {π : O →+* k} (hπ : Function.Surjective π) :
    Function.Surjective (formalRingQ0Map M U hU π) := fun g ↦ by
  classical
  choose s hs using fun c : Quotient (posSupportSetoid M U hU) ↦ hπ (g.1.coeff c.out)
  refine ⟨⟨⟨fun ν ↦ s ⟦ν⟧⟩, orbit_lift_mem_formalRingQ0 M U hU s⟩,
    Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))⟩
  rw [formalRingQ0Map_coeff, hs ⟦ν⟧]
  exact coeff_eq_of_posSupportRel g (Quotient.exact (Quotient.out_eq _))

/-- If `RingHom.ker π = Ideal.span {ϖ}`, then the kernel of `formalRingQ0Map M U hU π` is
generated by `formalRingQ0Const M U hU ϖ`. -/
theorem ker_formalRingQ0Map_eq_span (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O k : Type*} [CommRing O] [CommRing k] {π : O →+* k} {ϖ : O}
    (hker : RingHom.ker π = Ideal.span {ϖ}) :
    RingHom.ker (formalRingQ0Map M U hU π) = Ideal.span {formalRingQ0Const M U hU ϖ} := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hf
    choose q hq using fun c : Quotient (posSupportSetoid M U hU) ↦
      Ideal.mem_span_singleton.mp (hker ▸ RingHom.mem_ker.mpr
        ((congrArg (fun s : FormalRingQ0 M U hU k ↦ s.1.coeff c.out) hf).trans rfl))
    let g : FormalRingQ0 M U hU O := ⟨⟨fun ν ↦ q ⟦ν⟧⟩, orbit_lift_mem_formalRingQ0 M U hU q⟩
    refine Ideal.mem_span_singleton.mpr ⟨g, Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))⟩
    change f.1.coeff ν = (FormalQSeries.constHom ϖ * g.1).coeff ν
    rw [formalQSeries_constHom_mul_coeff]; change f.1.coeff ν = ϖ * q ⟦ν⟧; rw [← hq ⟦ν⟧]
    exact (coeff_eq_of_posSupportRel f (Quotient.exact (Quotient.out_eq _))).symm
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    ext ν; rw [formalRingQ0Map_coeff]
    have hπϖ : π ϖ = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ϖ)
    change π (if ν = PosSupport.zero M then ϖ else 0) = 0; split_ifs <;> simp [hπϖ]

/-- Quotient isomorphism `Q_{C,0}(O) / (const ϖ) ≃+* Q_{C,0}(k)` for any surjective `π : O →+* k`
with `ker π = Ideal.span {ϖ}`. -/
def formalRingQ0_quot_equiv (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k) (hπ : Function.Surjective π)
    {ϖ : O} (hker : RingHom.ker π = Ideal.span {ϖ}) :
    FormalRingQ0 M U hU O ⧸ Ideal.span {formalRingQ0Const M U hU ϖ} ≃+* FormalRingQ0 M U hU k :=
  (Ideal.quotEquivOfEq (ker_formalRingQ0Map_eq_span M U hU hker).symm).trans
    (RingHom.quotientKerEquivOfSurjective (formalRingQ0Map_surjective M U hU hπ))

/-- Specialization of `formalRingQ0_quot_equiv` to `k = O ⧸ Ideal.span {ϖ}`. -/
def formalRingQ0_quot_span_equiv (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) {O : Type*} [CommRing O] (ϖ : O) :
    FormalRingQ0 M U hU O ⧸ Ideal.span {formalRingQ0Const M U hU ϖ} ≃+*
      FormalRingQ0 M U hU (O ⧸ Ideal.span {ϖ}) :=
  formalRingQ0_quot_equiv M U hU (Ideal.Quotient.mk (Ideal.span {ϖ}))
    Ideal.Quotient.mk_surjective Ideal.mk_ker

/-- For any field `k`, the cusp invariant ring `FormalRingQ0 M U hU k` is integrally closed. -/
theorem isIntegrallyClosed_formalRingQ0_of_field (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (k : Type) [Field k] : IsIntegrallyClosed (FormalRingQ0 M U hU k) := by
  let O := PowerSeries k
  have : IsDiscreteValuationRing O :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr <| by
      rw [PowerSeries.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add]
  let Qk := FormalRingQ0 M U hU k; let QO := FormalRingQ0 M U hU O
  have : IsDomain Qk := isDomain_formalRingQ0; have : IsDomain QO := isDomain_formalRingQ0
  have : IsIntegrallyClosed QO := isIntegrallyClosed_formalRingQ0_of_dvr
  let ι : Qk →+* QO := formalRingQ0Map M U hU PowerSeries.C
  let π : QO →+* Qk := formalRingQ0Map M U hU PowerSeries.constantCoeff
  have hπι (x : Qk) : π (ι x) = x := Subtype.ext (FormalQSeries.ext (funext fun ν ↦ by
    rw [formalRingQ0Map_coeff, formalRingQ0Map_coeff]; exact PowerSeries.constantCoeff_C _))
  have hι_inj : Function.Injective ι := fun x y h ↦ by have := congrArg π h; rwa [hπι, hπι] at this
  rw [isIntegrallyClosed_iff (FractionRing Qk)]; intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Qk⁰ z
  have hzab : algebraMap Qk (FractionRing Qk) (b : Qk) * IsLocalization.mk' (FractionRing Qk) a b =
      algebraMap Qk (FractionRing Qk) a := by rw [mul_comm]; exact IsLocalization.mk'_spec _ a b
  let g_emb : Qk →+* FractionRing QO := (algebraMap QO (FractionRing QO)).comp ι
  have hg_inj : Function.Injective g_emb := (IsFractionRing.injective QO (FractionRing QO)).comp hι_inj
  let ψ : FractionRing Qk →+* FractionRing QO := IsFractionRing.lift hg_inj
  have hψ_map (r : Qk) : ψ (algebraMap Qk (FractionRing Qk) r) = g_emb r :=
    IsFractionRing.lift_algebraMap hg_inj r
  have hz_int : IsIntegral QO (ψ (IsLocalization.mk' (FractionRing Qk) a b)) := by
    obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map ι, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap QO (FractionRing QO)).comp ι =
      ψ.comp (algebraMap Qk (FractionRing Qk)) from RingHom.ext fun r ↦ (hψ_map r).symm,
      ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨x, hx⟩ := (isIntegrallyClosed_iff (FractionRing QO)).mp inferInstance hz_int
  have hmul : ι (b : Qk) * x = ι a := IsFractionRing.injective QO (FractionRing QO) <| by
    have h1 := congrArg ψ hzab; rw [map_mul, hψ_map, hψ_map] at h1
    change algebraMap QO _ (ι (b : Qk)) * ψ _ = algebraMap QO _ (ι a) at h1
    rwa [← hx, ← map_mul] at h1
  have hby : (b : Qk) * π x = a := by have := congrArg π hmul; rwa [map_mul, hπι, hπι] at this
  refine ⟨π x, mul_left_cancel₀ (by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective Qk (FractionRing Qk))]
    exact nonZeroDivisors.ne_zero b.2) (by rw [← map_mul, hby, hzab])⟩

/-- If `R̂ ≃+* FormalRingQ0 M U hU O` over a DVR `O` with uniformizer `ϖ`, and `ϖ_R̂ ↦ constHom ϖ`,
then `R̂ ⧸ Ideal.span {ϖ_R̂}` is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_quotient_of_ringEquiv_formalRingQ0
    {Rhat : Type*} [CommRing Rhat]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (e : Rhat ≃+* FormalRingQ0 M U hU O) (ϖ_hat : Rhat)
    (hϖ_hat : e ϖ_hat = formalRingQ0Const M U hU ϖ) :
    IsDomain (Rhat ⧸ Ideal.span {ϖ_hat}) ∧ IsIntegrallyClosed (Rhat ⧸ Ideal.span {ϖ_hat}) := by
  have hmap : Ideal.span {formalRingQ0Const M U hU ϖ} =
      (Ideal.span {ϖ_hat}).map (e : Rhat →+* FormalRingQ0 M U hU O) := by
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, hϖ_hat]
  have : (Ideal.span {ϖ}).IsMaximal := hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field (Ideal.span {ϖ})
  let eq : Rhat ⧸ Ideal.span {ϖ_hat} ≃+* FormalRingQ0 M U hU (O ⧸ Ideal.span {ϖ}) :=
    (Ideal.quotientEquiv _ _ e hmap).trans (formalRingQ0_quot_span_equiv M U hU ϖ)
  have : IsDomain (FormalRingQ0 M U hU (O ⧸ Ideal.span {ϖ})) := isDomain_formalRingQ0
  have : IsIntegrallyClosed (FormalRingQ0 M U hU (O ⧸ Ideal.span {ϖ})) :=
    isIntegrallyClosed_formalRingQ0_of_field M U hU (O ⧸ Ideal.span {ϖ})
  exact ⟨eq.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv eq.symm⟩

/-- Special-fiber normality gluing: if a locally Noetherian scheme `Y_k` contains a normal open
`U_k` and every point `x ∉ U_k` has maximal-ideal adic completion isomorphic to
`FormalRingQ0 M_x U_x hU_x k` over a field `k`, then `Y_k` is a normal scheme. -/
theorem isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] (U : Y.Opens) [IsNormalScheme U.toScheme]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (k : Type) [Field k]
    (hcusp : ∀ x ∉ U, ∃ (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U_sub : Subgroup (𝓞 F)ˣ)
      (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)),
      Nonempty (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x) ≃+*
        FormalRingQ0 M U_sub hU k)) :
    IsNormalScheme Y := by
  refine isNormalScheme_of_open_and_completed_stalks U fun x hx ↦ ?_
  obtain ⟨M, U_sub, hU, ⟨e⟩⟩ := hcusp x hx
  have : IsDomain (FormalRingQ0 M U_sub hU k) := isDomain_formalRingQ0
  have : IsIntegrallyClosed (FormalRingQ0 M U_sub hU k) :=
    isIntegrallyClosed_formalRingQ0_of_field M U_sub hU k
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

end FormalRingQ0QuotientAndField

end Lib.HilbertModularForms.Geometry.Engine
