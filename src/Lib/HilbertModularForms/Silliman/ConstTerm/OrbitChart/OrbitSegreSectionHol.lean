module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitComplexChart
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicMonicDiv
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSheetHelpers
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Finite-Index Subgroup `orbitΓSub` & Modularity of `yOrbSegreOpen` Sections (`OrbitSegreSectionHol`)

1. `gamma_le_diamondOrbitSubgroup`: `Gamma P 𝔫 c₀ ≤ diamondOrbitSubgroup P 𝔫 c₀`.
2. `orbitΓSub`, `orbitΓSub_le_one`, `finiteIndex_orbitΓSub_in_one`: the finite-index subgroup
   `orbitΓ₁ ⊓ orbitCore` of `GammaPrincipal P 1 c₀`.
3. `yOrbSegre_section_eq_hol_div_segre_pow`: every `a ∈ Γ(yOrbμ, yOrbSegreOpen s)` equals
   `H_a / (segreThetaForm s)^N` for a holomorphic `orbitΓSub`-invariant weight-`N * wS` function `H_a`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section OrbitGammaSub

omit [NumberField.IsTotallyReal F] in
/-- `Gamma P 𝔫 c₀ ≤ diamondOrbitSubgroup P 𝔫 c₀` (with trivial diamond ideal `𝔞 = 1`). -/
lemma gamma_le_diamondOrbitSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    Gamma P 𝔫 c₀ ≤ diamondOrbitSubgroup P 𝔫 c₀ := by
  rintro γ ⟨hγ_pos, u, hu, hconj⟩
  change componentRep P c₀ * u * (componentRep P c₀)⁻¹ = diagEmb γ at hconj
  have hs₁ : scalarGL (primeToIdele 𝔫 1) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
  refine ⟨hγ_pos, 1, u * scalarGL (primeToIdele 𝔫 1), mul_mem hu hs₁, ?_⟩
  have h1 : diagEmb γ⁻¹ * componentRep P c₀ * u = componentRep P c₀ := by
    rw [map_inv, ← hconj]; group
  rw [← mul_assoc, h1]

/-- Finite-index subgroup `orbitΓ₁ ⊓ orbitCore` of `GammaPrincipal P 1 c₀` fixing all
`segreThetaForm` and acting trivially on `OrbitTwistedField`. -/
def orbitΓSub (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  orbitΓ₁ M 𝔫 c₀ ⊓ (orbitCore M 𝔫 c₀).map (diamondOrbitSubgroup P 𝔫 c₀).subtype

lemma orbitΓSub_le_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitΓSub M 𝔫 c₀ ≤ GammaPrincipal P 1 c₀ :=
  inf_le_left.trans ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀))

lemma finiteIndex_orbitΓSub_in_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    ((orbitΓSub M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex := by
  let H₁ : Subgroup (GammaPrincipal P 1 c₀) := (orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)
  let H : Subgroup (GammaPrincipal P 1 c₀) := (orbitΓSub M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)
  have hH₁ : H₁.FiniteIndex := finiteIndex_orbitΓ₁_in_one M 𝔫 c₀
  have hle : H ≤ H₁ := fun _ hx ↦ hx.1
  let φ : H₁ →* OrbitG0 M 𝔫 c₀ :=
    { toFun := fun y ↦ QuotientGroup.mk
        ⟨y.1.1, gamma_le_diamondOrbitSubgroup P 𝔫 c₀ (orbitΓ₁_le_gamma M 𝔫 c₀ y.2)⟩
      map_one' := QuotientGroup.mk_one _
      map_mul' := fun _ _ ↦ rfl }
  have hker : H.subgroupOf H₁ = φ.ker := by
    ext y
    change y.1.1 ∈ orbitΓSub M 𝔫 c₀ ↔ QuotientGroup.mk _ = (1 : OrbitG0 M 𝔫 c₀)
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨-, γ₀, hγ₀, hγ₀_eq⟩
      exact (Subtype.ext hγ₀_eq : γ₀ = ⟨y.1.1, _⟩) ▸ hγ₀
    · intro hmem
      exact ⟨y.2, ⟨y.1.1, _⟩, hmem, rfl⟩
  have hfin_q : Finite (H₁ ⧸ H.subgroupOf H₁) := by
    rw [hker]
    exact (QuotientGroup.quotientKerEquivRange φ).toEquiv.finite_iff.mpr
      (Finite.of_injective _ Subtype.val_injective)
  have hrel_ne : H.relIndex H₁ ≠ 0 := by
    have : (H.subgroupOf H₁).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero hrel_ne hH₁.index_ne_zero

end OrbitGammaSub

section SectionHol

omit [NumberField.IsTotallyReal F] in
private lemma mem_adjoin_ratio_eq_hol_div_pow {s₀ : HolomorphicHalfSpaceRing F} (hs₀ : s₀ ≠ 0)
    {ι : Type*} (f : ι → HolomorphicHalfSpaceRing F)
    {z : FractionRing (HolomorphicHalfSpaceRing F)}
    (hz : z ∈ Algebra.adjoin ℂ (Set.range fun i : ι ↦
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (f i) /
        algebraMap _ _ s₀)) :
    ∃ (m : ℕ) (h : HolomorphicHalfSpaceRing F),
      z = algebraMap (HolomorphicHalfSpaceRing F) _ h / algebraMap _ _ (s₀ ^ m) := by
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  have hs₀' : ιH s₀ ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hs₀
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩; exact ⟨1, f i, by rw [pow_one]⟩
  · intro c; exact ⟨0, algebraMap ℂ (HolomorphicHalfSpaceRing F) c, by rw [pow_zero, map_one, div_one]; rfl⟩
  · rintro _ _ _ _ ⟨m₁, h₁, rfl⟩ ⟨m₂, h₂, rfl⟩
    refine ⟨m₁ + m₂, h₁ * s₀ ^ m₂ + h₂ * s₀ ^ m₁, ?_⟩
    change ιH h₁ / ιH (s₀ ^ m₁) + ιH h₂ / ιH (s₀ ^ m₂) =
      ιH (h₁ * s₀ ^ m₂ + h₂ * s₀ ^ m₁) / ιH (s₀ ^ (m₁ + m₂))
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow, pow_add]
    rw [mul_comm (ιH h₂)]; exact div_add_div _ _ (pow_ne_zero m₁ hs₀') (pow_ne_zero m₂ hs₀')
  · rintro _ _ _ _ ⟨m₁, h₁, rfl⟩ ⟨m₂, h₂, rfl⟩
    refine ⟨m₁ + m₂, h₁ * h₂, ?_⟩
    rw [div_mul_div_comm, ← map_mul, ← map_mul, ← pow_add]

/-- Every section `a ∈ Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s)` has the form
`H_a / (segreThetaForm s)^N` where `H_a` is holomorphic and `orbitΓSub`-invariant of weight `N * wS`. -/
theorem yOrbSegre_section_eq_hol_div_segre_pow (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {s : OrbitBaseSegreCoord M 𝔫 c₀} (hs : segreThetaForm M 𝔫 c₀ s ≠ 0)
    [Nonempty (yOrbSegreOpen M 𝔫 c₀ s)]
    (a : Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s)) :
    ∃ (N : ℕ) (H_a : HolomorphicHalfSpaceRing F),
      yOrbSegreToFracℂ M 𝔫 c₀ s a =
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) H_a /
          algebraMap _ _ (segreThetaForm M 𝔫 c₀ s ^ N) ∧
      ∀ γ ∈ orbitΓSub M 𝔫 c₀,
        slash ((N * segreWeight M 𝔫 c₀ : ℕ) : ℤ) γ H_a.1 = H_a.1 := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  let U := orbitBaseBasicOpen M 𝔫 c₀ s
  obtain ⟨hneU, hmem_adj⟩ := orbitBaseBasicOpen_section_mem_adjoin_segre M 𝔫 c₀ s hs
  let θs := segreThetaForm M 𝔫 c₀ s
  have hθs : θs ≠ 0 := hs
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let ιH : HolomorphicHalfSpaceRing F →+* L := algebraMap _ L
  have hθs' : ιH θs ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ L)).mpr hθs
  let φ_app : Γ(orbitBaseScheme M 𝔫 c₀, U) →+* Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s) :=
    ((yOrbToBaseμ M 𝔫 c₀).app U).hom
  have hfin : φ_app.Finite :=
    IsFinite.finite_app (yOrbToBaseμ M 𝔫 c₀) U (isAffineOpen_orbitBaseBasicOpen M 𝔫 c₀ s)
  let : Algebra Γ(orbitBaseScheme M 𝔫 c₀, U) Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s) :=
    φ_app.toAlgebra
  have : Module.Finite Γ(orbitBaseScheme M 𝔫 c₀, U) Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s) := hfin
  obtain ⟨q, hq_m, hq_ev⟩ := Algebra.IsIntegral.isIntegral (R := Γ(orbitBaseScheme M 𝔫 c₀, U)) a
  let e := q.natDegree
  have hqL : (q.map ((yOrbSegreToFracℂ M 𝔫 c₀ s).comp φ_app)).eval (yOrbSegreToFracℂ M 𝔫 c₀ s a) = 0 := by
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ q φ_app (yOrbSegreToFracℂ M 𝔫 c₀ s) a).symm.trans
      ((congrArg (yOrbSegreToFracℂ M 𝔫 c₀ s) hq_ev).trans (RingHom.map_zero _))
  have he_pos : 0 < e := by
    by_contra h0; have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_m he0
    rw [hq1, Polynomial.map_one, Polynomial.eval_one] at hqL
    exact one_ne_zero hqL
  have hcoeff_rep (j : Fin e) : ∃ (m : ℕ) (h : HolomorphicHalfSpaceRing F),
      yOrbSegreToFracℂ M 𝔫 c₀ s (φ_app (q.coeff j.1)) = ιH h / ιH (θs ^ m) := by
    rw [show yOrbSegreToFracℂ M 𝔫 c₀ s (φ_app (q.coeff j.1)) = _ from
      yOrbSegreToFracℂ_app_base M 𝔫 c₀ s (q.coeff j.1)]
    exact mem_adjoin_ratio_eq_hol_div_pow hθs (segreThetaForm M 𝔫 c₀) (hmem_adj (q.coeff j.1))
  choose mj hj hmj using hcoeff_rep
  let N : ℕ := Finset.univ.sup mj
  let Cj (j : Fin e) : HolomorphicHalfSpaceRing F := hj j * θs ^ (N * (e - j.1) - mj j)
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := IsLocalization.mk'_surjective (HolomorphicHalfSpaceRing F)⁰
    (yOrbSegreToFracℂ M 𝔫 c₀ s a)
  have ha_eq : yOrbSegreToFracℂ M 𝔫 c₀ s a = ιH a₁ / ιH a₂.1 := by
    rw [← ha]; exact IsFractionRing.mk'_eq_div a₂
  have ha₂ : a₂.1 ≠ 0 := nonZeroDivisors.ne_zero a₂.2
  have ha₂' : ιH a₂.1 ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ L)).mpr ha₂
  have hring_eq : (a₁ * θs ^ N) ^ e +
      ∑ j : Fin e, Cj j * (a₁ * θs ^ N) ^ j.1 * a₂.1 ^ (e - j.1) = 0 := by
    apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) L
    rw [map_zero]
    change ιH ((a₁ * θs ^ N) ^ e + ∑ j : Fin e, Cj j * (a₁ * θs ^ N) ^ j.1 * a₂.1 ^ (e - j.1)) = 0
    have hexp : (ιH a₁ / ιH a₂.1) ^ e +
        ∑ j : Fin e, (ιH (hj j) / ιH (θs ^ mj j)) * (ιH a₁ / ιH a₂.1) ^ j.1 = 0 := by
      rw [Polynomial.eval_eq_sum_range' (n := e + 1)
          (by rw [hq_m.natDegree_map]; exact Nat.lt_succ_self e),
        Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, add_comm] at hqL
      simp only [Polynomial.coeff_map, RingHom.comp_apply, ha_eq] at hqL
      rw [show q.coeff e = 1 from hq_m.leadingCoeff, map_one, map_one, one_mul] at hqL
      exact (congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hmj j])).symm.trans hqL
    have hmul := congrArg (· * (ιH a₂.1 ^ e * ιH θs ^ (N * e))) hexp
    rw [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hms {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂) (g : Fin e → R₁) :
        f (∑ j, g j) = ∑ j, f (g j) := map_sum f _ _
    rw [RingHom.map_add, hms ιH]
    refine (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hmul
    · simp only [RingHom.map_pow, RingHom.map_mul, mul_pow, div_pow, ← pow_mul]
      field_simp [pow_ne_zero e ha₂']
    · have hmj_le : mj j ≤ N * (e - j.1) :=
        (Finset.le_sup (f := mj) (Finset.mem_univ j)).trans
          (Nat.le_mul_of_pos_right N (Nat.sub_pos_of_lt j.2))
      have hpθ : ιH θs ^ mj j * (ιH θs ^ (N * (e - j.1) - mj j) * ιH θs ^ (N * j.1)) =
          ιH θs ^ (N * e) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmj_le, ← pow_add, ← mul_add,
          Nat.sub_add_cancel j.2.le]
      have hpa : ιH a₂.1 ^ j.1 * ιH a₂.1 ^ (e - j.1) = ιH a₂.1 ^ e := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      simp only [Cj, RingHom.map_mul, RingHom.map_pow, mul_pow, div_pow, ← pow_mul]
      field_simp [pow_ne_zero (mj j) hθs', pow_ne_zero j.1 ha₂']
      rw [← hpθ, ← hpa]; ring
  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero_of_ne_zero (mul_ne_zero ha₂ hθs)
  have hmonic (τ : HilbertHalfSpace F) (hτ : (a₂.1 * θs).1 τ ≠ 0) :
      ((a₁ * θs ^ (N + 1)).1 τ / (a₂.1 * θs).1 τ) ^ e +
        ∑ j : Fin e, (Cj j).1 τ * ((a₁ * θs ^ (N + 1)).1 τ / (a₂.1 * θs).1 τ) ^ j.1 = 0 := by
    have hτa : a₂.1.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).1
    have hτs : θs.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).2
    have hq_τ : (a₁ * θs ^ (N + 1)).1 τ / (a₂.1 * θs).1 τ = (a₁ * θs ^ N).1 τ / a₂.1.1 τ := by
      change a₁.1 τ * θs.1 τ ^ (N + 1) / (a₂.1.1 τ * θs.1 τ) = a₁.1 τ * θs.1 τ ^ N / a₂.1.1 τ
      rw [pow_succ]; field_simp [hτa, hτs]
    rw [hq_τ]
    refine mul_right_cancel₀ (pow_ne_zero e hτa) ?_
    rw [zero_mul, add_mul, Finset.sum_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero e hτa)]
    have hterm (j : Fin e) :
        (Cj j).1 τ * ((a₁ * θs ^ N).1 τ / a₂.1.1 τ) ^ j.1 * a₂.1.1 τ ^ e =
          (Cj j).1 τ * (a₁ * θs ^ N).1 τ ^ j.1 * a₂.1.1 τ ^ (e - j.1) := by
      have hpa : a₂.1.1 τ ^ j.1 * a₂.1.1 τ ^ (e - j.1) = a₂.1.1 τ ^ e := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      rw [div_pow, ← hpa]; field_simp [pow_ne_zero j.1 hτa]
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]
    let ev : HolomorphicHalfSpaceRing F →+* ℂ :=
      { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have h0 := (congrArg ev hring_eq).trans (RingHom.map_zero ev)
    have hms {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂) (g : Fin e → R₁) :
        f (∑ j, g j) = ∑ j, f (g j) := map_sum f _ _
    rw [RingHom.map_add, hms ev, RingHom.map_pow] at h0
    simp only [RingHom.map_mul, RingHom.map_pow] at h0
    exact h0
  obtain ⟨Hf, hHf_hol, hHf_eq⟩ := isHolomorphic_div_of_monic_eq
    (a₁ * θs ^ (N + 1)).2 (a₂.1 * θs).2 ⟨τ₀, hτ₀⟩ he_pos (fun j ↦ (Cj j).2) hmonic
  let H_a : HolomorphicHalfSpaceRing F := ⟨Hf, hHf_hol⟩
  have hH_mul : H_a * a₂.1 = a₁ * θs ^ N := by
    refine mul_right_cancel₀ hθs ?_
    apply Subtype.ext; funext τ
    have h := hHf_eq τ
    change Hf τ * (a₂.1.1 τ * θs.1 τ) = a₁.1 τ * θs.1 τ ^ (N + 1) at h
    rw [pow_succ, ← mul_assoc, ← mul_assoc] at h; exact h
  have hdiv_eq : yOrbSegreToFracℂ M 𝔫 c₀ s a = ιH H_a / ιH (θs ^ N) := by
    rw [ha_eq, div_eq_div_iff ha₂' ((map_ne_zero_iff ιH (IsFractionRing.injective _ L)).mpr
      (pow_ne_zero N hθs)), ← map_mul, ← map_mul, hH_mul]
  refine ⟨N, H_a, hdiv_eq, fun γ ⟨hγ₁, γ₀, hγ₀, hγ₀_eq⟩ ↦ ?_⟩
  subst hγ₀_eq
  have hθN_sl : slash ((N * segreWeight M 𝔫 c₀ : ℕ) : ℤ) γ₀.1 (θs ^ N).1 = (θs ^ N).1 := by
    have hfn : (θs ^ N).1 = fun τ ↦ θs.1 τ ^ N :=
      funext fun τ ↦ by rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    have h1 : slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) γ₀.1 θs.1 = θs.1 :=
      (mem_classicalSubgroupForms_iff.mp (segreThetaForm_mem hF M 𝔫 c₀ s)).1 γ₀.1 hγ₁
    rw [hfn, Nat.cast_mul, slash_pow, h1]
  have hinv : gl2SmulFracℂ γ₀.2.1 (ιH H_a / ιH (θs ^ N)) = ιH H_a / ιH (θs ^ N) := by
    rw [← hdiv_eq]
    exact orbitTwistedToFracℂ_inv_of_mem_orbitCore M 𝔫 c₀ hγ₀ _
  exact slash_eq_of_gl2SmulFracℂ_div_eq γ₀.2.1 (pow_ne_zero N hθs) hθN_sl hinv

end SectionHol

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
