module

public import Lib.HilbertGalois.Quaternion.OddDetVanishing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Finite-adelic splitting isomorphism, `DefiniteQuatFormsChar`, and test-function pullback

Round-2 skeleton split from `EllipticMatching.lean`:
* `AdelicSplitIso D`: topological group isomorphism `Dˣ(𝔸_F^f) ≃* GL₂(𝔸_F^f)` compatible with
  local splittings and reduced norm.
* `QuatAlg.K1Quat`, `DefiniteQuatFormsChar`, `pullbackQuatTestFn`.
* `exists_adelicSplitIso`, `gl2ConvOp_mem_cuspFormsChar`, `isQuatTestFn_pullback`,
  `quatConvOp_pullback_mem_definiteQuatFormsChar`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A finite-adelic splitting isomorphism `Dˣ(𝔸_F^f) ≃* GL₂(𝔸_F^f)` for a quaternion algebra `D`
split at all finite places, compatible with local splittings, reduced norm, and topology. -/
structure AdelicSplitIso (D : QuatAlg F) where
  toMulEquiv : D.QuatAdelic ≃* GL (Fin 2) 𝔸ᶠ[𝓞 F, F]
  localSplit : ∀ v : New.FinPlace F,
    D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)
  map_evalAt : ∀ (v : New.FinPlace F) (g : D.QuatAdelic),
    Matrix.GeneralLinearGroup.map (New.evalAt v) (toMulEquiv g) =
      Units.map (localSplit v).toMonoidHom (D.evalAt v g)
  map_nrd : ∀ g : D.QuatAdelic, (toMulEquiv g).det = D.adelicNrd g
  isHomeomorph : IsHomeomorph toMulEquiv

/-- The level subgroup `K₁^D(𝔫) ≤ D.QuatAdelic` pulled back along `e : AdelicSplitIso D`. -/
def QuatAlg.K1Quat (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    Subgroup D.QuatAdelic :=
  (K1 𝔫).comap e.toMulEquiv.toMonoidHom

/-- The `ψ`-isotypic definite quaternionic modular forms `A_k(Dˣ, K₁(𝔫), ψ)`. -/
def DefiniteQuatFormsChar (D : QuatAlg F) (e : AdelicSplitIso D) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    Submodule ℂ (DefiniteQuatFn D (QuatWeight.parallel k)) :=
  DefiniteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫) ⊓
    ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      LinearMap.ker
        (quatRightTranslate (e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞))) -
          ((((finIdeleNorm (primeToIdele 𝔫 𝔞)) ^ (2 - (k : ℤ)) : ℝ) : ℂ) *
            (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ)) • LinearMap.id)

/-- Algebraic-normalized pullback `φ_D(g) = |nrd g|_f^{(k-2)/2} φ(e(g))` of a `GL₂(𝔸_F^f)` test
function along `e : AdelicSplitIso D`. -/
def pullbackQuatTestFn (D : QuatAlg F) (e : AdelicSplitIso D) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : D.QuatAdelic → ℂ :=
  fun g ↦ (((finIdeleNorm (D.adelicNrd g)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * φ (e.toMulEquiv g)

private lemma exists_residue_conic {κ : Type*} [Field κ] [Finite κ]
    {α β : κ} (hα : α ≠ 0) (hβ : β ≠ 0) : ∃ s t : κ, α * s ^ 2 + β * t ^ 2 = 1 := by
  classical
  let _ := Fintype.ofFinite κ
  have hcard (g : κ → κ) (hg_inj : ∀ x y, g x = g y → x = y ∨ x = -y)
      (hg0 : ∀ x, g x = g 0 → x = 0) : Fintype.card κ + 1 ≤ 2 * (Finset.univ.image g).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := Finset.univ.image g) fun x _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)
    have h0 : g 0 ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ 0)
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0] at hsum
    have h1 : (Finset.univ.filter (fun x : κ ↦ g x = g 0)).card ≤ 1 := Finset.card_le_one.mpr
      fun x hx y hy ↦ by rw [hg0 x (Finset.mem_filter.mp hx).2, hg0 y (Finset.mem_filter.mp hy).2]
    have h2 : ∑ y ∈ (Finset.univ.image g).erase (g 0),
          (Finset.univ.filter (fun x : κ ↦ g x = y)).card ≤ ((Finset.univ.image g).card - 1) * 2 := by
      rw [← Finset.card_erase_of_mem h0, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      exact (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ by
        simpa using hg_inj x x₀ (Finset.mem_filter.mp hx).2).trans Finset.card_le_two
    have hp : 1 ≤ (Finset.univ.image g).card := Finset.card_pos.mpr ⟨g 0, h0⟩
    omega
  have sqd {x y : κ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp (show (x - y) * (x + y) = 0 by linear_combination h)
  let S₁ := Finset.univ.image (fun s : κ ↦ α * s ^ 2)
  let S₂ := Finset.univ.image (fun t : κ ↦ 1 - β * t ^ 2)
  have h1 : Fintype.card κ + 1 ≤ 2 * S₁.card := hcard _ (fun _ _ h ↦ sqd (mul_left_cancel₀ hα h))
    (fun _ h ↦ sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by simpa using h)))
  have h2 : Fintype.card κ + 1 ≤ 2 * S₂.card := hcard _ (fun _ _ h ↦ sqd (mul_left_cancel₀ hβ (by linear_combination -h)))
    (fun _ h ↦ sq_eq_zero_iff.mp (mul_left_cancel₀ hβ (by linear_combination -h)))
  have hnd : ¬ Disjoint S₁ S₂ := fun hd ↦ by
    have hu := Finset.card_le_univ (S₁ ∪ S₂); rw [Finset.card_union_of_disjoint hd] at hu; omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨t, _, hst⟩ := Finset.mem_image.mp hz2
  exact ⟨s, t, by linear_combination -hst⟩

open WithZeroTopology in
omit [IsTotallyReal F] in
private lemma exists_local_conic_int (D : QuatAlg F) (v : New.FinPlace F)
    (h2 : Valued.v (algebraMap F (New.LocField v) 2) = 1)
    (ha : Valued.v (algebraMap F (New.LocField v) D.a) = 1)
    (hb : Valued.v (algebraMap F (New.LocField v) D.b) = 1) :
    ∃ x y : New.LocInt v, algebraMap F (New.LocField v) D.a * (x : New.LocField v) ^ 2 +
      algebraMap F (New.LocField v) D.b * (y : New.LocField v) ^ 2 = 1 := by
  let R := New.LocInt v
  have : Finite (IsLocalRing.ResidueField R) := New.instFiniteResField v
  have mk_unit {z : New.LocField v} (hz : Valued.v z = 1) : ∃ u : Rˣ, (u : New.LocField v) = z :=
    ⟨⟨⟨z, (New.mem_LocInt).mpr hz.le⟩, ⟨z⁻¹, (New.mem_LocInt).mpr (by simp [hz])⟩,
      Subtype.ext (mul_inv_cancel₀ (Valued.v.ne_zero_iff.mp (by simp [hz]))),
      Subtype.ext (inv_mul_cancel₀ (Valued.v.ne_zero_iff.mp (by simp [hz])))⟩, rfl⟩
  obtain ⟨ua, hua⟩ := mk_unit ha; obtain ⟨ub, hub⟩ := mk_unit hb
  have h2v : Valued.v (2 : New.LocField v) = 1 := by simpa [map_ofNat] using h2
  obtain ⟨s, t, hst⟩ := exists_residue_conic
    (ua.isUnit.map (IsLocalRing.residue R)).ne_zero (ub.isUnit.map (IsLocalRing.residue R)).ne_zero
  have lift_first {A B : R} (uA : Rˣ) (hAu : (uA : R) = A) {s₀ t₀ : IsLocalRing.ResidueField R}
      (hs₀ : s₀ ≠ 0) (hst₀ : IsLocalRing.residue R A * s₀ ^ 2 + IsLocalRing.residue R B * t₀ ^ 2 = 1) :
      ∃ x y : R, A * x ^ 2 + B * y ^ 2 = 1 := by
    obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective s₀; obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective t₀
    let c : R := (uA⁻¹ : Rˣ) * (1 - B * y ^ 2)
    have hlt0 : Valued.v ((x₀ : New.LocField v) ^ 2 - c) < 1 := by
      have hnotu : ¬ IsUnit (x₀ ^ 2 - c) := by
        refine (IsLocalRing.residue_ne_zero_iff_isUnit (x₀ ^ 2 - c)).not.mp (not_not.mpr ?_)
        have hAu_res : IsLocalRing.residue R ((uA⁻¹ : Rˣ) : R) * IsLocalRing.residue R A = 1 := by
          rw [← map_mul, ← hAu, Units.inv_mul, map_one]
        simp only [c, map_sub, map_mul, map_pow, map_one]
        linear_combination IsLocalRing.residue R ((uA⁻¹ : Rˣ) : R) * hst₀ - IsLocalRing.residue R x₀ ^ 2 * hAu_res
      by_contra! hge
      have hcoe : ((x₀ ^ 2 - c : R) : New.LocField v) = (x₀ : New.LocField v) ^ 2 - c := by push_cast; rfl
      obtain ⟨u, hu⟩ := mk_unit (le_antisymm (x₀ ^ 2 - c).property (hcoe ▸ hge))
      exact hnotu (by convert u.isUnit using 1; exact Subtype.ext hu.symm)
    have hx0_v : Valued.v (x₀ : New.LocField v) = 1 := by
      have hx0u := (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp hs₀
      let hu := hx0u.unit
      have hmul : ((hu⁻¹ : Rˣ) : New.LocField v) * x₀ = 1 := by exact_mod_cast hx0u.val_inv_mul
      have hp : Valued.v ((hu⁻¹ : Rˣ) : New.LocField v) * Valued.v (x₀ : New.LocField v) = 1 := by rw [← map_mul, hmul, map_one]
      exact le_antisymm x₀.property (not_lt.mp fun hlt ↦ lt_irrefl 1
        (hp ▸ (mul_le_mul_of_nonneg_right (hu⁻¹ : Rˣ).1.property zero_le).trans_lt (by simpa using hlt)))
    have hc_unit : Valued.v (c : New.LocField v) = 1 := by
      have hx02 : Valued.v ((x₀ : New.LocField v) ^ 2) = 1 := by simp [hx0_v]
      rw [show (c : New.LocField v) = (x₀ : New.LocField v) ^ 2 - ((x₀ : New.LocField v) ^ 2 - c) by ring]
      exact (Valuation.map_sub_eq_of_lt_left (Valued.v : Valuation (New.LocField v) _) (hlt0.trans_eq hx02.symm)).trans hx02
    have hcont : Continuous (fun z : R ↦ Valued.v ((z : New.LocField v) ^ 2 - c)) :=
      (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective F)).comp ((continuous_subtypeVal.pow 2).sub continuous_const)
    obtain ⟨z₀, -, hz₀_min⟩ := (New.compactSpace_LocInt v).isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hz₀_lt : Valued.v ((z₀ : New.LocField v) ^ 2 - c) < 1 := (hz₀_min (Set.mem_univ x₀)).trans_lt hlt0
    have hz₀_eq : (z₀ : New.LocField v) ^ 2 = c := by
      by_contra hne
      have hpos : 0 < Valued.v ((z₀ : New.LocField v) ^ 2 - c) := pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hz₀_v : Valued.v (z₀ : New.LocField v) = 1 := by
        have hz2 : Valued.v ((z₀ : New.LocField v) ^ 2) = 1 := by
          rw [show (z₀ : New.LocField v) ^ 2 = c + ((z₀ : New.LocField v) ^ 2 - c) by ring]
          exact (Valuation.map_add_eq_of_lt_left (Valued.v : Valuation (New.LocField v) _) (hz₀_lt.trans_eq hc_unit.symm)).trans hc_unit
        exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp
          (map_pow (Valued.v : Valuation (New.LocField v) _) (z₀ : New.LocField v) 2 ▸ hz2)
      have hz₀_ne : (z₀ : New.LocField v) ≠ 0 := Valued.v.ne_zero_iff.mp (by simp [hz₀_v])
      let z₁K : New.LocField v := ((z₀ : New.LocField v) + c / z₀) / 2
      have hdiff : z₁K - z₀ = (c - (z₀ : New.LocField v) ^ 2) / (2 * z₀) := by dsimp [z₁K]; field_simp [hz₀_ne, two_ne_zero]; ring
      have hv_diff : Valued.v (z₁K - z₀) < 1 := by rw [hdiff, map_div₀, map_mul, h2v, hz₀_v, mul_one, div_one, Valuation.map_sub_swap]; exact hz₀_lt
      let z₁ : R := ⟨z₁K, by
        rw [New.mem_LocInt, ← sub_add_cancel z₁K (z₀ : New.LocField v)]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hv_diff.le z₀.property)⟩
      have hsq1 : (z₁ : New.LocField v) ^ 2 - c = (((z₀ : New.LocField v) ^ 2 - c) / (2 * z₀)) ^ 2 := by
        change z₁K ^ 2 - _ = _; dsimp [z₁K]; field_simp [hz₀_ne, two_ne_zero]; ring
      have hv1 : Valued.v ((z₁ : New.LocField v) ^ 2 - c) = Valued.v ((z₀ : New.LocField v) ^ 2 - c) ^ 2 := by
        rw [hsq1, map_pow, map_div₀, map_mul, h2v, hz₀_v, mul_one, div_one]
      have hlt1 : Valued.v ((z₁ : New.LocField v) ^ 2 - c) < Valued.v ((z₀ : New.LocField v) ^ 2 - c) := by
        rw [hv1, sq]; exact mul_lt_of_lt_one_right hpos hz₀_lt
      exact absurd (hz₀_min (Set.mem_univ z₁)) hlt1.not_ge
    have huA' : A * (uA⁻¹ : Rˣ) = 1 := by rw [← hAu, Units.mul_inv]
    have hz₀_R : z₀ ^ 2 = c := Subtype.ext hz₀_eq
    exact ⟨z₀, y, by linear_combination A * hz₀_R + (1 - B * y ^ 2) * huA'⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : R, (ua : R) * x ^ 2 + (ub : R) * y ^ 2 = 1 := by
    by_cases hs : s = 0
    · obtain ⟨y, x, h⟩ := lift_first (B := (ua : R)) ub rfl (s₀ := t) (t₀ := s) (fun ht0 ↦ by simp [hs, ht0] at hst) (by linear_combination hst)
      exact ⟨x, y, by linear_combination h⟩
    · exact lift_first (B := (ub : R)) ua rfl hs hst
  have hxy' := congrArg (fun z : R ↦ (z : New.LocField v)) hxy; push_cast at hxy'
  exact ⟨x, y, by simpa [hua, hub] using hxy'⟩

omit [IsTotallyReal F] in
private lemma exists_adelic_conic (D : QuatAlg F) (hfin : D.ramFinPlaces = ∅) :
    ∃ x y : 𝔸ᶠ[𝓞 F, F], algebraMap F 𝔸ᶠ[𝓞 F, F] D.a * x ^ 2 + algebraMap F 𝔸ᶠ[𝓞 F, F] D.b * y ^ 2 = 1 := by
  have hunit_ev (c : F) (hc : c ≠ 0) :
      ∀ᶠ v : New.FinPlace F in Filter.cofinite, Valued.v (algebraMap F (New.LocField v) c) = 1 := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one (unitEmbedding (𝓞 F) F (Units.mk0 c hc))] with v hv
    have hcoe : ((unitEmbedding (𝓞 F) F (Units.mk0 c hc) : 𝔸ᶠ[𝓞 F, F]) v) =
        algebraMap F (New.LocField v) c := FiniteAdeleRing.algebraMap_apply (𝓞 F) F c v
    rwa [← hcoe]
  have hgood := (hunit_ev 2 two_ne_zero).and ((hunit_ev D.a D.ha).and (hunit_ev D.b D.hb))
  have hpair (v : New.FinPlace F) : ∃ p : New.LocField v × New.LocField v,
      (algebraMap F (New.LocField v) D.a * p.1 ^ 2 + algebraMap F (New.LocField v) D.b * p.2 ^ 2 = 1) ∧
      ((Valued.v (algebraMap F (New.LocField v) 2) = 1 ∧ Valued.v (algebraMap F (New.LocField v) D.a) = 1 ∧
        Valued.v (algebraMap F (New.LocField v) D.b) = 1) → p.1 ∈ New.LocInt v ∧ p.2 ∈ New.LocInt v) := by
    by_cases hv : Valued.v (algebraMap F (New.LocField v) 2) = 1 ∧
        Valued.v (algebraMap F (New.LocField v) D.a) = 1 ∧ Valued.v (algebraMap F (New.LocField v) D.b) = 1
    · obtain ⟨x, y, hxy⟩ := exists_local_conic_int D v hv.1 hv.2.1 hv.2.2
      exact ⟨(x, y), hxy, fun _ ↦ ⟨x.property, y.property⟩⟩
    · have hsp : D.IsSplitAtFinPlace v := by_contra fun hns ↦ by
        have : v ∈ D.ramFinPlaces := hns; rw [hfin] at this; exact this
      obtain ⟨x, y, hxy⟩ := (D.isSplitAtFinPlace_iff v).mp hsp
      exact ⟨(x, y), hxy, fun hv' ↦ absurd hv' hv⟩
  choose p hp1 hp2 using hpair
  refine ⟨⟨fun v ↦ (p v).1, hgood.mono fun v hv ↦ (hp2 v hv).1⟩,
    ⟨fun v ↦ (p v).2, hgood.mono fun v hv ↦ (hp2 v hv).2⟩, FiniteAdeleRing.ext F fun v ↦ ?_⟩
  change (algebraMap F 𝔸ᶠ[𝓞 F, F] D.a) v * (p v).1 ^ 2 + (algebraMap F 𝔸ᶠ[𝓞 F, F] D.b) v * (p v).2 ^ 2 = 1
  rw [FiniteAdeleRing.algebraMap_apply, FiniteAdeleRing.algebraMap_apply]; exact hp1 v

/-- Existence of a finite-adelic splitting isomorphism `Dˣ(𝔸_F^f) ≃* GL₂(𝔸_F^f)` whenever
`D.ramFinPlaces = ∅`. -/
theorem exists_adelicSplitIso (D : QuatAlg F) (hfin : D.ramFinPlaces = ∅) :
    Nonempty (AdelicSplitIso D) := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨x, y, hxy⟩ := exists_adelic_conic D hfin
  let a : 𝔸ᶠ[𝓞 F, F] := algebraMap F 𝔸ᶠ[𝓞 F, F] D.a
  let b : 𝔸ᶠ[𝓞 F, F] := algebraMap F 𝔸ᶠ[𝓞 F, F] D.b
  have hxy' : a * x ^ 2 + b * y ^ 2 = 1 := hxy
  let ua := (D.ha.isUnit.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).unit
  let ub := (D.hb.isUnit.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).unit
  let u2 := (New.isUnit_natCast_finAdele (E := F) two_ne_zero).unit
  let half : 𝔸ᶠ[𝓞 F, F] := (u2⁻¹ : (𝔸ᶠ[𝓞 F, F])ˣ)
  let inv_ab : 𝔸ᶠ[𝓞 F, F] := ((ua * ub)⁻¹ : (𝔸ᶠ[𝓞 F, F])ˣ)
  have hu2 : (2 : 𝔸ᶠ[𝓞 F, F]) * half = 1 := by rw [← Nat.cast_ofNat]; exact u2.mul_inv
  have hab : a * b * inv_ab = 1 := by
    change (ua : 𝔸ᶠ[𝓞 F, F]) * (ub : 𝔸ᶠ[𝓞 F, F]) * inv_ab = 1
    rw [← Units.val_mul]; exact (ua * ub).mul_inv
  have hcv (c : F) (v : New.FinPlace F) :
      New.evalAt v (algebraMap F 𝔸ᶠ[𝓞 F, F] c) = algebraMap F (New.LocField v) c :=
    FiniteAdeleRing.algebraMap_apply (𝓞 F) F c v
  have hxy_v (v : New.FinPlace F) : algebraMap F (New.LocField v) D.a * (New.evalAt v x) ^ 2 +
      algebraMap F (New.LocField v) D.b * (New.evalAt v y) ^ 2 = 1 := by
    have h := congrArg (New.evalAt v) hxy
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_one, hcv D.a v, hcv D.b v] at h
  let φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) := fun v ↦
    quatSplitOfConic ((map_ne_zero _).mpr D.ha) ((map_ne_zero _).mpr D.hb) (hxy_v v)
  let evalRing (v : New.FinPlace F) : D.AdelicRing →+* D.atFinPlace v := quatMap (New.evalAt v)
  let toF (q : D.AdelicRing) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    !![q.re + a * x * q.imI + b * y * q.imJ, a * b * (-y * q.imI + x * q.imJ + q.imK);
      -y * q.imI + x * q.imJ - q.imK, q.re - a * x * q.imI - b * y * q.imJ]
  let invF (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) : D.AdelicRing :=
    let u := (M 0 0 - M 1 1) * half
    let w := (M 0 1 * inv_ab + M 1 0) * half
    ⟨(M 0 0 + M 1 1) * half, x * u - b * y * w, y * u + a * x * w, (M 0 1 * inv_ab - M 1 0) * half⟩
  have htoF_v (v : New.FinPlace F) (q : D.AdelicRing) : (toF q).map (New.evalAt v) = φ v (evalRing v q) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, toF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;> rfl
  let eRing : D.AdelicRing ≃+* Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    { toFun := toF
      invFun := invF
      left_inv q := by
        have hu_eq : (toF q 0 0 - toF q 1 1) * half = a * x * q.imI + b * y * q.imJ := by
          dsimp [toF]; linear_combination (a * x * q.imI + b * y * q.imJ) * hu2
        have hw_eq : (toF q 0 1 * inv_ab + toF q 1 0) * half = -y * q.imI + x * q.imJ := by
          dsimp [toF]; linear_combination (-y * q.imI + x * q.imJ + q.imK) * half * hab + (-y * q.imI + x * q.imJ) * hu2
        refine QuaternionAlgebra.ext (by dsimp [toF, invF]; linear_combination q.re * hu2)
          (by dsimp [invF]; rw [hu_eq, hw_eq]; linear_combination q.imI * hxy')
          (by dsimp [invF]; rw [hu_eq, hw_eq]; linear_combination q.imJ * hxy')
          (by dsimp [toF, invF]; linear_combination (-y * q.imI + x * q.imJ + q.imK) * half * hab + q.imK * hu2)
      right_inv M := Matrix.ext fun i j ↦ by
        let u := (M 0 0 - M 1 1) * half; let w := (M 0 1 * inv_ab + M 1 0) * half
        fin_cases i <;> fin_cases j <;> dsimp [toF, invF]
        · linear_combination u * hxy' + M 0 0 * hu2
        · linear_combination a * b * w * hxy' + a * b * M 0 1 * inv_ab * hu2 + M 0 1 * hab
        · linear_combination w * hxy' + M 1 0 * hu2
        · linear_combination -u * hxy' + M 1 1 * hu2
      map_mul' p q := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
        change ((toF (p * q)).map (New.evalAt v)) i j = ((toF p).map (New.evalAt v) * (toF q).map (New.evalAt v)) i j
        rw [htoF_v, map_mul, map_mul, ← htoF_v, ← htoF_v]
      map_add' p q := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
        change ((toF (p + q)).map (New.evalAt v)) i j = ((toF p).map (New.evalAt v) + (toF q).map (New.evalAt v)) i j
        rw [htoF_v, map_add, map_add, ← htoF_v, ← htoF_v] }
  have hc (i : Fin 4) : Continuous fun q : D.AdelicRing ↦ QuaternionAlgebra.equivTuple a 0 b q i :=
    (continuous_apply i).comp continuous_induced_dom
  have hre : Continuous fun q : D.AdelicRing ↦ q.re := hc 0; have himI : Continuous fun q : D.AdelicRing ↦ q.imI := hc 1
  have himJ : Continuous fun q : D.AdelicRing ↦ q.imJ := hc 2; have himK : Continuous fun q : D.AdelicRing ↦ q.imK := hc 3
  have hcont_to : Continuous toF := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [toF] <;> fun_prop
  have hcont_inv : Continuous invF := by
    rw [continuous_induced_rng]; refine continuous_pi fun i ↦ ?_; fin_cases i <;> dsimp [invF] <;> fun_prop
  refine ⟨⟨Units.mapEquiv eRing.toMulEquiv, φ, fun v g ↦ Units.ext (htoF_v v g.val), fun g ↦ ?_, ?_⟩⟩
  · apply Units.ext; change Matrix.det (toF g.val) = quatNrd g.val
    have hn : quatNrd g.val = g.val.re ^ 2 - a * g.val.imI ^ 2 - b * g.val.imJ ^ 2 + a * b * g.val.imK ^ 2 := by
      simp [quatNrd, a, b]; ring
    dsimp [toF]; rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, hn]
    linear_combination -(a * g.val.imI ^ 2 + b * g.val.imJ ^ 2) * hxy'
  · rw [isHomeomorph_iff_exists_inverse]
    exact ⟨Continuous.units_map _ hcont_to, Units.map eRing.symm.toMonoidHom,
      fun _ ↦ Units.ext (eRing.left_inv _), fun _ ↦ Units.ext (eRing.right_inv _),
      Continuous.units_map _ hcont_inv⟩

theorem gl2ConvOp_mem_cuspFormsChar {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    gl2ConvOp (K1 𝔫) φ f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := by
  have hfin (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      gl2ConvOp (K1 𝔫) φ f z g = ∑ q ∈ hφ.2.2.toFinset, φ q.out * f z (g * q.out) :=
    tsum_eq_sum fun q hq ↦ by simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
  have hsum : gl2ConvOp (K1 𝔫) φ f = ∑ q ∈ hφ.2.2.toFinset, φ q.out • rightTranslate q.out f := by
    ext z g; simp [hfin, Finset.sum_apply, rightTranslate]
  have hmem (S : Submodule ℂ (AdelicFn F))
      (hS : ∀ q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫, rightTranslate q.out f ∈ S) :
      gl2ConvOp (K1 𝔫) φ f ∈ S := by
    rw [hsum]; exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hS q)
  have haut : gl2ConvOp (K1 𝔫) φ f ∈ automorphicSubmodule (k : ℤ) := hmem _ fun q ↦ by
    rw [mem_automorphicSubmodule_iff]; intro γ hγ x
    simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 γ hγ (x * q.out)
  have hinv : gl2ConvOp (K1 𝔫) φ f ∈ invariantSubmodule (K1 𝔫) := by
    rw [mem_invariantSubmodule_iff]; intro u hu z g; simp only [gl2ConvOp]
    refine (tsum_congr fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦ ?_).trans
      (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K1 𝔫))
        (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦ φ q.out * f z (g * q.out)))
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (u * q.out)
    have hmk : (QuotientGroup.mk (s := K1 𝔫) (u * q.out) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) =
        (⟨u, hu⟩ : K1 𝔫) • q := by
      change (⟨u, hu⟩ : K1 𝔫) • (QuotientGroup.mk (s := K1 𝔫) q.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) = _
      rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K1 𝔫) q).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = u * q.out * k₀ := by
      simpa [MulAction.toPerm_apply, hmk] using hk₀
    rw [hout, hφ.2.1 k₀ k₀.2, hφ.1 u hu, show g * (u * q.out * k₀) = (g * u * q.out) * k₀ by group,
      mem_invariantSubmodule_iff.mp hf.1.1.1.1.2 k₀ k₀.2]
  have hchar : gl2ConvOp (K1 𝔫) φ f ∈ ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      LinearMap.ker (diamond 𝔫 𝔞 - (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • LinearMap.id) := by
    refine (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_
    have hfa := (Submodule.mem_iInf _).1 hf.1.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa ⊢
    have hcomm (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        diamond 𝔫 𝔞 (rightTranslate q f) = rightTranslate q (diamond 𝔫 𝔞 f) := by
      ext z g
      have hsc : scalarGL (primeToIdele 𝔫 𝔞) * q = q * scalarGL (primeToIdele 𝔫 𝔞) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, mul_comm]
      simp [diamond, rightTranslate, mul_assoc, hsc]
    rw [hsum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, hcomm, hfa, map_smul, smul_comm]
  exact ⟨⟨⟨⟨⟨haut, hinv⟩, hmem _ fun q g ↦ hf.1.1.1.2 _⟩, hmem _ fun q g ↦ hf.1.1.2 _⟩, hchar⟩, hmem _ fun q g ↦ hf.2 _⟩

theorem isQuatTestFn_pullback (D : QuatAlg F) (e : AdelicSplitIso D) (k : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    IsQuatTestFn D (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hnrd_one {u : D.QuatAdelic} (hu : u ∈ D.K1Quat e 𝔫) : finIdeleNorm (D.adelicNrd u) = 1 := by
    have hdet : D.adelicNrd u ∈ integralUnits (𝓞 F) F := by
      rw [← e.map_nrd, ← det_K1 𝔫]; exact Subgroup.mem_map_of_mem _ hu
    rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker] at hdet
    simp [finIdeleNorm, hdet]
  refine ⟨fun u hu g ↦ by simp only [pullbackQuatTestFn, map_mul, finIdeleNorm_mul, hnrd_one hu, one_mul, hφ.1 (e.toMulEquiv u) hu _],
    fun u hu g ↦ by simp only [pullbackQuatTestFn, map_mul, finIdeleNorm_mul, hnrd_one hu, mul_one, hφ.2.1 (e.toMulEquiv u) hu _], ?_⟩
  let ι : D.QuatAdelic ⧸ D.K1Quat e 𝔫 → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 :=
    fun q ↦ QuotientGroup.mk (e.toMulEquiv q.out)
  have hι_inj : Function.Injective ι := fun q₁ q₂ h ↦ by
    have h' : (e.toMulEquiv q₁.out)⁻¹ * e.toMulEquiv q₂.out ∈ K1 𝔫 := QuotientGroup.eq.mp h
    rw [← map_inv, ← map_mul] at h'
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr h' :
      (q₁.out : D.QuatAdelic ⧸ D.K1Quat e 𝔫) = q₂.out)
  refine (hφ.2.2.preimage hι_inj.injOn).subset fun q hq ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (e.toMulEquiv q.out)
  have hk₀' : ((ι q).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = e.toMulEquiv q.out * k₀ := by simpa [ι] using hk₀
  change φ (ι q).out ≠ 0
  rw [hk₀', hφ.2.1 k₀ k₀.2]
  exact fun h0 ↦ hq (by simp [pullbackQuatTestFn, h0])

theorem quatConvOp_pullback_mem_definiteQuatFormsChar (D : QuatAlg F) (e : AdelicSplitIso D)
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar D e k 𝔫 ψ) :
    quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ) f ∈
      DefiniteQuatFormsChar D e k 𝔫 ψ := by
  have htest := isQuatTestFn_pullback D e k 𝔫 hφ
  refine ⟨quatConvOp_mem_definiteQuatForms D (QuatWeight.parallel k) (D.K1Quat e 𝔫) htest hf.1,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have hfa := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa ⊢
  let z := e.toMulEquiv.symm (scalarGL (primeToIdele 𝔫 𝔞))
  have hz_comm (q : D.QuatAdelic) : q * z = z * q := e.toMulEquiv.injective <| by
    simp only [map_mul, MulEquiv.apply_symm_apply, z]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, mul_comm]
  have hcomm : quatRightTranslate z (quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫)
      (pullbackQuatTestFn D e k φ) f) = quatConvOp D (QuatWeight.parallel k) (D.K1Quat e 𝔫)
      (pullbackQuatTestFn D e k φ) (quatRightTranslate z f) := by
    ext g idx; simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, quatConvOp]
    simp_rw [fun q : D.QuatAdelic ⧸ D.K1Quat e 𝔫 ↦ show (g * z) * q.out = (g * q.out) * z by
      rw [mul_assoc, ← hz_comm, ← mul_assoc]]
  change quatRightTranslate z _ = _; rw [hcomm, hfa]
  exact (quatConvLin D (QuatWeight.parallel k) (D.K1Quat e 𝔫) htest).map_smul _ f

end Lib.HilbertGalois
