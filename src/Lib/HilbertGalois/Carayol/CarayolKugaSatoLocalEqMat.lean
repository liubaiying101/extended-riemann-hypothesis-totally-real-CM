module

public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Carayol Morita Local-Equation Matrix Units: Higher-Power Matrix Units & Prime-Power Split

1. `comp_quatAct_eq_zero_of_memQuatOrderIdeal_ideal`: `I · 𝒪` kills points annihilated by `I`.
2. `CarayolLocalMatrixUnitsPow` & `exists_carayol_localMatrixUnitsPow`: lifts `M₂(𝔽_u)` matrix
   units modulo `u^K · 𝒪` with local entry congruence `Valued.v (φ (q_{ij}) - E_{ij}) < 1`.
3. `carayol_prime_pow_idem_split`: Dedekind-domain primary split of `(p^N)` at `u ∣ p` in `𝓞 F`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix IsLocalRing
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section HigherPowerMatrixUnits

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- An element of `I · 𝒪` acts as zero on any point killed by `I : Ideal (𝓞 F)`. -/
lemma comp_quatAct_eq_zero_of_memQuatOrderIdeal_ideal {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    {I : Ideal (𝓞 F)} {S : Scheme.{0}} {A T : Over S} [New.AddObj A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A] (quatAct : 𝒪.carrier → (A ⟶ A))
    (hquat_lin : ∀ q, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q))
    (hquat_add : ∀ q₁ q₂, quatAct (q₁ + q₂) = quatAct q₁ + quatAct q₂)
    (hquat_mul : ∀ q₁ q₂, quatAct (q₁ * q₂) = quatAct q₂ ≫ quatAct q₁)
    (hquat_int : ∀ a : 𝓞 F, quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • 𝟙 A)
    {y : T ⟶ A} (hy : ∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • y = 0)
    {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 I q) : y ≫ quatAct q = 0 := by
  let f : 𝒪.carrier →+ (T ⟶ A) :=
    AddMonoidHom.mk' (fun r ↦ y ≫ quatAct r) fun r₁ r₂ ↦ by rw [hquat_add, AddMonObj.comp_add]
  obtain ⟨s, hs_mem, rfl⟩ := hq; change f (∑ p ∈ s, _) = 0; rw [map_sum]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have := hquat_lin p.2; change y ≫ quatAct (_ * p.2) = 0
    rw [hquat_mul, ← Category.assoc, hquat_int, New.ModuleObj.comp_smul, Category.comp_id,
      ← New.IsLinear.smul_comp, hy p.1 (hs_mem p hp), AddMonObj.zero_comp]

/-- Lifted `M₂` matrix units `q₁₁, q₁₂, q₂₁, q₂₂ ∈ 𝒪.carrier` modulo `u^K · 𝒪`. -/
structure CarayolLocalMatrixUnitsPow {D : QuatAlg F} (𝒪 : D.QuatOrder) (u : New.FinPlace F)
    (K : ℕ) where
  q₁₁ : 𝒪.carrier
  q₁₂ : 𝒪.carrier
  q₂₁ : 𝒪.carrier
  q₂₂ : 𝒪.carrier
  idem₁₁ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₁₁ * q₁₁ - q₁₁)
  idem₂₂ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₂₂ * q₂₂ - q₂₂)
  sum_one : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₁₁ + q₂₂ - 1)
  orth₁₂ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₁₁ * q₂₂)
  orth₂₁ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₂₂ * q₁₁)
  mul₁₂₂₁ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₁₂ * q₂₁ - q₁₁)
  mul₂₁₁₂ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₂₁ * q₁₂ - q₂₂)
  mul₁₁₁₂ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₁₁ * q₁₂ - q₁₂)
  mul₂₁₁₁ : MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q₂₁ * q₁₁ - q₂₁)

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma memQuatOrderIdeal_mono {D : QuatAlg F} {𝒪 : D.QuatOrder} {I J : Ideal (𝓞 F)}
    (hIJ : I ≤ J) {x : 𝒪.carrier} (hx : MemQuatOrderIdeal 𝒪 I x) :
    MemQuatOrderIdeal 𝒪 J x :=
  let ⟨s, hs, hx⟩ := hx; ⟨s, fun p hp ↦ hIJ (hs p hp), hx⟩

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- Coerce higher-power matrix units (`K ≥ 1`) to mod-`u` matrix units. -/
def CarayolLocalMatrixUnitsPow.toLocalMatrixUnits {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {u : New.FinPlace F} {K : ℕ} (U : CarayolLocalMatrixUnitsPow 𝒪 u K) (hK : 1 ≤ K) :
    CarayolLocalMatrixUnits 𝒪 u where
  q₁₁ := U.q₁₁
  q₁₂ := U.q₁₂
  q₂₁ := U.q₂₁
  q₂₂ := U.q₂₂
  idem₁₁ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.idem₁₁
  idem₂₂ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.idem₂₂
  sum_one := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.sum_one
  orth₁₂ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.orth₁₂
  orth₂₁ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.orth₂₁
  mul₁₂₂₁ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.mul₁₂₂₁
  mul₂₁₁₂ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.mul₂₁₁₂
  mul₁₁₁₂ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.mul₁₁₁₂
  mul₂₁₁₁ := memQuatOrderIdeal_mono (Ideal.pow_le_self (by omega)) U.mul₂₁₁₁

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma localOrder_subset_span_fg' {D : QuatAlg F} (𝒪 : D.QuatOrder) {s : Finset D.Carrier}
    (hs_mem : ∀ y ∈ s, y ∈ 𝒪.carrier)
    (hs_span : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier))
    (u : New.FinPlace F) {z : D.atFinPlace u} (hz : z ∈ D.localOrder 𝒪 u) :
    ∃ a : s → New.LocInt u, z =
      ∑ y : s, (a y : New.LocField u) • quatMap (algebraMap F (New.LocField u)) (y : D.Carrier) := by
  let ιu := algebraMap F (New.LocField u)
  let ofInt (c : 𝓞 F) : New.LocInt u := ⟨ιu (c : F), New.mem_Ô.mp (New.coe_mem_Ô c) u⟩
  have hq (x : D.Carrier) (hx : x ∈ 𝒪.carrier) :
      ∃ a : s → New.LocInt u, quatMap ιu x = ∑ y : s, (a y : New.LocField u) • quatMap ιu (y : D.Carrier) :=
    let ⟨c, hc⟩ := hs_span x hx
    ⟨fun y ↦ ofInt (c y), by rw [hc, map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ext <;> simp [quatMap, ofInt, Algebra.smul_def]⟩
  let R : Subring (D.atFinPlace u) :=
    { carrier := {w | ∃ a : s → New.LocInt u, w = ∑ y : s, (a y : New.LocField u) • quatMap ιu (y : D.Carrier)}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := by simpa using hq 1 𝒪.carrier.one_mem
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb, ← Finset.sum_add_distrib, add_smul]⟩
      neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by simp [ha, ← Finset.sum_neg_distrib, neg_smul]⟩
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        choose c hc using fun p : s × s ↦ hq (p.1 * p.2) (𝒪.carrier.mul_mem (hs_mem _ p.1.2) (hs_mem _ p.2.2))
        refine ⟨fun y ↦ ∑ p : s × s, a p.1 * b p.2 * c p y, ?_⟩
        rw [ha, hb, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
        rw [show (∑ y₁ : s, ∑ y₂ : s, (a y₁ : New.LocField u) • ((b y₂ : New.LocField u) • quatMap ιu (y₁.1 * y₂.1))) =
            ∑ p : s × s, (a p.1 : New.LocField u) • ((b p.2 : New.LocField u) • (∑ y : s, (c p y : New.LocField u) • quatMap ιu (y : D.Carrier))) from by
          rw [← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p]]
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ by simp_rw [← Finset.sum_smul]; congr 1; push_cast; simp only [mul_assoc] }
  exact (Subring.closure_le.mpr (by
    rintro w (⟨r, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨c, hc⟩ := hq 1 𝒪.carrier.one_mem
      exact ⟨fun y ↦ r * c y, by
        rw [Function.comp_apply, show algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap (New.LocInt u) (New.LocField u) r) =
          (r : New.LocField u) • (1 : D.atFinPlace u) from by rw [Algebra.smul_def, mul_one]; rfl, ← map_one (quatMap ιu), hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul]; rfl⟩
    · exact hq x hx) : D.localOrder 𝒪 u ≤ R) hz

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma memQuatOrderIdeal_pow_of_quatMap_eq_smul {D : QuatAlg F} (𝒪 : D.QuatOrder)
    (u : New.FinPlace F) (K : ℕ) {z : 𝒪.carrier} {π : 𝓞 F} (hπ : π ∈ u.asIdeal ^ K) (hπ0 : π ≠ 0)
    {w : D.atFinPlace u} (hw : w ∈ D.localOrder 𝒪 u)
    (hz : quatMap (algebraMap F (New.LocField u)) (z : D.Carrier) = (π : New.LocField u) • w) :
    MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) z := by
  classical
  let ιu := algebraMap F (New.LocField u)
  let Ru := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F u
  let _ : Module Ru D.Carrier := Module.compHom D.Carrier (algebraMap Ru F)
  let _ : IsScalarTower Ru F D.Carrier := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg; let N : Submodule Ru D.Carrier := Submodule.span Ru (s : Set D.Carrier)
  have h_in_Ru {x : F} (hx : u.valuation F x ≤ 1) : x ∈ Ru := by
    change x ∈ (Ru : Set F); rw [show Ru = (u.valuation F).valuationSubring from u.valuationSubringAtPrime_eq_valuationSubring]; exact hx
  have h𝒪_N : ∀ x ∈ 𝒪.carrier, x ∈ N := fun x hx ↦ let ⟨c, hc⟩ := hs_span x hx
    hc ▸ Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem N ⟨(c y : F), h_in_Ru (u.valuation_le_one (c y))⟩ (Submodule.subset_span y.2)
  have _ : Module.Finite Ru N := Module.Finite.span_of_finite Ru s.finite_toSet
  have _ : Module.Flat Ru N := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (eq_bot_iff.mpr fun ⟨x, _⟩ ⟨a, ha⟩ ↦ by
    have ha0 : (a.1 : F) • x = 0 := congrArg Subtype.val ha
    exact Subtype.ext ((smul_eq_zero.mp ha0).resolve_left (by exact_mod_cast nonZeroDivisors.ne_zero a.2)))
  have _ : Module.Free Ru N := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis Ru N; let ι := Module.Free.ChooseBasisIndex Ru N
  have h_li : LinearIndependent F (fun i : ι ↦ (b i : D.Carrier)) := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    obtain ⟨n, hn, hmem⟩ := New.exists_forall_mul_mem_Ô (fun j : ι ↦ algebraMap F (New.𝔸f F) (c j))
    let r (j : ι) : Ru := let cj : 𝓞 F := ⟨(n : F) * c j, New.algebraMap_mem_Ô.mp (by simpa [map_mul, map_natCast] using hmem j)⟩; ⟨(n : F) * c j, h_in_Ru (u.valuation_le_one cj)⟩
    have h_sum : ∑ j : ι, r j • b j = 0 := Subtype.ext <| by rw [Submodule.coe_sum]; change ∑ j : ι, ((n : F) * c j) • (b j : D.Carrier) = 0; simp_rw [← smul_smul, ← Finset.smul_sum, hc, smul_zero]
    exact (mul_eq_zero.mp (congrArg Subtype.val (Fintype.linearIndependent_iff.mp b.linearIndependent r h_sum i))).resolve_left (Nat.cast_ne_zero.mpr hn)
  have h_span : ⊤ ≤ Submodule.span F (Set.range fun i : ι ↦ (b i : D.Carrier)) := by
    rw [← 𝒪.span_eq_top, Submodule.span_le]; intro x hx
    rw [← show (∑ i : ι, ((b.repr ⟨x, h𝒪_N x hx⟩ i : Ru) : F) • (b i : D.Carrier)) = x from by have h := congrArg Subtype.val (b.sum_repr ⟨x, h𝒪_N x hx⟩); rwa [Submodule.coe_sum] at h]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bF : Module.Basis ι F D.Carrier := Module.Basis.mk h_li h_span
  have hbF (j : ι) : (b j : D.Carrier) = bF j := (congrFun (Module.Basis.coe_mk h_li h_span) j).symm
  let q : D.Carrier := (π : F)⁻¹ • (z : D.Carrier); have hπF : (π : F) ≠ 0 := by exact_mod_cast hπ0
  have hq_loc : quatMap ιu q = w := by
    rw [show (π : New.LocField u) = ιu (π : F) from (IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField u) π).symm] at hz
    have h1 := congrArg (fun t : D.atFinPlace u ↦ (ιu (π : F))⁻¹ • t) hz
    rwa [show (ιu (π : F))⁻¹ • quatMap ιu (z : D.Carrier) = quatMap ιu q from by ext <;> simp [q, quatMap], smul_smul, inv_mul_cancel₀ ((map_ne_zero_iff ιu ιu.injective).mpr hπF), one_smul] at h1
  obtain ⟨a, ha⟩ := localOrder_subset_span_fg' 𝒪 hs_mem hs_span u hw
  have hq_N : q ∈ N := by
    have hcoord_mem (i : ι) : bF.repr q i ∈ Ru := by
      let g := bF.coord i
      let gu : D.atFinPlace u →ₗ[New.LocField u] New.LocField u :=
        { toFun := fun v ↦ v.re * ιu (g ⟨1, 0, 0, 0⟩) + v.imI * ιu (g ⟨0, 1, 0, 0⟩) + v.imJ * ιu (g ⟨0, 0, 1, 0⟩) + v.imK * ιu (g ⟨0, 0, 0, 1⟩)
          map_add' := fun v₁ v₂ ↦ by change (v₁.re + v₂.re) * _ + (v₁.imI + v₂.imI) * _ + (v₁.imJ + v₂.imJ) * _ + (v₁.imK + v₂.imK) * _ = _; ring
          map_smul' := fun c v ↦ by change (c * v.re) * _ + (c * v.imI) * _ + (c * v.imJ) * _ + (c * v.imK) * _ = _; simp only [RingHom.id_apply]; ring }
      have hgu (x : D.Carrier) : gu (quatMap ιu x) = ιu (g x) := by
        have hgx := congrArg g (show x = x.re • ⟨1, 0, 0, 0⟩ + x.imI • ⟨0, 1, 0, 0⟩ + x.imJ • ⟨0, 0, 1, 0⟩ + x.imK • ⟨0, 0, 0, 1⟩ by ext <;> simp); simp only [map_add, map_smul, smul_eq_mul] at hgx
        simp only [gu, LinearMap.coe_mk, AddHom.coe_mk, quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hgx, map_add, map_mul]
      have h_locInt : ιu (bF.repr q i) ∈ New.LocInt u := by
        rw [show ιu (bF.repr q i) = ∑ y : s, (a y : New.LocField u) * ιu (g y.1) from by rw [show bF.repr q i = g q from rfl, ← hgu q, hq_loc, ha, map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, smul_eq_mul, hgu]]
        refine (New.LocInt u).sum_mem fun y _ ↦ mul_mem (a y).2 ?_
        have hyN : (y : D.Carrier) ∈ N := Submodule.subset_span y.2
        have hgy : g (y : D.Carrier) = ((b.repr ⟨y.1, hyN⟩ i : Ru) : F) := by
          conv_lhs => rw [show (y : D.Carrier) = ∑ j : ι, ((b.repr ⟨y.1, hyN⟩ j : Ru) : F) • bF j from by
            have h := congrArg Subtype.val (b.sum_repr ⟨y.1, hyN⟩); rw [Submodule.coe_sum] at h
            change (∑ j : ι, ((b.repr ⟨y.1, hyN⟩ j : Ru) : F) • (b j : D.Carrier)) = y.1 at h; simp_rw [hbF] at h; exact h.symm]
          rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ by rw [map_smul, bF.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj.symm, smul_zero])
            (fun h ↦ absurd (Finset.mem_univ i) h), map_smul, bF.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        change _ ∈ New.LocInt u; rw [hgy, New.mem_LocInt, New.v_algebraMap_eq_valuation]; exact u.valuationSubringAtPrime_le_valuation (b.repr ⟨y.1, hyN⟩ i).2
      exact h_in_Ru (by rw [← New.v_algebraMap_eq_valuation (bF.repr q i)]; exact New.mem_LocInt.mp h_locInt)
    exact (show (∑ i : ι, (⟨bF.repr q i, hcoord_mem i⟩ : Ru) • b i : N).val = q from by rw [Submodule.coe_sum]; change ∑ i : ι, (bF.repr q i) • (b i : D.Carrier) = q; simp_rw [hbF]; exact bF.sum_repr q) ▸
      (∑ i : ι, (⟨bF.repr q i, hcoord_mem i⟩ : Ru) • b i).2
  obtain ⟨r, _, hr_sum⟩ := Submodule.mem_span_finset.mp hq_N
  choose n d hnd using fun y : s ↦ u.exists_primeCompl_mul_eq_of_integer (r y : F) (u.valuationSubringAtPrime_le_valuation (r y).2)
  let D₀ : 𝓞 F := ∏ y : s, (d y : 𝓞 F)
  have hD₀_mem : (D₀ : F) • q ∈ 𝒪.carrier := by
    rw [show (D₀ : F) • q = ∑ y : s, algebraMap F D.Carrier ((n y * ∏ w ∈ Finset.univ.erase y, (d w : 𝓞 F) : 𝓞 F) : F) * y.1 from by
      rw [← hr_sum, Finset.smul_sum, ← Finset.sum_coe_sort s]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Algebra.smul_def]; change (D₀ : F) • ((r y.1 : F) • y.1) = _; rw [smul_smul]; congr 1
      have hprod : D₀ = (d y : 𝓞 F) * ∏ w ∈ Finset.univ.erase y, (d w : 𝓞 F) := (Finset.mul_prod_erase Finset.univ (fun w : s ↦ (d w : 𝓞 F)) (Finset.mem_univ y)).symm
      rw [hprod]; push_cast; rw [mul_comm ((d y : 𝓞 F) : F), mul_assoc, mul_comm _ (r y : F), hnd y]; ring]
    exact 𝒪.carrier.sum_mem fun y _ ↦ 𝒪.carrier.mul_mem (𝒪.int_mem _) (hs_mem y.1 y.2)
  let w' : 𝒪.carrier := ⟨(D₀ : F) • q, hD₀_mem⟩
  have hcop1 : Ideal.span {D₀} ⊔ u.asIdeal = ⊤ := by_contra fun hne ↦ u.asIdeal.primeCompl.prod_mem (fun y _ ↦ (d y).2) <|
    ((IsDedekindDomain.HeightOneSpectrum.isMaximal u).eq_of_le hne le_sup_right) ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hcop : Ideal.span {D₀} ⊔ u.asIdeal ^ K = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hcop1).pow_right (n := K))
  obtain ⟨c₁, hc₁, p, hp, h1⟩ := Submodule.mem_sup.mp (hcop.ge Submodule.mem_top); obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc₁
  let w₁ : 𝒪.carrier := ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ * w'
  have hz_decomp : z = ⟨algebraMap F D.Carrier (π : F), 𝒪.int_mem π⟩ * w₁ + ⟨algebraMap F D.Carrier (p : F), 𝒪.int_mem p⟩ * z := Subtype.ext <| by
    have h1F : (a : F) * (D₀ : F) + (p : F) = 1 := by exact_mod_cast (by rwa [mul_comm] at h1 : a * D₀ + p = 1)
    have hp' : (D₀ : F) • (z : D.Carrier) = (π : F) • (w' : D.Carrier) := by rw [Algebra.smul_def, Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, smul_comm, smul_inv_smul₀ hπF]
    calc (z : D.Carrier) = ((a : F) * (D₀ : F) + (p : F)) • (z : D.Carrier) := by rw [h1F, one_smul]
      _ = (π : F) • ((a : F) • (w' : D.Carrier)) + (p : F) • (z : D.Carrier) := by rw [add_smul, mul_smul, hp', smul_comm]
      _ = _ := by simp only [w₁, Subring.coe_add, Subring.coe_mul, ← Algebra.smul_def]
  by_cases hpp : π = p
  · subst hpp; exact ⟨{(π, w₁ + z)}, fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hπ, by rw [Finset.sum_singleton, mul_add]; exact hz_decomp⟩
  · refine ⟨{(π, w₁), (p, z)}, fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ hπ) (fun hq' ↦ (Finset.mem_singleton.mp hq') ▸ hp), ?_⟩
    rw [Finset.sum_pair (fun h ↦ hpp (congrArg Prod.fst h))]; exact hz_decomp

/-- Lifted matrix units modulo `u^K · 𝒪` (`K ≥ 1`) with local entry congruence mod `ϖ_u`. -/
theorem exists_carayol_localMatrixUnitsPow {D : QuatAlg F} (𝒪 : D.QuatOrder) (u : New.FinPlace F)
    {K : ℕ} (hK : 1 ≤ K)
    (φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hmax : ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
        M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x) :
    ∃ U : CarayolLocalMatrixUnitsPow 𝒪 u K,
      (∀ r c : Fin 2, Valued.v (φ (quatMap (algebraMap F (New.LocField u)) (U.q₁₁ : D.Carrier)) r c -
        (if r = 0 ∧ c = 0 then 1 else 0)) < 1) ∧
      (∀ r c : Fin 2, Valued.v (φ (quatMap (algebraMap F (New.LocField u)) (U.q₁₂ : D.Carrier)) r c -
        (if r = 0 ∧ c = 1 then 1 else 0)) < 1) ∧
      (∀ r c : Fin 2, Valued.v (φ (quatMap (algebraMap F (New.LocField u)) (U.q₂₁ : D.Carrier)) r c -
        (if r = 1 ∧ c = 0 then 1 else 0)) < 1) ∧
      (∀ r c : Fin 2, Valued.v (φ (quatMap (algebraMap F (New.LocField u)) (U.q₂₂ : D.Carrier)) r c -
        (if r = 1 ∧ c = 1 then 1 else 0)) < 1) := by
  let _ := ‹NumberField.IsTotallyReal F›; let _ := ‹Algebra F New.Ω›
  obtain ⟨π₀, hπ₀, hπ₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
  let π : 𝓞 F := π₀ ^ K
  have hπ : π ∈ u.asIdeal ^ K := Ideal.pow_mem_pow hπ₀ K
  have hπ0 : π ≠ 0 := pow_ne_zero K hπ₀0
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg; let ιu := algebraMap F (New.LocField u)
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) (New.LocInt u) :=
    Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0
  let e (i j : Fin 2) : D.atFinPlace u := φ.symm ((E i j).map (algebraMap (New.LocInt u) (New.LocField u)))
  have he_mem (i j : Fin 2) : e i j ∈ D.localOrder 𝒪 u := (hmax (e i j)).mpr ⟨E i j, by simp [e]⟩
  have h_approx (x : D.atFinPlace u) (hx : x ∈ D.localOrder 𝒪 u) :
      ∃ q : 𝒪.carrier, ∃ δ ∈ D.localOrder 𝒪 u, quatMap ιu (q : D.Carrier) = x + (π : New.LocField u) • δ := by
    obtain ⟨a, ha⟩ := localOrder_subset_span_fg' 𝒪 hs_mem hs_span u hx
    have h_comp (y : s) : ∃ b : 𝓞 F, ∃ d : New.LocInt u, ιu (b : F) = (a y : New.LocField u) + ιu (π : F) * (d : New.LocField u) := by
      let xa : New.Ô F := ⟨New.singleAdele u (a y : New.LocField u), New.mem_Ô.mpr fun w ↦ by
        classical exact if hw : w = u then by subst hw; simpa using New.mem_LocInt.mp (a y).2 else by simp [New.singleAdele_of_ne hw]⟩
      obtain ⟨b, d, hd⟩ := New.exists_dvd_algebraMap_sub hπ0 xa; have hdu := congrArg (fun t : New.Ô F ↦ New.evalAt u t.val) hd
      simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, New.coe_algebraMap_Ô, map_sub, map_mul, xa, New.evalAt_apply, New.singleAdele_same] at hdu
      exact ⟨b, ⟨d.val u, New.mem_Ô.mp d.2 u⟩, by change ιu (b : F) - (a y : New.LocField u) = ιu (π : F) * (d.val u) at hdu; linear_combination hdu⟩
    choose b d hd using h_comp
    let q : 𝒪.carrier := ∑ y : s, (⟨algebraMap F D.Carrier (b y : F), 𝒪.int_mem (b y)⟩ : 𝒪.carrier) * ⟨y.1, hs_mem y.1 y.2⟩
    have hδ_mem : (∑ y : s, (d y : New.LocField u) • quatMap ιu (y : D.Carrier)) ∈ D.localOrder 𝒪 u := (D.localOrder 𝒪 u).sum_mem fun y _ ↦ by
      rw [Algebra.smul_def]; exact (D.localOrder 𝒪 u).mul_mem (Subring.subset_closure (Or.inl ⟨d y, rfl⟩)) (Subring.subset_closure (Or.inr ⟨y.1, hs_mem y.1 y.2, rfl⟩))
    refine ⟨q, _, hδ_mem, ?_⟩
    rw [show quatMap ιu (q : D.Carrier) = ∑ y : s, ιu (b y : F) • quatMap ιu (y : D.Carrier) from by
      change ((quatMap ιu).comp 𝒪.carrier.subtype) q = _; simp only [q, map_sum, map_mul, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [Algebra.smul_def]; congr 1, ha, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hd y, show (π : New.LocField u) = ιu (π : F) from (IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField u) π).symm, add_smul, smul_smul]
  choose q δ hδ_mem hq_eq using fun i j : Fin 2 ↦ h_approx (e i j) (he_mem i j)
  let π_loc : D.atFinPlace u := algebraMap (New.LocField u) (D.atFinPlace u) (π : New.LocField u)
  have h_cong_mul {a b a' b' : D.atFinPlace u} (hb : b ∈ D.localOrder 𝒪 u) (ha' : a' ∈ D.localOrder 𝒪 u)
      (h1 : ∃ w ∈ D.localOrder 𝒪 u, a - a' = π_loc * w) (h2 : ∃ w ∈ D.localOrder 𝒪 u, b - b' = π_loc * w) :
      ∃ w ∈ D.localOrder 𝒪 u, a * b - a' * b' = π_loc * w := by
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := h1; obtain ⟨w₂, hw₂, hw₂_eq⟩ := h2
    exact ⟨w₁ * b + a' * w₂, (D.localOrder 𝒪 u).add_mem ((D.localOrder 𝒪 u).mul_mem hw₁ hb) ((D.localOrder 𝒪 u).mul_mem ha' hw₂), by
      rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') from by simp [sub_mul, mul_sub], hw₁_eq, hw₂_eq, mul_assoc,
        show a' * (π_loc * w₂) = π_loc * (a' * w₂) from by rw [← mul_assoc, ← Algebra.commutes, mul_assoc], ← mul_add]⟩
  have hq_loc (i j : Fin 2) : quatMap ιu (q i j : D.Carrier) ∈ D.localOrder 𝒪 u := Subring.subset_closure (Or.inr ⟨_, (q i j).2, rfl⟩)
  have hq_cong (i j : Fin 2) : ∃ w ∈ D.localOrder 𝒪 u, quatMap ιu (q i j : D.Carrier) - e i j = π_loc * w :=
    ⟨δ i j, hδ_mem i j, by rw [hq_eq i j, add_sub_cancel_left, ← Algebra.smul_def]⟩
  have h_id (z : 𝒪.carrier) (hz : ∃ w ∈ D.localOrder 𝒪 u, quatMap ιu (z : D.Carrier) = π_loc * w) :
      MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) z :=
    let ⟨_, hw, hzw⟩ := hz; memQuatOrderIdeal_pow_of_quatMap_eq_smul 𝒪 u K hπ hπ0 hw (by rwa [Algebra.smul_def])
  have he_mul (i j k l : Fin 2) : e i j * e k l = if j = k then e i l else 0 := by
    apply φ.injective; simp only [e, map_mul, AlgEquiv.apply_symm_apply]; ext r c
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases r <;> fin_cases c <;> simp [E, Matrix.mul_apply]
  have he_sum : e 0 0 + e 1 1 = 1 := by
    apply φ.injective; simp only [e, map_add, map_one, AlgEquiv.apply_symm_apply]; ext r c
    fin_cases r <;> fin_cases c <;> simp [E]
  have h_rel (i j k l r s' : Fin 2) (hrel : e i j * e k l = e r s') :
      MemQuatOrderIdeal 𝒪 (u.asIdeal ^ K) (q i j * q k l - q r s') := h_id _ <| by
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := h_cong_mul (hq_loc k l) (he_mem i j) (hq_cong i j) (hq_cong k l)
    obtain ⟨w₂, hw₂, hw₂_eq⟩ := hq_cong r s'
    exact ⟨w₁ - w₂, (D.localOrder 𝒪 u).sub_mem hw₁ hw₂, by
      simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul]
      rw [mul_sub, ← hw₁_eq, ← hw₂_eq, hrel]; abel⟩
  have hv_π : Valued.v (π : New.LocField u) < 1 := by
    have hv₀ : Valued.v (algebraMap F (New.LocField u) (π₀ : F)) < 1 := by
      rw [New.v_algebraMap_eq_intValuation]; exact (u.intValuation_lt_one_iff_mem π₀).mpr hπ₀
    have hπ_eq : (π : New.LocField u) = (algebraMap F (New.LocField u) (π₀ : F)) ^ K := by
      change algebraMap (𝓞 F) (New.LocField u) (π₀ ^ K) = _
      rw [map_pow, IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField u)]
    rw [hπ_eq, map_pow]; exact pow_lt_one₀ zero_le hv₀ (by omega)
  have hval_ij (i j r c : Fin 2) :
      Valued.v (φ (quatMap ιu (q i j : D.Carrier)) r c - (if r = i ∧ c = j then 1 else 0)) < 1 := by
    obtain ⟨M, hM⟩ := (hmax (δ i j)).mp (hδ_mem i j)
    rw [hq_eq i j, map_add, map_smul, AlgEquiv.apply_symm_apply, ← hM]
    have hErc : ((E i j).map (algebraMap (New.LocInt u) (New.LocField u))) r c =
        if r = i ∧ c = j then 1 else 0 := by
      simp only [E, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    simp only [Matrix.add_apply, Matrix.smul_apply, hErc, add_sub_cancel_left, smul_eq_mul,
      Matrix.map_apply, map_mul]
    calc Valued.v (π : New.LocField u) * Valued.v (algebraMap (New.LocInt u) (New.LocField u) (M r c))
        ≤ Valued.v (π : New.LocField u) * 1 := by gcongr; exact New.mem_LocInt.mp (M r c).2
      _ < 1 := by simpa using hv_π
  exact ⟨⟨q 0 0, q 0 1, q 1 0, q 1 1,
    h_rel 0 0 0 0 0 0 (by simp [he_mul]), h_rel 1 1 1 1 1 1 (by simp [he_mul]),
    h_id _ (by
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hq_cong 0 0; obtain ⟨w₂, hw₂, hw₂_eq⟩ := hq_cong 1 1
      exact ⟨w₁ + w₂, (D.localOrder 𝒪 u).add_mem hw₁ hw₂, by
        simp only [AddSubgroupClass.coe_sub, Subring.coe_add, OneMemClass.coe_one, map_sub, map_add, map_one]
        rw [mul_add, ← hw₁_eq, ← hw₂_eq, ← he_sum]; abel⟩),
    h_id _ (let ⟨w, hw, hw_eq⟩ := h_cong_mul (hq_loc 1 1) (he_mem 0 0) (hq_cong 0 0) (hq_cong 1 1); ⟨w, hw, by simpa [he_mul] using hw_eq⟩),
    h_id _ (let ⟨w, hw, hw_eq⟩ := h_cong_mul (hq_loc 0 0) (he_mem 1 1) (hq_cong 1 1) (hq_cong 0 0); ⟨w, hw, by simpa [he_mul] using hw_eq⟩),
    h_rel 0 1 1 0 0 0 (by simp [he_mul]), h_rel 1 0 0 1 1 1 (by simp [he_mul]),
    h_rel 0 0 0 1 0 1 (by simp [he_mul]), h_rel 1 0 0 0 1 0 (by simp [he_mul])⟩,
    hval_ij 0 0, hval_ij 0 1, hval_ij 1 0, hval_ij 1 1⟩

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- Dedekind-domain primary split of `(p^N)` at `u ∣ p` in `𝓞 F`: yields `K ≥ N` and idempotent
partition `e_u + e_J = 1` with `e_J ∈ u^K`, `e_u ∉ u`, `(p^N) ∈ u^K`, and `p^N ∣ e_u * a` for all
`a ∈ u^K`. -/
theorem carayol_prime_pow_idem_split (u : New.FinPlace F) {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    (hp_u : (p : 𝓞 F) ∈ u.asIdeal) :
    ∃ (K : ℕ) (e_u e_J : 𝓞 F),
      N ≤ K ∧ e_u + e_J = 1 ∧ e_J ∈ u.asIdeal ^ K ∧ e_u ∉ u.asIdeal ∧
      (∀ a ∈ u.asIdeal ^ K, ((p : 𝓞 F) ^ N) ∣ e_u * a) ∧ ((p : 𝓞 F) ^ N) ∈ u.asIdeal ^ K := by
  have hfactor : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      ∃ (e : ℕ) (J : Ideal (𝓞 F)), I = u.asIdeal ^ e * J ∧ ¬ J ≤ u.asIdeal := by
    intro I
    refine WellFounded.induction (wellFounded_gt (α := Ideal (𝓞 F))) I
      (C := fun I ↦ I ≠ ⊥ → ∃ (e : ℕ) (J : Ideal (𝓞 F)), I = u.asIdeal ^ e * J ∧ ¬ J ≤ u.asIdeal)
      fun I ih hI ↦ ?_
    by_cases hle : I ≤ u.asIdeal
    · obtain ⟨I', hI'⟩ := Ideal.dvd_iff_le.mpr hle
      have hI'_ne : I' ≠ ⊥ := fun h0 ↦ hI (by rw [hI', h0, Ideal.mul_bot])
      have hlt : I < I' := lt_of_le_of_ne (hI' ▸ Ideal.mul_le_right) fun heq ↦ by
        have h1 : u.asIdeal * I' = 1 * I' := by rw [← hI', one_mul, heq]
        have hu1 : u.asIdeal = 1 := mul_right_cancel₀ hI'_ne h1
        exact u.isMaximal.ne_top (by rwa [Ideal.one_eq_top] at hu1)
      obtain ⟨e, J, hJ_eq, hJ_nle⟩ := ih I' hlt hI'_ne
      exact ⟨e + 1, J, by rw [hI', hJ_eq, pow_succ', mul_assoc], hJ_nle⟩
    · exact ⟨0, I, by simp, hle⟩
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨e, J, hJ_eq, hJ_nle⟩ := hfactor (Ideal.span {(p : 𝓞 F)}) (mt Ideal.span_singleton_eq_bot.mp hp0)
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hJ_eq
    exact hJ_nle (hJ_eq ▸ (Ideal.span_singleton_le_iff_mem u.asIdeal).mpr hp_u)
  have hcop1 : u.asIdeal ⊔ J = ⊤ := by
    by_contra hne
    exact hJ_nle (le_sup_right.trans (u.isMaximal.eq_of_le hne le_sup_left).symm.le)
  let K := e * N
  have hcop : u.asIdeal ^ K ⊔ J ^ N = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp
      (((Ideal.isCoprime_iff_sup_eq.mpr hcop1).pow_left (m := K)).pow_right (n := N))
  obtain ⟨e_J, heJ, e_u, heu, hsum⟩ := Submodule.mem_sup.mp (hcop.ge Submodule.mem_top)
  have hspan_pow : Ideal.span {(p : 𝓞 F) ^ N} = u.asIdeal ^ K * J ^ N := by
    rw [← Ideal.span_singleton_pow, hJ_eq, mul_pow, ← pow_mul]
  refine ⟨K, e_u, e_J, Nat.le_mul_of_pos_left N he_pos, by rw [add_comm]; exact hsum, heJ, ?_, ?_, ?_⟩
  · intro heu_u
    have heJ_u : e_J ∈ u.asIdeal := Ideal.pow_le_self (by positivity) heJ
    exact u.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ u.asIdeal.add_mem heJ_u heu_u))
  · intro a ha
    rw [← Ideal.mem_span_singleton, hspan_pow, mul_comm e_u a]
    exact Ideal.mul_mem_mul ha heu
  · rw [← Ideal.span_singleton_le_iff_mem, hspan_pow]
    exact Ideal.mul_le_left

end HigherPowerMatrixUnits

end Lib.HilbertGalois.Carayol
