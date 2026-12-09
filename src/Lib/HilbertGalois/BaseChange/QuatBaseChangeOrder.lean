module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrderAux
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Base-change maximal order and Galois equivariance of local splittings

Constructs the global maximal order `𝒪_L` on `baseChangeQuat D L` aligned with `baseChangeFinSplit`
at every finite place `w` of `L`, and proves Galois equivariance of `baseChangeFinSplit` and of the
local congruence subgroups `locMaxCompact`, `locK1`, `locPrincipalCong`:
* `exists_global_maximal_order_of_suborder`: enlarges any global order inside `φ⁻¹(M₂(𝓞))` to a
  global maximal order whose completion equals `φ_w⁻¹(M₂(𝓞_w))` at every finite place `w`;
* `exists_baseChange_maximal_order`: specializes to `baseChangeQuat D L` and `baseChangeFinSplit`;
* `baseChangeFinSplit_evalAt_galoisAdelic`: `φ_L w (evalAt w (σ g)) = σ_loc (φ_L w' (evalAt w' g))`;
* `galois_map_local_levels`: `New.locMap σ.toRingHom rfl` maps `locMaxCompact`, `locK1`, and
  `locPrincipalCong` at `w.comap σ` into the corresponding subgroups at `w`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section BaseChangeOrder

variable {F L : Type} [Field F] [NumberField F]

private lemma exists_den_smul_mem {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder) (z : D.Carrier) :
    ∃ d : (𝓞 F)⁰, ((d : 𝓞 F) : F) • z ∈ 𝒪.carrier := by
  classical
  have hz : z ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := by rw [𝒪.span_eq_top]; trivial
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp hz
  have hfrac : ∀ m : D.Carrier, ∃ a : 𝓞 F, ∃ b : (𝓞 F)⁰, ((b : 𝓞 F) : F) * c m = (a : F) := fun m ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (c m)
    exact ⟨a, ⟨b, hb⟩, by change (b : F) * c m = (a : F); rw [← hab]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero hb)⟩
  choose a b hab using hfrac
  refine ⟨∏ m ∈ c.support, b m, ?_⟩
  rw [Finsupp.sum, Finset.smul_sum]
  refine 𝒪.carrier.sum_mem fun m hm ↦ ?_
  rw [smul_smul]
  let rest : 𝓞 F := ∏ m' ∈ c.support.erase m, (b m' : 𝓞 F)
  have hd_split : ((∏ m' ∈ c.support, b m' : (𝓞 F)⁰) : 𝓞 F) = (b m : 𝓞 F) * rest :=
    (map_prod (nonZeroDivisors (𝓞 F)).subtype b c.support).trans
      (Finset.mul_prod_erase c.support (fun m' ↦ (b m' : 𝓞 F)) hm).symm
  have hcoeff : (((∏ m' ∈ c.support, b m' : (𝓞 F)⁰) : 𝓞 F) : F) * c m = ((a m * rest : 𝓞 F) : F) := by
    rw [hd_split]; push_cast; rw [mul_right_comm, hab m]
  rw [hcoeff, Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hc_supp hm)

/-- Given a global order `𝒪₀` in a quaternion algebra `D` split at all finite places by `φ` such
that `D.localOrder 𝒪₀ w ≤ (φ w)⁻¹(M₂(𝓞_w))` for every `w`, there is a global order `𝒪_max` whose
completion at every finite place `w` is exactly `(φ w)⁻¹(M₂(𝓞_w))`. -/
theorem exists_global_maximal_order_of_suborder (D : QuatAlg F)
    (φ : ∀ w : New.FinPlace F,
      D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (𝒪₀ : D.QuatOrder)
    (h𝒪₀ : ∀ (w : New.FinPlace F) (y : D.atFinPlace w), y ∈ D.localOrder 𝒪₀ w →
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
        M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ w y) :
    ∃ 𝒪_max : D.QuatOrder, ∀ (w : New.FinPlace F) (y : D.atFinPlace w),
      y ∈ D.localOrder 𝒪_max w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ w y := by
  classical
  let mMap (u : New.FinPlace F) (A : Matrix (Fin 2) (Fin 2) (New.LocInt u)) :=
    A.map (algebraMap (New.LocInt u) (New.LocField u))
  have hmap_mul (u : New.FinPlace F) (A B : Matrix (Fin 2) (Fin 2) (New.LocInt u)) :
      mMap u (A * B) = mMap u A * mMap u B := by
    ext i j; simp [mMap, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  let carrier : Subring D.Carrier :=
    { carrier := { x | ∀ u, ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u), mMap u M = φ u (quatMap _ x) }
      one_mem' := fun u ↦ ⟨1, by rw [map_one, map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [mMap]⟩
      zero_mem' := fun u ↦ ⟨0, by rw [map_zero, map_zero]; ext i j; simp [mMap]⟩
      add_mem' := fun hx hy u ↦ let ⟨Ma, hMa⟩ := hx u; let ⟨Mb, hMb⟩ := hy u
        ⟨Ma + Mb, by rw [map_add, map_add, ← hMa, ← hMb]; ext i j; simp [mMap]⟩
      neg_mem' := fun hx u ↦ let ⟨Ma, hMa⟩ := hx u
        ⟨-Ma, by rw [map_neg, map_neg, ← hMa]; ext i j; simp [mMap]⟩
      mul_mem' := fun hx hy u ↦ let ⟨Ma, hMa⟩ := hx u; let ⟨Mb, hMb⟩ := hy u
        ⟨Ma * Mb, by rw [hmap_mul, hMa, hMb, map_mul, map_mul]⟩ }
  have hint_mem : ∀ r : 𝓞 F, algebraMap F D.Carrier (r : F) ∈ carrier := fun r u ↦ by
    let ru : New.LocInt u := ⟨algebraMap F (New.LocField u) (r : F),
      New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact u.intValuation_le_one r)⟩
    refine ⟨Matrix.scalar (Fin 2) ru, ?_⟩
    have hq : quatMap (algebraMap F (New.LocField u)) (algebraMap F D.Carrier (r : F)) =
        algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap F (New.LocField u) (r : F)) := by
      ext <;> simp [quatMap]
    rw [hq, (φ u).commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mMap, Matrix.algebraMap_eq_diagonal, ru]
  have h𝒪_le : 𝒪₀.carrier ≤ carrier := fun x hx u ↦
    h𝒪₀ u (quatMap (algebraMap F (New.LocField u)) x) (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩))
  obtain ⟨dI, hdI⟩ := exists_den_smul_mem D 𝒪₀ quatUnitI
  obtain ⟨dJ, hdJ⟩ := exists_den_smul_mem D 𝒪₀ quatUnitJ
  obtain ⟨dK, hdK⟩ := exists_den_smul_mem D 𝒪₀ quatUnitK
  let d : (𝓞 F)⁰ := dI * dJ * dK
  have hd_coe_ne : ((d : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  have hsmul_mul (c₀ c : (𝓞 F)⁰) (z : D.Carrier) (hc : ((c : 𝓞 F) : F) • z ∈ 𝒪₀.carrier) :
      (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) • z ∈ 𝒪₀.carrier := by
    rw [show (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) = ((c₀ : 𝓞 F) : F) * ((c : 𝓞 F) : F) from by push_cast; rfl,
      mul_smul, Algebra.smul_def ((c₀ : 𝓞 F) : F)]
    exact 𝒪₀.carrier.mul_mem (𝒪₀.int_mem _) hc
  have h1_mem : ((d : 𝓞 F) : F) • (1 : D.Carrier) ∈ 𝒪₀.carrier := by
    rw [Algebra.smul_def, mul_one]; exact 𝒪₀.int_mem _
  have hI_mem : ((d : 𝓞 F) : F) • (quatUnitI : D.Carrier) ∈ 𝒪₀.carrier := by
    rw [show d = (dJ * dK) * dI by dsimp only [d]; ac_rfl]; exact hsmul_mul _ _ _ hdI
  have hJ_mem : ((d : 𝓞 F) : F) • (quatUnitJ : D.Carrier) ∈ 𝒪₀.carrier := by
    rw [show d = (dI * dK) * dJ by dsimp only [d]; ac_rfl]; exact hsmul_mul _ _ _ hdJ
  have hK_mem : ((d : 𝓞 F) : F) • (quatUnitK : D.Carrier) ∈ 𝒪₀.carrier := hsmul_mul (dI * dJ) dK _ hdK
  obtain ⟨a_num, a_den, ha_den, ha_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b_num, b_den, hb_den, hb_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  have ha_mul : (a_den : F) * D.a = (a_num : F) := by
    rw [← ha_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero ha_den)
  have hb_mul : (b_den : F) * D.b = (b_num : F) := by
    rw [← hb_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero hb_den)
  let M₀ : 𝓞 F := 2 * (d : 𝓞 F) * a_num * b_num
  have hM₀_ne : (M₀ : F) ≠ 0 := by
    have ha_ne : (a_num : F) ≠ 0 := fun h ↦ D.ha (by rw [← ha_frac, show algebraMap (𝓞 F) F a_num = 0 from h, zero_div])
    have hb_ne : (b_num : F) ≠ 0 := fun h ↦ D.hb (by rw [← hb_frac, show algebraMap (𝓞 F) F b_num = 0 from h, zero_div])
    simp only [M₀, map_mul, map_ofNat]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd_coe_ne) ha_ne) hb_ne
  have hmem_int_mul (x) (hx : x ∈ carrier) (z) (hz : z ∈ carrier) (s : 𝓞 F) :
      ∃ r : 𝓞 F, (r : F) = (s : F) * (2 * (x * z).re) := by
    obtain ⟨r₀, hr₀⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (2 * (x * z).re) fun u ↦ by
      obtain ⟨M, hM⟩ := carrier.mul_mem hx hz u
      have htr : algebraMap F (New.LocField u) (2 * (x * z).re) = algebraMap (New.LocInt u) (New.LocField u) M.trace := by
        rw [map_mul, map_ofNat, show algebraMap F (New.LocField u) (x * z).re = (quatMap _ (x * z)).re from rfl,
          ← quat_trace_eq_two_re D u (φ u), ← hM]
        simp [mMap, Matrix.trace, Fin.sum_univ_two]
      rw [← New.v_algebraMap_eq_valuation, htr]; exact New.mem_LocInt.mp M.trace.prop
    exact ⟨s * r₀, by simp [hr₀]⟩
  have hcoord_mem (x) (hx : x ∈ carrier) : ∃ c₀ c₁ c₂ c₃ : 𝓞 F,
      (c₀ : F) = (M₀ : F) * x.re ∧ (c₁ : F) = (M₀ : F) * x.imI ∧
      (c₂ : F) = (M₀ : F) * x.imJ ∧ (c₃ : F) = (M₀ : F) * x.imK := by
    obtain ⟨c₀, hc₀⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • 1) (h𝒪_le h1_mem) (a_num * b_num)
    obtain ⟨c₁, hc₁⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitI) (h𝒪_le hI_mem) (a_den * b_num)
    obtain ⟨c₂, hc₂⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitJ) (h𝒪_le hJ_mem) (a_num * b_den)
    obtain ⟨c₃, hc₃⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitK) (h𝒪_le hK_mem) (-(a_den * b_den))
    have hsm (z : D.Carrier) : (x * (((d : 𝓞 F) : F) • z)).re = ((d : 𝓞 F) : F) * (x * z).re := by rw [mul_smul_comm]; rfl
    have hM₀_val : (M₀ : F) = 2 * ((d : 𝓞 F) : F) * (a_num : F) * (b_num : F) := by dsimp only [M₀]; push_cast; norm_cast
    have hxI : (x * quatUnitI).re = D.a * x.imI := by dsimp [quatUnitI]; simp
    have hxJ : (x * quatUnitJ).re = D.b * x.imJ := by dsimp [quatUnitJ]; simp
    have hxK : (x * quatUnitK).re = -(D.a * D.b * x.imK) := by dsimp [quatUnitK]; simp
    refine ⟨c₀, c₁, c₂, c₃,
      by rw [hc₀, hsm, hM₀_val]; push_cast; simp only [mul_one]; ring,
      by rw [hc₁, hsm, hxI, hM₀_val]; push_cast; rw [← ha_mul]; ring,
      by rw [hc₂, hsm, hxJ, hM₀_val]; push_cast; rw [← hb_mul]; ring,
      by rw [hc₃, hsm, hxK, hM₀_val]; push_cast; rw [← ha_mul, ← hb_mul]; ring⟩
  let P : Submodule (𝓞 F) D.Carrier :=
    { carrier := carrier, add_mem' := carrier.add_mem, zero_mem' := carrier.zero_mem
      smul_mem' := fun r x hx ↦ by change ((r : F) • x) ∈ carrier; rw [Algebra.smul_def]; exact carrier.mul_mem (hint_mem r) hx }
  let N₀ : Submodule (𝓞 F) D.Carrier := Submodule.span (𝓞 F)
    ({(M₀ : F)⁻¹ • 1, (M₀ : F)⁻¹ • quatUnitI, (M₀ : F)⁻¹ • quatUnitJ, (M₀ : F)⁻¹ • quatUnitK} : Set D.Carrier)
  have hP_le : P ≤ N₀ := fun x hx ↦ by
    obtain ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃⟩ := hcoord_mem x hx
    have hs (c : 𝓞 F) (e : D.Carrier) : c • ((M₀ : F)⁻¹ • e) = ((c : F) * (M₀ : F)⁻¹) • e := by
      change (c : F) • ((M₀ : F)⁻¹ • e) = _; rw [smul_smul]
    have hmul (r : F) : ((M₀ : F) * r) * (M₀ : F)⁻¹ = r := by
      rw [mul_comm (M₀ : F) r, mul_assoc, mul_inv_cancel₀ hM₀_ne, mul_one]
    have hx_eq : x = c₀ • ((M₀ : F)⁻¹ • 1) + c₁ • ((M₀ : F)⁻¹ • quatUnitI) +
        c₂ • ((M₀ : F)⁻¹ • quatUnitJ) + c₃ • ((M₀ : F)⁻¹ • quatUnitK) := by
      rw [hs, hs, hs, hs, hc₀, hc₁, hc₂, hc₃, hmul, hmul, hmul, hmul]; exact quat_decomp x
    rw [hx_eq]; exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have : IsNoetherian (𝓞 F) N₀ := isNoetherian_of_fg_of_noetherian N₀ (Submodule.fg_span (Set.toFinite _))
  obtain ⟨s, hs⟩ := show P.FG by
    rw [← show (P.comap N₀.subtype).map N₀.subtype = P by rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hP_le]]
    exact (IsNoetherian.noetherian _).map N₀.subtype
  let 𝒪_max : D.QuatOrder :=
    { carrier := carrier, int_mem := hint_mem
      span_eq_top := eq_top_iff.mpr (𝒪₀.span_eq_top ▸ Submodule.span_mono h𝒪_le)
      exists_fg := ⟨s, fun x hx ↦ by change x ∈ P; rw [← hs]; exact Submodule.subset_span hx, fun x hx ↦ by
        obtain ⟨c, -, hcx⟩ := Submodule.mem_span_finset.mp (show x ∈ Submodule.span (𝓞 F) (s : Set D.Carrier) from hs.symm ▸ hx)
        exact ⟨fun y ↦ c y.1, by rw [← hcx]; exact (Finset.sum_attach s (fun y ↦ (c y : F) • y)).symm⟩⟩ }
  refine ⟨𝒪_max, fun u x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · let S_u : Subring (D.atFinPlace u) :=
      { carrier := { z | ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u), mMap u M = φ u z }
        one_mem' := ⟨1, by rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [mMap]⟩
        zero_mem' := ⟨0, by rw [map_zero]; ext i j; simp [mMap]⟩
        add_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma + Mb, by rw [map_add, ← hMa, ← hMb]; ext i j; simp [mMap]⟩
        neg_mem' := fun ⟨Ma, hMa⟩ ↦ ⟨-Ma, by rw [map_neg, ← hMa]; ext i j; simp [mMap]⟩
        mul_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma * Mb, by rw [hmap_mul, hMa, hMb, map_mul]⟩ }
    exact (Subring.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨r, rfl⟩; refine ⟨Matrix.scalar (Fin 2) r, ?_⟩
          simp only [Function.comp_apply, (φ u).commutes]
          ext i j; fin_cases i <;> fin_cases j <;> simp [mMap, Matrix.algebraMap_eq_diagonal])
      (by rintro _ ⟨y, hy, rfl⟩; exact hy u) : D.localOrder 𝒪_max u ≤ S_u) hx
  · obtain ⟨M_x, hMx⟩ := hx
    have happrox (t : New.LocField u) := New.exists_sub_mem_Ô (algebraMap F (New.𝔸f F) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t)
    obtain ⟨a_re, ha_re⟩ := happrox x.re; obtain ⟨a_I, ha_I⟩ := happrox x.imI
    obtain ⟨a_J, ha_J⟩ := happrox x.imJ; obtain ⟨a_K, ha_K⟩ := happrox x.imK
    let y : D.Carrier := ⟨((d : 𝓞 F) : F) * a_re, ((d : 𝓞 F) : F) * a_I, ((d : 𝓞 F) : F) * a_J, ((d : 𝓞 F) : F) * a_K⟩
    have hdiff_coord (t : New.LocField u) (a : F)
        (ha : algebraMap F (New.𝔸f F) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t - algebraMap F (New.𝔸f F) a ∈ New.Ô F) (w) :
        ∃ c : New.LocInt w, New.singleAdele u t w - algebraMap F (New.LocField w) (((d : 𝓞 F) : F) * a) =
            algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * (c : New.LocField w) := by
      refine ⟨⟨_, New.mem_LocInt.mpr (New.mem_Ô.mp ha w)⟩, ?_⟩
      change _ = _ * (algebraMap F (New.LocField w) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t w - algebraMap F (New.LocField w) a)
      rw [map_mul, mul_sub, ← mul_assoc]; simp only [← map_mul, mul_inv_cancel₀ hd_coe_ne, map_one, one_mul]
    have h_in_loc (w) (z : D.atFinPlace w) (c₀ c₁ c₂ c₃ : New.LocInt w)
        (h0 : z.re = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₀)
        (h1 : z.imI = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₁)
        (h2 : z.imJ = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₂)
        (h3 : z.imK = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₃) : z ∈ D.localOrder 𝒪₀ w := by
      have hterm (c : New.LocField w) (q : D.Carrier) :
          algebraMap (New.LocField w) (D.atFinPlace w) c * quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • q) =
            (algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c) • quatMap (algebraMap F (New.LocField w)) q := by
        rw [Algebra.algebraMap_eq_smul_one c, smul_mul_assoc, one_mul,
          show quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • q) =
            algebraMap F (New.LocField w) ((d : 𝓞 F) : F) • quatMap (algebraMap F (New.LocField w)) q from
            QuaternionAlgebra.ext (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _) (map_mul _ _ _), smul_smul, mul_comm c]
      have hsc (c : New.LocInt w) (q : D.Carrier) (hq : q ∈ 𝒪₀.carrier) :
          algebraMap (New.LocField w) (D.atFinPlace w) (c : New.LocField w) * quatMap (algebraMap F (New.LocField w)) q ∈ D.localOrder 𝒪₀ w :=
        Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) (Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩))
      rw [show z = algebraMap _ _ (c₀ : New.LocField w) * quatMap _ (((d : 𝓞 F) : F) • 1) +
          algebraMap _ _ (c₁ : New.LocField w) * quatMap _ (((d : 𝓞 F) : F) • quatUnitI) +
          algebraMap _ _ (c₂ : New.LocField w) * quatMap _ (((d : 𝓞 F) : F) • quatUnitJ) +
          algebraMap _ _ (c₃ : New.LocField w) * quatMap _ (((d : 𝓞 F) : F) • quatUnitK) from by
        rw [hterm, hterm, hterm, hterm]; ext <;> simp [quatMap, quatUnitI, quatUnitJ, quatUnitK, h0, h1, h2, h3]]
      exact add_mem (add_mem (add_mem (hsc c₀ _ h1_mem) (hsc c₁ _ hI_mem)) (hsc c₂ _ hJ_mem)) (hsc c₃ _ hK_mem)
    obtain ⟨cu_re, hcu_re⟩ := hdiff_coord x.re a_re ha_re u; obtain ⟨cu_I, hcu_I⟩ := hdiff_coord x.imI a_I ha_I u
    obtain ⟨cu_J, hcu_J⟩ := hdiff_coord x.imJ a_J ha_J u; obtain ⟨cu_K, hcu_K⟩ := hdiff_coord x.imK a_K ha_K u
    simp only [New.singleAdele_same] at hcu_re hcu_I hcu_J hcu_K
    have hdiff_in_𝒪u : x - quatMap (algebraMap F (New.LocField u)) y ∈ D.localOrder 𝒪₀ u :=
      h_in_loc u _ cu_re cu_I cu_J cu_K hcu_re hcu_I hcu_J hcu_K
    have hy_mem_carrier : y ∈ carrier := fun w ↦ by
      by_cases hw : w = u
      · subst hw; obtain ⟨M_diff, hM_diff⟩ := h𝒪₀ w _ hdiff_in_𝒪u; refine ⟨M_x - M_diff, ?_⟩
        rw [show mMap w (M_x - M_diff) = mMap w M_x - mMap w M_diff from by ext i j; simp [mMap],
          show mMap w M_x = M_x.map _ from rfl, show mMap w M_diff = M_diff.map _ from rfl, hMx, hM_diff, ← map_sub, sub_sub_cancel]
      · obtain ⟨cw_re, hcw_re⟩ := hdiff_coord x.re a_re ha_re w; obtain ⟨cw_I, hcw_I⟩ := hdiff_coord x.imI a_I ha_I w
        obtain ⟨cw_J, hcw_J⟩ := hdiff_coord x.imJ a_J ha_J w; obtain ⟨cw_K, hcw_K⟩ := hdiff_coord x.imK a_K ha_K w
        simp only [New.singleAdele_of_ne hw, zero_sub] at hcw_re hcw_I hcw_J hcw_K
        have hneg (t1 t2 : New.LocField w) (h : -t1 = t2) : t1 = -t2 := by rw [← h, neg_neg]
        exact h𝒪₀ w _ (h_in_loc w _ (-cw_re) (-cw_I) (-cw_J) (-cw_K)
          ((hneg _ _ hcw_re).trans (mul_neg _ _).symm) ((hneg _ _ hcw_I).trans (mul_neg _ _).symm)
          ((hneg _ _ hcw_J).trans (mul_neg _ _).symm) ((hneg _ _ hcw_K).trans (mul_neg _ _).symm))
    rw [← add_sub_cancel (quatMap (algebraMap F (New.LocField u)) y) x]
    exact Subring.add_mem _ (Subring.subset_closure (Or.inr ⟨y, hy_mem_carrier, rfl⟩))
      ((Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono h𝒪_le)) :
        D.localOrder 𝒪₀ u ≤ D.localOrder 𝒪_max u) hdiff_in_𝒪u)

variable [Field L] [NumberField L] [Algebra F L]

/-- Constructs a global order `𝒪_L` in `baseChangeQuat D L` whose local order at every finite
place `w` of `L` is `(baseChangeFinSplit D rfl (φ (w.below F)))⁻¹(M₂(𝓞_w))`. -/
theorem exists_baseChange_maximal_order (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (S : Finset (New.FinPlace F))
    (hmax_off : ∀ u : New.FinPlace F, u ∉ S → IsMaximalCompactAt D K u (φ u)) :
    ∃ 𝒪_L : (baseChangeQuat D L).QuatOrder,
      ∀ (w : New.FinPlace L) (y : (baseChangeQuat D L).atFinPlace w),
        y ∈ (baseChangeQuat D L).localOrder 𝒪_L w ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
            M.map (algebraMap (New.LocInt w) (New.LocField w)) =
              baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F)) y := by
  have h_off : ∀ u : New.FinPlace F, u ∉ S → ∀ y ∈ D.localOrder 𝒪 u,
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
        M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u y := fun u hu y hy ↦
    (localOrder_eq_matInt_of_isMaximalCompactAt D 𝒪 K u (φ u) hK_le (hmax_off u hu) y).mp hy
  obtain ⟨𝒪₀, h𝒪₀⟩ := exists_baseChange_suborder (L := L) D 𝒪 φ S h_off
  exact exists_global_maximal_order_of_suborder (baseChangeQuat D L)
    (fun w ↦ baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F))) 𝒪₀ h𝒪₀

private lemma baseChangeFinSplit_congr (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {w : New.FinPlace L} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (hw₁ : w.below F = u₁) (hw₂ : w.below F = u₂) (y : (baseChangeQuat D L).atFinPlace w) :
    baseChangeFinSplit D hw₁ (φ u₁) y = baseChangeFinSplit D hw₂ (φ u₂) y := by
  subst h; rfl

/-- Galois equivariance of `baseChangeFinSplit` under `galoisAdelic D σ`. -/
theorem baseChangeFinSplit_evalAt_galoisAdelic (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (σ : L ≃ₐ[F] L) (w : New.FinPlace L) (g : (baseChangeQuat D L).QuatAdelic) :
    Units.map (baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F))).toMonoidHom
        ((baseChangeQuat D L).evalAt w (galoisAdelic D σ g)) =
      Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom rfl)
        (Units.map (baseChangeFinSplit D
            (rfl : (w.comap σ.toRingHom).below F = (w.comap σ.toRingHom).below F)
            (φ ((w.comap σ.toRingHom).below F))).toMonoidHom
          ((baseChangeQuat D L).evalAt (w.comap σ.toRingHom) g)) := by
  let w' := w.comap σ.toRingHom
  let f := New.locMap σ.toRingHom (rfl : w' = w')
  have hbelow : w'.below F = w.below F := by
    ext x; simp only [New.FinPlace.mem_comap, w']
    rw [show RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) x) =
      RingOfIntegers.mapRingHom (algebraMap F L) x from Subtype.ext (σ.commutes (x : F))]
  have hcomp : f.comp (New.locMap (algebraMap F L) hbelow) =
      New.locMap (algebraMap F L) (rfl : w.below F = w.below F) := by
    ext1 t
    refine ((w.below F).denseRange_algebraMap F).eq (fun x ↦ ?_)
      ((New.continuous_locMap _ _).comp (New.continuous_locMap _ _)) (New.continuous_locMap _ _) t
    simp [New.locMap_algebraMap, σ.commutes]
  let y : (baseChangeQuat D L).atFinPlace w' :=
    ((baseChangeQuat D L).evalAt w' g : ((baseChangeQuat D L).atFinPlace w')ˣ).val
  have hev : ((baseChangeQuat D L).evalAt w (galoisAdelic D σ g) :
      ((baseChangeQuat D L).atFinPlace w)ˣ).val =
      (⟨f y.re, f y.imI, f y.imJ, f y.imK⟩ : (baseChangeQuat D L).atFinPlace w) :=
    QuaternionAlgebra.ext (New.adeleMap_apply σ.toRingHom rfl _) (New.adeleMap_apply σ.toRingHom rfl _)
      (New.adeleMap_apply σ.toRingHom rfl _) (New.adeleMap_apply σ.toRingHom rfl _)
  apply Units.ext
  change baseChangeFinSplit D (rfl : w.below F = w.below F) (φ (w.below F)) _ =
    (baseChangeFinSplit D (rfl : w'.below F = w'.below F) (φ (w'.below F)) y).map f
  rw [hev, baseChangeFinSplit_congr D φ hbelow rfl hbelow y]
  simp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
    map_add, map_mul, apply_ite f, map_one, map_zero, ← RingHom.comp_apply, hcomp]

/-- The local Galois isomorphism `New.locMap σ.toRingHom rfl` carries `locMaxCompact`, `locK1`,
and `locPrincipalCong` at `w.comap σ` into the corresponding subgroups at `w`. -/
theorem galois_map_local_levels (σ : L ≃ₐ[F] L) (w : New.FinPlace L) (r : ℕ)
    (g : GL (Fin 2) (New.LocField (w.comap σ.toRingHom))) :
    let f := New.locMap σ.toRingHom (rfl : w.comap σ.toRingHom = w.comap σ.toRingHom)
    (g ∈ locMaxCompact (w.comap σ.toRingHom) →
      Matrix.GeneralLinearGroup.map f g ∈ locMaxCompact w) ∧
    (g ∈ locK1 (w.comap σ.toRingHom) r →
      Matrix.GeneralLinearGroup.map f g ∈ locK1 w r) ∧
    (g ∈ locPrincipalCong (w.comap σ.toRingHom) r →
      Matrix.GeneralLinearGroup.map f g ∈ locPrincipalCong w r) := by
  intro f
  let _ := ‹NumberField F›
  let w' := w.comap σ.toRingHom
  have hv_eq : ∀ x : New.LocField w', Valued.v (f x) = Valued.v x :=
    New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective
  let f_int : New.LocInt w' →+* New.LocInt w :=
    { toFun := fun x ↦ ⟨f x.1, New.mem_LocInt.mpr ((hv_eq x.1).le.trans (New.mem_LocInt.mp x.2))⟩
      map_one' := Subtype.ext (map_one f), map_mul' := fun a b ↦ Subtype.ext (map_mul f a.1 b.1)
      map_zero' := Subtype.ext (map_zero f), map_add' := fun a b ↦ Subtype.ext (map_add f a.1 b.1) }
  have hmap_gl (M : GL (Fin 2) (New.LocInt w')) :
      Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map (algebraMap _ _) M) =
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w))
          (Matrix.GeneralLinearGroup.map f_int M) := by ext i j; rfl
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨Matrix.GeneralLinearGroup.map f_int M, hM ▸ (hmap_gl M).symm⟩, ?_, ?_⟩
  · rintro ⟨⟨M, hM, h10⟩, h11⟩
    refine ⟨⟨Matrix.GeneralLinearGroup.map f_int M, by rw [← hmap_gl M, hM], ?_⟩, ?_⟩
    · change Valued.v (f (g.val 1 0)) ≤ WithZero.exp (-(r : ℤ)); rwa [hv_eq]
    · change Valued.v (f (g.val 1 1) - 1) ≤ WithZero.exp (-(r : ℤ))
      rw [← map_one f, ← map_sub, hv_eq]; exact h11
  · rintro ⟨M, rfl, hent⟩
    refine ⟨Matrix.GeneralLinearGroup.map f_int M, (hmap_gl M).symm, fun i j ↦ ?_⟩
    have h1_ij : (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j =
        f ((1 : Matrix (Fin 2) (Fin 2) (New.LocField w')) i j) := by
      simp only [Matrix.one_apply]; split_ifs <;> first | exact (map_one f).symm | exact (map_zero f).symm
    change Valued.v (f _ - (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j) ≤ WithZero.exp (-(r : ℤ))
    rw [h1_ij, ← map_sub, hv_eq]; exact hent i j

end BaseChangeOrder

end Lib.HilbertGalois.BaseChange
