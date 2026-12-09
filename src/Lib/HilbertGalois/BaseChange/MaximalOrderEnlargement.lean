module

public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
import Lib.Speed
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Maximal order enlargement for definite quaternion algebras

Enlarges an Eichler order `𝒪` (aligned with `φ` by `IsExactQuatLevelK1`) to a global maximal
order `𝒪_max` containing `𝒪` whose completion at every finite place `u` is `φ u⁻¹(M₂(𝓞_u))`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section MaximalOrder

variable {F : Type} [Field F] [NumberField F]

private lemma quat_trace_eq_two_re (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (x : D.atFinPlace u) : (φ_u x).trace = 2 * x.re := by
  have hch (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) :
      M * M = M.trace • M - M.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
        Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, Fin.reduceFinMk, ↓reduceIte, mul_one, mul_zero, sub_zero,
        zero_ne_one, one_ne_zero] <;> ring_nf
  have htr_zero (q : D.atFinPlace u) (hq_im : q ≠ algebraMap (New.LocField u) (D.atFinPlace u) q.re)
      (c : New.LocField u) (hq2 : q * q = algebraMap (New.LocField u) (D.atFinPlace u) c) :
      (φ_u q).trace = 0 := by
    by_contra hne
    have hM2 : φ_u q * φ_u q = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      rw [← map_mul, hq2, φ_u.commutes, Algebra.algebraMap_eq_smul_one]
    let s : New.LocField u := (φ_u q).trace⁻¹ * ((φ_u q).det + c)
    have hsmul : (φ_u q).trace • φ_u q = ((φ_u q).det + c) •
        (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      have h1 := hch (φ_u q); rw [hM2] at h1
      calc (φ_u q).trace • φ_u q
          = (φ_u q).trace • φ_u q - (φ_u q).det • 1 + (φ_u q).det • 1 := by abel
        _ = c • 1 + (φ_u q).det • 1 := by rw [← h1]
        _ = ((φ_u q).det + c) • 1 := by rw [add_comm, add_smul]
    have hq_sc : φ_u q = s • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) := by
      calc φ_u q = ((φ_u q).trace⁻¹ * (φ_u q).trace) • φ_u q := by
            rw [inv_mul_cancel₀ hne, one_smul]
        _ = (φ_u q).trace⁻¹ • ((φ_u q).trace • φ_u q) := (smul_smul _ _ _).symm
        _ = s • 1 := by rw [hsmul, smul_smul]
    have hq_alg : q = algebraMap (New.LocField u) (D.atFinPlace u) s :=
      φ_u.injective (by rw [hq_sc, φ_u.commutes, Algebra.algebraMap_eq_smul_one])
    have hre : q.re = s := by simpa using congrArg QuaternionAlgebra.re hq_alg
    exact hq_im (by rwa [← hre] at hq_alg)
  have hI : (φ_u quatUnitI).trace = 0 :=
    htr_zero quatUnitI (fun h ↦ by simpa [quatUnitI] using congrArg QuaternionAlgebra.imI h)
      (algebraMap F (New.LocField u) D.a) (by ext <;> simp [quatUnitI])
  have hJ : (φ_u quatUnitJ).trace = 0 :=
    htr_zero quatUnitJ (fun h ↦ by simpa [quatUnitJ] using congrArg QuaternionAlgebra.imJ h)
      (algebraMap F (New.LocField u) D.b) (by ext <;> simp [quatUnitJ])
  have hK : (φ_u quatUnitK).trace = 0 :=
    htr_zero quatUnitK (fun h ↦ by simpa [quatUnitK] using congrArg QuaternionAlgebra.imK h)
      (-(algebraMap F (New.LocField u) D.a * algebraMap F (New.LocField u) D.b))
      (by ext <;> simp [quatUnitK])
  have h1 : (φ_u 1).trace = 2 := by rw [map_one]; simp [Matrix.trace]
  have hdec := congrArg (fun z ↦ (φ_u z).trace) (quat_decomp x)
  simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    h1, hI, hJ, hK, mul_zero, add_zero] at hdec
  rw [hdec]; ring

private lemma exists_den_smul_mem_order (D : QuatAlg F) (𝒪 : D.QuatOrder) (z : D.Carrier) :
    ∃ d : (𝓞 F)⁰, ((d : 𝓞 F) : F) • z ∈ 𝒪.carrier := by
  classical
  have hz : z ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := by rw [𝒪.span_eq_top]; trivial
  obtain ⟨c, hc_supp, rfl⟩ := Submodule.mem_span_set.mp hz
  have hfrac : ∀ m : D.Carrier, ∃ a : 𝓞 F, ∃ b : (𝓞 F)⁰, ((b : 𝓞 F) : F) * c m = (a : F) :=
    fun m ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (c m)
      have hb_ne : (b : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
      exact ⟨a, ⟨b, hb⟩, by change (b : F) * c m = (a : F); rw [← hab]; exact mul_div_cancel₀ _ hb_ne⟩
  choose a b hab using hfrac
  let d : (𝓞 F)⁰ := ∏ m ∈ c.support, b m
  refine ⟨d, ?_⟩
  rw [Finsupp.sum, Finset.smul_sum]
  refine 𝒪.carrier.sum_mem fun m hm ↦ ?_
  rw [smul_smul]
  let rest : 𝓞 F := ∏ m' ∈ c.support.erase m, (b m' : 𝓞 F)
  have hd_split : (d : 𝓞 F) = (b m : 𝓞 F) * rest := by
    have hprod : (d : 𝓞 F) = ∏ m' ∈ c.support, (b m' : 𝓞 F) := by
      simp only [d]; exact map_prod (nonZeroDivisors (𝓞 F)).subtype b c.support
    rw [hprod]
    exact (Finset.mul_prod_erase c.support (fun m' ↦ (b m' : 𝓞 F)) hm).symm
  have hcoeff : ((d : 𝓞 F) : F) * c m = ((a m * rest : 𝓞 F) : F) := by
    calc ((d : 𝓞 F) : F) * c m
        = ((b m : 𝓞 F) : F) * (rest : F) * c m := by rw [hd_split]; push_cast; rfl
      _ = (((b m : 𝓞 F) : F) * c m) * (rest : F) := by ring
      _ = (a m : F) * (rest : F) := by rw [hab m]
      _ = ((a m * rest : 𝓞 F) : F) := by push_cast; rfl
  rw [hcoeff, Algebra.smul_def]
  exact 𝒪.carrier.mul_mem (𝒪.int_mem (a m * rest)) (hc_supp hm)

/-- Enlarges an Eichler order `𝒪` (aligned with `φ` by `IsExactQuatLevelK1`) to a global order
`𝒪_max` containing `𝒪` whose completion at every finite place `u` is `φ u⁻¹(M₂(𝓞_u))`. -/
theorem exists_maximal_order_enlargement (D : QuatAlg F) (𝒪 : D.QuatOrder) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K : Subgroup D.QuatAdelic) (hK : IsExactQuatLevelK1 D 𝒪 𝔫 φ K) :
    ∃ 𝒪_max : D.QuatOrder,
      𝒪.carrier ≤ 𝒪_max.carrier ∧
      K ≤ D.adelicOrderUnits 𝒪_max ∧
      ∀ u : New.FinPlace F, ∀ x : D.atFinPlace u,
        x ∈ D.localOrder 𝒪_max u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u x := by
  classical
  let mMap (u : New.FinPlace F) (A : Matrix (Fin 2) (Fin 2) (New.LocInt u)) :=
    A.map (algebraMap (New.LocInt u) (New.LocField u))
  have hmap_mul (u : New.FinPlace F) (A B : Matrix (Fin 2) (Fin 2) (New.LocInt u)) :
      mMap u (A * B) = mMap u A * mMap u B := by
    ext i j; simp [mMap, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  let carrier : Subring D.Carrier :=
    { carrier := { x : D.Carrier | ∀ u : New.FinPlace F,
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
          mMap u M = φ u (quatMap (algebraMap F (New.LocField u)) x) }
      one_mem' := fun u ↦ ⟨1, by rw [map_one, map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [mMap]⟩
      zero_mem' := fun u ↦ ⟨0, by rw [map_zero, map_zero]; ext i j; simp [mMap]⟩
      add_mem' := fun hx hy u ↦ by
        obtain ⟨Ma, hMa⟩ := hx u; obtain ⟨Mb, hMb⟩ := hy u
        exact ⟨Ma + Mb, by rw [map_add, map_add, ← hMa, ← hMb]; ext i j; simp [mMap]⟩
      neg_mem' := fun hx u ↦ by
        obtain ⟨Ma, hMa⟩ := hx u
        exact ⟨-Ma, by rw [map_neg, map_neg, ← hMa]; ext i j; simp [mMap]⟩
      mul_mem' := fun hx hy u ↦ by
        obtain ⟨Ma, hMa⟩ := hx u; obtain ⟨Mb, hMb⟩ := hy u
        exact ⟨Ma * Mb, by rw [hmap_mul, hMa, hMb, map_mul, map_mul]⟩ }
  have hint_mem : ∀ r : 𝓞 F, algebraMap F D.Carrier (r : F) ∈ carrier := fun r u ↦ by
    let ru : New.LocInt u := ⟨algebraMap F (New.LocField u) (r : F),
      New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact u.intValuation_le_one r)⟩
    refine ⟨Matrix.scalar (Fin 2) ru, ?_⟩
    have hq : quatMap (algebraMap F (New.LocField u)) (algebraMap F D.Carrier (r : F)) =
        algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap F (New.LocField u) (r : F)) := by
      ext <;> simp [quatMap]
    rw [hq, (φ u).commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mMap, Matrix.algebraMap_eq_diagonal, ru]
  have h𝒪_le : 𝒪.carrier ≤ carrier := fun x hx u ↦
    (hK.2.1 u (quatMap (algebraMap F (New.LocField u)) x)).mp
      (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)) |>.elim fun M hM ↦ ⟨M, hM.1⟩
  have hspan_top : Submodule.span F (carrier : Set D.Carrier) = ⊤ :=
    eq_top_iff.mpr (𝒪.span_eq_top ▸ Submodule.span_mono h𝒪_le)
  obtain ⟨dI, hdI⟩ := exists_den_smul_mem_order D 𝒪 quatUnitI
  obtain ⟨dJ, hdJ⟩ := exists_den_smul_mem_order D 𝒪 quatUnitJ
  obtain ⟨dK, hdK⟩ := exists_den_smul_mem_order D 𝒪 quatUnitK
  let d : (𝓞 F)⁰ := dI * dJ * dK
  have hd_coe_ne : ((d : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  have hsmul_mul_mem (c₀ c : (𝓞 F)⁰) (z : D.Carrier) (hc : ((c : 𝓞 F) : F) • z ∈ 𝒪.carrier) :
      (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) • z ∈ 𝒪.carrier := by
    have hmul : (((c₀ * c : (𝓞 F)⁰) : 𝓞 F) : F) = ((c₀ : 𝓞 F) : F) * ((c : 𝓞 F) : F) := by
      push_cast; rfl
    rw [hmul, mul_smul, Algebra.smul_def ((c₀ : 𝓞 F) : F)]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem _) hc
  have h1_mem : ((d : 𝓞 F) : F) • (1 : D.Carrier) ∈ 𝒪.carrier := by
    rw [Algebra.smul_def, mul_one]; exact 𝒪.int_mem (d : 𝓞 F)
  have hI_mem : ((d : 𝓞 F) : F) • (quatUnitI : D.Carrier) ∈ 𝒪.carrier := by
    rw [show d = (dJ * dK) * dI by dsimp only [d]; ac_rfl]; exact hsmul_mul_mem _ _ _ hdI
  have hJ_mem : ((d : 𝓞 F) : F) • (quatUnitJ : D.Carrier) ∈ 𝒪.carrier := by
    rw [show d = (dI * dK) * dJ by dsimp only [d]; ac_rfl]; exact hsmul_mul_mem _ _ _ hdJ
  have hK_mem : ((d : 𝓞 F) : F) • (quatUnitK : D.Carrier) ∈ 𝒪.carrier :=
    hsmul_mul_mem (dI * dJ) dK _ hdK
  obtain ⟨a_num, a_den, ha_den, ha_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b_num, b_den, hb_den, hb_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  have ha_mul : (a_den : F) * D.a = (a_num : F) := by
    rw [← ha_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero ha_den)
  have hb_mul : (b_den : F) * D.b = (b_num : F) := by
    rw [← hb_frac]; exact mul_div_cancel₀ _ (by exact_mod_cast nonZeroDivisors.ne_zero hb_den)
  have ha_num_ne : (a_num : F) ≠ 0 := fun h ↦
    D.ha (by rw [← ha_frac, show (algebraMap (𝓞 F) F a_num) = 0 from h, zero_div])
  have hb_num_ne : (b_num : F) ≠ 0 := fun h ↦
    D.hb (by rw [← hb_frac, show (algebraMap (𝓞 F) F b_num) = 0 from h, zero_div])
  let M₀ : 𝓞 F := 2 * (d : 𝓞 F) * a_num * b_num
  have hM₀_ne : (M₀ : F) ≠ 0 := by
    simp only [M₀, map_mul, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd_coe_ne) ha_num_ne) hb_num_ne
  have hmem_int_mul : ∀ x ∈ carrier, ∀ z ∈ carrier, ∀ s : 𝓞 F,
      ∃ r : 𝓞 F, (r : F) = (s : F) * (2 * (x * z).re) := fun x hx z hz s ↦ by
    have h2 : ∃ r₀ : 𝓞 F, (r₀ : F) = 2 * (x * z).re := by
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one F (2 * (x * z).re) fun u ↦ ?_
      obtain ⟨M, hM⟩ := carrier.mul_mem hx hz u
      have htr : algebraMap F (New.LocField u) (2 * (x * z).re) =
          algebraMap (New.LocInt u) (New.LocField u) M.trace := by
        have hqre : (quatMap (algebraMap F (New.LocField u)) (x * z)).re =
            algebraMap F (New.LocField u) (x * z).re := rfl
        rw [map_mul, map_ofNat, ← hqre, ← quat_trace_eq_two_re D u (φ u), ← hM]
        simp [mMap, Matrix.trace, Fin.sum_univ_two]
      rw [← New.v_algebraMap_eq_valuation, htr]
      exact New.mem_LocInt.mp M.trace.prop
    obtain ⟨r₀, hr₀⟩ := h2
    exact ⟨s * r₀, by simp [hr₀]⟩
  have hcoord_mem : ∀ x ∈ carrier, ∃ c₀ c₁ c₂ c₃ : 𝓞 F,
      (c₀ : F) = (M₀ : F) * x.re ∧ (c₁ : F) = (M₀ : F) * x.imI ∧
      (c₂ : F) = (M₀ : F) * x.imJ ∧ (c₃ : F) = (M₀ : F) * x.imK := fun x hx ↦ by
    obtain ⟨c₀, hc₀⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • 1) (h𝒪_le h1_mem) (a_num * b_num)
    obtain ⟨c₁, hc₁⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitI) (h𝒪_le hI_mem) (a_den * b_num)
    obtain ⟨c₂, hc₂⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitJ) (h𝒪_le hJ_mem) (a_num * b_den)
    obtain ⟨c₃, hc₃⟩ := hmem_int_mul x hx (((d : 𝓞 F) : F) • quatUnitK) (h𝒪_le hK_mem) (-(a_den * b_den))
    have hsm (z : D.Carrier) : (x * (((d : 𝓞 F) : F) • z)).re = ((d : 𝓞 F) : F) * (x * z).re := by
      rw [mul_smul_comm]; rfl
    have hM₀_val : (M₀ : F) = 2 * ((d : 𝓞 F) : F) * (a_num : F) * (b_num : F) := by
      dsimp only [M₀]; push_cast; norm_cast
    have hxI : (x * quatUnitI).re = D.a * x.imI := by dsimp [quatUnitI]; simp
    have hxJ : (x * quatUnitJ).re = D.b * x.imJ := by dsimp [quatUnitJ]; simp
    have hxK : (x * quatUnitK).re = -(D.a * D.b * x.imK) := by dsimp [quatUnitK]; simp
    refine ⟨c₀, c₁, c₂, c₃, ?_, ?_, ?_, ?_⟩
    · rw [hc₀, hsm, hM₀_val]; push_cast; simp only [mul_one]; ring
    · rw [hc₁, hsm, hxI, hM₀_val]
      calc ((a_den * b_num : 𝓞 F) : F) * (2 * (((d : 𝓞 F) : F) * (D.a * x.imI)))
          = 2 * ((d : 𝓞 F) : F) * ((a_den : F) * D.a) * (b_num : F) * x.imI := by push_cast; ring
        _ = _ := by rw [ha_mul]
    · rw [hc₂, hsm, hxJ, hM₀_val]
      calc ((a_num * b_den : 𝓞 F) : F) * (2 * (((d : 𝓞 F) : F) * (D.b * x.imJ)))
          = 2 * ((d : 𝓞 F) : F) * (a_num : F) * ((b_den : F) * D.b) * x.imJ := by push_cast; ring
        _ = _ := by rw [hb_mul]
    · rw [hc₃, hsm, hxK, hM₀_val]
      calc ((-(a_den * b_den) : 𝓞 F) : F) * (2 * (((d : 𝓞 F) : F) * -(D.a * D.b * x.imK)))
          = 2 * ((d : 𝓞 F) : F) * ((a_den : F) * D.a) * ((b_den : F) * D.b) * x.imK := by push_cast; ring
        _ = _ := by rw [ha_mul, hb_mul]
  let P : Submodule (𝓞 F) D.Carrier :=
    { carrier := carrier, add_mem' := carrier.add_mem, zero_mem' := carrier.zero_mem
      smul_mem' := fun r x hx ↦ by
        change ((r : F) • x) ∈ carrier; rw [Algebra.smul_def]; exact carrier.mul_mem (hint_mem r) hx }
  let N₀ : Submodule (𝓞 F) D.Carrier := Submodule.span (𝓞 F)
    ({(M₀ : F)⁻¹ • 1, (M₀ : F)⁻¹ • quatUnitI, (M₀ : F)⁻¹ • quatUnitJ, (M₀ : F)⁻¹ • quatUnitK} : Set D.Carrier)
  have hP_le : P ≤ N₀ := fun x hx ↦ by
    obtain ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃⟩ := hcoord_mem x hx
    have h_smul (c : 𝓞 F) (e : D.Carrier) :
        c • ((M₀ : F)⁻¹ • e) = ((c : F) * (M₀ : F)⁻¹) • e := by
      change (c : F) • ((M₀ : F)⁻¹ • e) = _; rw [smul_smul]
    have hx_eq : x = c₀ • ((M₀ : F)⁻¹ • 1) + c₁ • ((M₀ : F)⁻¹ • quatUnitI) +
        c₂ • ((M₀ : F)⁻¹ • quatUnitJ) + c₃ • ((M₀ : F)⁻¹ • quatUnitK) := by
      rw [h_smul, h_smul, h_smul, h_smul, hc₀, hc₁, hc₂, hc₃,
        mul_comm (M₀ : F) x.re, mul_assoc, mul_inv_cancel₀ hM₀_ne, mul_one,
        mul_comm (M₀ : F) x.imI, mul_assoc, mul_inv_cancel₀ hM₀_ne, mul_one,
        mul_comm (M₀ : F) x.imJ, mul_assoc, mul_inv_cancel₀ hM₀_ne, mul_one,
        mul_comm (M₀ : F) x.imK, mul_assoc, mul_inv_cancel₀ hM₀_ne, mul_one]
      exact quat_decomp x
    rw [hx_eq]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have : IsNoetherian (𝓞 F) N₀ := isNoetherian_of_fg_of_noetherian N₀ (Submodule.fg_span (Set.toFinite _))
  have hP_fg : P.FG := by
    have hmap : (P.comap N₀.subtype).map N₀.subtype = P := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hP_le]
    rw [← hmap]; exact (IsNoetherian.noetherian _).map N₀.subtype
  obtain ⟨s, hs⟩ := hP_fg
  have hexists_fg : ∃ s : Finset D.Carrier, (∀ x ∈ s, x ∈ carrier) ∧
      ∀ x ∈ carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier) := by
    refine ⟨s, fun x hx ↦ by change x ∈ P; rw [← hs]; exact Submodule.subset_span hx, fun x hx ↦ ?_⟩
    obtain ⟨c, -, hcx⟩ := Submodule.mem_span_finset.mp (show x ∈ Submodule.span (𝓞 F) (s : Set D.Carrier) from hs.symm ▸ hx)
    exact ⟨fun y ↦ c y.1, by rw [← hcx]; exact (Finset.sum_attach s (fun y ↦ (c y : F) • y)).symm⟩
  let 𝒪_max : D.QuatOrder :=
    { carrier := carrier, int_mem := hint_mem, exists_fg := hexists_fg, span_eq_top := hspan_top }
  have hK_le : K ≤ D.adelicOrderUnits 𝒪_max := fun g hg v ↦ by
    have hg𝒪 := hK.1 hg v
    have hsub : D.localOrder 𝒪 v ≤ D.localOrder 𝒪_max v :=
      Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono h𝒪_le))
    exact ⟨hsub hg𝒪.1, hsub hg𝒪.2⟩
  refine ⟨𝒪_max, h𝒪_le, hK_le, fun u x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · let S_u : Subring (D.atFinPlace u) :=
      { carrier := { z | ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u), mMap u M = φ u z }
        one_mem' := ⟨1, by rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [mMap]⟩
        zero_mem' := ⟨0, by rw [map_zero]; ext i j; simp [mMap]⟩
        add_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma + Mb, by rw [map_add, ← hMa, ← hMb]; ext i j; simp [mMap]⟩
        neg_mem' := fun ⟨Ma, hMa⟩ ↦ ⟨-Ma, by rw [map_neg, ← hMa]; ext i j; simp [mMap]⟩
        mul_mem' := fun ⟨Ma, hMa⟩ ⟨Mb, hMb⟩ ↦ ⟨Ma * Mb, by rw [hmap_mul, hMa, hMb, map_mul]⟩ }
    have h_le_Su : D.localOrder 𝒪_max u ≤ S_u := Subring.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨r, rfl⟩; refine ⟨Matrix.scalar (Fin 2) r, ?_⟩
          simp only [Function.comp_apply, (φ u).commutes]
          ext i j; fin_cases i <;> fin_cases j <;> simp [mMap, Matrix.algebraMap_eq_diagonal])
      (by rintro _ ⟨y, hy, rfl⟩; exact hy u)
    exact h_le_Su hx
  · obtain ⟨M_x, hMx⟩ := hx
    have happrox (t : New.LocField u) : ∃ a : F,
        algebraMap F (New.𝔸f F) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t -
          algebraMap F (New.𝔸f F) a ∈ New.Ô F := New.exists_sub_mem_Ô _
    obtain ⟨a_re, ha_re⟩ := happrox x.re; obtain ⟨a_I, ha_I⟩ := happrox x.imI
    obtain ⟨a_J, ha_J⟩ := happrox x.imJ; obtain ⟨a_K, ha_K⟩ := happrox x.imK
    let y : D.Carrier :=
      ⟨((d : 𝓞 F) : F) * a_re, ((d : 𝓞 F) : F) * a_I,
       ((d : 𝓞 F) : F) * a_J, ((d : 𝓞 F) : F) * a_K⟩
    have hdiff_coord (t : New.LocField u) (a : F)
        (ha : algebraMap F (New.𝔸f F) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t -
          algebraMap F (New.𝔸f F) a ∈ New.Ô F) (w : New.FinPlace F) :
        ∃ c : New.LocInt w,
          New.singleAdele u t w - algebraMap F (New.LocField w) (((d : 𝓞 F) : F) * a) =
            algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * (c : New.LocField w) := by
      let c : New.LocInt w :=
        ⟨(algebraMap F (New.𝔸f F) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t -
            algebraMap F (New.𝔸f F) a) w,
          New.mem_LocInt.mpr (New.mem_Ô.mp ha w)⟩
      refine ⟨c, ?_⟩
      change _ = _ * ((algebraMap F (New.LocField w) ((d : 𝓞 F) : F)⁻¹ * New.singleAdele u t w -
        algebraMap F (New.LocField w) a))
      rw [map_mul, mul_sub, ← mul_assoc]
      simp only [← map_mul, mul_inv_cancel₀ hd_coe_ne, map_one, one_mul]
    have h_in_localOrder (w : New.FinPlace F) (z : D.atFinPlace w) (c₀ c₁ c₂ c₃ : New.LocInt w)
        (h0 : z.re = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₀)
        (h1 : z.imI = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₁)
        (h2 : z.imJ = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₂)
        (h3 : z.imK = algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c₃) :
        z ∈ D.localOrder 𝒪 w := by
      have hterm (c : New.LocField w) (q : D.Carrier) :
          algebraMap (New.LocField w) (D.atFinPlace w) c *
            quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • q) =
          (algebraMap F (New.LocField w) ((d : 𝓞 F) : F) * c) •
            quatMap (algebraMap F (New.LocField w)) q := by
        have h_alg : algebraMap (New.LocField w) (D.atFinPlace w) c = c • (1 : D.atFinPlace w) :=
          Algebra.algebraMap_eq_smul_one c
        rw [h_alg, smul_mul_assoc, one_mul]
        have hqsm : quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • q) =
            algebraMap F (New.LocField w) ((d : 𝓞 F) : F) •
              quatMap (algebraMap F (New.LocField w)) q := by
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
            exact map_mul (algebraMap F (New.LocField w)) _ _
        rw [hqsm, smul_smul, mul_comm c]
      have hz_eq : z =
          algebraMap (New.LocField w) (D.atFinPlace w) (c₀ : New.LocField w) *
            quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • 1) +
          algebraMap (New.LocField w) (D.atFinPlace w) (c₁ : New.LocField w) *
            quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • quatUnitI) +
          algebraMap (New.LocField w) (D.atFinPlace w) (c₂ : New.LocField w) *
            quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • quatUnitJ) +
          algebraMap (New.LocField w) (D.atFinPlace w) (c₃ : New.LocField w) *
            quatMap (algebraMap F (New.LocField w)) (((d : 𝓞 F) : F) • quatUnitK) := by
        rw [hterm, hterm, hterm, hterm]
        ext <;> simp [quatMap, quatUnitI, quatUnitJ, quatUnitK, h0, h1, h2, h3]
      have hsc (c : New.LocInt w) (q : D.Carrier) (hq : q ∈ 𝒪.carrier) :
          algebraMap (New.LocField w) (D.atFinPlace w) (c : New.LocField w) *
            quatMap (algebraMap F (New.LocField w)) q ∈ D.localOrder 𝒪 w :=
        Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨c, rfl⟩))
          (Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩))
      rw [hz_eq]; exact add_mem (add_mem (add_mem
        (hsc c₀ _ h1_mem) (hsc c₁ _ hI_mem)) (hsc c₂ _ hJ_mem)) (hsc c₃ _ hK_mem)
    obtain ⟨cu_re, hcu_re⟩ := hdiff_coord x.re a_re ha_re u
    obtain ⟨cu_I, hcu_I⟩ := hdiff_coord x.imI a_I ha_I u
    obtain ⟨cu_J, hcu_J⟩ := hdiff_coord x.imJ a_J ha_J u
    obtain ⟨cu_K, hcu_K⟩ := hdiff_coord x.imK a_K ha_K u
    simp only [New.singleAdele_same] at hcu_re hcu_I hcu_J hcu_K
    have hdiff_in_𝒪u : x - quatMap (algebraMap F (New.LocField u)) y ∈ D.localOrder 𝒪 u :=
      h_in_localOrder u _ cu_re cu_I cu_J cu_K hcu_re hcu_I hcu_J hcu_K
    have hy_mem_carrier : y ∈ carrier := fun w ↦ by
      by_cases hw : w = u
      · subst hw
        obtain ⟨M_diff, hM_diff, -⟩ := (hK.2.1 w _).mp hdiff_in_𝒪u
        refine ⟨M_x - M_diff, ?_⟩
        rw [show mMap w (M_x - M_diff) = mMap w M_x - mMap w M_diff from by ext i j; simp [mMap],
          show mMap w M_x = M_x.map _ from rfl, show mMap w M_diff = M_diff.map _ from rfl,
          hMx, hM_diff, ← map_sub, sub_sub_cancel]
      · obtain ⟨cw_re, hcw_re⟩ := hdiff_coord x.re a_re ha_re w
        obtain ⟨cw_I, hcw_I⟩ := hdiff_coord x.imI a_I ha_I w
        obtain ⟨cw_J, hcw_J⟩ := hdiff_coord x.imJ a_J ha_J w
        obtain ⟨cw_K, hcw_K⟩ := hdiff_coord x.imK a_K ha_K w
        simp only [New.singleAdele_of_ne hw, zero_sub] at hcw_re hcw_I hcw_J hcw_K
        have hneg (t1 t2 : New.LocField w) (h : -t1 = t2) : t1 = -t2 := by rw [← h, neg_neg]
        have h_in_𝒪w : quatMap (algebraMap F (New.LocField w)) y ∈ D.localOrder 𝒪 w :=
          h_in_localOrder w _ (-cw_re) (-cw_I) (-cw_J) (-cw_K)
            ((hneg _ _ hcw_re).trans (mul_neg _ _).symm)
            ((hneg _ _ hcw_I).trans (mul_neg _ _).symm)
            ((hneg _ _ hcw_J).trans (mul_neg _ _).symm)
            ((hneg _ _ hcw_K).trans (mul_neg _ _).symm)
        exact (hK.2.1 w _).mp h_in_𝒪w |>.elim fun M hM ↦ ⟨M, hM.1⟩
    have hsub : D.localOrder 𝒪 u ≤ D.localOrder 𝒪_max u :=
      Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono h𝒪_le))
    have hy_in_max : quatMap (algebraMap F (New.LocField u)) y ∈ D.localOrder 𝒪_max u :=
      Subring.subset_closure (Or.inr ⟨y, hy_mem_carrier, rfl⟩)
    rw [← add_sub_cancel (quatMap (algebraMap F (New.LocField u)) y) x]
    exact Subring.add_mem _ hy_in_max (hsub hdiff_in_𝒪u)

end MaximalOrder

end Lib.HilbertGalois.BaseChange
