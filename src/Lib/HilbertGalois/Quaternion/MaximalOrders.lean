module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Existence of maximal orders in global quaternion algebras

Round-3 skeleton split from `Orders.lean`:
* `QuatAlg.exists_order`: every global quaternion algebra `D/F` admits at least one `𝓞_F`-order.
* `QuatAlg.order_trd_mem_int`: elements of any order have integral reduced trace and reduced norm.
* `QuatAlg.exists_maximalOrder`: every global quaternion algebra `D/F` admits a maximal `𝓞_F`-order
  (ascending-chain / Noetherian argument inside the trace-dual lattice).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma exists_order_with_basis (D : QuatAlg F) :
    ∃ (𝒪 : D.QuatOrder) (d : 𝓞 F), d ≠ 0 ∧
      (⟨0, (d : F), 0, 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (⟨0, 0, (d : F), 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (⟨0, 0, 0, (d : F) ^ 2⟩ : D.Carrier) ∈ 𝒪.carrier := by
  classical
  obtain ⟨a₀, d₁, hd₁_mem, ha₀⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b₀, d₂, hd₂_mem, hb₀⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  let d : 𝓞 F := d₁ * d₂
  have hd₁ : (d₁ : F) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₁_mem
  have hd₂ : (d₂ : F) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₂_mem
  have hd : d ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hd₁_mem) (nonZeroDivisors.ne_zero hd₂_mem)
  have hd_coe : (d : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
  let A' : 𝓞 F := d * d₂ * a₀
  let B' : 𝓞 F := d * d₁ * b₀
  have hA' : (d : F) ^ 2 * D.a = algebraMap (𝓞 F) F A' := by
    rw [← ha₀]; push_cast [d, A']; field_simp [hd₁]
  have hB' : (d : F) ^ 2 * D.b = algebraMap (𝓞 F) F B' := by
    rw [← hb₀]; push_cast [d, B']; field_simp [hd₂]
  let b : Fin 4 → D.Carrier :=
    ![⟨1, 0, 0, 0⟩, ⟨0, (d : F), 0, 0⟩, ⟨0, 0, (d : F), 0⟩, ⟨0, 0, 0, (d : F) ^ 2⟩]
  let S_add : AddSubgroup D.Carrier :=
    { carrier := {x | ∃ c : Fin 4 → 𝓞 F, x = ∑ m : Fin 4, (c m : F) • b m}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by simp [add_smul]⟩
      neg_mem' := by
        rintro x ⟨c, rfl⟩
        exact ⟨-c, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by simp⟩ }
  have hsmul : ∀ (r : 𝓞 F) {x : D.Carrier}, x ∈ S_add → (r : F) • x ∈ S_add := by
    rintro r x ⟨c, rfl⟩
    refine ⟨fun m ↦ r * c m, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]; push_cast; rfl
  have hb_mem (m : Fin 4) : b m ∈ S_add := by
    refine ⟨Pi.single m 1, ?_⟩
    rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [Pi.single_eq_of_ne hn])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp
  have hmul_b (m n : Fin 4) : b m * b n ∈ S_add := by
    suffices h : ∃ (r : 𝓞 F) (p : Fin 4), b m * b n = (r : F) • b p by
      obtain ⟨r, p, hrp⟩ := h
      rw [hrp]; exact hsmul r (hb_mem p)
    have hsmul_coord (r : 𝓞 F) (p : Fin 4) : (r : F) • b p =
        ⟨algebraMap (𝓞 F) F r * (b p).re, algebraMap (𝓞 F) F r * (b p).imI,
         algebraMap (𝓞 F) F r * (b p).imJ, algebraMap (𝓞 F) F r * (b p).imK⟩ := by
      ext <;> simp [Algebra.smul_def]
    have h1_smul (p : Fin 4) : ((1 : 𝓞 F) : F) • b p = b p := by simp
    have hn1_smul (p : Fin 4) : ((-1 : 𝓞 F) : F) • b p = -b p := by simp
    fin_cases m <;> fin_cases n
    · exact ⟨1, 0, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · exact ⟨1, 1, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · exact ⟨1, 2, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · exact ⟨1, 3, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · exact ⟨1, 1, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · refine ⟨A', 0, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · rw [← hA']; ring
      all_goals ring
    · exact ⟨1, 3, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · refine ⟨A', 2, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · ring
      · ring
      · rw [← hA']; ring
      · ring
    · exact ⟨1, 2, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · exact ⟨-1, 3, by rw [hn1_smul]; ext <;> dsimp [b] <;> ring⟩
    · refine ⟨B', 0, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · rw [← hB']; ring
      all_goals ring
    · refine ⟨-B', 1, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · ring
      · rw [map_neg, ← hB']; ring
      · ring
      · ring
    · exact ⟨1, 3, by rw [h1_smul]; ext <;> dsimp [b] <;> ring⟩
    · refine ⟨-A', 2, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · ring
      · ring
      · rw [map_neg, ← hA']; ring
      · ring
    · refine ⟨B', 1, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · ring
      · rw [← hB']; ring
      · ring
      · ring
    · refine ⟨-(A' * B'), 0, ?_⟩; rw [hsmul_coord]; ext <;> dsimp [b]
      · rw [map_neg, map_mul, ← hA', ← hB']; ring
      all_goals ring
  let S : Subring D.Carrier :=
    { S_add with
      one_mem' := hb_mem 0
      mul_mem' := by
        rintro x y ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        rw [Finset.sum_mul]
        refine AddSubgroup.sum_mem S_add fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine AddSubgroup.sum_mem S_add fun n _ ↦ ?_
        rw [smul_mul_smul]
        exact hsmul (c₁ m * c₂ n) (hmul_b m n) }
  have hb_inj : Function.Injective b := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp [b, QuaternionAlgebra.ext_iff, hd_coe] at h <;> simp_all
  let s : Finset D.Carrier := Finset.univ.image b
  refine ⟨{
    carrier := S
    int_mem := fun r ↦ ⟨Pi.single 0 r, by
      rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [Pi.single_eq_of_ne hn])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
      ext <;> simp [b, Algebra.smul_def]⟩
    exists_fg := ⟨s, fun y hy ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hb_mem m,
      fun x hx ↦ by
        obtain ⟨c, rfl⟩ := hx
        refine ⟨fun y ↦ if h : ∃ m : Fin 4, b m = y.1 then c h.choose else 0, ?_⟩
        rw [Finset.sum_coe_sort s (fun y ↦ ((if h : ∃ m : Fin 4, b m = y then c h.choose else 0 : 𝓞 F) : F) • y)]
        rw [Finset.sum_image (fun m _ n _ h ↦ hb_inj h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm : ∃ m', b m' = b m := ⟨m, rfl⟩
        simp only [hm, ↓reduceDIte, hb_inj hm.choose_spec]⟩
    span_eq_top := Submodule.eq_top_iff'.mpr fun x ↦ by
      have hx : x = x.re • b 0 + (x.imI / (d : F)) • b 1 +
          (x.imJ / (d : F)) • b 2 + (x.imK / (d : F) ^ 2) • b 3 := by
        ext <;> simp [b] <;> field_simp [hd_coe]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (hb_mem 0)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (hb_mem 1))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (hb_mem 2))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (hb_mem 3)))
  }, d, hd, hb_mem 1, hb_mem 2, hb_mem 3⟩

/-- Every global quaternion algebra `D/F` admits at least one `𝓞_F`-order
(e.g. `𝓞_F ⊕ 𝓞_F (d i) ⊕ 𝓞_F (d j) ⊕ 𝓞_F (d² k)` for a common denominator `d ∈ 𝓞_F \ {0}` of `a, b`). -/
theorem QuatAlg.exists_order (D : QuatAlg F) : Nonempty D.QuatOrder :=
  ⟨(exists_order_with_basis D).choose⟩

/-- Every element of a global `𝓞_F`-order `𝒪` has reduced trace and reduced norm in `𝓞_F`. -/
theorem QuatAlg.order_trd_nrd_mem_int (D : QuatAlg F) (𝒪 : D.QuatOrder)
    {x : D.Carrier} (hx : x ∈ 𝒪.carrier) :
    D.trd x ∈ Set.range (algebraMap (𝓞 F) F) ∧ D.nrd x ∈ Set.range (algebraMap (𝓞 F) F) := by
  classical
  obtain ⟨s, hs_mem, hs_fg⟩ := 𝒪.exists_fg
  choose A hA using fun y : s ↦ hs_fg (x * y.1) (𝒪.carrier.mul_mem hx (hs_mem y.1 y.2))
  let A_mat : Matrix s s (𝓞 F) := fun z y ↦ A y z
  let P : Polynomial (𝓞 F) := A_mat.charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic A_mat
  let PF : Polynomial F := P.map (algebraMap (𝓞 F) F)
  let B : Matrix s s (Polynomial F) := (A_mat.map (algebraMap (𝓞 F) F)).charmatrix
  have hPF_det : PF = B.det := by
    dsimp [PF, P, Matrix.charpoly, B]
    rw [Matrix.charmatrix_map]
    exact RingHom.map_det (Polynomial.mapRingHom (algebraMap (𝓞 F) F)) A_mat.charmatrix
  let φ : Polynomial F →+* D.Carrier := (Polynomial.aeval x).toRingHom
  have hφ_X : φ Polynomial.X = x := Polynomial.aeval_X x
  have hφ_C (c : F) : φ (Polynomial.C c) = algebraMap F D.Carrier c := Polynomial.aeval_C x c
  have hB_mul (y : s) : ∑ z : s, φ (B z y) * z.1 = 0 := by
    have hsum : ∑ z : s, φ (B z y) * z.1 =
        (∑ z : s, φ (Matrix.diagonal (fun _ : s ↦ Polynomial.X) z y) * z.1) -
        ∑ z : s, φ (Polynomial.C (algebraMap (𝓞 F) F (A_mat z y))) * z.1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by simp [B, Matrix.charmatrix_apply, sub_mul]
    rw [hsum]
    have h1 : ∑ z : s, φ (Matrix.diagonal (fun _ : s ↦ Polynomial.X) z y) * z.1 = x * y.1 := by
      rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [Matrix.diagonal_apply_ne _ hz])
        (fun h ↦ absurd (Finset.mem_univ y) h)]
      simp [hφ_X]
    have h2 : ∑ z : s, φ (Polynomial.C (algebraMap (𝓞 F) F (A_mat z y))) * z.1 = x * y.1 := by
      rw [hA y]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [hφ_C, Algebra.smul_def]
    rw [h1, h2, sub_self]
  have hdet_mul (w : s) : φ B.det * w.1 = 0 := by
    have h0 : ∑ y : s, φ (B.adjugate y w) * ∑ z : s, φ (B z y) * z.1 = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by rw [hB_mul y, mul_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul] at h0
    rw [Finset.sum_comm] at h0
    have hdiag (z : s) : (∑ y : s, B.adjugate y w * B z y) = if z = w then B.det else 0 := by
      have hmul := congrArg (fun M : Matrix s s (Polynomial F) ↦ M z w) (Matrix.mul_adjugate B)
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
      convert hmul using 1
      · exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      · split_ifs <;> simp
    have h0' : ∑ z : s, φ (if z = w then B.det else 0) * z.1 = 0 := by
      convert h0 using 1
      exact Finset.sum_congr rfl fun z _ ↦ by rw [← hdiag z, map_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single w (fun z _ hz ↦ by simp [hz])
      (fun h ↦ absurd (Finset.mem_univ w) h)] at h0'
    simpa using h0'
  have hPF_zero : Polynomial.aeval x PF = 0 := by
    obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
    change φ PF = 0
    rw [hPF_det, ← mul_one (φ B.det), hc, Finset.mul_sum]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [mul_smul_comm, hdet_mul w, smul_zero]
  have hch : x ^ 2 - (D.trd x) • x + algebraMap F D.Carrier (D.nrd x) = 0 := by
    ext <;> simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, sq] <;> ring
  by_cases hx_cent : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · have hx_coe : x = algebraMap F D.Carrier x.re := by ext <;> simp [hx_cent]
    have hev : Polynomial.eval₂ (algebraMap (𝓞 F) F) x.re P = 0 := by
      apply QuaternionAlgebra.coe_injective (c₁ := D.a) (c₂ := 0) (c₃ := D.b)
      change algebraMap F D.Carrier (Polynomial.eval₂ (algebraMap (𝓞 F) F) x.re P) = algebraMap F D.Carrier 0
      rw [map_zero, Polynomial.hom_eval₂, ← hx_coe]
      simpa [PF, Polynomial.aeval_def, Polynomial.eval₂_map] using hPF_zero
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP_monic, hev⟩
    refine ⟨⟨2 * r, ?_⟩, ⟨r ^ 2, ?_⟩⟩
    · rw [map_mul, map_ofNat, hr]; simp [QuatAlg.trd, quatTrd]
    · simp [QuatAlg.nrd, quatNrd, hx_cent, hr, sq]
  · let q : Polynomial F :=
      Polynomial.X ^ 2 - Polynomial.C (D.trd x) * Polynomial.X + Polynomial.C (D.nrd x)
    have hq_eq : q = Polynomial.X ^ 2 - (Polynomial.C (D.trd x) * Polynomial.X - Polynomial.C (D.nrd x)) := by ring
    have hq_monic : q.Monic := by
      have hdeg : (Polynomial.C (D.trd x) * Polynomial.X - Polynomial.C (D.nrd x)).degree <
          (Polynomial.X ^ 2 : Polynomial F).degree := by
        calc (Polynomial.C (D.trd x) * Polynomial.X - Polynomial.C (D.nrd x)).degree
            ≤ max (Polynomial.C (D.trd x) * Polynomial.X).degree (Polynomial.C (D.nrd x)).degree :=
              Polynomial.degree_sub_le _ _
          _ ≤ max (0 + 1) 0 := max_le_max
              ((Polynomial.degree_mul_le _ _).trans (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le))
              Polynomial.degree_C_le
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 : Polynomial F).degree := by simp
      rw [hq_eq]
      exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
    have hq_zero : Polynomial.aeval x q = 0 := by simpa [q, Algebra.smul_def] using hch
    have hdiv := Polynomial.modByMonic_add_div PF q
    set rem := PF %ₘ q
    have hq_deg : q.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero]
      have h1 : (Polynomial.C (D.trd x) * Polynomial.X - Polynomial.C (D.nrd x)).natDegree < 2 := by
        calc _ ≤ max (Polynomial.C (D.trd x) * Polynomial.X).natDegree (Polynomial.C (D.nrd x)).natDegree :=
                Polynomial.natDegree_sub_le _ _
          _ ≤ max (0 + 1) 0 := max_le_max
              (Polynomial.natDegree_mul_le.trans (add_le_add (by simp) Polynomial.natDegree_X_le)) (by simp)
          _ < 2 := by decide
      rw [hq_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using h1)]
      simp
    have hrem_natDeg : rem.natDegree < 2 := by
      by_cases hr0 : rem = 0
      · simp [hr0]
      · refine (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr ?_
        have hlt : rem.degree < q.degree := Polynomial.degree_modByMonic_lt PF hq_monic
        simpa [hq_deg] using hlt
    have hrem_eq : rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
      ext n
      rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrem_natDeg hn),
          Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
        simp [show n ≠ 0 by omega, show n ≠ 1 by omega]
    have hrem_eval : (rem.coeff 0) • (1 : D.Carrier) + (rem.coeff 1) • x = 0 := by
      have he := congrArg (Polynomial.aeval x) hdiv
      rw [hPF_zero, map_add, map_mul, hq_zero, zero_mul, add_zero] at he
      rw [hrem_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def] at he
      exact he
    have hrem_c1 : rem.coeff 1 = 0 := by
      have hi := congrArg QuaternionAlgebra.imI hrem_eval
      have hj := congrArg QuaternionAlgebra.imJ hrem_eval
      have hk := congrArg QuaternionAlgebra.imK hrem_eval
      simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
        QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero,
        smul_eq_mul, mul_zero, zero_add, mul_eq_zero] at hi hj hk
      by_contra h1
      exact hx_cent ⟨hi.resolve_left h1, hj.resolve_left h1, hk.resolve_left h1⟩
    have hrem_c0 : rem.coeff 0 = 0 := by
      rw [hrem_c1, zero_smul, add_zero] at hrem_eval
      simpa using congrArg QuaternionAlgebra.re hrem_eval
    have hrem0 : rem = 0 := by rw [hrem_eq, hrem_c0, hrem_c1]; simp
    have hq_dvd : q ∣ PF := (Polynomial.modByMonic_eq_zero_iff_dvd hq_monic).mp hrem0
    obtain ⟨q', hq'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := 𝓞 F) (K := F) hP_monic hq_dvd
    rw [hq_monic.leadingCoeff, Polynomial.C_1, mul_one] at hq'
    refine ⟨⟨-(q'.coeff 1), ?_⟩, ⟨q'.coeff 0, ?_⟩⟩
    · have h1 := congrArg (fun p : Polynomial F ↦ p.coeff 1) hq'
      simp [q, Polynomial.coeff_map] at h1
      rw [map_neg, h1, neg_neg]
    · have h0 := congrArg (fun p : Polynomial F ↦ p.coeff 0) hq'
      simpa [q, Polynomial.coeff_map] using h0

/-- Every global quaternion algebra `D/F` admits a maximal `𝓞_F`-order. -/
theorem QuatAlg.exists_maximalOrder (D : QuatAlg F) :
    ∃ 𝒪 : D.QuatOrder, D.IsMaximalOrder 𝒪 := by
  obtain ⟨𝒪₀, d, hd, he1, he2, he3⟩ := exists_order_with_basis D
  obtain ⟨a₀, d_a, hd_a, ha₀⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b₀, d_b, hd_b, hb₀⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ D.ha (by rw [← ha₀, h, map_zero, zero_div])
  have hb₀_ne : b₀ ≠ 0 := fun h ↦ D.hb (by rw [← hb₀, h, map_zero, zero_div])
  let N : 𝓞 F := 2 * d ^ 2 * a₀ * b₀
  have h2_ne : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hN_ne : N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne (pow_ne_zero 2 hd)) ha₀_ne) hb₀_ne
  have hN_coe : algebraMap (𝓞 F) F N ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hN_ne
  have hbound (𝒪 : D.QuatOrder) (h𝒪 : 𝒪₀.carrier ≤ 𝒪.carrier) {x : D.Carrier} (hx : x ∈ 𝒪.carrier) :
      algebraMap (𝓞 F) F N * x.re ∈ Set.range (algebraMap (𝓞 F) F) ∧
      algebraMap (𝓞 F) F N * x.imI ∈ Set.range (algebraMap (𝓞 F) F) ∧
      algebraMap (𝓞 F) F N * x.imJ ∈ Set.range (algebraMap (𝓞 F) F) ∧
      algebraMap (𝓞 F) F N * x.imK ∈ Set.range (algebraMap (𝓞 F) F) := by
    obtain ⟨r₀, hr₀⟩ := (D.order_trd_nrd_mem_int 𝒪 hx).1
    obtain ⟨r₁, hr₁⟩ := (D.order_trd_nrd_mem_int 𝒪 (𝒪.carrier.mul_mem hx (h𝒪 he1))).1
    obtain ⟨r₂, hr₂⟩ := (D.order_trd_nrd_mem_int 𝒪 (𝒪.carrier.mul_mem hx (h𝒪 he2))).1
    obtain ⟨r₃, hr₃⟩ := (D.order_trd_nrd_mem_int 𝒪 (𝒪.carrier.mul_mem hx (h𝒪 he3))).1
    have htr0 : 2 * x.re = algebraMap (𝓞 F) F r₀ := by
      rw [hr₀]; simp [QuatAlg.trd, quatTrd]
    have htr1 : 2 * D.a * algebraMap (𝓞 F) F d * x.imI = algebraMap (𝓞 F) F r₁ := by
      rw [hr₁]; simp [QuatAlg.trd, quatTrd]; ring
    have htr2 : 2 * D.b * algebraMap (𝓞 F) F d * x.imJ = algebraMap (𝓞 F) F r₂ := by
      rw [hr₂]; simp [QuatAlg.trd, quatTrd]; ring
    have htr3 : -(2 * D.a * D.b * algebraMap (𝓞 F) F d ^ 2 * x.imK) = algebraMap (𝓞 F) F r₃ := by
      rw [hr₃]; simp [QuatAlg.trd, quatTrd]; ring
    have hda : algebraMap (𝓞 F) F d_a * D.a = algebraMap (𝓞 F) F a₀ := by
      rw [← ha₀, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd_a)]
    have hdb : algebraMap (𝓞 F) F d_b * D.b = algebraMap (𝓞 F) F b₀ := by
      rw [← hb₀, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd_b)]
    refine ⟨⟨d ^ 2 * a₀ * b₀ * r₀, ?_⟩, ⟨d * d_a * b₀ * r₁, ?_⟩,
        ⟨d * d_b * a₀ * r₂, ?_⟩, ⟨-(d_a * d_b * r₃), ?_⟩⟩
    · simp only [N, map_mul, map_pow, map_ofNat, ← htr0]; ring
    · simp only [N, map_mul, map_pow, map_ofNat, ← htr1, ← hda]; ring
    · simp only [N, map_mul, map_pow, map_ofNat, ← htr2, ← hdb]; ring
    · simp only [N, map_mul, map_neg, map_pow, map_ofNat, ← htr3, ← hda, ← hdb]; ring
  let coord (x : D.Carrier) : Fin 4 → F :=
    ![algebraMap (𝓞 F) F N * x.re, algebraMap (𝓞 F) F N * x.imI,
      algebraMap (𝓞 F) F N * x.imJ, algebraMap (𝓞 F) F N * x.imK]
  have hcoord_inj : Function.Injective coord := fun x y h ↦ by
    ext
    · exact mul_left_cancel₀ hN_coe (congrFun h 0)
    · exact mul_left_cancel₀ hN_coe (congrFun h 1)
    · exact mul_left_cancel₀ hN_coe (congrFun h 2)
    · exact mul_left_cancel₀ hN_coe (congrFun h 3)
  let toLat (𝒪 : D.QuatOrder) : Submodule (𝓞 F) (Fin 4 → 𝓞 F) :=
    { carrier := {v | ∃ x ∈ 𝒪.carrier, (fun i ↦ algebraMap (𝓞 F) F (v i)) = coord x}
      zero_mem' := ⟨0, 𝒪.carrier.zero_mem, by ext i; fin_cases i <;> simp [coord]⟩
      add_mem' := by
        rintro v₁ v₂ ⟨x₁, hx₁, hv₁⟩ ⟨x₂, hx₂, hv₂⟩
        refine ⟨x₁ + x₂, 𝒪.carrier.add_mem hx₁ hx₂, ?_⟩
        ext i
        have h1 := congrFun hv₁ i; have h2 := congrFun hv₂ i
        fin_cases i <;> simp_all [coord, mul_add]
      smul_mem' := by
        rintro r v ⟨x, hx, hv⟩
        refine ⟨algebraMap F D.Carrier (r : F) * x, 𝒪.carrier.mul_mem (𝒪.int_mem r) hx, ?_⟩
        ext i
        have hi := congrFun hv i
        fin_cases i <;> simp_all [coord] <;> ring }
  let 𝒮 : Set (Submodule (𝓞 F) (Fin 4 → 𝓞 F)) :=
    {M | ∃ 𝒪 : D.QuatOrder, 𝒪₀.carrier ≤ 𝒪.carrier ∧ M = toLat 𝒪}
  obtain ⟨M₀, ⟨𝒪₁, h𝒪₁, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance 𝒮 ⟨toLat 𝒪₀, 𝒪₀, le_rfl, rfl⟩
  refine ⟨𝒪₁, fun 𝒪₂ h₁₂ ↦ ?_⟩
  have h𝒪₂ : 𝒪₀.carrier ≤ 𝒪₂.carrier := h𝒪₁.trans h₁₂
  have hle : toLat 𝒪₁ ≤ toLat 𝒪₂ := fun v ⟨x, hx, hv⟩ ↦ ⟨x, h₁₂ hx, hv⟩
  have heq : toLat 𝒪₁ = toLat 𝒪₂ := eq_of_le_of_not_lt hle (hmax (toLat 𝒪₂) ⟨𝒪₂, h𝒪₂, rfl⟩)
  intro x hx₂
  obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩⟩ := hbound 𝒪₂ h𝒪₂ hx₂
  let v : Fin 4 → 𝓞 F := ![r₀, r₁, r₂, r₃]
  have hv₂ : v ∈ toLat 𝒪₂ := ⟨x, hx₂, by ext i; fin_cases i <;> simp [v, coord, hr₀, hr₁, hr₂, hr₃]⟩
  rw [← heq] at hv₂
  obtain ⟨y, hy₁, hy_eq⟩ := hv₂
  have hxy : coord x = coord y := by
    ext i
    have h1 := congrFun hy_eq i
    fin_cases i <;> simp_all [v, coord]
  exact hcoord_inj hxy ▸ hy₁

end Lib.HilbertGalois
