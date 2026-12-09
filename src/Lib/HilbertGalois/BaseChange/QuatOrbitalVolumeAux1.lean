module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Auxiliary quaternion commutativity, integrality, and trace/det lemmas

Extracts algebraic and local order helper lemmas used across `QuatOrbitalVolume`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalVolumeAux1

variable {F : Type} [Field F] [NumberField F]

lemma volumeAux_exists_im_eq_mul_quat {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {c e : K}
    (hc : c ≠ 0) (he : e ≠ 0) (g x : ℍ[K, c, e])
    (hg : c * g.imI ^ 2 + e * g.imJ ^ 2 - c * e * g.imK ^ 2 ≠ 0) (hx : x * g = g * x) :
    ∃ β : K, x.imI = β * g.imI ∧ x.imJ = β * g.imJ ∧ x.imK = β * g.imK := by
  have hi := congrArg QuaternionAlgebra.imI hx; have hj := congrArg QuaternionAlgebra.imJ hx
  have hk := congrArg QuaternionAlgebra.imK hx
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] at hi hj hk
  have hJK := mul_left_cancel₀ (mul_ne_zero h2 he) (by linear_combination -hi : (2 * e) * (x.imJ * g.imK) = (2 * e) * (x.imK * g.imJ))
  have hIK := mul_left_cancel₀ (mul_ne_zero h2 hc) (by linear_combination hj : (2 * c) * (x.imI * g.imK) = (2 * c) * (x.imK * g.imI))
  have hIJ := mul_left_cancel₀ h2 (by linear_combination hk : 2 * (x.imI * g.imJ) = 2 * (x.imJ * g.imI))
  by_cases hgI : g.imI ≠ 0
  · exact ⟨x.imI / g.imI, by field_simp [hgI], by field_simp [hgI]; exact hIJ.symm, by field_simp [hgI]; exact hIK.symm⟩
  · by_cases hgJ : g.imJ ≠ 0
    · exact ⟨x.imJ / g.imJ, by field_simp [hgJ]; exact hIJ, by field_simp [hgJ], by field_simp [hgJ]; exact hJK.symm⟩
    · have hgK : g.imK ≠ 0 := fun h ↦ hg (by simp [not_not.mp hgI, not_not.mp hgJ, h])
      exact ⟨x.imK / g.imK, by field_simp [hgK]; exact hIK, by field_simp [hgK]; exact hJK, by field_simp [hgK]⟩

lemma volumeAux_commute_of_commute_quat {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {c e : K}
    (hc : c ≠ 0) (he : e ≠ 0) {g x y : ℍ[K, c, e]}
    (hg : c * g.imI ^ 2 + e * g.imJ ^ 2 - c * e * g.imK ^ 2 ≠ 0)
    (hx : x * g = g * x) (hy : y * g = g * y) : x * y = y * x := by
  obtain ⟨α, hαI, hαJ, hαK⟩ := volumeAux_exists_im_eq_mul_quat h2 hc he g x hg hx
  obtain ⟨β, hβI, hβJ, hβK⟩ := volumeAux_exists_im_eq_mul_quat h2 hc he g y hg hy
  ext <;> simp [hαI, hαJ, hαK, hβI, hβJ, hβK] <;> ring

lemma volumeAux_quatImSq_ne_of_reg {K : Type*} [Field K] {a b : K} {γ : ℍ[K, a, b]}
    (hreg : (2 * γ.re) ^ 2 ≠ 4 * quatNrd γ) :
    a * γ.imI ^ 2 + b * γ.imJ ^ 2 - a * b * γ.imK ^ 2 ≠ 0 := fun h0 ↦ hreg <| by
  have hnrd : quatNrd γ = γ.re ^ 2 - (a * γ.imI ^ 2 + b * γ.imJ ^ 2 - a * b * γ.imK ^ 2) := by
    change (γ * star γ).re = _; simp; ring
  rw [hnrd, h0, sub_zero]; ring

lemma volumeAux_commute_adelic_of_commute_diag (D : QuatAlg F) (γ : D.Carrierˣ)
    (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) {x y : D.QuatAdelic}
    (hx : x * D.diagEmb γ = D.diagEmb γ * x) (hy : y * D.diagEmb γ = D.diagEmb γ * y) :
    x * y = y * x := by
  have hsq := volumeAux_quatImSq_ne_of_reg hreg
  have hev (u : New.FinPlace F) : D.evalAt u x * D.evalAt u y = D.evalAt u y * D.evalAt u x := by
    apply Units.ext
    let f := algebraMap F (New.LocField u)
    have h2 : (2 : New.LocField u) ≠ 0 := by simp
    have hsq_u : f D.a * (quatMap f γ.val).imI ^ 2 + f D.b * (quatMap f γ.val).imJ ^ 2 -
        f D.a * f D.b * (quatMap f γ.val).imK ^ 2 ≠ 0 := by
      have h_eq : f (D.a * γ.val.imI ^ 2 + D.b * γ.val.imJ ^ 2 - D.a * D.b * γ.val.imK ^ 2) =
          f D.a * (quatMap f γ.val).imI ^ 2 + f D.b * (quatMap f γ.val).imJ ^ 2 -
          f D.a * f D.b * (quatMap f γ.val).imK ^ 2 := by simp [quatMap]
      rw [← h_eq]; exact (map_ne_zero_iff f f.injective).mpr hsq
    have hγu : (D.evalAt u (D.diagEmb γ)).val = quatMap f γ.val := QuaternionAlgebra.ext rfl rfl rfl rfl
    have hxu := congrArg (fun z : D.QuatAdelic ↦ (D.evalAt u z).val) hx
    have hyu := congrArg (fun z : D.QuatAdelic ↦ (D.evalAt u z).val) hy
    simp only [map_mul, Units.val_mul] at hxu hyu; rw [hγu] at hxu hyu
    exact volumeAux_commute_of_commute_quat h2 ((map_ne_zero_iff f f.injective).mpr D.ha)
      ((map_ne_zero_iff f f.injective).mpr D.hb) hsq_u hxu hyu
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;> (ext1 u; first
    | exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.re) (hev u)
    | exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imI) (hev u)
    | exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imJ) (hev u)
    | exact congrArg (fun w : (D.atFinPlace u)ˣ ↦ w.val.imK) (hev u))

lemma volumeAux_units_map_mem_range {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Injective f) (u : Sˣ) (hu : u.val ∈ Set.range f)
    (hu_inv : (u⁻¹).val ∈ Set.range f) : ∃ v : Rˣ, Units.map f.toMonoidHom v = u := by
  obtain ⟨x, hx⟩ := hu; obtain ⟨y, hy⟩ := hu_inv
  exact ⟨⟨x, y, hf (by rw [map_mul, hx, hy, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]),
    hf (by rw [map_mul, hy, hx, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])⟩, Units.ext hx⟩

lemma volumeAux_minpoly_eq_of_monic_deg_two {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (hsc : ∀ r : K, M ≠ r • 1) {q : Polynomial K} (hq_mon : q.Monic) (hq_deg : q.natDegree = 2)
    (hq_ev : q.aeval M = 0) : minpoly K M = q := by
  have h_int : IsIntegral K M := ⟨q, hq_mon, hq_ev⟩
  have hmon := minpoly.monic h_int
  have hdeg_min : 2 ≤ (minpoly K M).natDegree := by
    by_contra hlt
    have hpos := minpoly.natDegree_pos h_int
    have h1 : (minpoly K M).natDegree = 1 := by omega
    have hmin_eq : minpoly K M = Polynomial.X + Polynomial.C ((minpoly K M).coeff 0) := by
      have hd1 : (minpoly K M).degree = 1 := by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, h1]; simp
      conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_eq_one hd1, hmon.leadingCoeff, Polynomial.C_1, one_mul]
    have haev := minpoly.aeval K M
    rw [hmin_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at haev
    exact hsc (-((minpoly K M).coeff 0)) ((eq_neg_of_add_eq_zero_left haev).trans (neg_smul _ _).symm)
  obtain ⟨r, hr⟩ := minpoly.dvd K M hq_ev
  have hr_mon : r.Monic := hmon.of_mul_monic_left (hr ▸ hq_mon)
  have hdeg_mul := hmon.natDegree_mul' hr_mon.ne_zero
  rw [← hr, hq_deg] at hdeg_mul
  rw [hr, hr_mon.natDegree_eq_zero.mp (by omega), mul_one]

lemma volumeAux_trace_det_mem_locInt_of_isIntegral {u : New.FinPlace F}
    {M : Matrix (Fin 2) (Fin 2) (New.LocField u)} (hM : IsIntegral (New.LocInt u) M) :
    Valued.v M.trace ≤ 1 ∧ Valued.v M.det ≤ 1 := by
  obtain ⟨p, hp_mon, hp_ev⟩ := hM
  have hp_K : (p.map (algebraMap (New.LocInt u) (New.LocField u))).aeval M = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have h2_le : Valued.v (2 : New.LocField u) ≤ 1 := New.mem_LocInt.mp (natCast_mem (New.LocInt u) 2)
  by_cases hsc : ∃ r : New.LocField u, M = r • 1
  · obtain ⟨r, rfl⟩ := hsc
    have h_sc : (p.map (algebraMap (New.LocInt u) (New.LocField u))).aeval (r • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u))) =
        ((p.map (algebraMap (New.LocInt u) (New.LocField u))).eval r) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one]; rfl
    have hr_int : IsIntegral (New.LocInt u) r := ⟨p, hp_mon, by
      rw [hp_K] at h_sc
      have h0 := congrFun (congrFun h_sc 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
        Matrix.zero_apply] at h0
      rw [Polynomial.eval₂_eq_eval_map]; exact h0.symm⟩
    obtain ⟨r', hr'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    have hvr : Valued.v r ≤ 1 := hr' ▸ New.mem_LocInt.mp r'.prop
    exact ⟨by rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, Valuation.map_mul]; exact mul_le_one' hvr h2_le,
      by rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Valuation.map_pow]; exact pow_le_one' hvr 2⟩
  · have hcp_eq := volumeAux_minpoly_eq_of_monic_deg_two (not_exists.mp hsc) M.charpoly_monic
      (Matrix.charpoly_natDegree_eq_dim M) M.aeval_self_charpoly
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (New.LocField u) hp_mon
      (hcp_eq ▸ minpoly.dvd (New.LocField u) M hp_K)
    rw [M.charpoly_monic.leadingCoeff, Polynomial.C_1, mul_one, Matrix.charpoly_fin_two] at hg'
    have htr := congrArg (fun q : Polynomial (New.LocField u) ↦ q.coeff 1) hg'
    have hdt := congrArg (fun q : Polynomial (New.LocField u) ↦ q.coeff 0) hg'
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, OfNat.one_ne_ofNat, ↓reduceIte,
      OfNat.zero_ne_ofNat, one_ne_zero, zero_ne_one, zero_sub, neg_zero, add_zero, zero_add,
      Polynomial.coeff_map] at htr hdt
    exact ⟨by rw [← Valuation.map_neg, ← htr]; exact New.mem_LocInt.mp (g'.coeff 1).prop,
      by rw [← hdt]; exact New.mem_LocInt.mp (g'.coeff 0).prop⟩

lemma volumeAux_localOrder_trace_det {D : QuatAlg F} {𝒪 : D.QuatOrder} {u : New.FinPlace F}
    (k : (D.atFinPlace u)ˣ) (hk : k.val ∈ D.localOrder 𝒪 u) (hkinv : (k⁻¹).val ∈ D.localOrder 𝒪 u)
    (φu : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) :
    Valued.v (φu k.val).trace ≤ 1 ∧ Valued.v (φu k.val).det = 1 := by
  classical
  let R := New.LocInt u; let Ku := New.LocField u; let M2 := Matrix (Fin 2) (Fin 2) Ku
  obtain ⟨s, hs_mem, hs_gen⟩ := 𝒪.exists_fg
  let emb := algebraMap F Ku; let ψ : D.Carrier → M2 := fun x ↦ φu (quatMap emb x)
  let Av : AddSubgroup M2 :=
    { carrier := {m | ∃ c : s → R, m = ∑ y : s, (c y : Ku) • ψ y.1}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Finset.sum_neg_distrib]⟩ }
  have hsmul : ∀ (r : R) {m : M2}, m ∈ Av → (r : Ku) • m ∈ Av := by
    intro r m ⟨c, hc⟩
    exact ⟨fun y ↦ r * c y, by
      rw [hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [Subring.coe_mul, smul_smul]⟩
  have hq_mem : ∀ q ∈ 𝒪.carrier, ψ q ∈ Av := fun q hq ↦ by
    obtain ⟨c, hc⟩ := hs_gen q hq
    refine ⟨fun y ↦ ⟨emb (c y : F), New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact intValuation_le_one u (c y))⟩, ?_⟩
    have hqm : quatMap emb q = ∑ y : s, emb (c y : F) • quatMap emb y.1 := by
      conv_lhs => rw [hc]
      rw [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
        ext <;> simp [quatMap, emb, Algebra.smul_def, map_mul]
    simp only [ψ, hqm, map_sum, map_smul]
  let S : Subalgebra R M2 :=
    { Av with
      algebraMap_mem' := fun r ↦ by
        have hm := hsmul r (hq_mem 1 𝒪.carrier.one_mem)
        simp only [ψ, map_one] at hm
        rw [Algebra.algebraMap_eq_smul_one, Subring.smul_def]
        exact hm
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        rw [Finset.sum_mul]; refine Av.sum_mem fun y₁ _ ↦ ?_; rw [Finset.mul_sum]; refine Av.sum_mem fun y₂ _ ↦ ?_
        have hmul : ((c₁ y₁ : Ku) • ψ y₁.1) * ((c₂ y₂ : Ku) • ψ y₂.1) = ((c₁ y₁ * c₂ y₂ : R) : Ku) • ψ (y₁.1 * y₂.1) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, Subring.coe_mul]; congr 1; simp only [ψ, ← map_mul]
        rw [hmul]; exact hsmul _ (hq_mem _ (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂.1 y₂.2))) }
  have hfg : S.toSubmodule.FG := ⟨s.image ψ, le_antisymm
    (Submodule.span_le.mpr fun _ hm ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact hq_mem y (hs_mem y hy))
    (by rintro _ ⟨c, rfl⟩; exact Submodule.sum_mem _ fun y _ ↦
      Submodule.smul_mem _ (c y) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ y.2))))⟩
  have hmemS : ∀ z ∈ D.localOrder 𝒪 u, φu z ∈ S := fun z hz ↦
    (Subring.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨r, rfl⟩; change φu (algebraMap Ku _ (r : Ku)) ∈ S; rw [φu.commutes]; exact S.algebraMap_mem r)
      (by rintro _ ⟨q, hq, rfl⟩; exact hq_mem q hq)) : D.localOrder 𝒪 u ≤ S.toSubring.comap φu.toRingHom) hz
  have h1 := volumeAux_trace_det_mem_locInt_of_isIntegral (IsIntegral.of_mem_of_fg S hfg _ (hmemS k.val hk))
  have h2 := volumeAux_trace_det_mem_locInt_of_isIntegral (IsIntegral.of_mem_of_fg S hfg _ (hmemS (k⁻¹).val hkinv))
  have hmul_det : (φu k.val).det * (φu (k⁻¹).val).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, Matrix.det_one]
  refine ⟨h1.1, le_antisymm h1.2 (le_of_not_gt fun hlt ↦ ?_)⟩
  have : Valued.v (1 : Ku) < 1 := by rw [← hmul_det, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2.2
  simp at this

lemma volumeAux_trace_det_quatMap {D : QuatAlg F} {u : New.FinPlace F}
    (φu : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (x : D.Carrier) :
    (φu (quatMap (algebraMap F (New.LocField u)) x)).trace =
      algebraMap F (New.LocField u) (2 * x.re) ∧
    (φu (quatMap (algebraMap F (New.LocField u)) x)).det =
      algebraMap F (New.LocField u) (D.nrd x) := by
  let f := algebraMap F (New.LocField u); let M := φu (quatMap f x)
  have hnrd_eq : D.nrd x = x.re ^ 2 - (D.a * x.imI ^ 2 + D.b * x.imJ ^ 2 - D.a * D.b * x.imK ^ 2) := by
    change (x * star x).re = _
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    ring
  have hx2 : (quatMap f x) ^ 2 - f (2 * x.re) • quatMap f x + f (D.nrd x) • 1 = 0 := by
    have hx2_F : x ^ 2 - (2 * x.re) • x + D.nrd x • (1 : D.Carrier) = 0 := by
      rw [hnrd_eq]; ext <;> simp [sq] <;> ring
    have hsm : ∀ (c : F) (y : D.Carrier), quatMap f (c • y) = f c • quatMap f y := fun c y ↦ by
      ext <;> simp [quatMap]
    have hmap := congrArg (quatMap f) hx2_F
    simpa [map_add, map_sub, map_pow, map_one, map_zero, hsm] using hmap
  have hM2 : M ^ 2 - f (2 * x.re) • M + f (D.nrd x) • 1 = 0 := by
    have := congrArg φu hx2; simpa [M, map_add, map_sub, map_pow, map_smul, map_one] using this
  by_cases hsc : ∃ r : New.LocField u, M = r • 1
  · obtain ⟨r, hr⟩ := hsc
    have him : quatMap f x = algebraMap (New.LocField u) (D.atFinPlace u) r :=
      φu.injective (hr.trans (by simp [Algebra.algebraMap_eq_smul_one]))
    have hr_eq : r = f x.re := by simpa [quatMap] using (congrArg QuaternionAlgebra.re him).symm
    have hI : x.imI = 0 := f.injective (by simpa [quatMap] using congrArg QuaternionAlgebra.imI him)
    have hJ : x.imJ = 0 := f.injective (by simpa [quatMap] using congrArg QuaternionAlgebra.imJ him)
    have hK : x.imK = 0 := f.injective (by simpa [quatMap] using congrArg QuaternionAlgebra.imK him)
    have hnrd : D.nrd x = x.re ^ 2 := by rw [hnrd_eq, hI, hJ, hK]; ring
    have hM_def : φu (quatMap (algebraMap F (New.LocField u)) x) = M := rfl
    rw [hM_def, hr, hr_eq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin,
      Nat.cast_ofNat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hnrd]
    exact ⟨by rw [map_mul, map_ofNat, mul_comm], by rw [map_pow]⟩
  · let q : Polynomial (New.LocField u) :=
      Polynomial.X ^ 2 - (Polynomial.C (f (2 * x.re)) * Polynomial.X - Polynomial.C (f (D.nrd x)))
    have hlt : (Polynomial.C (f (2 * x.re)) * Polynomial.X - Polynomial.C (f (D.nrd x))).degree <
        (Polynomial.X ^ 2 : Polynomial (New.LocField u)).degree :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by simp)) (Polynomial.degree_C_le.trans_lt (by simp)))
    have hq_deg : q.natDegree = 2 := by
      have hdeg1 : (Polynomial.C (f (2 * x.re)) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, le_refl])
      have hnd_lt : (Polynomial.C (f (2 * x.re)) * Polynomial.X - Polynomial.C (f (D.nrd x))).natDegree <
          (Polynomial.X ^ 2 : Polynomial (New.LocField u)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (hdeg1.trans_lt (by norm_num)) (by simp))
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnd_lt, Polynomial.natDegree_X_pow]
    have hq_ev : q.aeval M = 0 := by
      simp only [q, map_sub, map_pow, Polynomial.aeval_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [sub_sub_eq_add_sub, ← sub_add_eq_add_sub]; exact hM2
    have hcp : M.charpoly = q :=
      (volumeAux_minpoly_eq_of_monic_deg_two (not_exists.mp hsc) M.charpoly_monic
        (Matrix.charpoly_natDegree_eq_dim M) M.aeval_self_charpoly).symm.trans
      (volumeAux_minpoly_eq_of_monic_deg_two (not_exists.mp hsc) ((Polynomial.monic_X_pow 2).sub_of_left hlt)
        hq_deg hq_ev)
    rw [Matrix.charpoly_fin_two] at hcp
    have htr := congrArg (fun p : Polynomial (New.LocField u) ↦ p.coeff 1) hcp
    have hdt := congrArg (fun p : Polynomial (New.LocField u) ↦ p.coeff 0) hcp
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, OfNat.one_ne_ofNat, ↓reduceIte,
      OfNat.zero_ne_ofNat, one_ne_zero, zero_ne_one, zero_sub, sub_zero, add_zero,
      zero_add, neg_neg] at htr hdt
    exact ⟨by linear_combination -htr, hdt⟩

lemma volumeAux_twisted_norm_comm {G : Type*} [Group G] (θ : G →* G) (N : ℕ → G → G)
    (h0 : ∀ x, N 0 x = 1) (hs : ∀ n x, N (n + 1) x = x * θ (N n x))
    {d t : G} (ht : t⁻¹ * d * θ t = d) : ∀ n, N n d * (θ^[n] t) = t * N n d := by
  have hstep : d * θ t = t * d := by calc d * θ t = t * (t⁻¹ * d * θ t) := by group
    _ = t * d := by rw [ht]
  intro n; induction n with
  | zero => simp [h0]
  | succ n ih => rw [hs, Function.iterate_succ_apply', mul_assoc, ← map_mul, ih, map_mul, ← mul_assoc, hstep, mul_assoc]

end OrbitalVolumeAux1
end Lib.HilbertGalois.BaseChange
