module

public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Mathlib.Algebra.Order.Star.Int

/-!
# Norm-one adelic embedding `D¹(𝔸_f) ↪ G'(𝔸_f)` and split-place unramifiedness

* `carayolQuatNormOne D`, `carayolD1ToSimil`: canonical injective homomorphism `D¹(𝔸_F^f) →* G'(𝔸_f)`
  of scale `1`.
* `cmCompositum_places_above_eq_pair`: at most `{w, star w}` lie above `w.below F` in `E_d / F`.
* `v_carayolLocFieldIncl_of_isSplit`: `carayolLocFieldIncl d w` preserves `Valued.v` whenever
  `star w ≠ w` (ramification index `e = 1`).
* `quatNrd_phi_symm_eq_det`: `quatNrd (φ.symm M) = M.det` for any `φ : ℍ[K, c₁, 0, c₃] ≃ₐ[K] M₂(K)`.
* `carayolSimilIwahoriU_eq_d1ToSimil`: norm-1 identification of `carayolSimilIwahoriU` (`U_t`)
  with `D.diagAtPlace (w.below F) φ_v ϖ ϖ⁻¹` (no `E_d`-character twist).
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section NormOneAndSplitPlaces

/-- Norm-one finite-adelic quaternion subgroup `D¹(𝔸_F^f) = {g ∈ Dˣ(𝔸_F^f) | nrd g = 1}`. -/
def carayolQuatNormOne (D : QuatAlg F) : Subgroup D.QuatAdelic where
  carrier := {g | quatNrd g.val = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change quatNrd (a.val * b.val) = 1
    rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change quatNrd a.val = 1 at ha
    have h1 : quatNrd a.val * quatNrd (a⁻¹ : D.QuatAdelic).val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    change quatNrd (a⁻¹ : D.QuatAdelic).val = 1
    rwa [ha, one_mul] at h1

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma mem_carayolQuatNormOne_iff {D : QuatAlg F} {g : D.QuatAdelic} :
    g ∈ carayolQuatNormOne D ↔ ∀ v : New.FinPlace F, quatNrd (D.evalAt v g).val = 1 := by
  have hcomp (v : New.FinPlace F) :
      quatNrd (D.evalAt v g).val = New.evalAt v (quatNrd g.val) := by
    change quatNrd (quatMap (New.evalAt v) g.val) = New.evalAt v (quatNrd g.val)
    rcases g.val with ⟨_, _, _, _⟩
    simp only [quatNrd, quatMap, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      map_add, map_sub, map_mul, map_neg, mul_neg, zero_mul, add_zero]
    rfl
  constructor
  · intro hg v
    have hg' : quatNrd g.val = 1 := hg
    rw [hcomp v, hg', map_one]
  · intro hv
    show quatNrd g.val = 1
    refine Subtype.ext (funext fun v ↦ ?_)
    have hv' := hv v
    rw [hcomp v] at hv'
    exact hv'

/-- Canonical embedding `D¹(𝔸_F^f) →* G'(𝔸_f)` of scale `1`. -/
def carayolD1ToSimil {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolQuatNormOne D →* carayolSimilAdelic D d where
  toFun g := ⟨carayolQuatInclAdelic D (cmCompositum F d) g.1,
    carayolQuatNormOne_mem_simil (mem_carayolQuatNormOne_iff.mp g.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

theorem carayolD1ToSimil_scale_eq_one {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolQuatNormOne D) :
    carayolSimilScaleVal (carayolD1ToSimil d g) = 1 := by
  let E := cmCompositum F d
  have hspec := (carayolD1ToSimil d g).property.choose_spec.choose_spec.2
  have h1 : (carayolD1ToSimil d g).val.val * carayolStarAdelic (carayolD1ToSimil d g).val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((1 : ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    have hstar : g.1.val * star g.1.val = 1 := by
      have h : g.1.val * star g.1.val = ⟨quatNrd g.1.val, 0, 0, 0⟩ := by
        rcases g.1.val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
      have hg2 : quatNrd g.1.val = 1 := g.2
      rw [h, hg2]; rfl
    change carayolQuatInclRing D E g.1.val * carayolStarAdelic (carayolQuatInclRing D E g.1.val) = _
    rw [carayolStarAdelic_quatIncl (cmCompositum_star_algebraMap F d), ← map_mul, hstar, map_one]
    simp [carayolCMInclAdelic]
  have hinj_cm : Function.Injective (carayolCMInclAdelic D E) := fun _ _ hxy ↦
    congrArg QuaternionAlgebra.re hxy
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) one_pos
    (New.adeleMap_injective (algebraMap ℚ E) (hinj_cm (hspec.symm.trans h1)))

theorem carayolD1ToSimil_injective {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    Function.Injective (carayolD1ToSimil (D := D) d) := fun a b hab ↦ by
  have hval : carayolQuatInclRing D (cmCompositum F d) a.1.val =
      carayolQuatInclRing D (cmCompositum F d) b.1.val :=
    congrArg (fun u : carayolSimilAdelic D d ↦ u.1.val) hab
  have hinj := New.adeleMap_injective (algebraMap F (cmCompositum F d))
  exact Subtype.ext (Units.ext (QuaternionAlgebra.ext
    (hinj (congrArg QuaternionAlgebra.re hval))
    (hinj (congrArg QuaternionAlgebra.imI hval))
    (hinj (congrArg QuaternionAlgebra.imJ hval))
    (hinj (congrArg QuaternionAlgebra.imK hval))))

/-- In the quadratic CM extension `E_d / F`, at most `{w, star w}` lie above `w.below F`. -/
theorem cmCompositum_places_above_eq_pair {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w w' : New.FinPlace (cmCompositum F d)}
    (hb : w'.below F = w.below F) : w' = w ∨ w' = star w := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have : Algebra.IsQuadraticExtension F E := ⟨cmCompositum_finrank_eq_two F hd⟩
  have hsub : ∀ x ∈ w'.asIdeal, x ∈ w.asIdeal ∨ x ∈ (star w).asIdeal := fun x hx ↦ by
    have hfix : star ((x * star x : 𝓞 E) : E) = ((x * star x : 𝓞 E) : E) := by simp [mul_comm]
    have hmem := (NumberField.IsCMField.complexConj_eq_self_iff E _).mp hfix
    let a : F := (NumberField.CMExtension.equivMaximalRealSubfield F E).symm ⟨_, hmem⟩
    have ha : algebraMap F E a = ((x * star x : 𝓞 E) : E) :=
      NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply F E ⟨_, hmem⟩
    have hint : IsIntegral ℤ a := New.algebraMap_mem_Ô.mp <| (New.adeleMap_mem_Ô (f := algebraMap F E)).mp <| by
      rw [New.adeleMap_algebraMap, ha]; exact New.coe_mem_Ô (x * star x)
    let a₀ : 𝓞 F := ⟨a, hint⟩
    have ha₀ : RingOfIntegers.mapRingHom (algebraMap F E) a₀ = x * star x := RingOfIntegers.ext ha
    have ha₀_w' : a₀ ∈ (w'.below F).asIdeal := by
      rw [New.FinPlace.mem_comap, ha₀]; exact w'.asIdeal.mul_mem_right _ hx
    rw [hb, New.FinPlace.mem_comap, ha₀] at ha₀_w'
    rcases w.isPrime.mem_or_mem ha₀_w' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (New.mem_star_place.mpr h2)
  have hle : w'.asIdeal ≤ w.asIdeal ∨ w'.asIdeal ≤ (star w).asIdeal := by
    by_contra h
    have h1 : ¬ w'.asIdeal ≤ w.asIdeal := fun hw ↦ h (Or.inl hw)
    have h2 : ¬ w'.asIdeal ≤ (star w).asIdeal := fun hsw ↦ h (Or.inr hsw)
    obtain ⟨a, ha', haw⟩ := IsConcreteLE.not_le_iff_exists.mp h1
    obtain ⟨b, hb', hbsw⟩ := IsConcreteLE.not_le_iff_exists.mp h2
    have hasw : a ∈ (star w).asIdeal := (hsub a ha').resolve_left haw
    have hbw : b ∈ w.asIdeal := (hsub b hb').resolve_right hbsw
    rcases hsub (a + b) (w'.asIdeal.add_mem ha' hb') with hab | hab
    · exact haw (by simpa using w.asIdeal.sub_mem hab hbw)
    · exact hbsw (by simpa using (star w).asIdeal.sub_mem hab hasw)
  rcases hle with h1 | h2
  · exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (w'.isMaximal.eq_of_le w.isPrime.ne_top h1))
  · exact Or.inr (IsDedekindDomain.HeightOneSpectrum.ext (w'.isMaximal.eq_of_le (star w).isPrime.ne_top h2))

/-- At a split place `star w ≠ w`, `carayolLocFieldIncl d w` preserves the valuation (`e = 1`). -/
theorem v_carayolLocFieldIncl_of_isSplit {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w)
    (x : New.LocField (w.below F)) :
    Valued.v (carayolLocFieldIncl d w x) = Valued.v x := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have : Algebra.IsQuadraticExtension F E := ⟨cmCompositum_finrank_eq_two F hd⟩
  have hsq_ne : w.asIdeal ≠ w.asIdeal ^ 2 := fun heq ↦ by
    have h := congrArg Ideal.absNorm heq; rw [map_pow] at h
    have hq : 1 < w.q := w.one_lt_q
    have hlt : w.q < w.q ^ 2 := by nlinarith
    exact hlt.ne h
  obtain ⟨π, hπ_mem, hπ_nsq⟩ : ∃ π : 𝓞 E, π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 :=
    IsConcreteLE.not_le_iff_exists.mp fun hall ↦ hsq_ne (le_antisymm hall (Ideal.pow_le_self two_ne_zero))
  obtain ⟨u, hu_mem, hu_nsw⟩ : ∃ u : 𝓞 E, u ∈ w.asIdeal ∧ u ∉ (star w).asIdeal :=
    IsConcreteLE.not_le_iff_exists.mp fun hall ↦ hstar.symm (IsDedekindDomain.HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le (star w).isPrime.ne_top hall))
  let t : 𝓞 E := open scoped Classical in
    if u ∈ w.asIdeal ^ 2 then (if π ∈ (star w).asIdeal then π + u else π) else u
  have ht : t ∈ w.asIdeal ∧ t ∉ w.asIdeal ^ 2 ∧ t ∉ (star w).asIdeal := by
    open scoped Classical in
    dsimp only [t]; split_ifs with h1 h2
    · refine ⟨w.asIdeal.add_mem hπ_mem hu_mem, fun hmem ↦ hπ_nsq ?_, fun hmem ↦ hu_nsw ?_⟩
      · simpa using (w.asIdeal ^ 2).sub_mem hmem h1
      · simpa using (star w).asIdeal.sub_mem hmem h2
    · exact ⟨hπ_mem, hπ_nsq, h2⟩
    · exact ⟨hu_mem, h1, hu_nsw⟩
  have hvt : w.intValuation t = WithZero.exp (-1) := by
    have hle1 : w.intValuation t ≤ WithZero.exp (-1) :=
      (w.intValuation_le_pow_iff_mem t 1).mpr (by simpa using ht.1)
    have hgt2 : WithZero.exp (-2) < w.intValuation t :=
      lt_of_not_ge ((w.intValuation_le_pow_iff_mem t 2).not.mpr ht.2.1)
    have hne : w.intValuation t ≠ 0 := (WithZero.exp_pos.trans hgt2).ne'
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
    rw [← hk] at hle1 hgt2 ⊢
    have h1 : Multiplicative.toAdd k ≤ -1 := WithZero.coe_le_coe.mp hle1
    have h2 : -2 < Multiplicative.toAdd k := WithZero.coe_lt_coe.mp hgt2
    exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by omega : Multiplicative.toAdd k = -1))
  have hvst : w.intValuation (star t) = 1 :=
    w.intValuation_eq_one_iff.mpr fun h ↦ ht.2.2 (New.mem_star_place.mpr h)
  have hfix : star ((t * star t : 𝓞 E) : E) = ((t * star t : 𝓞 E) : E) := by simp [mul_comm]
  have hmem := (NumberField.IsCMField.complexConj_eq_self_iff E _).mp hfix
  let a : F := (NumberField.CMExtension.equivMaximalRealSubfield F E).symm ⟨_, hmem⟩
  have ha : algebraMap F E a = ((t * star t : 𝓞 E) : E) :=
    NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply F E ⟨_, hmem⟩
  refine New.v_locMap_eq_of_isUnit_log (algebraMap F E) rfl ⟨algebraMap F _ a, ?_⟩ x
  rw [New.locMap_algebraMap, ha, New.v_algebraMap_eq_intValuation (t * star t),
    map_mul, hvt, hvst, mul_one, WithZero.log_exp]
  exact isUnit_one.neg

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
/-- For any `K`-algebra isomorphism `φ : ℍ[K, c₁, 0, c₃] ≃ₐ[K] M₂(K)` over a field `K` of
characteristic zero, `quatNrd (φ.symm M) = M.det`. -/
theorem quatNrd_phi_symm_eq_det {K : Type*} [Field K] [CharZero K] {c₁ c₃ : K}
    (φ : ℍ[K, c₁, 0, c₃] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (M : Matrix (Fin 2) (Fin 2) K) :
    quatNrd (φ.symm M) = M.det := by
  set q := φ.symm M with hq_def
  have hCH : M * M - algebraMap K _ M.trace * M + algebraMap K _ M.det = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.algebraMap_eq_diagonal] <;> ring
  have hq_ch : q * q - algebraMap K _ M.trace * q + algebraMap K _ M.det = 0 := by
    have h := congrArg φ.symm hCH
    simpa [hq_def, map_add, map_sub, map_mul, map_zero, φ.symm.commutes] using h
  have hstar_add : q + star q = algebraMap K _ (2 * q.re) := by
    rcases q with ⟨_, _, _, _⟩; ext <;> simp [Algebra.algebraMap_eq_smul_one]; ring
  have hstar_mul : q * star q = algebraMap K _ (quatNrd q) := by
    rcases q with ⟨_, _, _, _⟩; ext <;> simp [quatNrd, Algebra.algebraMap_eq_smul_one] <;> ring
  have hq_nrd : q * q - algebraMap K _ (2 * q.re) * q + algebraMap K _ (quatNrd q) = 0 := by
    rw [← hstar_mul, eq_sub_of_add_eq' hstar_add, mul_sub, Algebra.commutes]; noncomm_ring
  by_cases hsc : ∃ c : K, q = algebraMap K _ c
  · obtain ⟨c, hc⟩ := hsc
    have hM : M = algebraMap K _ c := by rw [← φ.apply_symm_apply M, ← hq_def, hc, φ.commutes]
    rw [hc, hM]
    have h1 : quatNrd (algebraMap K ℍ[K, c₁, 0, c₃] c) = c * c := by
      simp [quatNrd, Algebra.algebraMap_eq_smul_one]
    have h2 : (algebraMap K (Matrix (Fin 2) (Fin 2) K) c).det = c * c := by
      simp [Matrix.algebraMap_eq_diagonal, sq]
    rw [h1, h2]
  · push Not at hsc
    have hlin : algebraMap K _ (2 * q.re - M.trace) * q = algebraMap K _ (quatNrd q - M.det) := by
      have hsub : (q * q - algebraMap K _ M.trace * q + algebraMap K _ M.det) -
          (q * q - algebraMap K _ (2 * q.re) * q + algebraMap K _ (quatNrd q)) = 0 := by
        rw [hq_ch, hq_nrd, sub_self]
      rw [map_sub, sub_mul, map_sub]; apply eq_of_sub_eq_zero; rw [← hsub]; noncomm_ring
    have htr : 2 * q.re - M.trace = 0 := by
      by_contra hne
      have hinv := congrArg (fun z ↦ algebraMap K ℍ[K, c₁, 0, c₃] (2 * q.re - M.trace)⁻¹ * z) hlin
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul, ← map_mul] at hinv
      exact hsc _ hinv
    rw [htr, map_zero, zero_mul] at hlin
    exact sub_eq_zero.mp ((algebraMap K ℍ[K, c₁, 0, c₃]).injective (by simpa using hlin.symm))

/-- Unconditional norm-1 identification of `carayolSimilIwahoriU` (`U_t`) in `D¹(𝔸_f) ↪ G'(𝔸_f)`. -/
theorem carayolSimilIwahoriU_eq_d1ToSimil {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    ∃ h1 : D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F))
        (New.uniformizer (w.below F))⁻¹ ∈ carayolQuatNormOne D,
      carayolSimilIwahoriU w hstar φ_v =
        carayolD1ToSimil d ⟨D.diagAtPlace (w.below F) φ_v (New.uniformizer (w.below F))
          (New.uniformizer (w.below F))⁻¹, h1⟩ := by
  let v := w.below F; let ϖ := New.uniformizer v
  have h1 : D.diagAtPlace v φ_v ϖ ϖ⁻¹ ∈ carayolQuatNormOne D := by
    rw [mem_carayolQuatNormOne_iff]; intro u
    by_cases hu : u = v
    · rcases hu with rfl
      have hev : (D.evalAt v (D.diagAtPlace v φ_v ϖ ϖ⁻¹)).val =
          φ_v.symm (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val :=
        QuaternionAlgebra.ext (by change (1 + New.singleAdele v _) v = _; simp)
          (by change New.singleAdele v _ v = _; simp)
          (by change New.singleAdele v _ v = _; simp) (by change New.singleAdele v _ v = _; simp)
      rw [hev, quatNrd_phi_symm_eq_det]; simp
    · have hev : (D.evalAt u (D.diagAtPlace v φ_v ϖ ϖ⁻¹)).val = 1 :=
        QuaternionAlgebra.ext (by change (1 + New.singleAdele v _) u = 1; simp [hu])
          (by change New.singleAdele v _ u = 0; simp [hu])
          (by change New.singleAdele v _ u = 0; simp [hu]) (by change New.singleAdele v _ u = 0; simp [hu])
      rw [hev, map_one]
  refine ⟨h1, Subtype.ext ?_⟩
  exact carayolSplitIwahoriU_eq_quatIncl w hstar φ_v fun _ hb ↦ cmCompositum_places_above_eq_pair hb

end NormOneAndSplitPlaces

end Lib.HilbertGalois.Carayol
