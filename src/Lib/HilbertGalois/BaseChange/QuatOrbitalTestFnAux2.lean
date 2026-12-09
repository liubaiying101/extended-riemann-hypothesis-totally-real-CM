module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Auxiliary local matrix, quaternion, and twisted-norm lemmas for `QuatOrbitalTestFn`

Extracts local scalar membership, quaternion reduced trace/norm, and twisted-norm helper lemmas
used in `heckeLocalMat_scalar_and_regular`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
  Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section TestFnAux2

lemma testFnAux_det_conj_eq {R : Type*} [CommRing R] (a b : GL (Fin 2) R) :
    (a⁻¹ * b * a).val.det = b.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

lemma testFnAux_trace_conj_eq {R : Type*} [CommRing R] (a b : GL (Fin 2) R) :
    (a⁻¹ * b * a).val.trace = b.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

lemma testFnAux_trace_scalar_mul_eq_zero {R : Type*} [CommRing R] (z : Rˣ)
    (A : Matrix (Fin 2) (Fin 2) R) (hA : A.trace = 0) :
    ((scalar (Fin 2) z).val * A).trace = 0 := by
  rw [coe_scalar, show (Matrix.scalar (Fin 2) (z : R)) = (z : R) • (1 : Matrix (Fin 2) (Fin 2) R)
      from Matrix.ext fun i j ↦ by simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply],
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hA, smul_zero]

lemma testFnAux_not_sq_eq_exp_neg_one {x : WithZero (Multiplicative ℤ)}
    (h : x ^ 2 = WithZero.exp (-1)) : False := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at h; exact WithZero.coe_ne_zero h.symm
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx0
  have hm' : x = WithZero.exp (Multiplicative.toAdd m) := hm.symm
  rw [hm', ← WithZero.exp_nsmul, nsmul_eq_mul] at h
  have hlog := WithZero.exp_injective h; omega

lemma testFnAux_scalar_mem_locMaxCompact_of_doubleCoset {E : Type} [Field E] [NumberField E]
    {u : New.FinPlace E} {z : (New.LocField u)ˣ} {g : GL (Fin 2) (New.LocField u)}
    (h : scalar (Fin 2) z * g ∈ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) * {g} *
      (locMaxCompact u : Set (GL (Fin 2) (New.LocField u)))) :
    scalar (Fin 2) z ∈ locMaxCompact u := by
  obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp h
  have hdet_eq := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ Valued.v m.val.det) heq
  have hsc : (scalar (Fin 2) z).val.det = z.val ^ 2 := by simp [coe_scalar, sq]
  simp only [Units.val_mul, Matrix.det_mul, Valuation.map_mul, hsc, map_pow,
    (entries_of_mem_locMaxCompact hk₁).2, (entries_of_mem_locMaxCompact hk₂).2, one_mul, mul_one] at hdet_eq
  have hg0 : Valued.v g.val.det ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr fun h0 ↦ by
    have h1 := congrArg Matrix.det (show g.val * g⁻¹.val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  have hz2 : Valued.v z.val ^ 2 = 1 := mul_right_cancel₀ hg0 (hdet_eq.trans (one_mul _).symm)
  have hz1 : Valued.v z.val = 1 := by
    rcases lt_trichotomy (Valued.v z.val) 1 with hlt | heq | hgt
    · exact absurd hz2 (ne_of_lt (by rw [sq]; exact mul_lt_one_of_lt_of_le hlt hlt.le))
    · exact heq
    · exact absurd hz2 (ne_of_gt (by rw [sq]; exact one_lt_mul_of_le_of_lt hgt.le hgt))
  refine mem_locMaxCompact_of_entries _ (fun i j ↦ ?_) (by rw [hsc, map_pow, hz1, one_pow])
  fin_cases i <;> fin_cases j <;> simp [coe_scalar, hz1]

lemma testFnAux_scalar_mem_locK1 {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {r : ℕ} (hr : 0 < r) {z : (New.LocField w)ˣ}
    (hz : z ∈ locUnitCong w r hr) : scalar (Fin 2) z ∈ locK1 w r := by
  have hlt : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hzv : Valued.v z.val = 1 := by
    rw [show z.val = 1 + (z.val - 1) by ring,
      Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hz.trans_lt hlt), map_one]
  refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, ?_, by simp [coe_scalar]⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [coe_scalar, hzv]
  · simp [coe_scalar, hzv]
  · exact show Valued.v ((scalar (Fin 2) z).val 1 1 - 1) ≤ WithZero.exp (-(r : ℤ)) by
      simpa [coe_scalar] using show Valued.v (z.val - 1) ≤ WithZero.exp (-(r : ℤ)) from hz

lemma testFnAux_scalar_mem_locWildLevel {E : Type} [Field E] [NumberField E]
    {v : New.FinPlace E} {r' : ℕ} {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) {z : (New.LocField v)ˣ} (hz : z ∈ U₂) :
    scalar (Fin 2) z ∈ locWildLevel v r' H U₂ hU₂_unit hU₂_cong := by
  have hzv : Valued.v z.val = 1 := hU₂_unit z hz
  refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, ?_, by simp [coe_scalar]⟩, ?_, z, hz, by simp [coe_scalar]⟩
  · fin_cases i <;> fin_cases j <;> simp [coe_scalar, hzv]
  · simp [coe_scalar, hzv]
  · rw [show (scalar (Fin 2) z).det = z ^ 2 from Units.ext (by simp [sq])]
    exact pow_mem (hU₂_H hz) 2

lemma testFnAux_quatNrd_re_im {R : Type*} [CommRing R] {a b : R} (q : ℍ[R, a, b]) :
    quatNrd q = q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2 := by
  rcases q with ⟨r, i, j, k⟩; simp [quatNrd, pow_two]; ring

lemma testFnAux_algEquiv_trace_det_quat {K : Type*} [Field K] {a b : K}
    (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : ℍ[K, a, b]) :
    (φ x).trace = quatTrd x ∧ (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨r, i, j, k⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact ⟨sub_eq_zero.mp h, sub_eq_zero.mp h00.symm⟩
  · exfalso; apply h
    set r : K := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : ℍ[K, a, b]) := φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr, sub_eq_zero]; simp [Matrix.trace, quatTrd]; ring

lemma testFnAux_twistedNorm_conj_loc {G : Type*} [Group G] (θ : G →* G) (N : ℕ → G → G)
    (h0 : ∀ x, N 0 x = 1) (hs : ∀ n x, N (n + 1) x = x * θ (N n x)) (n : ℕ) (h x : G) :
    N n (h⁻¹ * x * θ h) = h⁻¹ * N n x * (θ^[n]) h := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hs, ih, hs, map_mul, map_mul, map_inv, Function.iterate_succ_apply']; group

lemma testFnAux_locTwistedNorm_coord {E : Type} [Field E] [NumberField E] {w : New.FinPlace E}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ) (u : (New.LocField w)ˣ) :
    u * Units.map σ_loc.toMonoidHom (∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom u) =
      ∏ i ∈ Finset.range (n + 1), Units.map (σ_loc ^ i).toMonoidHom u := by
  rw [Finset.prod_range_succ', pow_zero, map_prod, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ Units.ext ?_
  change σ_loc ((σ_loc ^ j) u.val) = (σ_loc ^ (j + 1)) u.val; rw [pow_succ']; rfl

lemma testFnAux_locTwistedNorm_diagGL {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ) (a b : (New.LocField w)ˣ) :
    locTwistedNorm σ_loc n (TauCeti.diagGL ![a, b]) =
      TauCeti.diagGL ![∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom a,
        ∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom b] := by
  induction n with
  | zero => rw [locTwistedNorm, ← map_one TauCeti.diagGL]; congr 1; funext i; fin_cases i <;> rfl
  | succ n ih =>
    rw [locTwistedNorm, ih, TauCeti.map_diagGL, ← map_mul]; congr 1; funext i
    fin_cases i <;> exact testFnAux_locTwistedNorm_coord σ_loc n _

lemma testFnAux_locTwistedNorm_scalar_mul {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ)
    (c : (New.LocField w)ˣ) (A : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm σ_loc n (scalar (Fin 2) c * A) =
      scalar (Fin 2) (∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom c) *
        locTwistedNorm σ_loc n A := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    have hmap_sc : ∀ u : (New.LocField w)ˣ,
        Matrix.GeneralLinearGroup.map σ_loc (scalar (Fin 2) u) =
          scalar (Fin 2) (Units.map σ_loc.toMonoidHom u) := fun u ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_scalar]
    rw [locTwistedNorm, ih, map_mul, hmap_sc, locTwistedNorm,
      mul_assoc (scalar (Fin 2) c), ← mul_assoc A, ← scalar_commute _ A, ← mul_assoc, ← mul_assoc,
      ← map_mul, testFnAux_locTwistedNorm_coord, mul_assoc]

lemma testFnAux_comap_sigma_pow {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (w : New.FinPlace L) (i : ℕ) :
    w.comap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) = (New.FinPlace.comap σ.toRingHom)^[i] w := by
  induction i with
  | zero =>
    ext (x : 𝓞 L)
    change RingOfIntegers.mapRingHom (RingHom.id L) x ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom (RingHom.id L) x = x from RingOfIntegers.ext rfl]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]; ext (x : 𝓞 L); rw [New.FinPlace.mem_comap]
    have hmul : ((σ ^ (i + 1) : L ≃ₐ[F] L) : L →+* L) =
        ((σ ^ i : L ≃ₐ[F] L) : L →+* L).comp σ.toRingHom := by
      ext y; change ((σ ^ (i + 1) : L ≃ₐ[F] L) y) = ((σ ^ i : L ≃ₐ[F] L) (σ y)); rw [pow_succ]; rfl
    rw [hmul]; rfl

lemma testFnAux_quatNrd_globalTwistedNorm {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ)
    (δ : (baseChangeQuat D L).Carrierˣ) :
    quatNrd (globalTwistedNorm D σ n δ).val = ∏ i ∈ Finset.range n, (σ ^ i) (quatNrd δ.val) := by
  induction n with
  | zero => simp [globalTwistedNorm]
  | succ n ih =>
    have hgal_nrd : ∀ x : (baseChangeQuat D L).Carrierˣ,
        quatNrd (galoisCarrier D σ x).val = σ (quatNrd x.val) := fun x ↦ by
      have ha : σ (baseChangeQuat D L).a = (baseChangeQuat D L).a := σ.commutes D.a
      have hb : σ (baseChangeQuat D L).b = (baseChangeQuat D L).b := σ.commutes D.b
      change quatNrd (⟨σ x.val.re, σ x.val.imI, σ x.val.imJ, σ x.val.imK⟩ :
        (baseChangeQuat D L).Carrier) = _
      simp [quatNrd, ha, hb]
    rw [globalTwistedNorm, Units.val_mul, map_mul, hgal_nrd, ih, Finset.prod_range_succ', pow_zero,
      AlgEquiv.one_apply, map_prod, mul_comm]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pow_succ']; rfl

lemma testFnAux_baseChangeFinSplit_map_sigma {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (σ : L ≃ₐ[F] L) (hw_fix : w.comap σ.toRingHom = w) (q : (baseChangeQuat D L).atFinPlace w) :
    (baseChangeFinSplit D hw φ_u q).map (New.locMap σ.toRingHom hw_fix) =
      baseChangeFinSplit D hw φ_u
        ⟨New.locMap σ.toRingHom hw_fix q.re, New.locMap σ.toRingHom hw_fix q.imI,
         New.locMap σ.toRingHom hw_fix q.imJ, New.locMap σ.toRingHom hw_fix q.imK⟩ := by
  have hcomp : (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw) =
      New.locMap (algebraMap F L) hw := RingHom.ext fun z ↦
    (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).eq
      (fun x ↦ by simp [σ.commutes])
      ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw))
      (New.continuous_locMap _ hw) z
  dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_add, map_mul, apply_ite (New.locMap σ.toRingHom hw_fix), map_one, map_zero]
  simp only [← RingHom.comp_apply, hcomp]

lemma testFnAux_val_of_mul_inv_pow_eq_one {E : Type} [Field E] [NumberField E] {w : New.FinPlace E}
    {μ x : (New.LocField w)ˣ} {M : ℕ} (hx : Valued.v x.val = WithZero.exp (-1))
    (h : Valued.v (μ * x⁻¹ ^ M).val = 1) (hM : 1 ≤ M) : Valued.v μ.val < 1 := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Valuation.map_mul, map_pow, map_inv₀, hx] at h
  have hinv : (WithZero.exp (-1 : ℤ))⁻¹ ^ M * WithZero.exp (-(M : ℤ)) = 1 := by
    rw [inv_pow, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have heq : Valued.v μ.val = WithZero.exp (-(M : ℤ)) := by
    calc Valued.v μ.val = Valued.v μ.val * ((WithZero.exp (-1 : ℤ))⁻¹ ^ M * WithZero.exp (-(M : ℤ))) := by
          rw [hinv, mul_one]
      _ = (Valued.v μ.val * (WithZero.exp (-1 : ℤ))⁻¹ ^ M) * WithZero.exp (-(M : ℤ)) := by rw [mul_assoc]
      _ = WithZero.exp (-(M : ℤ)) := by rw [h, one_mul]
  rw [heq, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

lemma testFnAux_v_locMap_of_bijective {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {u₁ u₂ : New.FinPlace F} {w : New.FinPlace L}
    (h₁ : w.below F = u₁) (h₂ : w.below F = u₂)
    (hb : Function.Bijective (New.locMap (algebraMap F L) h₂)) (t : New.LocField u₁) :
    Valued.v (New.locMap (algebraMap F L) h₁ t) = Valued.v t := by
  cases h₁; cases h₂
  obtain ⟨z', hz'⟩ := hb.surjective (New.uniformizer w).val
  exact New.v_locMap_eq_of_isUnit_log _ _ ⟨z', by rw [hz', New.v_uniformizer]; simp [WithZero.log_exp]⟩ t

end TestFnAux2
end Lib.HilbertGalois.BaseChange
