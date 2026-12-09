module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
public import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorization
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFn
public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
import Lib.HilbertGalois.BaseChange.LocalSplitMatching
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticMatching
import Lib.HilbertGalois.BaseChange.LocalUnramSplitMatching
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Place-by-place matching of global (twisted) orbital sums

Proves `single_doubleCoset_matched_orbital_eq`: for a regular `γ ∈ Q.Dˣ` and `δ ∈ D_Lˣ` with
`globalTwistedNorm Q.D σ p δ = γ`, combines `QuatOrbitalFactorization` with `hC_v`, `hC_aux`,
`split_local_orbital_matching`, `unramified_unit_elliptic_matching`, and
`unramified_unit_split_matching` to equate the global twisted orbital sum of `δ` with
`(C_v * ∏ C_aux)` times the global ordinary orbital sum of `γ` (or `0` when some inert place
fails `2 p ∣ v_u(det γ)`).
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Helpers

private lemma algEquiv_trace_det_quat {K : Type*} [Field K] {a b : K} (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : ℍ[K, a, b]) : (φ x).trace = quatTrd x ∧ (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by rcases x with ⟨r, i, j, k⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this; rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) - (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; exact ⟨sub_eq_zero.mp h, sub_eq_zero.mp h00.symm⟩
  · exfalso; set r := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by simpa [smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
    have h1 : (φ x).trace = r * 2 := by rw [hMr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    have h2 : quatTrd x = r * 2 := by rw [φ.injective (by rw [hMr, map_smul, map_one] : φ x = φ (r • 1))]; change 2 * (r • (1 : ℍ[K, a, b])).re = r * 2; simp [mul_comm]
    exact h (by rw [h1, h2, sub_self])

private lemma trace_det_evalAt_diagEmb {F : Type} [Field F] [NumberField F] (D : QuatAlg F) (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) (γ : D.Carrierˣ) (u : New.FinPlace F) :
    (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))).val.trace = algebraMap F (New.LocField u) (2 * γ.val.re) ∧ (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))).val.det = algebraMap F (New.LocField u) (quatNrd γ.val) := by
  have htd := algEquiv_trace_det_quat (φ u) (D.evalAt u (D.diagEmb γ)).val; have hev : (D.evalAt u (D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val := QuaternionAlgebra.ext rfl rfl rfl rfl
  exact ⟨htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat]), htd.2.trans (by rw [hev]; simp [quatNrd, quatMap])⟩

private lemma locMap_comp_incl {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (τ : L ≃ₐ[F] L) {u : New.FinPlace F} {w₀ w : New.FinPlace L} (hw₀ : w₀.below F = u) (hw : w.below F = u) (hcom : New.FinPlace.comap τ.toRingHom w₀ = w) :
    (New.locMap τ.toRingHom hcom).comp (New.locMap (algebraMap F L) hw) = New.locMap (algebraMap F L) hw₀ :=
  RingHom.ext fun z ↦ (HeightOneSpectrum.denseRange_algebraMap F u).eq (fun x ↦ by simp [τ.commutes]) ((New.continuous_locMap _ hcom).comp (New.continuous_locMap _ hw)) (New.continuous_locMap _ hw₀) z

private lemma evalW_galois {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) (τ : L ≃ₐ[F] L) {u : New.FinPlace F} {w₀ w : New.FinPlace L} (hw₀ : w₀.below F = u) (hw : w.below F = u) (hcom : New.FinPlace.comap τ.toRingHom w₀ = w) (q : (baseChangeQuat D L).Carrierˣ) :
    Matrix.GeneralLinearGroup.map (New.locMap τ.toRingHom hcom) (Units.map (baseChangeFinSplit D hw (φ u)).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb q))) = Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb (galoisCarrier D τ q))) := by
  apply Units.ext; have hcomp := locMap_comp_incl τ hw₀ hw hcom
  change (baseChangeFinSplit D hw (φ u) (quatMap (algebraMap L (New.LocField w)) q.val)).map (New.locMap τ.toRingHom hcom) = baseChangeFinSplit D hw₀ (φ u) (quatMap (algebraMap L (New.LocField w₀)) (galoisCarrier D τ q).val)
  dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, apply_ite (New.locMap τ.toRingHom hcom), map_one, map_zero, quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, show ∀ M : Matrix (Fin 2) (Fin 2) (New.LocField u), (New.locMap τ.toRingHom hcom) ((New.locMap (algebraMap F L) hw) (M i j)) = New.locMap (algebraMap F L) hw₀ (M i j) from fun M ↦ RingHom.congr_fun hcomp (M i j), New.locMap_algebraMap]; rfl

private lemma evalW_base {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) (γ : D.Carrierˣ) :
    Units.map (baseChangeFinSplit D hw (φ u)).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb (Units.map (quatMap (algebraMap F L)).toMonoidHom γ))) = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
  apply Units.ext; have hev : (D.evalAt u (D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val := QuaternionAlgebra.ext rfl rfl rfl rfl
  have hdec := congrArg (φ u) (quat_decomp (D.evalAt u (D.diagEmb γ)).val); simp only [map_add, map_smul, map_one] at hdec
  change baseChangeFinSplit D hw (φ u) (quatMap (algebraMap L (New.LocField w)) (quatMap (algebraMap F L) γ.val)) = (φ u (D.evalAt u (D.diagEmb γ)).val).map (New.locMap (algebraMap F L) hw)
  rw [hdec, hev]; dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, apply_ite (New.locMap (algebraMap F L) hw), map_one, map_zero, quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, New.locMap_algebraMap]

private lemma isLocalNormAt_of_globalTwistedNorm {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) {p : ℕ} (σ : L ≃ₐ[F] L) (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ) (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p (Units.map (baseChangeFinSplit D rfl (φ (w.below F))).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb δ))) (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
  cases hw; refine ⟨1, ?_⟩; rw [inv_one, one_mul, mul_one]
  have hstep (n : ℕ) : locTwistedNorm (New.locMap σ.toRingHom hw_fix) n (Units.map (baseChangeFinSplit D rfl (φ (w.below F))).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb δ))) = Units.map (baseChangeFinSplit D rfl (φ (w.below F))).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ n δ))) := by
    induction n with | zero => simp [locTwistedNorm, globalTwistedNorm] | succ n ih => rw [locTwistedNorm, globalTwistedNorm, map_mul, map_mul, ih, evalW_galois D φ σ rfl rfl hw_fix, ← map_mul, ← map_mul]
  rw [hstep p, hnorm, evalW_base D φ rfl γ]

private lemma splitNorm_delta_u_eq {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) {p : ℕ} (hp : p.Prime) (σ : L ≃ₐ[F] L) (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ) (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) {u : New.FinPlace F} {w₀ : New.FinPlace L} (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u) (e : ∀ i : Fin p, New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)) (he : ∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) :
    splitNorm (fun i : Fin p ↦ Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom ((baseChangeQuat D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) ((baseChangeQuat D L).diagEmb δ)))) = Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)) := by
  let i0 : Fin p := ⟨0, hp.pos⟩; have hw₀ : w₀.below F = u := hw_i i0; let e₀ : New.LocField u ≃+* New.LocField w₀ := e i0; have he₀ : ∀ z, e₀ z = New.locMap (algebraMap F L) hw₀ z := he i0
  let eval_u : (baseChangeQuat D L).Carrierˣ →* GL (Fin 2) (New.LocField u) := { toFun := fun q ↦ Matrix.GeneralLinearGroup.map e₀.symm.toRingHom (Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb q))), map_one' := by simp, map_mul' := fun a b ↦ by simp }
  have hcom_pow (n : ℕ) : New.FinPlace.comap (σ ^ n).toRingHom w₀ = (New.FinPlace.comap σ.toRingHom)^[n] w₀ := by induction n with | zero => ext x; rfl | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ]; ext x; rfl
  have hgn (n : ℕ) : globalTwistedNorm D σ n δ = (List.ofFn fun i : Fin n ↦ galoisCarrier D (σ ^ i.1) δ).prod := by
    induction n with | zero => simp [globalTwistedNorm] | succ n ih =>
      have hpow (k : ℕ) : galoisCarrier D σ (galoisCarrier D (σ ^ k) δ) = galoisCarrier D (σ ^ (k + 1)) δ := by ext <;> simp [galoisCarrier, pow_succ']
      rw [globalTwistedNorm, ih, List.ofFn_succ, List.prod_cons, map_list_prod, List.map_ofFn]; simp only [Function.comp_def, hpow]; rfl
  have hcoord (i : Fin p) : Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom ((baseChangeQuat D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) ((baseChangeQuat D L).diagEmb δ))) = eval_u (galoisCarrier D (σ ^ i.1) δ) := by
    have hstep (w : New.FinPlace L) (hw : w.below F = u) (ew : New.LocField u ≃+* New.LocField w) (hew : ∀ z, ew z = New.locMap (algebraMap F L) hw z) (hcom : New.FinPlace.comap (σ ^ i.1).toRingHom w₀ = w) :
        Matrix.GeneralLinearGroup.map ew.symm.toRingHom (Units.map (baseChangeFinSplit D rfl (φ (w.below F))).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb δ))) = eval_u (galoisCarrier D (σ ^ i.1) δ) := by
      have hcomp : (New.locMap (σ ^ i.1).toRingHom hcom).comp ew.toRingHom = e₀.toRingHom := RingHom.ext fun z ↦ by change New.locMap (σ ^ i.1).toRingHom hcom (ew z) = e₀ z; rw [hew, he₀]; exact RingHom.congr_fun (locMap_comp_incl (σ ^ i.1) hw₀ hw hcom) z
      have hsymm (y : New.LocField w) : ew.symm y = e₀.symm (New.locMap (σ ^ i.1).toRingHom hcom y) := e₀.injective (by rw [e₀.apply_symm_apply]; change e₀.toRingHom (ew.symm y) = _; rw [← hcomp]; change New.locMap (σ ^ i.1).toRingHom hcom (ew (ew.symm y)) = _; rw [ew.apply_symm_apply])
      have hmap : Matrix.GeneralLinearGroup.map ew.symm.toRingHom = (Matrix.GeneralLinearGroup.map e₀.symm.toRingHom).comp (Matrix.GeneralLinearGroup.map (New.locMap (σ ^ i.1).toRingHom hcom)) := MonoidHom.ext fun (g : GL (Fin 2) (New.LocField w)) ↦ Units.ext <| Matrix.ext fun r c ↦ hsymm (g.val r c)
      rw [hmap, MonoidHom.comp_apply]; cases hw; exact congrArg (Matrix.GeneralLinearGroup.map e₀.symm.toRingHom) (evalW_galois D φ (σ ^ i.1) hw₀ rfl hcom δ)
    exact hstep _ (hw_i i) (e i) (he i) (hcom_pow i.1)
  simp_rw [splitNorm, hcoord]; rw [show (List.ofFn fun i : Fin p ↦ eval_u (galoisCarrier D (σ ^ i.1) δ)) = (List.ofFn fun i : Fin p ↦ galoisCarrier D (σ ^ i.1) δ).map eval_u by rw [List.map_ofFn]; rfl, ← MonoidHom.map_list_prod, ← hgn, hnorm]
  change Matrix.GeneralLinearGroup.map e₀.symm.toRingHom (Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb (Units.map (quatMap (algebraMap F L)).toMonoidHom γ)))) = _
  rw [evalW_base D φ hw₀ γ]; apply Units.ext; apply Matrix.ext; intro r c; change e₀.symm (New.locMap (algebraMap F L) hw₀ _) = _; rw [← he₀, e₀.symm_apply_apply]

private lemma exists_conj_diag_of_root {K : Type*} [Field K] (A : GL (Fin 2) K) (hreg : A.val.trace ^ 2 ≠ 4 * A.val.det) {μ₁ : K} (hroot : μ₁ ^ 2 - A.val.trace * μ₁ + A.val.det = 0) :
    ∃ (h : GL (Fin 2) K) (u₁ u₂ : Kˣ), u₁ ≠ u₂ ∧ h⁻¹ * A * h = TauCeti.diagGL ![u₁, u₂] := by
  let μ₂ : K := A.val.trace - μ₁; have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ hreg <| by have htr : A.val.trace = 2 * μ₁ := by { dsimp [μ₂] at heq; linear_combination -heq }; linear_combination -4 * hroot + (A.val.trace - 2 * μ₁) * htr
  have hprod : μ₁ * μ₂ = A.val.det := by dsimp [μ₂]; linear_combination -hroot
  let u₁ : Kˣ := Units.mk0 μ₁ (fun h0 ↦ A.det.ne_zero (by change A.val.det = 0; rw [← hprod, h0, zero_mul]))
  let u₂ : Kˣ := Units.mk0 μ₂ (fun h0 ↦ A.det.ne_zero (by change A.val.det = 0; rw [← hprod, h0, mul_zero])); have hu_ne : u₁ ≠ u₂ := fun h ↦ hμ_ne (congrArg Units.val h)
  have hmk (P : Matrix (Fin 2) (Fin 2) K) (hP : P.det ≠ 0) (hAP : A.val * P = P * (TauCeti.diagGL ![u₁, u₂]).val) : ∃ h : GL (Fin 2) K, h⁻¹ * A * h = TauCeti.diagGL ![u₁, u₂] := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hP, by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact Units.ext hAP⟩
  have htr : A.val.trace = A.val 0 0 + A.val 1 1 := Matrix.trace_fin_two _; have hdt : A.val.det = A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 := Matrix.det_fin_two _; rw [htr, hdt] at hroot
  have hroot2 : μ₂ ^ 2 - (A.val 0 0 + A.val 1 1) * μ₂ + (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) = 0 := by dsimp [μ₂]; rw [htr]; linear_combination hroot
  have he1 : A.val 0 1 * A.val 1 0 = (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) := by linear_combination -hroot
  have he2 : A.val 0 1 * A.val 1 0 = (μ₂ - A.val 0 0) * (μ₂ - A.val 1 1) := by linear_combination -hroot2
  by_cases hb : A.val 0 1 ≠ 0
  · refine (hmk !![A.val 0 1, A.val 0 1; μ₁ - A.val 0 0, μ₂ - A.val 0 0] (fun h0 ↦ hb (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne.symm) <| by rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂] <;> [ring; ring; (rw [mul_comm (A.val 1 0), he1]; ring); (rw [mul_comm (A.val 1 0), he2]; ring)]
  · rw [not_not] at hb; by_cases hc : A.val 1 0 ≠ 0
    · refine (hmk !![μ₁ - A.val 1 1, μ₂ - A.val 1 1; A.val 1 0, A.val 1 0] (fun h0 ↦ hc (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne) <| by rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩
      have h01' : (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) = 0 := by rw [← he1, hb, zero_mul]
      have h02' : (μ₂ - A.val 0 0) * (μ₂ - A.val 1 1) = 0 := by rw [← he2, hb, zero_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, hb] <;> [linear_combination -h01'; linear_combination -h02'; ring; ring]
    · rw [not_not] at hc; rw [hb, zero_mul, sub_zero] at hroot; rcases mul_eq_zero.mp (by linear_combination hroot : (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) = 0) with h00 | h11
      · refine ⟨1, u₁, u₂, hu_ne, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [u₁, u₂, hb, hc, sub_eq_zero.mp h00, μ₂, htr]
      · refine (hmk !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, hb, hc, sub_eq_zero.mp h11, μ₂, htr]

private lemma locMaxCompact_entries_det {F : Type} [Field F] [NumberField F] {u : New.FinPlace F} {g : GL (Fin 2) (New.LocField u)} (hg : g ∈ locMaxCompact u) : (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  obtain ⟨M, rfl⟩ := hg; refine ⟨fun i j ↦ New.mem_LocInt.mp (M.val i j).prop, ?_⟩
  have h1 : Valued.v (algebraMap (New.LocInt u) (New.LocField u) M.val.det) ≤ 1 := New.mem_LocInt.mp M.val.det.prop; have h2 : Valued.v (algebraMap (New.LocInt u) (New.LocField u) (M⁻¹).val.det) ≤ 1 := New.mem_LocInt.mp (M⁻¹).val.det.prop
  have hmul : algebraMap (New.LocInt u) (New.LocField u) M.val.det * algebraMap (New.LocInt u) (New.LocField u) (M⁻¹).val.det = 1 := by rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  rw [show (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) M).val.det = algebraMap (New.LocInt u) (New.LocField u) M.val.det by simp [Matrix.det_fin_two]]
  refine le_antisymm h1 (le_of_not_gt fun hlt ↦ ?_); have hlt1 := mul_lt_one_of_lt_of_le hlt h2; rw [← Valuation.map_mul, hmul, Valuation.map_one] at hlt1; exact lt_irrefl 1 hlt1

private lemma localOrbitalSum_split_val_ne_zero {F : Type} [Field F] [NumberField F] {u : New.FinPlace F} (ω_u : (New.LocField u)ˣ →* ℂˣ) {γ h : GL (Fin 2) (New.LocField u)} {μ₁ μ₂ : (New.LocField u)ˣ} (hdiag : h⁻¹ * γ * h = TauCeti.diagGL ![μ₁, μ₂]) (hne : Valued.v μ₁.val ≠ Valued.v μ₂.val) :
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u) (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ = 0 := by
  have hterm (x : GL (Fin 2) (New.LocField u)) : localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (x⁻¹ * γ * x) = 0 := by
    by_contra hx0; have hex : ∃ z : (New.LocField u)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * γ * x) ∈ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) * {1} * (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) := by by_contra hneg; apply hx0; dsimp only [localDoubleCosetTestFn]; (split_ifs; rfl)
    obtain ⟨z, _, ⟨k₁, hk₁, y₀, hy₀, rfl⟩, k₂, hk₂, heq⟩ := hex; simp only [Set.mem_singleton_iff.mp hy₀, mul_one] at heq
    let x' := h⁻¹ * x; have hγ : γ = h * TauCeti.diagGL ![μ₁, μ₂] * h⁻¹ := by rw [← hdiag]; group
    have hsc_inv : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * x'⁻¹ = x'⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ := by rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute]
    have hsc_diag : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * TauCeti.diagGL ![μ₁, μ₂] = TauCeti.diagGL ![z⁻¹ * μ₁, z⁻¹ * μ₂] := by rw [← map_inv, ← TauCeti.diagGL_const, ← map_mul]; congr 1; funext i; fin_cases i <;> simp
    have hconj : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * γ * x) = x'⁻¹ * TauCeti.diagGL ![z⁻¹ * μ₁, z⁻¹ * μ₂] * x' := by
      rw [hγ, show x⁻¹ * (h * TauCeti.diagGL ![μ₁, μ₂] * h⁻¹) * x = x'⁻¹ * TauCeti.diagGL ![μ₁, μ₂] * x' by simp [x', mul_assoc], ← mul_assoc, ← mul_assoc _ x'⁻¹, hsc_inv, mul_assoc x'⁻¹, hsc_diag]
    obtain ⟨hent, hdet⟩ := locMaxCompact_entries_det (hconj ▸ (heq ▸ mul_mem hk₁ hk₂))
    have htr : (x'⁻¹ * TauCeti.diagGL ![z⁻¹ * μ₁, z⁻¹ * μ₂] * x').val.trace = (z⁻¹ * μ₁).val + (z⁻¹ * μ₂).val := by rw [Units.val_mul (x'⁻¹ * TauCeti.diagGL ![z⁻¹ * μ₁, z⁻¹ * μ₂]) x', Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]; simp [Fin.sum_univ_two]
    have htr_le : Valued.v ((z⁻¹ * μ₁).val + (z⁻¹ * μ₂).val) ≤ 1 := by rw [← htr, Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hent 0 0) (hent 1 1))
    have hdet_eq : Valued.v (z⁻¹ * μ₁).val * Valued.v (z⁻¹ * μ₂).val = 1 := by rw [← Valuation.map_mul, show (z⁻¹ * μ₁).val * (z⁻¹ * μ₂).val = (x'⁻¹ * TauCeti.diagGL ![z⁻¹ * μ₁, z⁻¹ * μ₂] * x').val.det by rw [Units.val_mul (x'⁻¹ * _) x', Units.val_mul x'⁻¹ _, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul x'⁻¹ x', inv_mul_cancel]; simp [TauCeti.diagGL_coe]]; exact hdet
    have hz_ne : Valued.v (z⁻¹ * μ₁).val ≠ Valued.v (z⁻¹ * μ₂).val := fun h ↦ hne <| by simp only [Units.val_mul, Valuation.map_mul] at h; exact mul_left_cancel₀ (Valued.v.ne_zero_iff.mpr z⁻¹.ne_zero) h
    rcases lt_or_gt_of_ne hz_ne with hlt | hlt
    · have h2 : Valued.v (z⁻¹ * μ₂).val ≤ 1 := by { rw [Valuation.map_add_eq_of_lt_right Valued.v hlt] at htr_le; exact htr_le }; exact ne_of_lt (mul_lt_one_of_lt_of_le (hlt.trans_le h2) h2) hdet_eq
    · have h1 : Valued.v (z⁻¹ * μ₁).val ≤ 1 := by { rw [Valuation.map_add_eq_of_lt_left Valued.v hlt] at htr_le; exact htr_le }; exact ne_of_lt (mul_lt_one_of_lt_of_le (hlt.trans_le h1) h1) (by rw [mul_comm]; exact hdet_eq)
  simp [localOrbitalSum, hterm]

private lemma inert_split_localNorm_dvd {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p) (hinert : ∀ w' : New.FinPlace L, w'.below F = u → w'.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {μ₁ μ₂ : (New.LocField u)ˣ} (hμ_ne : μ₁ ≠ μ₂) {δ_w : GL (Fin 2) (New.LocField w)} (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w (TauCeti.diagGL ![μ₁, μ₂])) : (p : ℤ) ∣ (Valued.v μ₁.val).log := by
  let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw; have hσ_pow : σ_loc ^ p = 1 := locMap_sigma_pow_eq_one σ hσ_ord hw_fix
  have hσ_comp : σ_loc.comp ι = ι := RingHom.ext fun z ↦ (HeightOneSpectrum.denseRange_algebraMap F u).eq (fun x ↦ by simp [σ.commutes]) ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw)) (New.continuous_locMap _ hw) z
  obtain ⟨y, hy⟩ := hnorm; set δ' := y⁻¹ * δ_w * Matrix.GeneralLinearGroup.map σ_loc y
  have hmap1 : ∀ g : GL (Fin 2) (New.LocField w), Matrix.GeneralLinearGroup.map (1 : New.LocField w →+* New.LocField w) g = g := fun g ↦ by ext i j; rfl
  have hmap_comp (f g : New.LocField w →+* New.LocField w) (a : GL (Fin 2) (New.LocField w)) : Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map g a) = Matrix.GeneralLinearGroup.map (f.comp g) a := by ext i j; rfl
  have hconj (n : ℕ) (a b : GL (Fin 2) (New.LocField w)) : locTwistedNorm σ_loc n (a⁻¹ * b * Matrix.GeneralLinearGroup.map σ_loc a) = a⁻¹ * locTwistedNorm σ_loc n b * Matrix.GeneralLinearGroup.map (σ_loc ^ n) a := by
    induction n with | zero => simp [locTwistedNorm, hmap1] | succ n ih => rw [locTwistedNorm, ih, locTwistedNorm, map_mul, map_mul, map_inv, mul_assoc, mul_assoc, hmap_comp, ← RingHom.mul_def, ← pow_succ']; simp [mul_assoc]
  have hNδ' : locTwistedNorm σ_loc p δ' = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) := by rw [hconj, hσ_pow, hmap1]; exact hy
  have hsucc_r (n : ℕ) : locTwistedNorm σ_loc (n + 1) δ' = locTwistedNorm σ_loc n δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ n) δ' := by
    induction n with | zero => simp [locTwistedNorm, hmap1] | succ n ih =>
      calc locTwistedNorm σ_loc (n + 1 + 1) δ' = δ' * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc (n + 1) δ') := rfl
        _ = δ' * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc n δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ n) δ') := by rw [ih]
        _ = locTwistedNorm σ_loc (n + 1) δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ (n + 1)) δ' := by rw [map_mul, ← mul_assoc, ← locTwistedNorm, hmap_comp, ← RingHom.mul_def, ← pow_succ']
  have hcomm : δ' * Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) * δ' := by
    have h1 : Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])) = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) := by ext i j; simp [← RingHom.comp_apply, hσ_comp]
    calc δ' * Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) = δ' * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ') := by rw [hNδ', h1]
      _ = locTwistedNorm σ_loc p δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ p) δ' := by rw [← locTwistedNorm, hsucc_r]
      _ = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) * δ' := by rw [hNδ', hσ_pow, hmap1]
  have h01 : δ'.val 0 1 = 0 := by have hm := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 0 1) hcomm; simp [Matrix.mul_apply, Fin.sum_univ_two] at hm; exact (mul_eq_zero.mp (by linear_combination hm : δ'.val 0 1 * (ι μ₂.val - ι μ₁.val) = 0)).resolve_right (sub_ne_zero.mpr fun h ↦ hμ_ne (Units.ext (ι.injective h.symm)))
  have h10 : δ'.val 1 0 = 0 := by have hm := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 1 0) hcomm; simp [Matrix.mul_apply, Fin.sum_univ_two] at hm; exact (mul_eq_zero.mp (by linear_combination hm : δ'.val 1 0 * (ι μ₁.val - ι μ₂.val) = 0)).resolve_right (sub_ne_zero.mpr fun h ↦ hμ_ne (Units.ext (ι.injective h)))
  have hdet_ne : δ'.val 0 0 * δ'.val 1 1 ≠ 0 := fun h0 ↦ Units.ne_zero δ'.det <| by change δ'.val.det = 0; rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero, h0]
  have h00_prod (n : ℕ) : (locTwistedNorm σ_loc n δ').val 0 0 = ∏ i ∈ Finset.range n, (σ_loc ^ i) (δ'.val 0 0) := by
    induction n with | zero => simp [locTwistedNorm] | succ n ih =>
      rw [locTwistedNorm, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero]; change δ'.val 0 0 * σ_loc ((locTwistedNorm σ_loc n δ').val 0 0) = _
      rw [ih, map_prod, Finset.prod_range_succ', pow_zero, show (1 : New.LocField w →+* New.LocField w) (δ'.val 0 0) = δ'.val 0 0 from rfl, mul_comm]; exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; rfl)
  let α₁ : (New.LocField w)ˣ := Units.mk0 (δ'.val 0 0) (left_ne_zero_of_mul hdet_ne)
  have hnorm_α : localNormAt hw α₁ = μ₁ := Units.ext <| ι.injective <| by rw [locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix α₁]; change ∏ i ∈ Finset.range p, (σ_loc ^ i) (δ'.val 0 0) = _; rw [← h00_prod p, hNδ']; simp
  exact ((inert_place_structure hp hdeg σ hσ_ord hinert).2 w hw).2 μ₁ |>.mp ⟨α₁, hnorm_α⟩

end Helpers

section PlaceMatching

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- **Place-by-place orbital matching for a matched pair `(γ, δ)` with `N_σ(δ) = γ`**: equates
the global `σ`-twisted orbital sum of `a_L` at `δ` with `(C_v * ∏ C_aux)` times the global
`ω`-orbital sum of `a_F` at `γ` (when `2 p ∣ v_u(det γ)` at all inert unramified places, and
`0` otherwise). -/
theorem single_doubleCoset_matched_orbital_eq {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (hw_q₀ : w_q₀.below F = q₀) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧ (w_pick u).q = u.q ∧
      w_pick u ∉ S.S_L ∧ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (hC_v : ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
      (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
      IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
          (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
      C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
          (TauCeti.diagGL ![x ^ M, 1])) γ)
    (hC_aux : ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
      (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
      (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
      IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
          (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
      C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat Q.D L).Carrierˣ)
    (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let ZK_L : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
    let H_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ).map D_L.diagEmb
    let Z_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ ⊓ quatCenterSubgroup D_L).map D_L.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_δ : Set D_L.QuatAdelic) (ZK_L : Set D_L.QuatAdelic),
      ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct y.out • ZK_L)) : ℂ)⁻¹) *
        ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w)
          (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w)
          (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
            (D_L.evalAt w (y.out⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y.out)))) =
    open scoped Classical in
    if ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
        (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
        (2 * (p : ℤ)) ∣ (Valued.v
          (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det).log then
      (C_v * (S.Ram_aux.map C_aux).prod) * quatOrbitalVol Q.D Q.φ γ *
        ∏ᶠ u : New.FinPlace F,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
              (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u
    else 0 := by
  classical
  intro D_L ω_L ZK_L H_δ Z_δ
  let γ_of (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
  let O_F (u : New.FinPlace F) : ℂ := localOrbitalSum (locCentralizer (γ_of u)) (locCompactModCenter (γ_of u)) (S.K'_F_loc u) (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (heckeLocalMatF S q₀ M M_aux T g_T u)) (γ_of u)
  let c_u (u : New.FinPlace F) : ℂ := if u = v then C_v else if u ∈ S.Ram_aux then C_aux u else 1
  let f_loc (u : New.FinPlace F) : ℂ := if u ∉ Q.S ∧ u ∉ S.Ram_aux ∧ (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) ∧ ¬ (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log then 0 else c_u u * O_F u
  have hreg_u (u : New.FinPlace F) : (γ_of u).val.trace ^ 2 ≠ 4 * (γ_of u).val.det := fun h ↦ by have htd := trace_det_evalAt_diagEmb Q.D Q.φ γ u; rw [show (γ_of u).val.trace = _ from htd.1, show (γ_of u).val.det = _ from htd.2] at h; exact hreg ((algebraMap F (New.LocField u)).injective (by simpa [map_pow, map_mul, map_ofNat] using h))
  have hsupp_L : ∀ w ∉ heckeSupportL S w_q₀ T w_pick, heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = 1 := fun w hw ↦ by
    simp only [heckeSupportL, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or] at hw; simp [heckeLocalMatL, hw.1, hw.2.1, show ¬(w.below F ∈ S.Ram_aux ∧ w = S.w_aux (w.below F)) from fun ⟨h1, h2⟩ ↦ hw.2.2.1 ⟨w.below F, h1, h2.symm⟩, show ¬(w.below F ∈ T ∧ w = w_pick (w.below F)) from fun ⟨h1, h2⟩ ↦ hw.2.2.2 ⟨w.below F, h1, h2.symm⟩]
  have hq₀_ne_v : q₀ ≠ v := fun h ↦ hq₀_S (h ▸ Q.v_mem_S); have hq₀_ram : q₀ ∉ S.Ram_aux := fun h ↦ (hq₀_SL (S.w_aux q₀) (S.Ram_aux_props q₀ h).2.1).1 (S.Ram_aux_props q₀ h).2.2.2.1
  have h_nonsplit : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      let σ_loc := New.locMap σ.toRingHom hw_fix; let δ_w := Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom (D_L.evalAt w (D_L.diagEmb δ))
      f_loc u = localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ_w) (locTwistedCompactModCenter σ_loc δ_w) (S.K_L_loc w) (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hw)) (S.K_L_loc w) (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w)) δ_w := by
    intro u w hw hw_fix σ_loc δ_w; have hloc := isLocalNormAt_of_globalTwistedNorm Q.D Q.φ σ γ δ hnorm hw hw_fix
    by_cases huv : u = v
    · obtain rfl := huv.symm; obtain rfl := (hw_v_uniq w hw).symm
      have hgw : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w_v = TauCeti.diagGL ![S.x_L ^ M, 1] := by simp [heckeLocalMatL, show w_v ≠ w_q₀ from fun h ↦ hq₀_ne_v (hw_q₀.symm.trans (h ▸ hw_v))]
      have hgf : heckeLocalMatF S q₀ M M_aux T g_T v = TauCeti.diagGL ![x ^ M, 1] := by simp [heckeLocalMatF, hq₀_ne_v.symm]
      rw [show f_loc v = C_v * O_F v by simp [f_loc, c_u, Q.v_mem_S], S.K_L_loc_wv, hgw, hC_v (γ_of v) δ_w hw_fix hloc (hreg_u v)]; simp only [O_F, hgf]
    · by_cases huR : u ∈ S.Ram_aux
      · obtain rfl := (S.Ram_aux_props u huR).2.2.2.2.2.1 w hw; obtain ⟨_, hwu, _, _, _, _, hKw, _⟩ := S.Ram_aux_props u huR
        have hgw : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T (S.w_aux u) = TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1] := by simp [heckeLocalMatL, show S.w_aux u ≠ w_q₀ from fun h ↦ hq₀_ram (hw_q₀.symm.trans ((congrArg (New.FinPlace.below F) h).symm.trans hwu) ▸ huR), show S.w_aux u ≠ w_v from fun h ↦ huv (hwu.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v)), hwu, huR]
        have hgf : heckeLocalMatF S q₀ M M_aux T g_T u = TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1] := by simp [heckeLocalMatF, show u ≠ q₀ from fun h ↦ hq₀_ram (h ▸ huR), huv, huR]
        rw [show f_loc u = C_aux u * O_F u by simp [f_loc, c_u, huv, huR], hKw, hgw, hC_aux u huR hw hw_fix (γ_of u) δ_w hloc (hreg_u u)]; simp only [O_F, hgf]
      · have hnot_split : ¬∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u := fun hsp ↦ (split_place_structure S hp hdeg hσ_ord hsp hw).2.1.ne (show (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, hp.one_lt⟩ by simp [Fin.ext_iff]) (by simpa using hw_fix.symm)
        have huS : u ∉ Q.S := fun h ↦ hnot_split (hS_split u h huv).2; obtain ⟨hKF_u, hKL_w, hsplit_or_inert⟩ := S.unram_off_SL u huS huR; have hinert := hsplit_or_inert.resolve_left (fun h ↦ hnot_split h.1)
        have hne_q0 : u ≠ q₀ := fun h ↦ hnot_split (h ▸ hq₀_split); have hnot_T : u ∉ T := fun h ↦ hnot_split (hT u h).2.2.2.2.2
        have hgw : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = 1 := by simp [heckeLocalMatL, show w ≠ w_q₀ from fun h ↦ hne_q0 (hw.symm.trans (h ▸ hw_q₀)), show w ≠ w_v from fun h ↦ huv (hw.symm.trans (h ▸ hw_v)), hw, huR, hnot_T]
        have hgf : heckeLocalMatF S q₀ M M_aux T g_T u = 1 := by simp [heckeLocalMatF, hne_q0, huv, huR, hnot_T]
        have hω_u : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → (Q.ω.comp (New.locIdele u)) z = 1 := omega_unram_off_S Q huS
        have hf_eq_u : f_loc u = if (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log then O_F u else 0 := by
          by_cases hdvd : (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log
          · simp [f_loc, c_u, huv, huR, hdvd]
          · dsimp only [f_loc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨huS, huR, hinert, hdvd⟩ h, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
        rw [(hKL_w w hw).2, hgw, hf_eq_u]; simp only [O_F, hKF_u, hgf]
        by_cases hellip : ∀ μ : New.LocField u, μ ^ 2 - (γ_of u).val.trace * μ + (γ_of u).val.det ≠ 0
        · exact (unramified_unit_elliptic_matching hw hp hdeg (hinert w hw) σ hσ_ord hw_fix (Q.ω.comp (New.locIdele u)) hω_u (γ_of u) δ_w hloc (hreg_u u) hellip).symm
        · push Not at hellip; obtain ⟨μ₀, hroot⟩ := hellip; obtain ⟨h_u, μ₁, μ₂, hμ_ne, hdiag⟩ := exists_conj_diag_of_root (γ_of u) (hreg_u u) hroot
          rw [unramified_unit_split_matching hw hp hdeg (hinert w hw) σ hσ_ord hw_fix (Q.ω.comp (New.locIdele u)) hω_u (γ_of u) δ_w hloc ⟨h_u, μ₁, μ₂, hμ_ne, hdiag⟩]
          split_ifs with hdvd
          · rfl
          · have hnorm_diag : IsLocalNormAt hw σ_loc p δ_w (TauCeti.diagGL ![μ₁, μ₂]) := by
              obtain ⟨y, hy⟩ := hloc; refine ⟨y * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u, ?_⟩
              calc (y * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ * locTwistedNorm σ_loc p δ_w * (y * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)
                  = (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ * (y⁻¹ * locTwistedNorm σ_loc p δ_w * y) * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u := by simp only [mul_inv_rev, mul_assoc]
                _ = _ := by rw [hy, ← map_inv, ← map_mul, ← map_mul, hdiag]
            have hne_val : Valued.v μ₁.val ≠ Valued.v μ₂.val := fun hveq ↦ hdvd <| by
              have hdet_eq : (γ_of u).val.det = μ₁.val * μ₂.val := by have hc : (h_u⁻¹ * γ_of u * h_u).val.det = (γ_of u).val.det := by { simp only [Units.val_mul, Matrix.det_mul]; rw [mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp }; rw [← hc, hdiag, TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
              rw [hdet_eq, Valuation.map_mul, hveq, ← sq, WithZero.log_pow, nsmul_eq_mul, Nat.cast_ofNat]; exact mul_dvd_mul_left 2 ((hveq ▸ inert_split_localNorm_dvd hw hp hdeg hinert σ hσ_ord hw_fix hμ_ne hnorm_diag : (p : ℤ) ∣ (Valued.v μ₂.val).log))
            exact (localOrbitalSum_split_val_ne_zero (Q.ω.comp (New.locIdele u)) hdiag hne_val).symm
  have hscal_all := heckeLocalMat_scalar_and_regular hp hdeg hσ_ord hw_v_q hw_v_uniq hx S q₀ w_q₀ hq₀_S hq₀_SL hq₀_split hw_q₀ M hM M_aux hM_aux T w_pick hT g_T; have hscal := hscal_all.1
  have h_split : ∀ u : New.FinPlace F, (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∃ (w₀ : New.FinPlace L) (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u) (e : ∀ i : Fin p, New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)), (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) ∧
        let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦ Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (Units.map (baseChangeFinSplit Q.D rfl (Q.φ _)).toMonoidHom (D_L.evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) (D_L.diagEmb δ)))
        let Φ_u : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun g ↦ ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))) (g i)
        f_loc u = splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u) (splitTwistedCompactModCenter hp.pos δ_u) (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u) Φ_u δ_u := by
    intro u ⟨w₁, w₂, hne, hw₁, hw₂⟩; have hsp : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u := ⟨w₁, w₂, hne, hw₁, hw₂⟩
    let w₀ : New.FinPlace L := if u = q₀ then w_q₀ else if u ∈ T then w_pick u else w₁; have hw₀ : w₀.below F = u := by dsimp only [w₀]; split_ifs with hq hTm <;> [exact hq ▸ hw_q₀; exact (hT u hTm).2.2.1; exact hw₁]
    have hstr := split_place_structure S hp hdeg hσ_ord hsp hw₀
    let e : ∀ i : Fin p, New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) := fun i ↦ RingEquiv.ofBijective (New.locMap (algebraMap F L) (hstr.1 i)) (hstr.2.2.2.1 _ (hstr.1 i))
    refine ⟨w₀, hstr.1, e, fun _ _ ↦ rfl, ?_⟩; intro δ_u Φ_u
    have hu_v : u ≠ v := fun huv ↦ hne ((hw_v_uniq w₁ (huv ▸ hw₁)).trans (hw_v_uniq w₂ (huv ▸ hw₂)).symm)
    have hu_R : u ∉ S.Ram_aux := fun hr ↦ hne (((S.Ram_aux_props u hr).2.2.2.2.2.1 w₁ hw₁).trans ((S.Ram_aux_props u hr).2.2.2.2.2.1 w₂ hw₂).symm)
    have hnot_in : ¬(∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) := fun hi ↦ hne ((inert_place_structure hp hdeg σ hσ_ord hi).1.unique hw₁ hw₂)
    have hPhi0 : Matrix.GeneralLinearGroup.map (e ⟨0, hp.pos⟩).symm.toRingHom (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w₀) = heckeLocalMatF S q₀ M M_aux T g_T u := by
      have hstep (w : New.FinPlace L) (hw : w.below F = u) (ew : New.LocField u ≃+* New.LocField w) (hew : ∀ z, ew z = New.locMap (algebraMap F L) hw z) (hw_def : w = if u = q₀ then w_q₀ else if u ∈ T then w_pick u else w₁) : Matrix.GeneralLinearGroup.map ew.symm.toRingHom (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w) = heckeLocalMatF S q₀ M M_aux T g_T u := by
        have hi (A : GL (Fin 2) (New.LocField u)) : Matrix.GeneralLinearGroup.map ew.symm.toRingHom (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) A) = A := by ext i j; simp [← hew]
        rw [← hw] at hw_def hu_v hu_R; cases hw; by_cases huq : w.below F = q₀
        · have hw_eq : w = w_q₀ := hw_def.trans (by simp [huq])
          have hL : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (TauCeti.diagGL ![New.uniformizer (w.below F), 1]) := by dsimp only [heckeLocalMatL]; (split_ifs; rfl)
          have hF : heckeLocalMatF S q₀ M M_aux T g_T (w.below F) = TauCeti.diagGL ![New.uniformizer (w.below F), 1] := by dsimp only [heckeLocalMatF]; (split_ifs; rfl)
          rw [hL, hF]; exact hi _
        · have hnq : w ≠ w_q₀ := fun h ↦ huq (by rw [h, hw_q₀]); have hnv : w ≠ w_v := fun h ↦ hu_v (by rw [h, hw_v]); have h3 : ¬(w.below F ∈ S.Ram_aux ∧ w = S.w_aux (w.below F)) := fun ⟨hr, _⟩ ↦ hu_R hr
          by_cases huT : w.below F ∈ T
          · have hw_eq : w = w_pick (w.below F) := hw_def.trans (by simp [huq, huT]); have h4 : w.below F ∈ T ∧ w = w_pick (w.below F) := ⟨huT, hw_eq⟩
            have hL : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T (w.below F)) := by dsimp only [heckeLocalMatL]; split_ifs <;> first | rfl | contradiction
            have hF : heckeLocalMatF S q₀ M M_aux T g_T (w.below F) = g_T (w.below F) := by dsimp only [heckeLocalMatF]; (split_ifs; rfl)
            rw [hL, hF]; exact hi _
          · have h4 : ¬(w.below F ∈ T ∧ w = w_pick (w.below F)) := fun ⟨ht, _⟩ ↦ huT ht
            have hL : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = 1 := by dsimp only [heckeLocalMatL]; split_ifs <;> first | rfl | contradiction
            have hF : heckeLocalMatF S q₀ M M_aux T g_T (w.below F) = 1 := by dsimp only [heckeLocalMatF]; (split_ifs; rfl)
            rw [hL, hF, map_one]
      exact hstep w₀ hw₀ (e ⟨0, hp.pos⟩) (fun _ ↦ rfl) rfl
    have hPhi_ne0 (i : Fin p) (hi : i.1 ≠ 0) : Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)) = 1 := by
      set wi := (New.FinPlace.comap σ.toRingHom)^[i.1] w₀; have hne_w0 : wi ≠ w₀ := fun h ↦ hi (congrArg Fin.val (hstr.2.1 (a₂ := ⟨0, hp.pos⟩) h)); have hbel : wi.below F = u := hstr.1 i
      have h1 : wi ≠ w_q₀ := fun h ↦ hne_w0 (by dsimp only [w₀]; split_ifs with hq _ <;> [exact h; exact absurd (hbel.symm.trans (h ▸ hw_q₀)) hq; exact absurd (hbel.symm.trans (h ▸ hw_q₀)) hq])
      have h2 : wi ≠ w_v := fun h ↦ hu_v (hbel.symm.trans (h ▸ hw_v)); have h3 : ¬(wi.below F ∈ S.Ram_aux ∧ wi = S.w_aux (wi.below F)) := fun ⟨hr, _⟩ ↦ hu_R (hbel ▸ hr)
      have h4 : ¬(wi.below F ∈ T ∧ wi = w_pick (wi.below F)) := fun ⟨ht, heq⟩ ↦ hne_w0 (by dsimp only [w₀]; split_ifs with h1' h2' <;> [exact absurd h1' (hT u (hbel ▸ ht)).2.1; exact heq.trans (congrArg w_pick hbel); exact absurd (hbel ▸ ht) h2'])
      dsimp only [heckeLocalMatL]; split_ifs <;> first | exact map_one _ | contradiction
    have hΦ_eq : Φ_u = fun g ↦ localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (heckeLocalMatF S q₀ M M_aux T g_T u) (g ⟨0, hp.pos⟩) * ∏ i : {i : Fin p // i.1 ≠ 0}, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) 1 (g i.1) := by
      ext1 g; dsimp only [Φ_u]; rw [← Finset.prod_subtype (Finset.univ.erase ⟨0, hp.pos⟩) (fun i ↦ by simp [Fin.ext_iff]) (fun i ↦ localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) 1 (g i)), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩)]
      exact congrArg₂ (· * ·) (by change localDoubleCosetTestFn _ _ ((Matrix.GeneralLinearGroup.map (e ⟨0, hp.pos⟩).symm.toRingHom) (heckeLocalMatL _ _ _ _ _ _ _ w₀)) _ = _; rw [hPhi0]) (Finset.prod_congr rfl fun i hi ↦ by rw [hPhi_ne0 i (by simpa [Fin.ext_iff] using (Finset.mem_erase.mp hi).1)])
    have hω_triv (z : (New.LocField u)ˣ) (hz : Matrix.GeneralLinearGroup.scalar (Fin 2) z * heckeLocalMatF S q₀ M M_aux T g_T u ∈ (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u))) * {heckeLocalMatF S q₀ M M_aux T g_T u} * (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u)))) : (Q.ω.comp (New.locIdele u)) z = 1 := by
      have hmem := hscal u z hz; by_cases huS : u ∈ Q.S
      · exact (S.K'_F_loc_le_K_L_split u huS hu_v w₀ hw₀).1 z hmem
      · rw [(S.unram_off_SL u huS hu_R).1] at hmem; obtain ⟨hent, hdet⟩ := locMaxCompact_entries_det hmem; have hz_le : Valued.v z.val ≤ 1 := by simpa using hent 0 0
        have hz2 : Valued.v z.val ^ 2 = 1 := by { simpa [Matrix.det_fin_two, sq] using hdet }; exact omega_unram_off_S Q huS z ((lt_trichotomy (Valued.v z.val) 1).elim (fun hlt ↦ absurd hz2 (ne_of_lt (by rw [sq]; exact mul_lt_one_of_lt_of_le hlt hz_le))) (fun h ↦ h.elim id fun hgt ↦ absurd hz_le (not_le_of_gt hgt)))
    have hnorm_split := splitNorm_delta_u_eq Q.D Q.φ hp σ γ δ hnorm hstr.1 e (fun _ _ ↦ rfl)
    rw [show f_loc u = O_F u by simp [f_loc, c_u, hu_v, hu_R, hnot_in], hΦ_eq, split_local_orbital_matching hp (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (heckeLocalMatF S q₀ M M_aux T g_T u) hω_triv δ_u (hnorm_split ▸ hreg_u u), hnorm_split]
  rw [globalTwistedOrbitalSum_eq_vol_mul_finprod_L hp hdeg hσ_ord hS_split hw_v_uniq S (heckeSupportL S w_q₀ T w_pick) (heckeLocalMatL S w_q₀ M M_aux T w_pick g_T) hsupp_L hscal_all.2.1 γ hreg δ hnorm f_loc h_nonsplit h_split]
  have hsupp_c : (Function.mulSupport c_u).Finite := ((insert v S.Ram_aux.toFinset).finite_toSet).subset fun u hu ↦ by by_contra hnot; apply hu; simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset, not_or] at hnot; simp [c_u, hnot.1, hnot.2]
  have hsupp_OF : (Function.mulSupport O_F).Finite := by
    let Δ : F := (2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val; have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hreg
    have h5 : ∀ᶠ u in Filter.cofinite, Valued.v (algebraMap F (New.LocField u) Δ) = 1 := ((algebraMap F (New.𝔸f F) Δ).2.and (algebraMap F (New.𝔸f F) Δ⁻¹).2).mono fun u ⟨ha, hb⟩ ↦ by
      have ha' : Valued.v (algebraMap F (New.LocField u) Δ) ≤ 1 := New.mem_LocInt.mp ha; have hb' : Valued.v (algebraMap F (New.LocField u) Δ⁻¹) ≤ 1 := New.mem_LocInt.mp hb; have hmul : algebraMap F (New.LocField u) Δ * algebraMap F (New.LocField u) Δ⁻¹ = 1 := by { rw [← map_mul, mul_inv_cancel₀ hΔ0, map_one] }
      refine le_antisymm ha' (le_of_not_gt fun hlt ↦ ?_); have hlt1 := mul_lt_one_of_lt_of_le hlt hb'; rw [← Valuation.map_mul, hmul, Valuation.map_one] at hlt1; exact lt_irrefl 1 hlt1
    apply Filter.eventually_cofinite.mp
    refine ((Filter.eventually_cofinite.mpr (Q.S.finite_toSet.subset fun _ h ↦ not_not.mp h : {u : New.FinPlace F | ¬ u ∉ Q.S}.Finite)).and ((Filter.eventually_cofinite.mpr (S.Ram_aux.toFinset.finite_toSet.subset fun _ h ↦ List.mem_toFinset.mpr (not_not.mp h) : {u : New.FinPlace F | ¬ u ∉ S.Ram_aux}.Finite)).and ((Filter.eventually_cofinite.mpr ((insert q₀ T.toFinset).finite_toSet.subset fun _ h ↦ not_not.mp h : {u : New.FinPlace F | ¬ u ∉ insert q₀ T.toFinset}.Finite)).and ((Filter.eventually_cofinite.mpr ((restricted_prod_K'_F S).1 (Q.D.diagEmb γ))).and h5)))).mono fun u ⟨huS, huR, hu3, huK, huΔ⟩ ↦ ?_
    have hgf : heckeLocalMatF S q₀ M M_aux T g_T u = 1 := by simp [heckeLocalMatF, show u ≠ q₀ from fun h ↦ hu3 (h ▸ Finset.mem_insert_self _ _), show u ≠ v from fun h ↦ huS (h ▸ Q.v_mem_S), huR, show u ∉ T from fun h ↦ hu3 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))]
    have hdisc : Valued.v ((γ_of u).val.trace ^ 2 - 4 * (γ_of u).val.det) = 1 := by have htd := trace_det_evalAt_diagEmb Q.D Q.φ γ u; rw [show (γ_of u).val.trace = _ from htd.1, show (γ_of u).val.det = _ from htd.2]; simpa [Δ, map_sub, map_pow, map_mul, map_ofNat] using huΔ
    dsimp only [O_F]; rw [(S.unram_off_SL u huS huR).1, hgf]; exact localOrbitalSum_eq_one_of_unit_disc (Q.ω.comp (New.locIdele u)) (omega_unram_off_S Q huS) (γ_of u) ((S.unram_off_SL u huS huR).1 ▸ huK) hdisc
  split_ifs with hcond
  · have hf_eq : f_loc = fun u ↦ c_u u * O_F u := funext fun u ↦ by dsimp only [f_loc]; split_ifs with h <;> [exact absurd (hcond u h.1 h.2.1 h.2.2.1) h.2.2.2; rfl]
    have hv_ram : v ∉ S.Ram_aux := fun h ↦ (S.Ram_aux_props v h).1 Q.v_mem_S
    have hprod_c : ∏ᶠ u : New.FinPlace F, c_u u = C_v * (S.Ram_aux.map C_aux).prod := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert v S.Ram_aux.toFinset) (fun u hu ↦ by by_contra hnot; apply hu; simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset, not_or] at hnot; simp [c_u, hnot.1, hnot.2]), Finset.prod_insert (by simpa using hv_ram), show (∏ u ∈ S.Ram_aux.toFinset, c_u u) = ∏ u ∈ S.Ram_aux.toFinset, C_aux u from Finset.prod_congr rfl fun u hu ↦ by have huR := List.mem_toFinset.mp hu; simp [c_u, show u ≠ v from fun h ↦ hv_ram (h ▸ huR), huR], ← List.prod_toFinset C_aux S.Ram_aux_nodup]; simp [c_u]
    rw [hf_eq, finprod_mul_distrib hsupp_c hsupp_OF, hprod_c]; ring
  · push Not at hcond; obtain ⟨u₀, hu₀_S, hu₀_R, hu₀_inert, hu₀_ndvd⟩ := hcond
    have hf_u0 : f_loc u₀ = 0 := by dsimp only [f_loc]; split_ifs with h; rfl; exact absurd ⟨hu₀_S, hu₀_R, hu₀_inert, hu₀_ndvd⟩ h
    have hfin_det : {u : New.FinPlace F | Valued.v (γ_of u).val.det ≠ 1}.Finite := (((restricted_prod_K'_F S).1 (Q.D.diagEmb γ)).union ((Q.S.finite_toSet).union S.Ram_aux.toFinset.finite_toSet)).subset fun u hu ↦ by by_contra hnot; simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, not_or] at hnot; exact hu (locMaxCompact_entries_det ((S.unram_off_SL u hnot.2.1 hnot.2.2).1 ▸ not_not.mp hnot.1)).2
    have hsupp_f : (Function.mulSupport f_loc).Finite := ((hsupp_c.union hsupp_OF).union hfin_det).subset fun u hu ↦ by by_contra hnot; apply hu; simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_ofPred_eq, not_or, not_not] at hnot; simp [f_loc, show (Valued.v (γ_of u).val.det).log = 0 by rw [hnot.2, WithZero.log_one], hnot.1.1, hnot.1.2]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert u₀ hsupp_f.toFinset) (fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsupp_f.mem_toFinset.mpr hu))), Finset.prod_eq_zero (Finset.mem_insert_self u₀ _) hf_u0, mul_zero]

end PlaceMatching
end Lib.HilbertGalois.BaseChange
