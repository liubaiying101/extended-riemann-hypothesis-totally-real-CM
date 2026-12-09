module

public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Auxiliary local-norm and diagonalization helpers for `V0PlaceMatching`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0PlaceMatchingAux

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma v0_isLocalNormAt_of_globalTwistedNorm (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (σ : L ≃ₐ[F] L) (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p
      (Units.map (baseChangeFinSplit D rfl (φ (w.below F))).toMonoidHom
        ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb δ)))
      (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
  cases hw; refine ⟨1, ?_⟩; rw [inv_one, one_mul, mul_one]
  let φ_L (w' : New.FinPlace L) := baseChangeFinSplit D (rfl : w'.below F = w'.below F) (φ (w'.below F))
  have hstep (n : ℕ) :
      locTwistedNorm (New.locMap σ.toRingHom hw_fix) n
        (Units.map (φ_L w).toMonoidHom ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb δ))) =
      Units.map (φ_L w).toMonoidHom
        ((baseChangeQuat D L).evalAt w ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ n δ))) := by
    induction n with
    | zero => simp [locTwistedNorm, globalTwistedNorm]
    | succ m ih =>
      rw [locTwistedNorm, globalTwistedNorm, map_mul, map_mul, map_mul, ih]
      congr 1; apply Units.ext
      have h1_fn (w' : New.FinPlace L) (hw' : New.FinPlace.comap σ.toRingHom w = w') :
          Units.map (φ_L w).toMonoidHom
            ((baseChangeQuat D L).evalAt w (galoisAdelic D σ ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ m δ)))) =
          Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw')
            (Units.map (φ_L w').toMonoidHom
              ((baseChangeQuat D L).evalAt w' ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ m δ)))) := by
        have hbase := baseChangeFinSplit_evalAt_galoisAdelic D φ σ w
          ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ m δ))
        cases hw'; exact hbase
      have h1 := congrArg Units.val (h1_fn w hw_fix)
      have hdiag : galoisAdelic D σ ((baseChangeQuat D L).diagEmb (globalTwistedNorm D σ m δ)) =
          (baseChangeQuat D L).diagEmb (galoisCarrier D σ (globalTwistedNorm D σ m δ)) := by
        apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          exact New.adeleMap_algebraMap σ.toRingHom _
      rw [← hdiag]; exact h1.symm
  rw [hstep p, hnorm]
  apply Units.ext
  have hev : (D.evalAt (w.below F) (D.diagEmb γ)).val =
      quatMap (algebraMap F (New.LocField (w.below F))) γ.val := QuaternionAlgebra.ext rfl rfl rfl rfl
  have hdec := congrArg (φ (w.below F)) (quat_decomp (D.evalAt (w.below F) (D.diagEmb γ)).val)
  simp only [map_add, map_smul, map_one] at hdec
  change φ_L w (quatMap (algebraMap L (New.LocField w)) (quatMap (algebraMap F L) γ.val)) =
    (φ (w.below F) (D.evalAt (w.below F) (D.diagEmb γ)).val).map (New.locMap (algebraMap F L) rfl)
  rw [hdec, hev]; dsimp only [φ_L, baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    map_add, map_mul, apply_ite (New.locMap (algebraMap F L) rfl), map_one, map_zero, quatMap,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, New.locMap_algebraMap]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma v0_splitNorm_delta_u_eq (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (hp : p.Prime) (σ : L ≃ₐ[F] L) (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    {u : New.FinPlace F} {w₀ : New.FinPlace L}
    (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u)
    (e : ∀ i : Fin p, New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))
    (he : ∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) :
    splitNorm (fun i : Fin p ↦
      Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
        (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom
          ((baseChangeQuat D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
            ((baseChangeQuat D L).diagEmb δ)))) =
      Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)) := by
  let i0 : Fin p := ⟨0, hp.pos⟩
  have hw₀ : w₀.below F = u := hw_i i0
  let e₀ : New.LocField u ≃+* New.LocField w₀ := e i0
  have he₀ : ∀ z, e₀ z = New.locMap (algebraMap F L) hw₀ z := he i0
  let eval_u : (baseChangeQuat D L).Carrierˣ →* GL (Fin 2) (New.LocField u) :=
    { toFun := fun q ↦ Matrix.GeneralLinearGroup.map e₀.symm.toRingHom
        (Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom
          ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb q)))
      map_one' := by simp, map_mul' := fun a b ↦ by simp }
  have hcom_pow (n : ℕ) : New.FinPlace.comap (σ ^ n : L ≃ₐ[F] L).toRingHom w₀ =
      (New.FinPlace.comap σ.toRingHom)^[n] w₀ := by
    induction n with
    | zero => ext z; rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih, pow_succ]; ext z; rfl
  have hgn (n : ℕ) : globalTwistedNorm D σ n δ =
      (List.ofFn fun i : Fin n ↦ galoisCarrier D (σ ^ i.1) δ).prod := by
    induction n with
    | zero => simp [globalTwistedNorm]
    | succ m ih =>
      have hpow (k : ℕ) : galoisCarrier D σ (galoisCarrier D (σ ^ k) δ) =
          galoisCarrier D (σ ^ (k + 1)) δ := by ext <;> simp [galoisCarrier, pow_succ']
      rw [globalTwistedNorm, ih, List.ofFn_succ, List.prod_cons, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, hpow]; rfl
  have hcoord (i : Fin p) :
      Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
        (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom
          ((baseChangeQuat D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
            ((baseChangeQuat D L).diagEmb δ))) = eval_u (galoisCarrier D (σ ^ i.1) δ) := by
    have hcom := hcom_pow i.1
    have hloc_incl : (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom).comp
        (New.locMap (algebraMap F L) (hw_i i)) = New.locMap (algebraMap F L) hw₀ :=
      RingHom.ext fun z ↦ (HeightOneSpectrum.denseRange_algebraMap F u).eq
        (fun a ↦ by
          change New.locMap _ hcom (New.locMap (algebraMap F L) (hw_i i) (algebraMap F _ a)) = _
          rw [New.locMap_algebraMap, New.locMap_algebraMap, New.locMap_algebraMap]
          exact congrArg (algebraMap L _) ((σ ^ i.1).commutes a))
        ((New.continuous_locMap _ hcom).comp (New.continuous_locMap _ (hw_i i)))
        (New.continuous_locMap _ hw₀) z
    have hcomp : (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom).comp (e i).toRingHom =
        e₀.toRingHom := RingHom.ext fun z ↦ by
      change New.locMap _ hcom (e i z) = e₀ z; rw [he i, he₀]
      exact RingHom.congr_fun hloc_incl z
    have hgal_at : Units.map (baseChangeFinSplit D rfl (φ (w₀.below F))).toMonoidHom
          ((baseChangeQuat D L).evalAt w₀ (galoisAdelic D (σ ^ i.1) ((baseChangeQuat D L).diagEmb δ))) =
        Matrix.GeneralLinearGroup.map (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom)
          (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom
            ((baseChangeQuat D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
              ((baseChangeQuat D L).diagEmb δ))) := by
      have h0 (w₁ : New.FinPlace L) (hw₁ : New.FinPlace.comap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom w₀ = w₁) :
          Units.map (baseChangeFinSplit D rfl (φ (w₀.below F))).toMonoidHom
            ((baseChangeQuat D L).evalAt w₀ (galoisAdelic D (σ ^ i.1) ((baseChangeQuat D L).diagEmb δ))) =
          Matrix.GeneralLinearGroup.map (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hw₁)
            (Units.map (baseChangeFinSplit D rfl (φ (w₁.below F))).toMonoidHom
              ((baseChangeQuat D L).evalAt w₁ ((baseChangeQuat D L).diagEmb δ))) := by
        have hbase := baseChangeFinSplit_evalAt_galoisAdelic D φ (σ ^ i.1) w₀ ((baseChangeQuat D L).diagEmb δ)
        cases hw₁; exact hbase
      exact h0 _ hcom
    have hdiag : galoisAdelic D (σ ^ i.1) ((baseChangeQuat D L).diagEmb δ) =
        (baseChangeQuat D L).diagEmb (galoisCarrier D (σ ^ i.1) δ) := by
      apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        exact New.adeleMap_algebraMap ((σ ^ i.1 : L ≃ₐ[F] L).toRingHom) _
    rw [hdiag] at hgal_at
    have h1 := hgal_at
    have hmap_eq : (Matrix.GeneralLinearGroup.map e₀.symm.toRingHom).comp
        (Matrix.GeneralLinearGroup.map (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom)) =
        Matrix.GeneralLinearGroup.map (e i).symm.toRingHom :=
      MonoidHom.ext fun g : GL (Fin 2) _ ↦ Units.ext <| Matrix.ext fun (r c : Fin 2) ↦ by
        apply e₀.injective
        change e₀ (e₀.symm ((New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom) (g.val r c))) =
          e₀ ((e i).symm (g.val r c))
        rw [e₀.apply_symm_apply]
        have hcomp' := RingHom.congr_fun hcomp ((e i).symm (g.val r c))
        change (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom) (e i ((e i).symm (g.val r c))) =
          e₀ ((e i).symm (g.val r c)) at hcomp'
        rw [(e i).apply_symm_apply] at hcomp'
        exact hcomp'
    change ((Matrix.GeneralLinearGroup.map (e i).symm.toRingHom).comp
        (Units.map (baseChangeFinSplit D rfl (φ _)).toMonoidHom)) _ =
      Matrix.GeneralLinearGroup.map e₀.symm.toRingHom _
    rw [show Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom _ =
      Units.map (baseChangeFinSplit D rfl (φ (w₀.below F))).toMonoidHom _ by cases hw₀; rfl, h1]
    change _ = ((Matrix.GeneralLinearGroup.map e₀.symm.toRingHom).comp
      (Matrix.GeneralLinearGroup.map (New.locMap (σ ^ i.1 : L ≃ₐ[F] L).toRingHom hcom))) _
    rw [hmap_eq]; rfl
  simp_rw [splitNorm, hcoord]
  rw [show (List.ofFn fun i : Fin p ↦ eval_u (galoisCarrier D (σ ^ i.1) δ)) =
      (List.ofFn fun i : Fin p ↦ galoisCarrier D (σ ^ i.1) δ).map eval_u by
      rw [List.map_ofFn]; rfl, ← MonoidHom.map_list_prod, ← hgn, hnorm]
  change Matrix.GeneralLinearGroup.map e₀.symm.toRingHom (Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom
    ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb (Units.map (quatMap (algebraMap F L)).toMonoidHom γ)))) = _
  have hev : (D.evalAt u (D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
    QuaternionAlgebra.ext rfl rfl rfl rfl
  have hdec := congrArg (φ u) (quat_decomp (D.evalAt u (D.diagEmb γ)).val)
  simp only [map_add, map_smul, map_one] at hdec
  have hbase : Units.map (baseChangeFinSplit D hw₀ (φ u)).toMonoidHom
      ((baseChangeQuat D L).evalAt w₀ ((baseChangeQuat D L).diagEmb
        (Units.map (quatMap (algebraMap F L)).toMonoidHom γ))) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw₀)
        (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
    apply Units.ext
    change baseChangeFinSplit D hw₀ (φ u) (quatMap (algebraMap L (New.LocField w₀)) (quatMap (algebraMap F L) γ.val)) =
      (φ u (D.evalAt u (D.diagEmb γ)).val).map (New.locMap (algebraMap F L) hw₀)
    rw [hdec, hev]; dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]; ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_add, map_mul, apply_ite (New.locMap (algebraMap F L) hw₀), map_one, map_zero, quatMap,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, New.locMap_algebraMap]
  rw [hbase]; apply Units.ext; apply Matrix.ext; intro r c
  change e₀.symm (New.locMap (algebraMap F L) hw₀ _) = _; rw [← he₀, e₀.symm_apply_apply]

lemma v0_exists_conj_diag_of_root {K : Type*} [Field K] (A : GL (Fin 2) K)
    (hreg : A.val.trace ^ 2 ≠ 4 * A.val.det) {μ₁ : K} (hroot : μ₁ ^ 2 - A.val.trace * μ₁ + A.val.det = 0) :
    ∃ (h : GL (Fin 2) K) (u₁ u₂ : Kˣ), u₁ ≠ u₂ ∧ h⁻¹ * A * h = TauCeti.diagGL ![u₁, u₂] := by
  let μ₂ : K := A.val.trace - μ₁
  have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ hreg <| by
    have htr : A.val.trace = 2 * μ₁ := by dsimp [μ₂] at heq; linear_combination -heq
    linear_combination -4 * hroot + (A.val.trace - 2 * μ₁) * htr
  have hprod : μ₁ * μ₂ = A.val.det := by dsimp [μ₂]; linear_combination -hroot
  let u₁ : Kˣ := Units.mk0 μ₁ (fun h0 ↦ A.det.ne_zero (by change A.val.det = 0; rw [← hprod, h0, zero_mul]))
  let u₂ : Kˣ := Units.mk0 μ₂ (fun h0 ↦ A.det.ne_zero (by change A.val.det = 0; rw [← hprod, h0, mul_zero]))
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hμ_ne (congrArg Units.val h)
  have hmk (P : Matrix (Fin 2) (Fin 2) K) (hP : P.det ≠ 0) (hAP : A.val * P = P * (TauCeti.diagGL ![u₁, u₂]).val) :
      ∃ h : GL (Fin 2) K, h⁻¹ * A * h = TauCeti.diagGL ![u₁, u₂] :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hP, by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact Units.ext hAP⟩
  have htr : A.val.trace = A.val 0 0 + A.val 1 1 := Matrix.trace_fin_two _
  have hdt : A.val.det = A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 := Matrix.det_fin_two _
  rw [htr, hdt] at hroot
  have hroot2 : μ₂ ^ 2 - (A.val 0 0 + A.val 1 1) * μ₂ + (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) = 0 := by
    dsimp [μ₂]; rw [htr]; linear_combination hroot
  have he1 : A.val 0 1 * A.val 1 0 = (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) := by linear_combination -hroot
  have he2 : A.val 0 1 * A.val 1 0 = (μ₂ - A.val 0 0) * (μ₂ - A.val 1 1) := by linear_combination -hroot2
  by_cases hb : A.val 0 1 ≠ 0
  · refine (hmk !![A.val 0 1, A.val 0 1; μ₁ - A.val 0 0, μ₂ - A.val 0 0] (fun h0 ↦
        hb (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne.symm) <| by
          rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂] <;>
      [ring; ring; (rw [mul_comm (A.val 1 0), he1]; ring); (rw [mul_comm (A.val 1 0), he2]; ring)]
  · rw [not_not] at hb; by_cases hc : A.val 1 0 ≠ 0
    · refine (hmk !![μ₁ - A.val 1 1, μ₂ - A.val 1 1; A.val 1 0, A.val 1 0] (fun h0 ↦
          hc (mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne) <| by
            rw [Matrix.det_fin_two] at h0; dsimp at h0; linear_combination h0)) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩
      have h01' : (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) = 0 := by rw [← he1, hb, zero_mul]
      have h02' : (μ₂ - A.val 0 0) * (μ₂ - A.val 1 1) = 0 := by rw [← he2, hb, zero_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, hb] <;>
        [linear_combination -h01'; linear_combination -h02'; ring; ring]
    · rw [not_not] at hc; rw [hb, zero_mul, sub_zero] at hroot
      rcases mul_eq_zero.mp (by linear_combination hroot : (μ₁ - A.val 0 0) * (μ₁ - A.val 1 1) = 0) with h00 | h11
      · refine ⟨1, u₁, u₂, hu_ne, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [u₁, u₂, hb, hc, sub_eq_zero.mp h00, μ₂, htr]
      · refine (hmk !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]) ?_).imp fun h hh ↦ ⟨u₁, u₂, hu_ne, hh⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂, hb, hc, sub_eq_zero.mp h11, μ₂, htr]

open Classical in
lemma v0_split_hecke_h0_hi_eq {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) {σ : L ≃ₐ[F] L}
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    {u : New.FinPlace F} (hu_not_v : u ≠ v) (hu_not_R : u ∉ S.Ram_aux)
    {w₀ : New.FinPlace L} (hw₀ : w₀.below F = u)
    (hw0_def : w₀ = if u = v₀ then w₁₀ else if u ∈ T then w_pick u
      else (New.FinPlace.comap_surjective (algebraMap F L) u).choose)
    (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u)
    (hinj : Function.Injective fun i : Fin p ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
    (hbij : ∀ w : New.FinPlace L, ∀ hw : w.below F = u, Function.Bijective (New.locMap (algebraMap F L) hw))
    (e : ∀ i : Fin p, New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))
    (he : ∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) :
    Matrix.GeneralLinearGroup.map (e ⟨0, hp.pos⟩).symm.toRingHom
        (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
          ((New.FinPlace.comap σ.toRingHom)^[0] w₀)) =
      heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u ∧
    ∀ i : {i : Fin p // i.1 ≠ 0}, Matrix.GeneralLinearGroup.map (e i.1).symm.toRingHom
        (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
          ((New.FinPlace.comap σ.toRingHom)^[i.1.1] w₀)) = 1 := by
  classical
  constructor
  · have hcase_eq (w' : New.FinPlace L) (hw' : w₀ = w') (e' : New.LocField u ≃+* New.LocField w')
        (he' : ∀ t, e' t = New.locMap (algebraMap F L) (hw' ▸ hw₀) t) :
        Matrix.GeneralLinearGroup.map (e ⟨0, hp.pos⟩).symm.toRingHom
            (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
              ((New.FinPlace.comap σ.toRingHom)^[0] w₀)) =
          Matrix.GeneralLinearGroup.map e'.symm.toRingHom
            (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w') := by
      subst hw'
      have he_eq : e ⟨0, hp.pos⟩ = e' := RingEquiv.ext fun t ↦ (he ⟨0, hp.pos⟩ t).trans (he' t).symm
      rw [he_eq]; rfl
    by_cases hv0 : u = v₀
    · subst hv0
      have hw0_eq : w₀ = w₁₀ := by rw [hw0_def]; simp
      let e' := RingEquiv.ofBijective (New.locMap (algebraMap F L) (hw0_eq ▸ hw₀)) (hbij w₁₀ (hw0_eq ▸ hw₀))
      rw [hcase_eq w₁₀ hw0_eq e' (fun _ ↦ rfl), heckeLocalMatL_v0_at_w10, heckeLocalMatF_v0_at_v0]
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [e', show e'.symm (New.locMap (algebraMap F L) hw₁₀ _) = _ from e'.symm_apply_apply _]
    · by_cases huT : u ∈ T
      · have hw0_eq : w₀ = w_pick u := by rw [hw0_def]; simp [hv0, huT]
        let e' := RingEquiv.ofBijective (New.locMap (algebraMap F L) (hw0_eq ▸ hw₀)) (hbij _ (hw0_eq ▸ hw₀))
        rw [hcase_eq (w_pick u) hw0_eq e' (fun _ ↦ rfl),
          heckeLocalMatL_v0_at_T S v₀ hv₀_S w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T huT
            (hT u huT).1 hu_not_R (hT u huT).2.1,
          heckeLocalMatF_v0_at_T S v₀ hv₀_S M_v0 M M_aux T g_T huT (hT u huT).1 hu_not_R]
        have hloc_map_eq : ∀ {a : New.FinPlace F} (ha : (w_pick u).below F = a) (hb : a = u),
            Matrix.GeneralLinearGroup.map e'.symm.toRingHom
              (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) ha) (g_T a)) = g_T u := by
          rintro a ha rfl; apply Units.ext; apply Matrix.ext; intro r s; exact e'.symm_apply_apply ((g_T a).val r s)
        exact hloc_map_eq _ (hT u huT).2.1
      · let wc := (New.FinPlace.comap_surjective (algebraMap F L) u).choose
        have hw0_eq : w₀ = wc := by rw [hw0_def, ite_eq_right fun h ↦ absurd h hv0, ite_eq_right fun h ↦ absurd h huT]
        let e' := RingEquiv.ofBijective (New.locMap (algebraMap F L) (hw0_eq ▸ hw₀)) (hbij _ (hw0_eq ▸ hw₀))
        rw [hcase_eq wc hw0_eq e' (fun _ ↦ rfl),
          heckeLocalMatL_v0_eq_one_off S (w := wc)
            (by have hw_eq := (New.FinPlace.comap_surjective (algebraMap F L) u).choose_spec
                simp only [heckeSupportL_v0, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton, List.mem_toFinset, List.mem_map, not_or]
                exact ⟨⟨⟨fun h ↦ hv0 ((hw_eq.symm.trans (congrArg (New.FinPlace.below F) h)).trans hw₁₀),
                  fun h ↦ hu_not_v ((hw_eq.symm.trans (congrArg (New.FinPlace.below F) h)).trans hw_v)⟩,
                  fun ⟨u', hu', h2⟩ ↦ hu_not_R (((S.Ram_aux_props u' hu').2.1.symm.trans
                    ((congrArg (New.FinPlace.below F) h2).trans hw_eq)) ▸ hu')⟩,
                  fun ⟨u', hu', h2⟩ ↦ huT (((hT u' hu').2.1.symm.trans
                    ((congrArg (New.FinPlace.below F) h2).trans hw_eq)) ▸ hu')⟩),
          heckeLocalMatF_v0_eq_one_off S (u := u) (by simp only [heckeSupportF_v0,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, not_or]; exact ⟨⟨⟨hv0, hu_not_v⟩, hu_not_R⟩, huT⟩),
          map_one]
  · intro i
    have hne0 : (New.FinPlace.comap σ.toRingHom)^[i.1.1] w₀ ≠ w₀ :=
      show (New.FinPlace.comap σ.toRingHom)^[i.1.1] w₀ ≠
          (New.FinPlace.comap σ.toRingHom)^[(⟨0, hp.pos⟩ : Fin p).1] w₀ from
        hinj.ne (fun h ↦ i.2 (congrArg Fin.val h))
    rw [heckeLocalMatL_v0_eq_one_off S ?_, map_one]
    simp only [heckeSupportL_v0, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, List.mem_toFinset, List.mem_map, not_or]
    refine ⟨⟨⟨fun h ↦ by
        by_cases hv0 : u = v₀
        · have hw0_eq : w₀ = w₁₀ := by rw [hw0_def]; split_ifs; rfl
          exact hne0 (h.trans hw0_eq.symm)
        · exact hv0 ((hw_i i.1).symm.trans ((congrArg (New.FinPlace.below F) h).trans hw₁₀)),
      fun h ↦ hu_not_v ((hw_i i.1).symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v))⟩,
      fun ⟨u', hu', h2⟩ ↦ hu_not_R (((S.Ram_aux_props u' hu').2.1.symm.trans
        ((congrArg (New.FinPlace.below F) h2).trans (hw_i i.1))) ▸ hu')⟩,
      fun ⟨u', hu', h2⟩ ↦ hne0 (by
        have hu_eq : u' = u := (hT u' hu').2.1.symm.trans
          ((congrArg (New.FinPlace.below F) h2).trans (hw_i i.1))
        have hv0 : u ≠ v₀ := fun h ↦ (hT u' hu').1 (by rw [hu_eq, h]; exact hv₀_S)
        have hu_is : u ∈ T := by rw [← hu_eq]; exact hu'
        have hw0_is : w₀ = w_pick u := by rw [hw0_def]; simp [hv0, hu_is]
        exact h2.symm.trans (by rw [hu_eq]; exact hw0_is.symm))⟩

end V0PlaceMatchingAux
end Lib.HilbertGalois.BaseChange