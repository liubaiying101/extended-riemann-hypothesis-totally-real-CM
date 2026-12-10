module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.QuatGlobalNormHelpers
public import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Local norm and splitting-equivariance helpers for `QuatGlobalNormMatching`

* `quadGalLoc`: local Galois action on `L_w[√d]` at a `σ`-fixed place `w`.
* `locMap_pow_eq_one`, `localNorm_surjective_of_comap_ne`, `locMap_localNorm_eq_prod_of_orderOf`:
  local Galois and local-norm identities for prime-degree cyclic extensions.
* `baseChangeFinSplit_eval_base`, `baseChangeFinSplit_map_sigma`: compatibility of
  `baseChangeFinSplit` with global base change and the local Galois action `σ_loc`.
* `exists_quadLoc_prod_eq_of_isLocalNormAt`: pulls back `IsLocalNormAt` in `GL₂(L_w)` to a
  `p`-fold `σ_loc`-norm relation in `L_w[√d]`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section LocalNormHelpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- Local Galois action on `L_w[√d]` induced by `σ ∈ Gal(L/F)` fixing the place `w`. -/
def quadGalLoc (d : F) (σ : L ≃ₐ[F] L) {w : New.FinPlace L}
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    QuadraticAlgebra (New.LocField w)
      (algebraMap L (New.LocField w) (algebraMap F L d)) 0 →+*
    QuadraticAlgebra (New.LocField w)
      (algebraMap L (New.LocField w) (algebraMap F L d)) 0 where
  toFun z := ⟨New.locMap σ.toRingHom hw_fix z.re, New.locMap σ.toRingHom hw_fix z.im⟩
  map_one' := QuadraticAlgebra.ext (by simp [QuadraticAlgebra.re_one])
    (by simp [QuadraticAlgebra.im_one])
  map_mul' _ _ := QuadraticAlgebra.ext (by simp) (by simp)
  map_zero' := QuadraticAlgebra.ext (by simp) (by simp)
  map_add' _ _ := QuadraticAlgebra.ext (by simp) (by simp)

private lemma comap_pow {F L : Type} [Field F] [Field L] [Algebra F L]
    (τ : L ≃ₐ[F] L) {w : New.FinPlace L}
    (hw_fix : New.FinPlace.comap τ.toRingHom w = w) (i : ℕ) :
    New.FinPlace.comap ((τ ^ i : L ≃ₐ[F] L) : L →+* L) w = w := by
  induction i with
  | zero => ext x; exact Iff.rfl
  | succ i ih =>
    ext x; rw [New.FinPlace.mem_comap]
    have hmul : ((τ ^ (i + 1) : L ≃ₐ[F] L) : L →+* L) =
        ((τ ^ i : L ≃ₐ[F] L) : L →+* L).comp τ.toRingHom := by ext y; simp [pow_succ]
    rw [hmul]
    change RingOfIntegers.mapRingHom ((τ ^ i : L ≃ₐ[F] L) : L →+* L)
      (RingOfIntegers.mapRingHom τ.toRingHom x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [← New.FinPlace.mem_comap, ih, ← New.FinPlace.mem_comap, hw_fix]

private lemma locMap_pow_apply {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (τ : L ≃ₐ[F] L) {w : New.FinPlace L}
    (hw_fix : New.FinPlace.comap τ.toRingHom w = w) (i : ℕ) (z : New.LocField w) :
    New.locMap ((τ ^ i : L ≃ₐ[F] L) : L →+* L) (comap_pow τ hw_fix i) z =
      (New.locMap τ.toRingHom hw_fix ^ i) z := by
  have hcont (n : ℕ) : Continuous (New.locMap τ.toRingHom hw_fix ^ n) := by
    induction n with
    | zero => simpa using continuous_id
    | succ n ih => rw [pow_succ']; exact (New.continuous_locMap _ hw_fix).comp ih
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).eq
    (fun x ↦ ?_) (New.continuous_locMap _ (comap_pow τ hw_fix i)) (hcont i) z
  rw [New.locMap_algebraMap]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ']
    change algebraMap L (New.LocField w) (τ ((τ ^ i) x)) =
      New.locMap τ.toRingHom hw_fix ((New.locMap τ.toRingHom hw_fix ^ i) _)
    rw [← ih, New.locMap_algebraMap]; rfl

private lemma locMap_sigma_comp_incl {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw) =
      New.locMap (algebraMap F L) hw :=
  RingHom.ext fun z ↦ (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).eq
    (fun x ↦ by simp [σ.commutes])
    ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw))
    (New.continuous_locMap _ hw) z

/-- At a `τ`-fixed place `w`, the induced local automorphism `τ_loc` satisfies `τ_loc ^ p = 1`. -/
theorem locMap_pow_eq_one {p : ℕ} (τ : L ≃ₐ[F] L) (hτ_ord : orderOf τ = p)
    {w : New.FinPlace L} (hw_fix : New.FinPlace.comap τ.toRingHom w = w) :
    New.locMap τ.toRingHom hw_fix ^ p = 1 := by
  have _ := ‹NumberField F›
  refine RingHom.ext fun z ↦ ?_
  rw [← locMap_pow_apply τ hw_fix p z]
  have hp1 : τ ^ p = 1 := hτ_ord ▸ pow_orderOf_eq_one τ
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).eq
    (fun x ↦ ?_) (New.continuous_locMap _ (comap_pow τ hw_fix p)) continuous_id z
  rw [New.locMap_algebraMap, hp1]; rfl

private lemma locField_finrank_eq_one {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {w : New.FinPlace L}
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1) :
    letI : Algebra (New.LocField (w.below F)) (New.LocField w) :=
      (New.locMap (algebraMap F L) rfl).toAlgebra
    Module.finrank (New.LocField (w.below F)) (New.LocField w) = 1 := by
  let u := w.below F
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have h_map := IsDedekindDomain.HeightOneSpectrum.eq_adicCompletionExtension_of_continuous
    F L u w (New.continuous_locMap (algebraMap F L) rfl) (fun z ↦ New.locMap_algebraMap _ _ z)
  open scoped AdicCompletionExtension in
  rw [← IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] at h_map
  open scoped AdicCompletionExtension in
  rw [congrArg RingHom.toAlgebra h_map, toAlgebra_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion, he, hf, one_mul]

/-- For a prime-degree Galois extension `L/F`, if some `τ ∈ Gal(L/F)` moves the finite place `w`,
then `New.localNorm F w` is surjective onto `(New.LocField (w.below F))ˣ`. -/
theorem localNorm_surjective_of_comap_ne {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (τ : L ≃ₐ[F] L)
    (w : New.FinPlace L) (hw_ne : New.FinPlace.comap τ.toRingHom w ≠ w) :
    Function.Surjective (New.localNorm F w) := by
  let w' := New.FinPlace.comap τ.toRingHom w
  have hw'_below : w'.below F = w.below F := by
    ext x; change RingOfIntegers.mapRingHom τ.toRingHom (algebraMap (𝓞 F) (𝓞 L) x) ∈ w.asIdeal ↔ _
    rw [show RingOfIntegers.mapRingHom τ.toRingHom (algebraMap (𝓞 F) (𝓞 L) x) =
      algebraMap (𝓞 F) (𝓞 L) x from RingOfIntegers.ext (τ.commutes (x : F))]; rfl
  let S : Set (New.FinPlace L) := {v : New.FinPlace L | v.below F = w.below F}
  have hmul : S.ncard * (w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F)) = p := by
    simpa [S, hdeg] using w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
  have hncard_ne : S.ncard ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact hp.ne_zero hmul.symm
  have h2_le : 2 ≤ S.ncard := (Set.ncard_pair hw_ne.symm) ▸ Set.ncard_le_ncard
    (by rintro v (rfl | rfl); exacts [rfl, hw'_below])
    (Set.finite_of_ncard_pos (Nat.pos_of_ne_zero hncard_ne))
  have hncard_eq : S.ncard = p := (hp.eq_one_or_self_of_dvd S.ncard ⟨_, hmul.symm⟩).resolve_left (by omega)
  obtain ⟨he, hf⟩ := mul_eq_one.mp (mul_left_cancel₀ hp.ne_zero ((hncard_eq ▸ hmul).trans (mul_one p).symm))
  have hfin_eq := locField_finrank_eq_one he hf
  let _ : Algebra (New.LocField (w.below F)) (New.LocField w) := (New.locMap (algebraMap F L) rfl).toAlgebra
  obtain ⟨_, hnorm⟩ := New.IsPlaceOver.finite_and_localNorm_eq_norm F w
  intro y; refine ⟨Units.map (New.locMap (algebraMap F L) rfl).toMonoidHom y, Units.ext ?_⟩
  rw [hnorm, Units.coe_map]
  change Algebra.norm (New.LocField (w.below F)) (algebraMap (New.LocField (w.below F)) (New.LocField w) y.val) = y.val
  rw [Algebra.norm_algebraMap, hfin_eq, pow_one]

/-- For a prime-degree cyclic Galois extension `L/F` generated by `τ`, at any `τ`-fixed place
`w`, the local norm mapped back to `L_w` equals `∏_{i < p} τ_loc^i`. -/
theorem locMap_localNorm_eq_prod_of_orderOf {p : ℕ} [IsGalois F L]
    (hdeg : Module.finrank F L = p) (τ : L ≃ₐ[F] L) (hτ_ord : orderOf τ = p)
    (w : New.FinPlace L) (hw_fix : New.FinPlace.comap τ.toRingHom w = w)
    (y : (New.LocField w)ˣ) :
    New.locMap (algebraMap F L) rfl (New.localNorm F w y).val =
      ∏ i ∈ Finset.range p, (New.locMap τ.toRingHom hw_fix ^ i) y.val := by
  let τ_loc : New.LocField w →+* New.LocField w := New.locMap τ.toRingHom hw_fix
  have hcard_gal : Fintype.card Gal(L/F) = p := by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  let e : Fin p ≃ Gal(L/F) := Equiv.ofBijective (fun i ↦ τ ^ (i : ℕ))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (pow_injOn_Iio_orderOf (hτ_ord ▸ i.isLt) (hτ_ord ▸ j.isLt) hij), by rw [Fintype.card_fin, hcard_gal]⟩)
  have h_unfold : (New.localNorm F w y : New.LocField (w.below F)) = New.adeleNorm F L (New.locIdele w y).val (w.below F) := rfl
  rw [h_unfold, ← New.adeleMap_apply (algebraMap F L) rfl]
  change (New.finAdeleIncl F L (New.adeleNorm F L (New.locIdele w y).val)) w = _
  rw [New.finAdeleIncl_adeleNorm]
  have heval : (∏ σ : Gal(L/F), New.adeleMap (σ : L →+* L) (New.locIdele w y).val) w =
      ∏ σ : Gal(L/F), New.adeleMap (σ : L →+* L) (New.locIdele w y).val w := map_prod (New.evalAt w) _ Finset.univ
  rw [heval, ← Fintype.prod_equiv e _ (fun σ ↦ New.adeleMap (σ : L →+* L) (New.locIdele w y).val w) (fun _ ↦ rfl),
    ← Fin.prod_univ_eq_prod_range (fun i ↦ (τ_loc ^ i) y.val)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change New.adeleMap ((τ ^ (i : ℕ) : L ≃ₐ[F] L) : L →+* L) (New.locIdele w y).val w = _
  rw [New.adeleMap_apply _ (comap_pow τ hw_fix i), New.locIdele_apply_self, locMap_pow_apply]

private lemma mat_map_add {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (A B : Matrix (Fin 2) (Fin 2) R) : (A + B).map f = A.map f + B.map f := by ext i j; simp
private lemma mat_map_smul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (s : R)
    (A : Matrix (Fin 2) (Fin 2) R) : (s • A).map f = f s • A.map f := by ext i j; simp
private lemma mat_map_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (1 : Matrix (Fin 2) (Fin 2) R).map f = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Compatibility of `baseChangeFinSplit` with scalar extension `D → D ⊗_F L` on global
elements. -/
theorem baseChangeFinSplit_eval_base (D : QuatAlg F) {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (x : D.Carrier) :
    baseChangeFinSplit D hw φ_u
        (quatMap (algebraMap L (New.LocField w)) (quatMap (algebraMap F L) x)) =
      (φ_u (quatMap (algebraMap F (New.LocField u)) x)).map (New.locMap (algebraMap F L) hw) := by
  let f : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  have hdec := congrArg φ_u (quat_decomp (quatMap (algebraMap F (New.LocField u)) x))
  simp only [map_add, map_smul, map_one] at hdec
  rw [hdec, mat_map_add, mat_map_add, mat_map_add, mat_map_smul, mat_map_smul, mat_map_smul,
    mat_map_smul, mat_map_one]
  dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, New.locMap_algebraMap]

/-- Compatibility of `baseChangeFinSplit` with the local Galois action `σ_loc` at a `σ`-fixed
place `w`. -/
theorem baseChangeFinSplit_map_sigma (D : QuatAlg F) {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (x : (baseChangeQuat D L).atFinPlace w) :
    (baseChangeFinSplit D hw φ_u x).map (New.locMap σ.toRingHom hw_fix) =
      baseChangeFinSplit D hw φ_u
        ⟨New.locMap σ.toRingHom hw_fix x.re, New.locMap σ.toRingHom hw_fix x.imI,
         New.locMap σ.toRingHom hw_fix x.imJ, New.locMap σ.toRingHom hw_fix x.imK⟩ := by
  let f : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  have hcomp : σ_loc.comp f = f := locMap_sigma_comp_incl hw σ hw_fix
  have hm_fix (A : Matrix (Fin 2) (Fin 2) (New.LocField u)) : (A.map f).map σ_loc = A.map f := by
    ext i j; simp only [Matrix.map_apply, ← RingHom.comp_apply, hcomp]
  dsimp only [baseChangeFinSplit, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [mat_map_add, mat_map_add, mat_map_add, mat_map_smul, mat_map_smul, mat_map_smul,
    mat_map_smul, mat_map_one, hm_fix, hm_fix, hm_fix]

private lemma locMap_sigma_base {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (σ : L ≃ₐ[F] L) {w : New.FinPlace L} (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (a : F) :
    New.locMap σ.toRingHom hw_fix (algebraMap L (New.LocField w) (algebraMap F L a)) =
      algebraMap L (New.LocField w) (algebraMap F L a) := by
  rw [New.locMap_algebraMap]; exact congrArg (algebraMap L (New.LocField w)) (σ.commutes a)

private def quatLocSigma {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) {w : New.FinPlace L}
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    (baseChangeQuat D L).atFinPlace w →+* (baseChangeQuat D L).atFinPlace w :=
  let σ_loc := New.locMap σ.toRingHom hw_fix
  { toFun := fun x ↦ ⟨σ_loc x.re, σ_loc x.imI, σ_loc x.imJ, σ_loc x.imK⟩
    map_one' := QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
    map_mul' := fun _ _ ↦ by
      have ha : σ_loc (algebraMap L (New.LocField w) (baseChangeQuat D L).a) =
          algebraMap L (New.LocField w) (baseChangeQuat D L).a := locMap_sigma_base σ hw_fix D.a
      have hb : σ_loc (algebraMap L (New.LocField w) (baseChangeQuat D L).b) =
          algebraMap L (New.LocField w) (baseChangeQuat D L).b := locMap_sigma_base σ hw_fix D.b
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [ha, hb]
    map_zero' := QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
    map_add' := fun _ _ ↦ QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp) }

private def quatLocTwistedNorm {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) {w : New.FinPlace L}
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    ℕ → ((baseChangeQuat D L).atFinPlace w)ˣ → ((baseChangeQuat D L).atFinPlace w)ˣ
  | 0, _ => 1
  | n + 1, x => x * Units.map (quatLocSigma D σ hw_fix).toMonoidHom (quatLocTwistedNorm D σ hw_fix n x)

/-- Pulling back a local twisted norm relation `IsLocalNormAt` in `GL₂(L_w)` for a regular
`γ ∈ Dˣ` produces an element of `L_w[√d]` whose `p`-fold `σ_loc`-norm is `⟨γ.re, 1⟩`. -/
theorem exists_quadLoc_prod_eq_of_isLocalNormAt (D : QuatAlg F)
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : D.Carrierˣ) (hreg : quatImSq γ.val ≠ 0)
    (δ_w : GL (Fin 2) (New.LocField w))
    (hloc : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
      (Units.map φ_u.toMonoidHom (D.evalAt u (D.diagEmb γ)))) :
    ∃ z_w : QuadraticAlgebra (New.LocField w)
        (algebraMap L (New.LocField w) (algebraMap F L (quatImSq γ.val))) 0,
      ∏ i ∈ Finset.range p, (quadGalLoc (quatImSq γ.val) σ hw_fix ^ i) z_w =
        ⟨algebraMap L (New.LocField w) (algebraMap F L γ.val.re), 1⟩ := by
  let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  let ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  let ψ := baseChangeFinSplit D hw φ_u
  have hσ_pow : σ_loc ^ p = 1 := locMap_pow_eq_one σ hσ_ord hw_fix
  have hσ_iter_p (z : New.LocField w) : (σ_loc^[p]) z = z := by
    have hiter (k : ℕ) : (σ_loc^[k]) z = (σ_loc ^ k) z := by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    rw [hiter p, hσ_pow]; rfl
  have hGL_iter_p (g : GL (Fin 2) (New.LocField w)) : ((Matrix.GeneralLinearGroup.map σ_loc)^[p]) g = g := by
    have hiter (k : ℕ) (x : GL (Fin 2) (New.LocField w)) (i j : Fin 2) :
        (((Matrix.GeneralLinearGroup.map σ_loc)^[k]) x).val i j = (σ_loc^[k]) (x.val i j) := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; change σ_loc _ = _; rw [ih x]
    exact Units.ext (Matrix.ext fun i j ↦ (hiter p g i j).trans (hσ_iter_p _))
  obtain ⟨h, hh⟩ := hloc
  let δ'_w := h⁻¹ * δ_w * Matrix.GeneralLinearGroup.map σ_loc h
  have hδ'_norm : locTwistedNorm σ_loc p δ'_w =
      Matrix.GeneralLinearGroup.map ι (Units.map φ_u.toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
    have hc := twistedNorm_conj (Matrix.GeneralLinearGroup.map σ_loc) (locTwistedNorm σ_loc)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) p h δ_w
    dsimp only [δ'_w]; rw [hc, hGL_iter_p, hh]
  let σ_quat := quatLocSigma D σ hw_fix
  let σ_quat_u := Units.map σ_quat.toMonoidHom
  have hψ_σ (x : ((baseChangeQuat D L).atFinPlace w)ˣ) : Units.map ψ.toMonoidHom (σ_quat_u x) =
      Matrix.GeneralLinearGroup.map σ_loc (Units.map ψ.toMonoidHom x) :=
    Units.ext (baseChangeFinSplit_map_sigma D hw φ_u σ hw_fix x.val).symm
  have hψ_N (n : ℕ) (x : ((baseChangeQuat D L).atFinPlace w)ˣ) :
      Units.map ψ.toMonoidHom (quatLocTwistedNorm D σ hw_fix n x) =
        locTwistedNorm σ_loc n (Units.map ψ.toMonoidHom x) := by
    induction n with
    | zero => simp [quatLocTwistedNorm, locTwistedNorm]
    | succ n ih =>
      change Units.map ψ.toMonoidHom (x * σ_quat_u (quatLocTwistedNorm D σ hw_fix n x)) = _
      rw [map_mul, hψ_σ, ih]; rfl
  let γ_w : (baseChangeQuat D L).atFinPlace w :=
    quatMap (algebraMap L (New.LocField w)) (quatMap (algebraMap F L) γ.val)
  let γ_w_u : ((baseChangeQuat D L).atFinPlace w)ˣ :=
    Units.map (quatMap (algebraMap L (New.LocField w))).toMonoidHom
      (Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
  have hψ_γ : Units.map ψ.toMonoidHom γ_w_u =
      Matrix.GeneralLinearGroup.map ι (Units.map φ_u.toMonoidHom (D.evalAt u (D.diagEmb γ))) :=
    Units.ext (by
      have heval : (D.evalAt u (D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      change ψ γ_w = (φ_u (D.evalAt u (D.diagEmb γ)).val).map ι; rw [heval]
      exact baseChangeFinSplit_eval_base D hw φ_u γ.val)
  let δ'_q : ((baseChangeQuat D L).atFinPlace w)ˣ := Units.map ψ.symm.toMonoidHom δ'_w
  have hN_eq : quatLocTwistedNorm D σ hw_fix p δ'_q = γ_w_u := Units.ext (ψ.injective (congrArg Units.val
    (show Units.map ψ.toMonoidHom (quatLocTwistedNorm D σ hw_fix p δ'_q) = Units.map ψ.toMonoidHom γ_w_u by
      have hψ_δ' : Units.map ψ.toMonoidHom δ'_q = δ'_w := Units.ext (ψ.apply_symm_apply δ'_w.val)
      rw [hψ_N, hψ_δ', hδ'_norm, hψ_γ])))
  have hσ_γ_u : σ_quat_u γ_w_u = γ_w_u := Units.ext (QuaternionAlgebra.ext
    (locMap_sigma_base σ hw_fix _) (locMap_sigma_base σ hw_fix _)
    (locMap_sigma_base σ hw_fix _) (locMap_sigma_base σ hw_fix _))
  have hσ_quat_iter_p : (σ_quat_u^[p]) δ'_q = δ'_q := by
    have hiter (k : ℕ) (x : ((baseChangeQuat D L).atFinPlace w)ˣ) : ((σ_quat_u^[k]) x).val =
        ⟨(σ_loc^[k]) x.val.re, (σ_loc^[k]) x.val.imI, (σ_loc^[k]) x.val.imJ, (σ_loc^[k]) x.val.imK⟩ := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; change σ_quat _ = _; rw [ih x]; simp only [Function.iterate_succ_apply']; rfl
    exact Units.ext (by rw [hiter, hσ_iter_p, hσ_iter_p, hσ_iter_p, hσ_iter_p])
  have htwist := twistedNorm_map σ_quat_u (quatLocTwistedNorm D σ hw_fix) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p δ'_q
  rw [hN_eq, hσ_γ_u, hσ_quat_iter_p] at htwist
  have hcomm : δ'_q.val * γ_w = γ_w * δ'_q.val := by
    change δ'_q.val * γ_w_u.val = γ_w_u.val * δ'_q.val
    simpa [mul_assoc] using congrArg (fun x : ((baseChangeQuat D L).atFinPlace w)ˣ ↦ δ'_q.val * x.val) htwist
  have h2 : (2 : New.LocField w) ≠ 0 := by rw [← map_ofNat (algebraMap L (New.LocField w)) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hγ_imSq : quatImSq γ_w = algebraMap L (New.LocField w) (algebraMap F L (quatImSq γ.val)) := by
    change quatImSq (⟨algebraMap L _ (algebraMap F L γ.val.re),
      algebraMap L _ (algebraMap F L γ.val.imI), algebraMap L _ (algebraMap F L γ.val.imJ),
      algebraMap L _ (algebraMap F L γ.val.imK)⟩ : (baseChangeQuat D L).atFinPlace w) = _
    dsimp only [quatImSq, baseChangeQuat]; simp only [map_sub, map_add, map_mul, map_pow]
  have hγ_ne : quatImSq γ_w ≠ 0 := by rw [hγ_imSq]; exact (map_ne_zero _).mpr ((map_ne_zero _).mpr hreg)
  obtain ⟨β, hI, hJ, hK⟩ := exists_im_eq_mul_of_commute h2 ((map_ne_zero _).mpr (baseChangeQuat D L).ha)
    ((map_ne_zero _).mpr (baseChangeQuat D L).hb) γ_w δ'_q.val hγ_ne hcomm
  let d_w := algebraMap L (New.LocField w) (algebraMap F L (quatImSq γ.val))
  let torusEmb_loc : QuadraticAlgebra (New.LocField w) d_w 0 →+* (baseChangeQuat D L).atFinPlace w :=
    { toFun := fun z ↦ ⟨z.re, z.im * γ_w.imI, z.im * γ_w.imJ, z.im * γ_w.imK⟩
      map_one' := QuaternionAlgebra.ext (by simp [QuadraticAlgebra.re_one])
        (by simp [QuadraticAlgebra.im_one]) (by simp [QuadraticAlgebra.im_one]) (by simp [QuadraticAlgebra.im_one])
      map_mul' := fun _ _ ↦ by
        have hdw : d_w = algebraMap L (New.LocField w) (baseChangeQuat D L).a * γ_w.imI ^ 2 +
            algebraMap L (New.LocField w) (baseChangeQuat D L).b * γ_w.imJ ^ 2 -
            algebraMap L (New.LocField w) (baseChangeQuat D L).a * algebraMap L (New.LocField w) (baseChangeQuat D L).b * γ_w.imK ^ 2 := by
          change algebraMap L (New.LocField w) (algebraMap F L (quatImSq γ.val)) = _; rw [← hγ_imSq]; rfl
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [hdw] <;> ring
      map_zero' := QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
      map_add' := fun _ _ ↦ QuaternionAlgebra.ext (by simp) (by simp [add_mul]) (by simp [add_mul]) (by simp [add_mul]) }
  have htorus_inj : Function.Injective torusEmb_loc := fun a b hab ↦ by
    by_cases him : a.im = b.im
    · exact QuadraticAlgebra.ext (congrArg QuaternionAlgebra.re hab) him
    · exfalso; apply hγ_ne
      have h0I : γ_w.imI = 0 := mul_left_injective₀ (sub_ne_zero.mpr him) (by have h := congrArg QuaternionAlgebra.imI hab; dsimp [torusEmb_loc] at h; linear_combination h)
      have h0J : γ_w.imJ = 0 := mul_left_injective₀ (sub_ne_zero.mpr him) (by have h := congrArg QuaternionAlgebra.imJ hab; dsimp [torusEmb_loc] at h; linear_combination h)
      have h0K : γ_w.imK = 0 := mul_left_injective₀ (sub_ne_zero.mpr him) (by have h := congrArg QuaternionAlgebra.imK hab; dsimp [torusEmb_loc] at h; linear_combination h)
      simp [quatImSq, h0I, h0J, h0K]
  let gal := quadGalLoc (quatImSq γ.val) σ hw_fix
  have htorus_gal (z : QuadraticAlgebra (New.LocField w) d_w 0) : torusEmb_loc (gal z) = σ_quat (torusEmb_loc z) :=
    QuaternionAlgebra.ext rfl
      (by change _ = σ_loc (z.im * γ_w.imI); rw [map_mul]; exact congrArg (σ_loc z.im * ·) (locMap_sigma_base σ hw_fix _).symm)
      (by change _ = σ_loc (z.im * γ_w.imJ); rw [map_mul]; exact congrArg (σ_loc z.im * ·) (locMap_sigma_base σ hw_fix _).symm)
      (by change _ = σ_loc (z.im * γ_w.imK); rw [map_mul]; exact congrArg (σ_loc z.im * ·) (locMap_sigma_base σ hw_fix _).symm)
  have hN_torus (n : ℕ) : torusEmb_loc (∏ i ∈ Finset.range n, (gal ^ i) ⟨δ'_q.val.re, β⟩) = (quatLocTwistedNorm D σ hw_fix n δ'_q).val := by
    induction n with
    | zero => simp [quatLocTwistedNorm]
    | succ n ih =>
      have hps : ∏ i ∈ Finset.range (n + 1), (gal ^ i) ⟨δ'_q.val.re, β⟩ =
          ⟨δ'_q.val.re, β⟩ * gal (∏ i ∈ Finset.range n, (gal ^ i) ⟨δ'_q.val.re, β⟩) := by
        rw [Finset.prod_range_succ', pow_zero, mul_comm, map_prod]; congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pow_succ']; rfl
      have hz : torusEmb_loc ⟨δ'_q.val.re, β⟩ = δ'_q.val := QuaternionAlgebra.ext rfl hI.symm hJ.symm hK.symm
      rw [hps, map_mul, htorus_gal, ih, hz]; rfl
  refine ⟨⟨δ'_q.val.re, β⟩, htorus_inj ?_⟩
  rw [hN_torus, hN_eq]; exact QuaternionAlgebra.ext rfl (one_mul _).symm (one_mul _).symm (one_mul _).symm

end LocalNormHelpers

end Lib.HilbertGalois.BaseChange
