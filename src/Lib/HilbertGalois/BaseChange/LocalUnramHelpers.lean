module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Inert unramified local field and Galois helpers

Core properties of an inert unramified cyclic prime-degree local extension `L_w / F_u`
(`w.q = u.q ^ p`, `orderOf σ = p`, `Module.finrank F L = p`):
* `unram_locMap_sigma_pow`, `unram_locMap_sigma_comp_incl`, `unram_v_sigma`;
* `unram_localNormAt_eq_prod`, `unram_v_localNormAt`, `unram_v_incl` (`e = 1`);
* `unram_fixedField_eq_range`, `unram_sigma_linear_indep`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramHelpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma continuous_ringHom_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    (φ : R →+* R) (hφ : Continuous φ) (n : ℕ) : Continuous (⇑(φ ^ n)) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => rw [pow_succ']; exact hφ.comp ih

private lemma locMap_pow_algebraMap {F L : Type} [Field F] [Field L]
    [NumberField L] [Algebra F L] {w : New.FinPlace L} (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (k : ℕ) (a : L) :
    ((New.locMap σ.toRingHom hw_fix) ^ k) (algebraMap L (New.LocField w) a) =
      algebraMap L (New.LocField w) ((σ ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, New.locMap_algebraMap, pow_succ',
      AlgEquiv.mul_apply]
    rfl

private lemma locMap_sigma_pow_eq {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] {w : New.FinPlace L} (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (k : ℕ)
    (hfix_k : New.FinPlace.comap (σ ^ k).toRingHom w = w) :
    New.locMap (σ ^ k).toRingHom hfix_k = New.locMap σ.toRingHom hw_fix ^ k := by
  refine RingHom.ext ((HeightOneSpectrum.denseRange_algebraMap L w).eq (fun a ↦ ?_)
    (New.continuous_locMap _ _) (continuous_ringHom_pow _ (New.continuous_locMap _ _) k))
  rw [New.locMap_algebraMap, locMap_pow_algebraMap]
  rfl

private lemma fixedField_eq_bot_of_card_eq_finrank {K E : Type*} [Field K] [Field E] [Algebra K E]
    {p : ℕ} (hp : p.Prime) (hfin : Module.finrank K E = p)
    (H : Subgroup (E ≃ₐ[K] E)) (hcard : Nat.card H = p) :
    IntermediateField.fixedField H = ⊥ := by
  have : FiniteDimensional K E := .of_finrank_pos (hfin ▸ hp.pos)
  have hfin_H : Module.finrank (IntermediateField.fixedField H) E = p := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard]
  have hmul := Module.finrank_mul_finrank K (IntermediateField.fixedField H) E
  rw [hfin, hfin_H] at hmul
  exact IntermediateField.finrank_eq_one_iff.mp
    (mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm))

private lemma isGalois_of_orderOf_eq_finrank {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    IsGalois F L := by
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  let H : Subgroup (L ≃ₐ[F] L) := Subgroup.zpowers σ
  have hbot : IntermediateField.fixedField H = ⊥ :=
    fixedField_eq_bot_of_card_eq_finrank hp hdeg H (by rw [Nat.card_zpowers, hσ_ord])
  have hgalH : IsGalois (IntermediateField.fixedField H) L := IsGalois.of_fixed_field L H
  refine { to_isSeparable := inferInstance, to_normal := ⟨fun x ↦ ?_⟩ }
  have hsplit := @Normal.splits (IntermediateField.fixedField H) L _ _ _ hgalH.to_normal x
  let e : F ≃+* ↥(IntermediateField.fixedField H) :=
    ((IntermediateField.botEquiv F L).symm.trans (IntermediateField.equivOfEq hbot.symm)).toRingEquiv
  have he_alg : ∀ a : F, e a = algebraMap F (IntermediateField.fixedField H) a := fun a ↦ by
    change ((IntermediateField.equivOfEq hbot.symm) ((IntermediateField.botEquiv F L).symm a)) = _
    ext; simp
  have hmin_eq : minpoly (IntermediateField.fixedField H) x =
      (minpoly F x).map (algebraMap F (IntermediateField.fixedField H)) := by
    refine (minpoly.unique' (IntermediateField.fixedField H) x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _)
      (by simp [Polynomial.aeval_map_algebraMap]) ?_).symm
    intro q hq_deg
    by_cases hq_ne : q = 0
    · exact Or.inl hq_ne
    · refine Or.inr fun hq_eval ↦ ?_
      have hq'_ne : q.map e.symm.toRingHom ≠ 0 :=
        (Polynomial.map_ne_zero_iff e.symm.injective).mpr hq_ne
      have hcomp : (algebraMap F L).comp e.symm.toRingHom =
          algebraMap (IntermediateField.fixedField H) L :=
        RingHom.ext fun a ↦ by
          obtain ⟨b, rfl⟩ := e.surjective a
          rw [RingHom.comp_apply, show e.symm.toRingHom (e b) = b from e.symm_apply_apply b,
            he_alg]; rfl
      have hq'_eval : Polynomial.aeval x (q.map e.symm.toRingHom) = 0 := by
        change Polynomial.eval₂ (algebraMap F L) x (q.map e.symm.toRingHom) = 0
        rw [Polynomial.eval₂_map, hcomp]; exact hq_eval
      have hdeg_le := Polynomial.degree_le_of_dvd (minpoly.dvd F x hq'_eval) hq'_ne
      have hd1 : ((minpoly F x).map (algebraMap F (IntermediateField.fixedField H))).degree =
          (minpoly F x).degree :=
        Polynomial.degree_map_eq_of_injective (RingHom.injective _) _
      have hd2 : (q.map e.symm.toRingHom).degree = q.degree :=
        Polynomial.degree_map_eq_of_injective e.symm.injective _
      exact not_lt.mpr hdeg_le (hd1 ▸ hd2 ▸ hq_deg)
  rw [hmin_eq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hsplit; exact hsplit

private lemma locField_finrank_eq {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    letI : Algebra (New.LocField u) (New.LocField w) := (New.locMap (algebraMap F L) hw).toAlgebra
    Module.finrank (New.LocField u) (New.LocField w) = p := by
  subst hw
  have : IsGalois F L := isGalois_of_orderOf_eq_finrank hp hdeg σ hσ_ord
  have hpow := (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  change (w.below F).q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q at hpow
  rw [hw_inert] at hpow
  have hf : w.asIdeal.inertiaDeg (𝓞 F) = p :=
    Nat.pow_right_injective (New.FinPlace.one_lt_q (w.below F)) hpow
  have hmul := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
  rw [hdeg, hf, ← mul_assoc] at hmul
  have hge : {u : New.FinPlace L | u.below F = w.below F}.ncard *
      w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm)
  have he : w.asIdeal.ramificationIdx (𝓞 F) = 1 := (mul_eq_one.mp hge).2
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have h_map := HeightOneSpectrum.eq_adicCompletionExtension_of_continuous
    F L (w.below F) w (New.continuous_locMap (algebraMap F L) rfl)
    (fun z ↦ New.locMap_algebraMap _ _ z)
  open scoped AdicCompletionExtension in
  rw [← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] at h_map
  open scoped AdicCompletionExtension in
  rw [congrArg RingHom.toAlgebra h_map, toAlgebra_algebraMap,
    HeightOneSpectrum.finrank_adicCompletion, he, hf, one_mul]

/-- The local Galois automorphism `σ_loc = New.locMap σ.toRingHom hw_fix` has `p`-th power `1`. -/
theorem unram_locMap_sigma_pow {w : New.FinPlace L} {p : ℕ}
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    (New.locMap σ.toRingHom hw_fix) ^ p = 1 := by
  have _ := ‹NumberField F›
  refine RingHom.ext ((HeightOneSpectrum.denseRange_algebraMap L w).eq (fun a ↦ ?_)
    (continuous_ringHom_pow _ (New.continuous_locMap _ _) p) continuous_id)
  rw [locMap_pow_algebraMap, ← hσ_ord, pow_orderOf_eq_one]
  rfl

/-- The local Galois automorphism `σ_loc` fixes the image of `F_u →+* L_w`. -/
theorem unram_locMap_sigma_comp_incl {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw) =
      New.locMap (algebraMap F L) hw := by
  refine RingHom.ext ((HeightOneSpectrum.denseRange_algebraMap F u).eq (fun a ↦ ?_)
    ((New.continuous_locMap _ _).comp (New.continuous_locMap _ _))
    (New.continuous_locMap _ _))
  rw [RingHom.comp_apply, New.locMap_algebraMap, New.locMap_algebraMap]
  exact congrArg (algebraMap L (New.LocField w)) (σ.commutes a)

/-- The local Galois automorphism `σ_loc` preserves the valuation on `L_w`. -/
theorem unram_v_sigma {w : New.FinPlace L} (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (z : New.LocField w) :
    Valued.v (New.locMap σ.toRingHom hw_fix z) = Valued.v z := by
  have _ := ‹NumberField F›
  exact New.v_locMap_eq_of_surjective σ.toRingHom hw_fix σ.surjective z

/-- The local norm `localNormAt hw` coincides with the product of the `p` conjugates under
`σ_loc`. -/
theorem unram_localNormAt_eq_prod {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (α : (New.LocField w)ˣ) :
    New.locMap (algebraMap F L) hw (localNormAt hw α).val =
      ∏ i ∈ Finset.range p, ((New.locMap σ.toRingHom hw_fix) ^ i) α.val := by
  subst hw
  have : IsGalois F L := isGalois_of_orderOf_eq_finrank hp hdeg σ hσ_ord
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  have hcard : Fintype.card (L ≃ₐ[F] L) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have hinj : Function.Injective (fun i : Fin p ↦ σ ^ i.1) := by
    intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
  let e : Fin p ≃ (L ≃ₐ[F] L) := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)
  have hfix_pow : ∀ k : ℕ, New.FinPlace.comap (σ ^ k).toRingHom w = w := by
    intro k
    induction k with
    | zero => ext x; rfl
    | succ k ih =>
      rw [pow_succ']
      have hcomap : New.FinPlace.comap (σ * σ ^ k).toRingHom w =
          New.FinPlace.comap (σ ^ k).toRingHom (New.FinPlace.comap σ.toRingHom w) := by
        ext x; rfl
      rw [hcomap, hw_fix, ih]
  have h_unfold : (localNormAt rfl α).val =
      New.adeleNorm F L (New.locIdele w α : New.𝔸f L) (w.below F) := rfl
  rw [h_unfold, ← New.adeleMap_apply (algebraMap F L) rfl, New.finAdeleIncl_adeleNorm,
    ← New.evalAt_apply, map_prod (New.evalAt w),
    (Fintype.prod_equiv e (fun i : Fin p ↦
      New.evalAt w (New.adeleMap ((σ ^ (i : ℕ) : L ≃ₐ[F] L) : L →+* L)
        (New.locIdele w α : New.𝔸f L))) (fun τ : L ≃ₐ[F] L ↦
      New.evalAt w (New.adeleMap (τ : L →+* L) (New.locIdele w α : New.𝔸f L)))
      (fun _ ↦ rfl)).symm,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦
      New.evalAt w (New.adeleMap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) (New.locIdele w α : New.𝔸f L)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have happly := New.adeleMap_apply (σ ^ i).toRingHom (hfix_pow i) (New.locIdele w α : New.𝔸f L)
  change New.adeleMap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) (New.locIdele w α : New.𝔸f L) w = _ at happly
  rw [New.evalAt_apply, happly, locMap_sigma_pow_eq σ hw_fix i (hfix_pow i),
    New.locIdele_apply_self]

/-- For an inert place (`w.q = u.q ^ p`), `localNormAt hw` raises the valuation to the `p`-th
power. -/
theorem unram_v_localNormAt {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hw_inert : w.q = u.q ^ p) (y : (New.LocField w)ˣ) :
    Valued.v (localNormAt hw y).val = Valued.v y.val ^ p := by
  subst hw
  exact New.v_localNorm hw_inert.symm y

/-- Unramifiedness (`e = 1`): at an inert place (`w.q = u.q ^ p`), the inclusion `F_u →+* L_w`
preserves valuations, so a uniformizer of `u` stays a uniformizer of `w`. -/
theorem unram_v_incl {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x : New.LocField u) :
    Valued.v (New.locMap (algebraMap F L) hw x) = Valued.v x := by
  obtain ⟨e, he0, he⟩ := New.exists_v_locMap_eq_pow (algebraMap F L) hw
  let π := New.uniformizer u
  let α := Units.map (New.locMap (algebraMap F L) hw).toMonoidHom π
  have hprod := unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix α
  have hfix_elem : ∀ i : ℕ, ((New.locMap σ.toRingHom hw_fix) ^ i)
      (New.locMap (algebraMap F L) hw π.val) = New.locMap (algebraMap F L) hw π.val := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]
      exact RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) π.val
  have hprod' : New.locMap (algebraMap F L) hw (localNormAt hw α).val =
      New.locMap (algebraMap F L) hw (π.val ^ p) := by
    rw [hprod, map_pow]
    change ∏ i ∈ Finset.range p,
        ((New.locMap σ.toRingHom hw_fix) ^ i) (New.locMap (algebraMap F L) hw π.val) = _
    rw [Finset.prod_congr rfl (fun i _ ↦ hfix_elem i), Finset.prod_const, Finset.card_range]
  have hnorm_eq : (localNormAt hw α).val = π.val ^ p :=
    (New.locMap (algebraMap F L) hw).injective hprod'
  have hv_eq : (Valued.v (New.locMap (algebraMap F L) hw π.val)) ^ p = Valued.v π.val ^ p := by
    change Valued.v α.val ^ p = Valued.v π.val ^ p
    rw [← unram_v_localNormAt hw hw_inert α, hnorm_eq, map_pow]
  rw [he π.val, New.v_uniformizer, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at hv_eq
  have he1 : e = 1 := Nat.mul_right_cancel hp.pos <| by
    have hmul_p := Int.ofNat.inj (mul_right_cancel₀ (by norm_num : (-1 : ℤ) ≠ 0) hv_eq)
    simpa using hmul_p
  rw [he x, he1, pow_one]

/-- Fixed field of `σ_loc`: an element of `L_w` is fixed by `σ_loc` iff it lies in the image of
`F_u`. -/
theorem unram_fixedField_eq_range {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (z : New.LocField w) :
    New.locMap σ.toRingHom hw_fix z = z ↔
      ∃ x : New.LocField u, New.locMap (algebraMap F L) hw x = z := by
  constructor
  · intro hz
    let : Algebra (New.LocField u) (New.LocField w) :=
      (New.locMap (algebraMap F L) hw).toAlgebra
    let σ_loc := New.locMap σ.toRingHom hw_fix
    have hpow : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
    have hcomm : ∀ x : New.LocField u, σ_loc (algebraMap (New.LocField u) (New.LocField w) x) =
        algebraMap (New.LocField u) (New.LocField w) x := fun x ↦
      RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) x
    have hinv_r : ∀ y : New.LocField w, σ_loc ((σ_loc ^ (p - 1)) y) = y := fun y ↦ by
      change (σ_loc * σ_loc ^ (p - 1)) y = y
      rw [← pow_succ', Nat.sub_add_cancel hp.pos, hpow]; rfl
    have hinv_l : ∀ y : New.LocField w, (σ_loc ^ (p - 1)) (σ_loc y) = y := fun y ↦ by
      change (σ_loc ^ (p - 1) * σ_loc) y = y
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, hpow]; rfl
    let σ_alg : New.LocField w ≃ₐ[New.LocField u] New.LocField w :=
      { σ_loc with
        invFun := ⇑(σ_loc ^ (p - 1))
        left_inv := hinv_l
        right_inv := hinv_r
        commutes' := hcomm }
    have hσ_ne : σ_alg ≠ 1 := by
      intro h1
      have hσ_id : ∀ a : L, σ a = a := fun a ↦ by
        apply (algebraMap L (New.LocField w)).injective
        change (algebraMap L (New.LocField w)) (σ.toRingHom a) = _
        rw [← New.locMap_algebraMap σ.toRingHom hw_fix a]
        exact congrArg (fun φ : New.LocField w ≃ₐ[New.LocField u] New.LocField w ↦
          φ (algebraMap L (New.LocField w) a)) h1
      have hσ1 : σ = 1 := AlgEquiv.ext hσ_id
      rw [hσ1, orderOf_one] at hσ_ord
      exact hp.ne_one hσ_ord.symm
    have hσ_alg_pow : σ_alg ^ p = 1 := AlgEquiv.ext fun y ↦ by
      have hp_eq : ∀ k : ℕ, (σ_alg ^ k) y = (σ_loc ^ k) y := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', RingHom.coe_mul, Function.comp_apply]
          rfl
      rw [hp_eq p, hpow]; rfl
    have hord_alg : orderOf σ_alg = p := by
      have hdvd := orderOf_dvd_of_pow_eq_one hσ_alg_pow
      exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (fun h ↦ hσ_ne (orderOf_eq_one_iff.mp h))
    let H : Subgroup (New.LocField w ≃ₐ[New.LocField u] New.LocField w) :=
      Subgroup.zpowers σ_alg
    have hbot : IntermediateField.fixedField H = ⊥ :=
      fixedField_eq_bot_of_card_eq_finrank hp (locField_finrank_eq hw hp hdeg hw_inert σ hσ_ord)
        H (by rw [Nat.card_zpowers, hord_alg])
    have hz_mem : z ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro τ hτ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
      have hz_alg : σ_alg z = z := hz
      have hz_inv : σ_alg⁻¹ z = z := by conv_lhs => rw [← hz_alg]; exact σ_alg.symm_apply_apply z
      clear hτ
      induction k with
      | zero => rfl
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hz_alg, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hz_inv, ih]
    rw [hbot, IntermediateField.mem_bot] at hz_mem
    exact hz_mem
  · rintro ⟨x, rfl⟩
    exact RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) x

/-- Dedekind linear independence of the `p` distinct powers `1, σ_loc, …, σ_loc^(p-1)` over
`L_w`. -/
theorem unram_sigma_linear_indep {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (c : Fin p → New.LocField w)
    (hc : ∀ x : New.LocField w,
      ∑ i : Fin p, c i * ((New.locMap σ.toRingHom hw_fix) ^ i.1) x = 0) :
    ∀ i : Fin p, c i = 0 := by
  have _ := hw; have _ := hp; have _ := hdeg; have _ := hw_inert
  let φ : Fin p → (New.LocField w →* New.LocField w) :=
    fun i ↦ (New.locMap σ.toRingHom hw_fix ^ i.1).toMonoidHom
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hσ_eq : σ ^ i.1 = σ ^ j.1 := AlgEquiv.ext fun a ↦ by
      apply (algebraMap L (New.LocField w)).injective
      rw [← locMap_pow_algebraMap σ hw_fix i.1 a, ← locMap_pow_algebraMap σ hw_fix j.1 a]
      exact DFunLike.congr_fun hij (algebraMap L (New.LocField w) a)
    exact Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hσ_eq)
  have hli := (linearIndependent_monoidHom (New.LocField w) (New.LocField w)).comp φ hφ_inj
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin p)),
      c i • (φ i : New.LocField w → New.LocField w) = 0 := by
    refine funext fun x ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hc x
  exact fun i ↦ linearIndependent_iff'.mp hli Finset.univ c hsum i (Finset.mem_univ i)

end UnramHelpers

end Lib.HilbertGalois.BaseChange
