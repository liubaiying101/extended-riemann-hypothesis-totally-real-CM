module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Galois / norm facts at a place fixed by a cyclic prime-degree automorphism

Public versions of facts proved inline in `LocalWildGalois` (`σ_loc ^ p = 1`, `ι ∘ N = ∏ σ_loc^i`)
and consequences needed by the wild orbital matching: `σ_loc` preserves the valuation, the local
norm is `σ_loc`-invariant and (for residue degree one) valuation preserving, and `L_w` contains a
`σ_loc`-fixed element of valuation `< 1`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildNormHelpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : New.FinPlace F} {w_v : New.FinPlace L}

omit [NumberField L] in
private lemma isGalois_of_orderOf_eq_finrank {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    IsGalois F L := by
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  let H : Subgroup (L ≃ₐ[F] L) := Subgroup.zpowers σ
  have hcard : Nat.card H = p := by rw [Nat.card_zpowers, hσ_ord]
  have hfin_H : Module.finrank (IntermediateField.fixedField H) L = p := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard]
  have hmul := Module.finrank_mul_finrank F (IntermediateField.fixedField H) L
  rw [hdeg, hfin_H] at hmul
  have hfin_bot : Module.finrank F (IntermediateField.fixedField H) = 1 :=
    mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm)
  have hbot : IntermediateField.fixedField H = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp hfin_bot
  have hgalH : IsGalois (IntermediateField.fixedField H) L := IsGalois.of_fixed_field L H
  refine { to_isSeparable := inferInstance, to_normal := ⟨fun x ↦ ?_⟩ }
  have hsplit := @Normal.splits (IntermediateField.fixedField H) L _ _ _ hgalH.to_normal x
  let e : F ≃+* ↥(IntermediateField.fixedField H) :=
    ((IntermediateField.botEquiv F L).symm.trans (IntermediateField.equivOfEq hbot.symm)).toRingEquiv
  have he_alg : ∀ a : F, e a = algebraMap F (IntermediateField.fixedField H) a := fun a ↦ by
    change ((IntermediateField.equivOfEq hbot.symm) ((IntermediateField.botEquiv F L).symm a)) = _
    ext; simp
  have hmap_eq : (minpoly F x).map (algebraMap F (IntermediateField.fixedField H)) =
      (minpoly F x).map e.toRingHom :=
    congrArg (fun φ : F →+* ↥(IntermediateField.fixedField H) ↦ (minpoly F x).map φ)
      (RingHom.ext fun a ↦ (he_alg a).symm)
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

omit [NumberField F] [NumberField L] in
private lemma comap_sigma_pow (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (i : ℕ) :
    New.FinPlace.comap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) w_v = w_v := by
  induction i with
  | zero =>
    ext x
    change RingOfIntegers.mapRingHom (RingHom.id L) x ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal
    rw [show RingOfIntegers.mapRingHom (RingHom.id L) x = x from RingOfIntegers.ext rfl]
  | succ i ih =>
    ext x
    rw [New.FinPlace.mem_comap]
    have hmul : ((σ ^ (i + 1) : L ≃ₐ[F] L) : L →+* L) =
        ((σ ^ i : L ≃ₐ[F] L) : L →+* L).comp σ.toRingHom := by
      ext y; simp [pow_succ]
    rw [hmul]
    change RingOfIntegers.mapRingHom ((σ ^ i : L ≃ₐ[F] L) : L →+* L)
      (RingOfIntegers.mapRingHom σ.toRingHom x) ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal
    rw [← New.FinPlace.mem_comap, ih, ← New.FinPlace.mem_comap, hw_fix]

omit [NumberField F] in
private lemma locMap_sigma_pow_apply (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (i : ℕ) (z : New.LocField w_v) :
    New.locMap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) (comap_sigma_pow σ hw_fix i) z =
      (New.locMap σ.toRingHom hw_fix ^ i) z := by
  have hcont : ∀ n : ℕ, Continuous (New.locMap σ.toRingHom hw_fix ^ n) := fun n ↦ by
    induction n with
    | zero => simpa using continuous_id
    | succ n ih => rw [pow_succ']; exact (New.continuous_locMap _ hw_fix).comp ih
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w_v).eq
    (fun x ↦ ?_) (New.continuous_locMap _ (comap_sigma_pow σ hw_fix i)) (hcont i) z
  rw [New.locMap_algebraMap]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ']
    change algebraMap L (New.LocField w_v) (σ ((σ ^ i) x)) =
      New.locMap σ.toRingHom hw_fix
        ((New.locMap σ.toRingHom hw_fix ^ i) (algebraMap L (New.LocField w_v) x))
    rw [← ih, New.locMap_algebraMap]
    rfl

private lemma locMap_sigma_comp_incl (hw : w_v.below F = v) (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) :
    (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw) =
      New.locMap (algebraMap F L) hw :=
  RingHom.ext fun z ↦
    (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F v).eq
      (fun x ↦ by simp [σ.commutes])
      ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw))
      (New.continuous_locMap _ hw) z

/-- The local automorphism `σ_loc` induced by `σ` at a fixed place preserves the valuation. -/
theorem valued_locMap_sigma (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (z : New.LocField w_v) :
    Valued.v (New.locMap σ.toRingHom hw_fix z) = Valued.v z := by
  have _ := ‹NumberField F›
  exact New.v_locMap_eq_of_surjective σ.toRingHom hw_fix σ.surjective z

/-- `σ_loc ^ p = 1` when `orderOf σ = p`. -/
theorem locMap_sigma_pow_eq_one {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) :
    New.locMap σ.toRingHom hw_fix ^ p = 1 := by
  have _ := ‹NumberField F›
  exact RingHom.ext fun z ↦ by
    rw [← locMap_sigma_pow_apply σ hw_fix p z]
    have hp1 : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w_v).eq
      (fun x ↦ ?_) (New.continuous_locMap _ (comap_sigma_pow σ hw_fix p)) continuous_id z
    rw [New.locMap_algebraMap, hp1]; rfl

/-- The local norm, mapped back to `L_w`, is the product of the `σ_loc`-conjugates. -/
theorem locMap_localNormAt_eq_prod (hw : w_v.below F = v) {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) (α : (New.LocField w_v)ˣ) :
    New.locMap (algebraMap F L) hw (localNormAt hw α).val =
      ∏ i ∈ Finset.range p, (New.locMap σ.toRingHom hw_fix ^ i) α.val := by
  have hgal : IsGalois F L := isGalois_of_orderOf_eq_finrank hp hdeg σ hσ_ord
  let σ_loc : New.LocField w_v →+* New.LocField w_v := New.locMap σ.toRingHom hw_fix
  have hcard_gal : Fintype.card Gal(L/F) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  let eFun : Fin p → Gal(L/F) := fun i ↦ σ ^ (i : ℕ)
  have he_inj : Function.Injective eFun := fun i j hij ↦
    Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
  let e : Fin p ≃ Gal(L/F) :=
    Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨he_inj, by rw [Fintype.card_fin, hcard_gal]⟩)
  have h_unfold : (localNormAt hw α : New.LocField v) =
      New.adeleNorm F L (New.locIdele w_v α).val v := by cases hw; rfl
  rw [h_unfold, ← New.adeleMap_apply (algebraMap F L) hw]
  change (New.finAdeleIncl F L (New.adeleNorm F L (New.locIdele w_v α).val)) w_v = _
  rw [New.finAdeleIncl_adeleNorm]
  have heval : (∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val) w_v =
      ∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val w_v :=
    map_prod (New.evalAt w_v)
      (fun τ : Gal(L/F) ↦ New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val) Finset.univ
  rw [heval, ← Fintype.prod_equiv e _ (fun τ ↦ New.adeleMap (τ : L →+* L)
    (New.locIdele w_v α).val w_v) (fun _ ↦ rfl)]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (σ_loc ^ i) α.val)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change New.adeleMap ((σ ^ (i : ℕ) : L ≃ₐ[F] L) : L →+* L)
    (New.locIdele w_v α).val w_v = (σ_loc ^ (i : ℕ)) α.val
  rw [New.adeleMap_apply _ (comap_sigma_pow σ hw_fix i), New.locIdele_apply_self,
    locMap_sigma_pow_apply]

/-- The local norm is invariant under `σ_loc`. -/
theorem localNormAt_sigma_eq (hw : w_v.below F = v) {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) {t t' : (New.LocField w_v)ˣ}
    (ht : t'.val = New.locMap σ.toRingHom hw_fix t.val) :
    localNormAt hw t' = localNormAt hw t := by
  apply Units.ext
  apply (New.locMap (algebraMap F L) hw).injective
  rw [locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix t',
    locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix t]
  have hpow_p := locMap_sigma_pow_eq_one (w_v := w_v) σ hσ_ord hw_fix
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hterm : ∀ i : ℕ, (New.locMap σ.toRingHom hw_fix ^ i) t'.val =
      (New.locMap σ.toRingHom hw_fix ^ (i + 1)) t.val := fun i ↦ by
    rw [ht, pow_succ]; rfl
  simp_rw [hterm]
  rw [Finset.prod_range_succ, Finset.prod_range_succ', hpow_p]
  rfl

/-- For residue degree one (`w_v.q = v.q`) the local norm preserves the valuation. -/
theorem valued_localNormAt_eq (hw : w_v.below F = v) (hw_q : w_v.q = v.q)
    (y : (New.LocField w_v)ˣ) :
    Valued.v (localNormAt hw y).val = Valued.v y.val := by
  have hvn := New.v_localNorm (by rw [pow_one, hw, hw_q] : (w_v.below F).q ^ 1 = w_v.q) y
  cases hw
  simpa [localNormAt] using hvn

/-- `L_w` contains a `σ_loc`-fixed unit of valuation `< 1` (the image of a uniformizer of `F_v`). -/
theorem exists_sigma_fixed_valued_lt_one (hw : w_v.below F = v) (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v) :
    ∃ ϖ₀ : (New.LocField w_v)ˣ, New.locMap σ.toRingHom hw_fix ϖ₀.val = ϖ₀.val ∧
      Valued.v ϖ₀.val < 1 := by
  refine ⟨Units.map (New.locMap (algebraMap F L) hw).toMonoidHom (New.uniformizer v), ?_, ?_⟩
  · change (New.locMap σ.toRingHom hw_fix).comp (New.locMap (algebraMap F L) hw)
      (New.uniformizer v).val = New.locMap (algebraMap F L) hw (New.uniformizer v).val
    rw [locMap_sigma_comp_incl hw σ hw_fix]
  · obtain ⟨e, he, hpow⟩ := New.exists_v_locMap_eq_pow (algebraMap F L) hw
    change Valued.v (New.locMap (algebraMap F L) hw (New.uniformizer v).val) < 1
    rw [hpow, New.v_uniformizer]
    refine pow_lt_one₀ zero_le ?_ he
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)

end WildNormHelpers

end Lib.HilbertGalois.BaseChange
