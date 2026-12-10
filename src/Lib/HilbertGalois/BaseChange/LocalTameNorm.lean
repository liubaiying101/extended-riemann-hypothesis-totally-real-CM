module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Local norm at a place fixed by a cyclic prime-degree Galois group

For `L / F` of prime degree `p` with `σ ∈ Aut_F(L)` of order `p` fixing a place `w` of `L` above
`u`:
1. `tame_locMap_localNormAt_eq_prod`: the local norm, mapped back to `L_w`, is the product of the
   `σ_loc`-conjugates;
2. `localNormAt_locMap_eq_pow`: the local norm of (the image of) `y ∈ F_uˣ` is `y ^ p`.

Also `val_localNormAt_eq`: the local norm preserves the valuation when `w.q = u.q`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section TameNorm

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- At a place `w` above `u` with equal residue cardinalities (`w.q = u.q`), the local norm
preserves the valuation. -/
theorem val_localNormAt_eq {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hw_q : w.q = u.q) (y : (New.LocField w)ˣ) :
    Valued.v (localNormAt hw y).val = Valued.v y.val := by
  have hvn := New.v_localNorm (by rw [pow_one, hw, hw_q] : (w.below F).q ^ 1 = w.q) y
  cases hw
  simpa [localNormAt] using hvn

private lemma isGalois_of_orderOf_eq_finrank {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {p : ℕ} (hp : p.Prime)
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

/-- **Local norm as a product of conjugates**: if `σ` has order `p = [L : F]` (`p` prime) and fixes
the place `w` above `u`, then `ι (N_{w/u} α) = ∏_{i < p} σ_loc^i α` in `L_w`, where
`ι = New.locMap (algebraMap F L) hw` and `σ_loc = New.locMap σ hw_fix`. -/
theorem tame_locMap_localNormAt_eq_prod {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (α : (New.LocField w)ˣ) :
    New.locMap (algebraMap F L) hw (localNormAt hw α).val =
      ∏ i ∈ Finset.range p, (New.locMap σ.toRingHom hw_fix ^ i) α.val := by
  have hgal : IsGalois F L := isGalois_of_orderOf_eq_finrank hp hdeg σ hσ_ord
  let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  have h_fix : ∀ i : ℕ, New.FinPlace.comap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) w = w := by
    intro i
    induction i with
    | zero =>
      ext x
      change RingOfIntegers.mapRingHom (RingHom.id L) x ∈ w.asIdeal ↔ x ∈ w.asIdeal
      rw [show RingOfIntegers.mapRingHom (RingHom.id L) x = x from RingOfIntegers.ext rfl]
    | succ i ih =>
      ext x
      rw [New.FinPlace.mem_comap]
      have hmul : ((σ ^ (i + 1) : L ≃ₐ[F] L) : L →+* L) =
          ((σ ^ i : L ≃ₐ[F] L) : L →+* L).comp σ.toRingHom := by
        ext y; simp [pow_succ]
      rw [hmul]
      change RingOfIntegers.mapRingHom ((σ ^ i : L ≃ₐ[F] L) : L →+* L)
        (RingOfIntegers.mapRingHom σ.toRingHom x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
      rw [← New.FinPlace.mem_comap, ih, ← New.FinPlace.mem_comap, hw_fix]
  have hσ_pow_cont : ∀ i : ℕ, Continuous (σ_loc ^ i) := fun i ↦ by
    induction i with
    | zero => simpa using continuous_id
    | succ i ih => rw [pow_succ']; exact (New.continuous_locMap _ hw_fix).comp ih
  have hσ_iter : ∀ (i : ℕ) (z : New.LocField w),
      New.locMap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) (h_fix i) z = (σ_loc ^ i) z := fun i z ↦ by
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).eq
      (fun x ↦ ?_) (New.continuous_locMap _ (h_fix i)) (hσ_pow_cont i) z
    rw [New.locMap_algebraMap]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ']
      change algebraMap L (New.LocField w) (σ ((σ ^ i) x)) =
        σ_loc ((σ_loc ^ i) (algebraMap L (New.LocField w) x))
      rw [← ih, New.locMap_algebraMap]
      rfl
  have hcard_gal : Fintype.card Gal(L/F) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  let eFun : Fin p → Gal(L/F) := fun i ↦ σ ^ (i : ℕ)
  have he_inj : Function.Injective eFun := fun i j hij ↦
    Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
  let e : Fin p ≃ Gal(L/F) :=
    Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨he_inj, by rw [Fintype.card_fin, hcard_gal]⟩)
  have h_unfold : (localNormAt hw α : New.LocField u) =
      New.adeleNorm F L (New.locIdele w α).val u := by cases hw; rfl
  rw [h_unfold, ← New.adeleMap_apply (algebraMap F L) hw]
  change (New.finAdeleIncl F L (New.adeleNorm F L (New.locIdele w α).val)) w = _
  rw [New.finAdeleIncl_adeleNorm]
  have heval : (∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w α).val) w =
      ∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w α).val w :=
    map_prod (New.evalAt w)
      (fun τ : Gal(L/F) ↦ New.adeleMap (τ : L →+* L) (New.locIdele w α).val) Finset.univ
  rw [heval, ← Fintype.prod_equiv e _ (fun τ ↦ New.adeleMap (τ : L →+* L)
    (New.locIdele w α).val w) (fun _ ↦ rfl)]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (σ_loc ^ i) α.val)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change New.adeleMap ((σ ^ (i : ℕ) : L ≃ₐ[F] L) : L →+* L)
    (New.locIdele w α).val w = (σ_loc ^ (i : ℕ)) α.val
  rw [New.adeleMap_apply _ (h_fix i), hσ_iter]
  simp [New.locIdele_apply_self]

/-- **Local norm of a base element**: under the hypotheses of `tame_locMap_localNormAt_eq_prod`, the
local norm of the image in `L_wˣ` of `y ∈ F_uˣ` is `y ^ p`. -/
theorem localNormAt_locMap_eq_pow {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (y : (New.LocField u)ˣ) :
    localNormAt hw (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom y) = y ^ p := by
  let ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
  have hσ_comp_ι : σ_loc.comp ι = ι := RingHom.ext fun z ↦
    (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).eq
      (fun x ↦ by simp [σ.commutes])
      ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw))
      (New.continuous_locMap _ hw) z
  have hσ_pow_ι : ∀ (i : ℕ) (z : New.LocField u), (σ_loc ^ i) (ι z) = ι z := by
    intro i z
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      change σ_loc ((σ_loc ^ i) (ι z)) = ι z
      rw [ih, ← RingHom.comp_apply, hσ_comp_ι]
  apply Units.ext
  apply ι.injective
  have hprod := tame_locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix
    (Units.map ι.toMonoidHom y)
  change ι (localNormAt hw (Units.map ι.toMonoidHom y)).val = ι (y ^ p).val
  rw [hprod]
  have hterm : ∀ i ∈ Finset.range p, (σ_loc ^ i) (Units.map ι.toMonoidHom y).val = ι y.val :=
    fun i _ ↦ hσ_pow_ι i y.val
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, Units.val_pow_eq_pow_val,
    map_pow]

end TameNorm

end Lib.HilbertGalois.BaseChange
