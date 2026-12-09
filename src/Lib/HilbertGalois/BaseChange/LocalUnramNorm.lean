module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Integral trace, Hilbert 90, and unit norm surjectivity for inert unramified `L_w / F_u`

Provides:
* `unram_exists_unit_sigma_sub_eq_one`, `unram_exists_trace_one`;
* `unram_additive_hilbert90_int`, `unram_hilbert90_units`;
* `unram_localNormAt_surj_principal`, `unram_localNormAt_surj_units`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramNorm

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

section Helpers

open scoped AdicCompletionExtension ValuativeRel

private lemma mem_integer_iff_v_le_one {w : New.FinPlace L} (x : New.LocField w) : x ∈ 𝒪[New.LocField w] ↔ Valued.v x ≤ 1 := by
  rw [HeightOneSpectrum.integer_eq_adicCompletionIntegers w, ValuationSubring.mem_toSubring, New.mem_LocInt]

private lemma v_eq_one_of_notMem_maxIdeal {w : New.FinPlace L} (x : 𝒪[New.LocField w])
    (hx : x ∉ IsLocalRing.maximalIdeal 𝒪[New.LocField w]) : Valued.v (x : New.LocField w) = 1 := by
  have hnot : ¬ Valued.v (x : New.LocField w) ≤ WithZero.exp (-1) := fun h ↦
    hx (by simpa using (HeightOneSpectrum.mem_maximalIdeal_integer_pow_iff w (n := 1)).mpr (by simpa using h))
  refine ((mem_integer_iff_v_le_one _).mp x.prop).eq_or_lt.resolve_right fun hlt ↦ hnot ?_
  have hv0 : Valued.v (x : New.LocField w) ≠ 0 := fun hz ↦ by simp [hz] at hnot
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv0
  rw [← hm, ← WithZero.exp_zero, WithZero.exp, ← ofAdd_toAdd m, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt] at hlt
  rw [← hm, WithZero.exp, ← ofAdd_toAdd m, WithZero.coe_le_coe, Multiplicative.ofAdd_le]; omega

private lemma locMap_eq_algebraMap {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    [w.asIdeal.LiesOver u.asIdeal] : New.locMap (algebraMap F L) hw = algebraMap (New.LocField u) (New.LocField w) := by
  simpa [← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] using
    HeightOneSpectrum.eq_adicCompletionExtension_of_continuous F L u w
      (New.continuous_locMap (algebraMap F L) hw) (fun z ↦ New.locMap_algebraMap _ _ z)

private lemma unram_isUnramified {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L)
    (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    [w.asIdeal.LiesOver u.asIdeal] [Finite (𝓞 F ⧸ u.asIdeal)] [Finite (𝓞 L ⧸ w.asIdeal)] :
    TauCeti.IsUnramified (New.LocField u) (New.LocField w) := by
  rw [TauCeti.isUnramified_iff_normalizedValuation_algebraMap]; intro x; apply WithZero.coe_injective
  rw [← TauCeti.normalizedValuationWithZero_coe, ← TauCeti.normalizedValuationWithZero_coe,
    HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
    Units.coe_map, MonoidHom.coe_ofClass, ← locMap_eq_algebraMap hw, unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]

private def sigmaInt {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    𝒪[New.LocField w] →+* 𝒪[New.LocField w] where
  toFun x := ⟨New.locMap σ.toRingHom hw_fix x.val, (mem_integer_iff_v_le_one _).mpr (by rw [unram_v_sigma]; exact (mem_integer_iff_v_le_one _).mp x.prop)⟩
  map_one' := Subtype.ext (map_one _); map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext ((New.locMap σ.toRingHom hw_fix).map_mul x.val y.val)
  map_add' x y := Subtype.ext ((New.locMap σ.toRingHom hw_fix).map_add x.val y.val)

private lemma sigmaInt_isLocalHom {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    IsLocalHom (sigmaInt σ hw_fix) where
  map_nonunit x hx := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢; intro hm; apply hx
    rw [← pow_one (IsLocalRing.maximalIdeal _), HeightOneSpectrum.mem_maximalIdeal_integer_pow_iff w] at hm ⊢
    change Valued.v (New.locMap σ.toRingHom hw_fix x.val) ≤ WithZero.exp (-(1 : ℤ)); rwa [unram_v_sigma]

private def sigmaRes {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    𝓀[New.LocField w] →+* 𝓀[New.LocField w] :=
  letI := sigmaInt_isLocalHom σ hw_fix; IsLocalRing.ResidueField.map (sigmaInt σ hw_fix)

private lemma sigmaRes_apply {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x : 𝒪[New.LocField w]) :
    sigmaRes σ hw_fix (IsLocalRing.residue _ x) = IsLocalRing.residue _ (sigmaInt σ hw_fix x) :=
  letI := sigmaInt_isLocalHom σ hw_fix; IsLocalRing.ResidueField.map_residue _ x

private lemma sigmaInt_pow_val {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (n : ℕ) (x : 𝒪[New.LocField w]) :
    (((sigmaInt σ hw_fix) ^ n) x).val = (New.locMap σ.toRingHom hw_fix)^[n] x.val := by
  induction n with | zero => rfl | succ n ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, Function.iterate_succ_apply']; exact congrArg _ ih

private lemma sigmaRes_pow_residue {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (n : ℕ) (x : 𝒪[New.LocField w]) :
    ((sigmaRes σ hw_fix) ^ n) (IsLocalRing.residue _ x) = IsLocalRing.residue _ (((sigmaInt σ hw_fix) ^ n) x) := by
  induction n with | zero => rfl | succ n ih => simp only [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, sigmaRes_apply]

private lemma sigmaInt_comp_algebraMap {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) [w.asIdeal.LiesOver u.asIdeal] (x : 𝒪[New.LocField u]) :
    sigmaInt σ hw_fix (algebraMap 𝒪[New.LocField u] 𝒪[New.LocField w] x) = algebraMap 𝒪[New.LocField u] 𝒪[New.LocField w] x := by
  apply Subtype.ext; change New.locMap σ.toRingHom hw_fix (algebraMap (New.LocField u) (New.LocField w) x.val) = algebraMap (New.LocField u) (New.LocField w) x.val
  rw [← locMap_eq_algebraMap hw]; exact RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) x.val

private lemma sum_range_shift_eq {α : Type*} [AddCommGroup α] {p : ℕ} (f : ℕ → α) (hp : f p = f 0) :
    ∑ i ∈ Finset.range p, f (i + 1) = ∑ i ∈ Finset.range p, f i := by
  have h0 := Finset.sum_range_succ f p; rw [hp] at h0; exact add_right_cancel ((Finset.sum_range_succ' f p).symm.trans h0)

private lemma v_locMap_iterate {w : New.FinPlace L} (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (n : ℕ) (z : New.LocField w) :
    Valued.v ((New.locMap σ.toRingHom hw_fix)^[n] z) = Valued.v z := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', unram_v_sigma, ih]

private lemma unram_localNormAt_surj_filtration {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {d : ℕ}
    {a : (New.LocField u)ˣ} (ha : a ∈ TauCeti.unitFiltration (New.LocField u) d) :
    ∃ y : (New.LocField w)ˣ, y ∈ TauCeti.unitFiltration (New.LocField w) d ∧ localNormAt hw y = a := by
  rcases hw with rfl
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have : Finite (𝓞 F ⧸ (w.below F).asIdeal) := Ring.HasFiniteQuotients.finiteQuotient (w.below F).ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : TauCeti.IsUnramified (New.LocField (w.below F)) (New.LocField w) := unram_isUnramified rfl hp hdeg hw_inert σ hσ_ord hw_fix
  rw [← TauCeti.map_normUnits_unitFiltration (New.LocField (w.below F)) (New.LocField w) d] at ha
  obtain ⟨y, hy_mem, hy_eq⟩ := ha; refine ⟨y, hy_mem, ?_⟩; rw [← hy_eq]
  change New.localNorm F w y = TauCeti.Algebra.normUnits (New.LocField (w.below F)) y
  rw [(New.IsPlaceOver.finite_and_localNorm_eq_norm F w).2 y]; apply Units.ext; rw [Units.coe_map, TauCeti.Algebra.coe_normUnits]
  exact congrArg (fun inst ↦ @Algebra.norm (New.LocField (w.below F)) (New.LocField w) _ _ inst y.val)
    (by rw [locMap_eq_algebraMap (F := F) (L := L) (w := w) rfl, toAlgebra_algebraMap])

end Helpers

/-- There exists an integral element `ω ∈ 𝓞_w` whose image under `σ_loc - 1` is a unit (coming
from the nontriviality of `σ_loc` on the residue field extension `𝔽_{u.q^p} / 𝔽_{u.q}`). -/
theorem unram_exists_unit_sigma_sub_eq_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    ∃ ω : New.LocField w, Valued.v ω ≤ 1 ∧ Valued.v (New.locMap σ.toRingHom hw_fix ω - ω) = 1 := by
  open scoped AdicCompletionExtension ValuativeRel in
  rcases hw with rfl
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have : Finite (𝓞 F ⧸ (w.below F).asIdeal) := Ring.HasFiniteQuotients.finiteQuotient (w.below F).ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : TauCeti.IsUnramified (New.LocField (w.below F)) (New.LocField w) := unram_isUnramified rfl hp hdeg hw_inert σ hσ_ord hw_fix
  have h_res_nontriv : ∃ y : 𝓀[New.LocField w], sigmaRes σ hw_fix y ≠ y := by
    by_contra h_triv; push Not at h_triv
    let _f1 : Fintype 𝓀[New.LocField (w.below F)] := Fintype.ofFinite _
    let _f2 : Fintype 𝓀[New.LocField w] := Fintype.ofFinite _
    have h_finrank : Module.finrank 𝓀[New.LocField (w.below F)] 𝓀[New.LocField w] = p := by
      have hc := Module.card_eq_pow_finrank (K := 𝓀[New.LocField (w.below F)]) (V := 𝓀[New.LocField w])
      dsimp only [New.FinPlace.q] at hw_inert
      rw [Fintype.card_eq_nat_card, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
        Fintype.card_eq_nat_card, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hw_inert] at hc
      exact (StrictMono.injective fun _ _ h ↦ Nat.pow_lt_pow_right (New.FinPlace.one_lt_q (w.below F)) h) hc.symm
    obtain ⟨αbar, hαbar⟩ := Field.exists_primitive_element 𝓀[New.LocField (w.below F)] 𝓀[New.LocField w]
    let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral αbar) hαbar
    let Q := minpoly 𝓀[New.LocField (w.below F)] αbar
    have hQ_deg : Q.natDegree = p := by rw [← PowerBasis.ofAdjoinSimpleEqTop_dim (Algebra.IsIntegral.isIntegral αbar) hαbar, ← pb.finrank, h_finrank]
    choose c hc using fun i : Fin p ↦ IsLocalRing.residue_surjective (Q.coeff i.1) (R := 𝒪[New.LocField (w.below F)])
    let Q_tilde : Polynomial 𝒪[New.LocField (w.below F)] := Polynomial.X ^ p + ∑ i : Fin p, Polynomial.C (c i) * Polynomial.X ^ i.1
    have hQt_map : Q_tilde.map (IsLocalRing.residue 𝒪[New.LocField (w.below F)]) = Q := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hc]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (Q.coeff i) * Polynomial.X ^ i), add_comm, ← one_mul (Polynomial.X ^ p),
        ← Polynomial.C_1, ← (minpoly.monic (Algebra.IsIntegral.isIntegral αbar)).coeff_natDegree, hQ_deg,
        ← Finset.sum_range_succ (fun i ↦ Polynomial.C (Q.coeff i) * Polynomial.X ^ i) p, ← hQ_deg, ← Q.as_sum_range_C_mul_X_pow]
    let Q_L := Q_tilde.map (algebraMap 𝒪[New.LocField (w.below F)] 𝒪[New.LocField w])
    obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective αbar (R := 𝒪[New.LocField w])
    have hres_eval (P : Polynomial 𝒪[New.LocField (w.below F)]) :
        IsLocalRing.residue 𝒪[New.LocField w] ((P.map (algebraMap _ _)).eval a₀) = Polynomial.aeval αbar (P.map (IsLocalRing.residue _)) := by
      rw [← ha₀, Polynomial.eval_map, Polynomial.hom_eval₂, show (IsLocalRing.residue 𝒪[New.LocField w]).comp
          (algebraMap 𝒪[New.LocField (w.below F)] 𝒪[New.LocField w]) = (algebraMap 𝓀[New.LocField (w.below F)] 𝓀[New.LocField w]).comp
          (IsLocalRing.residue _) from RingHom.ext fun x ↦ (IsLocalRing.ResidueField.algebraMap_residue x).symm, Polynomial.aeval_def, ← Polynomial.eval₂_map]
    have ha₀_deriv : IsUnit (Q_L.derivative.eval a₀) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, Polynomial.derivative_map, hres_eval, ← Polynomial.derivative_map, hQt_map]
      exact (Algebra.IsSeparable.isSeparable 𝓀[New.LocField (w.below F)] αbar).aeval_derivative_ne_zero (minpoly.aeval _ _)
    obtain ⟨β, hβ_root, hβ_diff⟩ := HenselianLocalRing.is_henselian Q_L ((Polynomial.monic_X_pow_add
      ((Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun i _ ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2))).map _) a₀
      (by rw [← IsLocalRing.residue_eq_zero_iff, hres_eval Q_tilde, hQt_map, minpoly.aeval]) ha₀_deriv
    have hβ_res : IsLocalRing.residue 𝒪[New.LocField w] β = αbar := by rw [← sub_eq_zero, ← ha₀, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hβ_diff
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hβ_root
    have h_res_congr (P : Polynomial 𝒪[New.LocField w]) {x y : 𝒪[New.LocField w]} (hxy : IsLocalRing.residue _ x = IsLocalRing.residue _ y) :
        IsLocalRing.residue _ (P.eval x) = IsLocalRing.residue _ (P.eval y) := by simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, hxy]
    have hg_unit : IsUnit (g.eval (sigmaInt σ hw_fix β)) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, h_res_congr g (x := sigmaInt σ hw_fix β) (y := β) (by rw [← sigmaRes_apply, hβ_res, h_triv]),
        show g.eval β = Q_L.derivative.eval β from by rw [hg, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]; simp,
        h_res_congr Q_L.derivative (x := β) (y := a₀) (hβ_res.trans ha₀.symm), IsLocalRing.residue_ne_zero_iff_isUnit]; exact ha₀_deriv
    have hσβ_eq : sigmaInt σ hw_fix β = β := by
      have h_comp : (sigmaInt σ hw_fix).comp (algebraMap 𝒪[New.LocField (w.below F)] 𝒪[New.LocField w]) = algebraMap _ _ :=
        RingHom.ext (sigmaInt_comp_algebraMap rfl σ hw_fix)
      have h0 := congrArg (Polynomial.eval (sigmaInt σ hw_fix β)) hg
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp (hg_unit.mul_left_eq_zero.mp (h0.symm.trans <| by
        rw [Polynomial.eval_map, ← h_comp, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, hβ_root, map_zero]))
    let B := TauCeti.IsUnramified.basisOfResidueBasis pb.basis (fun i ↦ β ^ i.1) (fun i ↦ by simp [pb, hβ_res])
    have h_int_fix (x : 𝒪[New.LocField w]) : sigmaInt σ hw_fix x = x := by
      conv_lhs => rw [← B.sum_repr x]
      conv_rhs => rw [← B.sum_repr x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [B]; rw [Algebra.smul_def, map_mul, sigmaInt_comp_algebraMap rfl σ hw_fix,
        TauCeti.IsUnramified.coe_basisOfResidueBasis, map_pow, hσβ_eq]
    have h_field_fix (x : New.LocField w) : New.locMap σ.toRingHom hw_fix x = x := by
      obtain ⟨a, b, _, hb⟩ := IsFractionRing.div_surjective (A := 𝒪[New.LocField w]) x
      rw [← hb, map_div₀]; exact congrArg₂ (· / ·) (congrArg Subtype.val (h_int_fix a)) (congrArg Subtype.val (h_int_fix b))
    let c : Fin p → New.LocField w := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
    have hc_zero := unram_sigma_linear_indep rfl hp hdeg hw_inert σ hσ_ord hw_fix c (fun x ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨1, hp.one_lt⟩ : Fin p)⟩),
        Finset.sum_eq_zero (fun i hi ↦ by simp only [Finset.mem_erase, ne_eq, Fin.ext_iff] at hi; simp [c, hi.2.1, hi.1]),
        add_zero, pow_zero, pow_one]; simp only [c, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul]
      change x + -(New.locMap σ.toRingHom hw_fix x) = 0; rw [h_field_fix, add_neg_cancel]) ⟨0, hp.pos⟩
    simp [c] at hc_zero
  obtain ⟨y, hy⟩ := h_res_nontriv; obtain ⟨ω, rfl⟩ := IsLocalRing.residue_surjective y (R := 𝒪[New.LocField w])
  refine ⟨ω.val, (mem_integer_iff_v_le_one _).mp ω.prop, v_eq_one_of_notMem_maxIdeal (sigmaInt σ hw_fix ω - ω) ?_⟩
  rw [IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, ← sigmaRes_apply]; exact sub_ne_zero.mpr hy

/-- Surjectivity of trace on `𝓞_w`: there exists `e ∈ 𝓞_w` with `∑_{i < p} σ_loc^i(e) = 1`. -/
theorem unram_exists_trace_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    ∃ e : New.LocField w, Valued.v e ≤ 1 ∧ ∑ i ∈ Finset.range p, ((New.locMap σ.toRingHom hw_fix) ^ i) e = 1 := by
  open scoped AdicCompletionExtension ValuativeRel in
  rcases hw with rfl
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨ω, hω_le, hω_sub⟩ := unram_exists_unit_sigma_sub_eq_one rfl hp hdeg hw_inert σ hσ_ord hw_fix
  have hω_mem : ω ∈ 𝒪[New.LocField w] := (mem_integer_iff_v_le_one _).mpr hω_le
  have hres_ne : sigmaRes σ hw_fix (IsLocalRing.residue _ ⟨ω, hω_mem⟩) ≠ IsLocalRing.residue _ ⟨ω, hω_mem⟩ := fun h_eq ↦ by
    have h_sub : sigmaInt σ hw_fix ⟨ω, hω_mem⟩ - ⟨ω, hω_mem⟩ ∈ IsLocalRing.maximalIdeal 𝒪[New.LocField w] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← sigmaRes_apply, h_eq, sub_self]
    have hlt := (HeightOneSpectrum.mem_maximalIdeal_integer_pow_iff w (n := 1)).mp (by rwa [pow_one])
    change Valued.v (New.locMap σ.toRingHom hw_fix ω - ω) ≤ WithZero.exp (-1) at hlt
    rw [hω_sub, ← WithZero.exp_zero, WithZero.exp_le_exp] at hlt; omega
  let g : Equiv.Perm 𝓀[New.LocField w] := Equiv.ofBijective (sigmaRes σ hw_fix) ((sigmaRes σ hw_fix).injective.bijective_of_finite)
  have hg_pow (n : ℕ) (x : 𝓀[New.LocField w]) : (g ^ n) x = ((sigmaRes σ hw_fix) ^ n) x := by
    induction n generalizing x with | zero => rfl | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; rfl
  have hg_p : g ^ p = 1 := Equiv.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x; rw [hg_pow, sigmaRes_pow_residue, Equiv.Perm.one_apply]; congr 1
    apply Subtype.ext; rw [sigmaInt_pow_val, ← RingHom.coe_pow, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
  have hord_g : orderOf g = p := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hg_p)).resolve_left
    (orderOf_eq_one_iff.not.mpr fun h1 ↦ hres_ne (congrArg (· (IsLocalRing.residue _ ⟨ω, hω_mem⟩)) h1))
  have hinj : Function.Injective (fun i : Fin p ↦ ((sigmaRes σ hw_fix) ^ i.1).toMonoidHom) := fun i j hij ↦ by
    have hgij : g ^ i.1 = g ^ j.1 := Equiv.ext fun x ↦ by rw [hg_pow, hg_pow]; exact DFunLike.congr_fun hij x
    have hmod := pow_eq_pow_iff_modEq.mp hgij; rw [hord_g] at hmod; dsimp [Nat.ModEq] at hmod
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod; exact Fin.ext hmod
  obtain ⟨zbar, hzbar⟩ : ∃ zbar : 𝓀[New.LocField w], ∑ i ∈ Finset.range p, ((sigmaRes σ hw_fix) ^ i) zbar ≠ 0 := by
    by_contra h_all; push Not at h_all
    have h_all' (zbar : 𝓀[New.LocField w]) : ∑ i : Fin p, ((sigmaRes σ hw_fix) ^ i.1) zbar = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((sigmaRes σ hw_fix) ^ i) zbar)]; exact h_all zbar
    have hzero := linearIndependent_iff.mp ((linearIndependent_monoidHom 𝓀[New.LocField w] 𝓀[New.LocField w]).comp _ hinj)
      (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp))
      (funext fun zbar ↦ by simpa [Finsupp.linearCombination_apply] using h_all' zbar)
    have h00 := congrArg (· ⟨0, hp.pos⟩) hzero; simp at h00
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective zbar (R := 𝒪[New.LocField w])
  let σ_loc := New.locMap σ.toRingHom hw_fix
  have hpow (n : ℕ) (x : New.LocField w) : (σ_loc ^ n) x = σ_loc^[n] x := by simp
  set t : New.LocField w := ∑ i ∈ Finset.range p, σ_loc^[i] z.val
  have ht_fix : σ_loc t = t := by
    dsimp [t]; rw [map_sum, Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' σ_loc i z.val).symm]
    exact sum_range_shift_eq (fun i ↦ σ_loc^[i] z.val) (by rw [← hpow, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl)
  obtain ⟨t₀, ht₀⟩ := (unram_fixedField_eq_range rfl hp hdeg hw_inert σ hσ_ord hw_fix t).mp ht_fix
  have ht_mem : t ∈ 𝒪[New.LocField w] := sum_mem fun i _ ↦ (mem_integer_iff_v_le_one _).mpr <| by rw [v_locMap_iterate]; exact (mem_integer_iff_v_le_one _).mp z.prop
  have ht_v : Valued.v t = 1 := by
    refine v_eq_one_of_notMem_maxIdeal ⟨t, ht_mem⟩ ?_
    rw [IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hsub : (⟨t, ht_mem⟩ : 𝒪[New.LocField w]) = ∑ i ∈ Finset.range p, ((sigmaInt σ hw_fix) ^ i) z := Subtype.ext <| by
      change t = (Subring.subtype 𝒪[New.LocField w]) (∑ i ∈ Finset.range p, ((sigmaInt σ hw_fix) ^ i) z)
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (sigmaInt_pow_val σ hw_fix i z).symm
    rw [hsub, map_sum]; simpa [sigmaRes_pow_residue] using hzbar
  have ht₀_v : Valued.v t₀ = 1 := by rw [← unram_v_incl rfl hp hdeg hw_inert σ hσ_ord hw_fix t₀, ht₀, ht_v]
  refine ⟨New.locMap (algebraMap F L) rfl t₀⁻¹ * z.val, ?_, ?_⟩
  · rw [Valuation.map_mul, unram_v_incl rfl hp hdeg hw_inert σ hσ_ord hw_fix, map_inv₀, ht₀_v, inv_one, one_mul]; exact (mem_integer_iff_v_le_one _).mp z.prop
  · have h_fix_pow (i : ℕ) : ((New.locMap σ.toRingHom hw_fix) ^ i) (New.locMap (algebraMap F L) rfl t₀⁻¹ * z.val) =
        New.locMap (algebraMap F L) rfl t₀⁻¹ * σ_loc^[i] z.val := by
      rw [map_mul, hpow]; congr 1; induction i with | zero => rfl | succ i ih =>
        rw [Function.iterate_succ_apply', ih]; exact RingHom.congr_fun (unram_locMap_sigma_comp_incl rfl σ hw_fix) t₀⁻¹
    simp_rw [h_fix_pow, ← Finset.mul_sum]; change New.locMap (algebraMap F L) rfl t₀⁻¹ * t = 1
    rw [← ht₀, ← map_mul, inv_mul_cancel₀ (fun h0 ↦ by simp [h0] at ht₀_v), map_one]

/-- Additive Hilbert 90 modulo `𝓞_w`: if `σ_loc b - b ∈ 𝓞_w`, then `b ∈ ι(F_u) + 𝓞_w`. -/
theorem unram_additive_hilbert90_int {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {b : New.LocField w} (hb : Valued.v (New.locMap σ.toRingHom hw_fix b - b) ≤ 1) :
    ∃ x : New.LocField u, Valued.v (b - New.locMap (algebraMap F L) hw x) ≤ 1 := by
  obtain ⟨e, he_le, he_tr⟩ := unram_exists_trace_one hw hp hdeg hw_inert σ hσ_ord hw_fix
  let σ_loc := New.locMap σ.toRingHom hw_fix
  have hpow (n : ℕ) (z : New.LocField w) : (σ_loc ^ n) z = σ_loc^[n] z := by simp
  have hp_it (z : New.LocField w) : σ_loc^[p] z = z := by rw [← hpow, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl
  set d : New.LocField w := σ_loc b - b
  let S : ℕ → New.LocField w := fun i ↦ ∑ j ∈ Finset.range i, σ_loc^[j] d
  have hS_step (i : ℕ) : σ_loc (S i) = S (i + 1) - d := by
    dsimp [S]; rw [map_sum, Finset.sum_range_succ', Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' σ_loc j d).symm,
      Function.iterate_zero_apply]; abel
  have hS_tele (i : ℕ) : S i = σ_loc^[i] b - b := by
    induction i with | zero => simp [S] | succ i ih =>
      dsimp [S]; rw [Finset.sum_range_succ]; change S i + σ_loc^[i] (σ_loc b - b) = _
      rw [ih, show σ_loc^[i] (σ_loc b - b) = σ_loc^[i + 1] b - σ_loc^[i] b from by rw [← hpow, map_sub, hpow, hpow, ← Function.iterate_succ_apply]]; abel
  let a_raw : New.LocField w := ∑ i ∈ Finset.range p, σ_loc^[i] e * S i
  have ha_raw_eq : σ_loc a_raw = a_raw - d := by
    dsimp [a_raw]; rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hS_step, mul_sub, ← Function.iterate_succ_apply' σ_loc i e],
      Finset.sum_sub_distrib, sum_range_shift_eq (fun k ↦ σ_loc^[k] e * S k) (by simp [S, hS_tele p, hp_it]), ← Finset.sum_mul,
      sum_range_shift_eq (fun k ↦ σ_loc^[k] e) (hp_it e), show ∑ i ∈ Finset.range p, σ_loc^[i] e = 1 from by simp only [← hpow]; exact he_tr, one_mul]
  have hfix : σ_loc (b - (-a_raw)) = b - (-a_raw) := by rw [map_sub, map_neg, ha_raw_eq]; dsimp [d]; abel
  obtain ⟨x, hx⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix _).mp hfix
  refine ⟨x, ?_⟩; rw [hx, sub_sub_cancel, Valuation.map_neg]
  exact Valuation.map_sum_le Valued.v fun i _ ↦ by
    rw [Valuation.map_mul]; exact mul_le_one' (by rw [v_locMap_iterate]; exact he_le)
      (Valuation.map_sum_le Valued.v fun j _ ↦ by rw [v_locMap_iterate]; exact hb)

/-- Integral Hilbert 90: every `c ∈ L_wˣ` of local norm `1` has the form `u₀ / σ_loc(u₀)` with
`u₀ ∈ 𝓞_wˣ`. -/
theorem unram_hilbert90_units {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {c : (New.LocField w)ˣ} (hc : localNormAt hw c = 1) :
    ∃ u₀ : (New.LocField w)ˣ, Valued.v u₀.val = 1 ∧ c.val * New.locMap σ.toRingHom hw_fix u₀.val = u₀.val := by
  let σ_loc := New.locMap σ.toRingHom hw_fix
  have hpow (n : ℕ) (z : New.LocField w) : (σ_loc ^ n) z = σ_loc^[n] z := by simp
  let a : ℕ → New.LocField w := fun i ↦ ∏ j ∈ Finset.range i, σ_loc^[j] c.val
  have ha0 : a 0 = 1 := by simp [a]
  have hap : a p = 1 := by dsimp [a]; simp_rw [← hpow]; rw [← unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix c, hc, Units.val_one, map_one]
  have ha_step (i : ℕ) : c.val * σ_loc (a i) = a (i + 1) := by
    dsimp [a]; rw [map_prod, Finset.prod_range_succ', Finset.prod_congr rfl fun j _ ↦ (Function.iterate_succ_apply' σ_loc j c.val).symm,
      Function.iterate_zero_apply]; exact mul_comm _ _
  obtain ⟨z, hz⟩ : ∃ z : New.LocField w, (∑ i ∈ Finset.range p, a i * σ_loc^[i] z) ≠ 0 := by
    by_contra h0; push Not at h0
    have h0' : ∀ x : New.LocField w, ∑ i : Fin p, a i.1 * ((New.locMap σ.toRingHom hw_fix) ^ i.1) x = 0 := fun x ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ a i * ((New.locMap σ.toRingHom hw_fix) ^ i) x)]
      change ∑ i ∈ Finset.range p, a i * (σ_loc ^ i) x = 0; simp_rw [hpow]; exact h0 x
    have h_zero := unram_sigma_linear_indep hw hp hdeg hw_inert σ hσ_ord hw_fix (fun i : Fin p ↦ a i.1) h0' ⟨0, hp.pos⟩
    simp [ha0] at h_zero
  set y : New.LocField w := ∑ i ∈ Finset.range p, a i * σ_loc^[i] z
  have hy_eq : c.val * σ_loc y = y := by
    dsimp [y]; rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, ← mul_assoc, ha_step, ← Function.iterate_succ_apply' σ_loc i z]]
    exact sum_range_shift_eq (fun k ↦ a k * σ_loc^[k] z) (by rw [hap, ha0, ← hpow, unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl)
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr hz)
  let π_w : (New.LocField w)ˣ := Units.map (New.locMap (algebraMap F L) hw).toMonoidHom (New.uniformizer u)
  have hπ_v : Valued.v π_w.val = WithZero.exp (-1) := by dsimp [π_w]; rw [unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, New.v_uniformizer]
  have hπ_fix : σ_loc π_w.val = π_w.val := by
    simp only [π_w, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (New.uniformizer u).val
  refine ⟨Units.mk0 y hz * π_w ^ Multiplicative.toAdd m, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Valuation.map_mul, map_zpow₀, hπ_v, Units.val_mk0, ← hm,
      WithZero.exp, ← WithZero.coe_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_neg_one]; exact mul_inv_cancel₀ WithZero.coe_ne_zero
  · rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hπ_fix, ← Units.val_zpow_eq_zpow_val, ← mul_assoc, Units.val_mk0, hy_eq]

/-- Surjectivity of `localNormAt hw` on principal unit groups `1 + π_w^d 𝓞_w → 1 + π_u^d 𝓞_u`
(`d > 0`), valid for all primes `p` including `p = 2`. -/
theorem unram_localNormAt_surj_principal {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {d : ℕ} (hd : 0 < d) {a : (New.LocField u)ˣ} (ha : Valued.v (a.val - 1) ≤ WithZero.exp (-(d : ℤ))) :
    ∃ y : (New.LocField w)ˣ, Valued.v (y.val - 1) ≤ WithZero.exp (-(d : ℤ)) ∧ localNormAt hw y = a := by
  have ha1 : Valued.v a.val = 1 := by
    rw [show a.val = 1 + (a.val - 1) by ring, Valuation.map_add_eq_of_lt_left Valued.v (by
      simpa using ha.trans_lt (show WithZero.exp (-(d : ℤ)) < (1 : WithZero (Multiplicative ℤ)) by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))), map_one]
  obtain ⟨y, hy_mem, hy_norm⟩ := unram_localNormAt_surj_filtration hw hp hdeg hw_inert σ hσ_ord hw_fix ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff u).mpr ⟨ha1, ha⟩)
  exact ⟨y, ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).mp hy_mem).2, hy_norm⟩

/-- Surjectivity of `localNormAt hw` on unit groups `𝓞_wˣ → 𝓞_uˣ`. -/
theorem unram_localNormAt_surj_units {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {a : (New.LocField u)ˣ} (ha : Valued.v a.val = 1) :
    ∃ y : (New.LocField w)ˣ, Valued.v y.val = 1 ∧ localNormAt hw y = a := by
  obtain ⟨y, hy_mem, hy_norm⟩ := unram_localNormAt_surj_filtration hw hp hdeg hw_inert σ hσ_ord hw_fix ((HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff u).mpr ha)
  exact ⟨y, (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff w).mp hy_mem, hy_norm⟩

end UnramNorm

end Lib.HilbertGalois.BaseChange
