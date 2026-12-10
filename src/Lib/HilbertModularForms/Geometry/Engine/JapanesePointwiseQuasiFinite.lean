module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Japanese
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.ZariskisMainTheorem
import TauCeti.RingTheory.IntegralClosure.MvPolynomial

/-!
# Pointwise Quasi-Finite and Generic-Fibre Japanese Criteria

Generalizes `TauCeti.Ring.IsJapanese.of_quasiFinite` to varying base rings per maximal ideal:
1. `isJapanese_of_forall_maximal_exists_away`: local Japanese criterion at every maximal ideal;
2. `exists_away_isJapanese_of_quasiFiniteAt`: from `Algebra.QuasiFiniteAt A m` over a Japanese
   domain `A ⊆ S`, produces `s ∉ m` with `IsJapanese (Localization.Away s)` via Zariski's Main
   Theorem;
3. `exists_away_isJapanese_of_comap_eq_bot`: for a finite-type domain `S` over a Japanese domain `R`
   and a maximal ideal `m` lying over `⊥ ⊂ R`, clears denominators in Noether normalization over
   `FractionRing R` to obtain `s ∉ m` with `IsJapanese (Localization.Away s)`.
-/

@[expose] public section

noncomputable section

open TauCeti.Ring

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- A domain `S` is Japanese if every maximal ideal avoids some `s : S` such that
`Localization.Away s` is a Japanese domain. -/
theorem isJapanese_of_forall_maximal_exists_away {S : Type u} [CommRing S] [IsDomain S]
    (h : ∀ m : Ideal S, m.IsMaximal →
      ∃ (s : S) (_ : IsDomain (Localization.Away s)), s ∉ m ∧ IsJapanese (Localization.Away s)) :
    IsJapanese S := by
  let t : Set S := {s : S | ∃ (_ : IsDomain (Localization.Away s)), IsJapanese (Localization.Away s)}
  have ht : Ideal.span t = ⊤ := by
    by_contra htop
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    obtain ⟨s, hsdom, hsm, hsj⟩ := h m hm
    exact hsm (hle (Ideal.subset_span ⟨hsdom, hsj⟩))
  exact IsJapanese.of_span_eq_top ht fun s hs _ ↦ hs.2

/-- **Pointwise Zariski's Main Theorem Japanese criterion**: if `S` is a finite-type domain over a
Japanese domain `A` (`FaithfulSMul A S`) and `Algebra.QuasiFiniteAt A m` holds at a maximal ideal
`m` of `S`, then `m` avoids some `s : S` with `Localization.Away s` Japanese. -/
theorem exists_away_isJapanese_of_quasiFiniteAt {A S : Type u} [CommRing A] [IsDomain A]
    [IsJapanese A] [CommRing S] [IsDomain S] [Algebra A S] [FaithfulSMul A S]
    [Algebra.FiniteType A S] (m : Ideal S) [m.IsMaximal] [Algebra.QuasiFiniteAt A m] :
    ∃ (s : S) (_ : IsDomain (Localization.Away s)), s ∉ m ∧ IsJapanese (Localization.Away s) := by
  obtain ⟨S', hS', r, hr, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := A) m
  have hr0 : (r : S) ≠ 0 := fun h ↦ hr (h ▸ m.zero_mem)
  have hdom : IsDomain (Localization.Away (r : S)) := Localization.Away.isDomain hr0
  have hrS' : r ≠ 0 := fun h ↦ hr0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away r) := Localization.Away.isDomain hrS'
  have : Module.Finite A S' := ⟨(Submodule.fg_top _).mpr hS'⟩
  have : FaithfulSMul A S' := (faithfulSMul_iff_algebraMap_injective A S').mpr fun a b hab ↦
    FaithfulSMul.algebraMap_injective A S (congrArg Subtype.val hab)
  have : IsJapanese S' := IsJapanese.of_finite A S'
  have : IsJapanese (Localization.Away r) :=
    isJapanese_of_isLocalization (Submonoid.powers r) (Localization.Away r)
  let e : Localization.Away r ≃+* Localization.Away (r : S) :=
    RingEquiv.ofBijective (Localization.awayMap S'.val.toRingHom r) hbij
  exact ⟨r, hdom, hr, e.isJapanese⟩

/-- **Generic-fibre Japanese localization**: if `S` is a finite-type domain over a Japanese domain
`R` (`FaithfulSMul R S`) and `m : Ideal S` is a maximal ideal lying over `⊥ : Ideal R`, then `m`
avoids some `s : S` (coming from `R \ {0}`) such that `Localization.Away s` is Japanese. -/
theorem exists_away_isJapanese_of_comap_eq_bot {R S : Type u} [CommRing R] [IsDomain R]
    [IsJapanese R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Algebra.FiniteType R S] (m : Ideal S) [m.IsMaximal]
    (hm : m.comap (algebraMap R S) = ⊥) :
    ∃ (s : S) (_ : IsDomain (Localization.Away s)), s ∉ m ∧ IsJapanese (Localization.Away s) := by
  classical
  -- Work in the residue field `F = S ⧸ m`, which is a finite-type `R`-algebra containing `R`.
  let F := S ⧸ m
  let _ : Field F := Ideal.Quotient.field m
  have hinjRF : Function.Injective (algebraMap R F) :=
    (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
      have hrm : algebraMap R S r ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hr
      exact Ideal.mem_bot.mp (hm ▸ hrm)
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr hinjRF
  let K := FractionRing R
  let _ : Algebra K F := FractionRing.liftAlgebra R F
  have : Algebra.FiniteType R F :=
    .of_surjective (Ideal.Quotient.mkₐ R m) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K F := .of_restrictScalars_finiteType R K F
  have : Module.Finite K F := finite_of_finite_type_of_isJacobsonRing K F
  have : Algebra.IsIntegral K F := Algebra.IsIntegral.of_finite K F
  -- Pick finite `R`-generators `t` of `S`; their images in `F` are integral over `K`.
  obtain ⟨t, ht⟩ := ‹Algebra.FiniteType R S›.out
  choose P hP_monic hP_eval using fun x : t ↦
    Algebra.IsIntegral.isIntegral (R := K) (Ideal.Quotient.mk m x.1)
  -- Clear denominators of all coefficients of all `P x` in `R`.
  let coeffs : Finset K := t.attach.biUnion fun x ↦
    (Finset.range (P x).natDegree).image fun i ↦ (P x).coeff i
  obtain ⟨⟨f, hf⟩, hcoeffs⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) coeffs
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  -- Localize `R` at `f`; we show `R_f` is a field since `F` is integral over `R_f`.
  let R_f := Localization.Away f
  have hfK : algebraMap R K f ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hf
  let _ : Algebra R_f K := (IsLocalization.Away.lift f hfK.isUnit).toAlgebra
  have : IsScalarTower R R_f K := .of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq f hfK.isUnit r).symm
  have : IsDomain R_f := Localization.Away.isDomain hf0
  have : IsFractionRing R_f K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) R_f K
  let _ : Algebra R_f F := ((algebraMap K F).comp (algebraMap R_f K)).toAlgebra
  have : IsScalarTower R_f K F := .of_algebraMap_eq' rfl
  have : IsScalarTower R R_f F := .to₁₂₄ R R_f K F
  have hint_gen (x : t) : IsIntegral R_f (Ideal.Quotient.mk m x.1) := by
    have hcoeff_mem (i : ℕ) (hi : i < (P x).natDegree) :
        ∃ a : R_f, algebraMap R_f K a = (P x).coeff i := by
      obtain ⟨r, hr⟩ := hcoeffs ((P x).coeff i)
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩)
      refine ⟨IsLocalization.mk' R_f r ⟨f, Submonoid.mem_powers f⟩, ?_⟩
      apply mul_right_cancel₀ hfK
      rw [IsScalarTower.algebraMap_apply R R_f K f, ← map_mul, IsLocalization.mk'_spec,
        ← IsScalarTower.algebraMap_apply R R_f K r, ← IsScalarTower.algebraMap_apply R R_f K f,
        mul_comm]
      simpa only [Algebra.smul_def] using hr
    choose a ha using fun i : Fin (P x).natDegree ↦ hcoeff_mem i.1 i.2
    let Q : Polynomial R_f :=
      Polynomial.X ^ (P x).natDegree + ∑ i : Fin (P x).natDegree,
        Polynomial.C (a i) * Polynomial.X ^ i.1
    have hQ_monic : Q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i _
      exact (Polynomial.degree_C_mul_X_pow_le i.1 (a i)).trans_lt
        (WithBot.coe_lt_coe.mpr i.2)
    have hQ_map : Q.map (algebraMap R_f K) = P x := by
      conv_rhs => rw [(P x).as_sum_range_C_mul_X_pow, Finset.sum_range_succ, add_comm]
      have hlead : Polynomial.C ((P x).coeff (P x).natDegree) * Polynomial.X ^ (P x).natDegree =
          Polynomial.X ^ (P x).natDegree := by
        change Polynomial.C (P x).leadingCoeff * Polynomial.X ^ (P x).natDegree = _
        rw [(hP_monic x).leadingCoeff, map_one, one_mul]
      rw [hlead, ← Fin.sum_univ_eq_sum_range]
      simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
    refine ⟨Q, hQ_monic, ?_⟩
    have hpe := hP_eval x
    rw [← hQ_map, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R_f K F] at hpe
    exact hpe
  have : Algebra.IsIntegral R_f F := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz : z ∈ Algebra.adjoin R (t : Set S) := ht ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact hint_gen ⟨z, hz⟩
    | algebraMap r =>
      change IsIntegral R_f (algebraMap R F r)
      rw [IsScalarTower.algebraMap_apply R R_f F r]
      exact isIntegral_algebraMap
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add]
      exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ =>
      rw [map_mul]
      exact h₁.mul h₂
  have hinjR_fF : Function.Injective (algebraMap R_f F) :=
    (FaithfulSMul.algebraMap_injective K F).comp
      (IsFractionRing.injective R_f K)
  have hfieldR_f : IsField R_f := isField_of_isIntegral_of_isField hinjR_fF (Field.toIsField F)
  let _ : Field R_f := hfieldR_f.toField
  -- Now `s = algebraMap R S f ∉ m`, and `Localization.Away s` is finite-type over the field `R_f`.
  let s : S := algebraMap R S f
  have hsm : s ∉ m := fun hs ↦ hf0 (Ideal.mem_bot.mp (hm ▸ hs))
  have hs0 : s ≠ 0 := fun hs ↦ hsm (hs ▸ m.zero_mem)
  have hdom : IsDomain (Localization.Away s) := Localization.Away.isDomain hs0
  let S_s := Localization.Away s
  let _ : Algebra R_f S_s := (Localization.awayMap (algebraMap R S) f).toAlgebra
  have : IsScalarTower R R_f S_s := .of_algebraMap_eq fun r ↦ by
    change algebraMap R S_s r = Localization.awayMap (algebraMap R S) f (algebraMap R R_f r)
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have : Algebra.FiniteType R_f S_s := by
    refine ⟨t.image (algebraMap S S_s), Algebra.eq_top_iff.mpr fun y ↦ ?_⟩
    obtain ⟨⟨a, sn⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp sn.2
    let fn : Submonoid.powers f := ⟨f ^ n, n, rfl⟩
    have hinv : IsLocalization.mk' S_s (1 : S) sn =
        algebraMap R_f S_s (IsLocalization.mk' R_f (1 : R) fn) := by
      change _ = Localization.awayMap (algebraMap R S) f _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
      congr 1
      · simp
      · ext; simp [fn, s, hn]
    have ha_mem : algebraMap S S_s a ∈
        Algebra.adjoin R_f ((t.image (algebraMap S S_s) : Finset S_s) : Set S_s) := by
      have ha' : a ∈ Algebra.adjoin R (t : Set S) := ht ▸ Algebra.mem_top
      induction ha' using Algebra.adjoin_induction with
      | mem z hz => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply R S S_s, IsScalarTower.algebraMap_apply R R_f S_s]
        exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
      | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subalgebra.mul_mem _ h₁ h₂
    have hy_eq : IsLocalization.mk' S_s a sn =
        algebraMap R_f S_s (IsLocalization.mk' R_f (1 : R) fn) *
          algebraMap S S_s a := by
      rw [← hinv, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    change IsLocalization.mk' S_s a sn ∈ _
    rw [hy_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ha_mem
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg R_f S_s
  let _ : Algebra (MvPolynomial (Fin n) R_f) S_s := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) R_f) S_s := RingHom.finite_algebraMap.mp hfin
  have : FaithfulSMul (MvPolynomial (Fin n) R_f) S_s :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  exact ⟨s, hdom, hsm, IsJapanese.of_finite (MvPolynomial (Fin n) R_f) S_s⟩

end Lib.HilbertModularForms.Geometry.Engine
