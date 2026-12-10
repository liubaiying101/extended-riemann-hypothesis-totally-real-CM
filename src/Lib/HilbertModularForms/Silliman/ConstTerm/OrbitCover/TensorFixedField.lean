module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Galois Fixed Subalgebra of `K ⊗_k E` Is a Field (`TensorFixedField`)

Pure field-theory descent theorem: if `E / k` is a finite Galois extension, `K / k` is any field
extension, and `ρ : Gal(E / k) →* (K ≃ₐ[k] K)` fixes every element of `K` that is algebraic over
`k`, then the fixed subalgebra
`L := { z : K ⊗[k] E | ∀ σ : E ≃ₐ[k] E, Algebra.TensorProduct.congr (ρ σ) σ z = z }`
is a **field** (every nonzero invariant element is a unit in `K ⊗[k] E` with invariant inverse),
without requiring linear disjointness `K ∩ E = k`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct IntermediateField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section TensorFixedField

private lemma dvd_of_squarefree_of_forall_irreducible_dvd {K : Type*} [Field K]
    {f q : K[X]} (hf0 : f ≠ 0) (hsq : Squarefree f)
    (hdvd : ∀ p : K[X], Irreducible p → p ∣ f → p ∣ q) : f ∣ q := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f q with
  | ind n ih =>
    by_cases hu : IsUnit f
    · exact hu.dvd
    · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf0
      obtain ⟨g, rfl⟩ := hp_dvd
      have hp0 : p ≠ 0 := hp_irr.ne_zero
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf0
      have hp_deg : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
        (Polynomial.degree_pos_of_irreducible hp_irr)
      have hg_deg : g.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hp0 hg0]; omega
      have hsq_g : Squarefree g := hsq.of_mul_right
      obtain ⟨q', rfl⟩ := hdvd p hp_irr (dvd_mul_right p g)
      have h_g_dvd : g ∣ q' := ih g.natDegree hg_deg hg0 hsq_g (fun r hr_irr hr_dvd ↦ by
        have hr_pq' : r ∣ p * q' := hdvd r hr_irr (hr_dvd.trans (dvd_mul_left g p))
        rcases hr_irr.prime.dvd_or_dvd hr_pq' with hr_p | hr_q'
        · exfalso
          exact hr_irr.not_isUnit (hsq r (mul_dvd_mul hr_p hr_dvd))
        · exact hr_q') rfl
      exact mul_dvd_mul_left p h_g_dvd

private lemma isAlgebraic_coeff_of_dvd_map {k K : Type*} [Field k] [Field K] [Algebra k K]
    {f : k[X]} (hf0 : f ≠ 0) {p : K[X]} (hp_monic : p.Monic)
    (hp_dvd : p ∣ f.map (algebraMap k K)) (m : ℕ) : IsAlgebraic k (p.coeff m) := by
  let Ω := AlgebraicClosure K
  have hsplits : (p.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hp_prod : p.map (algebraMap K Ω) =
      ((p.map (algebraMap K Ω)).roots.map fun r ↦ X - C r).prod :=
    hsplits.eq_prod_roots_of_monic (hp_monic.map (algebraMap K Ω))
  have hroot_alg : ∀ r ∈ (p.map (algebraMap K Ω)).roots, IsAlgebraic k r := fun r hr ↦ by
    have hr_eval : (p.map (algebraMap K Ω)).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hdvd_Ω : p.map (algebraMap K Ω) ∣ f.map (algebraMap k Ω) := by
      have h := Polynomial.map_dvd (algebraMap K Ω) hp_dvd
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k K Ω] at h
    obtain ⟨s, hs⟩ := hdvd_Ω
    refine ⟨f, hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hs, Polynomial.eval_mul, hr_eval, zero_mul]
  have hprod_alg : ∀ S : Multiset Ω, (∀ r ∈ S, IsAlgebraic k r) →
      ∀ j : ℕ, IsAlgebraic k ((S.map fun r ↦ X - C r).prod.coeff j) := by
    intro S
    induction S using Multiset.induction with
    | empty =>
      intro _ j
      simp only [Multiset.map_zero, Multiset.prod_zero]
      by_cases hj : j = 0
      · subst hj; simpa using isAlgebraic_one (R := k) (A := Ω)
      · simp only [Polynomial.coeff_one, hj, ↓reduceIte]; exact isAlgebraic_zero
    | cons a S ih =>
      intro hS j
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
      have ha : IsAlgebraic k a := hS a (Multiset.mem_cons_self a S)
      have hS' := ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr)
      have hlin (t : ℕ) : IsAlgebraic k ((X - C a).coeff t) := by
        rcases t with _ | _ | t
        · simpa using ha.neg
        · simpa using isAlgebraic_one (R := k) (A := Ω)
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          simp only [show ¬ 1 = t + 1 + 1 by omega, show ¬ t + 1 + 1 = 0 by omega, ↓reduceIte, sub_zero]
          exact isAlgebraic_zero
      refine Finset.induction_on (Finset.antidiagonal j) isAlgebraic_zero fun x s _ hs ↦ ?_
      rw [Finset.sum_insert (by assumption)]
      exact ((hlin x.1).mul (hS' x.2)).add hs
  have hcoeff_Ω : IsAlgebraic k (algebraMap K Ω (p.coeff m)) := by
    rw [← Polynomial.coeff_map, hp_prod]
    exact hprod_alg _ hroot_alg m
  exact (isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).mp hcoeff_Ω

/-- Every nonzero element of the Galois-fixed subalgebra of `K ⊗[k] E` is a unit in `K ⊗[k] E`,
provided `ρ : Gal(E/k) →* (K ≃ₐ[k] K)` fixes every element of `K` algebraic over `k`. -/
theorem isUnit_of_ne_zero_of_forall_congr_eq
    {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]
    (ρ : (E ≃ₐ[k] E) →* (K ≃ₐ[k] K))
    (hρ_alg : ∀ (σ : E ≃ₐ[k] E) (x : K), IsAlgebraic k x → ρ σ x = x)
    {z : K ⊗[k] E} (hz0 : z ≠ 0)
    (hz_inv : ∀ σ : E ≃ₐ[k] E, Algebra.TensorProduct.congr (ρ σ) σ z = z) :
    IsUnit z := by
  classical
  have : Algebra.IsSeparable k E := IsGalois.to_isSeparable
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element k E
  have hθ_int : IsIntegral k θ := Algebra.IsIntegral.isIntegral θ
  let f : k[X] := minpoly k θ
  have hf_monic : f.Monic := minpoly.monic hθ_int
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hf_irr : Irreducible f := minpoly.irreducible hθ_int
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable k θ
  let f_K : K[X] := f.map (algebraMap k K)
  have hfK_monic : f_K.Monic := hf_monic.map (algebraMap k K)
  have hfK0 : f_K ≠ 0 := hfK_monic.ne_zero
  have hfK_sq : Squarefree f_K := (hf_sep.map).squarefree
  have hfK_deg : f_K.natDegree = f.natDegree := hf_monic.natDegree_map (algebraMap k K)
  let eTop : k⟮θ⟯ ≃ₐ[k] E :=
    (IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv
  let pb : PowerBasis k E := (IntermediateField.adjoin.powerBasis hθ_int).map eTop
  have hpb_gen : pb.gen = θ := rfl
  have hpb_dim : pb.dim = f.natDegree := by
    dsimp only [pb]; rw [PowerBasis.map_dim, IntermediateField.adjoin.powerBasis_dim]
  let toTensor : K[X] →ₐ[K] (K ⊗[k] E) := Polynomial.aeval (1 ⊗ₜ[k] θ : K ⊗[k] E)
  have htoTensor_fK : toTensor f_K = 0 := by
    have hcomp : toTensor (f.map (algebraMap k K)) =
        Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E) (Polynomial.aeval θ f) := by
      rw [Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval (Algebra.TensorProduct.includeRight (R := k) (A := K) θ) f = _
      exact (Polynomial.aeval_algHom_apply
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E)) θ f)
    rw [hcomp, minpoly.aeval, map_zero]
  let ψ : (K[X] ⧸ Ideal.span {f_K}) →ₐ[K] (K ⊗[k] E) :=
    Ideal.Quotient.liftₐ (Ideal.span {f_K}) toTensor fun q hq ↦ by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul, htoTensor_fK, zero_mul]
  have hψ_surj : Function.Surjective ψ := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y ihx ihy =>
      obtain ⟨a, rfl⟩ := ihx; obtain ⟨b, rfl⟩ := ihy; exact ⟨a + b, map_add _ _ _⟩
    | tmul x y =>
      have hy_mem : y ∈ Algebra.adjoin k ({θ} : Set E) := by
        have h1 : y ∈ (k⟮θ⟯ : IntermediateField k E) := hθ.symm ▸ trivial
        rwa [← IntermediateField.mem_toSubalgebra,
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic] at h1
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
      obtain ⟨p, rfl⟩ := hy_mem
      refine ⟨Ideal.Quotient.mk _ (C x * p.map (algebraMap k K)), ?_⟩
      change toTensor (C x * p.map (algebraMap k K)) = x ⊗ₜ[k] Polynomial.aeval θ p
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
      have h2 : Polynomial.aeval (1 ⊗ₜ[k] θ : K ⊗[k] E) p = 1 ⊗ₜ[k] Polynomial.aeval θ p :=
        Polynomial.aeval_algHom_apply
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E)) θ p
      rw [h2, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Algebra.algebraMap_self_apply]
  have hfK_ne1 : f_K ≠ 1 := fun h1 ↦ by
    have hdeg0 : f.natDegree = 0 := by rw [← hfK_deg, h1, Polynomial.natDegree_one]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hf_irr)).ne' hdeg0
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    let r : K[X] := q %ₘ f_K
    have hr_eq : toTensor r = 0 := by
      have hdiv := Polynomial.modByMonic_add_div q f_K
      have hq0 : toTensor q = 0 := hu
      have h1 := congrArg toTensor hdiv
      rw [map_add, map_mul, htoTensor_fK, zero_mul, add_zero, hq0] at h1
      exact h1
    have hr_deg : ∀ m, f.natDegree ≤ m → r.coeff m = 0 := fun m hm ↦ by
      by_cases hr0 : r = 0
      · simp [hr0]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_modByMonic_lt q hfK_monic hfK_ne1).trans_le (hfK_deg ▸ hm))
    let bK : Module.Basis (Fin f.natDegree) K (K ⊗[k] E) :=
      (pb.basis.reindex (finCongr hpb_dim)).baseChange K
    have hr_sum : ∑ i : Fin f.natDegree, r.coeff i.1 • bK i = 0 := by
      have hpoly : r = ∑ i : Fin f.natDegree, C (r.coeff i.1) * X ^ i.1 := by
        ext m
        change (Polynomial.lcoeff K m) r = (Polynomial.lcoeff K m) _
        rw [map_sum]
        by_cases hm : m < f.natDegree
        · rw [Finset.sum_eq_single ⟨m, hm⟩
            (fun j _ hj ↦ by
              simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [Polynomial.lcoeff_apply]
        · rw [Polynomial.lcoeff_apply, hr_deg m (not_lt.mp hm), Finset.sum_eq_zero]
          intro j _
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.2) hm
      rw [← hr_eq]
      conv_rhs => rw [hpoly, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self_apply]
      simp only [bK, Module.Basis.baseChange_apply, Module.Basis.reindex_apply,
        PowerBasis.basis_eq_pow, hpb_gen, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    have hr0 : r = 0 := by
      ext m
      by_cases hm : m < f.natDegree
      · exact (Fintype.linearIndependent_iff.mp bK.linearIndependent
          (fun i : Fin f.natDegree ↦ r.coeff i.1) hr_sum) ⟨m, hm⟩
      · exact hr_deg m (not_lt.mp hm)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hfK_monic).mp hr0
  let ePoly : (K[X] ⧸ Ideal.span {f_K}) ≃ₐ[K] (K ⊗[k] E) :=
    AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  obtain ⟨q, hq_eq⟩ := Ideal.Quotient.mk_surjective (ePoly.symm z)
  have hz_eq : z = ePoly (Ideal.Quotient.mk _ q) := by rw [hq_eq, ePoly.apply_symm_apply]
  have hnot_dvd : ¬ f_K ∣ q := fun hdvd ↦ hz0 <| by
    rw [hz_eq, (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)), map_zero]
  suffices hcop : IsCoprime q f_K by
    obtain ⟨a, b, hab⟩ := hcop
    rw [hz_eq]
    refine isUnit_iff_exists_inv.mpr ⟨ePoly (Ideal.Quotient.mk _ a), ?_⟩
    rw [← map_mul, ← map_mul, ← map_one ePoly]
    congr 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {f_K})), Ideal.Quotient.eq,
      show q * a - 1 = -(b * f_K) by linear_combination hab]
    exact Submodule.neg_mem _ (Ideal.mem_span_singleton.mpr (dvd_mul_left f_K b))
  by_contra hnot_cop
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd q f_K) := fun hu ↦ hnot_cop <| by
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA q f_K, (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB q f_K, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab q f_K
    rw [← hu_eq] at hbez
    calc ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA q f_K * q +
          ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB q f_K * f_K
        = ((u⁻¹ : K[X]ˣ) : K[X]) * (q * EuclideanDomain.gcdA q f_K + f_K * EuclideanDomain.gcdB q f_K) := by ring
      _ = ((u⁻¹ : K[X]ˣ) : K[X]) * (u : K[X]) := by rw [← hbez]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgcd_ne0 : EuclideanDomain.gcd q f_K ≠ 0 := fun h0 ↦
    hfK0 ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  obtain ⟨p₁₀, hp₁₀_irr, hp₁₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
  let p₁ : K[X] := p₁₀ * C p₁₀.leadingCoeff⁻¹
  have hp₁_monic : p₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hp₁₀_irr.ne_zero
  have hassoc : Associated p₁₀ p₁ :=
    ⟨(Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₁₀_irr.ne_zero)).isUnit).unit, rfl⟩
  have hp₁_irr : Irreducible p₁ := hassoc.irreducible hp₁₀_irr
  have hp₁_dvd_q : p₁ ∣ q :=
    hassoc.symm.dvd.trans (hp₁₀_dvd.trans (EuclideanDomain.gcd_dvd_left q f_K))
  have hp₁_dvd_fK : p₁ ∣ f_K :=
    hassoc.symm.dvd.trans (hp₁₀_dvd.trans (EuclideanDomain.gcd_dvd_right q f_K))
  apply hnot_dvd
  refine dvd_of_squarefree_of_forall_irreducible_dvd hfK0 hfK_sq fun p₂ hp₂_irr hp₂_dvd ↦ ?_
  let Ω := AlgebraicClosure K
  obtain ⟨β₁, hβ₁⟩ := IsAlgClosed.exists_root (p₁.map (algebraMap K Ω))
    (by rw [Polynomial.degree_map_eq_of_injective (algebraMap K Ω).injective]
        exact (Polynomial.degree_pos_of_irreducible hp₁_irr).ne')
  obtain ⟨β₂, hβ₂⟩ := IsAlgClosed.exists_root (p₂.map (algebraMap K Ω))
    (by rw [Polynomial.degree_map_eq_of_injective (algebraMap K Ω).injective]
        exact (Polynomial.degree_pos_of_irreducible hp₂_irr).ne')
  have hf_root (r : Ω) (p : K[X]) (hp : p ∣ f_K) (hr : Polynomial.IsRoot (p.map (algebraMap K Ω)) r) :
      Polynomial.aeval r f = 0 := by
    obtain ⟨s, hs⟩ := Polynomial.map_dvd (algebraMap K Ω) hp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      IsScalarTower.algebraMap_eq k K Ω, ← Polynomial.map_map, hs, Polynomial.eval_mul,
      hr.eq_zero, zero_mul]
  have hβ₁_f : Polynomial.aeval β₁ f = 0 := hf_root β₁ p₁ hp₁_dvd_fK hβ₁
  have hβ₂_f : Polynomial.aeval β₂ f = 0 := hf_root β₂ p₂ hp₂_dvd hβ₂
  let j : E →ₐ[k] Ω := pb.lift β₂ (by rwa [hpb_gen])
  have hj_θ : j θ = β₂ := pb.lift_gen β₂ _
  have hf_splits_E : (f.map (algebraMap k E)).Splits :=
    Normal.splits (inferInstance : Normal k E) θ
  have hf_prod_E : f.map (algebraMap k E) =
      ((f.map (algebraMap k E)).roots.map fun r ↦ X - C r).prod :=
    hf_splits_E.eq_prod_roots_of_monic (hf_monic.map (algebraMap k E))
  have hβ₁_prod : (((f.map (algebraMap k E)).roots.map fun r ↦ X - C (j r)).prod).eval β₁ = 0 := by
    have hmap : f.map (algebraMap k Ω) =
        ((f.map (algebraMap k E)).roots.map fun r ↦ X - C (j r)).prod := by
      have h1 := congrArg (Polynomial.map j.toRingHom) hf_prod_E
      rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h1
      simpa [Polynomial.map_multiset_prod, Multiset.map_map] using h1
    rw [← hmap, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact hβ₁_f
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hβ₁_prod
  obtain ⟨_, hmem_prod, hzero_fac⟩ := Multiset.mem_map.mp hβ₁_prod
  obtain ⟨e, he_root, rfl⟩ := Multiset.mem_map.mp hmem_prod
  have hje : j e = β₁ := (sub_eq_zero.mp (by simpa using hzero_fac)).symm
  have he_f : Polynomial.aeval e f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots he_root
  let σ₀ : E →ₐ[k] E := pb.lift e (by rwa [hpb_gen])
  let σ : E ≃ₐ[k] E := AlgEquiv.ofBijective σ₀
    ⟨σ₀.injective, LinearMap.surjective_of_injective (f := σ₀.toLinearMap) σ₀.injective⟩
  have hσ_θ : σ θ = e := by
    change σ₀ θ = e
    exact pb.lift_gen e (by rwa [hpb_gen])
  have hσθ_mem : σ θ ∈ Algebra.adjoin k ({θ} : Set E) := by
    have h1 : σ θ ∈ (k⟮θ⟯ : IntermediateField k E) := hθ.symm ▸ trivial
    rwa [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic] at h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hσθ_mem
  obtain ⟨g_σ, hg_σ⟩ := hσθ_mem
  have hact_eq : Algebra.TensorProduct.congr (ρ σ) σ (toTensor q) =
      toTensor ((q.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K))) := by
    have h1 : ∀ r : K[X], Algebra.TensorProduct.congr (ρ σ) σ (toTensor r) =
        Polynomial.aeval (1 ⊗ₜ[k] σ θ : K ⊗[k] E) (r.map (ρ σ).toRingHom) := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add a b iha ihb => simp only [map_add, Polynomial.map_add, iha, ihb]
      | monomial n c =>
        simp only [toTensor, Polynomial.aeval_monomial, Polynomial.map_monomial,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow, one_pow,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self_apply]
        simp only [Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
          Algebra.TensorProduct.map_tmul, map_pow]
        rfl
    have hg_σ' : Polynomial.aeval θ g_σ = σ θ := hg_σ
    have hpt : (1 ⊗ₜ[k] σ θ : K ⊗[k] E) = toTensor (g_σ.map (algebraMap k K)) := by
      rw [← hg_σ']
      change Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E) (Polynomial.aeval θ g_σ) =
        Polynomial.aeval (1 ⊗ₜ[k] θ : K ⊗[k] E) (g_σ.map (algebraMap k K))
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := E)) θ g_σ).symm
    rw [h1 q, hpt, Polynomial.aeval_comp]
  have hq_congr : f_K ∣ (q.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K)) - q := by
    have h1 : ePoly (Ideal.Quotient.mk _ ((q.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K)))) =
        ePoly (Ideal.Quotient.mk _ q) := by
      change toTensor _ = toTensor q
      rw [← hact_eq]
      have hzq : toTensor q = z := hz_eq.symm
      rw [hzq, hz_inv σ]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ePoly.injective h1))
  have hp₁_fix : p₁.map (ρ σ).toRingHom = p₁ := by
    ext m; rw [Polynomial.coeff_map]
    exact hρ_alg σ (p₁.coeff m) (isAlgebraic_coeff_of_dvd_map hf0 hp₁_monic hp₁_dvd_fK m)
  have hp₁_dvd_comp : p₁.comp (g_σ.map (algebraMap k K)) ∣
      (q.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K)) := by
    obtain ⟨s, hs⟩ := hp₁_dvd_q
    refine ⟨(s.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K)), ?_⟩
    rw [← Polynomial.mul_comp, ← hp₁_fix, ← Polynomial.map_mul, ← hs]
  have hβ₂_comp : Polynomial.aeval β₂ (p₁.comp (g_σ.map (algebraMap k K))) = 0 := by
    rw [Polynomial.aeval_comp, Polynomial.aeval_map_algebraMap]
    have hg_σ' : Polynomial.aeval θ g_σ = σ θ := hg_σ
    have hg_val : Polynomial.aeval β₂ g_σ = β₁ := by
      rw [← hj_θ, Polynomial.aeval_algHom_apply j θ g_σ, hg_σ', hσ_θ, hje]
    rw [hg_val, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hβ₁.eq_zero
  have hβ₂_q : Polynomial.aeval β₂ q = 0 := by
    obtain ⟨t₁, ht₁⟩ := hp₁_dvd_comp
    obtain ⟨t₂, ht₂⟩ := hq_congr
    have hβ₂_fK : Polynomial.aeval β₂ f_K = 0 := by
      rw [Polynomial.aeval_map_algebraMap]; exact hβ₂_f
    have hdiff : Polynomial.aeval β₂ ((q.map (ρ σ).toRingHom).comp (g_σ.map (algebraMap k K)) - q) = 0 := by
      rw [ht₂, map_mul, hβ₂_fK, zero_mul]
    rw [map_sub, sub_eq_zero] at hdiff
    rw [← hdiff, ht₁, map_mul, hβ₂_comp, zero_mul]
  have hmin : minpoly K β₂ ∣ q := minpoly.dvd K β₂ hβ₂_q
  have hp₂_dvd_min : p₂ ∣ minpoly K β₂ := by
    have h1 : minpoly K β₂ ∣ p₂ := minpoly.dvd K β₂ (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hβ₂.eq_zero)
    obtain ⟨u, hu⟩ := h1
    rcases hp₂_irr.isUnit_or_isUnit hu with hmin_u | hu_u
    · exact absurd hmin_u (minpoly.irreducible (Algebra.IsIntegral.isIntegral β₂)).not_isUnit
    · obtain ⟨w, rfl⟩ := hu_u
      exact ⟨(w⁻¹ : K[X]ˣ), by
        rw [hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  exact hp₂_dvd_min.trans hmin

end TensorFixedField

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
