module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Splitting Monogenic Algebras `AdjoinRoot g` into Finite Products

Provides the algebraic equivalences used in unramified base change:
* `adjoinRootPiEquiv`: when a monic polynomial `g ∈ W[X]` splits into `|ι|` simple roots in a
  local domain `W`, `AdjoinRoot g ≃ₐ[W] (ι → W)`;
* `tensorAdjoinRootPiEquiv`: given a splitting `W ⊗[R₀] L₀O ≃ₐ[W] (I_v → W)` and a monogenic
  extension `LO ≃ₐ[L₀O] AdjoinRoot h`, `W ⊗[R₀] LO ≃ₐ[W] ∀ i, AdjoinRoot (h.map (σ_hom i))`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

lemma prod_X_sub_C_dvd_of_isRoot {W ι : Type*} [CommRing W] [IsDomain W]
    (s : Finset ι) (r : ι → W) (hr : Set.InjOn r s) {P : W[X]}
    (hroot : ∀ i ∈ s, P.IsRoot (r i)) : (∏ i ∈ s, (X - C (r i))) ∣ P := by
  classical
  induction s using Finset.induction generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have ha_root : P.IsRoot (r a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hQ_root : ∀ i ∈ s, Q.IsRoot (r i) := by
      intro i hi
      have hi_mem : i ∈ insert a s := Finset.mem_insert_of_mem hi
      have h0 : (r i - r a) * Q.eval (r i) = 0 := by
        have := hroot i hi_mem
        rw [IsRoot, hQ, eval_mul, eval_sub, eval_X, eval_C] at this
        exact this
      have hne : r i - r a ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ ha (hr hi_mem (Finset.mem_insert_self a s) heq ▸ hi)
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨R, hR⟩ := ih (hr.mono (Finset.subset_insert a s)) hQ_root
    rw [Finset.prod_insert ha]
    exact ⟨R, by rw [hQ, hR]; ring⟩

def adjoinRootPiEquiv {W ι : Type*} [CommRing W] [IsDomain W] [IsLocalRing W]
    [Fintype ι] [DecidableEq ι] (g : W[X]) (hg_monic : g.Monic)
    (r : ι → W) (hr_inj : Function.Injective r) (hdeg : g.natDegree = Fintype.card ι)
    (hroot : ∀ i, g.IsRoot (r i)) (hderiv : ∀ i, IsUnit (aeval (r i) (derivative g))) :
    AdjoinRoot g ≃ₐ[W] (ι → W) := by
  have hdvd : (∏ i : ι, (X - C (r i))) ∣ g :=
    prod_X_sub_C_dvd_of_isRoot Finset.univ r (fun _ _ _ _ h ↦ hr_inj h) fun i _ ↦ hroot i
  have hprod_monic : (∏ i : ι, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hprod_deg : (∏ i : ι, (X - C (r i))).natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]
    simp
  have hg_eq : g = ∏ i : ι, (X - C (r i)) := by
    obtain ⟨q, hq⟩ := hdvd
    have hqm : q.Monic := by
      have h1 : g.leadingCoeff = 1 := hg_monic
      rw [hq, leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at h1
      exact h1
    have hqd : q.natDegree = 0 := by
      have h1 := congrArg natDegree hq
      rw [hdeg, hprod_monic.natDegree_mul' hqm.ne_zero, hprod_deg] at h1
      omega
    rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hqd]
    have hlc : q.coeff 0 = 1 := by
      have := hqm.leadingCoeff
      rwa [leadingCoeff, hqd] at this
    simp [hlc]
  have hunit_sub : ∀ i j : ι, i ≠ j → IsUnit (r i - r j) := by
    intro i j hij
    by_contra hnu
    have hmem : r i - r j ∈ IsLocalRing.maximalIdeal W := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact hnu
    let res := IsLocalRing.residue W
    have hres_eq : res (r i) = res (r j) :=
      sub_eq_zero.mp (by rw [← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hmem)
    have hmap : g.map res = ∏ k : ι, (X - C (res (r k))) := by
      conv_lhs => rw [hg_eq]
      simp [Polynomial.map_prod]
    have hsq : (X - C (res (r i))) ^ 2 ∣ g.map res := by
      rw [hmap]
      have hdvd1 : (X - C (res (r i))) ∣ (X - C (res (r i))) := dvd_rfl
      have hdvd2 : (X - C (res (r i))) ∣ ∏ k ∈ Finset.univ.erase i, (X - C (res (r k))) := by
        rw [hres_eq]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), sq]
      exact mul_dvd_mul hdvd1 hdvd2
    obtain ⟨q, hq⟩ := hsq
    have hderiv0 : (derivative (g.map res)).eval (res (r i)) = 0 := by
      rw [hq, derivative_mul, derivative_pow, derivative_X_sub_C]
      simp
    have hderiv1 : (derivative (g.map res)).eval (res (r i)) = res (aeval (r i) (derivative g)) := by
      rw [derivative_map, eval_map, aeval_def]
      exact (Polynomial.hom_eval₂ (derivative g) (RingHom.id W) res (r i)).symm
    rw [hderiv1] at hderiv0
    exact (hderiv i).map res |>.ne_zero hderiv0
  let I : ι → Ideal W[X] := fun i ↦ Ideal.span {X - C (r i)}
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    obtain ⟨u, hu⟩ := hunit_sub j i hij.symm
    refine Submodule.mem_sup.mpr ⟨C ((u⁻¹ : Wˣ) : W) * (X - C (r i)),
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      -(C ((u⁻¹ : Wˣ) : W) * (X - C (r j))),
      neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)), ?_⟩
    calc
      C ((u⁻¹ : Wˣ) : W) * (X - C (r i)) + -(C ((u⁻¹ : Wˣ) : W) * (X - C (r j)))
          = C ((u⁻¹ : Wˣ) : W) * C (r j - r i) := by simp [map_sub]; ring
      _ = C (((u⁻¹ : Wˣ) : W) * u) := by rw [← map_mul, hu]
      _ = 1 := by simp
  have hinf : (⨅ i : ι, I i) = Ideal.span {g} := by
    have hprod : ∏ i : ι, I i = ⨅ i : ι, I i := by
      simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
        fun i _ j _ hij ↦ hcop hij
    rw [← hprod, hg_eq]
    clear hg_eq hcop hprod
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp [Ideal.span_singleton_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Ideal.span_singleton_mul_span_singleton]
  let e1 : AdjoinRoot g ≃ₐ[W] (W[X] ⧸ ⨅ i : ι, I i) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq hinf.symm) fun _ ↦ rfl
  let e2 : (W[X] ⧸ ⨅ i : ι, I i) ≃ₐ[W] ∀ i : ι, (W[X] ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient I hcop) fun _ ↦ rfl
  let e3 : (∀ i : ι, (W[X] ⧸ I i)) ≃ₐ[W] (ι → W) :=
    AlgEquiv.piCongrRight fun i ↦
      AlgEquiv.ofAlgHom
        (AdjoinRoot.liftAlgHom (X - C (r i)) (AlgHom.id W W) (r i) (by simp))
        ((Ideal.Quotient.mkₐ W (I i)).comp Polynomial.CAlgHom)
        (by ext)
        (by
          apply Ideal.Quotient.algHom_ext
          apply Polynomial.algHom_ext
          have hX : Ideal.Quotient.mk (I i) X = Ideal.Quotient.mk (I i) (C (r i)) := by
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          change ((Ideal.Quotient.mkₐ W (I i)).comp Polynomial.CAlgHom)
              (AdjoinRoot.liftAlgHom (X - C (r i)) (AlgHom.id W W) (r i) (by simp)
                (AdjoinRoot.root (X - C (r i)))) = Ideal.Quotient.mk (I i) X
          rw [AdjoinRoot.liftAlgHom_root, hX]
          rfl)
  exact e1.trans (e2.trans e3)

lemma adjoinRootPiEquiv_root {W ι : Type*} [CommRing W] [IsDomain W] [IsLocalRing W]
    [Fintype ι] [DecidableEq ι] (g : W[X]) (hg_monic : g.Monic)
    (r : ι → W) (hr_inj : Function.Injective r) (hdeg : g.natDegree = Fintype.card ι)
    (hroot : ∀ i, g.IsRoot (r i)) (hderiv : ∀ i, IsUnit (aeval (r i) (derivative g))) :
    adjoinRootPiEquiv g hg_monic r hr_inj hdeg hroot hderiv (AdjoinRoot.root g) = r := by
  ext i
  exact AdjoinRoot.liftAlgHom_root (X - C (r i)) (AlgHom.id W W) (r i) (by simp)

def tensorAdjoinRootPiEquiv {R₀ W L₀O LO I_v : Type*}
    [CommRing R₀] [CommRing W] [CommRing L₀O] [CommRing LO]
    [Algebra R₀ W] [Algebra R₀ L₀O] [Algebra R₀ LO] [Algebra L₀O LO] [IsScalarTower R₀ L₀O LO]
    [Fintype I_v] [DecidableEq I_v]
    (Φ : (W ⊗[R₀] L₀O) ≃ₐ[W] (I_v → W))
    (σ_hom : I_v → (L₀O →ₐ[R₀] W))
    (hΦ : ∀ (y : L₀O) (i : I_v), Φ (1 ⊗ₜ[R₀] y) i = σ_hom i y)
    (h : L₀O[X]) (ϖ : LO) (eL : LO ≃ₐ[L₀O] AdjoinRoot h) (heL : eL ϖ = AdjoinRoot.root h) :
    (W ⊗[R₀] LO) ≃ₐ[W] ∀ i : I_v, AdjoinRoot (h.map (σ_hom i).toRingHom) := by
  let A (i : I_v) := AdjoinRoot (h.map (σ_hom i).toRingHom)
  let ψ_i (i : I_v) : LO →ₐ[R₀] A i :=
    { __ := (AdjoinRoot.map (σ_hom i).toRingHom h (h.map (σ_hom i).toRingHom) dvd_rfl).comp
        eL.toRingHom
      commutes' r := by
        have hr : algebraMap R₀ LO r = algebraMap L₀O LO (algebraMap R₀ L₀O r) :=
          IsScalarTower.algebraMap_apply R₀ L₀O LO r
        change AdjoinRoot.map (σ_hom i).toRingHom h _ dvd_rfl (eL (algebraMap R₀ LO r)) =
          algebraMap R₀ (A i) r
        rw [hr, eL.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of]
        change AdjoinRoot.of _ ((σ_hom i) (algebraMap R₀ L₀O r)) = algebraMap R₀ (A i) r
        rw [AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply R₀ W (A i) r).symm }
  let toFun : (W ⊗[R₀] LO) →ₐ[W] ∀ i : I_v, A i :=
    Algebra.TensorProduct.lift (Algebra.ofId W (∀ i : I_v, A i))
      (AlgHom.pi ψ_i) (fun _ _ ↦ mul_comm _ _)
  let j : (W ⊗[R₀] L₀O) →ₐ[W] (W ⊗[R₀] LO) :=
    { __ := Algebra.TensorProduct.map (AlgHom.id R₀ W) (IsScalarTower.toAlgHom R₀ L₀O LO)
      commutes' w := by simp }
  let e_i (i : I_v) : W ⊗[R₀] LO := j (Φ.symm (Pi.single i (1 : W)))
  have he_mul (i : I_v) : e_i i * e_i i = e_i i := by
    have hs : (Pi.single i 1 : I_v → W) * (Pi.single i 1 : I_v → W) = Pi.single i 1 := by
      ext k; by_cases hk : k = i <;> simp [hk]
    simp only [e_i, ← map_mul, hs]
  have he_orth (i k : I_v) (hik : i ≠ k) : e_i i * e_i k = 0 := by
    have hs : (Pi.single i 1 : I_v → W) * (Pi.single k 1 : I_v → W) = 0 := by
      ext m; by_cases hm : m = i <;> simp [hm, hik, Pi.single_apply]
    simp only [e_i, ← map_mul, hs, map_zero]
  have he_sum : ∑ i : I_v, e_i i = 1 := by
    have hs : (∑ i : I_v, Pi.single i (1 : W)) = 1 := Finset.univ_sum_single 1
    simp only [e_i, ← map_sum, hs, map_one]
  have he_smul (i : I_v) (y : L₀O) :
      (1 ⊗ₜ[R₀] algebraMap L₀O LO y) * e_i i = (σ_hom i y ⊗ₜ[R₀] 1) * e_i i := by
    have h1 : (1 ⊗ₜ[R₀] y) * Φ.symm (Pi.single i (1 : W)) =
        (σ_hom i y ⊗ₜ[R₀] 1) * Φ.symm (Pi.single i (1 : W)) := by
      apply Φ.injective
      ext k
      simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, hΦ]
      by_cases hk : k = i
      · subst hk
        have hPhi_w : Φ (σ_hom k y ⊗ₜ[R₀] 1) k = σ_hom k y := by
          rw [show σ_hom k y ⊗ₜ[R₀] (1 : L₀O) = algebraMap W (W ⊗[R₀] L₀O) (σ_hom k y) from rfl,
            AlgEquiv.commutes]
          rfl
        simp [hPhi_w]
      · simp [Pi.single_eq_of_ne hk]
    have h2 := congrArg j h1
    simpa [j, e_i] using h2
  let ev : W[X] →ₐ[W] (W ⊗[R₀] LO) := Polynomial.aeval (1 ⊗ₜ[R₀] ϖ)
  have hev_map (i : I_v) (P : L₀O[X]) :
      ev (P.map (σ_hom i).toRingHom) * e_i i = (1 ⊗ₜ[R₀] Polynomial.aeval ϖ P) * e_i i := by
    induction P using Polynomial.induction_on with
    | C a =>
      have hC : ev (C (σ_hom i a)) = σ_hom i a ⊗ₜ[R₀] 1 := by simp only [ev, aeval_C]; rfl
      simpa [hC] using (he_smul i a).symm
    | add p q hp hq => simp only [Polynomial.map_add, map_add, add_mul, tmul_add, hp, hq]
    | monomial n a _ =>
      have hC : ev (C (σ_hom i a)) = σ_hom i a ⊗ₜ[R₀] 1 := by simp only [ev, aeval_C]; rfl
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
        map_mul, map_pow, aeval_C, aeval_X, ev]
      calc
        ((σ_hom i a ⊗ₜ[R₀] (1 : LO)) * (1 ⊗ₜ[R₀] ϖ) ^ (n + 1)) * e_i i
            = (1 ⊗ₜ[R₀] ϖ) ^ (n + 1) * ((σ_hom i a ⊗ₜ[R₀] 1) * e_i i) := by ring
        _ = (1 ⊗ₜ[R₀] ϖ) ^ (n + 1) * ((1 ⊗ₜ[R₀] algebraMap L₀O LO a) * e_i i) := by rw [he_smul]
        _ = (1 ⊗ₜ[R₀] (algebraMap L₀O LO a * ϖ ^ (n + 1))) * e_i i := by
          rw [Algebra.TensorProduct.tmul_pow, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
            one_pow, one_mul, mul_comm (ϖ ^ (n + 1))]
  let lift_i (i : I_v) : A i →ₗ[W] (W ⊗[R₀] LO) :=
    let mulEv : W[X] →ₗ[W] (W ⊗[R₀] LO) :=
      { toFun := fun P ↦ ev P * e_i i
        map_add' := fun P Q ↦ by simp [map_add, add_mul]
        map_smul' := fun w P ↦ by rw [map_smul, smul_mul_assoc]; rfl }
    Submodule.liftQ ((Ideal.span {h.map (σ_hom i).toRingHom}).restrictScalars W) mulEv (fun P hP ↦ by
      change P ∈ Ideal.span {h.map (σ_hom i).toRingHom} at hP
      rw [Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      rw [LinearMap.mem_ker]
      change ev (h.map (σ_hom i).toRingHom * Q) * e_i i = 0
      rw [map_mul]
      calc
        ev (h.map (σ_hom i).toRingHom) * ev Q * e_i i
            = ev Q * (ev (h.map (σ_hom i).toRingHom) * e_i i) := by ring
        _ = ev Q * ((1 ⊗ₜ[R₀] Polynomial.aeval ϖ h) * e_i i) := by rw [hev_map]
        _ = 0 := by
          have hh : Polynomial.aeval ϖ h = 0 := by
            apply eL.injective
            have h1 := Polynomial.aeval_algHom_apply eL.toAlgHom ϖ h
            change Polynomial.aeval (eL ϖ) h = eL (Polynomial.aeval ϖ h) at h1
            rw [heL, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self] at h1
            simpa using h1.symm
          simp [hh])
  let invLin : (∀ i : I_v, A i) →ₗ[W] (W ⊗[R₀] LO) :=
    ∑ i : I_v, (lift_i i).comp (LinearMap.proj i)
  let invFun : (∀ i : I_v, A i) →ₐ[W] (W ⊗[R₀] LO) :=
    AlgHom.ofLinearMap invLin
      (by
        simp only [invLin, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, Pi.one_apply]
        have h1 (i : I_v) : lift_i i 1 = e_i i := by change ev 1 * e_i i = e_i i; simp
        simp_rw [h1, he_sum])
      (by
        intro f g
        simp only [invLin, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        · induction (f i) using AdjoinRoot.induction_on with | ih P =>
          induction (g i) using AdjoinRoot.induction_on with | ih Q =>
          change ev (P * Q) * e_i i = (ev P * e_i i) * (ev Q * e_i i)
          rw [map_mul]
          calc
            ev P * ev Q * e_i i = ev P * ev Q * (e_i i * e_i i) := by rw [he_mul]
            _ = (ev P * e_i i) * (ev Q * e_i i) := by ring
        · induction (f i) using AdjoinRoot.induction_on with | ih P =>
          induction (g k) using AdjoinRoot.induction_on with | ih Q =>
          change (ev P * e_i i) * (ev Q * e_i k) = 0
          calc
            (ev P * e_i i) * (ev Q * e_i k) = ev P * ev Q * (e_i i * e_i k) := by ring
            _ = 0 := by rw [he_orth i k hki.symm, mul_zero])
  have htoFun_j (z : W ⊗[R₀] L₀O) (i : I_v) : toFun (j z) i = AdjoinRoot.of _ (Φ z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul w y =>
      have hwy : w ⊗ₜ[R₀] y = w • (1 ⊗ₜ[R₀] y) := by simp [TensorProduct.smul_tmul']
      rw [hwy, map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        Algebra.smul_def, map_mul]
      have h1w : algebraMap W (A i) w = AdjoinRoot.of _ w := rfl
      rw [h1w]; congr 1
      have hj1 : j (1 ⊗ₜ[R₀] y) = 1 ⊗ₜ[R₀] algebraMap L₀O LO y := by simp [j]
      rw [hj1]; dsimp only [toFun]
      have hl := Algebra.TensorProduct.lift_tmul (Algebra.ofId W (∀ i : I_v, A i))
        (AlgHom.pi ψ_i) (fun _ _ ↦ mul_comm _ _) (1 : W) (algebraMap L₀O LO y)
      rw [hl, map_one, one_mul, AlgHom.pi_apply]
      change ψ_i i (algebraMap L₀O LO y) = AdjoinRoot.of _ (Φ (1 ⊗ₜ[R₀] y) i)
      rw [hΦ y i]
      have heL_alg : eL (algebraMap L₀O LO y) = AdjoinRoot.of h y := by
        simp [AdjoinRoot.algebraMap_eq, eL.commutes y]
      change AdjoinRoot.map (σ_hom i).toRingHom h (h.map (σ_hom i).toRingHom) dvd_rfl
        (eL (algebraMap L₀O LO y)) = _
      rw [heL_alg, AdjoinRoot.map_of]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, map_add]
  have htoFun_e (k i : I_v) : toFun (e_i k) i = if k = i then 1 else 0 := by
    rw [show e_i k = j (Φ.symm (Pi.single k 1)) from rfl, htoFun_j, AlgEquiv.apply_symm_apply]
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_same]; exact (AdjoinRoot.of _).map_one
    · simp [hki]; exact (AdjoinRoot.of _).map_zero
  have htoFun_ev (i : I_v) (P : W[X]) :
      toFun (ev P) i = AdjoinRoot.mk (h.map (σ_hom i).toRingHom) P := by
    induction P using Polynomial.induction_on with
    | C w =>
      simp only [ev, aeval_C]
      change toFun (algebraMap W (W ⊗[R₀] LO) w) i = algebraMap W (A i) w
      exact congr_fun (toFun.commutes w) i
    | add p q hp hq => rw [map_add, map_add, Pi.add_apply, hp, hq, map_add]
    | monomial n w _ =>
      have hX : toFun (1 ⊗ₜ[R₀] ϖ) i = AdjoinRoot.root (h.map (σ_hom i).toRingHom) := by
        simp only [toFun]
        have hl := Algebra.TensorProduct.lift_tmul (Algebra.ofId W (∀ i : I_v, A i))
          (AlgHom.pi ψ_i) (fun _ _ ↦ mul_comm _ _) (1 : W) ϖ
        rw [hl, map_one, one_mul, AlgHom.pi_apply]
        change AdjoinRoot.map (σ_hom i).toRingHom h (h.map (σ_hom i).toRingHom) dvd_rfl (eL ϖ) = _
        rw [heL]; exact AdjoinRoot.map_root _ _ _ _
      have hC : toFun (w ⊗ₜ[R₀] 1) i = AdjoinRoot.of (h.map (σ_hom i).toRingHom) w := by
        change toFun (algebraMap W (W ⊗[R₀] LO) w) i = algebraMap W (A i) w
        exact congr_fun (toFun.commutes w) i
      simp only [ev, map_mul, map_pow, aeval_C, aeval_X, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.mul_apply, Pi.pow_apply, hC, hX,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · ext f i
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    have hfinv : invFun f = ∑ k : I_v, lift_i k (f k) := by dsimp [invFun, invLin]; simp
    rw [hfinv, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · induction (f i) using AdjoinRoot.induction_on with | ih P =>
      change toFun (ev P * e_i i) i = AdjoinRoot.mk _ P
      rw [map_mul, Pi.mul_apply, htoFun_ev, htoFun_e]; simp only [↓reduceIte, mul_one]
    · intro k _ hki
      induction (f k) using AdjoinRoot.induction_on with | ih P =>
      change toFun (ev P * e_i k) i = 0
      rw [map_mul, Pi.mul_apply, htoFun_e]; simp only [hki, ↓reduceIte, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · apply Algebra.TensorProduct.ext
    · ext
    · ext z
      change invFun (toFun (1 ⊗ₜ[R₀] z)) = 1 ⊗ₜ[R₀] z
      obtain ⟨Q, hQ⟩ := AdjoinRoot.mk_surjective (eL z)
      have hz_eq : z = Polynomial.aeval ϖ Q := eL.injective <| by
        have h1 := Polynomial.aeval_algHom_apply eL.toAlgHom ϖ Q
        change Polynomial.aeval (eL ϖ) Q = eL (Polynomial.aeval ϖ Q) at h1
        rw [heL, AdjoinRoot.aeval_eq, hQ] at h1; exact h1
      have hto : toFun (1 ⊗ₜ[R₀] z) = fun i ↦ AdjoinRoot.mk _ (Q.map (σ_hom i).toRingHom) := by
        ext i; simp only [toFun]
        have hl := Algebra.TensorProduct.lift_tmul (Algebra.ofId W (∀ i : I_v, A i))
          (AlgHom.pi ψ_i) (fun _ _ ↦ mul_comm _ _) (1 : W) z
        rw [hl, map_one, one_mul, AlgHom.pi_apply]
        change AdjoinRoot.map (σ_hom i).toRingHom h (h.map (σ_hom i).toRingHom) dvd_rfl (eL z) = _
        rw [← hQ, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
          ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
      rw [hto]
      have hinv_eq : invFun (fun i ↦ AdjoinRoot.mk _ (Q.map (σ_hom i).toRingHom)) =
          ∑ i : I_v, ev (Q.map (σ_hom i).toRingHom) * e_i i := by
        change invLin (fun i ↦ AdjoinRoot.mk _ (Q.map (σ_hom i).toRingHom)) = _
        simp only [invLin, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply]; rfl
      rw [hinv_eq]
      simp only [hev_map, ← hz_eq, ← Finset.mul_sum, he_sum, mul_one]

end Lib.HilbertModularForms.Geometry.DelignePappas
