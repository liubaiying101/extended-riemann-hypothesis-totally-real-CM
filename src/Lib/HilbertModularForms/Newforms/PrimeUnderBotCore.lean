module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Eisenstein.QExpData
import Lib.HilbertModularForms.Newforms.HeckeCommAlgebra
import Lib.HilbertModularForms.Newforms.MinimalPrimeAnnihilator
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit

/-!
# Trace-dual eigenform construction for primes lying over `⊥`

Proves `exists_qExp_eigenform_of_commRing`: given a commutative finite `R`-algebra `𝕋` acting
faithfully on `M ≤ formsOver P k (K1 𝔫) R` and a ring homomorphism `φq : 𝕋 →+* K'` whose kernel
lies over `⊥` in `O`, constructs a nonzero simultaneous `heckeQ`-eigenvector in the `K'`-span
of `QExpansion.map φR '' M` using the trace-dual basis of `Frac(𝕋 / ker φq)` over `Frac(R / ker φR)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem exists_qExp_eigenform_of_commRing
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (O R : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [CharZero O]
    [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R)) (hMle : M ≤ formsOver P k (K1 𝔫) R)
    (K' : Type) [Field K']
    (𝕋 : Type) [CommRing 𝕋] [Algebra O 𝕋] [Algebra R 𝕋] [IsScalarTower O R 𝕋]
    [Module.Finite O 𝕋] [Module.Finite R 𝕋] [Module 𝕋 M] [IsScalarTower R 𝕋 M]
    (hfaith : ∀ t : 𝕋, (∀ m : M, t • m = 0) → t = 0)
    (φq : 𝕋 →+* K') (hbot : (RingHom.ker φq).comap (algebraMap O 𝕋) = ⊥)
    (v_gen : S → 𝕋)
    (hv_gen : ∀ v : S, ∀ m : M, (v_gen v • m).1 = heckeQ k 𝔫 ψ (primeIdeal0 v.1) m.1) :
    let φR : R →+* K' := φq.comp (algebraMap R 𝕋)
    ∃ c ∈ Submodule.span K' ((QExpansion.map φR) '' (M : Set (QExpansion F R))),
      c ≠ 0 ∧ ∀ v : S,
        heckeQ k 𝔫 ((Units.map φR.toMonoidHom).comp ψ) (primeIdeal0 v.1) c =
          φq (v_gen v) • c := by
  classical
  let φR : R →+* K' := φq.comp (algebraMap R 𝕋)
  let q : Ideal 𝕋 := RingHom.ker φq
  have hq_prime : q.IsPrime := RingHom.ker_isPrime φq
  obtain ⟨m₀, hm₀_ne, hm₀_ann⟩ := exists_killed_of_minimal_prime (O := O) (𝕋 := 𝕋) (M := M)
    hfaith q hq_prime hbot
  obtain ⟨J_nz, hJ_nz⟩ := qExpansion_eq_zero_of_restrict_eq_zero F P k 𝔫
  obtain ⟨j₀, _, hj₀_ne⟩ : ∃ j₀ ∈ J_nz, qExpToFun m₀.1 j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hm₀_ne (Subtype.ext (hJ_nz m₀.1 (hMle m₀.2) h))
  have hφR_m₀_nz : φR (qExpToFun m₀.1 j₀) ≠ 0 := fun h0 ↦ by
    have hann := hm₀_ann _ (show algebraMap R 𝕋 (qExpToFun m₀.1 j₀) ∈ q from h0)
    rw [algebraMap_smul 𝕋] at hann
    have hann_coe : qExpToFun ((qExpToFun m₀.1 j₀) • m₀.1) j₀ = 0 :=
      (congrArg (fun m : M ↦ qExpToFun m.1 j₀) hann).trans (by cases j₀ <;> rfl)
    have hsq : qExpToFun m₀.1 j₀ * qExpToFun m₀.1 j₀ = 0 :=
      (show qExpToFun ((qExpToFun m₀.1 j₀) • m₀.1) j₀ = _ by cases j₀ <;> rfl).symm.trans hann_coe
    exact hj₀_ne (IsNilpotent.eq_zero ⟨2, by rw [pow_two]; exact hsq⟩)
  let qR : Ideal R := RingHom.ker φR
  have : qR.IsPrime := RingHom.ker_isPrime φR
  let B_R := R ⧸ qR; let B := 𝕋 ⧸ q
  have : IsDomain B_R := Ideal.Quotient.isDomain qR
  have : IsDomain B := Ideal.Quotient.isDomain q
  let E := FractionRing B_R; let L := FractionRing B
  let φBR : B_R →+* K' := Ideal.Quotient.lift qR φR fun _ h ↦ h
  have hφBR_inj : Function.Injective φBR := fun x y h ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]; change φR (x - y) = 0; rw [map_sub, sub_eq_zero]; exact h
  let φE : E →+* K' := IsFractionRing.lift hφBR_inj
  let φB : B →+* K' := Ideal.Quotient.lift q φq fun _ h ↦ h
  have hφB_inj : Function.Injective φB := fun x y h ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]; change φq (x - y) = 0; rw [φq.map_sub, sub_eq_zero]; exact h
  let φL : L →+* K' := IsFractionRing.lift hφB_inj
  let iBR_B : B_R →+* B :=
    Ideal.Quotient.lift qR ((Ideal.Quotient.mk q).comp (algebraMap R 𝕋)) fun _ hr ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hiBR_B_inj : Function.Injective iBR_B := fun x y h ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h' := congrArg φB h
    have hx : φB (iBR_B (Ideal.Quotient.mk qR x)) = φR x := by
      dsimp [φB, iBR_B]; rw [Ideal.Quotient.lift_mk]; exact Ideal.Quotient.lift_mk _ _ _
    have hy : φB (iBR_B (Ideal.Quotient.mk qR y)) = φR y := by
      dsimp [φB, iBR_B]; rw [Ideal.Quotient.lift_mk]; exact Ideal.Quotient.lift_mk _ _ _
    rw [Ideal.Quotient.eq]; change φR (x - y) = 0; rw [map_sub, sub_eq_zero, ← hx, ← hy, h']
  let iEL : E →+* L :=
    IsFractionRing.lift (A := B_R) (K := E) (g := (algebraMap B L).comp iBR_B)
      ((IsFractionRing.injective B L).comp hiBR_B_inj)
  have hiEL_compat : φL.comp iEL = φE := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors B_R); ext r
    simp only [RingHom.comp_apply, iEL, φE, φL, IsFractionRing.lift_algebraMap]
    dsimp [iBR_B, φB, φBR]; rw [Ideal.Quotient.lift_mk]; exact (Ideal.Quotient.lift_mk _ _ _).trans rfl
  have hOB_R_inj : Function.Injective ((Ideal.Quotient.mk qR).comp (algebraMap O R)) :=
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have haqR : algebraMap O R a ∈ qR := Ideal.Quotient.eq_zero_iff_mem.mp ha
      have haq : algebraMap O 𝕋 a ∈ q := by
        change φq (algebraMap O 𝕋 a) = 0; rw [IsScalarTower.algebraMap_apply O R 𝕋 a]; exact haqR
      exact Ideal.mem_bot.mp (hbot ▸ haq)
  have : CharZero E := ⟨fun a b h ↦ by
    have hinj := (IsFractionRing.injective B_R E).comp hOB_R_inj
    exact Nat.cast_injective (hinj (by simpa [map_natCast] using h :
      ((algebraMap B_R E).comp ((Ideal.Quotient.mk qR).comp (algebraMap O R))) (a : O) =
      ((algebraMap B_R E).comp ((Ideal.Quotient.mk qR).comp (algebraMap O R))) (b : O)))⟩
  let : Algebra E L := iEL.toAlgebra; let : Algebra E K' := φE.toAlgebra
  let φL_alg : L →ₐ[E] K' :=
    { φL with commutes' := fun e ↦ congrArg (fun f : E →+* K' ↦ f e) hiEL_compat }
  have hB_fin : @Module.Finite B_R B _ _ iBR_B.toAlgebra.toModule := by
    let : Algebra B_R B := iBR_B.toAlgebra
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R 𝕋
    let bMap : (Fin n → B_R) →ₗ[B_R] B :=
      { toFun := fun v ↦ ∑ i, v i • Ideal.Quotient.mk q (g (Pi.single i 1))
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    refine Module.Finite.of_surjective bMap fun b ↦ ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b; obtain ⟨w, hw⟩ := hg t
    have hw_sum : w = ∑ i, w i • Pi.single i (1 : R) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    have ht_eq : t = ∑ i, w i • g (Pi.single i 1) := by
      conv_lhs => rw [← hw, hw_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]
    refine ⟨fun i ↦ Ideal.Quotient.mk qR (w i), ?_⟩
    change ∑ i, Ideal.Quotient.mk qR (w i) • Ideal.Quotient.mk q (g (Pi.single i 1)) = Ideal.Quotient.mk q t
    rw [ht_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have halg : algebraMap B_R B (Ideal.Quotient.mk qR (w i)) = Ideal.Quotient.mk q (algebraMap R 𝕋 (w i)) :=
      Ideal.Quotient.lift_mk _ _ _
    rw [Algebra.smul_def, Algebra.smul_def, halg, ← map_mul]
  have hB_int : @Algebra.IsIntegral B_R B _ _ iBR_B.toAlgebra := by
    let : Algebra B_R B := iBR_B.toAlgebra; exact Algebra.IsIntegral.of_finite B_R B
  have hfinEL : FiniteDimensional E L := fractionRing_finite_of_finite B_R B iBR_B hiBR_B_inj hB_fin
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hsep : Algebra.IsSeparable E L := inferInstance
  let d := Module.finrank E L; let b₀ : Module.Basis (Fin d) E L := Module.finBasis E L
  choose b_num b_den hb_den_nz hb_eq using fun i ↦ clear_den_integral B_R B iBR_B hiBR_B_inj hB_int (b₀ i)
  let u_den : Fin d → Eˣ := fun i ↦
    Units.mk0 (algebraMap B_R E (b_den i)) ((map_ne_zero_iff _ (IsFractionRing.injective B_R E)).mpr (hb_den_nz i))
  let b_L : Module.Basis (Fin d) E L := b₀.unitsSMul u_den
  have hb_L_eq : ∀ i, b_L i = algebraMap B L (b_num i) := fun i ↦ by
    dsimp only [b_L]; rw [Module.Basis.unitsSMul_apply, Units.smul_def]
    change (u_den i : E) • b₀ i = algebraMap B L (b_num i)
    rw [Algebra.smul_def]; exact hb_eq i
  let b' : Module.Basis (Fin d) E L := b_L.traceDual
  let bAct : B → M := fun x ↦ x.out • m₀
  have hbAct_mk : ∀ t : 𝕋, bAct (Ideal.Quotient.mk q t) = t • m₀ := fun t ↦ by
    have h0 := hm₀_ann _ (Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk q t)))
    exact sub_eq_zero.mp (by rwa [sub_smul] at h0)
  have hbAct_add : ∀ x y : B, bAct (x + y) = bAct x + bAct y := fun x y ↦ by
    obtain ⟨tx, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨ty, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, hbAct_mk, hbAct_mk, hbAct_mk, add_smul]
  have hbAct_smul : ∀ (r : R) (x : B), bAct (iBR_B (Ideal.Quotient.mk qR r) * x) = r • bAct x := fun r x ↦ by
    obtain ⟨tx, rfl⟩ := Ideal.Quotient.mk_surjective x
    change bAct (Ideal.Quotient.mk q (algebraMap R 𝕋 r) * Ideal.Quotient.mk q tx) = _
    rw [← map_mul, hbAct_mk, hbAct_mk, mul_smul, algebraMap_smul]
  have hbAct_mul : ∀ (t : 𝕋) (x : B), bAct (Ideal.Quotient.mk q t * x) = t • bAct x := fun t x ↦ by
    obtain ⟨tx, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [← map_mul, hbAct_mk, hbAct_mk, mul_smul]
  let c : QExpansion F K' := ∑ i, φL (b' i) • QExpansion.map φR (bAct (b_num i)).1
  refine ⟨c, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(bAct (b_num i)).1, (bAct (b_num i)).2, rfl⟩), ?_, ?_⟩
  · intro hc0
    have hcoeff_zero : ∀ j : QExpIndex F, ∀ i : Fin d,
        qExpToFun (QExpansion.map φR (bAct (b_num i)).1) j = 0 := fun j ↦ by
      let r_j : Fin d → E := fun i ↦
        algebraMap B_R E (Ideal.Quotient.mk qR (qExpToFun (bAct (b_num i)).1 j))
      have hsum : ∑ i, r_j i • φL_alg (b' i) = 0 := by
        have hc0j := congrArg (fun d ↦ qExpToFun d j) hc0
        have hlhs : qExpToFun c j = ∑ i, r_j i • φL_alg (b' i) := by
          rw [qExpToFun_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsm : qExpToFun (φL (b' i) • QExpansion.map φR (bAct (b_num i)).1) j =
              φL (b' i) * φR (qExpToFun (bAct (b_num i)).1 j) := by cases j <;> rfl
          rw [hsm, mul_comm]
          have hrj : φE (r_j i) = φR (qExpToFun (bAct (b_num i)).1 j) := by
            simp only [r_j, φE, IsFractionRing.lift_algebraMap]; rfl
          rw [← hrj]; rfl
        exact hlhs.symm.trans (hc0j.trans (by cases j <;> rfl))
      have hri0 := linearIndependent_iff'.mp (b'.linearIndependent.map' φL_alg.toLinearMap
        (LinearMap.ker_eq_bot.mpr φL_alg.injective)) Finset.univ r_j (by simpa using hsum)
      intro i
      have h0 : φE (r_j i) = 0 := by rw [hri0 i (Finset.mem_univ i), map_zero]
      have hrj : φE (r_j i) = φR (qExpToFun (bAct (b_num i)).1 j) := by
        simp only [r_j, φE, IsFractionRing.lift_algebraMap]; rfl
      exact (show qExpToFun (QExpansion.map φR (bAct (b_num i)).1) j = _ by cases j <;> rfl).trans
        (hrj.symm.trans h0)
    choose n₁ s₁ hs₁_nz hs₁_eq using fun i ↦ clear_den_frac B_R (b_L.repr 1 i)
    let D₁ : B_R := ∏ i, s₁ i
    have hD₁_nz : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs₁_nz i
    let w₁ : Fin d → B_R := fun i ↦ n₁ i * ∏ j ∈ Finset.univ.erase i, s₁ j
    have hrep1 : iBR_B D₁ * 1 = ∑ i, iBR_B (w₁ i) * b_num i := by
      apply IsFractionRing.injective B L; rw [map_mul, map_one, map_sum]
      rw [show algebraMap B L (iBR_B D₁) = iEL (algebraMap B_R E D₁) by simp [iEL, IsFractionRing.lift_algebraMap]]
      have h2 : iEL (algebraMap B_R E D₁) * 1 = ∑ i, algebraMap B_R E D₁ • ((b_L.repr 1) i • b_L i) := by
        rw [← Finset.smul_sum, b_L.sum_repr 1]; rfl
      refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hb_L_eq i, smul_smul]
      have hmul : algebraMap B_R E D₁ * b_L.repr 1 i = algebraMap B_R E (w₁ i) := by
        dsimp only [D₁, w₁]
        have hs' : b_L.repr 1 i = algebraMap B_R E (n₁ i) / algebraMap B_R E (s₁ i) := hs₁_eq i
        rw [hs', (Finset.mul_prod_erase Finset.univ s₁ (Finset.mem_univ i)).symm]; simp only [map_mul]
        field_simp [(map_ne_zero_iff _ (IsFractionRing.injective B_R E)).mpr (hs₁_nz i)]
      have hw' : algebraMap E L (algebraMap B_R E (w₁ i)) = algebraMap B L (iBR_B (w₁ i)) :=
        IsFractionRing.lift_algebraMap _ _
      rw [hmul, Algebra.smul_def, hw', ← (algebraMap B L).map_mul]
    obtain ⟨r_D₁, hr_D₁⟩ := Ideal.Quotient.mk_surjective D₁
    choose r_w₁ hr_w₁ using fun i ↦ Ideal.Quotient.mk_surjective (w₁ i)
    have hm_rel : r_D₁ • m₀ = ∑ i, r_w₁ i • bAct (b_num i) := by
      have h0 : bAct (iBR_B D₁ * 1) = r_D₁ • m₀ := by
        rw [← hr_D₁, hbAct_smul, ← map_one (Ideal.Quotient.mk q), hbAct_mk 1, one_smul]
      have h1 : bAct (∑ i, iBR_B (w₁ i) * b_num i) = ∑ i, r_w₁ i • bAct (b_num i) := by
        clear h0 hrep1
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; rw [← map_zero (Ideal.Quotient.mk q), hbAct_mk, zero_smul]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hbAct_add, ← hr_w₁ i, hbAct_smul, ih]
      exact h0.symm.trans ((congrArg bAct hrep1).trans h1)
    have hrel_q : φR r_D₁ * qExpToFun (QExpansion.map φR m₀.1) j₀ = 0 := by
      have hcoe := congrArg (fun m : M ↦ qExpToFun (QExpansion.map φR m.1) j₀) hm_rel
      have h_lhs : qExpToFun (QExpansion.map φR (r_D₁ • m₀).1) j₀ =
          φR r_D₁ * qExpToFun (QExpansion.map φR m₀.1) j₀ := by
        rw [show (r_D₁ • m₀).1 = r_D₁ • m₀.1 from rfl, qExpToFun_map_smul]; cases j₀ <;> rfl
      have h_rhs : qExpToFun (QExpansion.map φR (∑ i, r_w₁ i • bAct (b_num i)).1) j₀ = 0 := by
        rw [Submodule.coe_sum, map_sum, qExpToFun_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [show (r_w₁ i • bAct (b_num i)).1 = r_w₁ i • (bAct (b_num i)).1 from rfl,
          qExpToFun_map_smul φR (r_w₁ i) (bAct (b_num i)).1,
          show qExpToFun (φR (r_w₁ i) • QExpansion.map φR (bAct (b_num i)).1) j₀ =
            φR (r_w₁ i) * qExpToFun (QExpansion.map φR (bAct (b_num i)).1) j₀ by cases j₀ <;> rfl,
          hcoeff_zero j₀ i, mul_zero]
      exact h_lhs.symm.trans (hcoe.trans h_rhs)
    have hφD₁_nz : φR r_D₁ ≠ 0 := by
      rw [show φR r_D₁ = φBR D₁ by rw [← hr_D₁]; rfl]
      exact (map_ne_zero_iff _ hφBR_inj).mpr hD₁_nz
    exact hφR_m₀_nz ((show qExpToFun (QExpansion.map φR m₀.1) j₀ = _ by cases j₀ <;> rfl).symm.trans
      ((mul_eq_zero.mp hrel_q).resolve_left hφD₁_nz))
  · intro v
    let t := v_gen v; let tbar : B := Ideal.Quotient.mk q t
    choose n₂ s₂ hs₂_nz hs₂_eq using fun p : Fin d × Fin d ↦
      clear_den_frac B_R (b_L.repr (algebraMap B L tbar * b_L p.1) p.2)
    let D₂ : B_R := ∏ p : Fin d × Fin d, s₂ p
    have hD₂_nz : D₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ hs₂_nz p
    let C₂ : Fin d → Fin d → B_R := fun i j ↦ n₂ (i, j) * ∏ p ∈ Finset.univ.erase (i, j), s₂ p
    have hact_B : ∀ i : Fin d, iBR_B D₂ * (tbar * b_num i) = ∑ j, iBR_B (C₂ i j) * b_num j := fun i ↦ by
      apply IsFractionRing.injective B L; rw [map_mul, map_mul, map_sum]
      rw [show algebraMap B L (iBR_B D₂) = iEL (algebraMap B_R E D₂) by simp [iEL, IsFractionRing.lift_algebraMap]]
      have h2 : iEL (algebraMap B_R E D₂) * (algebraMap B L tbar * algebraMap B L (b_num i)) =
          ∑ j, algebraMap B_R E D₂ • ((b_L.repr (algebraMap B L tbar * b_L i)) j • b_L j) := by
        rw [← Finset.smul_sum, b_L.sum_repr, hb_L_eq i]; rfl
      refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [hb_L_eq j, smul_smul]
      have hmul : algebraMap B_R E D₂ * b_L.repr (algebraMap B L tbar * b_L i) j = algebraMap B_R E (C₂ i j) := by
        dsimp only [D₂, C₂]
        have hs' : b_L.repr (algebraMap B L tbar * b_L i) j =
            algebraMap B_R E (n₂ (i, j)) / algebraMap B_R E (s₂ (i, j)) := hs₂_eq (i, j)
        rw [hs', (Finset.mul_prod_erase Finset.univ s₂ (Finset.mem_univ (i, j))).symm]
        simp only [map_mul]
        field_simp [(map_ne_zero_iff _ (IsFractionRing.injective B_R E)).mpr (hs₂_nz (i, j))]
      have hw' : algebraMap E L (algebraMap B_R E (C₂ i j)) = algebraMap B L (iBR_B (C₂ i j)) :=
        IsFractionRing.lift_algebraMap _ _
      rw [hmul, Algebra.smul_def, hw', ← (algebraMap B L).map_mul]
    have hdual_L : ∀ j : Fin d,
        algebraMap B_R E D₂ • (algebraMap B L tbar * b' j) = ∑ i, algebraMap B_R E (C₂ i j) • b' i := fun j ↦ by
      rw [← b'.sum_repr (algebraMap B_R E D₂ • (algebraMap B L tbar * b' j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
      have hB_L : iEL (algebraMap B_R E D₂) * (algebraMap B L tbar * b_L i) =
          ∑ k, algebraMap B_R E (C₂ i k) • b_L k := by
        have h0 := congrArg (algebraMap B L) (hact_B i); rw [map_mul, map_mul, map_sum] at h0
        rw [show algebraMap B L (iBR_B D₂) = iEL (algebraMap B_R E D₂) by
          simp [iEL, IsFractionRing.lift_algebraMap], ← hb_L_eq i] at h0
        refine h0.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        have hk' : algebraMap E L (algebraMap B_R E (C₂ i k)) = algebraMap B L (iBR_B (C₂ i k)) :=
          IsFractionRing.lift_algebraMap _ _
        rw [map_mul, ← hb_L_eq k, Algebra.smul_def, hk']
      have h_rearr : (algebraMap B_R E D₂ • (algebraMap B L tbar * b' j)) * b_L i =
          b' j * (iEL (algebraMap B_R E D₂) * (algebraMap B L tbar * b_L i)) := by
        rw [Algebra.smul_def]; change (iEL (algebraMap B_R E D₂) * (algebraMap B L tbar * b' j)) * b_L i = _; ring
      rw [h_rearr, hB_L, Finset.mul_sum, map_sum]; simp only [mul_smul_comm, map_smul]
      rw [Finset.sum_eq_single j]
      · simp [b']
      · intro k _ hkj; simp [b', hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    obtain ⟨r_D₂, hr_D₂⟩ := Ideal.Quotient.mk_surjective D₂
    choose r_C₂ hr_C₂ using fun i j ↦ Ideal.Quotient.mk_surjective (C₂ i j)
    have hφ_hecke : ∀ m : M,
        heckeQ k 𝔫 ((Units.map φR.toMonoidHom).comp ψ) (primeIdeal0 v.1) (QExpansion.map φR m.1) =
          QExpansion.map φR (t • m).1 := fun m ↦ by rw [← heckeQ_map, ← hv_gen v m]
    have hLHS : φBR D₂ • heckeQ k 𝔫 ((Units.map φR.toMonoidHom).comp ψ) (primeIdeal0 v.1) c =
        ∑ i, φL (b' i) • (∑ j, φBR (C₂ i j) • QExpansion.map φR (bAct (b_num j)).1) := by
      have hhecke_sum : heckeQ k 𝔫 ((Units.map φR.toMonoidHom).comp ψ) (primeIdeal0 v.1) c =
          ∑ i, φL (b' i) • QExpansion.map φR (t • bAct (b_num i)).1 := by simp only [c, map_sum, map_smul, hφ_hecke]
      rw [hhecke_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm]; congr 1
      have hact_M : r_D₂ • (t • bAct (b_num i)) = ∑ j, r_C₂ i j • bAct (b_num j) := by
        have h0 : bAct (iBR_B D₂ * (tbar * b_num i)) = r_D₂ • (t • bAct (b_num i)) := by
          rw [← hr_D₂, hbAct_smul, hbAct_mul]
        have h1 : bAct (∑ j, iBR_B (C₂ i j) * b_num j) = ∑ j, r_C₂ i j • bAct (b_num j) := by
          clear hact_B
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; rw [← map_zero (Ideal.Quotient.mk q), hbAct_mk, zero_smul]
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, hbAct_add, ← hr_C₂ i j, hbAct_smul, ih]
        exact h0.symm.trans ((congrArg bAct (hact_B i)).trans h1)
      have h0 := congrArg (fun m : M ↦ QExpansion.map φR m.1) hact_M
      have hl_map : QExpansion.map φR (r_D₂ • (t • bAct (b_num i))).1 =
          φBR D₂ • QExpansion.map φR (t • bAct (b_num i)).1 := by
        rw [show (r_D₂ • (t • bAct (b_num i))).1 = r_D₂ • (t • bAct (b_num i)).1 from rfl,
          qExpToFun_map_smul, ← hr_D₂]; rfl
      have hr_map : QExpansion.map φR (∑ j, r_C₂ i j • bAct (b_num j)).1 =
          ∑ j, φBR (C₂ i j) • QExpansion.map φR (bAct (b_num j)).1 := by
        rw [Submodule.coe_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (r_C₂ i j • bAct (b_num j)).1 = r_C₂ i j • (bAct (b_num j)).1 from rfl,
          qExpToFun_map_smul, ← hr_C₂ i j]; rfl
      exact hl_map.symm.trans (h0.trans hr_map)
    have hRHS : φBR D₂ • (φq t • c) =
        ∑ j, (∑ i, φL (b' i) * φBR (C₂ i j)) • QExpansion.map φR (bAct (b_num j)).1 := by
      simp only [c, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, smul_smul]
      have hdual_K := congrArg φL_alg (hdual_L j); simp only [map_smul, map_mul, map_sum] at hdual_K
      have hL1 : φL_alg (algebraMap B L tbar) = φq t := by
        change φL (algebraMap B L (Ideal.Quotient.mk q t)) = φq t
        rw [IsFractionRing.lift_algebraMap]; exact Ideal.Quotient.lift_mk _ _ _
      have hE_smul : ∀ (a : B_R) (x : K'), (algebraMap B_R E a) • x = φBR a * x := fun a x ↦ by
        change φE (algebraMap B_R E a) * x = φBR a * x; simp [φE]
      rw [hE_smul, hL1] at hdual_K; simp only [hE_smul] at hdual_K
      have h_eq : φBR D₂ * (φq t * φL (b' j)) = ∑ i, φL (b' i) * φBR (C₂ i j) := by
        change φBR D₂ * (φq t * φL_alg (b' j)) = ∑ i, φL_alg (b' i) * φBR (C₂ i j)
        rw [hdual_K]; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [mul_assoc, h_eq, Finset.sum_smul]
    have hswap : (∑ i, φL (b' i) • ∑ j, φBR (C₂ i j) • QExpansion.map φR (bAct (b_num j)).1) =
        ∑ j, (∑ i, φL (b' i) * φBR (C₂ i j)) • QExpansion.map φR (bAct (b_num j)).1 := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    exact smul_right_injective _ ((map_ne_zero_iff _ hφBR_inj).mpr hD₂_nz)
      (hLHS.trans (hswap.trans hRHS.symm))

end Lib.HilbertModularForms
