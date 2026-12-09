module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Newforms.GaloisDescentCard
import Lib.HilbertModularForms.Newforms.GaloisDescentSpan
import Lib.HilbertModularForms.Newforms.HeckeCommAlgebra
import Lib.HilbertModularForms.Newforms.MinimalPrimeAnnihilator
import Lib.HilbertModularForms.Newforms.PrimeUnderBotCore
import Lib.HilbertModularForms.Newforms.PrimeUnderBotEigenform
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lifting Hecke-algebra homomorphisms to complex cuspidal eigenforms

Combines `GaloisDescentSpan` and `PrimeUnderBotEigenform` to establish
`exists_qExp_eigenform_of_heckeAlgHom` and `exists_eigenform_of_heckeAlgHom`, realizing
`HilbertNewformProp.exists_eigenform_of_heckeAlgHom` (`Interface/HilbertNewforms.lean`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Cardinal

namespace Lib.HilbertModularForms

private lemma exists_finset_cusp_basis (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ (J : Finset (QExpIndex F)) (v : J → QExpansion F ℤ), (∀ j, v j ∈ integralCuspQExp P k (K1 𝔫)) ∧
      ∀ {A : Type} [CommRing A], ∀ c ∈ cuspFormsOver P k (K1 𝔫) A,
        c = ∑ j : J, qExpToFun c j.1 • QExpansion.map (Int.castRingHom A) (v j) := by
  classical
  let eQ := qExpToFun (F := F) (A := ℤ); let Lc : Submodule ℤ (QExpIndex F → ℤ) := (integralCuspQExp P k (K1 𝔫)).toIntSubmodule.map eQ.toLinearMap
  have : Module.Finite ℤ (integralCuspQExp P k (K1 𝔫)).toIntSubmodule := instModuleFinite_integralCuspQExp P k 𝔫; have : Module.Finite ℤ Lc := Module.Finite.map _ _
  have hsat : ∀ (n : ℤ) (x : QExpIndex F → ℤ), n ≠ 0 → n • x ∈ Lc → x ∈ Lc := fun n x hn hnx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hnx; have heq : n • eQ.symm x = y := eQ.injective (by rw [map_zsmul, eQ.apply_symm_apply, ← hyx]; rfl)
    have hnc : (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) (eQ.symm x) ∈ qExpImage P k (CuspForms k (K1 𝔫)) :=
      (show (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) (eQ.symm x) = QExpansion.map (Int.castRingHom ℂ) (n • eQ.symm x) by rw [map_zsmul]; ext <;> simp [zsmul_eq_mul]) ▸ (heq ▸ hy)
    exact Submodule.mem_map.mpr ⟨eQ.symm x, by change QExpansion.map (Int.castRingHom ℂ) (eQ.symm x) ∈ qExpImage P k (CuspForms k (K1 𝔫)); simpa [smul_smul, Int.cast_ne_zero.mpr hn] using (qExpImage P k (CuspForms k (K1 𝔫))).smul_mem (n : ℂ)⁻¹ hnc, eQ.apply_symm_apply x⟩
  obtain ⟨J, pL, hpL⟩ := exists_finset_saturated_retraction Lc hsat
  let eL : (integralCuspQExp P k (K1 𝔫)).toIntSubmodule ≃ₗ[ℤ] Lc := LinearEquiv.ofBijective
    ⟨⟨fun x ↦ ⟨eQ x.1, Submodule.mem_map_of_mem x.2⟩, fun _ _ ↦ Subtype.ext (eQ.map_add _ _)⟩, fun _ _ ↦ Subtype.ext (eQ.map_smul _ _)⟩
    ⟨fun _ _ h ↦ Subtype.ext (eQ.injective (congrArg Subtype.val h)), fun ⟨_, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let p := eL.symm.toLinearMap.comp pL; refine ⟨J, fun j ↦ (p (Pi.single j (1 : ℤ))).1, fun j ↦ (p (Pi.single j (1 : ℤ))).2, fun {A} _ c hc ↦ ?_⟩
  induction hc using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨x, hx, rfl⟩; have hres : qExpRestrict (F := F) (A := ℤ) J x = ∑ j : J, qExpToFun x j.1 • Pi.single j (1 : ℤ) := by ext t; simp [qExpRestrict, Finset.sum_apply, Pi.single_apply]
    have hp_eq := congrArg Subtype.val (show p (qExpRestrict (F := F) (A := ℤ) J x) = ⟨x, hx⟩ by change eL.symm (pL (fun j ↦ (eL ⟨x, hx⟩).1 j.1)) = ⟨x, hx⟩; rw [hpL (eL ⟨x, hx⟩), eL.symm_apply_apply])
    rw [hres, map_sum, Submodule.coe_sum] at hp_eq; simp_rw [map_smul, Submodule.coe_smul_of_tower] at hp_eq
    (conv_lhs => rw [← hp_eq]); rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_zsmul, ← Int.cast_smul_eq_zsmul A]; congr 1; cases j.1 <;> rfl
  | zero => simp
  | add _ _ _ _ h₁ h₂ => (conv_lhs => rw [h₁, h₂]); rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, Pi.add_apply, add_smul]
  | smul _ _ _ hx => (conv_lhs => rw [hx]); rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
private lemma exists_prime_under_bot_le {O 𝕋 : Type} [CommRing O] [IsDomain O] [CommRing 𝕋] [Algebra O 𝕋]
    [Module.IsTorsionFree O 𝕋] (𝔭 : Ideal 𝕋) (h𝔭 : 𝔭.IsPrime) :
    ∃ q : Ideal 𝕋, q.IsPrime ∧ q ≤ 𝔭 ∧ q.comap (algebraMap O 𝕋) = ⊥ := by
  let A := Localization.AtPrime 𝔭
  have hinj : Function.Injective (algebraMap O A) := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    rw [IsScalarTower.algebraMap_apply O 𝕋 A] at ha; obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl A).mp (ha.trans (map_zero _).symm)
    exact (smul_eq_zero_iff_left (fun h ↦ s.2 (h ▸ 𝔭.zero_mem) : (s : 𝕋) ≠ 0)).mp (by simpa [Algebra.smul_def, mul_comm] using hs)
  let S : Submonoid A := Submonoid.map (algebraMap O A) (nonZeroDivisors O)
  have h0S : (0 : A) ∉ S := fun ⟨a, ha, ha0⟩ ↦ nonZeroDivisors.ne_zero ha (hinj (ha0.trans (map_zero _).symm))
  have : Nontrivial (Localization S) := ⟨⟨1, 0, fun h ↦ by
    rw [← map_one (algebraMap A (Localization S)), ← map_zero (algebraMap A (Localization S))] at h
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h; exact h0S ((by simpa using hs : (s : A) = 0) ▸ s.2)⟩⟩
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Localization S); let Q : Ideal A := 𝔪.comap (algebraMap A (Localization S))
  refine ⟨Q.comap (algebraMap 𝕋 A), (h𝔪.isPrime.comap _).comap _, fun x hx ↦ by
    by_contra hx_not; exact (h𝔪.isPrime.comap _).ne_top (Ideal.eq_top_of_isUnit_mem Q hx (IsLocalization.map_units A (⟨x, hx_not⟩ : 𝔭.primeCompl))),
    eq_bot_iff.mpr fun a ha ↦ by
      by_contra ha0; have ha1 : algebraMap A (Localization S) (algebraMap O A a) ∈ 𝔪 := by rw [IsScalarTower.algebraMap_apply O 𝕋 A]; exact ha
      exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 ha1 (IsLocalization.map_units (Localization S) (⟨algebraMap O A a, ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩⟩ : S)))⟩
private lemma exists_residue_hom_over (B O_L : Type) [CommRing B] [IsDomain B] [CommRing O_L] [Algebra B O_L] (hOL_intB : Algebra.IsIntegral B O_L) (φB : B →+* ℂ) (𝔓 : Ideal O_L) [𝔓.IsMaximal] (h𝔓_over : 𝔓.comap (algebraMap B O_L) = RingHom.ker φB) (O' : Type) [CommRing O'] [IsLocalRing O'] (iOLO' : O_L →+* O') (e_res : (O_L ⧸ 𝔓) ≃+* (O' ⧸ IsLocalRing.maximalIdeal O')) (he_res : ∀ x : O_L, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O') (iOLO' x) = e_res (Ideal.Quotient.mk 𝔓 x)) : ∃ π : O' →+* ℂ, π.comp (iOLO'.comp (algebraMap B O_L)) = φB := by
  let 𝔭B : Ideal B := RingHom.ker φB; have : 𝔭B.IsPrime := RingHom.ker_isPrime φB
  have : IsDomain (B ⧸ 𝔭B) := Ideal.Quotient.isDomain 𝔭B; have : Field (O_L ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  let φkB : (B ⧸ 𝔭B) →+* ℂ := Ideal.Quotient.lift 𝔭B φB fun _ h ↦ h
  let jkBL : (B ⧸ 𝔭B) →+* (O_L ⧸ 𝔓) := Ideal.Quotient.lift 𝔭B ((Ideal.Quotient.mk 𝔓).comp (algebraMap B O_L)) fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by change b ∈ RingHom.ker φB at hb; rw [← h𝔓_over] at hb; exact hb)
  have hφkB_inj : Function.Injective φkB := (injective_iff_map_eq_zero φkB).mpr fun x hx ↦ by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hjkBL_inj : Function.Injective jkBL := (injective_iff_map_eq_zero jkBL).mpr fun x hx ↦ by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; exact Ideal.Quotient.eq_zero_iff_mem.mpr (show b ∈ RingHom.ker φB from h𝔓_over ▸ (Ideal.Quotient.eq_zero_iff_mem.mp hx : algebraMap B O_L b ∈ 𝔓))
  let : Algebra (B ⧸ 𝔭B) (O_L ⧸ 𝔓) := jkBL.toAlgebra; let : Algebra (B ⧸ 𝔭B) ℂ := φkB.toAlgebra
  have : Module.IsTorsionFree (B ⧸ 𝔭B) (O_L ⧸ 𝔓) := Module.IsTorsionFree.of_smul_eq_zero fun {r x} hrx ↦ (mul_eq_zero.mp (Algebra.smul_def r x ▸ hrx)).imp_left fun h ↦ hjkBL_inj (h.trans (map_zero _).symm)
  have : Module.IsTorsionFree (B ⧸ 𝔭B) ℂ := Module.IsTorsionFree.of_smul_eq_zero fun {r x} hrx ↦ (mul_eq_zero.mp (Algebra.smul_def r x ▸ hrx)).imp_left fun h ↦ hφkB_inj (h.trans (map_zero _).symm)
  have : Algebra.IsAlgebraic (B ⧸ 𝔭B) (O_L ⧸ 𝔓) := ⟨fun x ↦ by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨p, hp_mon, hp_ev⟩ := hOL_intB.isIntegral y; refine IsIntegral.isAlgebraic ⟨p.map (Ideal.Quotient.mk 𝔭B), hp_mon.map _, ?_⟩; rw [Polynomial.eval₂_map]; exact (Polynomial.hom_eval₂ p (algebraMap B O_L) (Ideal.Quotient.mk 𝔓) y).symm.trans (by rw [show Polynomial.eval₂ (algebraMap B O_L) y p = 0 from hp_ev, map_zero])⟩
  let ψkL : (O_L ⧸ 𝔓) →ₐ[B ⧸ 𝔭B] ℂ := IsAlgClosed.lift
  refine ⟨ψkL.toRingHom.comp (e_res.symm.toRingHom.comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O'))), RingHom.ext fun b ↦ ?_⟩; change ψkL (e_res.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O') (iOLO' (algebraMap B O_L b)))) = φB b; rw [he_res (algebraMap B O_L b), e_res.symm_apply_apply]; exact ψkL.commutes (Ideal.Quotient.mk 𝔭B b)
private lemma exists_local_dvr_over (O B : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing B] [IsDomain B] (iOB : O →+* B) (hOB : Function.Injective iOB) (hfinB : @Module.Finite O B _ _ iOB.toAlgebra.toModule)
    (φO : O →+* ℂ) (hkerO : RingHom.ker φO = IsLocalRing.maximalIdeal O) (φB : B →+* ℂ) (hφBO : φB.comp iOB = φO) :
    let L := FractionRing B
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (j : O' →+* L) (π : O' →+* ℂ) (iBO' : B →+* O'),
      Function.Injective j ∧ j.comp iBO' = algebraMap B L ∧ π.comp iBO' = φB ∧
        (∀ x : L, (∃ p : Polynomial O, p.Monic ∧ Polynomial.eval₂ ((algebraMap B L).comp iOB) x p = 0) → x ∈ Set.range j) := by
  intro L; let : Algebra O B := iOB.toAlgebra; let K := FractionRing O; let iOL : O →+* L := (algebraMap B L).comp iOB
  have hiOL : Function.Injective iOL := (IsFractionRing.injective B L).comp hOB; let : Algebra K L := (IsFractionRing.lift hiOL).toAlgebra
  have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun x ↦ (IsScalarTower.algebraMap_apply O B L x).trans (IsFractionRing.lift_algebraMap hiOL x).symm
  have hfinKL : FiniteDimensional K L := fractionRing_finite_of_finite O B iOB hOB hfinB
  have : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (IsFractionRing.injective O K (by simpa [map_natCast] using h))⟩
  have : Algebra.IsSeparable K L := inferInstance; let O_L := integralClosure O L; have : IsDedekindDomain O_L := IsIntegralClosure.isDedekindDomain O K L O_L
  have hB_mem : ∀ b : B, algebraMap B L b ∈ O_L := fun b ↦ ((Algebra.IsIntegral.of_finite O B).isIntegral b).map (IsScalarTower.toAlgHom O B L)
  let iBOL : B →+* O_L := { toFun := fun b ↦ ⟨algebraMap B L b, hB_mem b⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _), map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let : Algebra B O_L := iBOL.toAlgebra; have : IsScalarTower O B O_L := IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply O B L x)
  have : FaithfulSMul B O_L := (faithfulSMul_iff_algebraMap_injective B O_L).mpr fun x y h ↦ IsFractionRing.injective B L (congrArg Subtype.val h)
  have hOL_intB : Algebra.IsIntegral B O_L := ⟨fun x ↦ (integralClosure.isIntegral x).tower_top⟩
  let 𝔭B : Ideal B := RingHom.ker φB; have : 𝔭B.IsPrime := RingHom.ker_isPrime φB
  obtain ⟨𝔓, -, h𝔓_prime, h𝔓_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := B) (S := O_L) 𝔭B ⊥ (by simp)
  have h𝔓_ne : 𝔓 ≠ ⊥ := fun h0 ↦ IsDiscreteValuationRing.not_a_field O <| by
    have h1 : 𝔭B = ⊥ := by rw [← h𝔓_over, h0]; exact Ideal.under_bot B O_L
    rw [← hkerO]; refine eq_bot_iff.mpr fun a ha ↦ hOB ?_
    have haB : iOB a ∈ 𝔭B := by change φB (iOB a) = 0; rw [← RingHom.comp_apply, hφBO]; exact ha
    rw [h1] at haB; exact haB.trans (map_zero _).symm
  have h𝔓_max : 𝔓.IsMaximal := h𝔓_prime.isMaximal h𝔓_ne; let O' := Localization.AtPrime 𝔓
  have hDVR : IsDiscreteValuationRing O' := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O_L h𝔓_ne O'
  have hj_u : ∀ s : 𝔓.primeCompl, IsUnit (O_L.val.toRingHom s.1) := fun s ↦ isUnit_iff_ne_zero.mpr fun hs ↦ s.2 (by have h0 : s.1 = 0 := Subtype.ext (show (s.1 : L) = 0 from hs); rw [h0]; exact 𝔓.zero_mem)
  let j : O' →+* L := IsLocalization.lift (M := 𝔓.primeCompl) (S := O') (g := O_L.val.toRingHom) hj_u
  have hj_inj : Function.Injective j := (injective_iff_map_eq_zero j).mpr fun x hx ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl x
    have hmk : j (IsLocalization.mk' O' a s) * (s.1 : L) = (a : L) := by
      change j (IsLocalization.mk' O' a s) * O_L.val.toRingHom s.1 = O_L.val.toRingHom a
      rw [← IsLocalization.lift_eq (S := O') hj_u s.1, ← map_mul, mul_comm, IsLocalization.mk'_spec' O' a s]; exact IsLocalization.lift_eq (S := O') hj_u a
    rw [hx, zero_mul] at hmk; simp [(Subtype.ext hmk.symm : a = 0)]
  let e_res := IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔓 O'
  obtain ⟨π, hπ⟩ := exists_residue_hom_over B O_L hOL_intB φB 𝔓 h𝔓_over O' (algebraMap O_L O') e_res.toRingEquiv (fun x ↦ (e_res.commutes x).symm)
  exact ⟨O', inferInstance, inferInstance, hDVR, j, π, (algebraMap O_L O').comp iBOL, hj_inj, by ext b; simp [j, iBOL], hπ, fun x hx ↦ ⟨algebraMap O_L O' ⟨x, hx⟩, IsLocalization.lift_eq (S := O') _ _⟩⟩
private lemma clear_den_dvr_fin {O' L : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field L]
    (j : O' →+* L) (hj : Function.Injective j) (hfrac : ∀ x : L, ∃ n d : O', d ≠ 0 ∧ j d * x = j n)
    {κ : Type*} [Fintype κ] [Nonempty κ] (f : κ → L) (hf : f ≠ 0) :
    ∃ (u : Lˣ) (a : κ → O'), (∀ i, j (a i) = (u : L) * f i) ∧ ∃ i₀, IsUnit (a i₀) := by
  classical
  choose n d hd_ne hnd using fun i ↦ hfrac (f i); let D : O' := ∏ i, d i; have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
  let b : κ → O' := fun i ↦ n i * ∏ k ∈ Finset.univ.erase i, d k
  have hb_eq : ∀ i, j (b i) = j D * f i := fun i ↦ by dsimp only [b, D]; rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), map_mul, map_mul, mul_assoc, mul_left_comm (j (d i)), hnd i, mul_comm (j (n i))]
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hf; have hbi₁ : b i₁ ≠ 0 := fun h0 ↦ (by have h1 := hb_eq i₁; rw [h0, map_zero, zero_eq_mul] at h1; exact h1.elim (fun h ↦ hD_ne (hj (h.trans (map_zero _).symm))) hi₁)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'; have he : ∀ i : κ, b i ≠ 0 → ∃ (e : ℕ) (u : O'ˣ), b i = (u : O') * ϖ ^ e := fun i hi ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hϖ
  let exp : κ → ℕ := fun i ↦ if h : b i ≠ 0 then (he i h).choose else 0
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image (Finset.univ.filter (fun i ↦ b i ≠ 0)) exp ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi₁⟩⟩
  have hbi₀ : b i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2; let e₀ := exp i₀
  have hdvd : ∀ i, ϖ ^ e₀ ∣ b i := fun i ↦ by
    by_cases hbi : b i = 0; · rw [hbi]; exact dvd_zero _
    · obtain ⟨u, hu⟩ := (he i hbi).choose_spec; have hu' : b i = (u : O') * ϖ ^ exp i := by dsimp only [exp]; simp [hbi]; exact hu
      rw [hu', ← Nat.add_sub_of_le (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩)), pow_add]; exact ⟨(u : O') * ϖ ^ (exp i - e₀), by ring⟩
  choose a ha using hdvd; have hϖ0 : j (ϖ ^ e₀) ≠ 0 := fun h ↦ pow_ne_zero e₀ hϖ.ne_zero (hj (h.trans (map_zero _).symm))
  refine ⟨Units.mk0 (j D / j (ϖ ^ e₀)) (div_ne_zero (fun h ↦ hD_ne (hj (h.trans (map_zero _).symm))) hϖ0), a, fun i ↦ ?_, i₀, ?_⟩
  · have ha_j : j (b i) = j (ϖ ^ e₀) * j (a i) := by rw [← map_mul, ← ha i]
    change j (a i) = (j D / j (ϖ ^ e₀)) * f i; rw [div_mul_eq_mul_div, ← hb_eq i, ha_j, mul_div_cancel_left₀ _ hϖ0]
  · obtain ⟨u₀, hu₀⟩ := (he i₀ hbi₀).choose_spec; have hu₀' : b i₀ = (u₀ : O') * ϖ ^ e₀ := by dsimp only [e₀, exp]; simp [hbi₀]; exact hu₀
    rw [mul_left_cancel₀ (pow_ne_zero e₀ hϖ.ne_zero) ((ha i₀).symm.trans (hu₀'.trans (mul_comm _ _)))]; exact u₀.isUnit
private lemma galois_descent_eval_mem {K₀ L : Type} [Field K₀] [Field L] [CharZero L] (hK₀ : #K₀ ≤ ℵ₀) (hL : #L ≤ Cardinal.continuum)
    {O' : Type} [CommRing O'] (j : O' →+* L) (π : O' →+* ℂ) (iKO' : K₀ →+* O') (π₀ : K₀ →+* ℂ) (hπ₀ : π.comp iKO' = π₀)
    (hj_inj : Function.Injective j) {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (v : Fin n → O')
    (hmem : ∀ ι : L →+* ℂ, ι.comp (j.comp iKO') = π₀ → (fun k ↦ ι (j (v k))) ∈ U) : (fun k ↦ π (v k)) ∈ U := by
  let : Algebra K₀ ℂ := π₀.toAlgebra; obtain ⟨ι₀, hι₀⟩ := exists_ringHom_field_extending hK₀ hL (j.comp iKO') π₀
  let V : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ { u | ∃ ι : L →+* ℂ, ι.comp (j.comp iKO') = π₀ ∧ u = fun k ↦ ι (j (v k)) }
  have hVU : V ≤ U := Submodule.span_le.mpr (by rintro _ ⟨ι, hι, rfl⟩; exact hmem ι hι)
  have hV_aut : ∀ σ : ℂ ≃ₐ[K₀] ℂ, ∀ u ∈ V, (fun k ↦ σ (u k)) ∈ V := fun σ u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨ι, hι, rfl⟩; refine Submodule.subset_span ⟨σ.toRingHom.comp ι, RingHom.ext fun x ↦ ?_, rfl⟩; change σ ((ι.comp (j.comp iKO')) x) = π₀ x; rw [hι]; exact σ.commutes x
    | zero => exact (funext fun k ↦ map_zero σ) ▸ V.zero_mem
    | add _ _ _ _ hx hy => exact (funext fun k ↦ map_add σ _ _) ▸ V.add_mem hx hy
    | smul a _ _ hx => exact (funext fun k ↦ map_mul σ _ _) ▸ V.smul_mem (σ a) hx
  let dotC : (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) :=
    { toFun := fun w ↦
        { toFun := fun u ↦ ∑ i, w i * u i, map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring },
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ LinearMap.ext fun u ↦ by change ∑ i, (c * w i) * u i = c * ∑ i, w i * u i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hdot_surj : Function.Surjective dotC := fun f ↦ ⟨fun i ↦ f (Pi.single i 1), LinearMap.ext fun u ↦ by
    have hu : u = ∑ i, u i • Pi.single i (1 : ℂ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
    (conv_rhs => rw [hu, map_sum]); simp only [map_smul, smul_eq_mul]; change ∑ i, f (Pi.single i 1) * u i = ∑ i, u i * f (Pi.single i 1); exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  let W : Submodule ℂ (Fin n → ℂ) := V.dualAnnihilator.comap dotC
  have hW_aut : ∀ σ : ℂ ≃ₐ[K₀] ℂ, ∀ w ∈ W, (fun k ↦ σ (w k)) ∈ W := fun σ w hw ↦ by
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hw ⊢; intro u hu; have h0 := congrArg σ (hw _ (hV_aut σ.symm u hu)); rw [map_zero] at h0
    change ∑ k, σ (w k) * u k = 0; rw [← h0]; change _ = σ (∑ k, w k * σ.symm (u k)); rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, σ.apply_symm_apply]
  have hW_eq := galois_descent_span hK₀ W hW_aut
  have hw_mem : (fun k ↦ π (v k)) ∈ V.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]; intro f hf; obtain ⟨w, rfl⟩ := hdot_surj f; change w ∈ W at hf; rw [hW_eq] at hf
    induction hf using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨w₀, hw₀, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hw₀
      have h0 : ∑ k, π₀ (w₀ k) * ι₀ (j (v k)) = 0 := hw₀ _ (Submodule.subset_span ⟨ι₀, hι₀, rfl⟩)
      have hι₀_sum : ι₀ (j (∑ k, iKO' (w₀ k) * v k)) = 0 := by rw [map_sum, map_sum]; convert h0 using 2 with k; rw [map_mul, map_mul, show ι₀ (j (iKO' (w₀ k))) = π₀ (w₀ k) from RingHom.congr_fun hι₀ (w₀ k)]
      have hπ_sum := congrArg π (hj_inj (ι₀.injective (hι₀_sum.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      rw [map_sum, map_zero] at hπ_sum; change ∑ k, π₀ (w₀ k) * π (v k) = 0; convert hπ_sum using 2 with k; rw [map_mul, show π (iKO' (w₀ k)) = π₀ (w₀ k) from RingHom.congr_fun hπ₀ (w₀ k)]
    | zero => simp | add _ _ _ _ hx hy => change (dotC (_ + _)) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a _ _ hx => change (dotC (a • _)) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]
  rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at hw_mem; exact hVU hw_mem
private lemma card_fractionRing_le_continuum (O B : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing B] [IsDomain B] (iOB : O →+* B) (hfinB : @Module.Finite O B _ _ iOB.toAlgebra.toModule) (φO : O →+* ℂ) (hkerO : RingHom.ker φO = IsLocalRing.maximalIdeal O) : #(FractionRing B) ≤ Cardinal.continuum := by
  let : Algebra O B := iOB.toAlgebra; obtain ⟨nB, gB, hgB⟩ := hfinB.exists_fin'
  have hpow_O : ∀ m : ℕ, #(Fin m → O) ≤ Cardinal.continuum := Nat.rec (by simpa using Cardinal.one_lt_aleph0.le.trans Cardinal.aleph0_lt_continuum.le) fun m ih ↦ (Cardinal.mk_le_of_surjective (show Function.Surjective (fun p : O × (Fin m → O) ↦ Fin.cons p.1 p.2) from fun f ↦ ⟨⟨f 0, Fin.tail f⟩, funext (Fin.cases rfl fun _ ↦ rfl)⟩)).trans (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]; exact (mul_le_mul' (card_dvr_le_continuum O φO hkerO) ih).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le))
  have hcard_B : #B ≤ Cardinal.continuum := (Cardinal.mk_le_of_surjective (fun w ↦ hgB w)).trans (hpow_O nB)
  refine (Cardinal.mk_le_of_surjective (show Function.Surjective (fun p : B × nonZeroDivisors B ↦ algebraMap B (FractionRing B) p.1 / algebraMap B (FractionRing B) p.2.1) from fun x ↦ by obtain ⟨a, b, hb, rfl⟩ := clear_den_frac B x; exact ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, rfl⟩)).trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]; exact (mul_le_mul' hcard_B (le_trans (Cardinal.mk_subtype_le _) hcard_B)).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le)
private lemma exists_rat_subring_hom_dvr {O B O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CommRing B] [IsDomain B] [CommRing O'] [CharZero (FractionRing B)] (iOB : O →+* B) (φO : O →+* ℂ) (hkerO : RingHom.ker φO = IsLocalRing.maximalIdeal O) (j : O' →+* FractionRing B) (hj_inj : Function.Injective j) (hj_int : ∀ x : FractionRing B, (∃ p : Polynomial O, p.Monic ∧ Polynomial.eval₂ ((algebraMap B (FractionRing B)).comp iOB) x p = 0) → x ∈ Set.range j) {Sχ : Set (FractionRing B)} (hSχ_fin : Sχ.Finite) (hSχ_int : ∀ x ∈ Sχ, IsIntegral ℚ x) : let K₀ := IntermediateField.adjoin ℚ Sχ; ∃ (iKO' : K₀ →+* O'), #K₀ ≤ ℵ₀ ∧ j.comp iKO' = K₀.val.toRingHom := by
  let L := FractionRing B
  have hrat_O : ∀ m : ℤ, m ≠ 0 → IsUnit (m : O) := fun m hm ↦ by rw [← IsLocalRing.notMem_maximalIdeal, ← hkerO, RingHom.mem_ker, map_intCast]; exact Int.cast_ne_zero.mpr hm
  have hQO_cast : ∀ q : ℚ, algebraMap O (FractionRing O) ((q.num : O) * ((hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).unit⁻¹ : Oˣ)) = (q : FractionRing O) := fun q ↦ by
    have hden : algebraMap O (FractionRing O) ((hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).unit⁻¹ : Oˣ) = (q.den : FractionRing O)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← Int.cast_natCast (q.den : ℕ), ← map_intCast (algebraMap O (FractionRing O)) (q.den : ℤ), ← map_mul, (hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).mul_val_inv, map_one])
    rw [map_mul, map_intCast, hden, ← div_eq_mul_inv, ← Rat.cast_def]
  let iQO : ℚ →+* O := { toFun := fun q ↦ (q.num : O) * ((hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).unit⁻¹ : Oˣ), map_one' := by simp, map_mul' := fun _ _ ↦ IsFractionRing.injective O (FractionRing O) (by simp only [map_mul, hQO_cast, Rat.cast_mul]), map_zero' := by simp, map_add' := fun _ _ ↦ IsFractionRing.injective O (FractionRing O) (by simp only [map_add, hQO_cast, Rat.cast_add]) }
  have hiQO_compat : ((algebraMap B L).comp iOB).comp iQO = algebraMap ℚ L := RingHom.ext fun q ↦ by
    have hden : ((algebraMap B L).comp iOB) ((hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).unit⁻¹ : Oˣ) = (q.den : L)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← Int.cast_natCast (q.den : ℕ), ← map_intCast ((algebraMap B L).comp iOB) (q.den : ℤ), ← map_mul, (hrat_O q.den (Int.natCast_ne_zero.mpr q.pos.ne')).mul_val_inv, map_one])
    change ((algebraMap B L).comp iOB) ((q.num : O) * _) = (q : L); rw [map_mul, map_intCast, hden, ← div_eq_mul_inv, ← Rat.cast_def]
  let K₀ := IntermediateField.adjoin ℚ Sχ; have : Finite Sχ := hSχ_fin.to_subtype
  have : FiniteDimensional ℚ ↥K₀ := IntermediateField.finiteDimensional_adjoin hSχ_int
  have hK₀_card : #K₀ ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ Sχ).trans (sup_le (sup_le Cardinal.mk_le_aleph0 (by have : Countable Sχ := hSχ_fin.countable; exact Cardinal.mk_le_aleph0)) le_rfl)
  choose iKO'_fun hiKO'_eq using fun x : K₀ ↦ hj_int (x : L) <| by
    obtain ⟨p, hp_mon, hp_ev⟩ := (Algebra.IsIntegral.of_finite ℚ K₀).isIntegral x; refine ⟨p.map iQO, hp_mon.map iQO, ?_⟩
    rw [Polynomial.eval₂_map, hiQO_compat]; exact (Polynomial.hom_eval₂ p (algebraMap ℚ K₀) (algebraMap K₀ L) x).symm.trans (by rw [show Polynomial.eval₂ (algebraMap ℚ K₀) x p = 0 from hp_ev, map_zero])
  let iKO' : K₀ →+* O' := { toFun := iKO'_fun, map_one' := hj_inj ((hiKO'_eq 1).trans (map_one _).symm), map_mul' := fun x y ↦ hj_inj ((hiKO'_eq (x * y)).trans (by rw [map_mul, hiKO'_eq x, hiKO'_eq y]; rfl)), map_zero' := hj_inj ((hiKO'_eq 0).trans (map_zero _).symm), map_add' := fun x y ↦ hj_inj ((hiKO'_eq (x + y)).trans (by rw [map_add, hiKO'_eq x, hiKO'_eq y]; rfl)) }
  exact ⟨iKO', hK₀_card, RingHom.ext fun x ↦ hiKO'_eq x⟩
private lemma linearMap_eq_of_basis_eq {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R M₁] [Module R M₂] {n : ℕ} (g : (Fin n → R) →ₗ[R] M₁) (hg : Function.Surjective g)
    (f₁ f₂ : M₁ →ₗ[R] M₂) (hf : ∀ i : Fin n, f₁ (g (Pi.single i 1)) = f₂ (g (Pi.single i 1))) : f₁ = f₂ :=
  LinearMap.ext fun m ↦ by
    obtain ⟨w, rfl⟩ := hg m
    have hw : w = ∑ i, w i • Pi.single i (1 : R) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]; exact congrArg (w i • ·) (hf i)

/-- Any ring homomorphism `φ : heckeAlgebraOn ... →+* ℂ` yields a nonzero simultaneous
`heckeQ`-eigenvector inside `qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φR.toMonoidHom).comp ψ))`. -/
theorem exists_qExp_eigenform_of_heckeAlgHom
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (O R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R)) [Module.Finite R M]
    (hMle : M ≤ cuspFormsOverChar P k 𝔫 R ψ)
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (φ : Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM →+* ℂ) :
    let φR : R →+* ℂ := φ.comp (algebraMap R _)
    let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map φR.toMonoidHom).comp ψ
    ∃ c ∈ qExpImage P k (CuspFormsChar k 𝔫 χ),
      c ≠ 0 ∧ ∀ v : S,
        heckeQ k 𝔫 χ (primeIdeal0 v.1) c = φ (heckeAlgGen k 𝔫 ψ S M hM v) • c := by
  classical
  intro φR χ; have _ := hk; let 𝕋₀ := Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM; let φO : O →+* ℂ := φ.comp (algebraMap O 𝕋₀)
  have hM_forms : M ≤ formsOver P k (K1 𝔫) R := hMle.trans ((cuspFormsOverChar_le_formsOverChar P k 𝔫 R ψ).trans (formsOverChar_le_formsOver P k 𝔫 R ψ))
  have hspan_mem : ∀ (τ : R →+* ℂ), Submodule.span ℂ ((QExpansion.map τ) '' (M : Set (QExpansion F R))) ≤ qExpImage P k (CuspFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp ψ)) := fun τ ↦
    Submodule.span_le.mpr (by rintro _ ⟨m, hm, rfl⟩; exact (Submodule.mem_iInf _).1 (hMle hm).2 τ)
  by_cases hker : RingHom.ker φO = ⊥
  · obtain ⟨c, hc_span, hc_ne, hc_eig⟩ := exists_qExp_eigenform_of_prime_under_bot F P k 𝔫 O R ψ S M hM_forms hM ℂ φ hker
    exact ⟨c, hspan_mem φR hc_span, hc_ne, hc_eig⟩
  · have hkerO : RingHom.ker φO = IsLocalRing.maximalIdeal O := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_isPrime φO).ne_top) ?_
      obtain ⟨a, ha_mem, ha_ne⟩ := (Submodule.ne_bot_iff _).mp hker; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      obtain ⟨n, u, hnu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_ne hϖ; rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
      exact (RingHom.ker_isPrime φO).mem_of_pow_mem n ((show (u⁻¹ : Oˣ).1 * a = ϖ ^ n by rw [hnu, ← mul_assoc, Units.inv_mul, one_mul]) ▸ (RingHom.ker φO).mul_mem_left _ ha_mem)
    let h𝕋₀ : CommRing 𝕋₀ := heckeAlgCommRing k 𝔫 ψ S M hM; let e : 𝕋₀ ≃ HeckeWrap 𝕋₀ := ⟨HeckeWrap.mk, HeckeWrap.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let 𝕋 := HeckeWrap 𝕋₀; let : CommRing 𝕋 := @Equiv.commRing 𝕋 𝕋₀ e.symm h𝕋₀; let eRing : 𝕋₀ ≃+* 𝕋 := { e with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let : Algebra R 𝕋 := (eRing.toRingHom.comp (algebraMap R 𝕋₀)).toAlgebra; let : Algebra O 𝕋 := ((algebraMap R 𝕋).comp (algebraMap O R)).toAlgebra
    have : IsScalarTower O R 𝕋 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; let : Module 𝕋 M := Module.compHom M eRing.symm.toRingHom
    have : IsScalarTower R 𝕋 M := ⟨fun r t m ↦ by change (algebraMap R 𝕋₀ r * t.val) • m = r • (t.val • m); refine (mul_smul _ _ _).trans ?_; change (algebraMap R (Module.End R M) r) (t.val • m) = r • (t.val • m); simp⟩
    have : Module.Finite R 𝕋 := by
      obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M; let emb : 𝕋 →ₗ[R] (Fin n → M) := ⟨⟨fun t i ↦ t.val.1 (g (Pi.single i 1)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hemb : Function.Injective emb := fun t₁ t₂ h ↦ by
        have h1 : t₁.val = t₂.val := Subtype.ext (linearMap_eq_of_basis_eq g hg t₁.val.1 t₂.val.1 fun i ↦ congrFun h i)
        cases t₁; cases t₂; congr 1
      have : IsNoetherianRing R := isNoetherian_of_tower O (inferInstance : IsNoetherian O R); exact Module.Finite.of_injective emb hemb
    have : Module.Finite O 𝕋 := Module.Finite.trans R 𝕋; have htfM : Module.IsTorsionFree O M := Module.IsTorsionFree.of_smul_eq_zero fun {a m} ham ↦ by
      by_cases ha : a = 0; · exact Or.inl ha
      · exact Or.inr <| Subtype.ext <| Prod.ext (funext fun 𝔪 ↦ (smul_eq_zero_iff_right ha).mp (congrArg (fun x : M ↦ x.1.1 𝔪) ham)) (funext fun cl ↦ (smul_eq_zero_iff_right ha).mp (congrArg (fun x : M ↦ x.1.2 cl) ham))
    have : Module.IsTorsionFree O 𝕋 := Module.IsTorsionFree.of_smul_eq_zero fun {a t} hat ↦ by
      by_cases ha : a = 0; · exact Or.inl ha
      · refine Or.inr (by have h1 : t.val = 0 := Subtype.ext (LinearMap.ext fun m ↦ (smul_eq_zero_iff_right ha).mp ((show (a • t) • m = a • (t • m) by rw [← algebraMap_smul R a t, smul_assoc, algebraMap_smul]).symm.trans (by rw [hat, zero_smul]))); cases t; congr 1)
    let φw : 𝕋 →+* ℂ := φ.comp eRing.symm.toRingHom; obtain ⟨q, hq_prime, hq_le, hq_bot⟩ := exists_prime_under_bot_le (O := O) (RingHom.ker φw) (RingHom.ker_isPrime φw)
    let B := 𝕋 ⧸ q; have : IsDomain B := Ideal.Quotient.isDomain q; let iOB : O →+* B := (Ideal.Quotient.mk q).comp (algebraMap O 𝕋)
    have hOB_inj : Function.Injective iOB := (injective_iff_map_eq_zero iOB).mpr fun a ha ↦
      Ideal.mem_bot.mp (hq_bot ▸ (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk q (algebraMap O 𝕋 a) = 0 from ha) : algebraMap O 𝕋 a ∈ q))
    have hfinB : @Module.Finite O B _ _ iOB.toAlgebra.toModule := by let : Algebra O B := iOB.toAlgebra; exact Module.Finite.of_surjective ({ toFun := Ideal.Quotient.mk q, map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun a t ↦ by dsimp; rw [Algebra.smul_def, map_mul]; rfl } : @LinearMap O O _ _ (RingHom.id O) 𝕋 B _ _ _ iOB.toAlgebra.toModule) Ideal.Quotient.mk_surjective
    let L := FractionRing B; let φq : 𝕋 →+* L := (algebraMap B L).comp (Ideal.Quotient.mk q)
    have hφq_bot : (RingHom.ker φq).comap (algebraMap O 𝕋) = ⊥ := eq_bot_iff.mpr fun a ha ↦
      hq_bot ▸ (Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective B L ((ha : φq (algebraMap O 𝕋 a) = 0).trans (map_zero _).symm)) : algebraMap O 𝕋 a ∈ q)
    let φRL : R →+* L := φq.comp (algebraMap R 𝕋); let φB : B →+* ℂ := Ideal.Quotient.lift q φw fun _ hx ↦ hq_le hx
    obtain ⟨cL, hcL_span, hcL_ne, hcL_eig⟩ := exists_qExp_eigenform_of_commRing F P k 𝔫 O R ψ S M hM_forms L 𝕋
      (fun t h ↦ by have h1 : t.val = 0 := Subtype.ext (LinearMap.ext h); cases t; congr 1) φq hφq_bot (fun v ↦ eRing (heckeAlgGen k 𝔫 ψ S M hM v)) (fun _ _ ↦ rfl)
    obtain ⟨O', _, _, _, j, π, iBO', hj_inj, hj_comp, hπ_comp, hj_int⟩ := exists_local_dvr_over O B iOB hOB_inj hfinB φO hkerO φB (RingHom.ext fun a ↦ congrArg φ (IsScalarTower.algebraMap_apply O R 𝕋₀ a).symm)
    have hfrac : ∀ x : L, ∃ n d : O', d ≠ 0 ∧ j d * x = j n := fun x ↦ by
      obtain ⟨n, d, hd, rfl⟩ := clear_den_frac B x; refine ⟨iBO' n, iBO' d, fun h0 ↦ hd (IsFractionRing.injective B L (by rw [← hj_comp, RingHom.comp_apply, h0, map_zero, map_zero])), ?_⟩
      rw [← RingHom.comp_apply j iBO', ← RingHom.comp_apply j iBO', hj_comp, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hd)]
    obtain ⟨Jc, vc, hvc_mem, hvc_rep⟩ := exists_finset_cusp_basis F P k 𝔫
    have hcL_cusp : cL ∈ cuspFormsOver P k (K1 𝔫) L := by
      refine Submodule.span_induction (p := fun y _ ↦ y ∈ cuspFormsOver P k (K1 𝔫) L) ?_ (cuspFormsOver P k (K1 𝔫) L).zero_mem (fun _ _ _ _ ↦ (cuspFormsOver P k (K1 𝔫) L).add_mem) (fun a _ _ hy ↦ (cuspFormsOver P k (K1 𝔫) L).smul_mem a hy) hcL_span
      rintro _ ⟨m, hm, rfl⟩; have hm' := cuspFormsOverChar_le_cuspFormsOver P k 𝔫 R ψ (hMle hm); clear hm
      induction hm' using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨x, hx, rfl⟩; rw [← QExpansion.map_comp, show φRL.comp (Int.castRingHom R) = Int.castRingHom L from RingHom.ext_int _ _]; exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simp | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [← QExpansion.mapSemilinear_apply φRL (r • x), (QExpansion.mapSemilinear φRL).map_smulₛₗ, QExpansion.mapSemilinear_apply]; exact Submodule.smul_mem _ (φRL r) hx
    have hcL_eq := hvc_rep cL hcL_cusp; have hJc_ne : Nonempty Jc := by by_contra hne; have : IsEmpty Jc := not_nonempty_iff.mp hne; exact hcL_ne (hcL_eq.trans (Fintype.sum_empty _))
    obtain ⟨uL, a, ha_eq, i₀, hi₀_unit⟩ := clear_den_dvr_fin j hj_inj hfrac (fun i : Jc ↦ qExpToFun cL i.1) (fun h0 ↦ hcL_ne (hcL_eq.trans (Finset.sum_eq_zero fun i _ ↦ by simp [congrFun h0 i])))
    let cO' : QExpansion F O' := ∑ i : Jc, a i • QExpansion.map (Int.castRingHom O') (vc i)
    have hcO'_map : QExpansion.map j cO' = (uL : L) • cL := by
      rw [map_sum]; trans ∑ i : Jc, ((uL : L) * qExpToFun cL i.1) • QExpansion.map (Int.castRingHom L) (vc i)
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← QExpansion.mapSemilinear_apply j, (QExpansion.mapSemilinear j).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show j.comp (Int.castRingHom O') = Int.castRingHom L from RingHom.ext_int _ _, ha_eq i]
      · (conv_rhs => rw [hcL_eq, Finset.smul_sum]); exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
    let cℂ : QExpansion F ℂ := QExpansion.map π cO'
    have hcℂ_ne : cℂ ≠ 0 := fun h0 ↦ by
      have ha₀_j : j (qExpToFun cO' i₀.1) = j (a i₀) := by
        have h1 := congrArg (fun d ↦ qExpToFun d i₀.1) hcO'_map
        rw [show qExpToFun (QExpansion.map j cO') i₀.1 = j (qExpToFun cO' i₀.1) by cases i₀.1 <;> rfl, show qExpToFun ((uL : L) • cL) i₀.1 = (uL : L) * qExpToFun cL i₀.1 by cases i₀.1 <;> rfl, ← ha_eq i₀] at h1; exact h1
      have hπ0 : π (a i₀) = 0 := by rw [← hj_inj ha₀_j]; have h1 := congrArg (fun d ↦ qExpToFun d i₀.1) h0; rw [show qExpToFun cℂ i₀.1 = π (qExpToFun cO' i₀.1) by cases i₀.1 <;> rfl] at h1; exact h1.trans (by cases i₀.1 <;> rfl)
      have h1 := congrArg π hi₀_unit.mul_val_inv; rw [map_mul, hπ0, zero_mul, map_one] at h1; exact zero_ne_one h1
    let iRO' : R →+* O' := iBO'.comp ((Ideal.Quotient.mk q).comp (algebraMap R 𝕋))
    have hj_RO' : j.comp iRO' = φRL := by ext r; change j (iBO' _) = _; rw [← RingHom.comp_apply, hj_comp]; rfl
    have hπ_RO' : π.comp iRO' = φR := by ext r; change π (iBO' _) = _; rw [← RingHom.comp_apply, hπ_comp]; rfl
    have hcℂ_eig : ∀ v : S, heckeQ k 𝔫 χ (primeIdeal0 v.1) cℂ = φ (heckeAlgGen k 𝔫 ψ S M hM v) • cℂ := fun v ↦ by
      let t := eRing (heckeAlgGen k 𝔫 ψ S M hM v); let tO' : O' := iBO' (Ideal.Quotient.mk q t)
      have ht_j : j tO' = φq t := by change j (iBO' _) = _; rw [← RingHom.comp_apply, hj_comp]; rfl
      have ht_π : π tO' = φ (heckeAlgGen k 𝔫 ψ S M hM v) := by change π (iBO' _) = _; rw [← RingHom.comp_apply, hπ_comp]; rfl
      have hL_eq : QExpansion.map j (heckeQ k 𝔫 ((Units.map iRO'.toMonoidHom).comp ψ) (primeIdeal0 v.1) cO') = QExpansion.map j (tO' • cO') := by
        rw [heckeQ_map, show (Units.map j.toMonoidHom).comp ((Units.map iRO'.toMonoidHom).comp ψ) = (Units.map φRL.toMonoidHom).comp ψ from MonoidHom.ext fun g ↦ Units.ext (RingHom.congr_fun hj_RO' (ψ g : R)), hcO'_map, map_smul, hcL_eig v, ← QExpansion.mapSemilinear_apply j, (QExpansion.mapSemilinear j).map_smulₛₗ, QExpansion.mapSemilinear_apply, hcO'_map, ht_j, smul_comm]
      have hO'_eq : heckeQ k 𝔫 ((Units.map iRO'.toMonoidHom).comp ψ) (primeIdeal0 v.1) cO' = tO' • cO' := (qExpToFun (F := F) (A := O')).injective <| funext fun i ↦ hj_inj (by have h1 := congrArg (fun d ↦ qExpToFun d i) hL_eq; cases i <;> exact h1)
      have hπ_eq := congrArg (QExpansion.map π) hO'_eq; have hrhs : QExpansion.map π (tO' • cO') = π tO' • cℂ := by rw [← QExpansion.mapSemilinear_apply π, (QExpansion.mapSemilinear π).map_smulₛₗ]; rfl
      rw [heckeQ_map, show (Units.map π.toMonoidHom).comp ((Units.map iRO'.toMonoidHom).comp ψ) = χ from MonoidHom.ext fun g ↦ Units.ext (RingHom.congr_fun hπ_RO' (ψ g : R)), hrhs, ht_π] at hπ_eq; exact hπ_eq
    have hcℂ_mod : cℂ ∈ qExpImage P k (ModularForms k (K1 𝔫)) := by
      simp only [cℂ, cO', map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← QExpansion.mapSemilinear_apply π, (QExpansion.mapSemilinear π).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show π.comp (Int.castRingHom O') = Int.castRingHom ℂ from RingHom.ext_int _ _]
      exact (qExpImage P k (ModularForms k (K1 𝔫))).smul_mem _ (Submodule.map_mono (Submodule.comap_mono (CuspForms_le_ModularForms k (K1 𝔫))) (hvc_mem i))
    have hcard_L : #L ≤ Cardinal.continuum := card_fractionRing_le_continuum O B iOB hfinB φO hkerO
    have : CharZero L := ⟨fun a b h ↦ Nat.cast_injective <| ((IsFractionRing.injective B L).comp hOB_inj) (by simpa [map_natCast] using h)⟩
    let Sχ : Set L := Set.range (fun g : NarrowRayClassGroup 𝔫 ↦ φRL (ψ g : R))
    have hSχ_int : ∀ x ∈ Sχ, IsIntegral ℚ x := by rintro x ⟨g, rfl⟩; obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g); refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', ?_⟩; rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_eq_zero, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hm_eq, map_one, Units.val_one, map_one]
    let K₀ := IntermediateField.adjoin ℚ Sχ
    obtain ⟨iKO', hK₀_card, hj_K₀⟩ := exists_rat_subring_hom_dvr iOB φO hkerO j hj_inj hj_int (Set.finite_range _) hSχ_int
    let Vm : Submodule ℂ (QExpIndex F → ℂ) := (qExpImage P k (ModularForms k (K1 𝔫))).map (qExpToFun (F := F) (A := ℂ)).toLinearMap
    have : FiniteDimensional ℂ Vm := Module.Finite.map _ _; obtain ⟨Jm, hJm⟩ := exists_finset_injective_of_finiteDimensional Vm; let eJ : Jm ≃ Fin Jm.card := Fintype.equivFinOfCardEq (Fintype.card_coe Jm)
    let proj : QExpansion F ℂ →ₗ[ℂ] (Fin Jm.card → ℂ) := ⟨⟨fun d k ↦ qExpToFun d (eJ.symm k).1, fun _ _ ↦ funext fun k ↦ by simp only [map_add, Pi.add_apply]⟩, fun _ _ ↦ funext fun k ↦ by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]⟩
    let U : Submodule ℂ (Fin Jm.card → ℂ) := (qExpImage P k (CuspFormsChar k 𝔫 χ)).map proj
    have hcL_ι : ∀ (ι : L →+* ℂ) (c : QExpansion F L), c ∈ Submodule.span L ((QExpansion.map φRL) '' (M : Set (QExpansion F R))) →
        QExpansion.map ι c ∈ Submodule.span ℂ ((QExpansion.map (ι.comp φRL)) '' (M : Set (QExpansion F R))) := fun ι c hc ↦ by
      induction hc using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨m, hm, rfl⟩; rw [← QExpansion.map_comp]; exact Submodule.subset_span ⟨m, hm, rfl⟩
      | zero => simp | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
      | smul a _ _ hx => rw [← QExpansion.mapSemilinear_apply ι, (QExpansion.mapSemilinear ι).map_smulₛₗ, QExpansion.mapSemilinear_apply]; exact Submodule.smul_mem _ (ι a) hx
    have hproj_mem : proj cℂ ∈ U := by
      have h1 := galois_descent_eval_mem hK₀_card hcard_L j π iKO' (π.comp iKO') rfl hj_inj U (fun k ↦ qExpToFun cO' (eJ.symm k).1) fun ι hι ↦ by
        have hχ_eq : (Units.map (ι.comp φRL).toMonoidHom).comp ψ = χ := MonoidHom.ext fun g ↦ Units.ext <| by
          let gx : K₀ := ⟨φRL (ψ g : R), IntermediateField.subset_adjoin ℚ Sχ ⟨g, rfl⟩⟩
          have h1 := RingHom.congr_fun hι gx; rw [RingHom.comp_apply, hj_K₀] at h1
          have h2 : iKO' gx = iRO' (ψ g : R) := hj_inj (by rw [← RingHom.comp_apply j iKO', hj_K₀, ← RingHom.comp_apply j iRO', hj_RO']; rfl)
          change ι (K₀.val.toRingHom gx) = φR (ψ g : R); rw [h1, RingHom.comp_apply, h2, ← RingHom.comp_apply π iRO', hπ_RO']
        have hc_ι : QExpansion.map ι (QExpansion.map j cO') ∈ qExpImage P k (CuspFormsChar k 𝔫 χ) := by
          rw [hcO'_map, ← QExpansion.mapSemilinear_apply ι, (QExpansion.mapSemilinear ι).map_smulₛₗ, QExpansion.mapSemilinear_apply]
          exact (qExpImage P k (CuspFormsChar k 𝔫 χ)).smul_mem (ι uL) (hχ_eq ▸ hspan_mem (ι.comp φRL) (hcL_ι ι cL hcL_span))
        exact Submodule.mem_map.mpr ⟨_, hc_ι, funext fun k ↦ by change qExpToFun (QExpansion.map ι (QExpansion.map j cO')) (eJ.symm k).1 = _; cases (eJ.symm k).1 <;> rfl⟩
      convert h1 using 1; ext k; change qExpToFun (QExpansion.map π cO') (eJ.symm k).1 = _; cases (eJ.symm k).1 <;> rfl
    obtain ⟨d, hd_mem, hd_proj⟩ := Submodule.mem_map.mp hproj_mem
    have hd_mod : d ∈ qExpImage P k (ModularForms k (K1 𝔫)) := Submodule.map_mono (Submodule.comap_mono ((CuspFormsChar_le_ModularFormsChar k 𝔫 χ).trans (ModularFormsChar_le k 𝔫 χ))) hd_mem
    have hdiff0 : cℂ - d = 0 := (qExpToFun (F := F) (A := ℂ)).injective <| (hJm (qExpToFun (cℂ - d))
      (Submodule.mem_map_of_mem ((qExpImage P k (ModularForms k (K1 𝔫))).sub_mem hcℂ_mod hd_mod)) fun i hi ↦ by
        have h1 := congrFun hd_proj (eJ ⟨i, hi⟩); change qExpToFun d (eJ.symm (eJ ⟨i, hi⟩)).1 = qExpToFun cℂ (eJ.symm (eJ ⟨i, hi⟩)).1 at h1
        rw [eJ.symm_apply_apply] at h1; rw [show qExpToFun (cℂ - d) i = qExpToFun cℂ i - qExpToFun d i by cases i <;> rfl, h1, sub_self]).trans (map_zero _).symm
    exact ⟨d, hd_mem, sub_eq_zero.mp hdiff0 ▸ hcℂ_ne, fun v ↦ (sub_eq_zero.mp hdiff0) ▸ hcℂ_eig v⟩

/-- **Eigenform lifting** matching `HilbertNewformProp.exists_eigenform_of_heckeAlgHom` in frozen
Wave 0 seam `S-#5` (`Interface/HilbertNewforms.lean`). -/
theorem exists_eigenform_of_heckeAlgHom
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (O R : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing R] [IsReduced R] [Algebra O R] [Module.Finite O R] [Module.IsTorsionFree O R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R)) [Module.Finite R M]
    (hMle : M ≤ cuspFormsOverChar P k 𝔫 R ψ)
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (φ : Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM →+* ℂ) :
    let φR : R →+* ℂ := φ.comp (algebraMap R _)
    ∃ f ∈ CuspFormsChar k 𝔫 ((Units.map φR.toMonoidHom).comp ψ),
      f ≠ 0 ∧ ∀ v : S,
        heckeT k 𝔫 (primeIdeal0 v.1) f = φ (heckeAlgGen k 𝔫 ψ S M hM v) • f := by
  intro φR; let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map φR.toMonoidHom).comp ψ
  obtain ⟨c, hc_mem, hc_ne, hc_eig⟩ := exists_qExp_eigenform_of_heckeAlgHom F P k hk 𝔫 O R ψ S M hMle hM φ
  obtain ⟨f, hf_mem, hfc⟩ := (mem_qExpImage_iff P k ((CuspFormsChar_le_ModularFormsChar k 𝔫 χ).trans ((ModularFormsChar_le k 𝔫 χ).trans (ModularForms_le_holomorphic k (K1 𝔫))))).mp hc_mem
  refine ⟨f, hf_mem, fun hf0 ↦ hc_ne (by rw [← hfc, hf0]; exact (qExpLinear P k).map_zero), fun v ↦ ?_⟩
  have hfM : f ∈ ModularForms k (K1 𝔫) := (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf_mem).1
  refine qExp_injOn P k 𝔫 (heckeT_mem_ModularForms hfM) ((ModularForms k (K1 𝔫)).smul_mem _ hfM) ?_
  rw [qExp_heckeT P (by omega) (primeIdeal0_isPrime v.1) (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf_mem),
    show qExp P k (φ (heckeAlgGen k 𝔫 ψ S M hM v) • f) = φ (heckeAlgGen k 𝔫 ψ S M hM v) • qExp P k f from
      (qExpLinear P k).map_smul _ ⟨f, ModularForms_le_holomorphic k (K1 𝔫) hfM⟩, hfc]; exact hc_eig v

end Lib.HilbertModularForms
