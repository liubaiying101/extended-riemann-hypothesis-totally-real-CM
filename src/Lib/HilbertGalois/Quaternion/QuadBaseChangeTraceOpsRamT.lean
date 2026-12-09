module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRam
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Tactic.Lemma

/-!
# Hecke norm factors and ramified Hecke action on `K₁(𝔫)`-invariants

Provides `heckeNormFactor_eq_of_q_eq`, `heckeNormFactor_sq_eq_pow`, `heckeNormFactor_inert_eq`,
and `gl2ConvOp_ramHeckeT_eq_heckeT_of_K1`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section NormFactors

lemma heckeNormFactor_eq_of_q_eq {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (k : ℤ) {v₁ : New.FinPlace K₁} {v₂ : New.FinPlace K₂}
    (hq : v₁.q = v₂.q) :
    heckeNormFactor k (primeIdeal0 v₁) = heckeNormFactor k (primeIdeal0 v₂) := by
  simp only [heckeNormFactor, primeIdeal0]
  have h1 : Ideal.absNorm v₁.asIdeal = v₁.q := rfl
  have h2 : Ideal.absNorm v₂.asIdeal = v₂.q := rfl
  rw [h1, h2, hq]

lemma heckeNormFactor_sq_eq_pow {K : Type} [Field K] [NumberField K] {k : ℕ} (hk2 : 2 ≤ k)
    (v : New.FinPlace K) :
    (heckeNormFactor (k : ℤ) (primeIdeal0 v)) ^ 2 = (v.q : ℂ) ^ (k - 2) := by
  have hq : Ideal.absNorm v.asIdeal = v.q := rfl
  simp only [heckeNormFactor, primeIdeal0, hq]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg v.q)]
  have hexp : ((↑(k : ℤ) : ℝ) / 2 - 1) * (2 : ℕ) = ((k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk2]; push_cast; ring
  rw [hexp, Real.rpow_natCast]

lemma heckeNormFactor_inert_eq {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {k : ℕ} (hk2 : 2 ≤ k)
    {v : New.FinPlace K₁} {w : New.FinPlace K₂} (hq : w.q = v.q ^ 2) :
    heckeNormFactor (k : ℤ) (primeIdeal0 w) = (v.q : ℂ) ^ (k - 2) := by
  have hqw : Ideal.absNorm w.asIdeal = w.q := rfl
  simp only [heckeNormFactor, primeIdeal0, hqw, hq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  congr 1
  rw [Nat.cast_pow, ← Real.rpow_natCast (v.q : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg v.q)]
  have hexp : (2 : ℕ) * ((↑(k : ℤ) : ℝ) / 2 - 1) = ((k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk2]; push_cast; ring
  rw [hexp, Real.rpow_natCast]

end NormFactors

section RamAction

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

theorem gl2ConvOp_ramHeckeT_eq_heckeT_of_K1 {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeNormFactor k (primeIdeal0 (w.below F)) •
        gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 1) f =
      heckeT k 𝔫 (primeIdeal0 (w.below F)) f := by
  let v := w.below F; let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v; let K_ram := localRamBaseSubgroup v
  have hv_ram : v ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := not_dvd_of_mem_quadRamSet F h2 hsplit_n hv_ram
  have hloc_ram : localQuadRamSubgroup F d 𝔫 v = K_ram := by
    simp [localQuadRamSubgroup, hv_ram, K_ram]
  have hloc_K1 : localK1 𝔫 v = K_v := localK1_eq_localIntGL_of_not_dvd 𝔫 hndvd
  have hf_K1 := mem_invariantSubmodule_iff.mp hf
  have hf_ram : ∀ u ∈ quadRamBaseSubgroup F d 𝔫, ∀ z g, f z (g * u) = f z g :=
    fun u hu ↦ hf_K1 u hu.1
  have hKram_le_I : K_ram ≤ I_v := QBCR.localRamBaseSubgroup_le_localIwahori v
  have hKram_le_K : K_ram ≤ K_v := hKram_le_I.trans (QBCR.localIwahori_le_localIntGL v)
  have hfin_K : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_I : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  obtain ⟨hsum_K_det, hsum_I_χ, _⟩ := QBCR.vanishing_coset_sums hd hd8 hσ w hwσ hram
  obtain ⟨hA1_bi, SA₁, hSA₁c, hSA₁s⟩ := QBCR.localSphericalHeckeT_biinv_support v
  obtain ⟨SAI, hSAIc, hSAIs⟩ := QBCR.localRamHeckeTPow_AI_compact_support w hwσ
  have hU_bi := QBCR.localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  have hbase : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 1) f =
      gl2ConvOp (K1 𝔫) (pureTensorGL2 (localK1 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)) f := by
    ext z g
    have hsmul : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 1) f z g =
        ramNormCoeff v *
          gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
            (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
              (singlePlaceFn v (localRamHeckeTFn F d w hwσ))) f z g := by
      simp only [ramHeckePowTestFn, localRamHeckeTPow_one hd hd8 hσ w hwσ hram,
        gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]; rfl
    rw [hsmul, gl2ConvOp_pureTensorGL2_single (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) v
      (by rw [singlePlaceFn_self, hloc_ram]; exact isLocalTestFn_localRamHeckeTFn hd hd8 hσ w hwσ hram)
      hf_ram, singlePlaceFn_self,
      gl2ConvOp_pureTensorGL2_single (mem_K1_iff_forall_evalAt 𝔫) v
        (isLocalTestFn_localHeckeK1 𝔫 v) hf_K1]
    let Ffn (x : GL (Fin 2) (New.LocField v)) : ℂ := f z (g * singlePlaceGL v x)
    have hF_K (x u) (hu : u ∈ K_v) : Ffn (x * u) = Ffn x := by
      dsimp only [Ffn]; rw [map_mul, ← mul_assoc]
      exact hf_K1 (singlePlaceGL v u) (show u ∈ localK1 𝔫 v from hloc_K1.symm ▸ hu) z (g * singlePlaceGL v x)
    have hF_I (x u) (hu : u ∈ I_v) : Ffn (x * u) = Ffn x :=
      hF_K x u (QBCR.localIwahori_le_localIntGL v hu)
    let e_ram : (GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v) ≃
        (GL (Fin 2) (New.LocField v) ⧸ K_ram) :=
      { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_ram ▸ QuotientGroup.leftRel_apply.mp h)
        invFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_ram.symm ▸ QuotientGroup.leftRel_apply.mp h)
        left_inv := Quotient.ind fun _ ↦ rfl
        right_inv := Quotient.ind fun _ ↦ rfl }
    let e_K1 : (GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v) ≃
        (GL (Fin 2) (New.LocField v) ⧸ K_v) :=
      { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_K1 ▸ QuotientGroup.leftRel_apply.mp h)
        invFun := Quotient.lift (fun x ↦ QuotientGroup.mk x) fun a b h ↦
          QuotientGroup.eq.mpr (hloc_K1.symm ▸ QuotientGroup.leftRel_apply.mp h)
        left_inv := Quotient.ind fun _ ↦ rfl
        right_inv := Quotient.ind fun _ ↦ rfl }
    have htsum_L : ∑' r : GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v,
          localRamHeckeTFn F d w hwσ r.out * Ffn r.out =
        ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, localRamHeckeTFn F d w hwσ r.out * Ffn r.out := by
      rw [← e_ram.tsum_eq]
      refine tsum_congr fun r ↦ ?_
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K_ram r.out
      have hmk : e_ram r = QuotientGroup.mk (s := K_ram) r.out := by
        conv_lhs => rw [← QuotientGroup.out_eq' r]
        rfl
      rw [show (e_ram r).out = r.out * u.1 from by simpa [hmk] using hu,
        (isLocalTestFn_localRamHeckeTFn hd hd8 hσ w hwσ hram).2.1 u.1 u.2, hF_K _ _ (hKram_le_K u.2)]
    have htsum_R : ∑' r : GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v,
          localHeckeK1 𝔫 v r.out * Ffn r.out =
        ∑' q : GL (Fin 2) (New.LocField v) ⧸ K_v, localSphericalHeckeT v q.out * Ffn q.out := by
      rw [← e_K1.tsum_eq]
      refine tsum_congr fun r ↦ ?_
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K_v r.out
      have hmk : e_K1 r = QuotientGroup.mk (s := K_v) r.out := by
        conv_lhs => rw [← QuotientGroup.out_eq' r]
        rfl
      rw [localHeckeK1_eq_localSphericalHeckeT 𝔫 hndvd,
        show (e_K1 r).out = r.out * u.1 from by simpa [hmk] using hu,
        show localSphericalHeckeT v (r.out * u.1) = localSphericalHeckeT v r.out from by
          simpa using hA1_bi r.out 1 u.1 K_v.one_mem u.2, hF_K _ _ u.2]
    change ramNormCoeff v * (∑' r : GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v,
        localRamHeckeTFn F d w hwσ r.out * Ffn r.out) =
      ∑' r : GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v, localHeckeK1 𝔫 v r.out * Ffn r.out
    rw [htsum_L, htsum_R]
    let A₁ := localSphericalHeckeT v
    let A_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ localQuadChar F d w hwσ x.det * A₁ x
    let A_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * (QBCR.localIwahoriU1 F d w hwσ x + QBCR.localIwahoriU2 F d w hwσ x)
    have hsum_of (φ : GL (Fin 2) (New.LocField v) → ℂ) {S : Set _} (hSc : IsCompact S)
        (hSs : ∀ x, φ x ≠ 0 → x ∈ S) :
        Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦ φ r.out * Ffn r.out) := by
      have hf' := finite_coset_ramBase (φ := fun x ↦ φ x * Ffn x) hd8 w hram hSc fun x hx ↦
        hSs x (left_ne_zero_of_mul hx)
      exact summable_of_ne_finset_zero (s := hf'.toFinset) fun r hr ↦
        Classical.byContradiction fun hne ↦ hr (hf'.mem_toFinset.mpr hne)
    have hsplit : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, localRamHeckeTFn F d w hwσ r.out * Ffn r.out =
        (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A₁ r.out * Ffn r.out) +
        (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A_η r.out * Ffn r.out) +
        (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A_I r.out * Ffn r.out) := by
      have heq (r : GL (Fin 2) (New.LocField v) ⧸ K_ram) :
          localRamHeckeTFn F d w hwσ r.out * Ffn r.out =
            A₁ r.out * Ffn r.out + A_η r.out * Ffn r.out + A_I r.out * Ffn r.out := by
        dsimp only [localRamHeckeTFn, A₁, A_η, A_I, localSphericalHeckeT,
          QBCR.localIwahoriU1, QBCR.localIwahoriU2]; split_ifs <;> ring
      simp_rw [heq]
      have s1 := hsum_of A₁ hSA₁c hSA₁s
      have s2 := hsum_of A_η hSA₁c fun x hx ↦ hSA₁s x (right_ne_zero_of_mul hx)
      have s3 := hsum_of A_I hSAIc hSAIs
      rw [Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2]
    have h1 : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A₁ r.out * Ffn r.out =
        (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) *
          ∑' q : GL (Fin 2) (New.LocField v) ⧸ K_v, A₁ q.out * Ffn q.out := by
      rw [ram_fiber_tsum F w hKram_le_K (New.isOpen_localIntGL v) hfin_K A₁ Ffn
        (fun x k hk ↦ by simpa using hA1_bi x 1 k K_v.one_mem (hKram_le_K hk)) hF_K hSA₁c hSA₁s,
        ← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      have hconst (u : K_v ⧸ K_ram.subgroupOf K_v) : A₁ (q.out * u.out.1) = A₁ q.out := by
        simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem u.out.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, mul_assoc]; rfl
    have h2_zero : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A_η r.out * Ffn r.out = 0 := by
      rw [ram_fiber_tsum F w hKram_le_K (New.isOpen_localIntGL v) hfin_K A_η Ffn
        (fun x k hk ↦ by
          dsimp only [A_η]
          rw [map_mul, QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram,
            (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2, mul_one,
            show A₁ (x * k) = A₁ x from by simpa using hA1_bi x 1 k K_v.one_mem (hKram_le_K hk)])
        hF_K hSA₁c fun x hx ↦ hSA₁s x (right_ne_zero_of_mul hx)]
      refine (tsum_congr fun q ↦ ?_).trans tsum_zero
      have ht (u : K_v ⧸ K_ram.subgroupOf K_v) : A_η (q.out * u.out.1) =
          A_η q.out * localQuadChar F d w hwσ u.out.1.det := by
        dsimp only [A_η]
        rw [map_mul, QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram,
          show A₁ (q.out * u.out.1) = A₁ q.out from by simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem u.out.2]
        ring
      simp_rw [ht, ← Finset.mul_sum]; rw [hsum_K_det, mul_zero, zero_mul]
    have h3_zero : ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_ram, A_I r.out * Ffn r.out = 0 := by
      rw [ram_fiber_tsum F w hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I A_I Ffn
        (fun x k hk ↦ by
          dsimp only [A_I]
          rw [(hU_bi k x (hKram_le_I hk)).2.1, (hU_bi k x (hKram_le_I hk)).2.2.2,
            (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1]; ring)
        hF_I hSAIc hSAIs]
      refine (tsum_congr fun q ↦ ?_).trans tsum_zero
      have ht (u : I_v ⧸ K_ram.subgroupOf I_v) : A_I (q.out * u.out.1) =
          A_I q.out * localQuadCharVal F d w hwσ (u.out.1.1 0 0) := by
        dsimp only [A_I]
        rw [(hU_bi u.out.1 q.out u.out.2).2.1, (hU_bi u.out.1 q.out u.out.2).2.2.2]; ring
      simp_rw [ht, ← Finset.mul_sum]; rw [hsum_I_χ, mul_zero, zero_mul]
    rw [hsplit, h1, h2_zero, h3_zero, add_zero, add_zero, ← mul_assoc, ramNormCoeff,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by
        rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)), one_mul]
  have hsmul_K1 (c : ℂ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) :
      c • gl2ConvOp (K1 𝔫) φ f = gl2ConvOp (K1 𝔫) (c • φ) f := by
    ext z g; simp only [gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  rw [hbase, hsmul_K1, ← heckeTestFn_eq_pureTensorGL2, gl2ConvOp_heckeTestFn_eq_heckeT k 𝔫 v hf]

end RamAction

end Lib.HilbertGalois
