module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Tactic.Lemma

/-!
# Local ramified Hecke convolution idempotence and power law

Proves `localConvNorm_localRamUnitFn_left`, `localConvNorm_localRamUnitFn_self`,
`localConvNorm_localRamHeckeTPow_add`, and `localConvNorm_localRamHeckeTPow_comm`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

theorem localConvNorm_localRamUnitFn_left {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamUnitFn F d w hwσ) (localRamHeckeTPow F d w hwσ n) =
      localRamHeckeTPow F d w hwσ n := by
  let v := w.below F; let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v; let K_ram := localRamBaseSubgroup v
  let η := localQuadChar F d w hwσ
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hKram_le_I : K_ram ≤ I_v := QBCR.localRamBaseSubgroup_le_localIwahori v
  have hKram_le_K : K_ram ≤ K_v := hKram_le_I.trans (QBCR.localIwahori_le_localIntGL v)
  have hη_mul (a b : GL (Fin 2) (New.LocField v)) : η (a * b).det = η a.det * η b.det := by
    rw [map_mul]; exact QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram a.det b.det
  have hη_ram (k) (hk : k ∈ K_ram) : η k.det = 1 :=
    (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2
  have hχ_ram (k) (hk : k ∈ K_ram) : χ k = 1 :=
    (QBCR.localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1
  have hχ_sq (u) (hu : u ∈ I_v) : χ u * χ u⁻¹ = 1 := by
    rw [← QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
  have hχ_inv (u) (hu : u ∈ I_v) : χ u⁻¹ = χ u := by
    have hmul1 := hχ_sq u hu
    have hu00 : u.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp
      (by rw [(QBCR.localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
    rcases QBCR.localQuadChar_sq w hwσ (Units.mk0 (u.1 0 0) hu00) with h | h
    · have h1 : χ u = 1 := by simp [χ, localQuadCharVal, hu00, h]
      rw [h1, one_mul] at hmul1; rw [hmul1, h1]
    · have hm1 : χ u = -1 := by simp [χ, localQuadCharVal, hu00, h]
      rw [hm1] at hmul1 ⊢; linear_combination -hmul1
  obtain ⟨hsum_K_det, hsum_I_χ, hsum_I_detχ⟩ := QBCR.vanishing_coset_sums hd hd8 hσ w hwσ hram
  have hfin_K : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_I : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  have hcard_K : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) = 4 * ((v.q : ℂ) + 1) := by
    rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; push_cast; ring
  have hcard_I : (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) = 4 := by
    rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; norm_num
  obtain ⟨hB1_bi, _, _, _⟩ := QBCR.localConvPow_spherical_biinv_support v n
  obtain ⟨hBI_bi, _, _, _⟩ := QBCR.localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram n
  let E₁ : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ if x ∈ K_v then 1 else 0
  let E_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ if x ∈ K_v then η x.det else 0
  let E_I : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ if x ∈ I_v then ((v.q : ℂ) + 1) * χ x else 0
  let B₁ := localConvPow v K_v (localSphericalHeckeT v) n
  let B_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ η x.det * B₁ x
  let B_I : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ ((v.q : ℂ) + 1) * QBCR.localIwahoriTPow F d w hwσ n x
  have hU_eq (x) : localRamUnitFn F d w hwσ x = E₁ x + E_η x + E_I x := by
    dsimp only [localRamUnitFn, E₁, E_η, E_I, η, χ]; split_ifs <;> ring
  have hP_eq (x) : localRamHeckeTPow F d w hwσ n x = B₁ x + B_η x + B_I x := by
    rw [QBCR.localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n x]; dsimp only [B₁, B_η, B_I, η]; ring
  have hE1_R (x k) (hk : k ∈ K_ram) : E₁ (x * k) = E₁ x := by
    simp only [E₁, K_v.mul_mem_cancel_right (hKram_le_K hk)]
  have hEη_R (x k) (hk : k ∈ K_ram) : E_η (x * k) = E_η x := by
    simp only [E_η, K_v.mul_mem_cancel_right (hKram_le_K hk), hη_mul, hη_ram k hk, mul_one]
  have hEI_R (x k) (hk : k ∈ K_ram) : E_I (x * k) = E_I x := by
    by_cases hx : x ∈ I_v
    · simp only [E_I, hx, I_v.mul_mem hx (hKram_le_I hk), ↓reduceIte, χ,
        QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hx (hKram_le_I hk), hχ_ram k hk, mul_one]
    · have hxk : x * k ∉ I_v := fun h ↦ hx (by simpa using I_v.mul_mem h (I_v.inv_mem (hKram_le_I hk)))
      simp only [E_I, hx, hxk, ↓reduceIte]
  have hB1_L (x k) (hk : k ∈ K_ram) : B₁ (k * x) = B₁ x := by
    simpa using hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem
  have hBη_L (x k) (hk : k ∈ K_ram) : B_η (k * x) = B_η x := by
    dsimp only [B_η]; rw [hη_mul, hη_ram k hk, one_mul, hB1_L x k hk]
  have hBI_L (x k) (hk : k ∈ K_ram) : B_I (k * x) = B_I x := by
    dsimp only [B_I]; rw [(hBI_bi k x (hKram_le_I hk)).1,
      show localQuadCharVal F d w hwσ (k.1 0 0) = 1 from hχ_ram k hk, one_mul]
  have hE_supp (φ : GL (Fin 2) (New.LocField v) → ℂ) (hφ : ∀ x, φ x ≠ 0 → x ∈ (K_v : Set _))
      (ψ : GL (Fin 2) (New.LocField v) → ℂ) (g : GL (Fin 2) (New.LocField v)) :
      Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦ φ r.out * ψ (r.out⁻¹ * g)) := by
    have hfin := finite_coset_ramBase (φ := fun x ↦ φ x * ψ (x⁻¹ * g)) hd8 w hram
      (New.isCompact_localIntGL v) fun x hx ↦ hφ x (left_ne_zero_of_mul hx)
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun r hr ↦
      Classical.byContradiction fun hne ↦ hr (hfin.mem_toFinset.mpr hne)
  have hE1_s (x) (hx : E₁ x ≠ 0) : x ∈ (K_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hEη_s (x) (hx : E_η x ≠ 0) : x ∈ (K_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hEI_s (x) (hx : E_I x ≠ 0) : x ∈ (I_v : Set _) :=
    Classical.byContradiction fun h ↦ hx (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  have hEI_sK (x) (hx : E_I x ≠ 0) : x ∈ (K_v : Set _) := QBCR.localIwahori_le_localIntGL v (hEI_s x hx)
  ext g
  have hsplit : localConv v K_ram (localRamUnitFn F d w hwσ) (localRamHeckeTPow F d w hwσ n) g =
      localConv v K_ram E₁ B₁ g + localConv v K_ram E₁ B_η g + localConv v K_ram E₁ B_I g +
      (localConv v K_ram E_η B₁ g + localConv v K_ram E_η B_η g + localConv v K_ram E_η B_I g) +
      (localConv v K_ram E_I B₁ g + localConv v K_ram E_I B_η g + localConv v K_ram E_I B_I g) := by
    simp only [localConv, hU_eq, hP_eq]
    have hexp (r : GL (Fin 2) (New.LocField v) ⧸ K_ram) :
        (E₁ r.out + E_η r.out + E_I r.out) * (B₁ (r.out⁻¹ * g) + B_η (r.out⁻¹ * g) + B_I (r.out⁻¹ * g)) =
        E₁ r.out * B₁ (r.out⁻¹ * g) + E₁ r.out * B_η (r.out⁻¹ * g) + E₁ r.out * B_I (r.out⁻¹ * g) +
        (E_η r.out * B₁ (r.out⁻¹ * g) + E_η r.out * B_η (r.out⁻¹ * g) + E_η r.out * B_I (r.out⁻¹ * g)) +
        (E_I r.out * B₁ (r.out⁻¹ * g) + E_I r.out * B_η (r.out⁻¹ * g) + E_I r.out * B_I (r.out⁻¹ * g)) := by ring
    simp_rw [hexp]
    have s11 := hE_supp E₁ hE1_s B₁ g; have s12 := hE_supp E₁ hE1_s B_η g; have s13 := hE_supp E₁ hE1_s B_I g
    have s21 := hE_supp E_η hEη_s B₁ g; have s22 := hE_supp E_η hEη_s B_η g; have s23 := hE_supp E_η hEη_s B_I g
    have s31 := hE_supp E_I hEI_sK B₁ g; have s32 := hE_supp E_I hEI_sK B_η g; have s33 := hE_supp E_I hEI_sK B_I g
    rw [Summable.tsum_add (((s11.add s12).add s13).add ((s21.add s22).add s23)) ((s31.add s32).add s33),
      Summable.tsum_add ((s11.add s12).add s13) ((s21.add s22).add s23),
      Summable.tsum_add (s11.add s12) s13, Summable.tsum_add s11 s12,
      Summable.tsum_add (s21.add s22) s23, Summable.tsum_add s21 s22,
      Summable.tsum_add (s31.add s32) s33, Summable.tsum_add s31 s32]
  have hK1_eval (q : GL (Fin 2) (New.LocField v) ⧸ K_v) (u : K_v) :
      q.out * u.1 ∈ K_v ↔ q = QuotientGroup.mk 1 := by
    rw [K_v.mul_mem_cancel_right u.2, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact ⟨fun h ↦ by simpa using K_v.inv_mem h, fun h ↦ by simpa using K_v.inv_mem h⟩
  have hI1_eval (q : GL (Fin 2) (New.LocField v) ⧸ I_v) (u : I_v) :
      q.out * u.1 ∈ I_v ↔ q = QuotientGroup.mk 1 := by
    rw [I_v.mul_mem_cancel_right u.2, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact ⟨fun h ↦ by simpa using I_v.inv_mem h, fun h ↦ by simpa using I_v.inv_mem h⟩
  have h1_out_K : (QuotientGroup.mk (s := K_v) (1 : GL (Fin 2) (New.LocField v))).out ∈ K_v := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K_v (1 : GL (Fin 2) (New.LocField v))
    rw [hk, one_mul]; exact k.2
  have h1_out_I : (QuotientGroup.mk (s := I_v) (1 : GL (Fin 2) (New.LocField v))).out ∈ I_v := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul I_v (1 : GL (Fin 2) (New.LocField v))
    rw [hk, one_mul]; exact k.2
  have h11 : localConv v K_ram E₁ B₁ g = 4 * ((v.q : ℂ) + 1) * B₁ g := by
    rw [QBCR.localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K
      E₁ B₁ hE1_R hB1_L (New.isCompact_localIntGL v) hE1_s g,
      tsum_eq_single (QuotientGroup.mk 1) fun q hq ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [E₁, (hK1_eval q u.out).not.mpr hq]]
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        E₁ ((QuotientGroup.mk (s := K_v) 1).out * u.out.1) *
          B₁ (((QuotientGroup.mk (s := K_v) 1).out * u.out.1)⁻¹ * g) = B₁ g := by
      have hm := K_v.mul_mem h1_out_K u.out.2
      simp only [E₁, hm, ↓reduceIte, one_mul]
      simpa [mul_assoc] using hB1_bi g _ 1 (K_v.inv_mem hm) K_v.one_mem
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hcard_K]
  have h22 : localConv v K_ram E_η B_η g = 4 * ((v.q : ℂ) + 1) * B_η g := by
    rw [QBCR.localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K
      E_η B_η hEη_R hBη_L (New.isCompact_localIntGL v) hEη_s g,
      tsum_eq_single (QuotientGroup.mk 1) fun q hq ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [E_η, (hK1_eval q u.out).not.mpr hq]]
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        E_η ((QuotientGroup.mk (s := K_v) 1).out * u.out.1) *
          B_η (((QuotientGroup.mk (s := K_v) 1).out * u.out.1)⁻¹ * g) = B_η g := by
      have hm := K_v.mul_mem h1_out_K u.out.2
      simp only [E_η, B_η, hm, ↓reduceIte]
      have hB : B₁ (((QuotientGroup.mk (s := K_v) 1).out * u.out.1)⁻¹ * g) = B₁ g := by
        simpa [mul_assoc] using hB1_bi g _ 1 (K_v.inv_mem hm) K_v.one_mem
      have hdet : η ((QuotientGroup.mk (s := K_v) 1).out * u.out.1).det *
          η (((QuotientGroup.mk (s := K_v) 1).out * u.out.1)⁻¹ * g).det = η g.det := by
        rw [← hη_mul, mul_inv_cancel_left]
      rw [hB]; linear_combination B₁ g * hdet
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hcard_K]
  have h12 : localConv v K_ram E₁ B_η g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K
      E₁ B_η hE1_R hBη_L (New.isCompact_localIntGL v) hE1_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        E₁ (q.out * u.out.1) * B_η ((q.out * u.out.1)⁻¹ * g) =
          (E₁ q.out * B_η (q.out⁻¹ * g)) * η u.out.1.det := by
      have hB : B₁ (u.out.1⁻¹ * (q.out⁻¹ * g)) = B₁ (q.out⁻¹ * g) := by
        simpa [mul_assoc] using hB1_bi (q.out⁻¹ * g) u.out.1⁻¹ 1 (K_v.inv_mem u.out.2) K_v.one_mem
      have hηu : η u.out.1⁻¹.det = η u.out.1.det := by
        rw [map_inv]; exact QBCR.localQuadChar_inv hd hd8 hσ w hwσ hram _
      simp only [E₁, B_η, K_v.mul_mem_cancel_right u.out.2,
        show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group, hη_mul, hηu, hB]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η]; rw [hsum_K_det, mul_zero]
  have h21 : localConv v K_ram E_η B₁ g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K
      E_η B₁ hEη_R hB1_L (New.isCompact_localIntGL v) hEη_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        E_η (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g) =
          (E_η q.out * B₁ (q.out⁻¹ * g)) * η u.out.1.det := by
      have hB : B₁ ((q.out * u.out.1)⁻¹ * g) = B₁ (q.out⁻¹ * g) := by
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
        simpa [mul_assoc] using hB1_bi (q.out⁻¹ * g) u.out.1⁻¹ 1 (K_v.inv_mem u.out.2) K_v.one_mem
      simp only [E_η, K_v.mul_mem_cancel_right u.out.2, hη_mul, hB]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η]; rw [hsum_K_det, mul_zero]
  have h13 : localConv v K_ram E₁ B_I g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram I_v hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I
      E₁ B_I hE1_R hBI_L (New.isCompact_localIntGL v) hE1_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        E₁ (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g) =
          (E₁ q.out * B_I (q.out⁻¹ * g)) * χ u.out.1 := by
      rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
      simp only [E₁, B_I, K_v.mul_mem_cancel_right (QBCR.localIwahori_le_localIntGL v u.out.2),
        (hBI_bi u.out.1⁻¹ (q.out⁻¹ * g) (I_v.inv_mem u.out.2)).1,
        show localQuadCharVal F d w hwσ ((u.out.1⁻¹).1 0 0) = χ u.out.1 from hχ_inv u.out.1 u.out.2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [χ]; rw [hsum_I_χ, mul_zero]
  have h23 : localConv v K_ram E_η B_I g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram I_v hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I
      E_η B_I hEη_R hBI_L (New.isCompact_localIntGL v) hEη_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        E_η (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g) =
          (E_η q.out * B_I (q.out⁻¹ * g)) * (η u.out.1.det * χ u.out.1) := by
      rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
      simp only [E_η, B_I, K_v.mul_mem_cancel_right (QBCR.localIwahori_le_localIntGL v u.out.2), hη_mul,
        (hBI_bi u.out.1⁻¹ (q.out⁻¹ * g) (I_v.inv_mem u.out.2)).1,
        show localQuadCharVal F d w hwσ ((u.out.1⁻¹).1 0 0) = χ u.out.1 from hχ_inv u.out.1 u.out.2]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η, χ]; rw [hsum_I_detχ, mul_zero]
  have h31 : localConv v K_ram E_I B₁ g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram I_v hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I
      E_I B₁ hEI_R hB1_L (QBCR.isCompact_localIwahori v) hEI_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        E_I (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g) =
          (E_I q.out * B₁ (q.out⁻¹ * g)) * χ u.out.1 := by
      have hB : B₁ ((q.out * u.out.1)⁻¹ * g) = B₁ (q.out⁻¹ * g) := by
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
        simpa [mul_assoc] using hB1_bi (q.out⁻¹ * g) u.out.1⁻¹ 1
          (K_v.inv_mem (QBCR.localIwahori_le_localIntGL v u.out.2)) K_v.one_mem
      by_cases hq : q.out ∈ I_v
      · simp only [E_I, hq, I_v.mul_mem hq u.out.2, ↓reduceIte, hB, χ,
          QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hq u.out.2]; ring
      · have hqu : q.out * u.out.1 ∉ I_v := fun h ↦ hq (by simpa using I_v.mul_mem h (I_v.inv_mem u.out.2))
        simp only [E_I, hq, hqu, ↓reduceIte, zero_mul]
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [χ]; rw [hsum_I_χ, mul_zero]
  have h32 : localConv v K_ram E_I B_η g = 0 := by
    rw [QBCR.localConv_fiber_sum v K_ram I_v hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I
      E_I B_η hEI_R hBη_L (QBCR.isCompact_localIwahori v) hEI_s g]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        E_I (q.out * u.out.1) * B_η ((q.out * u.out.1)⁻¹ * g) =
          (E_I q.out * B_η (q.out⁻¹ * g)) * (η u.out.1.det * χ u.out.1) := by
      have hB : B₁ (u.out.1⁻¹ * (q.out⁻¹ * g)) = B₁ (q.out⁻¹ * g) := by
        simpa [mul_assoc] using hB1_bi (q.out⁻¹ * g) u.out.1⁻¹ 1
          (K_v.inv_mem (QBCR.localIwahori_le_localIntGL v u.out.2)) K_v.one_mem
      have hηu : η u.out.1⁻¹.det = η u.out.1.det := by
        rw [map_inv]; exact QBCR.localQuadChar_inv hd hd8 hσ w hwσ hram _
      by_cases hq : q.out ∈ I_v
      · rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
        simp only [E_I, B_η, hq, I_v.mul_mem hq u.out.2, ↓reduceIte, hη_mul, hηu, hB, χ,
          QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hq u.out.2]; ring
      · have hqu : q.out * u.out.1 ∉ I_v := fun h ↦ hq (by simpa using I_v.mul_mem h (I_v.inv_mem u.out.2))
        simp only [E_I, hq, hqu, ↓reduceIte, zero_mul]
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η, χ]; rw [hsum_I_detχ, mul_zero]
  have h33 : localConv v K_ram E_I B_I g = 4 * ((v.q : ℂ) + 1) * B_I g := by
    rw [QBCR.localConv_fiber_sum v K_ram I_v hKram_le_I (QBCR.isOpen_localIwahori v) hfin_I
      E_I B_I hEI_R hBI_L (QBCR.isCompact_localIwahori v) hEI_s g,
      tsum_eq_single (QuotientGroup.mk 1) fun q hq ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [E_I, (hI1_eval q u.out).not.mpr hq]]
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        E_I ((QuotientGroup.mk (s := I_v) 1).out * u.out.1) *
          B_I (((QuotientGroup.mk (s := I_v) 1).out * u.out.1)⁻¹ * g) =
            ((v.q : ℂ) + 1) * B_I g := by
      have hm := I_v.mul_mem h1_out_I u.out.2
      simp only [E_I, B_I, hm, ↓reduceIte, (hBI_bi _ g (I_v.inv_mem hm)).1]
      calc ((v.q : ℂ) + 1) * χ ((QuotientGroup.mk (s := I_v) 1).out * u.out.1) *
              (((v.q : ℂ) + 1) * (χ ((QuotientGroup.mk (s := I_v) 1).out * u.out.1)⁻¹ *
                QBCR.localIwahoriTPow F d w hwσ n g)) =
            ((v.q : ℂ) + 1) * (((v.q : ℂ) + 1) * QBCR.localIwahoriTPow F d w hwσ n g) *
              (χ ((QuotientGroup.mk (s := I_v) 1).out * u.out.1) *
                χ ((QuotientGroup.mk (s := I_v) 1).out * u.out.1)⁻¹) := by ring
        _ = ((v.q : ℂ) + 1) * (((v.q : ℂ) + 1) * QBCR.localIwahoriTPow F d w hwσ n g) := by
            rw [hχ_sq _ hm, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hcard_I]
    ring
  have hq_ne : (v.q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos v.q).ne'
  rw [localConvNorm, hsplit, h11, h12, h13, h21, h22, h23, h31, h32, h33, hP_eq g]
  change (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ)⁻¹ * _ = _
  rw [hcard_K]; field_simp [hq_ne]; ring

lemma localConvNorm_localRamUnitFn_self {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamUnitFn F d w hwσ) (localRamUnitFn F d w hwσ) =
      localRamUnitFn F d w hwσ :=
  localConvNorm_localRamUnitFn_left hd hd8 hσ w hwσ hram 0

theorem localConvNorm_localRamHeckeTPow_add {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (m n : ℕ) :
    localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamHeckeTPow F d w hwσ m) (localRamHeckeTPow F d w hwσ n) =
      localRamHeckeTPow F d w hwσ (m + n) := by
  let v := w.below F; let K_ram := localRamBaseSubgroup v
  let c : ℂ := (Nat.card (New.localIntGL (Fin 2) v ⧸
    K_ram.subgroupOf (New.localIntGL (Fin 2) v)) : ℂ)⁻¹
  induction m with
  | zero =>
    rw [zero_add]; exact localConvNorm_localRamUnitFn_left hd hd8 hσ w hwσ hram n
  | succ m ih =>
    rw [Nat.succ_add, localRamHeckeTPow, localRamHeckeTPow]
    ext g
    have hsmul_L (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (x : GL (Fin 2) (New.LocField v)) :
        localConv v K_ram (fun y ↦ c * φ₁ y) φ₂ x = c * localConv v K_ram φ₁ φ₂ x := by
      simp only [localConv, mul_assoc, tsum_mul_left]
    have hsmul_R (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ) (x : GL (Fin 2) (New.LocField v)) :
        localConv v K_ram φ₁ (fun y ↦ c * φ₂ y) x = c * localConv v K_ram φ₁ φ₂ x := by
      simp only [localConv, mul_left_comm _ c, tsum_mul_left]
    change c * localConv v K_ram (fun y ↦ c * localConv v K_ram (localRamHeckeTFn F d w hwσ)
        (localRamHeckeTPow F d w hwσ m) y) (localRamHeckeTPow F d w hwσ n) g =
      c * localConv v K_ram (localRamHeckeTFn F d w hwσ)
        (localRamHeckeTPow F d w hwσ (m + n)) g
    rw [hsmul_L, congrFun (localConv_assoc
      (isLocalTestFn_localRamHeckeTFn hd hd8 hσ w hwσ hram)
      (isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram m)
      (isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram n)) g,
      ← hsmul_R, show (fun y ↦ c * localConv v K_ram (localRamHeckeTPow F d w hwσ m)
        (localRamHeckeTPow F d w hwσ n) y) = localRamHeckeTPow F d w hwσ (m + n) from ih]

lemma localConvNorm_localRamHeckeTPow_comm {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (m n : ℕ) :
    localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamHeckeTPow F d w hwσ m) (localRamHeckeTPow F d w hwσ n) =
      localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
        (localRamHeckeTPow F d w hwσ n) (localRamHeckeTPow F d w hwσ m) := by
  rw [localConvNorm_localRamHeckeTPow_add hd hd8 hσ w hwσ hram,
    localConvNorm_localRamHeckeTPow_add hd hd8 hσ w hwσ hram, add_comm]

end Lib.HilbertGalois
