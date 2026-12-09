module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section RamHeckeDecomp
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localRamHeckeTPow_AI_compact_support {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    let v := w.below F
    let A_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * (localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
    ∃ S, IsCompact S ∧ ∀ x, A_I x ≠ 0 → x ∈ S := by
  intro v A_I
  let I_v := localIwahori v
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  refine ⟨DoubleCoset.doubleCoset d₁ I_v I_v ∪ DoubleCoset.doubleCoset d₂ I_v I_v,
    (doubleCoset_isCompact d₁ (isCompact_localIwahori v)).union
      (doubleCoset_isCompact d₂ (isCompact_localIwahori v)), fun x hx ↦ ?_⟩
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  have hU1_0 : localIwahoriU1 F d w hwσ x = 0 := by
    dsimp only [localIwahoriU1]
    split_ifs with h
    · exact (hnot.1 (by rwa [show (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]) _ : GL _ _) = d₁ from Units.ext rfl] at h)).elim
    · rfl
  have hU2_0 : localIwahoriU2 F d w hwσ x = 0 := by
    dsimp only [localIwahoriU2]
    split_ifs with h
    · exact (hnot.2 (by rwa [show (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) _ : GL _ _) = d₂ from Units.ext rfl] at h)).elim
    · rfl
  simp [A_I, hU1_0, hU2_0] at hx

lemma localRamHeckeTPow_cross_zero {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let K_ram := localRamBaseSubgroup v
    let η := localQuadChar F d w hwσ
    let A₁ := localSphericalHeckeT v
    let A_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ η x.det * A₁ x
    let A_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * (localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
    let B₁ := localConvPow v K_v (localSphericalHeckeT v) n
    let B_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ η x.det * B₁ x
    let B_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * localIwahoriTPow F d w hwσ n x
    localConv v K_ram A₁ B_η g = 0 ∧
    localConv v K_ram A_η B₁ g = 0 ∧
    localConv v K_ram A₁ B_I g = 0 ∧
    localConv v K_ram A_η B_I g = 0 ∧
    localConv v K_ram A_I B₁ g = 0 ∧
    localConv v K_ram A_I B_η g = 0 := by
  intro v K_v K_ram η A₁ A_η A_I B₁ B_η B_I
  let I_v := localIwahori v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hη_mul (a b : GL (Fin 2) (New.LocField v)) : η (a * b).det = η a.det * η b.det := by
    rw [map_mul]; exact localQuadChar_mul hd hd8 hσ w hwσ hram a.det b.det
  have hη_ram (k : GL (Fin 2) (New.LocField v)) (hk : k ∈ K_ram) : η k.det = 1 :=
    (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).2.2
  have hχ_ram (k : GL (Fin 2) (New.LocField v)) (hk : k ∈ K_ram) : χ k = 1 :=
    (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1
  have hχ_sq (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) : χ u * χ u⁻¹ = 1 := by
    rw [← localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
  have hχ_inv (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) : χ u⁻¹ = χ u := by
    have hmul1 : χ u * χ u⁻¹ = 1 := hχ_sq u hu
    have hu00 : u.1 0 0 ≠ 0 :=
      Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
    rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 0 0) hu00) with h | h
    · have h1 : χ u = 1 := by simp [χ, localQuadCharVal, hu00, h]
      rw [h1, one_mul] at hmul1; rw [hmul1, h1]
    · have hm1 : χ u = -1 := by simp [χ, localQuadCharVal, hu00, h]
      rw [hm1] at hmul1
      have h2 : χ u⁻¹ = -1 := by linear_combination -hmul1
      rw [h2, hm1]
  obtain ⟨hsum_K_det, hsum_I_χ, hsum_I_detχ⟩ := vanishing_coset_sums hd hd8 hσ w hwσ hram
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_I_ram : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  obtain ⟨hA1_bi, SA₁, hSA1_c, hSA1_s⟩ := localSphericalHeckeT_biinv_support v
  obtain ⟨hB1_bi, SB₁, hSB1_c, hSB1_s⟩ := localConvPow_spherical_biinv_support v n
  obtain ⟨hBI_bi, SBI, hSBI_c, hSBI_s⟩ := localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram n
  have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  have hA_I_bi (u x : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) :
      A_I (u * x) = χ u * A_I x ∧ A_I (x * u) = A_I x * χ u := by
    obtain ⟨h1, h2, h3, h4⟩ := hU_bi u x hu
    refine ⟨?_, ?_⟩ <;> simp only [A_I, h1, h2, h3, h4, χ] <;> ring
  obtain ⟨SAI, hSAI_c, hSAI_s⟩ := localRamHeckeTPow_AI_compact_support w hwσ
  have hKram_le_K : K_ram ≤ K_v :=
    (localRamBaseSubgroup_le_localIwahori v).trans (localIwahori_le_localIntGL v)
  have hK_A1_Bη : localConv v K_ram A₁ B_η g = 0 := by
    rw [localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K_ram
      A₁ B_η (fun x k hk ↦ by simpa using hA1_bi x 1 k K_v.one_mem (hKram_le_K hk))
      (fun x k hk ↦ by
        dsimp only [B_η, B₁]
        rw [hη_mul, hη_ram k hk, one_mul, show k * x = k * x * 1 by group,
          hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem]) hSA1_c hSA1_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        A₁ (q.out * u.out.1) * B_η ((q.out * u.out.1)⁻¹ * g) =
          (A₁ q.out * B_η (q.out⁻¹ * g)) * η u.out.1.det := by
      have hA : A₁ (q.out * u.out.1) = A₁ q.out := by
        simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem u.out.2
      have hB : B₁ (u.out.1⁻¹ * (q.out⁻¹ * g)) = B₁ (q.out⁻¹ * g) := by
        dsimp only [B₁]
        rw [show u.out.1⁻¹ * (q.out⁻¹ * g) = u.out.1⁻¹ * (q.out⁻¹ * g) * 1 by group]
        exact hB1_bi (q.out⁻¹ * g) _ 1 (K_v.inv_mem u.out.2) K_v.one_mem
      have hηu : η u.out.1⁻¹.det = η u.out.1.det := by
        rw [map_inv]; exact localQuadChar_inv hd hd8 hσ w hwσ hram _
      dsimp only [B_η]
      rw [hA, show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group,
        hη_mul, hηu, hB]
      ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η]; rw [hsum_K_det, mul_zero]
  have hK_Aη_B1 : localConv v K_ram A_η B₁ g = 0 := by
    rw [localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K_ram
      A_η B₁ (fun x k hk ↦ by
        dsimp only [A_η, A₁]
        rw [hη_mul, hη_ram k hk, mul_one, show x * k = 1 * x * k by group,
          hA1_bi x 1 k K_v.one_mem (hKram_le_K hk)])
      (fun x k hk ↦ by simpa using hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem)
      hSA1_c fun x hx ↦ hSA1_s x (right_ne_zero_of_mul hx)]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : K_v ⧸ K_ram.subgroupOf K_v) :
        A_η (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g) =
          (A_η q.out * B₁ (q.out⁻¹ * g)) * η u.out.1.det := by
      have hA : A₁ (q.out * u.out.1) = A₁ q.out := by
        simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem u.out.2
      have hB : B₁ ((q.out * u.out.1)⁻¹ * g) = B₁ (q.out⁻¹ * g) := by
        dsimp only [B₁]
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) * 1 by group]
        exact hB1_bi (q.out⁻¹ * g) _ 1 (K_v.inv_mem u.out.2) K_v.one_mem
      simp only [A_η, hA, hB, hη_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η]; rw [hsum_K_det, mul_zero]
  have hK_A1_BI : localConv v K_ram A₁ B_I g = 0 := by
    rw [localConv_fiber_sum v K_ram I_v (localRamBaseSubgroup_le_localIwahori v)
      (isOpen_localIwahori v) hfin_I_ram A₁ B_I
      (fun x k hk ↦ by simpa using hA1_bi x 1 k K_v.one_mem (hKram_le_K hk))
      (fun x k hk ↦ by
        dsimp only [B_I]
        rw [(hBI_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).1,
          show localQuadCharVal F d w hwσ (k.1 0 0) = 1 from hχ_ram k hk, one_mul])
      hSA1_c hSA1_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        A₁ (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g) =
          (A₁ q.out * B_I (q.out⁻¹ * g)) * χ u.out.1 := by
      have hA : A₁ (q.out * u.out.1) = A₁ q.out := by
        simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem (localIwahori_le_localIntGL v u.out.2)
      have hB : B_I ((q.out * u.out.1)⁻¹ * g) = χ u.out.1 * B_I (q.out⁻¹ * g) := by
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
        simp only [B_I, (hBI_bi u.out.1⁻¹ (q.out⁻¹ * g) (I_v.inv_mem u.out.2)).1]
        rw [show localQuadCharVal F d w hwσ ((u.out.1⁻¹).1 0 0) = χ u.out.1 from hχ_inv u.out.1 u.out.2]
        ring
      rw [hA, hB]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [χ]; rw [hsum_I_χ, mul_zero]
  have hK_Aη_BI : localConv v K_ram A_η B_I g = 0 := by
    rw [localConv_fiber_sum v K_ram I_v (localRamBaseSubgroup_le_localIwahori v)
      (isOpen_localIwahori v) hfin_I_ram A_η B_I
      (fun x k hk ↦ by
        dsimp only [A_η, A₁]
        rw [hη_mul, hη_ram k hk, mul_one, show x * k = 1 * x * k by group,
          hA1_bi x 1 k K_v.one_mem (hKram_le_K hk)])
      (fun x k hk ↦ by
        dsimp only [B_I]
        rw [(hBI_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).1,
          show localQuadCharVal F d w hwσ (k.1 0 0) = 1 from hχ_ram k hk, one_mul])
      hSA1_c fun x hx ↦ hSA1_s x (right_ne_zero_of_mul hx)]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        A_η (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g) =
          (A_η q.out * B_I (q.out⁻¹ * g)) * (η u.out.1.det * χ u.out.1) := by
      have hA : A₁ (q.out * u.out.1) = A₁ q.out := by
        simpa using hA1_bi q.out 1 u.out.1 K_v.one_mem (localIwahori_le_localIntGL v u.out.2)
      have hB : B_I ((q.out * u.out.1)⁻¹ * g) = χ u.out.1 * B_I (q.out⁻¹ * g) := by
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
        simp only [B_I, (hBI_bi u.out.1⁻¹ (q.out⁻¹ * g) (I_v.inv_mem u.out.2)).1]
        rw [show localQuadCharVal F d w hwσ ((u.out.1⁻¹).1 0 0) = χ u.out.1 from hχ_inv u.out.1 u.out.2]
        ring
      simp only [A_η, hA, hB, hη_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η, χ]; rw [hsum_I_detχ, mul_zero]
  have hK_AI_B1 : localConv v K_ram A_I B₁ g = 0 := by
    rw [localConv_fiber_sum v K_ram I_v (localRamBaseSubgroup_le_localIwahori v)
      (isOpen_localIwahori v) hfin_I_ram A_I B₁
      (fun x k hk ↦ by
        rw [(hA_I_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).2, hχ_ram k hk, mul_one])
      (fun x k hk ↦ by simpa using hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem) hSAI_c hSAI_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        A_I (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g) =
          (A_I q.out * B₁ (q.out⁻¹ * g)) * χ u.out.1 := by
      have hA : A_I (q.out * u.out.1) = A_I q.out * χ u.out.1 := (hA_I_bi u.out.1 q.out u.out.2).2
      have hB : B₁ ((q.out * u.out.1)⁻¹ * g) = B₁ (q.out⁻¹ * g) := by
        dsimp only [B₁]
        rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) * 1 by group]
        exact hB1_bi (q.out⁻¹ * g) _ 1 (K_v.inv_mem (localIwahori_le_localIntGL v u.out.2)) K_v.one_mem
      rw [hA, hB]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [χ]; rw [hsum_I_χ, mul_zero]
  have hK_AI_Bη : localConv v K_ram A_I B_η g = 0 := by
    rw [localConv_fiber_sum v K_ram I_v (localRamBaseSubgroup_le_localIwahori v)
      (isOpen_localIwahori v) hfin_I_ram A_I B_η
      (fun x k hk ↦ by
        rw [(hA_I_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).2, hχ_ram k hk, mul_one])
      (fun x k hk ↦ by
        dsimp only [B_η, B₁]
        rw [hη_mul, hη_ram k hk, one_mul, show k * x = k * x * 1 by group,
          hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem])
      hSAI_c hSAI_s]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hterm (u : I_v ⧸ K_ram.subgroupOf I_v) :
        A_I (q.out * u.out.1) * B_η ((q.out * u.out.1)⁻¹ * g) =
          (A_I q.out * B_η (q.out⁻¹ * g)) * (η u.out.1.det * χ u.out.1) := by
      have hA : A_I (q.out * u.out.1) = A_I q.out * χ u.out.1 := (hA_I_bi u.out.1 q.out u.out.2).2
      have hB : B₁ (u.out.1⁻¹ * (q.out⁻¹ * g)) = B₁ (q.out⁻¹ * g) := by
        dsimp only [B₁]
        rw [show u.out.1⁻¹ * (q.out⁻¹ * g) = u.out.1⁻¹ * (q.out⁻¹ * g) * 1 by group]
        exact hB1_bi (q.out⁻¹ * g) _ 1 (K_v.inv_mem (localIwahori_le_localIntGL v u.out.2)) K_v.one_mem
      have hηu : η u.out.1⁻¹.det = η u.out.1.det := by
        rw [map_inv]; exact localQuadChar_inv hd hd8 hσ w hwσ hram _
      dsimp only [B_η]
      rw [hA, show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group,
        hη_mul, hηu, hB]
      ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp only [η, χ]; rw [hsum_I_detχ, mul_zero]
  exact ⟨hK_A1_Bη, hK_Aη_B1, hK_A1_BI, hK_Aη_BI, hK_AI_B1, hK_AI_Bη⟩

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
