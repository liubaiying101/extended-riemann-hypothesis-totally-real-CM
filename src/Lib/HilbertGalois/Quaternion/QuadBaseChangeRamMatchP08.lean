module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08Aux1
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

lemma localRamHeckeTPow_decomp {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localRamHeckeTPow F d w hwσ n g =
      (1 + localQuadChar F d w hwσ g.det) *
        localConvPow (w.below F) (New.localIntGL (Fin 2) (w.below F))
          (localSphericalHeckeT (w.below F)) n g +
      ((w.below F).q + 1 : ℂ) * localIwahoriTPow F d w hwσ n g := by
  let v := w.below F
  let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v
  let K_ram := localRamBaseSubgroup v
  let η := localQuadChar F d w hwσ
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_ram (k : GL (Fin 2) (New.LocField v)) (hk : k ∈ K_ram) : χ k = 1 :=
    (localQuadCharVal_ramBase hd hd8 hσ w hwσ hram hk).1
  have hχ_sq (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) : χ u * χ u⁻¹ = 1 := by
    rw [← localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
  have hcard_K_ram : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) = 4 * ((v.q : ℂ) + 1) := by
    rw [card_localIntGL_quot_ramBase hd8 w hram]; push_cast; ring
  have hcard_I_ram : (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) = 4 := by
    rw [card_localIwahori_quot_ramBase hd8 w hram]; norm_num
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_I_ram : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  induction n generalizing g with
  | zero =>
    simp only [localRamHeckeTPow, localRamUnitFn, localConvPow, localIwahoriTPow]
    split_ifs <;> ring
  | succ n ih =>
    let A₁ := localSphericalHeckeT v
    let A_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ η x.det * A₁ x
    let A_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * (localIwahoriU1 F d w hwσ x + localIwahoriU2 F d w hwσ x)
    let B₁ := localConvPow v K_v (localSphericalHeckeT v) n
    let B_η : GL (Fin 2) (New.LocField v) → ℂ := fun x ↦ η x.det * B₁ x
    let B_I : GL (Fin 2) (New.LocField v) → ℂ :=
      fun x ↦ ((v.q : ℂ) + 1) * localIwahoriTPow F d w hwσ n x
    have hT_eq : ∀ x, localRamHeckeTFn F d w hwσ x = A₁ x + A_η x + A_I x := fun x ↦ by
      dsimp only [localRamHeckeTFn, localSphericalHeckeT, A₁, A_η, A_I,
        localIwahoriU1, localIwahoriU2]
      split_ifs <;> ring
    have hP_eq : ∀ x, localRamHeckeTPow F d w hwσ n x = B₁ x + B_η x + B_I x := fun x ↦ by
      rw [ih x]; dsimp only [B₁, B_η, B_I]; ring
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
    have hKram_summable {φ ψ : GL (Fin 2) (New.LocField v) → ℂ} {S : Set _} (hS : IsCompact S)
        (hsupp : ∀ x, φ x ≠ 0 → x ∈ S) :
        Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦ φ r.out * ψ (r.out⁻¹ * g)) := by
      let e := quotientTowerEquiv K_ram K_v hKram_le_K
      have hfin_q := finite_coset_of_isCompact_isOpen K_v (New.isOpen_localIntGL v) hS
      have hfin_r : {r : GL (Fin 2) (New.LocField v) ⧸ K_ram |
          φ r.out * ψ (r.out⁻¹ * g) ≠ 0}.Finite := by
        refine (hfin_q.prod Set.finite_univ |>.image e).subset fun r hr ↦ ?_
        rcases e.surjective r with ⟨⟨q, u⟩, rfl⟩
        have heq : e (q, u) = QuotientGroup.mk (q.out * u.out.1) := by
          conv_lhs => rw [← Quotient.out_eq' u]
          rfl
        have hk : (q.out * u.out.1)⁻¹ * (e (q, u)).out ∈ K_ram :=
          QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e (q, u))).symm)
        have hmem : (e (q, u)).out ∈ S := hsupp _ (left_ne_zero_of_mul hr)
        have hmem' : q.out * (u.out.1 * ((q.out * u.out.1)⁻¹ * (e (q, u)).out)) ∈ S := by
          rwa [show q.out * (u.out.1 * ((q.out * u.out.1)⁻¹ * (e (q, u)).out)) =
            (e (q, u)).out by group]
        exact ⟨⟨q, u⟩, ⟨⟨_, K_v.mul_mem u.out.2 (hKram_le_K hk), hmem'⟩, Set.mem_univ _⟩, rfl⟩
      exact summable_of_ne_finset_zero (s := hfin_r.toFinset) fun r hr ↦ by
        by_contra hne; exact hr (hfin_r.mem_toFinset.mpr hne)
    have hsum_A1_B1 : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A₁ r.out * B₁ (r.out⁻¹ * g)) := hKram_summable hSA1_c hSA1_s
    have hsum_A1_Bη : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A₁ r.out * B_η (r.out⁻¹ * g)) := hKram_summable hSA1_c hSA1_s
    have hsum_A1_BI : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A₁ r.out * B_I (r.out⁻¹ * g)) := hKram_summable hSA1_c hSA1_s
    have hsum_Aη_B1 : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_η r.out * B₁ (r.out⁻¹ * g)) :=
      hKram_summable hSA1_c fun x hx ↦ hSA1_s x (right_ne_zero_of_mul hx)
    have hsum_Aη_Bη : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_η r.out * B_η (r.out⁻¹ * g)) :=
      hKram_summable hSA1_c fun x hx ↦ hSA1_s x (right_ne_zero_of_mul hx)
    have hsum_Aη_BI : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_η r.out * B_I (r.out⁻¹ * g)) :=
      hKram_summable hSA1_c fun x hx ↦ hSA1_s x (right_ne_zero_of_mul hx)
    have hsum_AI_B1 : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_I r.out * B₁ (r.out⁻¹ * g)) := hKram_summable hSAI_c hSAI_s
    have hsum_AI_Bη : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_I r.out * B_η (r.out⁻¹ * g)) := hKram_summable hSAI_c hSAI_s
    have hsum_AI_BI : Summable (fun r : GL (Fin 2) (New.LocField v) ⧸ K_ram ↦
        A_I r.out * B_I (r.out⁻¹ * g)) := hKram_summable hSAI_c hSAI_s
    have hsplit : localConv v K_ram (localRamHeckeTFn F d w hwσ) (localRamHeckeTPow F d w hwσ n) g =
        localConv v K_ram A₁ B₁ g + localConv v K_ram A₁ B_η g + localConv v K_ram A₁ B_I g +
        (localConv v K_ram A_η B₁ g + localConv v K_ram A_η B_η g + localConv v K_ram A_η B_I g) +
        (localConv v K_ram A_I B₁ g + localConv v K_ram A_I B_η g + localConv v K_ram A_I B_I g) := by
      simp only [localConv, hT_eq, hP_eq]
      have h_exp (r : GL (Fin 2) (New.LocField v) ⧸ K_ram) :
          (A₁ r.out + A_η r.out + A_I r.out) *
            (B₁ (r.out⁻¹ * g) + B_η (r.out⁻¹ * g) + B_I (r.out⁻¹ * g)) =
          A₁ r.out * B₁ (r.out⁻¹ * g) + A₁ r.out * B_η (r.out⁻¹ * g) + A₁ r.out * B_I (r.out⁻¹ * g) +
          (A_η r.out * B₁ (r.out⁻¹ * g) + A_η r.out * B_η (r.out⁻¹ * g) + A_η r.out * B_I (r.out⁻¹ * g)) +
          (A_I r.out * B₁ (r.out⁻¹ * g) + A_I r.out * B_η (r.out⁻¹ * g) + A_I r.out * B_I (r.out⁻¹ * g)) := by
        ring
      simp_rw [h_exp]
      rw [Summable.tsum_add ((hsum_A1_B1.add hsum_A1_Bη).add hsum_A1_BI |>.add
            ((hsum_Aη_B1.add hsum_Aη_Bη).add hsum_Aη_BI)) ((hsum_AI_B1.add hsum_AI_Bη).add hsum_AI_BI),
        Summable.tsum_add ((hsum_A1_B1.add hsum_A1_Bη).add hsum_A1_BI)
            ((hsum_Aη_B1.add hsum_Aη_Bη).add hsum_Aη_BI),
        Summable.tsum_add (hsum_A1_B1.add hsum_A1_Bη) hsum_A1_BI,
        Summable.tsum_add hsum_A1_B1 hsum_A1_Bη,
        Summable.tsum_add (hsum_Aη_B1.add hsum_Aη_Bη) hsum_Aη_BI,
        Summable.tsum_add hsum_Aη_B1 hsum_Aη_Bη,
        Summable.tsum_add (hsum_AI_B1.add hsum_AI_Bη) hsum_AI_BI,
        Summable.tsum_add hsum_AI_B1 hsum_AI_Bη]
    have hK_A1_B1 : localConv v K_ram A₁ B₁ g =
        (4 * ((v.q : ℂ) + 1)) * localConv v K_v A₁ B₁ g := by
      rw [localConv_fiber_sum v K_ram K_v hKram_le_K (New.isOpen_localIntGL v) hfin_K_ram
        A₁ B₁ (fun x k hk ↦ by simpa using hA1_bi x 1 k K_v.one_mem (hKram_le_K hk))
        (fun x k hk ↦ by simpa using hB1_bi x k 1 (hKram_le_K hk) K_v.one_mem) hSA1_c hSA1_s]
      calc ∑' q : GL (Fin 2) (New.LocField v) ⧸ K_v,
              ∑ u : K_v ⧸ K_ram.subgroupOf K_v, A₁ (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g)
          = ∑' q : GL (Fin 2) (New.LocField v) ⧸ K_v,
              (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) * (A₁ q.out * B₁ (q.out⁻¹ * g)) := by
              refine tsum_congr fun q ↦ ?_
              have hconst : ∀ u : K_v ⧸ K_ram.subgroupOf K_v,
                  A₁ (q.out * u.out.1) * B₁ ((q.out * u.out.1)⁻¹ * g) = A₁ q.out * B₁ (q.out⁻¹ * g) := by
                intro u
                dsimp only [A₁, B₁]
                rw [show q.out * u.out.1 = 1 * q.out * u.out.1 by group, hA1_bi _ 1 _ K_v.one_mem u.out.2,
                  one_mul, show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) * 1 by group,
                  hB1_bi _ _ 1 (K_v.inv_mem u.out.2) K_v.one_mem]
              simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
        _ = (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) * localConv v K_v A₁ B₁ g := tsum_mul_left
        _ = (4 * ((v.q : ℂ) + 1)) * localConv v K_v A₁ B₁ g := by rw [hcard_K_ram]
    have hK_Aη_Bη : localConv v K_ram A_η B_η g =
        η g.det * localConv v K_ram A₁ B₁ g := by
      simp only [localConv]
      rw [← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_
      simp only [A_η, B_η]
      have hdet : η r.out.det * η (r.out⁻¹ * g).det = η g.det := by
        rw [← localQuadChar_mul hd hd8 hσ w hwσ hram, ← map_mul, mul_inv_cancel_left]
      calc η r.out.det * A₁ r.out * (η (r.out⁻¹ * g).det * B₁ (r.out⁻¹ * g))
          = (η r.out.det * η (r.out⁻¹ * g).det) * (A₁ r.out * B₁ (r.out⁻¹ * g)) := by ring
        _ = η g.det * (A₁ r.out * B₁ (r.out⁻¹ * g)) := by rw [hdet]
    obtain ⟨hK_A1_Bη, hK_Aη_B1, hK_A1_BI, hK_Aη_BI, hK_AI_B1, hK_AI_Bη⟩ :=
      localRamHeckeTPow_cross_zero hd hd8 hσ w hwσ hram n g
    have hK_AI_BI : localConv v K_ram A_I B_I g =
        4 * ((v.q : ℂ) + 1) ^ 2 * localIwahoriTPow F d w hwσ (n + 1) g := by
      rw [localConv_fiber_sum v K_ram I_v (localRamBaseSubgroup_le_localIwahori v)
        (isOpen_localIwahori v) hfin_I_ram A_I B_I
        (fun x k hk ↦ by
          rw [(hA_I_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).2, hχ_ram k hk, mul_one])
        (fun x k hk ↦ by
          dsimp only [B_I]
          rw [(hBI_bi k x (localRamBaseSubgroup_le_localIwahori v hk)).1,
            show localQuadCharVal F d w hwσ (k.1 0 0) = 1 from hχ_ram k hk, one_mul])
        hSAI_c hSAI_s]
      have hterm (q : GL (Fin 2) (New.LocField v) ⧸ I_v) (u : I_v ⧸ K_ram.subgroupOf I_v) :
          A_I (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g) =
            ((v.q : ℂ) + 1) ^ 2 *
              ((localIwahoriU1 F d w hwσ q.out + localIwahoriU2 F d w hwσ q.out) *
                localIwahoriTPow F d w hwσ n (q.out⁻¹ * g)) := by
        have hA : A_I (q.out * u.out.1) = A_I q.out * χ u.out.1 := (hA_I_bi u.out.1 q.out u.out.2).2
        have hB : B_I ((q.out * u.out.1)⁻¹ * g) = χ u.out.1⁻¹ * B_I (q.out⁻¹ * g) := by
          rw [show (q.out * u.out.1)⁻¹ * g = u.out.1⁻¹ * (q.out⁻¹ * g) by group]
          simp only [B_I, (hBI_bi u.out.1⁻¹ (q.out⁻¹ * g) (I_v.inv_mem u.out.2)).1]; ring
        rw [hA, hB]
        calc A_I q.out * χ u.out.1 * (χ u.out.1⁻¹ * B_I (q.out⁻¹ * g))
            = (A_I q.out * B_I (q.out⁻¹ * g)) * (χ u.out.1 * χ u.out.1⁻¹) := by ring
          _ = A_I q.out * B_I (q.out⁻¹ * g) := by rw [hχ_sq u.out.1 u.out.2, mul_one]
          _ = ((v.q : ℂ) + 1) ^ 2 *
              ((localIwahoriU1 F d w hwσ q.out + localIwahoriU2 F d w hwσ q.out) *
                localIwahoriTPow F d w hwσ n (q.out⁻¹ * g)) := by
              simp only [A_I, B_I]; ring
      calc ∑' q : GL (Fin 2) (New.LocField v) ⧸ I_v,
              ∑ u : I_v ⧸ K_ram.subgroupOf I_v, A_I (q.out * u.out.1) * B_I ((q.out * u.out.1)⁻¹ * g)
          = ∑' q : GL (Fin 2) (New.LocField v) ⧸ I_v,
              (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) * (((v.q : ℂ) + 1) ^ 2 *
                ((localIwahoriU1 F d w hwσ q.out + localIwahoriU2 F d w hwσ q.out) *
                  localIwahoriTPow F d w hwσ n (q.out⁻¹ * g))) := by
              refine tsum_congr fun q ↦ ?_
              simp_rw [hterm q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Fintype.card_eq_nat_card]
        _ = (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) * (((v.q : ℂ) + 1) ^ 2 *
              localIwahoriTPow F d w hwσ (n + 1) g) := by
              dsimp only [v, I_v]
              simp only [localIwahoriTPow, localConv, ← tsum_mul_left]
        _ = 4 * ((v.q : ℂ) + 1) ^ 2 * localIwahoriTPow F d w hwσ (n + 1) g := by
              rw [hcard_I_ram]; ring
    have hq_ne : (v.q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos v.q).ne'
    change localConvNorm v K_ram (localRamHeckeTFn F d w hwσ) (localRamHeckeTPow F d w hwσ n) g =
      (1 + η g.det) * localConvPow v K_v (localSphericalHeckeT v) (n + 1) g +
      ((v.q : ℂ) + 1) * localIwahoriTPow F d w hwσ (n + 1) g
    rw [localConvNorm, hsplit, hK_A1_Bη, hK_A1_BI, hK_Aη_B1, hK_Aη_BI, hK_AI_B1, hK_AI_Bη,
      hK_Aη_Bη, hK_A1_B1, hK_AI_BI]
    change (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ)⁻¹ *
        ((4 * ((v.q : ℂ) + 1)) * localConv v K_v (localSphericalHeckeT v) B₁ g + 0 + 0 +
          (0 + η g.det * ((4 * ((v.q : ℂ) + 1)) * localConv v K_v (localSphericalHeckeT v) B₁ g) + 0) +
          (0 + 0 + 4 * ((v.q : ℂ) + 1) ^ 2 * localIwahoriTPow F d w hwσ (n + 1) g)) = _
    rw [hcard_K_ram]
    change (4 * ((v.q : ℂ) + 1))⁻¹ * _ =
      (1 + η g.det) * localConv v K_v (localSphericalHeckeT v) B₁ g +
      ((v.q : ℂ) + 1) * localIwahoriTPow F d w hwσ (n + 1) g
    field_simp [hq_ne]
    ring

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
