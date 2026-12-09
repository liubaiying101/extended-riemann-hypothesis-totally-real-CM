module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormRamAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP10Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Inert and ramified non-norm vanishing

Proves `local_orbital_ramified_eq_zero_of_nonNorm` (and re-exports
`local_orbital_inert_eq_zero_of_nonNorm`): at a tamely ramified place `w` over `v` (`e = 2`,
`d % 8 = 1`), any regular `δ` with `localQuadChar F d w hwσ δ.det = -1` has vanishing
local orbital integral `O (localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n)) = 0`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

theorem local_orbital_ramified_eq_zero_of_nonNorm {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hchar : localQuadChar F d w hwσ δ.det = -1) (n : ℕ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let K_ram := localRamBaseSubgroup v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out)) = 0 := by
  intro v K_v K_ram Z_δ
  let I_v := localIwahori v
  have h2v : Valued.v (2 : New.LocField v) = 1 := QBCR.v_two_eq_one_of_ram hd8 w hram
  have hfin_S := QBCR.finite_centralizer_doubleCoset_of_reg v h2v δ hreg
  have hη_conj (g : GL (Fin 2) (New.LocField v)) :
      localQuadChar F d w hwσ (g⁻¹ * δ * g).det = -1 := by
    have hdet : (g⁻¹ * δ * g).det = δ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm g.det⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [hdet, hchar]
  obtain ⟨hI_bi, S_I, hSI_c, hSI_s⟩ := QBCR.localIwahoriTPow_biEquiv_support hd.pos hd8 hσ w hwσ hram n
  have hI_conj (g u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) :
      QBCR.localIwahoriTPow F d w hwσ n (u⁻¹ * g * u) = QBCR.localIwahoriTPow F d w hwσ n g := by
    rw [(hI_bi u (u⁻¹ * g) hu).2, (hI_bi u⁻¹ g (I_v.inv_mem hu)).1]
    have hsq : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by
      rw [← QBCR.localQuadCharVal_iwahori_mul hd.pos hd8 hσ w hwσ hram (I_v.inv_mem hu) hu, inv_mul_cancel]
      simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
        localQuadChar]
      split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
    calc localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * QBCR.localIwahoriTPow F d w hwσ n g *
            localQuadCharVal F d w hwσ (u.1 0 0)
        = (localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0)) *
            QBCR.localIwahoriTPow F d w hwσ n g := by ring
      _ = QBCR.localIwahoriTPow F d w hwσ n g := by rw [hsq, one_mul]
  have hcard_I_ram : (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) = 4 := by
    rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; norm_num
  have hcard_K_ram : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) = 4 * ((v.q : ℂ) + 1) := by
    rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; push_cast; ring
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_K_I : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIntGL_quot_localIwahori v]; positivity)
  have hfin_I_ram : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [QBCR.card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  have hk_avg_eq (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) :
      localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out) =
        ∑ k : K_v ⧸ I_v.subgroupOf K_v,
          QBCR.localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
    have hsplit_k (k : K_v ⧸ K_ram.subgroupOf K_v) :
        localRamHeckeTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1) =
          ((v.q : ℂ) + 1) * QBCR.localIwahoriTPow F d w hwσ n
            (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1) := by
      rw [QBCR.localRamHeckeTPow_decomp hd.pos hd8 hσ w hwσ hram n,
        show k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1 = (q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1) by group,
        hη_conj]
      ring
    have h_sub : (K_ram.subgroupOf K_v) ≤ (I_v.subgroupOf K_v) := fun _ hx ↦
      QBCR.localRamBaseSubgroup_le_localIwahori v hx
    let f : I_v.subgroupOf K_v →* I_v :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hf : Function.Surjective f := fun b ↦
      ⟨⟨⟨b.1, QBCR.localIwahori_le_localIntGL v b.2⟩, b.2⟩, rfl⟩
    have hcomap : (K_ram.subgroupOf I_v).comap f =
        (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) := rfl
    let eIR : I_v.subgroupOf K_v ⧸ (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) ≃
        I_v ⧸ K_ram.subgroupOf I_v :=
      hcomap ▸ QBCR.quotientComapEquiv f hf (K_ram.subgroupOf I_v)
    let eKI : (K_v ⧸ I_v.subgroupOf K_v) × (I_v ⧸ K_ram.subgroupOf I_v) ≃
        K_v ⧸ K_ram.subgroupOf K_v :=
      (Equiv.prodCongr (Equiv.refl _) eIR.symm).trans
        (QBCR.quotientTowerEquiv (K_ram.subgroupOf K_v) (I_v.subgroupOf K_v) h_sub)
    have hsum_I :
        (∑ k : K_v ⧸ K_ram.subgroupOf K_v,
            QBCR.localIwahoriTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1)) =
          4 * ∑ k : K_v ⧸ I_v.subgroupOf K_v,
            QBCR.localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
      rw [← Equiv.sum_comp eKI, Fintype.sum_prod_type]
      have hconst (k₀ : K_v ⧸ I_v.subgroupOf K_v) (u : I_v ⧸ K_ram.subgroupOf I_v) :
          QBCR.localIwahoriTPow F d w hwσ n
              ((eKI (k₀, u)).out.1⁻¹ * (q.out⁻¹ * δ * q.out) * (eKI (k₀, u)).out.1) =
            QBCR.localIwahoriTPow F d w hwσ n ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) := by
        let v₀ := eIR.symm u
        have heq : eKI (k₀, u) = QuotientGroup.mk (k₀.out * v₀.out.1) := by
          change QBCR.quotientTowerEquiv (K_ram.subgroupOf K_v) (I_v.subgroupOf K_v) h_sub (k₀, v₀) = _
          conv_lhs => rw [← Quotient.out_eq' v₀]
          rfl
        have hk : (k₀.out * v₀.out.1)⁻¹ * (eKI (k₀, u)).out ∈ K_ram.subgroupOf K_v :=
          QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (eKI (k₀, u))).symm)
        let w₀ : GL (Fin 2) (New.LocField v) :=
          v₀.out.1.1 * ((k₀.out * v₀.out.1)⁻¹ * (eKI (k₀, u)).out).1
        have hw₀ : w₀ ∈ I_v :=
          I_v.mul_mem v₀.out.2 (QBCR.localRamBaseSubgroup_le_localIwahori v hk)
        have hout : (eKI (k₀, u)).out.1 = k₀.out.1 * w₀ := by
          simp only [w₀, Subgroup.coe_mul, Subgroup.coe_inv]; group
        rw [hout, show (k₀.out.1 * w₀)⁻¹ * (q.out⁻¹ * δ * q.out) * (k₀.out.1 * w₀) =
            w₀⁻¹ * ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) * w₀ by group]
        exact hI_conj _ w₀ hw₀
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
        hcard_I_ram, ← Finset.mul_sum]
    have hq_ne : (v.q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos v.q).ne'
    change (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ)⁻¹ *
      (∑' k : K_v ⧸ K_ram.subgroupOf K_v,
        localRamHeckeTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1)) = _
    rw [tsum_fintype]
    simp_rw [hsplit_k, ← Finset.mul_sum, hsum_I, hcard_K_ram]
    field_simp [hq_ne]
  let S_all : Set (GL (Fin 2) (New.LocField v)) := (K_v : Set _) * S_I * (K_v : Set _)
  have hSall_c : IsCompact S_all :=
    ((New.isCompact_localIntGL v).mul hSI_c).mul (New.isCompact_localIntGL v)
  have hfin_all := hfin_S S_all hSall_c
  let s₀ := hfin_all.toFinset
  have hzero_K {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)} (hq : q ∉ s₀)
      (k : K_v ⧸ I_v.subgroupOf K_v) :
      QBCR.localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) = 0 := by
    have hnot : q.out⁻¹ * δ * q.out ∉ S_all := fun hmem ↦ hq (hfin_all.mem_toFinset.mpr hmem)
    by_contra h0
    exact hnot ⟨k.out.1 * ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)),
      ⟨k.out.1, k.out.2, _, hSI_s _ h0, rfl⟩, k.out.1⁻¹, K_v.inv_mem k.out.2, by group⟩
  let e := QBCR.doubleCosetIwahoriEquiv Z_δ K_v I_v (QBCR.localIwahori_le_localIntGL v)
  let s₁ := (s₀.sigma fun _ ↦ Finset.univ).map ⟨e.symm, e.symm.injective⟩
  have hzero_I {p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _)} (hp : p ∉ s₁) :
      QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) = 0 := by
    by_contra h0
    let q := (e p).1; let orb := (e p).2
    have hp_eq : p = e.symm ⟨q, orb⟩ := (e.symm_apply_apply p).symm
    have hp_mem : p.out ∈ DoubleCoset.doubleCoset (q.out * orb.out.out.1) (Z_δ : Set _) I_v :=
      DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp ((DoubleCoset.out_eq' p).trans (hp_eq.trans (by
        conv_lhs => rw [← Quotient.out_eq' orb]
        rfl))).symm)
    rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hq_mem : q.out⁻¹ * δ * q.out ∈ S_all := by
      refine ⟨(orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out),
        ⟨orb.out.out.1 * u, K_v.mul_mem orb.out.out.2 (QBCR.localIwahori_le_localIntGL v hu),
          _, hSI_s _ h0, rfl⟩,
        (orb.out.out.1 * u)⁻¹, K_v.inv_mem (K_v.mul_mem orb.out.out.2 (QBCR.localIwahori_le_localIntGL v hu)), ?_⟩
      calc (orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out) * (orb.out.out.1 * u)⁻¹
          = (orb.out.out.1 * u) * ((z * (q.out * orb.out.out.1) * u)⁻¹ * δ *
              (z * (q.out * orb.out.out.1) * u)) * (orb.out.out.1 * u)⁻¹ := by rw [hpeq]
        _ = q.out⁻¹ * (z⁻¹ * δ * z) * q.out := by group
        _ = q.out⁻¹ * δ * q.out := by rw [hzd]
    exact hp (Finset.mem_map.mpr ⟨⟨q, orb⟩,
      Finset.mem_sigma.mpr ⟨by simpa [s₀] using hq_mem, Finset.mem_univ _⟩, hp_eq.symm⟩)
  have hLHS_eq_I :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out)) =
      ∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) := by
    rw [tsum_eq_sum (s := s₀) fun q hq ↦ by
      rw [hk_avg_eq q, Finset.sum_eq_zero (fun k _ ↦ hzero_K hq k), mul_zero]]
    rw [tsum_eq_sum (s := s₁) fun p hp ↦ by rw [hzero_I hp, mul_zero]]
    rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hk_avg_eq q]
    let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
    let π : (K_v ⧸ I_v.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ I_v.subgroupOf K_v)) :=
      Quotient.mk''
    rw [← Fintype.sum_fiberwise π
      (fun k ↦ QBCR.localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun orb _ ↦ ?_
    have hconst_orb (k : {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb}) :
        QBCR.localIwahoriTPow F d w hwσ n ((q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1)) =
          QBCR.localIwahoriTPow F d w hwσ n ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
      obtain ⟨s, hs⟩ := Quotient.exact (k.2.trans (Quotient.out_eq' orb).symm)
      have hku : (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1 ∈ I_v := by
        have heq : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ I_v.subgroupOf K_v) =
            QuotientGroup.mk k.1.out :=
          (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
              s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
            (hs.trans (Quotient.out_eq' k.1).symm)
        exact (QuotientGroup.eq.mp heq : (s.1 * orb.out.out)⁻¹ * k.1.out ∈ I_v.subgroupOf K_v)
      let u := (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1
      let z := q.out * s.1.1 * q.out⁻¹
      have hzd : z⁻¹ * δ * z = δ := by
        have hcomm : δ * z = z * δ := s.2 δ rfl
        calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
          _ = z⁻¹ * (z * δ) := by rw [hcomm]
          _ = δ := by group
      have hconj : (q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1) =
          u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by
        rw [show q.out * k.1.out.1 = z * (q.out * orb.out.out.1) * u by dsimp only [z, u]; group]
        calc (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u)
            = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u := by group
          _ = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by rw [hzd]
      rw [hconj, hI_conj _ u hku]
    simp_rw [hconst_orb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    obtain ⟨hH2_le_H1, hH1_le_M, hcard_fib, hfin_H12⟩ :=
      QBCR.orbital_ramBase_orbit_fiber_index v δ q orb
    let p := e.symm ⟨q, orb⟩
    have hp_mem : p.out ∈ DoubleCoset.doubleCoset (q.out * orb.out.out.1) (Z_δ : Set _) I_v :=
      DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (by
        have hmk : DoubleCoset.mk Z_δ I_v p.out =
            DoubleCoset.mk Z_δ I_v (q.out * orb.out.out.1) := by
          rw [DoubleCoset.out_eq']; dsimp only [p, e]
          conv_lhs => rw [← Quotient.out_eq' orb]
          simp only [QBCR.doubleCosetIwahoriEquiv]
          rfl
        exact hmk.symm))
    rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hci_eq : commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) =
        commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom) := by
      rw [hpeq]; exact QBCR.commensIndex_doubleCoset_eq Z_δ I_v hz hu
    have hval_eq : QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) =
        QBCR.localIwahoriTPow F d w hwσ n ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
      rw [hpeq, show (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u) =
          u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u by group,
        hzd, hI_conj _ u hu]
    change commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        (↑(Nat.card { x : K_v ⧸ I_v.subgroupOf K_v // π x = orb }) *
          QBCR.localIwahoriTPow F d w hwσ n ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1))) =
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)
    rw [hci_eq, hval_eq, hcard_fib, ← mul_assoc,
      QBCR.commensIndex_mul_index_eq _ _ _ hH2_le_H1 hH1_le_M]
  rw [hLHS_eq_I]
  let Q_I := DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField v)))
    (I_v : Set (GL (Fin 2) (New.LocField v)))
  let e_dc : Q_I ≃ Q_I :=
    { toFun := Quotient.lift (fun x ↦ DoubleCoset.mk Z_δ I_v (x * QBCNN.wPi v)) fun x₁ x₂ h ↦
        DoubleCoset.eq.mpr (by
          rcases DoubleCoset.rel_iff.mp h with ⟨z, hz, u, hu, heq⟩
          refine ⟨z, hz, (QBCNN.wPi v)⁻¹ * u * QBCNN.wPi v, (QBCNN.wPi_norm_iwahori v hu).1, ?_⟩
          rw [heq]; group)
      invFun := Quotient.lift (fun x ↦ DoubleCoset.mk Z_δ I_v (x * (QBCNN.wPi v)⁻¹)) fun x₁ x₂ h ↦
        DoubleCoset.eq.mpr (by
          rcases DoubleCoset.rel_iff.mp h with ⟨z, hz, u, hu, heq⟩
          refine ⟨z, hz, QBCNN.wPi v * u * (QBCNN.wPi v)⁻¹, (QBCNN.wPi_norm_iwahori v hu).2, ?_⟩
          rw [heq]; group)
      left_inv := Quotient.ind fun x ↦ by
        change DoubleCoset.mk Z_δ I_v (x * QBCNN.wPi v * (QBCNN.wPi v)⁻¹) = _
        rw [show x * QBCNN.wPi v * (QBCNN.wPi v)⁻¹ = x by group]
      right_inv := Quotient.ind fun x ↦ by
        change DoubleCoset.mk Z_δ I_v (x * (QBCNN.wPi v)⁻¹ * QBCNN.wPi v) = _
        rw [show x * (QBCNN.wPi v)⁻¹ * QBCNN.wPi v = x by group] }
  let fI : Q_I → ℂ := fun p ↦
    commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
    QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)
  let O_I : ℂ := ∑' p, fI p
  have hflip (p : Q_I) : fI (e_dc p) = -fI p := by
    dsimp only [fI]
    have hp_mem : (e_dc p).out ∈ DoubleCoset.doubleCoset (p.out * QBCNN.wPi v) (Z_δ : Set _) I_v :=
      DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (by
        have hmk : DoubleCoset.mk Z_δ I_v (p.out * QBCNN.wPi v) =
            DoubleCoset.mk Z_δ I_v (e_dc p).out := by
          rw [DoubleCoset.out_eq']; conv_rhs => rw [← DoubleCoset.out_eq' p]
          dsimp only [e_dc, DoubleCoset.mk]
          rfl
        exact hmk))
    rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hIw : I_v.map (MulAut.conj (p.out * QBCNN.wPi v)).toMonoidHom =
        I_v.map (MulAut.conj p.out).toMonoidHom := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨QBCNN.wPi v * a * (QBCNN.wPi v)⁻¹, (QBCNN.wPi_norm_iwahori v ha).2, by group⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(QBCNN.wPi v)⁻¹ * a * QBCNN.wPi v, (QBCNN.wPi_norm_iwahori v ha).1, by group⟩
    have hci : commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj (e_dc p).out).toMonoidHom) =
        commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) := by
      rw [hpeq, QBCR.commensIndex_doubleCoset_eq Z_δ I_v hz hu, hIw]
    have hval : QBCR.localIwahoriTPow F d w hwσ n ((e_dc p).out⁻¹ * δ * (e_dc p).out) =
        -QBCR.localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) := by
      rw [hpeq, show (z * (p.out * QBCNN.wPi v) * u)⁻¹ * δ * (z * (p.out * QBCNN.wPi v) * u) =
          u⁻¹ * ((QBCNN.wPi v)⁻¹ * (p.out⁻¹ * (z⁻¹ * δ * z) * p.out) * QBCNN.wPi v) * u by group,
        hzd, hI_conj _ u hu, QBCNN.localIwahoriTPow_conj_wPi hd.pos hd8 hσ w hwσ hram,
        hη_conj p.out, neg_one_mul]
    exact (congrArg₂ (· * ·) hci hval).trans (mul_neg _ _)
  have hneg : O_I = -O_I := by
    calc O_I = ∑' p, fI (e_dc p) := (e_dc.tsum_eq fI).symm
      _ = ∑' p, -fI p := tsum_congr hflip
      _ = -O_I := tsum_neg
  have h2O : (2 : ℂ) * O_I = 0 := by
    calc (2 : ℂ) * O_I = O_I + O_I := two_mul O_I
      _ = O_I + -O_I := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel O_I
  exact (mul_eq_zero.mp h2O).resolve_left two_ne_zero

end Lib.HilbertGalois
