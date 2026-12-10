module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP08
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP10Aux1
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

lemma orbital_localKAvg_ramBase {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hfin_S : ∀ S : Set (GL (Fin 2) (New.LocField (w.below F))), IsCompact S →
      Set.Finite {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _)
          (New.localIntGL (Fin 2) (w.below F) : Set _) |
        q.out⁻¹ * δ * q.out ∈ S})
    (n : ℕ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let K_ram := localRamBaseSubgroup v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out)) =
    2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out)) +
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)) := by
  intro v K_v I_v K_ram Z_δ
  have hη_delta : localQuadChar F d w hwσ δ.det = 1 := localQuadChar_norm_det w hwσ γ δ hnorm
  have hη_conj (g : GL (Fin 2) (New.LocField v)) :
      localQuadChar F d w hwσ (g⁻¹ * δ * g).det = 1 := by
    have hdet : (g⁻¹ * δ * g).det = δ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm (g.det⁻¹), mul_assoc, inv_mul_cancel, mul_one]
    rw [hdet, hη_delta]
  obtain ⟨hT_bi, S_T, hST_c, hST_s⟩ := localConvPow_spherical_biinv_support v n
  obtain ⟨hI_bi, S_I, hSI_c, hSI_s⟩ := localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram n
  have hI_conj (g : GL (Fin 2) (New.LocField v)) (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) :
      localIwahoriTPow F d w hwσ n (u⁻¹ * g * u) = localIwahoriTPow F d w hwσ n g := by
    rw [(hI_bi u (u⁻¹ * g) hu).2, (hI_bi u⁻¹ g (I_v.inv_mem hu)).1]
    have hsq : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by
      rw [← localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram (I_v.inv_mem hu) hu, inv_mul_cancel]
      simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
        localQuadChar]
      split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
    calc localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localIwahoriTPow F d w hwσ n g *
            localQuadCharVal F d w hwσ (u.1 0 0)
        = (localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0)) *
            localIwahoriTPow F d w hwσ n g := by ring
      _ = localIwahoriTPow F d w hwσ n g := by rw [hsq, one_mul]
  have hcard_K_I : (Nat.card (K_v ⧸ I_v.subgroupOf K_v) : ℂ) = (v.q : ℂ) + 1 := by
    rw [card_localIntGL_quot_localIwahori v]; push_cast; ring
  have hcard_I_ram : (Nat.card (I_v ⧸ K_ram.subgroupOf I_v) : ℂ) = 4 := by
    rw [card_localIwahori_quot_ramBase hd8 w hram]; norm_num
  have hcard_K_ram : (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) = 4 * ((v.q : ℂ) + 1) := by
    rw [card_localIntGL_quot_ramBase hd8 w hram]; push_cast; ring
  have hfin_K_ram : Finite (K_v ⧸ K_ram.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_ramBase hd8 w hram]; positivity)
  have hfin_K_I : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; positivity)
  have hfin_I_ram : Finite (I_v ⧸ K_ram.subgroupOf I_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIwahori_quot_ramBase hd8 w hram]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ K_ram.subgroupOf K_v)
  let _ := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
  let _ := Fintype.ofFinite (I_v ⧸ K_ram.subgroupOf I_v)
  have hk_avg_eq (q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)) :
      localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out) =
        2 * localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) +
        ∑ k : K_v ⧸ I_v.subgroupOf K_v,
          localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
    have hsplit_k (k : K_v ⧸ K_ram.subgroupOf K_v) :
        localRamHeckeTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1) =
          2 * localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) +
          ((v.q : ℂ) + 1) * localIwahoriTPow F d w hwσ n
            (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1) := by
      rw [localRamHeckeTPow_decomp hd hd8 hσ w hwσ hram n,
        show k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1 = (q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1) by group,
        hη_conj, show (q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1) =
          k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1 by group,
        hT_bi (q.out⁻¹ * δ * q.out) k.out.1⁻¹ k.out.1 (K_v.inv_mem k.out.2) k.out.2]
      ring
    have hsum_split :
        (∑' k : K_v ⧸ K_ram.subgroupOf K_v,
            localRamHeckeTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1)) =
          (Nat.card (K_v ⧸ K_ram.subgroupOf K_v) : ℂ) *
            (2 * localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out)) +
          ((v.q : ℂ) + 1) * (∑ k : K_v ⧸ K_ram.subgroupOf K_v,
            localIwahoriTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1)) := by
      rw [tsum_fintype]
      simp_rw [hsplit_k, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_eq_nat_card, Finset.mul_sum]
    have h_sub : (K_ram.subgroupOf K_v) ≤ (I_v.subgroupOf K_v) := fun x hx ↦
      localRamBaseSubgroup_le_localIwahori v hx
    let f : I_v.subgroupOf K_v →* I_v :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hf : Function.Surjective f := fun b ↦
      ⟨⟨⟨b.1, localIwahori_le_localIntGL v b.2⟩, b.2⟩, rfl⟩
    have hcomap : (K_ram.subgroupOf I_v).comap f =
        (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) := rfl
    let eIR : I_v.subgroupOf K_v ⧸ (K_ram.subgroupOf K_v).subgroupOf (I_v.subgroupOf K_v) ≃
        I_v ⧸ K_ram.subgroupOf I_v := hcomap ▸ quotientComapEquiv f hf (K_ram.subgroupOf I_v)
    let eKI : (K_v ⧸ I_v.subgroupOf K_v) × (I_v ⧸ K_ram.subgroupOf I_v) ≃
        K_v ⧸ K_ram.subgroupOf K_v :=
      (Equiv.prodCongr (Equiv.refl _) eIR.symm).trans
        (quotientTowerEquiv (K_ram.subgroupOf K_v) (I_v.subgroupOf K_v) h_sub)
    have hsum_I :
        (∑ k : K_v ⧸ K_ram.subgroupOf K_v,
            localIwahoriTPow F d w hwσ n (k.out.1⁻¹ * (q.out⁻¹ * δ * q.out) * k.out.1)) =
          4 * ∑ k : K_v ⧸ I_v.subgroupOf K_v,
            localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
      rw [← Equiv.sum_comp eKI, Fintype.sum_prod_type]
      have hconst (k₀ : K_v ⧸ I_v.subgroupOf K_v) (u : I_v ⧸ K_ram.subgroupOf I_v) :
          localIwahoriTPow F d w hwσ n
              ((eKI (k₀, u)).out.1⁻¹ * (q.out⁻¹ * δ * q.out) * (eKI (k₀, u)).out.1) =
            localIwahoriTPow F d w hwσ n ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) := by
        let v₀ := eIR.symm u
        have heq : eKI (k₀, u) = QuotientGroup.mk (k₀.out * v₀.out.1) := by
          change quotientTowerEquiv (K_ram.subgroupOf K_v) (I_v.subgroupOf K_v) h_sub (k₀, v₀) = _
          conv_lhs => rw [← Quotient.out_eq' v₀]
          rfl
        have hk : (k₀.out * v₀.out.1)⁻¹ * (eKI (k₀, u)).out ∈ K_ram.subgroupOf K_v :=
          QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (eKI (k₀, u))).symm)
        let w₀ : GL (Fin 2) (New.LocField v) :=
          v₀.out.1.1 * ((k₀.out * v₀.out.1)⁻¹ * (eKI (k₀, u)).out).1
        have hw₀ : w₀ ∈ I_v :=
          I_v.mul_mem v₀.out.2 (localRamBaseSubgroup_le_localIwahori v hk)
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
    rw [hsum_split, hsum_I, hcard_K_ram]
    field_simp [hq_ne]
  let S_all : Set (GL (Fin 2) (New.LocField v)) :=
    S_T ∪ ((K_v : Set _) * S_I * (K_v : Set _))
  have hSall_c : IsCompact S_all :=
    hST_c.union (((New.isCompact_localIntGL v).mul hSI_c).mul (New.isCompact_localIntGL v))
  have hfin_all : {q : DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField v))) (K_v : Set (GL (Fin 2) (New.LocField v))) |
      q.out⁻¹ * δ * q.out ∈ S_all}.Finite := hfin_S S_all hSall_c
  let s₀ := hfin_all.toFinset
  have hzero_K {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)} (hq : q ∉ s₀) :
      localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out) = 0 ∧
      (∀ k : K_v ⧸ I_v.subgroupOf K_v,
        localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) = 0) := by
    have hnot : q.out⁻¹ * δ * q.out ∉ S_all := fun hmem ↦
      hq (hfin_all.mem_toFinset.mpr hmem)
    refine ⟨by_contra fun h0 ↦ hnot (Or.inl (hST_s _ h0)), fun k ↦ by_contra fun h0 ↦ hnot ?_⟩
    refine Or.inr ⟨k.out.1 * ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)),
      ⟨k.out.1, k.out.2, _, hSI_s _ h0, rfl⟩, k.out.1⁻¹, K_v.inv_mem k.out.2, by group⟩
  have hLHS_fin :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localKAvg v K_ram (localRamHeckeTPow F d w hwσ n) (q.out⁻¹ * δ * q.out)) =
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localSphericalHeckeT v) n (q.out⁻¹ * δ * q.out)) +
      ∑ q ∈ s₀,
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ∑ k : K_v ⧸ I_v.subgroupOf K_v,
          localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
    rw [tsum_eq_sum (s := s₀) fun q hq ↦ by
      rw [hk_avg_eq q, (hzero_K hq).1, mul_zero, zero_add,
        Finset.sum_eq_zero (fun k _ ↦ (hzero_K hq).2 k), mul_zero]]
    rw [tsum_eq_sum (s := s₀) fun q hq ↦ by rw [(hzero_K hq).1, mul_zero]]
    simp_rw [hk_avg_eq, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  let e := doubleCosetIwahoriEquiv Z_δ K_v I_v (localIwahori_le_localIntGL v)
  let s₁ := (s₀.sigma fun _ ↦ Finset.univ).map ⟨e.symm, e.symm.injective⟩
  have hzero_I {p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _)} (hp : p ∉ s₁) :
      localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) = 0 := by
    by_contra h0
    have hpSI : p.out⁻¹ * δ * p.out ∈ S_I := hSI_s _ h0
    let q := (e p).1
    let orb := (e p).2
    have hp_eq : p = e.symm ⟨q, orb⟩ := (e.symm_apply_apply p).symm
    have hp_mem : p.out ∈ DoubleCoset.doubleCoset (q.out * orb.out.out.1) (Z_δ : Set _) I_v := by
      have hmk : DoubleCoset.mk Z_δ I_v p.out = DoubleCoset.mk Z_δ I_v (q.out * orb.out.out.1) := by
        conv_lhs => rw [DoubleCoset.out_eq', hp_eq, ← Quotient.out_eq' orb]
        rfl
      exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
    rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
    have hq_mem : q.out⁻¹ * δ * q.out ∈ S_all := by
      refine Or.inr ⟨(orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out),
        ⟨orb.out.out.1 * u, K_v.mul_mem orb.out.out.2 (localIwahori_le_localIntGL v hu), _, hpSI, rfl⟩,
        (orb.out.out.1 * u)⁻¹, K_v.inv_mem (K_v.mul_mem orb.out.out.2 (localIwahori_le_localIntGL v hu)), ?_⟩
      have hzd : z⁻¹ * δ * z = δ := by
        have hcomm : δ * z = z * δ := hz δ rfl
        calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
          _ = z⁻¹ * (z * δ) := by rw [hcomm]
          _ = δ := by group
      calc (orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out) * (orb.out.out.1 * u)⁻¹
          = (orb.out.out.1 * u) * ((z * (q.out * orb.out.out.1) * u)⁻¹ * δ *
              (z * (q.out * orb.out.out.1) * u)) * (orb.out.out.1 * u)⁻¹ := by rw [hpeq]
        _ = q.out⁻¹ * (z⁻¹ * δ * z) * q.out := by group
        _ = q.out⁻¹ * δ * q.out := by rw [hzd]
    have hq_s0 : q ∈ s₀ := by simpa [s₀] using hq_mem
    exact hp (Finset.mem_map.mpr ⟨⟨q, orb⟩, Finset.mem_sigma.mpr ⟨hq_s0, Finset.mem_univ _⟩,
      hp_eq.symm⟩)
  have hRHS_fin :
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out)) =
      ∑ q ∈ s₀, ∑ orb : Quotient (MulAction.orbitRel
          ((Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype)
          (K_v ⧸ I_v.subgroupOf K_v)),
        commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ I_v.map (MulAut.conj (e.symm ⟨q, orb⟩).out).toMonoidHom) *
        localIwahoriTPow F d w hwσ n ((e.symm ⟨q, orb⟩).out⁻¹ * δ * (e.symm ⟨q, orb⟩).out) := by
    rw [tsum_eq_sum (s := s₁) fun p hp ↦ by rw [hzero_I hp, mul_zero]]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  rw [hLHS_fin, hRHS_fin]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
  let π : (K_v ⧸ I_v.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ I_v.subgroupOf K_v)) :=
    Quotient.mk''
  rw [← Fintype.sum_fiberwise π
    (fun k ↦ localIwahoriTPow F d w hwσ n ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  have hconst_orb (k : {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb}) :
      localIwahoriTPow F d w hwσ n ((q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1)) =
        localIwahoriTPow F d w hwσ n ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    have hrel : π k.1 = π orb.out := k.2.trans (Quotient.out_eq' orb).symm
    obtain ⟨s, hs⟩ := Quotient.exact hrel
    change s • orb.out = k.1 at hs
    have hku : (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1 ∈ I_v := by
      have heq : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ I_v.subgroupOf K_v) =
          QuotientGroup.mk k.1.out :=
        (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
            s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
          (hs.trans (Quotient.out_eq' k.1).symm)
      exact (QuotientGroup.eq.mp heq : (s.1 * orb.out.out)⁻¹ * k.1.out ∈ I_v.subgroupOf K_v)
    let u := (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1
    let z := q.out * s.1.1 * q.out⁻¹
    have hz : z ∈ Z_δ := s.2
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hconj : (q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1) =
        u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by
      have hk_eq : q.out * k.1.out.1 = z * (q.out * orb.out.out.1) * u := by
        dsimp only [z, u]; group
      rw [hk_eq]
      calc (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u)
          = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u := by group
        _ = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by rw [hzd]
    rw [hconj, hI_conj _ u hku]
  simp_rw [hconst_orb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  let H₁ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom
  let H₂ : Subgroup (GL (Fin 2) (New.LocField v)) :=
    Z_δ ⊓ I_v.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom
  obtain ⟨hH2_le_H1, hH1_le_M, hcard_fib, hfin_H12⟩ :=
    orbital_ramBase_orbit_fiber_index v δ q orb
  let p := e.symm ⟨q, orb⟩
  have hp_mem : p.out ∈ DoubleCoset.doubleCoset (q.out * orb.out.out.1) (Z_δ : Set _) I_v := by
    have hmk : DoubleCoset.mk Z_δ I_v p.out = DoubleCoset.mk Z_δ I_v (q.out * orb.out.out.1) := by
      rw [DoubleCoset.out_eq']
      dsimp only [p]
      conv_lhs => rw [← Quotient.out_eq' orb]
      rfl
    exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
  rcases DoubleCoset.mem_doubleCoset.mp hp_mem with ⟨z, hz, u, hu, hpeq⟩
  have hci_eq : commensIndex (maxCompactSubgroup Z_δ)
        (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_δ) H₂ := by
    rw [hpeq]
    exact commensIndex_doubleCoset_eq Z_δ I_v hz hu
  have hval_eq : localIwahoriTPow F d w hwσ n (p.out⁻¹ * δ * p.out) =
      localIwahoriTPow F d w hwσ n ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    rw [hpeq, show (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u) =
        u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u by group,
      hzd, hI_conj _ u hu]
  rw [hci_eq, hval_eq, hcard_fib, ← mul_assoc, commensIndex_mul_index_eq _ H₁ H₂ hH2_le_H1 hH1_le_M]

end RamHeckeDecomp

section UniformRecurrence

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

end UniformRecurrence

end Lib.HilbertGalois.QBCR
