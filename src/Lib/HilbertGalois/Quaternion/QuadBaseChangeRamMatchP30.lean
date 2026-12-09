module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP21
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma card_orbit_fiber_eq_index {G : Type*} [Group G] (Z K I : Subgroup G)
    (q : DoubleCoset.Quotient (Z : Set G) (K : Set G))
    (orb : Quotient (MulAction.orbitRel
      ((Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype) (K ⧸ I.subgroupOf K))) :
    Nat.card {x : K ⧸ I.subgroupOf K // (Quotient.mk'' x : Quotient (MulAction.orbitRel
      ((Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype) (K ⧸ I.subgroupOf K))) = orb} =
      Nat.card ((Z ⊓ K.map (MulAut.conj q.out).toMonoidHom : Subgroup G) ⧸
        (Z ⊓ I.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom).subgroupOf
          (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom)) := by
  let S_q : Subgroup K := (Z.comap (MulAut.conj q.out).toMonoidHom).comap K.subtype
  let π : (K ⧸ I.subgroupOf K) → Quotient (MulAction.orbitRel S_q (K ⧸ I.subgroupOf K)) :=
    Quotient.mk''
  let Stab := MulAction.stabilizer S_q orb.out
  have hs_mem (s : S_q) : π (s • orb.out) = orb :=
    (Quotient.sound (s := MulAction.orbitRel S_q (K ⧸ I.subgroupOf K))
      (MulAction.mem_orbit_iff.mpr ⟨s, rfl⟩)).trans (Quotient.out_eq' orb)
  have h_ex (x : {y : K ⧸ I.subgroupOf K // π y = orb}) : ∃ s : S_q, s • orb.out = x.1 :=
    MulAction.mem_orbit_iff.mp (Quotient.exact (x.2.trans (Quotient.out_eq' orb).symm))
  let e₁ : S_q ⧸ Stab ≃ {x : K ⧸ I.subgroupOf K // π x = orb} :=
    { toFun := Quotient.lift
        (fun s : S_q ↦ ⟨s • orb.out, hs_mem s⟩)
        fun s₁ s₂ h ↦ Subtype.ext (by
          have h12 : s₁⁻¹ * s₂ ∈ Stab := QuotientGroup.leftRel_apply.mp h
          rw [MulAction.mem_stabilizer_iff] at h12
          calc s₁ • orb.out = s₁ • ((s₁⁻¹ * s₂) • orb.out) := by rw [h12]
            _ = s₂ • orb.out := by rw [← mul_smul]; simp)
      invFun := fun x ↦ QuotientGroup.mk (h_ex x).choose
      left_inv := Quotient.ind fun s ↦ QuotientGroup.eq.mpr (by
        change (h_ex ⟨s • orb.out, hs_mem s⟩).choose⁻¹ * s ∈ Stab
        have hsp : s • orb.out = (h_ex ⟨s • orb.out, hs_mem s⟩).choose • orb.out :=
          (h_ex ⟨s • orb.out, hs_mem s⟩).choose_spec.symm
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        exact (congrArg ((h_ex ⟨s • orb.out, hs_mem s⟩).choose⁻¹ • ·) hsp).trans
          (inv_smul_smul _ _))
      right_inv := fun x ↦ Subtype.ext (h_ex x).choose_spec }
  let H₁ : Subgroup G := Z ⊓ K.map (MulAut.conj q.out).toMonoidHom
  let H₂ : Subgroup G := Z ⊓ I.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom
  let φ : S_q →* H₁ :=
    { toFun := fun s ↦ ⟨q.out * s.1.1 * q.out⁻¹, s.2, s.1.1, s.1.2, rfl⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (by
        change q.out * (s₁.1.1 * s₂.1.1) * q.out⁻¹ =
          (q.out * s₁.1.1 * q.out⁻¹) * (q.out * s₂.1.1 * q.out⁻¹)
        group) }
  have hφ_surj : Function.Surjective φ := fun ⟨x, hxZ, k, hkK, hxk⟩ ↦ by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxk
    exact ⟨⟨⟨k, hkK⟩, by change q.out * k * q.out⁻¹ ∈ Z; exact hxk ▸ hxZ⟩, Subtype.ext hxk⟩
  have hφ_comap : (H₂.subgroupOf H₁).comap φ = Stab := by
    ext s
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
    change q.out * s.1.1 * q.out⁻¹ ∈ H₂ ↔ s • orb.out = orb.out
    constructor
    · rintro ⟨_, u, hu, heq⟩
      have hu_eq : (orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1 = u := by
        have h1 : q.out * s.1.1 * q.out⁻¹ = (q.out * orb.out.out.1) * u * (q.out * orb.out.out.1)⁻¹ := heq.symm
        calc (orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1
            = (q.out * orb.out.out.1)⁻¹ * (q.out * s.1.1 * q.out⁻¹) * (q.out * orb.out.out.1) := by group
          _ = u := by rw [h1]; group
      have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K ⧸ I.subgroupOf K) =
          QuotientGroup.mk orb.out.out :=
        QuotientGroup.eq.mpr (by
          change (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ I
          rw [show (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 =
              ((orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1)⁻¹ by group, hu_eq]
          exact I.inv_mem hu)
      exact (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
          s.1 • QuotientGroup.mk orb.out.out = s • orb.out).symm.trans
        (hmk.trans (Quotient.out_eq' orb.out))
    · intro hs
      have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K ⧸ I.subgroupOf K) =
          QuotientGroup.mk orb.out.out :=
        (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
            s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
          (hs.trans (Quotient.out_eq' orb.out).symm)
      have hmem : (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ I :=
        (QuotientGroup.eq.mp hmk : (s.1 * orb.out.out)⁻¹ * orb.out.out ∈ I.subgroupOf K)
      refine ⟨s.2, ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹, I.inv_mem hmem, ?_⟩
      change (q.out * orb.out.out.1) * ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹ *
          (q.out * orb.out.out.1)⁻¹ = q.out * s.1.1 * q.out⁻¹
      group
  have he₂ : S_q ⧸ Stab ≃ H₁ ⧸ H₂.subgroupOf H₁ :=
    hφ_comap ▸ quotientComapEquiv φ hφ_surj (H₂.subgroupOf H₁)
  exact Nat.card_congr (e₁.symm.trans he₂)

lemma orbital_iwahori_eq_K_sum {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hfin : ∀ S : Set (GL (Fin 2) (New.LocField (w.below F))), IsCompact S →
      {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _)
        (New.localIntGL (Fin 2) (w.below F) : Set _) | q.out⁻¹ * δ * q.out ∈ S}.Finite) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_δ := Subgroup.centralizer {δ}
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
        iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) := by
  intro v K_v I_v Z_δ
  obtain ⟨-, S_I, hSI_c, hSI_s⟩ := iwahoriPsi_biEquiv_support hd hd8 hσ w hwσ hram k
  have hI_conj : ∀ x u, u ∈ I_v →
      iwahoriPsi F d w hwσ k (u⁻¹ * x * u) = iwahoriPsi F d w hwσ k x :=
    fun x u hu ↦ iwahoriPsi_conj_I hd hd8 hσ w hwσ hram k x u hu
  have hfin_K_I : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
  let S_all : Set (GL (Fin 2) (New.LocField v)) := (K_v : Set _) * S_I * (K_v : Set _)
  have hSall_c : IsCompact S_all :=
    ((New.isCompact_localIntGL v).mul hSI_c).mul (New.isCompact_localIntGL v)
  have hfin_all := hfin S_all hSall_c
  let s₀ := hfin_all.toFinset
  have hzero_K {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)} (hq : q ∉ s₀)
      (k₀ : K_v ⧸ I_v.subgroupOf K_v) :
      iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) = 0 := by
    by_contra h0
    apply hq
    refine hfin_all.mem_toFinset.mpr ?_
    refine ⟨k₀.out.1 * ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)),
      ⟨k₀.out.1, k₀.out.2, _, hSI_s _ h0, rfl⟩, k₀.out.1⁻¹, K_v.inv_mem k₀.out.2, by group⟩
  let e := doubleCosetIwahoriEquiv Z_δ K_v I_v (localIwahori_le_localIntGL v)
  let s₁ := (s₀.sigma fun _ ↦ Finset.univ).map ⟨e.symm, e.symm.injective⟩
  have hzero_I {p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _)} (hp : p ∉ s₁) :
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out) = 0 := by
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
      refine ⟨(orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out),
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
    exact hp (Finset.mem_map.mpr ⟨⟨q, orb⟩, Finset.mem_sigma.mpr
      ⟨by simpa [s₀] using hq_mem, Finset.mem_univ _⟩, hp_eq.symm⟩)
  rw [tsum_eq_sum (s := s₁) fun p hp ↦ by rw [hzero_I hp, mul_zero]]
  rw [Finset.sum_map, Finset.sum_sigma]
  simp only [Function.Embedding.coeFn_mk]
  have hRHS_fin :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ∑' k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))) =
      ∑ q ∈ s₀, commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ∑ k₀ : K_v ⧸ I_v.subgroupOf K_v,
          iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1)) := by
    rw [tsum_eq_sum (s := s₀) fun q hq ↦ by
      simp_rw [tsum_fintype, Finset.sum_eq_zero (fun k₀ _ ↦ hzero_K hq k₀), mul_zero]]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [tsum_fintype]
  rw [hRHS_fin]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
  let π : (K_v ⧸ I_v.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ I_v.subgroupOf K_v)) :=
    Quotient.mk''
  rw [← Fintype.sum_fiberwise π
    (fun k₀ ↦ iwahoriPsi F d w hwσ k ((q.out * k₀.out.1)⁻¹ * δ * (q.out * k₀.out.1))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  have hconst_orb (k₀ : {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb}) :
      iwahoriPsi F d w hwσ k ((q.out * k₀.1.out.1)⁻¹ * δ * (q.out * k₀.1.out.1)) =
        iwahoriPsi F d w hwσ k ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    obtain ⟨z, hz, u, hu, hku⟩ := orbit_rel_quotient_eq Z_δ K_v I_v q orb k₀.1 k₀.2
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hconj : (q.out * k₀.1.out.1)⁻¹ * δ * (q.out * k₀.1.out.1) =
        u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by
      rw [hku]
      calc (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u)
          = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u := by group
        _ = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by rw [hzd]
    rw [hconj, hI_conj _ u hu]
  simp_rw [hconst_orb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  let H₁ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom
  let H₂ : Subgroup (GL (Fin 2) (New.LocField v)) :=
    Z_δ ⊓ I_v.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom
  have hH2_le_H1 : H₂ ≤ H₁ := by
    rintro x ⟨hxZ, u, hu, rfl⟩
    refine ⟨hxZ, orb.out.out.1 * u * orb.out.out.1⁻¹,
      K_v.mul_mem (K_v.mul_mem orb.out.out.2 (localIwahori_le_localIntGL v hu))
        (K_v.inv_mem orb.out.out.2), by
      change q.out * (orb.out.out.1 * u * orb.out.out.1⁻¹) * q.out⁻¹ =
        (q.out * orb.out.out.1) * u * (q.out * orb.out.out.1)⁻¹
      group⟩
  have hH1_le_M : H₁ ≤ maxCompactSubgroup Z_δ := by
    have hKconj_c : IsCompact ((K_v.map (MulAut.conj q.out).toMonoidHom : Subgroup (GL (Fin 2) (New.LocField v))) :
        Set (GL (Fin 2) (New.LocField v))) := by
      change IsCompact ((fun k ↦ q.out * k * q.out⁻¹) '' (K_v : Set _))
      exact (New.isCompact_localIntGL v).image (by fun_prop)
    have hH1_c : IsCompact (H₁ : Set (GL (Fin 2) (New.LocField v))) :=
      hKconj_c.inter_left (isClosed_centralizer_singleton δ)
    exact le_iSup_of_le H₁ (le_iSup_of_le inf_le_left (le_iSup_of_le hH1_c le_rfl))
  have hcard_fib : Nat.card {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb} =
      Nat.card (H₁ ⧸ H₂.subgroupOf H₁) :=
    card_orbit_fiber_eq_index Z_δ K_v I_v q orb
  have hfin_H12 : Finite (H₁ ⧸ H₂.subgroupOf H₁) :=
    Nat.finite_of_card_ne_zero (by
      rw [← hcard_fib, ← Fintype.card_eq_nat_card]
      have : Nonempty {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb} :=
        ⟨⟨orb.out, Quotient.out_eq' orb⟩⟩
      exact Nat.pos_iff_ne_zero.mp Fintype.card_pos)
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
  have hval_eq : iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out) =
      iwahoriPsi F d w hwσ k ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hconj : p.out⁻¹ * δ * p.out =
        u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by
      rw [hpeq]
      calc (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u)
          = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u := by group
        _ = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by rw [hzd]
    rw [hconj, hI_conj _ u hu]
  dsimp only [p] at hci_eq hval_eq
  rw [hci_eq, hval_eq, hcard_fib]
  have hidx := commensIndex_mul_index_eq (maxCompactSubgroup Z_δ) H₁ H₂ hH2_le_H1 hH1_le_M
  dsimp only [H₁, H₂] at hidx ⊢
  rw [← mul_assoc (commensIndex (maxCompactSubgroup Z_δ) _),
    mul_comm (commensIndex (maxCompactSubgroup Z_δ) _), hidx, mul_comm]

lemma shiftOp_iterate {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : ℂ) (φ : GL (Fin 2) (New.LocField v) → ℂ) (m : ℕ) (g : GL (Fin 2) (New.LocField v)) :
    (shiftOp v c)^[m] φ g = c ^ m *
      φ (Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v) ^ (-(m : ℤ))) * g) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', shiftOp, ih]
    have hs : (Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v) ^ (-((m + 1 : ℕ) : ℤ)))) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v) ^ (-(m : ℤ))) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ := by
      rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v) ^ (-1 : ℤ)) by
        apply inv_eq_of_mul_eq_one_right
        rw [← map_mul]; simp, ← map_mul, ← zpow_add]
      congr 2; omega
    rw [hs, mul_assoc]
    ring

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
