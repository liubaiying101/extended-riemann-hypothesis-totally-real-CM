module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# General finite-index local orbital level-change identity

Provides:
* `finite_quot_of_compact_open`: a compact subgroup modulo an open subgroup is finite.
* `local_orbital_sub_eq_avg`: for any finite-index subgroup `U ≤ GL₂(𝓞_v)` and `U`-conjugation-
  invariant compactly supported `ψ`, expresses the `U`-level `commensIndex`-weighted local orbital
  integral of `ψ` at a regular `δ` as the `GL₂(𝓞_v)`-level orbital integral of the `K_v/U`-average.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section LocalLevelChange

variable {K : Type} [Field K] [NumberField K]

lemma finite_quot_of_compact_open {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A B : Subgroup G}
    (hAc : IsCompact (A : Set G)) (hBo : IsOpen (B : Set G)) :
    Finite (A ⧸ B.subgroupOf A) := by
  have hcov : (A : Set G) ⊆ ⋃ a : A, (fun x ↦ a.1 * x) '' (B : Set G) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, B.one_mem, mul_one x⟩
  have hopen (a : A) : IsOpen ((fun x ↦ a.1 * x) '' (B : Set G)) :=
    (Homeomorph.mulLeft a.1).isOpenMap _ hBo
  obtain ⟨t, ht⟩ := hAc.elim_finite_subcover _ hopen hcov
  refine Finite.of_surjective
    (fun a : t ↦ (QuotientGroup.mk a.1 : A ⧸ B.subgroupOf A)) fun q ↦ ?_
  obtain ⟨a, hat, b, hb, hab⟩ := Set.mem_iUnion₂.mp (ht q.out.2)
  refine ⟨⟨a, hat⟩, ?_⟩
  rw [← QuotientGroup.out_eq' q]
  refine QuotientGroup.eq.mpr ?_
  change a.1⁻¹ * q.out.1 ∈ B
  rw [← hab]; simpa using hb

private lemma orbit_fiber_index_sub (v : New.FinPlace K)
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    (hUK : U ≤ New.localIntGL (Fin 2) v)
    (hfin_KU : Finite (New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v)))
    (δ : GL (Fin 2) (New.LocField v))
    (q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (New.localIntGL (Fin 2) v : Set _))
    (orb : Quotient (MulAction.orbitRel
      (((Subgroup.centralizer {δ} : Subgroup (GL (Fin 2) (New.LocField v))).comap
        (MulAut.conj q.out).toMonoidHom).comap (New.localIntGL (Fin 2) v).subtype)
      (New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v)))) :
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
    let π : (K_v ⧸ U.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ U.subgroupOf K_v)) :=
      Quotient.mk''
    let H₁ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom
    let H₂ : Subgroup (GL (Fin 2) (New.LocField v)) :=
      Z_δ ⊓ U.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom
    H₂ ≤ H₁ ∧ H₁ ≤ maxCompactSubgroup Z_δ ∧
    Nat.card {x : K_v ⧸ U.subgroupOf K_v // π x = orb} = Nat.card (H₁ ⧸ H₂.subgroupOf H₁) ∧
    Finite (H₁ ⧸ H₂.subgroupOf H₁) := by
  intro K_v Z_δ S_q π H₁ H₂
  let _ := Fintype.ofFinite (K_v ⧸ U.subgroupOf K_v)
  have hH2_le_H1 : H₂ ≤ H₁ := by
    rintro x ⟨hxZ, u, hu, rfl⟩
    refine ⟨hxZ, orb.out.out.1 * u * orb.out.out.1⁻¹,
      K_v.mul_mem (K_v.mul_mem orb.out.out.2 (hUK hu)) (K_v.inv_mem orb.out.out.2), by
      change q.out * (orb.out.out.1 * u * orb.out.out.1⁻¹) * q.out⁻¹ =
        (q.out * orb.out.out.1) * u * (q.out * orb.out.out.1)⁻¹; group⟩
  have hH1_le_M : H₁ ≤ maxCompactSubgroup Z_δ := by
    have hKconj_c : IsCompact ((K_v.map (MulAut.conj q.out).toMonoidHom :
        Subgroup (GL (Fin 2) (New.LocField v))) : Set (GL (Fin 2) (New.LocField v))) := by
      change IsCompact ((fun k ↦ q.out * k * q.out⁻¹) '' (K_v : Set _))
      exact (New.isCompact_localIntGL v).image (by fun_prop)
    have hH1_c : IsCompact (H₁ : Set (GL (Fin 2) (New.LocField v))) :=
      hKconj_c.inter_left (QBCR.isClosed_centralizer_singleton δ)
    exact le_iSup_of_le H₁ (le_iSup_of_le inf_le_left (le_iSup_of_le hH1_c le_rfl))
  have hcard_fib : Nat.card {x : K_v ⧸ U.subgroupOf K_v // π x = orb} =
      Nat.card (H₁ ⧸ H₂.subgroupOf H₁) := by
    let Stab := MulAction.stabilizer S_q orb.out
    have hs_mem (s : S_q) : π (s • orb.out) = orb :=
      (Quotient.sound (s := MulAction.orbitRel S_q (K_v ⧸ U.subgroupOf K_v))
        (MulAction.mem_orbit_iff.mpr ⟨s, rfl⟩)).trans (Quotient.out_eq' orb)
    have h_ex (x : {y : K_v ⧸ U.subgroupOf K_v // π y = orb}) : ∃ s : S_q, s • orb.out = x.1 :=
      Quotient.exact (x.2.trans (Quotient.out_eq' orb).symm)
    let e₁ : S_q ⧸ Stab ≃ {x : K_v ⧸ U.subgroupOf K_v // π x = orb} :=
      { toFun := Quotient.lift (fun s : S_q ↦ ⟨s • orb.out, hs_mem s⟩) fun s₁ s₂ h ↦ Subtype.ext (by
          have h12 : s₁⁻¹ * s₂ ∈ Stab := QuotientGroup.leftRel_apply.mp h
          rw [MulAction.mem_stabilizer_iff] at h12
          calc s₁ • orb.out = s₁ • ((s₁⁻¹ * s₂) • orb.out) := by rw [h12]
            _ = s₂ • orb.out := by rw [← mul_smul]; simp)
        invFun := fun x ↦ QuotientGroup.mk (h_ex x).choose
        left_inv := Quotient.ind fun s ↦ QuotientGroup.eq.mpr (by
          change (h_ex ⟨s • orb.out, hs_mem s⟩).choose⁻¹ * s ∈ Stab
          have hsp := (h_ex ⟨s • orb.out, hs_mem s⟩).choose_spec.symm
          rw [MulAction.mem_stabilizer_iff, mul_smul]
          exact (congrArg ((h_ex ⟨s • orb.out, hs_mem s⟩).choose⁻¹ • ·) hsp).trans (inv_smul_smul _ _))
        right_inv := fun x ↦ Subtype.ext (h_ex x).choose_spec }
    let φ : S_q →* H₁ :=
      { toFun := fun s ↦ ⟨q.out * s.1.1 * q.out⁻¹, s.2, s.1.1, s.1.2, rfl⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun s₁ s₂ ↦ Subtype.ext (by
          change q.out * (s₁.1.1 * s₂.1.1) * q.out⁻¹ =
            (q.out * s₁.1.1 * q.out⁻¹) * (q.out * s₂.1.1 * q.out⁻¹); group) }
    have hφ_surj : Function.Surjective φ := fun ⟨x, hxZ, k, hkK, hxk⟩ ↦ by
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxk
      exact ⟨⟨⟨k, hkK⟩, by change q.out * k * q.out⁻¹ ∈ Z_δ; exact hxk ▸ hxZ⟩, Subtype.ext hxk⟩
    have hφ_comap : (H₂.subgroupOf H₁).comap φ = Stab := by
      ext s
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
      change q.out * s.1.1 * q.out⁻¹ ∈ H₂ ↔ s • orb.out = orb.out
      constructor
      · rintro ⟨_, u, hu, heq⟩
        have hu_eq : (orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1 = u := by
          have h1 : q.out * s.1.1 * q.out⁻¹ =
              (q.out * orb.out.out.1) * u * (q.out * orb.out.out.1)⁻¹ := heq.symm
          calc (orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1
              = (q.out * orb.out.out.1)⁻¹ * (q.out * s.1.1 * q.out⁻¹) * (q.out * orb.out.out.1) := by group
            _ = u := by rw [h1]; group
        have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ U.subgroupOf K_v) =
            QuotientGroup.mk orb.out.out := QuotientGroup.eq.mpr (by
          change (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ U
          rw [show (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 =
            ((orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1)⁻¹ by group, hu_eq]
          exact U.inv_mem hu)
        exact (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
            s.1 • QuotientGroup.mk orb.out.out = s • orb.out).symm.trans
          (hmk.trans (Quotient.out_eq' orb.out))
      · intro hs
        have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ U.subgroupOf K_v) =
            QuotientGroup.mk orb.out.out :=
          (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
              s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
            (hs.trans (Quotient.out_eq' orb.out).symm)
        have hmem : (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ U :=
          (QuotientGroup.eq.mp hmk : (s.1 * orb.out.out)⁻¹ * orb.out.out ∈ U.subgroupOf K_v)
        refine ⟨s.2, ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹, U.inv_mem hmem, ?_⟩
        change (q.out * orb.out.out.1) * ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹ *
          (q.out * orb.out.out.1)⁻¹ = q.out * s.1.1 * q.out⁻¹; group
    have he₂ : S_q ⧸ Stab ≃ H₁ ⧸ H₂.subgroupOf H₁ :=
      hφ_comap ▸ QBCR.quotientComapEquiv φ hφ_surj (H₂.subgroupOf H₁)
    exact Nat.card_congr (e₁.symm.trans he₂)
  have hfin_H12 : Finite (H₁ ⧸ H₂.subgroupOf H₁) :=
    Nat.finite_of_card_ne_zero (by
      rw [← hcard_fib, ← Fintype.card_eq_nat_card]
      have : Nonempty {x : K_v ⧸ U.subgroupOf K_v // π x = orb} := ⟨⟨orb.out, Quotient.out_eq' orb⟩⟩
      exact Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  exact ⟨hH2_le_H1, hH1_le_M, hcard_fib, hfin_H12⟩

/-- General finite-index local orbital level change from `U ≤ GL₂(𝓞_v)` to `GL₂(𝓞_v)`. -/
theorem local_orbital_sub_eq_avg (v : New.FinPlace K)
    (h2v : Valued.v (2 : New.LocField v) = 1)
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    (hUK : U ≤ New.localIntGL (Fin 2) v)
    (hfin_KU : Finite (New.localIntGL (Fin 2) v ⧸ U.subgroupOf (New.localIntGL (Fin 2) v)))
    (δ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    {ψ : GL (Fin 2) (New.LocField v) → ℂ}
    (hψ_conj : ∀ u ∈ U, ∀ x, ψ (u⁻¹ * x * u) = ψ x)
    {S : Set (GL (Fin 2) (New.LocField v))} (hSc : IsCompact S)
    (hSs : ∀ x, ψ x ≠ 0 → x ∈ S) :
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    letI := Fintype.ofFinite (K_v ⧸ U.subgroupOf K_v)
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (U : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ U.map (MulAut.conj p.out).toMonoidHom) *
        ψ (p.out⁻¹ * δ * p.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ∑ k : K_v ⧸ U.subgroupOf K_v, ψ ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) := by
  intro K_v Z_δ
  let _ := Fintype.ofFinite (K_v ⧸ U.subgroupOf K_v)
  let S_all : Set (GL (Fin 2) (New.LocField v)) := (K_v : Set _) * S * (K_v : Set _)
  have hSall_c : IsCompact S_all := ((New.isCompact_localIntGL v).mul hSc).mul (New.isCompact_localIntGL v)
  have hfin_all : {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) |
      q.out⁻¹ * δ * q.out ∈ S_all}.Finite :=
    QBCR.finite_centralizer_doubleCoset_of_reg v h2v δ hreg S_all hSall_c
  let s₀ := hfin_all.toFinset
  have hzero_K {q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _)} (hq : q ∉ s₀)
      (k : K_v ⧸ U.subgroupOf K_v) : ψ ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)) = 0 := by
    by_contra h0
    apply hq; refine hfin_all.mem_toFinset.mpr ?_
    exact ⟨k.out.1 * ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1)),
      ⟨k.out.1, k.out.2, _, hSs _ h0, rfl⟩, k.out.1⁻¹, K_v.inv_mem k.out.2, by group⟩
  let e := QBCR.doubleCosetIwahoriEquiv Z_δ K_v U hUK
  let s₁ := (s₀.sigma fun _ ↦ Finset.univ).map ⟨e.symm, e.symm.injective⟩
  have hzero_U {p : DoubleCoset.Quotient (Z_δ : Set _) (U : Set _)} (hp : p ∉ s₁) :
      ψ (p.out⁻¹ * δ * p.out) = 0 := by
    by_contra h0
    have hpS : p.out⁻¹ * δ * p.out ∈ S := hSs _ h0
    let q := (e p).1; let orb := (e p).2
    have hp_eq : p = e.symm ⟨q, orb⟩ := (e.symm_apply_apply p).symm
    have hmk : DoubleCoset.mk Z_δ U p.out = DoubleCoset.mk Z_δ U (q.out * orb.out.out.1) := by
      conv_lhs => rw [DoubleCoset.out_eq', hp_eq, ← Quotient.out_eq' orb]
      rfl
    rcases DoubleCoset.eq.mp hmk.symm with ⟨z, hz, u, hu, hpeq⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hq_mem : q.out⁻¹ * δ * q.out ∈ S_all :=
      ⟨(orb.out.out.1 * u) * (p.out⁻¹ * δ * p.out),
        ⟨orb.out.out.1 * u, K_v.mul_mem orb.out.out.2 (hUK hu), _, hpS, rfl⟩,
        (orb.out.out.1 * u)⁻¹, K_v.inv_mem (K_v.mul_mem orb.out.out.2 (hUK hu)), by
          rw [hpeq]; calc (orb.out.out.1 * u) * ((z * (q.out * orb.out.out.1) * u)⁻¹ * δ *
              (z * (q.out * orb.out.out.1) * u)) * (orb.out.out.1 * u)⁻¹
              = q.out⁻¹ * (z⁻¹ * δ * z) * q.out := by group
            _ = q.out⁻¹ * δ * q.out := by rw [hzd]⟩
    exact hp (Finset.mem_map.mpr ⟨⟨q, orb⟩,
      Finset.mem_sigma.mpr ⟨hfin_all.mem_toFinset.mpr hq_mem, Finset.mem_univ _⟩, hp_eq.symm⟩)
  rw [tsum_eq_sum (s := s₁) fun p hp ↦ by rw [hzero_U hp, mul_zero],
    Finset.sum_map, Finset.sum_sigma,
    tsum_eq_sum (s := s₀) fun q hq ↦ by rw [Finset.sum_eq_zero fun k _ ↦ hzero_K hq k, mul_zero]]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
  let π : (K_v ⧸ U.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ U.subgroupOf K_v)) :=
    Quotient.mk''
  rw [← Fintype.sum_fiberwise π (fun k ↦ ψ ((q.out * k.out.1)⁻¹ * δ * (q.out * k.out.1))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  have hconst (k : {x : K_v ⧸ U.subgroupOf K_v // π x = orb}) :
      ψ ((q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1)) =
        ψ ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    obtain ⟨s, hs⟩ := Quotient.exact (k.2.trans (Quotient.out_eq' orb).symm)
    change s • orb.out = k.1 at hs
    have hku : (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1 ∈ U :=
      (QuotientGroup.eq.mp ((congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
        s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
          (hs.trans (Quotient.out_eq' k.1).symm)) : (s.1 * orb.out.out)⁻¹ * k.1.out ∈ U.subgroupOf K_v)
    let u := (s.1.1 * orb.out.out.1)⁻¹ * k.1.out.1
    let z := q.out * s.1.1 * q.out⁻¹
    have hzd : z⁻¹ * δ * z = δ := by
      have hcomm : δ * z = z * δ := s.2 δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcomm]
        _ = δ := by group
    have hconj : (q.out * k.1.out.1)⁻¹ * δ * (q.out * k.1.out.1) =
        u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by
      have hk_eq : q.out * k.1.out.1 = z * (q.out * orb.out.out.1) * u := by dsimp only [z, u]; group
      rw [hk_eq]
      calc (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u)
          = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u := by group
        _ = u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) * u := by rw [hzd]
    rw [hconj, hψ_conj u hku]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  obtain ⟨hH2_le_H1, hH1_le_M, hcard_fib, hfin_H12⟩ := orbit_fiber_index_sub v hUK hfin_KU δ q orb
  let p := e.symm ⟨q, orb⟩
  have hmk : DoubleCoset.mk Z_δ U p.out = DoubleCoset.mk Z_δ U (q.out * orb.out.out.1) := by
    rw [DoubleCoset.out_eq']; dsimp only [p]; conv_lhs => rw [← Quotient.out_eq' orb]
    rfl
  rcases DoubleCoset.eq.mp hmk.symm with ⟨z, hz, u, hu, hpeq⟩
  have hzd : z⁻¹ * δ * z = δ := by
    have hcomm : δ * z = z * δ := hz δ rfl
    calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
      _ = z⁻¹ * (z * δ) := by rw [hcomm]
      _ = δ := by group
  have hval : ψ (p.out⁻¹ * δ * p.out) =
      ψ ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
    rw [hpeq, show (z * (q.out * orb.out.out.1) * u)⁻¹ * δ * (z * (q.out * orb.out.out.1) * u) =
      u⁻¹ * ((q.out * orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * (q.out * orb.out.out.1)) * u by group,
      hzd, hψ_conj u hu]
  have hcm : commensIndex (maxCompactSubgroup Z_δ)
      (Z_δ ⊓ U.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        (Nat.card {x : K_v ⧸ U.subgroupOf K_v // π x = orb} : ℂ) := by
    rw [hcard_fib]
    exact (QBCR.commensIndex_mul_index_eq _ _ _ hH2_le_H1 hH1_le_M).symm
  calc commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ U.map (MulAut.conj p.out).toMonoidHom) *
        ψ (p.out⁻¹ * δ * p.out)
      = commensIndex (maxCompactSubgroup Z_δ)
          (Z_δ ⊓ U.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom) *
          ψ ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1)) := by
        rw [hval, hpeq, QBCR.commensIndex_doubleCoset_eq Z_δ U hz hu]
    _ = commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((Nat.card {x : K_v ⧸ U.subgroupOf K_v // π x = orb} : ℂ) *
            ψ ((q.out * orb.out.out.1)⁻¹ * δ * (q.out * orb.out.out.1))) := by
        rw [hcm, mul_assoc]

end LocalLevelChange

end Lib.HilbertGalois
