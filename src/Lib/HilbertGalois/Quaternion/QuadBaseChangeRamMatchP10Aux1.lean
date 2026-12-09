module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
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
variable {F : Type} [Field F] [NumberField F]

lemma orbital_ramBase_orbit_fiber_index (v : New.FinPlace F)
    (δ : GL (Fin 2) (New.LocField v))
    (q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _)
      (New.localIntGL (Fin 2) v : Set _))
    (orb : Quotient (MulAction.orbitRel
      (((Subgroup.centralizer {δ} : Subgroup (GL (Fin 2) (New.LocField v))).comap
        (MulAut.conj q.out).toMonoidHom).comap (New.localIntGL (Fin 2) v).subtype)
      (New.localIntGL (Fin 2) v ⧸
        (localIwahori v).subgroupOf (New.localIntGL (Fin 2) v)))) :
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let S_q : Subgroup K_v := (Z_δ.comap (MulAut.conj q.out).toMonoidHom).comap K_v.subtype
    let π : (K_v ⧸ I_v.subgroupOf K_v) → Quotient (MulAction.orbitRel S_q (K_v ⧸ I_v.subgroupOf K_v)) :=
      Quotient.mk''
    let H₁ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom
    let H₂ : Subgroup (GL (Fin 2) (New.LocField v)) :=
      Z_δ ⊓ I_v.map (MulAut.conj (q.out * orb.out.out.1)).toMonoidHom
    H₂ ≤ H₁ ∧ H₁ ≤ maxCompactSubgroup Z_δ ∧
    Nat.card {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb} = Nat.card (H₁ ⧸ H₂.subgroupOf H₁) ∧
    Finite (H₁ ⧸ H₂.subgroupOf H₁) := by
  intro K_v I_v Z_δ S_q π H₁ H₂
  have hfin_K_I : Finite (K_v ⧸ I_v.subgroupOf K_v) :=
    Nat.finite_of_card_ne_zero (by rw [card_localIntGL_quot_localIwahori v]; positivity)
  let _ := Fintype.ofFinite (K_v ⧸ I_v.subgroupOf K_v)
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
      Nat.card (H₁ ⧸ H₂.subgroupOf H₁) := by
    let Stab := MulAction.stabilizer S_q orb.out
    have hs_mem (s : S_q) : π (s • orb.out) = orb :=
      (Quotient.sound (s := MulAction.orbitRel S_q (K_v ⧸ I_v.subgroupOf K_v))
        (MulAction.mem_orbit_iff.mpr ⟨s, rfl⟩)).trans (Quotient.out_eq' orb)
    have h_ex (x : {y : K_v ⧸ I_v.subgroupOf K_v // π y = orb}) : ∃ s : S_q, s • orb.out = x.1 :=
      Quotient.exact (x.2.trans (Quotient.out_eq' orb).symm)
    let e₁ : S_q ⧸ Stab ≃ {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb} :=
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
    let φ : S_q →* H₁ :=
      { toFun := fun s ↦ ⟨q.out * s.1.1 * q.out⁻¹, s.2, s.1.1, s.1.2, rfl⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun s₁ s₂ ↦ Subtype.ext (by
          change q.out * (s₁.1.1 * s₂.1.1) * q.out⁻¹ =
            (q.out * s₁.1.1 * q.out⁻¹) * (q.out * s₂.1.1 * q.out⁻¹)
          group) }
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
          have h1 : q.out * s.1.1 * q.out⁻¹ = (q.out * orb.out.out.1) * u * (q.out * orb.out.out.1)⁻¹ := heq.symm
          calc (orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1
              = (q.out * orb.out.out.1)⁻¹ * (q.out * s.1.1 * q.out⁻¹) * (q.out * orb.out.out.1) := by group
            _ = u := by rw [h1]; group
        have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ I_v.subgroupOf K_v) =
            QuotientGroup.mk orb.out.out :=
          QuotientGroup.eq.mpr (by
            change (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ I_v
            rw [show (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 =
                ((orb.out.out.1)⁻¹ * s.1.1 * orb.out.out.1)⁻¹ by group, hu_eq]
            exact I_v.inv_mem hu)
        exact (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
            s.1 • QuotientGroup.mk orb.out.out = s • orb.out).symm.trans
          (hmk.trans (Quotient.out_eq' orb.out))
      · intro hs
        have hmk : (QuotientGroup.mk (s.1 * orb.out.out) : K_v ⧸ I_v.subgroupOf K_v) =
            QuotientGroup.mk orb.out.out :=
          (congrArg (s.1 • ·) (Quotient.out_eq' orb.out) :
              s.1 • QuotientGroup.mk orb.out.out = s • orb.out).trans
            (hs.trans (Quotient.out_eq' orb.out).symm)
        have hmem : (s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1 ∈ I_v :=
          (QuotientGroup.eq.mp hmk : (s.1 * orb.out.out)⁻¹ * orb.out.out ∈ I_v.subgroupOf K_v)
        refine ⟨s.2, ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹, I_v.inv_mem hmem, ?_⟩
        change (q.out * orb.out.out.1) * ((s.1.1 * orb.out.out.1)⁻¹ * orb.out.out.1)⁻¹ *
            (q.out * orb.out.out.1)⁻¹ = q.out * s.1.1 * q.out⁻¹
        group
    have he₂ : S_q ⧸ Stab ≃ H₁ ⧸ H₂.subgroupOf H₁ :=
      hφ_comap ▸ quotientComapEquiv φ hφ_surj (H₂.subgroupOf H₁)
    exact Nat.card_congr (e₁.symm.trans he₂)
  have hfin_H12 : Finite (H₁ ⧸ H₂.subgroupOf H₁) :=
    Nat.finite_of_card_ne_zero (by
      rw [← hcard_fib, ← Fintype.card_eq_nat_card]
      have : Nonempty {x : K_v ⧸ I_v.subgroupOf K_v // π x = orb} :=
        ⟨⟨orb.out, Quotient.out_eq' orb⟩⟩
      exact Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  exact ⟨hH2_le_H1, hH1_le_M, hcard_fib, hfin_H12⟩

end RamHeckeDecomp

end Lib.HilbertGalois.QBCR
