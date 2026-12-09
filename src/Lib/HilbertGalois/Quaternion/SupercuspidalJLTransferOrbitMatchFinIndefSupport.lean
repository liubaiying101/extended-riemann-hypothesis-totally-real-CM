module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP19
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber

/-!
# Support finiteness for indefinite elliptic orbital sums

Provides `finite_indef_ell_support`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Support finiteness of the elliptic orbital sum on an indefinite quaternion algebra. -/
theorem finite_indef_ell_support (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {δ : D.Carrierˣ} (hδ : IsIndefElliptic D τ₀ δ) :
    Set.Finite {q : Quotient (quatEllDoubleCosetSetoid D K δ) |
      φ (q.out⁻¹ * D.diagEmb δ * q.out) ≠ 0} := by
  let c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) := ConjClasses.mk (QuotientGroup.mk δ)
  have hc_rel : ConjClasses.mk (QuotientGroup.mk c'.out.out) = c' := by
    rw [QuotientGroup.out_eq']; exact Quotient.out_eq c'
  obtain ⟨γq, hγq⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hc_rel.symm
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep γq.1
  have hmk_eq : QuotientGroup.mk (s := D.centerUnitsIn K) c'.out.out =
      QuotientGroup.mk (s := D.centerUnitsIn K) (γ * δ * γ⁻¹) := by
    have hsem : γq.1 * QuotientGroup.mk δ = QuotientGroup.mk c'.out.out * γq.1 := hγq.eq
    have hinv : (↑γq⁻¹ : D.Carrierˣ ⧸ D.centerUnitsIn K) = QuotientGroup.mk γ⁻¹ := by
      have hmul : (γq.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) * (↑γq⁻¹) = 1 := Units.mul_inv γq
      have hmul2 : (γq.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) * QuotientGroup.mk γ⁻¹ = 1 := by
        rw [← hγ]; exact mul_inv_cancel (QuotientGroup.mk γ)
      exact mul_left_cancel (hmul.trans hmul2.symm)
    calc QuotientGroup.mk (s := D.centerUnitsIn K) c'.out.out
        = (QuotientGroup.mk c'.out.out * γq.1) * ↑γq⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (γq.1 * QuotientGroup.mk δ) * ↑γq⁻¹ := by rw [hsem]
      _ = QuotientGroup.mk (γ * δ * γ⁻¹) := by rw [← hγ, hinv]; rfl
  let z : D.Carrierˣ := (c'.out.out)⁻¹ * (γ * δ * γ⁻¹)
  have hz : z ∈ D.centerUnitsIn K := QuotientGroup.eq.mp hmk_eq
  have hc_eq : c'.out.out = γ * δ * γ⁻¹ * z⁻¹ := by simp [z]; group
  have hz_c : z⁻¹ ∈ D.centerUnits := ((D.centerUnitsIn K).inv_mem hz).1
  obtain ⟨c, hc⟩ := hz_c
  have hc' : IsIndefElliptic D τ₀ c'.out.out := by
    change (realEmb τ₀ (D.trd c'.out.out.1)) ^ 2 < 4 * realEmb τ₀ (D.nrd c'.out.out.1)
    have htrd : D.trd c'.out.out.1 = (c : F) * D.trd δ.1 := by
      rw [hc_eq, Units.val_mul, ← hc]
      have hcz : ((D.centerUnitsHom c : D.Carrierˣ) : D.Carrier) = (c : F) • (1 : D.Carrier) :=
        Algebra.algebraMap_eq_smul_one (c : F)
      have htrc : D.trd ((γ * δ * γ⁻¹).1 * ((c : F) • (1 : D.Carrier))) =
          (c : F) * D.trd (γ * δ * γ⁻¹).1 := by
        rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul]
      rw [hcz, htrc, Lib.HilbertGalois.ITF.trd_conj_eq D γ δ]
    have hnrd : D.nrd c'.out.out.1 = (c : F) ^ 2 * D.nrd δ.1 := by
      rw [hc_eq, Units.val_mul, map_mul, ← hc]
      have hcz : ((D.centerUnitsHom c : D.Carrierˣ) : D.Carrier) = (c : F) • (1 : D.Carrier) :=
        Algebra.algebraMap_eq_smul_one (c : F)
      have hsc : D.nrd ((c : F) • (1 : D.Carrier)) = (c : F) ^ 2 := by
        simp [QuatAlg.nrd, quatNrd, sq]
      rw [hcz, hsc, Lib.HilbertGalois.ITF.nrd_conj_eq D γ δ, mul_comm]
    rw [htrd, hnrd, map_mul, map_mul, map_pow, mul_pow]
    have hc_pos : 0 < (realEmb τ₀ (c : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero _).mpr c.ne_zero)
    have hδ' : (realEmb τ₀ (D.trd δ.1)) ^ 2 < 4 * realEmb τ₀ (D.nrd δ.1) := hδ
    nlinarith [hδ']
  let w0 : QuatWeight F := ⟨fun _ ↦ 3, fun _ ↦ 0⟩
  obtain ⟨hfin_target, _, _⟩ := Lib.HilbertGalois.ITF.ellTarget_summable D τ₀ hsplit hcurve hg w0 K
    hopen hcpt hφ hc'
  let _ := Lib.HilbertGalois.ITF.quatPTPairAction D τ₀ K c'.out.out
  let _ := Lib.HilbertGalois.ITF.quatPTCosetAction D K c'.out.out
  let e_orb := Lib.HilbertGalois.ITF.ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc'
  let π := Lib.HilbertGalois.ITF.quatPTProj D τ₀ K c'.out.out
  have hπ_inj : Function.Injective fun o_G :
      MulAction.orbitRel.Quotient (Lib.HilbertGalois.ITF.QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K) ↦
      e_orb (Quotient.mk _ ((1 : ℤˣ), o_G.out)) := fun o₁ o₂ h ↦ by
    have h' := congrArg π (e_orb.injective h)
    exact (Quotient.out_eq o₁).symm.trans (h'.trans (Quotient.out_eq o₂))
  have hfin_G : Set.Finite {o_G :
      MulAction.orbitRel.Quotient (Lib.HilbertGalois.ITF.QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K) |
      φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) ≠ 0} := by
    refine (hfin_target.preimage hπ_inj.injOn).subset fun o_G ho ↦ ?_
    let x : MulAction.orbitRel.Quotient (Lib.HilbertGalois.ITF.QuatPTGroup D K c'.out.out)
        (ℤˣ × D.QuatAdelic ⧸ K) := Quotient.mk _ ((1 : ℤˣ), o_G.out)
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact (Quotient.out_eq x))
    have hsm : x.out.2 = t • o_G.out := by rw [← ht]; rfl
    have hB' : φ (x.out.2.out⁻¹ * D.diagEmb c'.out.out * x.out.2.out) =
        φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) := by
      rw [hsm]; exact Lib.HilbertGalois.ITF.quatPT_coset_phi_inv D K hφ c'.out.out t o_G.out
    change φ ((e_orb x).1.out⁻¹ * D.diagEmb (e_orb x).2.1.out.out.1 * (e_orb x).1.out) ≠ 0
    rw [Lib.HilbertGalois.ITF.ellTarget_phi_match D τ₀ hsplit hcurve hg K hφ hc' x, hB']
    exact ho
  let e_G := Lib.HilbertGalois.ITF.quatPTCosetDoubleCosetEquiv D K c'.out.out
  have hfin_dc : Set.Finite {q_dc : Quotient (quatEllDoubleCosetSetoid D K c'.out.out) |
      φ (q_dc.out⁻¹ * D.diagEmb c'.out.out * q_dc.out) ≠ 0} := by
    refine (hfin_G.image e_G).subset fun q_dc hq ↦ ?_
    refine ⟨e_G.symm q_dc, ?_, e_G.apply_symm_apply q_dc⟩
    have hrel : (quatEllDoubleCosetSetoid D K c'.out.out).r (e_G.symm q_dc).out.out q_dc.out := by
      have h1 : Quotient.mk (quatEllDoubleCosetSetoid D K c'.out.out) (e_G.symm q_dc).out.out =
          e_G (e_G.symm q_dc) := by
        conv_rhs => rw [← Quotient.out_eq (e_G.symm q_dc)]
        rfl
      have h2 : e_G (e_G.symm q_dc) = Quotient.mk _ q_dc.out :=
        (e_G.apply_symm_apply q_dc).trans (Quotient.out_eq q_dc).symm
      exact Quotient.exact (h1.trans h2)
    obtain ⟨t, k, htk⟩ := hrel
    have hphi_eq : φ (q_dc.out⁻¹ * D.diagEmb c'.out.out * q_dc.out) =
        φ ((e_G.symm q_dc).out.out⁻¹ * D.diagEmb c'.out.out * (e_G.symm q_dc).out.out) := by
      rw [htk]
      let z_t : D.Carrierˣ := (t.1⁻¹ * c'.out.out * t.1) * (c'.out.out)⁻¹
      have hz_t : z_t ∈ D.centerUnitsIn K := by
        have h1 := (D.centerUnitsIn K).inv_mem ((D.instNormal_centerUnitsIn K).conj_mem _ t.2 t.1⁻¹)
        have heq_zt : (t.1⁻¹ * (t.1 * c'.out.out * t.1⁻¹ * c'.out.out⁻¹) * t.1⁻¹⁻¹)⁻¹ = z_t := by
          simp [z_t]; group
        rwa [heq_zt] at h1
      have htc : t.1⁻¹ * c'.out.out * t.1 = c'.out.out * z_t := by
        rw [quat_center_comm D hz_t.1 c'.out.out]; simp [z_t]
      have hzc := quat_diagEmb_center_comm D hz_t.1 (e_G.symm q_dc).out.out
      calc φ ((D.diagEmb t.1 * (e_G.symm q_dc).out.out * k.1)⁻¹ * D.diagEmb c'.out.out *
            (D.diagEmb t.1 * (e_G.symm q_dc).out.out * k.1))
          = φ (k.1⁻¹ * ((e_G.symm q_dc).out.out⁻¹ * D.diagEmb (t.1⁻¹ * c'.out.out * t.1) *
              (e_G.symm q_dc).out.out) * k.1) := by
            congr 1; simp only [_root_.mul_inv_rev, map_mul, map_inv]; group
        _ = φ (((e_G.symm q_dc).out.out⁻¹ * D.diagEmb c'.out.out * (e_G.symm q_dc).out.out) *
              D.diagEmb z_t) := by
            rw [htc, map_mul, mul_assoc, hφ.1 _ (K.inv_mem k.2), hφ.2.1 _ k.2]
            congr 1
            rw [mul_assoc ((e_G.symm q_dc).out.out⁻¹), mul_assoc (D.diagEmb c'.out.out), ← hzc]
            group
        _ = φ ((e_G.symm q_dc).out.out⁻¹ * D.diagEmb c'.out.out * (e_G.symm q_dc).out.out) :=
            hφ.2.1 (D.diagEmb z_t) hz_t.2 _
    change φ ((e_G.symm q_dc).out.out⁻¹ * D.diagEmb c'.out.out * (e_G.symm q_dc).out.out) ≠ 0
    rw [← hphi_eq]; exact hq
  let inj_dc : Quotient (quatEllDoubleCosetSetoid D K δ) →
      Quotient (quatEllDoubleCosetSetoid D K c'.out.out) :=
    fun q ↦ Quotient.mk _ (D.diagEmb γ * q.out)
  have hinj_dc : Function.Injective inj_dc := fun q₁ q₂ h ↦ by
    obtain ⟨t, k, htk⟩ := Quotient.exact h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    apply Quotient.sound
    let t' : D.Carrierˣ := γ⁻¹ * t.1 * γ
    have ht' : t' ∈ quatProjCentralizer D K δ := by
      show t' * δ * t'⁻¹ * δ⁻¹ ∈ D.centerUnitsIn K
      have h1 := (D.instNormal_centerUnitsIn K).conj_mem _ t.2 γ⁻¹
      rw [inv_inv] at h1
      have h_eq' : γ⁻¹ * (t.1 * (γ * δ * γ⁻¹ * z⁻¹) * t.1⁻¹ * (γ * δ * γ⁻¹ * z⁻¹)⁻¹) * γ =
          t' * δ * t'⁻¹ * δ⁻¹ := by
        have hz1 : t.1 * (γ * δ * γ⁻¹ * z⁻¹) = (t.1 * (γ * δ * γ⁻¹)) * z⁻¹ := by group
        have hz2 : (γ * δ * γ⁻¹ * z⁻¹)⁻¹ = z * (γ * δ * γ⁻¹)⁻¹ := by group
        calc γ⁻¹ * (t.1 * (γ * δ * γ⁻¹ * z⁻¹) * t.1⁻¹ * (γ * δ * γ⁻¹ * z⁻¹)⁻¹) * γ
            = γ⁻¹ * ((t.1 * (γ * δ * γ⁻¹)) * (z⁻¹ * t.1⁻¹ * z) * (γ * δ * γ⁻¹)⁻¹) * γ := by
              rw [hz1, hz2]; group
          _ = γ⁻¹ * (t.1 * (γ * δ * γ⁻¹) * t.1⁻¹ * (γ * δ * γ⁻¹)⁻¹) * γ := by
              rw [show z⁻¹ * t.1⁻¹ * z = t.1⁻¹ by
                have hc'' := quat_center_comm D ((D.centerUnitsIn K).inv_mem hz).1 t.1⁻¹
                rw [← hc'']; group]
          _ = t' * δ * t'⁻¹ * δ⁻¹ := by simp only [t']; group
      rw [← hc_eq] at h_eq'
      rwa [h_eq'] at h1
    refine ⟨⟨t', ht'⟩, k, ?_⟩
    change q₂.out = D.diagEmb t' * q₁.out * k.1
    calc q₂.out = D.diagEmb γ⁻¹ * (D.diagEmb γ * q₂.out) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = D.diagEmb γ⁻¹ * (D.diagEmb t.1 * (D.diagEmb γ * q₁.out) * k.1) := by rw [htk]
      _ = D.diagEmb t' * q₁.out * k.1 := by simp only [t', map_mul, map_inv]; group
  refine (hfin_dc.preimage hinj_dc.injOn).subset fun q hq ↦ ?_
  have hrel : (quatEllDoubleCosetSetoid D K c'.out.out).r (D.diagEmb γ * q.out) (inj_dc q).out :=
    Quotient.exact (Quotient.out_eq (inj_dc q)).symm
  obtain ⟨t, k, htk⟩ := hrel
  have hphi_eq : φ ((inj_dc q).out⁻¹ * D.diagEmb c'.out.out * (inj_dc q).out) =
      φ (q.out⁻¹ * D.diagEmb δ * q.out) := by
    rw [htk]
    let z_t : D.Carrierˣ := (t.1⁻¹ * c'.out.out * t.1) * (c'.out.out)⁻¹
    have hz_t : z_t ∈ D.centerUnitsIn K := by
      have h1 := (D.centerUnitsIn K).inv_mem ((D.instNormal_centerUnitsIn K).conj_mem _ t.2 t.1⁻¹)
      have heq_zt : (t.1⁻¹ * (t.1 * c'.out.out * t.1⁻¹ * c'.out.out⁻¹) * t.1⁻¹⁻¹)⁻¹ = z_t := by
        simp [z_t]; group
      rwa [heq_zt] at h1
    have htc : t.1⁻¹ * c'.out.out * t.1 = c'.out.out * z_t := by
      rw [quat_center_comm D hz_t.1 c'.out.out]; simp [z_t]
    have hzc1 := quat_diagEmb_center_comm D hz_t.1 (D.diagEmb γ * q.out)
    have hzc2 := quat_diagEmb_center_comm D ((D.centerUnitsIn K).inv_mem hz).1 (D.diagEmb γ * q.out)
    calc φ ((D.diagEmb t.1 * (D.diagEmb γ * q.out) * k.1)⁻¹ * D.diagEmb c'.out.out *
          (D.diagEmb t.1 * (D.diagEmb γ * q.out) * k.1))
        = φ (k.1⁻¹ * ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb (t.1⁻¹ * c'.out.out * t.1) *
            (D.diagEmb γ * q.out)) * k.1) := by
          congr 1; simp only [_root_.mul_inv_rev, map_mul, map_inv]; group
      _ = φ ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb (c'.out.out * z_t) * (D.diagEmb γ * q.out)) := by
          rw [htc, mul_assoc, hφ.1 _ (K.inv_mem k.2), hφ.2.1 _ k.2]
      _ = φ (((D.diagEmb γ * q.out)⁻¹ * D.diagEmb c'.out.out * (D.diagEmb γ * q.out)) *
            D.diagEmb z_t) := by
          rw [map_mul, mul_assoc ((D.diagEmb γ * q.out)⁻¹), mul_assoc (D.diagEmb c'.out.out), ← hzc1]
          group
      _ = φ ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb c'.out.out * (D.diagEmb γ * q.out)) :=
          hφ.2.1 (D.diagEmb z_t) hz_t.2 _
      _ = φ ((q.out⁻¹ * D.diagEmb δ * q.out) * D.diagEmb z⁻¹) := by
          congr 1; rw [hc_eq]
          simp only [_root_.mul_inv_rev, map_mul, map_inv]
          have hzc2' : (D.diagEmb z)⁻¹ * (D.diagEmb γ * q.out) =
              (D.diagEmb γ * q.out) * (D.diagEmb z)⁻¹ := by
            simpa only [map_inv] using hzc2.symm
          calc q.out⁻¹ * (D.diagEmb γ)⁻¹ *
                (D.diagEmb γ * D.diagEmb δ * (D.diagEmb γ)⁻¹ * (D.diagEmb z)⁻¹) *
                (D.diagEmb γ * q.out)
              = q.out⁻¹ * D.diagEmb δ * (D.diagEmb γ)⁻¹ *
                  ((D.diagEmb z)⁻¹ * (D.diagEmb γ * q.out)) := by group
            _ = q.out⁻¹ * D.diagEmb δ * (D.diagEmb γ)⁻¹ *
                  ((D.diagEmb γ * q.out) * (D.diagEmb z)⁻¹) := by rw [hzc2']
            _ = q.out⁻¹ * D.diagEmb δ * q.out * (D.diagEmb z)⁻¹ := by group
      _ = φ (q.out⁻¹ * D.diagEmb δ * q.out) :=
          hφ.2.1 (D.diagEmb z⁻¹) ((D.centerUnitsIn K).inv_mem hz).2 _
  change φ ((inj_dc q).out⁻¹ * D.diagEmb c'.out.out * (inj_dc q).out) ≠ 0
  rw [hphi_eq]; exact hq

end Lib.HilbertGalois.SJL
