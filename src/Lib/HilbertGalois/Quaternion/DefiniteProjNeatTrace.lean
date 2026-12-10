module

public import Lib.HilbertGalois.Quaternion.DefiniteProjNeatTraceBase
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma neatOrbitPair_term_eq (D : QuatAlg F) (w : QuatWeight F)
    (K₀ : Subgroup D.QuatAdelic)
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (hZ : ∀ γ ∈ D.centerUnitsIn K₀, D.weightRep w γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K₀ φ)
    (p : QuatDoubleCoset D K₀ × (D.Carrierˣ ⧸ D.centerUnitsIn K₀)) :
    let z := neatOrbitEquiv D K₀ hneat p
    let δ := z.1.out.out
    LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w δ) *
      ((quatEllStabCard D K₀ δ z.2.out : ℂ)⁻¹) * φ (z.2.out⁻¹ * D.diagEmb δ * z.2.out) =
    φ (p.1.out⁻¹ * D.diagEmb p.2.out * p.1.out) *
      LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w p.2.out) := by
  let _ := ‹NumberField.IsTotallyReal F›
  rcases p with ⟨q, x⟩
  let Z := D.centerUnitsIn K₀
  let c := ConjClasses.mk x
  let γ := (quatConjRep_exists D K₀ c x rfl).choose
  have hγ : (QuotientGroup.mk (γ⁻¹ * c.out.out * γ) : D.Carrierˣ ⧸ Z) = x :=
    (quatConjRep_exists D K₀ c x rfl).choose_spec
  let pq : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out) :=
    Quotient.mk (quatEllDoubleCosetSetoid D K₀ c.out.out) (D.diagEmb γ * q.out)
  change LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w c.out.out) *
      ((quatEllStabCard D K₀ c.out.out pq.out : ℂ)⁻¹) * φ (pq.out⁻¹ * D.diagEmb c.out.out * pq.out) = _
  rw [quatEllStabCard_eq_one_of_projNeat D hneat c.out.out pq.out, Nat.cast_one, inv_one, mul_one]
  have htr_w : LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w c.out.out) =
      LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w x.out) := by
    have hz_w : (γ⁻¹ * c.out.out * γ)⁻¹ * x.out ∈ Z := by
      apply QuotientGroup.eq.mp; rw [QuotientGroup.out_eq', hγ]
    have hx_eq : x.out = (γ⁻¹ * c.out.out * γ) * ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) :=
      (mul_inv_cancel_left _ _).symm
    rw [hx_eq, map_mul, hZ _ hz_w, mul_one, mul_assoc γ⁻¹, map_mul, LinearMap.trace_mul_comm,
      ← map_mul, mul_inv_cancel_right]
  obtain ⟨t, u, hp⟩ := Quotient.exact (Quotient.out_eq pq).symm
  let z_t : D.Carrierˣ := t.1⁻¹ * c.out.out * t.1 * c.out.out⁻¹
  have hz_t : z_t ∈ Z := by
    have h1 := (D.instNormal_centerUnitsIn K₀).conj_mem _ (Z.inv_mem t.2) t.1⁻¹
    rw [show t.1⁻¹ * (t.1 * c.out.out * t.1⁻¹ * c.out.out⁻¹)⁻¹ * t.1⁻¹⁻¹ = z_t by
      dsimp only [z_t]; group] at h1
    exact h1
  have ht_conj : t.1⁻¹ * c.out.out * t.1 = c.out.out * z_t := by
    rw [quat_center_comm D hz_t.1 c.out.out]
    dsimp only [z_t]; group
  have hdiag_zt : (D.diagEmb γ * q.out) * D.diagEmb z_t = D.diagEmb z_t * (D.diagEmb γ * q.out) :=
    quat_diagEmb_center_comm D hz_t.1 _
  have hz_x : (γ⁻¹ * c.out.out * γ)⁻¹ * x.out ∈ Z := by
    apply QuotientGroup.eq.mp; rw [QuotientGroup.out_eq', hγ]
  have hdiag_zx : q.out * D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) =
      D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) * q.out :=
    quat_diagEmb_center_comm D hz_x.1 q.out
  have hphi_eq : φ (pq.out⁻¹ * D.diagEmb c.out.out * pq.out) =
      φ (q.out⁻¹ * D.diagEmb x.out * q.out) := by
    have hinv_t : pq.out⁻¹ * D.diagEmb c.out.out * pq.out =
        u.1⁻¹ * ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb (t.1⁻¹ * c.out.out * t.1) * (D.diagEmb γ * q.out)) * u.1 := by
      rw [hp]; simp only [_root_.mul_inv_rev, map_mul, map_inv, mul_assoc]
    have hstep1 : (D.diagEmb γ * q.out)⁻¹ * D.diagEmb (t.1⁻¹ * c.out.out * t.1) * (D.diagEmb γ * q.out) =
        (q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * q.out) * D.diagEmb z_t := by
      rw [ht_conj, map_mul]
      calc (D.diagEmb γ * q.out)⁻¹ * (D.diagEmb c.out.out * D.diagEmb z_t) * (D.diagEmb γ * q.out)
          = ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb c.out.out) * (D.diagEmb z_t * (D.diagEmb γ * q.out)) := by
            simp only [mul_assoc]
        _ = ((D.diagEmb γ * q.out)⁻¹ * D.diagEmb c.out.out) * ((D.diagEmb γ * q.out) * D.diagEmb z_t) := by
            rw [hdiag_zt]
        _ = (q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * q.out) * D.diagEmb z_t := by
            simp only [_root_.mul_inv_rev, map_mul, map_inv, mul_assoc]
    rw [hinv_t, hstep1, hφ.2.1 u.1 u.2, ← mul_assoc u.1⁻¹, hφ.2.1 _ hz_t.2, hφ.1 u.1⁻¹ (K₀.inv_mem u.2)]
    have heq2 : q.out⁻¹ * D.diagEmb x.out * q.out =
        (q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * q.out) *
          D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) := by
      conv_lhs => rw [show x.out = (γ⁻¹ * c.out.out * γ) * ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) from
        (mul_inv_cancel_left _ _).symm]
      rw [map_mul]
      calc q.out⁻¹ * (D.diagEmb (γ⁻¹ * c.out.out * γ) * D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out)) * q.out
          = q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * (D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) * q.out) := by
            simp only [mul_assoc]
        _ = q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * (q.out * D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out)) := by
            rw [hdiag_zx]
        _ = (q.out⁻¹ * D.diagEmb (γ⁻¹ * c.out.out * γ) * q.out) * D.diagEmb ((γ⁻¹ * c.out.out * γ)⁻¹ * x.out) := by
            simp only [mul_assoc]
    rw [heq2, hφ.2.1 _ hz_x.2]
  rw [htr_w, hphi_eq, mul_comm]

/-- General-weight definite orbital trace formula for projectively neat compact open `K₀`
(`∀ g, D.cosetStab K₀ g ≤ D.centerUnits`, `hZ` trivial central weight) and any `φ` supported off
`D.centerUnits`. -/
theorem trace_definiteQuatForms_projNeat_eq_orbitalSum
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (w : QuatWeight F)
    (K₀ : Subgroup D.QuatAdelic) (hopen : IsOpen (K₀ : Set D.QuatAdelic))
    (hcpt : IsCompact (K₀ : Set D.QuatAdelic))
    (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (hZ : ∀ γ ∈ D.centerUnitsIn K₀, D.weightRep w γ = 1)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K₀ φ)
    (hnc : ∀ γ ∈ D.centerUnits, ∀ g : D.QuatAdelic, φ (g⁻¹ * D.diagEmb γ * g) = 0) :
    haveI : FiniteDimensional ℂ (DefiniteQuatForms D w K₀) :=
      finiteDimensional_definiteQuatForms D hdef w K₀ hopen
    LinearMap.trace ℂ (DefiniteQuatForms D w K₀)
      ((quatConvLin D w K₀ hφ).restrict
        (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D w K₀ hφ hf)) =
      ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K₀),
        let δ := c.out.out
        LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w δ) *
          ∑' q : Quotient (quatEllDoubleCosetSetoid D K₀ δ),
            ((quatEllStabCard D K₀ δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb δ * q.out) := by
  classical
  let _ := hnc; let _ := hcpt
  have : Finite (QuatDoubleCoset D K₀) := D.finite_quatDoubleCoset_of_definite hdef K₀ hopen
  have : Fintype (QuatDoubleCoset D K₀) := Fintype.ofFinite _
  let Z := D.centerUnitsIn K₀
  let G := D.Carrierˣ ⧸ Z
  let E := definiteFormsEquivPiNeat D w K₀ hopen hneat hZ
  let T := (quatConvLin D w K₀ hφ).restrict (fun _ hf ↦ quatConvOp_mem_definiteQuatForms D w K₀ hφ hf)
  let S_K : Finset (D.QuatAdelic ⧸ K₀) := hφ.2.2.toFinset
  let ι (q : QuatDoubleCoset D K₀) : G → D.QuatAdelic ⧸ K₀ := fun x ↦
    Quotient.liftOn' x (fun γ ↦ QuotientGroup.mk (q.out⁻¹ * D.diagEmb γ * q.out)) fun γ₁ γ₂ h ↦
      QuotientGroup.eq.mpr <| by
        rw [show (q.out⁻¹ * D.diagEmb γ₁ * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb γ₂ * q.out) =
          q.out⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * q.out by rw [map_mul, map_inv]; group]
        exact quat_mem_cosetStab_iff.mp (quat_centerUnitsIn_le_cosetStab q.out (QuotientGroup.leftRel_apply.mp h))
  have hι_mk (q : QuatDoubleCoset D K₀) (γ : D.Carrierˣ) :
      ι q (QuotientGroup.mk γ) = QuotientGroup.mk (q.out⁻¹ * D.diagEmb γ * q.out) := rfl
  have hι_inj (q : QuatDoubleCoset D K₀) : Function.Injective (ι q) := fun x₁ x₂ h ↦ by
    induction x₁ using Quotient.inductionOn' with | h γ₁ =>
    induction x₂ using Quotient.inductionOn' with | h γ₂ =>
    apply QuotientGroup.eq.mpr; have hK := QuotientGroup.eq.mp h
    rw [show (q.out⁻¹ * D.diagEmb γ₁ * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb γ₂ * q.out) =
      q.out⁻¹ * D.diagEmb (γ₁⁻¹ * γ₂) * q.out by rw [map_mul, map_inv]; group] at hK
    exact (cosetStab_eq_centerUnitsIn_of_projNeat D hneat q.out).le (quat_mem_cosetStab_iff.mpr hK)
  have hι_out (q : QuatDoubleCoset D K₀) (x : G) :
      ∃ u : K₀, (ι q x).out = q.out⁻¹ * D.diagEmb x.out * q.out * (u : D.QuatAdelic) := by
    have hx : ι q x = QuotientGroup.mk (q.out⁻¹ * D.diagEmb x.out * q.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' x, hι_mk]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K₀ (q.out⁻¹ * D.diagEmb x.out * q.out)
    exact ⟨u, hx ▸ hu⟩
  have hrange_ι (q : QuatDoubleCoset D K₀) (r : D.QuatAdelic ⧸ K₀) :
      Quotient.mk (quatDoubleCosetSetoid D K₀) (q.out * r.out) = q ↔ r ∈ Set.range (ι q) := by
    refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    · obtain ⟨γ, u, hu⟩ := Quotient.eq.mp (h.trans (Quotient.out_eq q).symm)
      refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
      rw [hι_mk, ← QuotientGroup.out_eq' r]; apply QuotientGroup.eq.mpr
      have hmul : q.out * r.out = D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹ := by
        calc q.out * r.out = (D.diagEmb γ)⁻¹ * (D.diagEmb γ * (q.out * r.out) * u) * (u : D.QuatAdelic)⁻¹ := by group
          _ = D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹ := by rw [← hu, map_inv]
      rw [show (q.out⁻¹ * D.diagEmb γ⁻¹ * q.out)⁻¹ * r.out = q.out⁻¹ * (D.diagEmb γ⁻¹)⁻¹ * (q.out * r.out) by group,
        hmul, show q.out⁻¹ * (D.diagEmb γ⁻¹)⁻¹ * (D.diagEmb γ⁻¹ * q.out * (u : D.QuatAdelic)⁻¹) =
          (u : D.QuatAdelic)⁻¹ by group]
      exact K₀.inv_mem u.2
    · obtain ⟨u, hu⟩ := hι_out q x
      exact ((Quotient.sound (s := quatDoubleCosetSetoid D K₀) ⟨x.out, u, by rw [hu]; group⟩).symm).trans
        (Quotient.out_eq q)
  let T_q (q : QuatDoubleCoset D K₀) : Finset G := S_K.preimage (ι q) (hι_inj q).injOn
  let T_all : Finset G := Finset.univ.biUnion T_q
  have hvanish (q : QuatDoubleCoset D K₀) (x : G) (hx : x ∉ T_all) :
      φ (q.out⁻¹ * D.diagEmb x.out * q.out) = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := hι_out q x
    have hmem : ι q x ∈ S_K := by
      rw [Set.Finite.mem_toFinset]; change φ (ι q x).out ≠ 0; rwa [hu, hφ.2.1 u u.2]
    exact hx (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_preimage.mpr hmem⟩)
  have hblock (q : QuatDoubleCoset D K₀) :
      LinearMap.trace ℂ (QuatWeightSpace F w)
          ((LinearMap.proj q).comp ((E.conj T).comp (LinearMap.single ℂ _ q))) =
        ∑ x ∈ T_all, φ (q.out⁻¹ * D.diagEmb x.out * q.out) *
          LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w x.out) := by
    let A_q := (LinearMap.proj q).comp ((E.conj T).comp (LinearMap.single ℂ _ q))
    let B_q : QuatWeightSpace F w →ₗ[ℂ] QuatWeightSpace F w :=
      ∑ x ∈ T_q q, φ (q.out⁻¹ * D.diagEmb x.out * q.out) • D.weightRep w x.out
    have hAB : A_q = B_q := LinearMap.ext fun v ↦ by
      let f : DefiniteQuatForms D w K₀ := E.symm (Pi.single q v)
      have hf_eq : E f = Pi.single q v := E.apply_symm_apply (Pi.single q v)
      have hf_out : f.1 q.out = v := by change E f q = v; rw [hf_eq, Pi.single_eq_same]
      change (E (T f) q) = B_q v
      change ∑' r : D.QuatAdelic ⧸ K₀, φ r.out • f.1 (q.out * r.out) = B_q v
      rw [tsum_eq_sum (s := S_K) fun r hr ↦ by simp [show φ r.out = 0 by simpa [S_K, Set.Finite.mem_toFinset] using hr]]
      have hzero_out (r : D.QuatAdelic ⧸ K₀) (hr : r ∉ Set.range (ι q)) : φ r.out • f.1 (q.out * r.out) = 0 := by
        have hnq : Quotient.mk (quatDoubleCosetSetoid D K₀) (q.out * r.out) ≠ q := fun h ↦ hr ((hrange_ι q r).mp h)
        obtain ⟨γ, u, hu⟩ := quatDoubleCoset_eq_exists (D := D) (K := K₀) (q.out * r.out)
        have hval : f.1 (Quotient.mk (quatDoubleCosetSetoid D K₀) (q.out * r.out)).out = 0 := by
          change E f (Quotient.mk (quatDoubleCosetSetoid D K₀) (q.out * r.out)) = 0
          rw [hf_eq, Pi.single_eq_of_ne hnq]
        rw [hu, f.2.2.2 u u.2, f.2.2.1, hval, map_zero, smul_zero]
      rw [← Finset.sum_filter_of_ne (p := fun r ↦ r ∈ Set.range (ι q)) fun r _ hne ↦ by_contra fun hr ↦ hne (hzero_out r hr)]
      have hbij : ∑ x ∈ T_q q, φ (q.out⁻¹ * D.diagEmb x.out * q.out) • D.weightRep w x.out v =
          ∑ r ∈ S_K.filter (fun r ↦ r ∈ Set.range (ι q)), φ r.out • f.1 (q.out * r.out) :=
        Finset.sum_nbij' (fun x ↦ ι q x) (fun r ↦ if h : r ∈ Set.range (ι q) then h.choose else QuotientGroup.mk 1)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hx, ⟨x, rfl⟩⟩)
          (fun r hr ↦ by obtain ⟨hrK, hr_r⟩ := Finset.mem_filter.mp hr; simp only [hr_r, ↓reduceDIte]
                         rw [Finset.mem_preimage, hr_r.choose_spec]; exact hrK)
          (fun x _ ↦ by have hrx : ι q x ∈ Set.range (ι q) := ⟨x, rfl⟩; simp only [hrx, ↓reduceDIte]; exact hι_inj q hrx.choose_spec)
          (fun r hr ↦ by have hr_r := (Finset.mem_filter.mp hr).2; simp only [hr_r, ↓reduceDIte]; exact hr_r.choose_spec)
          (fun x _ ↦ by obtain ⟨u, hu⟩ := hι_out q x; rw [hu, hφ.2.1 u u.2,
                           show q.out * (q.out⁻¹ * D.diagEmb x.out * q.out * (u : D.QuatAdelic)) =
                             (D.diagEmb x.out * q.out) * (u : D.QuatAdelic) by simp only [mul_assoc, mul_inv_cancel_left],
                           f.2.2.2 u u.2, f.2.2.1, hf_out])
      rw [← hbij]; simp only [B_q, LinearMap.sum_apply, LinearMap.smul_apply]
    change LinearMap.trace ℂ (QuatWeightSpace F w) A_q = _
    rw [hAB, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    exact Finset.sum_subset (Finset.subset_biUnion_of_mem T_q (Finset.mem_univ q)) fun x _ hx ↦ by
      have h0 : φ (q.out⁻¹ * D.diagEmb x.out * q.out) = 0 := by
        by_contra hne; obtain ⟨u, hu⟩ := hι_out q x
        exact hx (Finset.mem_preimage.mpr (by rw [Set.Finite.mem_toFinset]; change φ (ι q x).out ≠ 0; rwa [hu, hφ.2.1 u u.2]))
      rw [h0, zero_mul]
  have htr_lhs : LinearMap.trace ℂ (DefiniteQuatForms D w K₀) T =
      ∑ p ∈ (Finset.univ : Finset (QuatDoubleCoset D K₀)) ×ˢ T_all,
        φ (p.1.out⁻¹ * D.diagEmb p.2.out * p.1.out) *
          LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w p.2.out) := by
    rw [← LinearMap.trace_conj' T E, trace_pi_weight (E.conj T), Finset.sum_product]
    exact Finset.sum_congr rfl fun q _ ↦ hblock q
  let eOrb := neatOrbitEquiv D K₀ hneat
  let S_pair : Finset (QuatDoubleCoset D K₀ × G) := Finset.univ ×ˢ T_all
  let S_sig := S_pair.image eOrb
  let C_all : Finset (ConjClasses G) := S_sig.image Sigma.fst
  have hvanish_sig (z : Σ c : ConjClasses G, Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out))
      (hz : z ∉ S_sig) :
      LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w z.1.out.out) *
        ((quatEllStabCard D K₀ z.1.out.out z.2.out : ℂ)⁻¹) * φ (z.2.out⁻¹ * D.diagEmb z.1.out.out * z.2.out) = 0 := by
    let p := eOrb.symm z
    have hp : p ∉ S_pair := fun hm ↦ hz (Finset.mem_image.mpr ⟨p, hm, eOrb.apply_symm_apply z⟩)
    have hx : p.2 ∉ T_all := fun hm ↦ hp (Finset.mem_product.mpr ⟨Finset.mem_univ p.1, hm⟩)
    have hteq := neatOrbitPair_term_eq D w K₀ hneat hZ hφ p
    rw [eOrb.apply_symm_apply z] at hteq
    rw [hteq, hvanish p.1 p.2 hx, zero_mul]
  have hvanish_c (c : ConjClasses G) (hc : c ∉ C_all) :
      LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w c.out.out) *
        ∑' q : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out),
          ((quatEllStabCard D K₀ c.out.out q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb c.out.out * q.out) = 0 := by
    have hz (q : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out)) : (⟨c, q⟩ : _) ∉ S_sig :=
      fun hm ↦ hc (Finset.mem_image.mpr ⟨⟨c, q⟩, hm, rfl⟩)
    have hq (q : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out)) :
        LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w c.out.out) *
          (((quatEllStabCard D K₀ c.out.out q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb c.out.out * q.out)) = 0 := by
      simpa [mul_assoc] using hvanish_sig ⟨c, q⟩ (hz q)
    rw [← tsum_mul_left]
    simp only [hq, tsum_zero]
  rw [htr_lhs, tsum_eq_sum (s := C_all) hvanish_c]
  have hfib (c : ConjClasses G) :
      LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w c.out.out) *
          ∑' q : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out),
            ((quatEllStabCard D K₀ c.out.out q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb c.out.out * q.out) =
        ∑ z ∈ S_sig with z.1 = c,
          LinearMap.trace ℂ (QuatWeightSpace F w) (D.weightRep w z.1.out.out) *
            ((quatEllStabCard D K₀ z.1.out.out z.2.out : ℂ)⁻¹) * φ (z.2.out⁻¹ * D.diagEmb z.1.out.out * z.2.out) := by
    let ι_c : Quotient (quatEllDoubleCosetSetoid D K₀ c.out.out) →
        Σ c' : ConjClasses G, Quotient (quatEllDoubleCosetSetoid D K₀ c'.out.out) := fun q ↦ ⟨c, q⟩
    have hι_c_inj : Function.Injective ι_c := fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2
    let S_c := S_sig.preimage ι_c hι_c_inj.injOn
    rw [← tsum_mul_left, tsum_eq_sum (s := S_c) fun q hq ↦ by
      simpa [mul_assoc] using hvanish_sig ⟨c, q⟩ fun hm ↦ hq (Finset.mem_preimage.mpr hm)]
    refine Finset.sum_nbij' (fun q ↦ ⟨c, q⟩)
      (fun z ↦ if h : z.1 = c then h ▸ z.2 else Quotient.mk _ 1)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hq, rfl⟩)
      (fun z hz ↦ by
        obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz
        rcases z with ⟨c', q'⟩; dsimp at hzc; subst hzc
        simpa [S_c, ι_c] using hzS)
      (fun q _ ↦ by simp)
      (fun z hz ↦ by
        obtain ⟨_, hzc⟩ := Finset.mem_filter.mp hz
        rcases z with ⟨c', q'⟩; dsimp at hzc; subst hzc; simp)
      (fun q _ ↦ by ring)
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (s := S_sig) (t := C_all) (g := Sigma.fst)
    (fun z hz ↦ Finset.mem_image.mpr ⟨z, hz, rfl⟩)]
  dsimp only [S_sig]
  rw [Finset.sum_image (g := eOrb) (fun _ _ _ _ h ↦ eOrb.injective h)]
  exact Finset.sum_congr rfl fun p _ ↦ (neatOrbitPair_term_eq D w K₀ hneat hZ hφ p).symm

end Lib.HilbertGalois
