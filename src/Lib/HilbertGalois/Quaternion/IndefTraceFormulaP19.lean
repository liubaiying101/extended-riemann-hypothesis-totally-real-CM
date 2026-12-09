module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP18
import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP13
import Lib.Speed

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma ellTarget_match (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw₀ : 3 ≤ w.k τ₀)
    (K : Subgroup D.QuatAdelic) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out)
    (o_X : let _ := quatPTPairAction D τ₀ K c'.out.out
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (ℤˣ × (D.QuatAdelic ⧸ K))) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    (let _ := indefProjGammaConjAction D τ₀ K
        (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out
     (Nat.card (MulAction.stabilizer
        (indefProjGamma' D τ₀ K (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out)
        (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).2.1.out) : ℂ)⁻¹) *
      φ ((ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out⁻¹ *
        D.diagEmb (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).2.1.out.out.1 *
        (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out) *
      indefEllFactor D τ₀ hsplit w
        (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).2.1.out.out.1 =
    (Nat.card (MulAction.stabilizer (QuatPTGroup D K c'.out.out) o_X.out) : ℂ)⁻¹ *
      φ (o_X.out.2.out⁻¹ * D.diagEmb c'.out.out * o_X.out.2.out) *
      indefEllFactorSigned D τ₀ hsplit w c'.out.out o_X.out.1 := by
  intro _
  let γ₀ : D.Carrierˣ := c'.out.out
  let PT := QuatPTGroup D K γ₀
  have hφm := ellTarget_phi_match D τ₀ hsplit hcurve hg K hφ hc' o_X
  have heq : ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X =
      ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' o_X.out := by
    conv_lhs => rw [← Quotient.out_eq o_X]
    rfl
  obtain ⟨hs, hq⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K o_X.out
  let d := decompOfQuat D τ₀ hsplit hcurve hg K o_X.out
  let q := d.1; let s := d.2.1; let u := d.2.2
  change detSignD D τ₀ s = o_X.out.1 at hs
  change D.diagEmb s * q.out * u.1 = o_X.out.2.out at hq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let γ₁ : D.plusGroup τ₀ := ⟨s⁻¹ * γ₀ * s, conj_inv_mem_plusGroup D τ₀ hc' s⟩
  have hstab1 := stabilizer_quatPT_pair_card D τ₀ K hc' hs hq
  rcases htgt_def : ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X with ⟨q'', ⟨o', ho'⟩⟩
  have htgt_eq : (⟨q'', ⟨o', ho'⟩⟩ : EllTargetQuat D τ₀ K c') = ellTargetMkOrb D τ₀ K hc' q s :=
    htgt_def.symm.trans heq
  have hq_eq : q'' = q := congrArg Sigma.fst htgt_eq
  subst hq_eq
  have ho_eq : o' = Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) (QuotientGroup.mk γ₁) :=
    ellTarget_snd_eq htgt_eq rfl
  dsimp only
  have hφm' : φ (q.out⁻¹ * D.diagEmb o'.out.out.1 * q.out) =
      φ (o_X.out.2.out⁻¹ * D.diagEmb γ₀ * o_X.out.2.out) := by
    have hcongr : ∀ {a b : EllTargetQuat D τ₀ K c'}, a = b →
        φ (a.1.out⁻¹ * D.diagEmb a.2.1.out.out.1 * a.1.out) =
        φ (b.1.out⁻¹ * D.diagEmb b.2.1.out.out.1 * b.1.out) := by
      rintro a _ rfl; rfl
    exact (hcongr htgt_def.symm).trans hφm
  have hstab :
      (let _ := indefProjGammaConjAction D τ₀ K q.out
       Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out) o'.out)) =
      Nat.card (MulAction.stabilizer PT o_X.out) := by
    have horb_s : o'.out ∈ MulAction.orbit (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :=
      Quotient.exact ((Quotient.out_eq o').trans ho_eq)
    rw [← stabilizer_conj_card horb_s, hstab1]
  have hfac : indefEllFactor D τ₀ hsplit w o'.out.out.1 =
      indefEllFactorSigned D τ₀ hsplit w γ₀ o_X.out.1 := by
    obtain ⟨δ, a, hout⟩ := indefOrbit_out_rep D τ₀ K q γ₁ o' ho_eq
    rw [hout]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have hγ_conj_ell : IsIndefElliptic D τ₀ (δ.1.1 * γ₁.1 * δ.1.1⁻¹) := by
      rw [isIndefElliptic_conj, show γ₁.1 = s⁻¹ * γ₀ * (s⁻¹)⁻¹ by dsimp [γ₁]; group, isIndefElliptic_conj]
      exact hc'
    have haz : a.1.1 ∈ D.centerUnitsIn K := a.2
    rw [indefEllFactor_mul_center D τ₀ hsplit w hw₀ K hZ hγ_conj_ell haz,
      show δ.1.1 * γ₁.1 * δ.1.1⁻¹ = (δ.1.1 * s⁻¹) * γ₀ * (δ.1.1 * s⁻¹)⁻¹ by dsimp [γ₁]; group,
      indefEllFactor_conj D τ₀ hsplit w hc' (δ.1.1 * s⁻¹)]
    have hplus_δ : detSignD D τ₀ δ.1.1 = 1 := detSignD_eq_one_of_mem_plusGroup D τ₀ δ.1.2
    have hε_inv : (o_X.out.1)⁻¹ = o_X.out.1 := by
      rcases Int.units_eq_one_or o_X.out.1 with h | h <;> simp [h]
    rw [map_mul, map_inv, hplus_δ, one_mul, hs, hε_inv]
  rw [hstab, hφm', hfac]

abbrev quatPTProj (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (γ₀ : D.Carrierˣ) :
    let _ := quatPTPairAction D τ₀ K γ₀
    let _ := quatPTCosetAction D K γ₀
    MulAction.orbitRel.Quotient (QuatPTGroup D K γ₀) (ℤˣ × (D.QuatAdelic ⧸ K)) →
      MulAction.orbitRel.Quotient (QuatPTGroup D K γ₀) (D.QuatAdelic ⧸ K) :=
  Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩

lemma fiber_sum_quatPT_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {γ₀ : D.Carrierˣ} (hc' : IsIndefElliptic D τ₀ γ₀)
    (o_G : let _ := quatPTCosetAction D K γ₀
      MulAction.orbitRel.Quotient (QuatPTGroup D K γ₀) (D.QuatAdelic ⧸ K)) :
    let _ := quatPTPairAction D τ₀ K γ₀
    let _ := quatPTCosetAction D K γ₀
    (∑' f : {o_X // quatPTProj D τ₀ K γ₀ o_X = o_G},
      (Nat.card (MulAction.stabilizer (QuatPTGroup D K γ₀) f.1.out) : ℂ)⁻¹ *
        φ (f.1.out.2.out⁻¹ * D.diagEmb γ₀ * f.1.out.2.out) *
        indefEllFactorSigned D τ₀ hsplit w γ₀ f.1.out.1) =
      ((Nat.card (MulAction.stabilizer (QuatPTGroup D K γ₀) o_G.out) : ℂ)⁻¹ *
        φ (o_G.out.out⁻¹ * D.diagEmb γ₀ * o_G.out.out)) *
        ∑ ε : ℤˣ, indefEllFactorSigned D τ₀ hsplit w γ₀ ε := by
  classical
  intro _ _
  let PT := QuatPTGroup D K γ₀
  let G_K := D.QuatAdelic ⧸ K
  let _ := quatPTSignAction D τ₀ K γ₀
  let π := quatPTProj D τ₀ K γ₀
  let A : ℤˣ → ℂ := indefEllFactorSigned D τ₀ hsplit w γ₀
  let B (g : G_K) : ℂ := φ (g.out⁻¹ * D.diagEmb γ₀ * g.out)
  have hB_inv := quatPT_coset_phi_inv D K hφ γ₀
  have hA_inv := quatPT_signed_factor_inv D τ₀ hsplit hcurve w hw hw₀ K hZ hc'
  let g₀ := o_G.out
  let H := MulAction.stabilizer PT g₀
  obtain ⟨hs₀, hg₀⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K ((1 : ℤˣ), g₀)
  have h_pair_fin : Finite (MulAction.stabilizer PT ((1 : ℤˣ), g₀)) := by
    let q₀ := (decompOfQuat D τ₀ hsplit hcurve hg K ((1 : ℤˣ), g₀)).1
    let s₀ := (decompOfQuat D τ₀ hsplit hcurve hg K ((1 : ℤˣ), g₀)).2.1
    let γ₁ : D.plusGroup τ₀ := ⟨s₀⁻¹ * γ₀ * s₀, conj_inv_mem_plusGroup D τ₀ hc' s₀⟩
    let _ := indefProjGammaConjAction D τ₀ K q₀.out
    have hγ₁_ell : IsIndefElliptic D τ₀ (QuotientGroup.mk γ₁ :
        D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K).out.1 := by
      have ha := QuotientGroup.eq.mp (QuotientGroup.out_eq'
        (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
      have ha_inv : ((Quotient.out (QuotientGroup.mk γ₁ :
          D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) : D.plusGroup τ₀)⁻¹ * γ₁).1⁻¹ ∈
          D.centerUnits := ((D.centerUnitsIn K).inv_mem ha).1
      rw [show (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K).out.1 =
          γ₁.1 * ((QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K).out⁻¹ * γ₁).1⁻¹ by
        change _ = γ₁.1 * ((QuotientGroup.mk γ₁).out.1⁻¹ * γ₁.1)⁻¹; group,
        isIndefElliptic_mul_center D τ₀ ha_inv]
      exact (isIndefElliptic_conj D τ₀ s₀⁻¹ γ₀).mpr hc'
    have _ := finite_indefProjGamma_elliptic_stabilizer D τ₀ hsplit hcurve hg K hopen hcpt q₀
      (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K).out hγ₁_ell
      (indefProjGammaConjAction D τ₀ K q₀.out) rfl
    have _ : Finite (MulAction.stabilizer (indefProjGamma' D τ₀ K q₀.out)
        (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) := by
      rw [← QuotientGroup.out_eq' (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)]
      infer_instance
    exact Nat.finite_of_card_ne_zero (by
      rw [← stabilizer_quatPT_pair_card D τ₀ K hc' hs₀ hg₀]
      exact Nat.card_pos.ne')
  let detSignPT : PT →* ℤˣ := QuotientGroup.lift _
    ((detSignD D τ₀).comp (quatProjCentralizer D K γ₀).subtype)
    fun t ht ↦ detSignD_centerUnits D τ₀ ht.1
  let K_H := (detSignPT.comp H.subtype).ker
  have hK_fin : Finite K_H := Finite.of_injective (fun k : K_H ↦ (⟨k.1.1, by
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]
    exact Prod.ext (by
      have hk1 : detSignPT k.1.1 = 1 := k.2
      have hact : ∀ t : PT, t • (1 : ℤˣ) = detSignPT t * 1 := fun t ↦
        QuotientGroup.induction_on t fun _ ↦ rfl
      rw [hact, hk1, one_mul]) k.1.2⟩ : MulAction.stabilizer PT ((1 : ℤˣ), g₀)))
    (fun a b h ↦ by
      rcases a with ⟨⟨a, ha1⟩, ha2⟩; rcases b with ⟨⟨b, hb1⟩, hb2⟩
      cases congrArg Subtype.val h; rfl)
  have hQ_fin : Finite (H ⧸ K_H) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (detSignPT.comp H.subtype)).symm.toEquiv
  have hH_fin : Finite H := Nat.finite_of_card_ne_zero (by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K_H]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  let _ : Fintype H := Fintype.ofFinite H
  let e_fib : MulAction.orbitRel.Quotient H ℤˣ ≃ {o_X // π o_X = o_G} :=
    Equiv.ofBijective (Quotient.lift (fun ε : ℤˣ ↦
        (⟨Quotient.mk _ (ε, g₀), Quotient.out_eq o_G⟩ : {o_X // π o_X = o_G}))
      fun ε₁ ε₂ ⟨h, hh⟩ ↦ Subtype.ext <| Quotient.sound ⟨h.1, Prod.ext hh h.2⟩)
      ⟨fun a₁ a₂ h ↦ Quotient.inductionOn₂ a₁ a₂ (fun ε₁ ε₂ h ↦ by
          obtain ⟨t, ht⟩ := Quotient.exact (Subtype.ext_iff.mp h)
          exact Quotient.sound ⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩) h,
        fun ⟨o_X, ho_X⟩ ↦ by
          induction o_X using Quotient.inductionOn with
          | h p =>
            obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp
              (Quotient.exact ((Quotient.out_eq o_G).trans ho_X.symm))
            refine ⟨Quotient.mk _ (t • p.1), Subtype.ext <| Quotient.sound ⟨t, Prod.ext rfl ht⟩⟩⟩
  rw [← e_fib.tsum_eq]
  have h_term (e_H : MulAction.orbitRel.Quotient H ℤˣ) :
      (Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) : ℂ)⁻¹ *
        φ ((e_fib e_H).1.out.2.out⁻¹ * D.diagEmb γ₀ * (e_fib e_H).1.out.2.out) *
        indefEllFactorSigned D τ₀ hsplit w γ₀ (e_fib e_H).1.out.1 =
      (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B g₀ * A e_H.out := by
    let ε := e_H.out
    have horb : (e_fib e_H).1.out ∈ MulAction.orbit PT (ε, g₀) :=
      Quotient.exact ((Quotient.out_eq (e_fib e_H).1).trans (by rw [← Quotient.out_eq e_H]; rfl))
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
    have hcard : Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) =
        Nat.card (MulAction.stabilizer H ε) := by
      rw [← stabilizer_conj_card horb]
      exact (Nat.card_congr (Equiv.ofBijective (fun s : MulAction.stabilizer H ε ↦ (⟨s.1.1, by
        rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]; exact Prod.ext s.2 s.1.2⟩ :
          MulAction.stabilizer PT (ε, g₀)))
        ⟨fun a b h ↦ by
          rcases a with ⟨⟨a, ha1⟩, ha2⟩; rcases b with ⟨⟨b, hb1⟩, hb2⟩
          cases congrArg Subtype.val h; rfl,
         fun ⟨t, ht⟩ ↦ ⟨⟨⟨t, (Prod.ext_iff.mp ht).2⟩, (Prod.ext_iff.mp ht).1⟩, rfl⟩⟩)).symm
    change (Nat.card (MulAction.stabilizer PT (e_fib e_H).1.out) : ℂ)⁻¹ *
        B (e_fib e_H).1.out.2 * A (e_fib e_H).1.out.1 = _
    rw [hcard, ← ht, Prod.smul_mk]
    dsimp only [A, B]
    rw [hB_inv, hA_inv]
  have _ : Finite (MulAction.orbitRel.Quotient H ℤˣ) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient H ℤˣ) := Fintype.ofFinite _
  rw [tsum_congr h_term, tsum_fintype]
  have h_orb_stab (e_H : MulAction.orbitRel.Quotient H ℤˣ) :
      (Nat.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ * B g₀ * A e_H.out =
        (Nat.card H : ℂ)⁻¹ * B g₀ * ∑ x : MulAction.orbit H e_H.out, A x.1 := by
    have hsum_orb : (∑ x : MulAction.orbit H e_H.out, A x.1) =
        (Fintype.card (MulAction.orbit H e_H.out) : ℂ) * A e_H.out := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun ⟨_, h, rfl⟩ _ ↦ hA_inv h.1 e_H.out
    have hc1 : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨e_H.out, MulAction.mem_orbit_self _⟩⟩).ne'
    have hc2 : (Nat.card (MulAction.stabilizer H e_H.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hc3 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hsum_orb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcast : (Fintype.card (MulAction.orbit H e_H.out) : ℂ) *
        (Fintype.card (MulAction.stabilizer H e_H.out) : ℂ) = (Fintype.card H : ℂ) := by
      exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group H e_H.out
    have hinv : (Fintype.card (MulAction.stabilizer H e_H.out) : ℂ)⁻¹ =
        (Fintype.card H : ℂ)⁻¹ * (Fintype.card (MulAction.orbit H e_H.out) : ℂ) := by
      rw [← hcast]; field_simp [hc1, hc2, hc3]
    rw [hinv]; ring
  simp_rw [h_orb_stab, ← Finset.mul_sum]
  let e_part : (Σ e_H : MulAction.orbitRel.Quotient H ℤˣ, MulAction.orbit H e_H.out) ≃ ℤˣ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun ε ↦ ⟨Quotient.mk _ ε, ⟨ε, by
        obtain ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H ℤˣ) ε))
        dsimp only at hh; exact ⟨h⁻¹, by dsimp only; rw [← hh, inv_smul_smul]⟩⟩⟩
      left_inv := fun ⟨e_H, ⟨ε, hε⟩⟩ ↦ by
        have heq : Quotient.mk (MulAction.orbitRel H ℤˣ) ε = e_H := (Quotient.out_eq e_H) ▸ Quotient.sound hε
        subst heq; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_sigma']; congr 1
  exact Fintype.sum_equiv e_part (fun p ↦ A p.2.1) A fun _ ↦ rfl

lemma indefEllFactorSigned_sum (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ₀ : D.Carrierˣ) :
    (∑ ε : ℤˣ, indefEllFactorSigned D τ₀ hsplit w γ₀ ε) =
      (((realEmb τ₀ (D.nrd γ₀.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        (ellOrbital1D (w.k τ₀) (indefEllAngle D τ₀ γ₀) +
          ellOrbital1D (w.k τ₀) (-indefEllAngle D τ₀ γ₀)) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by
      ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp,
    Finset.sum_pair (by decide)]
  dsimp only [indefEllFactorSigned]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
  by_cases hp : 0 < (D.toGL2Real τ₀ hsplit γ₀).1 1 0
  · simp only [hp, ↓reduceIte, one_mul]; ring
  · simp only [hp, ↓reduceIte, neg_mul, one_mul, neg_neg]; ring

omit [IsTotallyReal F] in
noncomputable def quatPTCosetDoubleCosetEquiv (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (γ₀ : D.Carrierˣ) :
    let _ := quatPTCosetAction D K γ₀
    MulAction.orbitRel.Quotient (QuatPTGroup D K γ₀) (D.QuatAdelic ⧸ K) ≃
      Quotient (quatEllDoubleCosetSetoid D K γ₀) :=
  let PT := QuatPTGroup D K γ₀
  let G_K := D.QuatAdelic ⧸ K
  let _ := quatPTCosetAction D K γ₀
  Equiv.ofBijective (Quotient.lift (fun g : G_K ↦ Quotient.mk (quatEllDoubleCosetSetoid D K γ₀) g.out)
    fun g₁ g₂ ⟨t, ht⟩ ↦ by
      induction t using QuotientGroup.induction_on with
      | H t =>
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (D.diagEmb t.1 * g₂.out)
        have hg : g₁ = QuotientGroup.mk (D.diagEmb t.1 * g₂.out) := by
          rw [← ht]; conv_lhs => rw [← QuotientGroup.out_eq' g₂]
          rfl
        symm; exact Quotient.sound (s := quatEllDoubleCosetSetoid D K γ₀) ⟨t, k₀, by rw [hg, hk₀]⟩)
    ⟨fun o₁ o₂ h ↦ Quotient.inductionOn₂ o₁ o₂ (fun g₁ g₂ h ↦ by
        obtain ⟨t, u, hu⟩ := Quotient.exact h
        exact Quotient.sound ⟨QuotientGroup.mk ⟨t.1⁻¹, (quatProjCentralizer D K γ₀).inv_mem t.2⟩, by
          conv_lhs => rw [← QuotientGroup.out_eq' g₂]
          rw [← QuotientGroup.out_eq' g₁]
          change QuotientGroup.mk (D.diagEmb t.1⁻¹ * g₂.out) = QuotientGroup.mk g₁.out
          exact QuotientGroup.eq.mpr (by
            rw [hu, show (D.diagEmb t.1⁻¹ * (D.diagEmb t.1 * g₁.out * u.1))⁻¹ * g₁.out = u.1⁻¹ by
              simp only [map_inv]; group]
            exact K.inv_mem u.2)⟩) h,
      fun q_dc ↦ Quotient.inductionOn q_dc fun g ↦ ⟨Quotient.mk _ (QuotientGroup.mk g), Quotient.sound (by
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K g
        exact ⟨1, k₀⁻¹, by simp [hk₀]⟩)⟩⟩

noncomputable def ellTargetLhsTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (φ : D.QuatAdelic → ℂ) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    (p : EllTargetQuat D τ₀ K c') : ℂ :=
  let _ := indefProjGammaConjAction D τ₀ K p.1.out
  (Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K p.1.out) p.2.1.out) : ℂ)⁻¹ *
    φ (p.1.out⁻¹ * D.diagEmb p.2.1.out.out.1 * p.1.out) *
    indefEllFactor D τ₀ hsplit w p.2.1.out.out.1

lemma ellTarget_summable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    Set.Finite {p : EllTargetQuat D τ₀ K c' |
        φ (p.1.out⁻¹ * D.diagEmb p.2.1.out.out.1 * p.1.out) ≠ 0} ∧
      Summable (ellTargetLhsTerm D τ₀ hsplit w K φ (c' := c')) ∧
      ∀ q : IndefDoubleCoset D τ₀ K,
        let _ := indefProjGammaConjAction D τ₀ K q.out
        Summable fun o ↦ ellTargetLhsTerm D τ₀ hsplit w K φ (c' := c') ⟨q, o⟩ := by
  classical
  have hfin_q (q : IndefDoubleCoset D τ₀ K) :
      let _ := indefProjGammaConjAction D τ₀ K q.out
      Set.Finite {o : {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) //
        ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c'} |
      φ (q.out⁻¹ * D.diagEmb o.1.out.out.1 * q.out) ≠ 0} := by
    let _ := indefProjGammaConjAction D τ₀ K q.out
    refine ((finite_indef_elliptic_orbits_support D τ₀ hsplit hcurve hg K hopen hcpt hφ q).preimage
      Subtype.coe_injective.injOn).subset fun o ho ↦ ⟨?_, ho⟩
    exact (isIndefElliptic_of_conjClass_eq D τ₀ K o.2).mpr hc'
  have : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  have hfin_target : Set.Finite {p : EllTargetQuat D τ₀ K c' |
      φ (p.1.out⁻¹ * D.diagEmb p.2.1.out.out.1 * p.1.out) ≠ 0} := by
    rw [show {p : EllTargetQuat D τ₀ K c' | φ (p.1.out⁻¹ * D.diagEmb p.2.1.out.out.1 * p.1.out) ≠ 0} =
        ⋃ q : IndefDoubleCoset D τ₀ K, Sigma.mk q ''
          {o | φ (q.out⁻¹ * D.diagEmb o.1.out.out.1 * q.out) ≠ 0} by
      ext ⟨q, o⟩
      exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨q, o, h, rfl⟩,
        fun h ↦ by obtain ⟨q₁, ⟨o₁, ho₁, hqe⟩⟩ := Set.mem_iUnion.mp h; cases hqe; exact ho₁⟩]
    exact Set.finite_iUnion fun q ↦ (hfin_q q).image _
  refine ⟨hfin_target, ?_, fun q ↦ ?_⟩
  · exact summable_of_ne_finset_zero (s := hfin_target.toFinset) fun p hp ↦
      by_contra fun h0 ↦ hp (hfin_target.mem_toFinset.mpr fun hφ0 ↦
        h0 (by simp [ellTargetLhsTerm, hφ0]))
  · let _ := indefProjGammaConjAction D τ₀ K q.out
    exact summable_of_ne_finset_zero (s := (hfin_q q).toFinset) fun o ho ↦
      by_contra fun h0 ↦ ho ((hfin_q q).mem_toFinset.mpr fun hφ0 ↦
        h0 (by simp [ellTargetLhsTerm, hφ0]))

end Lib.HilbertGalois.ITF
