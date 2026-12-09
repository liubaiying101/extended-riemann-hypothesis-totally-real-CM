module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP17
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma ellTargetPhi0_inv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out)
    (t : QuatPTGroup D K c'.out.out) (p : ℤˣ × (D.QuatAdelic ⧸ K)) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' (t • p) =
      ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' p := by
  intro _
  let γ₀ : D.Carrierˣ := c'.out.out
  let PT := QuatPTGroup D K γ₀
  rcases p with ⟨ε, g⟩
  induction t using QuotientGroup.induction_on with
  | H t =>
    rw [quatPTPair_smul_mk]
    let ε' := detSignD D τ₀ t.1 * ε
    let g' : D.QuatAdelic ⧸ K := QuotientGroup.mk (D.diagEmb t.1 * g.out)
    obtain ⟨hs₁, hq₁⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K (ε, g)
    obtain ⟨hs₂, hq₂⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K (ε', g')
    let d₁ := decompOfQuat D τ₀ hsplit hcurve hg K (ε, g)
    let d₂ := decompOfQuat D τ₀ hsplit hcurve hg K (ε', g')
    let q₁ := d₁.1; let s₁ := d₁.2.1; let u₁ := d₁.2.2
    let q₂ := d₂.1; let s₂ := d₂.2.1; let u₂ := d₂.2.2
    change detSignD D τ₀ s₁ = ε at hs₁
    change D.diagEmb s₁ * q₁.out * u₁.1 = g.out at hq₁
    change detSignD D τ₀ s₂ = ε' at hs₂
    change D.diagEmb s₂ * q₂.out * u₂.1 = g'.out at hq₂
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (D.diagEmb t.1 * g.out)
    have hqt_out : g'.out = D.diagEmb (t.1 * s₁) * q₁.out * (u₁ * k₀).1 := by
      change g'.out = D.diagEmb (t.1 * s₁) * q₁.out * (u₁.1 * k₀.1)
      rw [hk₀, ← hq₁, map_mul]; group
    have hs_eq : detSignD D τ₀ (t.1 * s₁) = detSignD D τ₀ s₂ := by
      rw [map_mul, hs₁, hs₂]
    obtain ⟨hpos, hq_eq, hδ⟩ := decompQuat_unique D τ₀ K hs_eq (hqt_out.symm.trans hq₂.symm)
    have hlhs : ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' (ε', g') =
        ellTargetMkOrb D τ₀ K hc' q₂ s₂ := rfl
    have hrhs : ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' (ε, g) =
        ellTargetMkOrb D τ₀ K hc' q₁ s₁ := rfl
    rw [hlhs, hrhs, ← hq_eq]
    refine Eq.trans (ellTargetMkOrb_eq D τ₀ K hc' q₁ (t.1 * s₁) s₂ hpos hδ).symm ?_
    refine ellTargetMkOrb_eq_of_quot_eq D τ₀ K hc' q₁ (t.1 * s₁) s₁ ?_
    obtain ⟨a, ha⟩ := ((quatProjCentralizer D K γ₀).inv_mem t.2).1
    have haK : D.centerUnitsHom a ∈ D.centerUnitsIn K := ha ▸ (quatProjCentralizer D K γ₀).inv_mem t.2
    have hconj : (t.1 * s₁)⁻¹ * γ₀ * (t.1 * s₁) = (s₁⁻¹ * γ₀ * s₁) * D.centerUnitsHom a := by
      have h1' : t.1⁻¹ * γ₀ * t.1 * γ₀⁻¹ = D.centerUnitsHom a := ha.symm
      have ha_comm1 : D.centerUnitsHom a * γ₀ = γ₀ * D.centerUnitsHom a := by
        apply Units.ext; change algebraMap F D.Carrier a.val * γ₀.val = γ₀.val * algebraMap F D.Carrier a.val
        exact Algebra.commutes a.val γ₀.val
      have ha_comm2 : D.centerUnitsHom a * s₁ = s₁ * D.centerUnitsHom a := by
        apply Units.ext; change algebraMap F D.Carrier a.val * s₁.val = s₁.val * algebraMap F D.Carrier a.val
        exact Algebra.commutes a.val s₁.val
      calc (t.1 * s₁)⁻¹ * γ₀ * (t.1 * s₁)
          = s₁⁻¹ * (t.1⁻¹ * γ₀ * t.1) * s₁ := by group
        _ = s₁⁻¹ * (D.centerUnitsHom a * γ₀) * s₁ := by rw [← h1']; group
        _ = s₁⁻¹ * (γ₀ * D.centerUnitsHom a) * s₁ := by rw [ha_comm1]
        _ = (s₁⁻¹ * γ₀ * s₁) * D.centerUnitsHom a := by rw [mul_assoc, mul_assoc, ha_comm2]; group
    refine QuotientGroup.eq.mpr ?_
    change ((t.1 * s₁)⁻¹ * γ₀ * (t.1 * s₁))⁻¹ * (s₁⁻¹ * γ₀ * s₁) ∈ D.centerUnitsIn K
    rw [hconj, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact (D.centerUnitsIn K).inv_mem haK

noncomputable def ellTargetPhi (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (ℤˣ × (D.QuatAdelic ⧸ K)) →
      EllTargetQuat D τ₀ K c' :=
  Quotient.lift (ellTargetPhi0 D τ₀ hsplit hcurve hg K hc')
    fun _ b ⟨t, ht⟩ ↦ by subst ht; exact ellTargetPhi0_inv D τ₀ hsplit hcurve hg K hc' t _

lemma ellTarget_snd_eq {D : QuatAlg F} {τ₀ : InfinitePlace F} {K : Subgroup D.QuatAdelic}
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    {a b : EllTargetQuat D τ₀ K c'} (hab : a = b) (h : a.1 = b.1) : h ▸ a.2.1 = b.2.1 := by
  subst hab; rfl

lemma ellTarget_cast_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    {q₁ q₂ : IndefDoubleCoset D τ₀ K} (hq : q₁ = q₂) (γ₁ : D.plusGroup τ₀) :
    let mk := fun q : IndefDoubleCoset D τ₀ K ↦
      let _ := indefProjGammaConjAction D τ₀ K q.out
      (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
        (QuotientGroup.mk γ₁) :
        MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (hq ▸ mk q₁) = mk q₂ := by
  subst hq; rfl

lemma ellTargetOrbitEquiv_inj (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    Function.Injective (ellTargetPhi D τ₀ hsplit hcurve hg K hc') := by
  intro _ o₁ o₂ h
  let γ₀ : D.Carrierˣ := c'.out.out
  induction o₁ using Quotient.inductionOn with
  | h p₁ => induction o₂ using Quotient.inductionOn with
    | h p₂ =>
      rcases p₁ with ⟨ε₁, g₁⟩; rcases p₂ with ⟨ε₂, g₂⟩
      obtain ⟨hs₁, hq₁⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K (ε₁, g₁)
      obtain ⟨hs₂, hq₂⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K (ε₂, g₂)
      let d₁ := decompOfQuat D τ₀ hsplit hcurve hg K (ε₁, g₁)
      let d₂ := decompOfQuat D τ₀ hsplit hcurve hg K (ε₂, g₂)
      let q₁ := d₁.1; let s₁ := d₁.2.1; let u₁ := d₁.2.2
      let q₂ := d₂.1; let s₂ := d₂.2.1; let u₂ := d₂.2.2
      change detSignD D τ₀ s₁ = ε₁ at hs₁
      change D.diagEmb s₁ * q₁.out * u₁.1 = g₁.out at hq₁
      change detSignD D τ₀ s₂ = ε₂ at hs₂
      change D.diagEmb s₂ * q₂.out * u₂.1 = g₂.out at hq₂
      have h' : ellTargetMkOrb D τ₀ K hc' q₁ s₁ = ellTargetMkOrb D τ₀ K hc' q₂ s₂ := h
      have hq_eq : q₁ = q₂ := congrArg Sigma.fst h'
      have horb : hq_eq ▸ (ellTargetMkOrb D τ₀ K hc' q₁ s₁).2.1 =
          (ellTargetMkOrb D τ₀ K hc' q₂ s₂).2.1 := ellTarget_snd_eq h' hq_eq
      have hq₁' : D.diagEmb s₁ * q₂.out * u₁.1 = g₁.out := by rw [← hq_eq]; exact hq₁
      let _ := indefProjGammaConjAction D τ₀ K q₂.out
      have horb' : (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q₂.out)
            (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
          (QuotientGroup.mk ⟨s₁⁻¹ * γ₀ * s₁, conj_inv_mem_plusGroup D τ₀ hc' s₁⟩) :
          MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q₂.out)
            (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) =
        Quotient.mk _ (QuotientGroup.mk ⟨s₂⁻¹ * γ₀ * s₂, conj_inv_mem_plusGroup D τ₀ hc' s₂⟩) :=
        (ellTarget_cast_mk D τ₀ K hq_eq ⟨s₁⁻¹ * γ₀ * s₁, conj_inv_mem_plusGroup D τ₀ hc' s₁⟩).symm.trans horb
      obtain ⟨qδ, hqδ⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact horb'.symm)
      induction qδ using QuotientGroup.induction_on with
      | H δ =>
        have hcent : (δ.1.1 * (s₁⁻¹ * γ₀ * s₁) * δ.1.1⁻¹)⁻¹ * (s₂⁻¹ * γ₀ * s₂) ∈
            D.centerUnitsIn K :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hqδ)
        let t₀ : D.Carrierˣ := s₂ * δ.1.1 * s₁⁻¹
        have ht₀ : t₀ ∈ quatProjCentralizer D K γ₀ := by
          have h1' : γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹ ∈ D.centerUnitsIn K := by
            rw [show γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹ =
                s₂ * ((δ.1.1 * (s₁⁻¹ * γ₀ * s₁) * δ.1.1⁻¹)⁻¹ * (s₂⁻¹ * γ₀ * s₂))⁻¹ * s₂⁻¹ by
              dsimp [t₀]; group]
            exact (D.instNormal_centerUnitsIn K).conj_mem _ ((D.centerUnitsIn K).inv_mem hcent) _
          change t₀ * γ₀ * t₀⁻¹ * γ₀⁻¹ ∈ D.centerUnitsIn K
          rw [show t₀ * γ₀ * t₀⁻¹ * γ₀⁻¹ = γ₀ * (γ₀⁻¹ * t₀ * γ₀ * t₀⁻¹) * γ₀⁻¹ by group]
          exact (D.instNormal_centerUnitsIn K).conj_mem _ h1' _
        apply Quotient.sound
        refine ⟨QuotientGroup.mk ⟨t₀⁻¹, (quatProjCentralizer D K γ₀).inv_mem ht₀⟩, ?_⟩
        dsimp only
        rw [quatPTPair_smul_mk]
        refine Prod.ext ?_ ?_
        · have hplus_δ : detSignD D τ₀ δ.1.1 = 1 := detSignD_eq_one_of_mem_plusGroup D τ₀ δ.1.2
          rw [map_inv, show detSignD D τ₀ t₀ = detSignD D τ₀ s₂ * (detSignD D τ₀ s₁)⁻¹ by
            dsimp [t₀]; rw [map_mul, map_mul, map_inv, hplus_δ, mul_one], ← hs₁, ← hs₂]; group
        · rw [← QuotientGroup.out_eq' g₁]
          apply QuotientGroup.eq.mpr; obtain ⟨v, hv, hv_eq⟩ := δ.2
          have hv_eq' : q₂.out * v * q₂.out⁻¹ = D.diagEmb δ.1.1 := hv_eq
          change (D.diagEmb t₀⁻¹ * g₂.out)⁻¹ * g₁.out ∈ K
          rw [← hq₁', ← hq₂, show D.diagEmb t₀⁻¹ = D.diagEmb s₁ * (D.diagEmb δ.1.1)⁻¹ * (D.diagEmb s₂)⁻¹ by
              simp only [t₀, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc],
            ← hv_eq', show (D.diagEmb s₁ * (q₂.out * v * q₂.out⁻¹)⁻¹ * (D.diagEmb s₂)⁻¹ *
              (D.diagEmb s₂ * q₂.out * u₂.1))⁻¹ * (D.diagEmb s₁ * q₂.out * u₁.1) = u₂.1⁻¹ * v * u₁.1 by group]
          exact K.mul_mem (K.mul_mem (K.inv_mem u₂.2) hv) u₁.2

lemma ellTargetOrbitEquiv_surj (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    Function.Surjective (ellTargetPhi D τ₀ hsplit hcurve hg K hc') := by
  intro _ ⟨q, ⟨o, ho⟩⟩
  let γ₀ : D.Carrierˣ := c'.out.out
  let G_K := D.QuatAdelic ⧸ K
  let _ := indefProjGammaConjAction D τ₀ K q.out
  obtain ⟨sh, hsh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (ho.trans c'.out_eq'.symm))
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective sh
  have hs_eq : (QuotientGroup.mk (s⁻¹ * γ₀ * s) : D.Carrierˣ ⧸ D.centerUnitsIn K) =
      QuotientGroup.mk o.out.out.1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, QuotientGroup.out_eq', ← hsh]
    group
  let g : G_K := QuotientGroup.mk (D.diagEmb s * q.out)
  refine ⟨Quotient.mk _ (detSignD D τ₀ s, g), ?_⟩
  obtain ⟨hs₁, hq₁⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K (detSignD D τ₀ s, g)
  let d₁ := decompOfQuat D τ₀ hsplit hcurve hg K (detSignD D τ₀ s, g)
  let q₁ := d₁.1; let s₁ := d₁.2.1
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (D.diagEmb s * q.out)
  obtain ⟨hpos, hq_eq, hδ⟩ := decompQuat_unique D τ₀ K hs₁.symm (hq₁.trans hk₀).symm
  have hlhs : ellTargetPhi D τ₀ hsplit hcurve hg K hc' (Quotient.mk _ (detSignD D τ₀ s, g)) =
      ellTargetMkOrb D τ₀ K hc' d₁.1 d₁.2.1 := rfl
  rw [hlhs, ← hq_eq]
  refine Eq.trans (ellTargetMkOrb_eq D τ₀ K hc' q s s₁ hpos hδ).symm ?_
  have hmem : (s⁻¹ * c'.out.out * s)⁻¹ * o.out.out.1 ∈ D.centerUnitsIn K :=
    QuotientGroup.eq.mp hs_eq
  exact ellTargetMkOrb_eq_target D τ₀ K hc' q s ho
    (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hmem))

noncomputable def ellTargetOrbitEquiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (ℤˣ × (D.QuatAdelic ⧸ K)) ≃
      EllTargetQuat D τ₀ K c' :=
  let _ := quatPTPairAction D τ₀ K c'.out.out
  Equiv.ofBijective (ellTargetPhi D τ₀ hsplit hcurve hg K hc')
    ⟨ellTargetOrbitEquiv_inj D τ₀ hsplit hcurve hg K hc',
      ellTargetOrbitEquiv_surj D τ₀ hsplit hcurve hg K hc'⟩

lemma isIndefElliptic_of_conjClass_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    {δ : D.Carrierˣ}
    (h : ConjClasses.mk (QuotientGroup.mk δ : D.Carrierˣ ⧸ D.centerUnitsIn K) = c') :
    IsIndefElliptic D τ₀ δ ↔ IsIndefElliptic D τ₀ c'.out.out :=
  isIndefElliptic_conj_iff D τ₀ K (by
    have h' : c' = ConjClasses.mk (QuotientGroup.mk c'.out.out : D.Carrierˣ ⧸ D.centerUnitsIn K) := by
      rw [QuotientGroup.out_eq']; exact c'.out_eq'.symm
    exact h.trans h')

omit [IsTotallyReal F] in
lemma quatPT_coset_phi_inv (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (γ₀ : D.Carrierˣ)
    (t : QuatPTGroup D K γ₀) (g : D.QuatAdelic ⧸ K) :
    let _ := quatPTCosetAction D K γ₀
    φ ((t • g).out⁻¹ * D.diagEmb γ₀ * (t • g).out) = φ (g.out⁻¹ * D.diagEmb γ₀ * g.out) := by
  intro _
  let PT := QuatPTGroup D K γ₀
  induction t using QuotientGroup.induction_on with
  | H t =>
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (D.diagEmb t.1 * g.out)
    have hqt : (QuotientGroup.mk t : PT) • g = QuotientGroup.mk (D.diagEmb t.1 * g.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' g]
      rfl
    have hrel : (quatEllDoubleCosetSetoid D K γ₀).r g.out ((QuotientGroup.mk t : PT) • g).out :=
      ⟨t, k₀, by rw [hqt, hk₀]⟩
    exact (quatEllDoubleCoset_inv D K hφ hrel).1.symm

lemma quatPT_signed_factor_inv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hw₀ : 3 ≤ w.k τ₀)
    (K : Subgroup D.QuatAdelic) (hZ : IndefCentralCompat D τ₀ w K)
    {γ₀ : D.Carrierˣ} (hc' : IsIndefElliptic D τ₀ γ₀)
    (t : QuatPTGroup D K γ₀) (ε : ℤˣ) :
    let _ := quatPTSignAction D τ₀ K γ₀
    indefEllFactorSigned D τ₀ hsplit w γ₀ (t • ε) =
      indefEllFactorSigned D τ₀ hsplit w γ₀ ε := by
  intro _
  induction t using QuotientGroup.induction_on with
  | H t =>
    change indefEllFactorSigned D τ₀ hsplit w γ₀ (detSignD D τ₀ t.1 * ε) = _
    rcases Int.units_eq_one_or (detSignD D τ₀ t.1) with h1 | h1
    · rw [h1, one_mul]
    · have hneg := indefEllFactor_neg_centralizer D τ₀ hsplit hcurve w hw hw₀ K hZ hc' t.2 h1
      rw [indefEllFactor_conj D τ₀ hsplit w hc' t, h1] at hneg
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [h1]; simpa [indefEllFactor_eq_signed_one] using hneg
      · rw [h1]; simpa [indefEllFactor_eq_signed_one] using hneg.symm

lemma ellTarget_phi_match (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out)
    (o_X : let _ := quatPTPairAction D τ₀ K c'.out.out
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (ℤˣ × (D.QuatAdelic ⧸ K))) :
    let _ := quatPTPairAction D τ₀ K c'.out.out
    φ ((ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out⁻¹ *
        D.diagEmb (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).2.1.out.out.1 *
        (ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X).1.out) =
      φ (o_X.out.2.out⁻¹ * D.diagEmb c'.out.out * o_X.out.2.out) := by
  intro _
  let γ₀ : D.Carrierˣ := c'.out.out
  have heq : ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X =
      ellTargetPhi0 D τ₀ hsplit hcurve hg K hc' o_X.out := by
    conv_lhs => rw [← Quotient.out_eq o_X]
    rfl
  obtain ⟨_, hq⟩ := decompOfQuat_spec D τ₀ hsplit hcurve hg K o_X.out
  let d := decompOfQuat D τ₀ hsplit hcurve hg K o_X.out
  let q := d.1; let s := d.2.1; let u := d.2.2
  change D.diagEmb s * q.out * u.1 = o_X.out.2.out at hq
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let γ₁ : D.plusGroup τ₀ := ⟨s⁻¹ * γ₀ * s, conj_inv_mem_plusGroup D τ₀ hc' s⟩
  rcases htgt_def : ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc' o_X with ⟨q'', ⟨o', ho'⟩⟩
  have htgt_eq : (⟨q'', ⟨o', ho'⟩⟩ : EllTargetQuat D τ₀ K c') = ellTargetMkOrb D τ₀ K hc' q s :=
    htgt_def.symm.trans heq
  have hq_eq : q'' = q := congrArg Sigma.fst htgt_eq
  subst hq_eq
  have ho_eq : o' = Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) (QuotientGroup.mk γ₁) :=
    ellTarget_snd_eq htgt_eq rfl
  dsimp only
  obtain ⟨δ, a, hout⟩ := indefOrbit_out_rep D τ₀ K q γ₁ o' ho_eq
  rw [hout]; obtain ⟨v, hv, hv_eq⟩ := δ.2
  have hv' : q.out⁻¹ * D.diagEmb δ.1.1 * q.out = v := by
    have h1' : q.out * v * q.out⁻¹ = D.diagEmb δ.1.1 := hv_eq; rw [← h1']; group
  obtain ⟨az, haz⟩ := a.2.1
  have haz' : a.1.1 = D.centerUnitsHom az := haz.symm
  have haK : D.diagEmb a.1.1 ∈ K := a.2.2
  rw [show q.out⁻¹ * D.diagEmb (δ.1 * γ₁ * δ.1⁻¹ * a.1).1 * q.out =
      v * (u.1 * (o_X.out.2.out⁻¹ * D.diagEmb γ₀ * o_X.out.2.out) * u.1⁻¹) * v⁻¹ * D.diagEmb a.1.1 by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, γ₁, map_mul, map_inv, ← hq, ← hv', haz']
    simp only [mul_assoc, ← diagEmb_centerUnitsHom_comm D az]; group]
  rw [hφ.2.1 _ haK, hφ.2.1 v⁻¹ (K.inv_mem hv), hφ.1 v hv, hφ.2.1 u.1⁻¹ (K.inv_mem u.2), hφ.1 u.1 u.2]

lemma ellTarget_factor_congr (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    {a b : EllTargetQuat D τ₀ K c'} (hab : a = b) :
    indefEllFactor D τ₀ hsplit w a.2.1.out.out.1 =
      indefEllFactor D τ₀ hsplit w b.2.1.out.out.1 := by
  subst hab; rfl

end Lib.HilbertGalois.ITF
