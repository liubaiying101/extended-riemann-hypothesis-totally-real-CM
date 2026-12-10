module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP16
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma decompQuat_unique (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    {c₁ c₂ : IndefDoubleCoset D τ₀ K} {s₁ s₂ : D.Carrierˣ} {u₁ u₂ : K}
    (hs : detSignD D τ₀ s₁ = detSignD D τ₀ s₂)
    (hg : D.diagEmb s₁ * c₁.out * u₁.1 = D.diagEmb s₂ * c₂.out * u₂.1) :
    ∃ hpos : s₁⁻¹ * s₂ ∈ D.plusGroup τ₀, c₁ = c₂ ∧
      ⟨s₁⁻¹ * s₂, hpos⟩ ∈ D.indefCosetStab τ₀ K c₁.out := by
  have h1 : detSignD D τ₀ (s₁⁻¹ * s₂) = 1 := by rw [map_mul, map_inv, hs, inv_mul_cancel]
  have hpos : s₁⁻¹ * s₂ ∈ D.plusGroup τ₀ := by
    by_contra hnp
    have hnp' : ¬ (0 < realEmb τ₀ (D.nrd (s₁⁻¹ * s₂).val)) := hnp
    have h0 : detSignD D τ₀ (s₁⁻¹ * s₂) = -1 := by
      change (if 0 < realEmb τ₀ (D.nrd (s₁⁻¹ * s₂).val) then (1 : ℤˣ) else -1) = -1
      simp only [hnp', ↓reduceIte]
    rw [h1] at h0; exact absurd h0 (by decide)
  have heq : c₂.out = D.diagEmb (s₁⁻¹ * s₂)⁻¹ * c₁.out * (u₁.1 * u₂.1⁻¹) := by
    have h2 := congrArg (fun x ↦ (D.diagEmb s₂)⁻¹ * x * u₂.1⁻¹) hg
    simp only [map_mul, map_inv] at h2 ⊢
    rw [show c₂.out = (D.diagEmb s₂)⁻¹ * (D.diagEmb s₂ * c₂.out * u₂.1) * u₂.1⁻¹ by group, ← h2]
    group
  have hc : c₁ = c₂ := by
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound ⟨⟨(s₁⁻¹ * s₂)⁻¹, (D.plusGroup τ₀).inv_mem hpos⟩,
      u₁ * u₂⁻¹, heq⟩
  refine ⟨hpos, hc, ?_⟩
  subst hc
  refine ⟨u₁ * u₂⁻¹, (K.mul_mem u₁.2 (K.inv_mem u₂.2)), ?_⟩
  change c₁.out * (u₁.1 * u₂.1⁻¹) * c₁.out⁻¹ = D.diagEmb (s₁⁻¹ * s₂)
  have h3 := congrArg (fun x ↦ D.diagEmb (s₁⁻¹ * s₂) * x * c₁.out⁻¹) heq
  simpa [map_inv, mul_assoc] using h3.symm

omit [NumberField F] in
lemma detSignD_eq_one_of_mem_plusGroup (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {s : D.Carrierˣ} (hs : s ∈ D.plusGroup τ₀) : detSignD D τ₀ s = 1 := by
  have hs' : 0 < realEmb τ₀ (D.nrd s.val) := hs
  change (if 0 < realEmb τ₀ (D.nrd s.val) then (1 : ℤˣ) else -1) = 1
  simp only [hs', ↓reduceIte]

omit [NumberField F] in
lemma conj_inv_mem_plusGroup (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {γ₀ : D.Carrierˣ} (hγ₀ : IsIndefElliptic D τ₀ γ₀) (s : D.Carrierˣ) :
    s⁻¹ * γ₀ * s ∈ D.plusGroup τ₀ := by
  change 0 < realEmb τ₀ (D.nrd (s⁻¹ * γ₀ * s).val)
  rw [show s⁻¹ * γ₀ * s = s⁻¹ * γ₀ * (s⁻¹)⁻¹ by group, nrd_conj_eq]
  have h1 : (realEmb τ₀ (D.trd γ₀.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd γ₀.val) := hγ₀
  linarith [h1, sq_nonneg (realEmb τ₀ (D.trd γ₀.val))]

lemma isIndefElliptic_conj (D : QuatAlg F) (τ₀ : InfinitePlace F) (s γ : D.Carrierˣ) :
    IsIndefElliptic D τ₀ (s * γ * s⁻¹) ↔ IsIndefElliptic D τ₀ γ := by
  simp only [IsIndefElliptic, trd_conj_eq, nrd_conj_eq]

abbrev EllTargetQuat (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) : Type _ :=
  Σ q : IndefDoubleCoset D τ₀ K,
    let _ := indefProjGammaConjAction D τ₀ K q.out
    {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) //
      ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c'}

lemma indefOrbit_out_rep (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (q : IndefDoubleCoset D τ₀ K) (γ₁ : D.plusGroup τ₀)
    (o : let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (ho : let _ := indefProjGammaConjAction D τ₀ K q.out
      o = Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) (QuotientGroup.mk γ₁)) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    ∃ (δ : D.indefCosetStab τ₀ K q.out) (a : D.indefCenterUnitsIn τ₀ K),
      o.out.out = δ.1 * γ₁ * δ.1⁻¹ * a.1 := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  subst ho
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact
    (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
      (QuotientGroup.mk γ₁))))
  induction g using QuotientGroup.induction_on with
  | H δ =>
    have hg' : (QuotientGroup.mk (δ.1 * γ₁ * δ.1⁻¹) : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) =
        QuotientGroup.mk (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
            (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
          (QuotientGroup.mk γ₁)).out.out := by
      rw [QuotientGroup.out_eq']; exact hg
    have ha := QuotientGroup.eq.mp hg'
    refine ⟨δ, ⟨_, ha⟩, ?_⟩
    change _ = (δ.1 * γ₁ * δ.1⁻¹) * ((δ.1 * γ₁ * δ.1⁻¹)⁻¹ * _)
    group

lemma indefProjGamma_stabilizer_mem_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {γ₀ : D.Carrierˣ} (q : IndefDoubleCoset D τ₀ K)
    (s : D.Carrierˣ) (γ₁ : D.plusGroup τ₀) (hγ₁ : γ₁.1 = s⁻¹ * γ₀ * s)
    (δ : D.indefCosetStab τ₀ K q.out) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out) ∈
      MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ↔
    s * δ.1.1 * s⁻¹ ∈ quatProjCentralizer D K γ₀ := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  dsimp only
  rw [MulAction.mem_stabilizer_iff]
  change (QuotientGroup.mk (δ.1 * γ₁ * δ.1⁻¹) : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) =
    QuotientGroup.mk γ₁ ↔ _
  rw [QuotientGroup.eq]
  change (δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ * γ₁.1 ∈ D.centerUnitsIn K ↔
    (s * δ.1.1 * s⁻¹) * γ₀ * (s * δ.1.1 * s⁻¹)⁻¹ * γ₀⁻¹ ∈ D.centerUnitsIn K
  have heq : (s * δ.1.1 * s⁻¹) * γ₀ * (s * δ.1.1 * s⁻¹)⁻¹ * γ₀⁻¹ =
      (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹) * ((δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ * γ₁.1)⁻¹ *
        (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ := by
    rw [hγ₁]; group
  rw [heq]
  constructor
  · intro h
    exact (D.instNormal_centerUnitsIn K).conj_mem _ ((D.centerUnitsIn K).inv_mem h) _
  · intro h
    have h' := (D.instNormal_centerUnitsIn K).conj_mem _ ((D.centerUnitsIn K).inv_mem h)
      (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹
    have heq2 : (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ *
        ((s * δ.1.1 * γ₁.1 * δ.1.1⁻¹) * ((δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ * γ₁.1)⁻¹ *
          (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹)⁻¹ *
        (s * δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹⁻¹ =
        (δ.1.1 * γ₁.1 * δ.1.1⁻¹)⁻¹ * γ₁.1 := by group
    rwa [heq2] at h'

lemma quatPT_pair_stabilizer_mem_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {γ₀ : D.Carrierˣ} {q : IndefDoubleCoset D τ₀ K}
    {s : D.Carrierˣ} {u : K} {ε : ℤˣ} {g : D.QuatAdelic ⧸ K}
    (hg : D.diagEmb s * q.out * u.1 = g.out) (t : quatProjCentralizer D K γ₀) :
    let _ := quatPTPairAction D τ₀ K γ₀
    (QuotientGroup.mk t : QuatPTGroup D K γ₀) ∈ MulAction.stabilizer (QuatPTGroup D K γ₀) (ε, g) ↔
      ∃ hpos : s⁻¹ * t.1 * s ∈ D.plusGroup τ₀, ⟨s⁻¹ * t.1 * s, hpos⟩ ∈ D.indefCosetStab τ₀ K q.out := by
  let _ := quatPTPairAction D τ₀ K γ₀
  let _ := quatPTSignAction D τ₀ K γ₀
  let _ := quatPTCosetAction D K γ₀
  dsimp only
  rw [MulAction.mem_stabilizer_iff]
  have hsm : (QuotientGroup.mk t : QuatPTGroup D K γ₀) • (ε, g) =
      (detSignD D τ₀ t.1 * ε, (QuotientGroup.mk t : QuatPTGroup D K γ₀) • g) := rfl
  rw [hsm, Prod.mk.injEq]
  constructor
  · rintro ⟨hε, hg'⟩
    have hdt : detSignD D τ₀ t.1 = 1 := mul_right_cancel (b := ε) (hε.trans (one_mul ε).symm)
    have hpos : s⁻¹ * t.1 * s ∈ D.plusGroup τ₀ := by
      by_contra hnp
      have hnp' : ¬ (0 < realEmb τ₀ (D.nrd (s⁻¹ * t.1 * s).val)) := hnp
      have h0 : detSignD D τ₀ (s⁻¹ * t.1 * s) = -1 := by
        change (if 0 < realEmb τ₀ (D.nrd (s⁻¹ * t.1 * s).val) then (1 : ℤˣ) else -1) = -1
        simp only [hnp', ↓reduceIte]
      have h2 : detSignD D τ₀ (s⁻¹ * t.1 * s) = 1 := by
        rw [map_mul, map_mul, map_inv, hdt, mul_one, inv_mul_cancel]
      rw [h2] at h0; exact absurd h0 (by decide)
    have hg'' : (D.diagEmb t.1 * g.out)⁻¹ * g.out ∈ K := by
      have h1 : (QuotientGroup.mk t : QuatPTGroup D K γ₀) • g = g := hg'
      rw [← QuotientGroup.out_eq' g] at h1
      exact QuotientGroup.eq.mp h1
    refine ⟨hpos, q.out⁻¹ * D.diagEmb (s⁻¹ * t.1 * s) * q.out, ?_, by
      simp [MulAut.conj_apply, mul_assoc]⟩
    rw [show q.out⁻¹ * D.diagEmb (s⁻¹ * t.1 * s) * q.out =
        u.1 * ((D.diagEmb t.1 * g.out)⁻¹ * g.out)⁻¹ * u.1⁻¹ by
      rw [← hg]; simp only [map_mul, map_inv]; group]
    exact K.mul_mem (K.mul_mem u.2 (K.inv_mem hg'')) (K.inv_mem u.2)
  · rintro ⟨hpos, ⟨v, hv, hv_eq⟩⟩
    have hdt : detSignD D τ₀ t.1 = 1 := by
      have h1 : detSignD D τ₀ (s⁻¹ * t.1 * s) = 1 := detSignD_eq_one_of_mem_plusGroup D τ₀ hpos
      rw [map_mul, map_mul, map_inv, mul_comm _ (detSignD D τ₀ t.1),
        mul_assoc (detSignD D τ₀ t.1), inv_mul_cancel, mul_one] at h1
      exact h1
    refine ⟨by rw [hdt, one_mul], ?_⟩
    have hv1 : q.out * v * q.out⁻¹ = D.diagEmb (s⁻¹ * t.1 * s) := hv_eq
    have ht_eq : D.diagEmb t.1 = D.diagEmb s * q.out * v * q.out⁻¹ * (D.diagEmb s)⁻¹ := by
      rw [show D.diagEmb t.1 = D.diagEmb s * D.diagEmb (s⁻¹ * t.1 * s) * (D.diagEmb s)⁻¹ by
        simp only [map_mul, map_inv]; group, ← hv1]; group
    conv_rhs => rw [← QuotientGroup.out_eq' g]
    conv_lhs => rw [← QuotientGroup.out_eq' g]
    change QuotientGroup.mk (D.diagEmb t.1 * g.out) = QuotientGroup.mk g.out
    exact QuotientGroup.eq.mpr (by
      rw [show (D.diagEmb t.1 * g.out)⁻¹ * g.out = u.1⁻¹ * v⁻¹ * u.1 by rw [← hg, ht_eq]; group]
      exact K.mul_mem (K.mul_mem (K.inv_mem u.2) (K.inv_mem hv)) u.2)

lemma stabilizer_quatPT_pair_card (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {γ₀ : D.Carrierˣ} (hγ₀ : IsIndefElliptic D τ₀ γ₀)
    {q : IndefDoubleCoset D τ₀ K} {s : D.Carrierˣ} {u : K} {ε : ℤˣ} {g : D.QuatAdelic ⧸ K}
    (_hs : detSignD D τ₀ s = ε) (hg : D.diagEmb s * q.out * u.1 = g.out) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    let _ := quatPTPairAction D τ₀ K γ₀
    Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk ⟨s⁻¹ * γ₀ * s, conj_inv_mem_plusGroup D τ₀ hγ₀ s⟩ :
          D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) =
      Nat.card (MulAction.stabilizer (QuatPTGroup D K γ₀) (ε, g)) := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let _ := quatPTPairAction D τ₀ K γ₀
  let γ₁ : D.plusGroup τ₀ := ⟨s⁻¹ * γ₀ * s, conj_inv_mem_plusGroup D τ₀ hγ₀ s⟩
  have hmem_iff (δ : D.indefCosetStab τ₀ K q.out) :=
    indefProjGamma_stabilizer_mem_iff D τ₀ K q s γ₁ rfl δ
  have hstab_PT (t : quatProjCentralizer D K γ₀) :=
    quatPT_pair_stabilizer_mem_iff D τ₀ K (ε := ε) hg t
  let f : MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
        (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) →
      MulAction.stabilizer (QuatPTGroup D K γ₀) (ε, g) := fun x ↦
    ⟨QuotientGroup.mk ⟨s * x.1.out.1.1 * s⁻¹, (hmem_iff _).mp (by
        rw [QuotientGroup.out_eq']; exact x.2)⟩,
      (hstab_PT _).mpr ⟨by
          have hmem_p : s⁻¹ * (s * x.1.out.1.1 * s⁻¹) * s ∈ D.plusGroup τ₀ := by
            rw [show s⁻¹ * (s * x.1.out.1.1 * s⁻¹) * s = x.1.out.1.1 by group]
            exact x.1.out.1.2
          exact hmem_p,
        by
          have heq : (⟨s⁻¹ * (s * x.1.out.1.1 * s⁻¹) * s, by
              rw [show s⁻¹ * (s * x.1.out.1.1 * s⁻¹) * s = x.1.out.1.1 by group]
              exact x.1.out.1.2⟩ : D.plusGroup τ₀) = x.1.out.1 := Subtype.ext (by group)
          rw [heq]; exact x.1.out.2⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun x y h ↦ ?_, fun ⟨t_q, ht_q⟩ ↦ ?_⟩)
  · have h' : (QuotientGroup.mk ⟨s * x.1.out.1.1 * s⁻¹, (hmem_iff _).mp (by
        rw [QuotientGroup.out_eq']; exact x.2)⟩ : QuatPTGroup D K γ₀) =
        QuotientGroup.mk ⟨s * y.1.out.1.1 * s⁻¹, (hmem_iff _).mp (by
          rw [QuotientGroup.out_eq']; exact y.2)⟩ := congrArg Subtype.val h
    have hmem0 : (⟨s * x.1.out.1.1 * s⁻¹, (hmem_iff _).mp (by
          rw [QuotientGroup.out_eq']; exact x.2)⟩ : quatProjCentralizer D K γ₀)⁻¹ *
        ⟨s * y.1.out.1.1 * s⁻¹, (hmem_iff _).mp (by
          rw [QuotientGroup.out_eq']; exact y.2)⟩ ∈
        (D.centerUnitsIn K).subgroupOf (quatProjCentralizer D K γ₀) :=
      QuotientGroup.eq.mp h'
    have hmem1 : (s * x.1.out.1.1 * s⁻¹)⁻¹ * (s * y.1.out.1.1 * s⁻¹) ∈ D.centerUnitsIn K :=
      Subgroup.mem_subgroupOf.mp hmem0
    have hmem2 : x.1.out.1.1⁻¹ * y.1.out.1.1 ∈ D.centerUnitsIn K := by
      rw [show x.1.out.1.1⁻¹ * y.1.out.1.1 =
          s⁻¹ * ((s * x.1.out.1.1 * s⁻¹)⁻¹ * (s * y.1.out.1.1 * s⁻¹)) * (s⁻¹)⁻¹ by group]
      exact (D.instNormal_centerUnitsIn K).conj_mem _ hmem1 s⁻¹
    exact Subtype.ext (by
      rw [← QuotientGroup.out_eq' x.1, ← QuotientGroup.out_eq' y.1]
      exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hmem2))
  · induction t_q using QuotientGroup.induction_on with
    | H t =>
      obtain ⟨hpos, hδ⟩ := (hstab_PT t).mp ht_q
      let δ : D.indefCosetStab τ₀ K q.out := ⟨⟨s⁻¹ * t.1 * s, hpos⟩, hδ⟩
      have hx : (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out) ∈
          MulAction.stabilizer (indefProjGamma' D τ₀ K q.out)
            (QuotientGroup.mk γ₁ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :=
        (hmem_iff δ).mpr (by simp [δ, mul_assoc])
      refine ⟨⟨QuotientGroup.mk δ, hx⟩, Subtype.ext (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_))⟩
      have hmem1 : (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out).out.1.1⁻¹ * (s⁻¹ * t.1 * s) ∈
          D.centerUnitsIn K :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq'
          (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out)))
      change (s * (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out).out.1.1 * s⁻¹)⁻¹ * t.1 ∈
        D.centerUnitsIn K
      rw [show (s * (QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out).out.1.1 * s⁻¹)⁻¹ * t.1 =
          s * ((QuotientGroup.mk δ : indefProjGamma' D τ₀ K q.out).out.1.1⁻¹ * (s⁻¹ * t.1 * s)) * s⁻¹ by group]
      exact (D.instNormal_centerUnitsIn K).conj_mem _ hmem1 s

noncomputable def ellTargetMkOrb (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    (hc' : IsIndefElliptic D τ₀ c'.out.out) (q : IndefDoubleCoset D τ₀ K) (s : D.Carrierˣ) :
    EllTargetQuat D τ₀ K c' :=
  let γ₀ : D.Carrierˣ := c'.out.out
  let _ := indefProjGammaConjAction D τ₀ K q.out
  let γ₁ : D.plusGroup τ₀ := ⟨s⁻¹ * γ₀ * s, conj_inv_mem_plusGroup D τ₀ hc' s⟩
  let o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :=
    Quotient.mk _ (QuotientGroup.mk γ₁)
  ⟨q, ⟨o, by
    obtain ⟨δ, a, ho_eq⟩ := indefOrbit_out_rep D τ₀ K q γ₁ o rfl
    have hmk : (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) =
        QuotientGroup.mk (δ.1.1 * s⁻¹) * QuotientGroup.mk γ₀ * (QuotientGroup.mk (δ.1.1 * s⁻¹))⁻¹ := by
      rw [ho_eq]
      have ha1 : (QuotientGroup.mk a.1.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr a.2
      change (QuotientGroup.mk (δ.1.1 * (s⁻¹ * γ₀ * s) * δ.1.1⁻¹ * a.1.1) : D.Carrierˣ ⧸ D.centerUnitsIn K) = _
      rw [QuotientGroup.mk_mul, ha1, mul_one,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; group
    rw [hmk]
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨_, rfl⟩).symm).trans
      (by rw [QuotientGroup.out_eq']; exact c'.out_eq')⟩⟩

lemma ellTargetMkOrb_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    (hc' : IsIndefElliptic D τ₀ c'.out.out) (q : IndefDoubleCoset D τ₀ K) (s₁ s₂ : D.Carrierˣ)
    (hpos : s₁⁻¹ * s₂ ∈ D.plusGroup τ₀) (hδ : ⟨s₁⁻¹ * s₂, hpos⟩ ∈ D.indefCosetStab τ₀ K q.out) :
    ellTargetMkOrb D τ₀ K hc' q s₁ = ellTargetMkOrb D τ₀ K hc' q s₂ := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  dsimp only [ellTargetMkOrb]; congr 1; apply Subtype.ext; apply Quotient.sound
  refine ⟨QuotientGroup.mk ⟨⟨s₁⁻¹ * s₂, hpos⟩, hδ⟩, ?_⟩
  change (QuotientGroup.mk ⟨(s₁⁻¹ * s₂) * (s₂⁻¹ * c'.out.out * s₂) * (s₁⁻¹ * s₂)⁻¹, _⟩ :
      D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) = QuotientGroup.mk ⟨s₁⁻¹ * c'.out.out * s₁, _⟩
  congr 1; apply Subtype.ext; group

lemma ellTargetMkOrb_eq_of_quot_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    (hc' : IsIndefElliptic D τ₀ c'.out.out) (q : IndefDoubleCoset D τ₀ K) (s₁ s₂ : D.Carrierˣ)
    (hquot : (QuotientGroup.mk ⟨s₁⁻¹ * c'.out.out * s₁, conj_inv_mem_plusGroup D τ₀ hc' s₁⟩ :
        D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) =
      QuotientGroup.mk ⟨s₂⁻¹ * c'.out.out * s₂, conj_inv_mem_plusGroup D τ₀ hc' s₂⟩) :
    ellTargetMkOrb D τ₀ K hc' q s₁ = ellTargetMkOrb D τ₀ K hc' q s₂ := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  exact congrArg (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
    (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))) hquot

lemma ellTargetMkOrb_eq_target (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)}
    (hc' : IsIndefElliptic D τ₀ c'.out.out) (q : IndefDoubleCoset D τ₀ K) (s : D.Carrierˣ)
    {o : let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)}
    (ho : let _ := indefProjGammaConjAction D τ₀ K q.out
      ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c')
    (hquot : let _ := indefProjGammaConjAction D τ₀ K q.out
      (QuotientGroup.mk ⟨s⁻¹ * c'.out.out * s, conj_inv_mem_plusGroup D τ₀ hc' s⟩ :
        D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) = QuotientGroup.mk o.out.out) :
    ellTargetMkOrb D τ₀ K hc' q s = ⟨q, ⟨o, ho⟩⟩ := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K))
    (QuotientGroup.mk ⟨s⁻¹ * c'.out.out * s, conj_inv_mem_plusGroup D τ₀ hc' s⟩) = o
  rw [hquot, QuotientGroup.out_eq', Quotient.out_eq]

abbrev ellTargetPhi0 (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out)
    (p : ℤˣ × (D.QuatAdelic ⧸ K)) : EllTargetQuat D τ₀ K c' :=
  ellTargetMkOrb D τ₀ K hc'
    (decompOfQuat D τ₀ hsplit hcurve hg K p).1 (decompOfQuat D τ₀ hsplit hcurve hg K p).2.1

omit [IsTotallyReal F] in
lemma quatPTCoset_smul_mk (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (γ₀ : D.Carrierˣ) (t : quatProjCentralizer D K γ₀)
    (g : D.QuatAdelic ⧸ K) :
    let _ := quatPTCosetAction D K γ₀
    (QuotientGroup.mk t : QuatPTGroup D K γ₀) • g = QuotientGroup.mk (D.diagEmb t.1 * g.out) := by
  intro _
  conv_lhs => rw [← QuotientGroup.out_eq' g]
  rfl

lemma quatPTPair_smul_mk (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (γ₀ : D.Carrierˣ) (t : quatProjCentralizer D K γ₀)
    (ε : ℤˣ) (g : D.QuatAdelic ⧸ K) :
    let _ := quatPTPairAction D τ₀ K γ₀
    (QuotientGroup.mk t : QuatPTGroup D K γ₀) • (ε, g) =
      (detSignD D τ₀ t.1 * ε, QuotientGroup.mk (D.diagEmb t.1 * g.out)) := by
  intro _
  let _ := quatPTSignAction D τ₀ K γ₀
  let _ := quatPTCosetAction D K γ₀
  exact Prod.ext rfl (quatPTCoset_smul_mk D K γ₀ t g)

end Lib.HilbertGalois.ITF
