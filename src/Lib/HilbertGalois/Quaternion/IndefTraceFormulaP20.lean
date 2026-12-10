module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP17
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP07
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP11
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP13
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP19
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma quatPT_coset_summable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)} (hc' : IsIndefElliptic D τ₀ c'.out.out)
    (hfin_target : Set.Finite {p : EllTargetQuat D τ₀ K c' |
      φ (p.1.out⁻¹ * D.diagEmb p.2.1.out.out.1 * p.1.out) ≠ 0}) :
    let _ := quatPTCosetAction D K c'.out.out
    Summable fun o_G : MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K) ↦
      (Nat.card (MulAction.stabilizer (QuatPTGroup D K c'.out.out) o_G.out) : ℂ)⁻¹ *
        φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) := by
  classical
  intro _
  let _ := quatPTPairAction D τ₀ K c'.out.out
  let e_orb := ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc'
  let π := quatPTProj D τ₀ K c'.out.out
  have hinj : Function.Injective (fun o_G :
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K) ↦
      e_orb (Quotient.mk _ ((1 : ℤˣ), o_G.out))) := fun o₁ o₂ h ↦ by
    have h' := congrArg π (e_orb.injective h)
    have h1 : π (Quotient.mk _ ((1 : ℤˣ), o₁.out)) = o₁ := Quotient.out_eq o₁
    have h2 : π (Quotient.mk _ ((1 : ℤˣ), o₂.out)) = o₂ := Quotient.out_eq o₂
    exact h1.symm.trans (h'.trans h2)
  have hfin_G : Set.Finite {o_G :
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K) |
      (Nat.card (MulAction.stabilizer (QuatPTGroup D K c'.out.out) o_G.out) : ℂ)⁻¹ *
        φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) ≠ 0} := by
    refine (hfin_target.preimage hinj.injOn).subset fun o_G ho ↦ ?_
    have hneq : φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) ≠ 0 :=
      fun h0 ↦ ho (by simp [h0])
    let x : MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (ℤˣ × (D.QuatAdelic ⧸ K)) :=
      Quotient.mk _ ((1 : ℤˣ), o_G.out)
    have horb : x.out ∈ MulAction.orbit (QuatPTGroup D K c'.out.out) ((1 : ℤˣ), o_G.out) :=
      Quotient.exact (Quotient.out_eq x)
    obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp horb
    have hB' : φ (x.out.2.out⁻¹ * D.diagEmb c'.out.out * x.out.2.out) =
        φ (o_G.out.out⁻¹ * D.diagEmb c'.out.out * o_G.out.out) := by
      have hsm : x.out.2 = t • o_G.out := by rw [← ht]; rfl
      rw [hsm]; exact quatPT_coset_phi_inv D K hφ c'.out.out t o_G.out
    change φ ((e_orb x).1.out⁻¹ * D.diagEmb (e_orb x).2.1.out.out.1 * (e_orb x).1.out) ≠ 0
    rw [ellTarget_phi_match D τ₀ hsplit hcurve hg K hφ hc' x, hB']; exact hneq
  exact summable_of_ne_finset_zero (s := hfin_G.toFinset) fun o_G ho ↦
    by_contra fun h0 ↦ ho (hfin_G.mem_toFinset.mpr h0)

noncomputable def ellTargetRhsTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (φ : D.QuatAdelic → ℂ) (γ₀ : D.Carrierˣ)
    (o_X : let _ := quatPTPairAction D τ₀ K γ₀
      MulAction.orbitRel.Quotient (QuatPTGroup D K γ₀) (ℤˣ × (D.QuatAdelic ⧸ K))) : ℂ :=
  let _ := quatPTPairAction D τ₀ K γ₀
  (Nat.card (MulAction.stabilizer (QuatPTGroup D K γ₀) o_X.out) : ℂ)⁻¹ *
    φ (o_X.out.2.out⁻¹ * D.diagEmb γ₀ * o_X.out.2.out) *
    indefEllFactorSigned D τ₀ hsplit w γ₀ o_X.out.1

lemma sum_elliptic_orbits_eq_indefOrbitalTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (c' : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K))
    (hc' : IsIndefElliptic D τ₀ c'.out.out) :
    (∑' q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      ∑' o : {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) //
        ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c'},
        (Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out) o.1.out) : ℂ)⁻¹ *
          φ (q.out⁻¹ * D.diagEmb o.1.out.out.1 * q.out) *
          indefEllFactor D τ₀ hsplit w o.1.out.out.1) =
      indefOrbitalTerm D τ₀ w K φ c' := by
  classical
  let _ := quatPTCosetAction D K c'.out.out
  let _ := quatPTPairAction D τ₀ K c'.out.out
  let e_orb := ellTargetOrbitEquiv D τ₀ hsplit hcurve hg K hc'
  let lhsTerm := ellTargetLhsTerm D τ₀ hsplit w K φ (c' := c')
  let rhsTerm := ellTargetRhsTerm D τ₀ hsplit w K φ c'.out.out
  have hmatch := ellTarget_match D τ₀ hsplit hcurve hg w hw₀ K hZ hφ hc'
  obtain ⟨hfin_target, hsum_target, hsum_lhs⟩ :=
    ellTarget_summable D τ₀ hsplit hcurve hg w K hopen hcpt hφ hc'
  have hsum_rhs : Summable rhsTerm := (e_orb.summable_iff.mpr hsum_target).congr fun o_X ↦ hmatch o_X
  let π := quatPTProj D τ₀ K c'.out.out
  have h_lhs_eq : (∑' q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      ∑' o, lhsTerm ⟨q, o⟩) = ∑' o_X, rhsTerm o_X := by
    rw [← hsum_target.tsum_sigma' hsum_lhs, ← e_orb.tsum_eq lhsTerm]
    exact tsum_congr fun o_X ↦ hmatch o_X
  have hsum_G := quatPT_coset_summable D τ₀ hsplit hcurve hg K hφ hc' hfin_target
  have h_fib_sum := fiber_sum_quatPT_eq D τ₀ hsplit hcurve hg w hw hw₀ K hopen hcpt hZ hφ hc'
  change (∑' q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      ∑' o, lhsTerm ⟨q, o⟩) = indefOrbitalTerm D τ₀ w K φ c'
  rw [h_lhs_eq, ← (Equiv.sigmaFiberEquiv π).tsum_eq rhsTerm]
  have h_fib_reidx : (∑' p : (Σ o_G :
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K),
      {o_X // π o_X = o_G}), rhsTerm p.2.1) =
      ∑' o_G : MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K),
        ∑' f : {o_X // π o_X = o_G}, rhsTerm f.1 :=
    Summable.tsum_sigma' (f := fun p : (Σ o_G, {o_X // π o_X = o_G}) ↦ rhsTerm p.2.1)
      (fun o_G ↦ hsum_rhs.subtype _) ((Equiv.sigmaFiberEquiv π).summable_iff.mpr hsum_rhs)
  change (∑' p : (Σ o_G :
      MulAction.orbitRel.Quotient (QuatPTGroup D K c'.out.out) (D.QuatAdelic ⧸ K),
      {o_X // π o_X = o_G}), rhsTerm p.2.1) = _
  rw [h_fib_reidx]
  dsimp only [rhsTerm, ellTargetRhsTerm, π]
  rw [tsum_congr h_fib_sum, hsum_G.tsum_mul_right,
    mul_comm _ (∑ ε : ℤˣ, indefEllFactorSigned D τ₀ hsplit w c'.out.out ε),
    indefEllFactorSigned_sum D τ₀ hsplit w c'.out.out, indefOrbitalTerm]
  simp only [hc', ↓reduceIte]
  congr 1
  let e_G := quatPTCosetDoubleCosetEquiv D K c'.out.out
  rw [← e_G.tsum_eq (fun q_dc : Quotient (quatEllDoubleCosetSetoid D K c'.out.out) ↦
    (quatEllStabCard D K c'.out.out q_dc.out : ℂ)⁻¹ *
      φ (q_dc.out⁻¹ * D.diagEmb c'.out.out * q_dc.out))]
  refine tsum_congr fun o_G ↦ ?_
  have hrel : (quatEllDoubleCosetSetoid D K c'.out.out).r o_G.out.out (e_G o_G).out := by
    have heq : e_G o_G = Quotient.mk _ o_G.out.out := by
      conv_lhs => rw [← Quotient.out_eq o_G]
      rfl
    exact Quotient.exact (heq.symm.trans (Quotient.out_eq (e_G o_G)).symm)
  obtain ⟨hφ_eq, hcard_eq⟩ := quatEllDoubleCoset_inv D K hφ hrel
  rw [← stabilizer_quatPT_coset_card D K o_G.out] at hcard_eq
  rw [← hcard_eq, hφ_eq]

/-! === SPLIT MODULE BOUNDARY: `IndefTraceFormula.lean` (main theorem) === -/

noncomputable def indefTraceOrbitTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (φ : D.QuatAdelic → ℂ) (q : IndefDoubleCoset D τ₀ K)
    (o : let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) : ℂ :=
  let _ := indefProjGammaConjAction D τ₀ K q.out
  if IsIndefElliptic D τ₀ o.out.out.1 then
    (Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out) o.out) : ℂ)⁻¹ *
      φ (q.out⁻¹ * D.diagEmb o.out.out.1 * q.out) *
      indefEllFactor D τ₀ hsplit w o.out.out.1
  else 0

lemma indefTraceOrbit_integral_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (hnc : ∀ γ ∈ D.centerUnits, ∀ g : D.QuatAdelic, φ (g⁻¹ * D.diagEmb γ * g) = 0)
    (q : IndefDoubleCoset D τ₀ K) (μ : Measure UpperHalfPlane)
    (hunf : ∀ G : UpperHalfPlane → ℂ, Integrable G (volume : Measure UpperHalfPlane) →
      ∫ z : UpperHalfPlane,
        (∑' δ : D.indefCosetStab τ₀ K q.out ⧸
            (D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q.out),
          G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂μ =
        ∫ z : UpperHalfPlane, G z ∂(volume : Measure UpperHalfPlane)) :
    ∫ z : UpperHalfPlane,
      (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) ∂μ =
    let _ := indefProjGammaConjAction D τ₀ K q.out
    ∑' o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K),
      indefTraceOrbitTerm D τ₀ hsplit w K φ q o := by
  let _ := indefProjGammaConjAction D τ₀ K q.out
  have _ : IsFiniteMeasure μ :=
    isFiniteMeasure_of_unfold D τ₀ hsplit hcurve hg K hopen hcpt q μ hunf
  rw [integral_indefBergmanDiagTerm_eq_tsum_orbits D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K
    hopen hcpt hZ hφ q μ (indefProjGammaConjAction D τ₀ K q.out)]
  refine tsum_congr fun o ↦ ?_
  let γ₀ := o.out.out
  have hlhs : ∫ z : UpperHalfPlane,
      (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
          Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ = o},
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ =
      ∫ z : UpperHalfPlane,
      (∑' γ : {γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K //
          Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _) γ =
            Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
              (QuotientGroup.mk γ₀)},
        indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.1.out z) ∂μ := by
    congr 1; ext z
    rw [show (Quotient.mk (MulAction.orbitRel (indefProjGamma' D τ₀ K q.out) _)
        (QuotientGroup.mk γ₀)) = o by
      rw [QuotientGroup.out_eq', Quotient.out_eq]]
  rcases indef_trichotomy D τ₀ hcurve hg γ₀ with hcent | hell | hhyp
  · have hnot : ¬ IsIndefElliptic D τ₀ γ₀.1 := fun he ↦ not_center_of_isIndefElliptic' D τ₀ he hcent
    simp only [indefTraceOrbitTerm, γ₀, hnot, ↓reduceIte]
    have hc0 := orbit_integral_eq_zero_of_central D τ₀ hsplit w K hnc q μ γ₀ hcent
    dsimp only at hc0
    rw [hlhs, hc0]
  · have hell_orb := orbit_integral_eq_elliptic D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt
      hZ hφ q μ hunf γ₀ hell (indefProjGammaConjAction D τ₀ K q.out) rfl
    dsimp only at hell_orb
    rw [hlhs, hell_orb]
    simp only [indefTraceOrbitTerm, γ₀, hell, ↓reduceIte, QuotientGroup.out_eq', indefEllFactor]; ring
  · have hnc₀ : γ₀.1 ∉ D.centerUnits := fun ⟨u, hu⟩ ↦ by
      have htr : D.trd γ₀.1.val = 2 * (u : F) := by rw [← hu]; simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]
      have hnrd : D.nrd γ₀.1.val = (u : F) ^ 2 := by rw [← hu]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
      have h0 : (realEmb τ₀ (D.trd γ₀.1.val)) ^ 2 = 4 * realEmb τ₀ (D.nrd γ₀.1.val) := by
        rw [htr, hnrd]; simp [map_mul, map_pow, map_ofNat]; ring
      linarith only [hhyp, h0]
    have hnh : ¬ IsIndefElliptic D τ₀ γ₀.1 := fun he ↦ lt_asymm hhyp he
    simp only [indefTraceOrbitTerm, γ₀, hnh, ↓reduceIte]
    have hhyp0 := orbit_integral_eq_zero_of_hyperbolic D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K
      hopen hcpt hZ hφ q μ hunf γ₀ hnc₀ hnh
      (indefProjGammaConjAction D τ₀ K q.out) rfl
    dsimp only at hhyp0
    rw [hlhs, hhyp0]

lemma indefTraceOrbit_summable_q (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K) :
    let _ := indefProjGammaConjAction D τ₀ K q.out
    Summable (indefTraceOrbitTerm D τ₀ hsplit w K φ q) := by
  classical
  let _ := indefProjGammaConjAction D τ₀ K q.out
  refine summable_of_ne_finset_zero
    (s := (finite_indef_elliptic_orbits_support D τ₀ hsplit hcurve hg K hopen hcpt hφ q).toFinset)
    fun o ho ↦ by_contra fun h0 ↦ ho ((Set.Finite.mem_toFinset _).mpr ⟨?_, ?_⟩)
  · by_contra hne; exact h0 (by simp [indefTraceOrbitTerm, hne])
  · by_contra hφ0; exact h0 (by simp [indefTraceOrbitTerm, hφ0])

lemma indefTraceOrbit_summable_pair (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    Summable (fun p : Σ q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ↦
      indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2) := by
  classical
  have : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  have hfin_pair : Set.Finite {p : Σ q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) |
      indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2 ≠ 0} := by
    have hsub : {p : Σ q : IndefDoubleCoset D τ₀ K,
        let _ := indefProjGammaConjAction D τ₀ K q.out
        MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) |
        indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2 ≠ 0} ⊆
        ⋃ q : IndefDoubleCoset D τ₀ K, Sigma.mk q ''
          let _ := indefProjGammaConjAction D τ₀ K q.out
          {o | IsIndefElliptic D τ₀ o.out.out.1 ∧ φ (q.out⁻¹ * D.diagEmb o.out.out.1 * q.out) ≠ 0} := by
      rintro ⟨q, o⟩ ho
      let _ := indefProjGammaConjAction D τ₀ K q.out
      refine Set.mem_iUnion.mpr ⟨q, o, ⟨?_, ?_⟩, rfl⟩
      · by_contra hne; exact ho (by simp [indefTraceOrbitTerm, hne])
      · by_contra hφ0; exact ho (by simp [indefTraceOrbitTerm, hφ0])
    exact (Set.finite_iUnion fun q ↦
      (finite_indef_elliptic_orbits_support D τ₀ hsplit hcurve hg K hopen hcpt hφ q).image _).subset hsub
  exact summable_of_ne_finset_zero (s := hfin_pair.toFinset) fun p hp ↦
    by_contra fun h0 ↦ hp (hfin_pair.mem_toFinset.mpr h0)

noncomputable def indefTraceProj (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic)
    (p : Σ q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
        (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K)) :
    ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) :=
  let _ := indefProjGammaConjAction D τ₀ K p.1.out
  ConjClasses.mk (QuotientGroup.mk p.2.out.out.1)

lemma trace_indefConvOp_fiber_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (hsum_q : ∀ q : IndefDoubleCoset D τ₀ K,
      let _ := indefProjGammaConjAction D τ₀ K q.out
      Summable (indefTraceOrbitTerm D τ₀ hsplit w K φ q))
    (hsum_pair : Summable (fun p : Σ q : IndefDoubleCoset D τ₀ K,
        let _ := indefProjGammaConjAction D τ₀ K q.out
        MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
          (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ↦
      indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2))
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) :
    (∑' f : {p // indefTraceProj D τ₀ K p = c},
      indefTraceOrbitTerm D τ₀ hsplit w K φ f.1.1 f.1.2) =
      indefOrbitalTerm D τ₀ w K φ c := by
  by_cases hc : IsIndefElliptic D τ₀ c.out.out
  · let e_fib : {p // indefTraceProj D τ₀ K p = c} ≃ EllTargetQuat D τ₀ K c :=
      { toFun := fun ⟨⟨q, o⟩, ho⟩ ↦ ⟨q, ⟨o, ho⟩⟩
        invFun := fun ⟨q, ⟨o, ho⟩⟩ ↦ ⟨⟨q, o⟩, ho⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hsum_target_c : Summable fun p : EllTargetQuat D τ₀ K c ↦
        indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2.1 :=
      (e_fib.summable_iff.mp (hsum_pair.subtype _))
    have hsum_q_c (q : IndefDoubleCoset D τ₀ K) :
        let _ := indefProjGammaConjAction D τ₀ K q.out
        Summable fun o : {o // ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c} ↦
          indefTraceOrbitTerm D τ₀ hsplit w K φ q o.1 := by
      let _ := indefProjGammaConjAction D τ₀ K q.out
      exact (hsum_q q).subtype _
    have h_efib : (∑' f : {p // indefTraceProj D τ₀ K p = c},
          indefTraceOrbitTerm D τ₀ hsplit w K φ f.1.1 f.1.2) =
        ∑' p : EllTargetQuat D τ₀ K c,
          indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2.1 := by
      rw [← e_fib.tsum_eq (fun p : EllTargetQuat D τ₀ K c ↦
        indefTraceOrbitTerm D τ₀ hsplit w K φ p.1 p.2.1)]
      refine tsum_congr fun ⟨⟨q, o⟩, ho⟩ ↦ rfl
    rw [h_efib, hsum_target_c.tsum_sigma' hsum_q_c]
    have heq_sum : (∑' q : IndefDoubleCoset D τ₀ K,
        let _ := indefProjGammaConjAction D τ₀ K q.out
        ∑' o : {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
            (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) //
          ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c},
          indefTraceOrbitTerm D τ₀ hsplit w K φ q o.1) =
        ∑' q : IndefDoubleCoset D τ₀ K,
        let _ := indefProjGammaConjAction D τ₀ K q.out
        ∑' o : {o : MulAction.orbitRel.Quotient (indefProjGamma' D τ₀ K q.out)
            (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) //
          ConjClasses.mk (QuotientGroup.mk o.out.out.1 : D.Carrierˣ ⧸ D.centerUnitsIn K) = c},
          (Nat.card (MulAction.stabilizer (indefProjGamma' D τ₀ K q.out) o.1.out) : ℂ)⁻¹ *
            φ (q.out⁻¹ * D.diagEmb o.1.out.out.1 * q.out) *
            indefEllFactor D τ₀ hsplit w o.1.out.out.1 := by
      refine tsum_congr fun q ↦ tsum_congr fun o ↦ ?_
      let _ := indefProjGammaConjAction D τ₀ K q.out
      have ho_ell : IsIndefElliptic D τ₀ o.1.out.out.1 :=
        (isIndefElliptic_of_conjClass_eq D τ₀ K o.2).mpr hc
      simp [indefTraceOrbitTerm, ho_ell]
    rw [heq_sum]
    exact sum_elliptic_orbits_eq_indefOrbitalTerm D τ₀ hsplit hcurve hg w hw hw₀ K hopen hcpt hZ hφ c hc
  · simp only [indefOrbitalTerm, hc, ↓reduceIte]
    have hzero (p : {p // indefTraceProj D τ₀ K p = c}) :
        indefTraceOrbitTerm D τ₀ hsplit w K φ p.1.1 p.1.2 = 0 := by
      rcases p with ⟨⟨q, o⟩, ho⟩
      let _ := indefProjGammaConjAction D τ₀ K q.out
      have ho_nell : ¬ IsIndefElliptic D τ₀ o.out.out.1 := fun he ↦
        hc ((isIndefElliptic_of_conjClass_eq D τ₀ K ho).mp he)
      simp [indefTraceOrbitTerm, ho_nell]
    simp_rw [hzero]
    exact tsum_zero

end Lib.HilbertGalois.ITF
