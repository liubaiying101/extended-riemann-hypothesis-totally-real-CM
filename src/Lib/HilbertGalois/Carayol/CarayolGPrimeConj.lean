module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeOrbitalTerm
public import Lib.HilbertGalois.Carayol.CarayolOrbital1D
import Lib.HilbertGalois.Carayol.CarayolGPrimeEllStab
import Lib.HilbertGalois.Carayol.CarayolGPrimeNeat
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real

/-!
# Native `G'` Conjugation Action, Elliptic Stabilizer `= 1`, and Elliptic Orbital Integral

1. `gPrimeRatPosMulAction`, `G'ConjOrbit`, `sigmaOrbitToGPrimeRatPos`, `gPrimeRatEquivSigmaOrbit`.
2. `gPrimeOrbitalIntegrand_conj_eq`.
3. `gPrime_rat_elliptic_stabilizer_card_one_gen` and `gPrime_elliptic_orbital_eq`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeConjAction

/-- Wrapper for `gPrimeGammaStab D d K c_rep` acting on `carayolSimilRatPos D d` by conjugation. -/
@[ext]
structure G'ConjAct (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) where
  val : gPrimeGammaStab D d K c_rep

instance gPrimeConjActGroup (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) :
    Group (G'ConjAct D K c_rep) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := by ext1; exact mul_assoc _ _ _
  one_mul a := by ext1; exact one_mul _
  mul_one a := by ext1; exact mul_one _
  inv_mul_cancel a := by ext1; exact inv_mul_cancel _

/-- Homomorphism `G'ConjAct D K c.out →* GammaBar` induced by `gPrimeToGammaBar`. -/
def gPrimeConjToGammaBar {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    G'ConjAct D K c.out →* GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) where
  toFun η := gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

lemma injective_gPrimeConjToGammaBar {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    Function.Injective (gPrimeConjToGammaBar τ₀ 𝒪 hNeat c) :=
  fun _ _ h ↦ G'ConjAct.ext (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c h)

/-- Conjugation `MulAction` of `G'ConjAct D K c_rep` on `carayolSimilRatPos D d`. -/
instance gPrimeRatPosMulAction (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) :
    MulAction (G'ConjAct D K c_rep) (carayolSimilRatPos D d) where
  smul η γ := η.val.1 * γ * η.val.1⁻¹
  one_smul γ := show (1 : gPrimeGammaStab D d K c_rep).1 * γ * (1 : gPrimeGammaStab D d K c_rep).1⁻¹ = γ by simp
  mul_smul η₁ η₂ γ :=
    show (η₁.val * η₂.val).1 * γ * (η₁.val * η₂.val).1⁻¹ =
        η₁.val.1 * (η₂.val.1 * γ * η₂.val.1⁻¹) * η₁.val.1⁻¹ by
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

/-- Set of `gPrimeGammaStab`-conjugacy classes in `carayolSimilRatPos D d`. -/
abbrev G'ConjOrbit (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K : Subgroup (carayolSimilAdelic D d)) (c_rep : carayolSimilAdelic D d) :=
  Quotient (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d))

/-- Map `(o, r) ↦ r.out • o.out` from `Σ o : G'ConjOrbit, G'ConjAct ⧸ stabilizer o.out` to `G'(ℚ)⁺`. -/
def sigmaOrbitToGPrimeRatPos (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d)
    (p : Σ o : G'ConjOrbit D K c_rep,
      G'ConjAct D K c_rep ⧸ MulAction.stabilizer (G'ConjAct D K c_rep) o.out) :
    carayolSimilRatPos D d :=
  ((MulAction.orbitEquivQuotientStabilizer (G'ConjAct D K c_rep) p.1.out).symm p.2).1

lemma sigmaOrbitToGPrimeRatPos_apply (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) (o : G'ConjOrbit D K c_rep)
    (r : G'ConjAct D K c_rep ⧸
      MulAction.stabilizer (G'ConjAct D K c_rep) o.out) :
    sigmaOrbitToGPrimeRatPos D K c_rep ⟨o, r⟩ = r.out • o.out := by
  dsimp only [sigmaOrbitToGPrimeRatPos]
  conv_lhs => rw [← QuotientGroup.out_eq' r]
  rfl

/-- Equivalence `(Σ o : G'ConjOrbit, G'ConjAct ⧸ stabilizer o.out) ≃ carayolSimilRatPos D d`. -/
def gPrimeRatEquivSigmaOrbit (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) :
    (Σ o : G'ConjOrbit D K c_rep,
      G'ConjAct D K c_rep ⧸ MulAction.stabilizer (G'ConjAct D K c_rep) o.out) ≃
      carayolSimilRatPos D d :=
  Equiv.ofBijective (sigmaOrbitToGPrimeRatPos D K c_rep) <| by
    refine ⟨fun ⟨o₁, r₁⟩ ⟨o₂, r₂⟩ h ↦ ?_, fun γ ↦ ?_⟩
    · have hq₁ : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep)
          (carayolSimilRatPos D d)) (sigmaOrbitToGPrimeRatPos D K c_rep ⟨o₁, r₁⟩) = o₁ := by
        rw [sigmaOrbitToGPrimeRatPos_apply]; conv_rhs => rw [← Quotient.out_eq o₁]
        exact Quotient.sound ⟨r₁.out, rfl⟩
      have hq₂ : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep)
          (carayolSimilRatPos D d)) (sigmaOrbitToGPrimeRatPos D K c_rep ⟨o₂, r₂⟩) = o₂ := by
        rw [sigmaOrbitToGPrimeRatPos_apply]; conv_rhs => rw [← Quotient.out_eq o₂]
        exact Quotient.sound ⟨r₂.out, rfl⟩
      have ho : o₁ = o₂ := by rw [← hq₁, h, hq₂]
      subst ho
      exact Sigma.ext rfl (heq_of_eq <|
        (MulAction.orbitEquivQuotientStabilizer (G'ConjAct D K c_rep) o₁.out).symm.injective
          (Subtype.ext h))
    · let o : G'ConjOrbit D K c_rep :=
        Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d)) γ
      have hmem : γ ∈ MulAction.orbit (G'ConjAct D K c_rep) o.out :=
        MulAction.orbitRel_apply.mp (Quotient.eq.mp (Quotient.out_eq o).symm)
      exact ⟨⟨o, (MulAction.orbitEquivQuotientStabilizer (G'ConjAct D K c_rep) o.out)
        ⟨γ, hmem⟩⟩, congrArg Subtype.val ((MulAction.orbitEquivQuotientStabilizer _ _).symm_apply_apply _)⟩

lemma gPrimeOrbitalIntegrand_conj_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c : G'CurveComponents D d K) (η : G'ConjAct D K c.out)
    (γ : carayolSimilRatPos D d) (z : UpperHalfPlane) :
    gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (η • γ) * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ (η • γ) z =
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ γ
          (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
            (gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val)⁻¹ z) := by
  obtain ⟨d_η, hd_η_stab, _, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.val
  have hwt : gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (η • γ) * c.out) =
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) := by
    let k_η : carayolSimilAdelic D d := c.out⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c.out
    have hk_in : k_η ∈ K := η.val.2
    have hconj : c.out⁻¹ * carayolSimilRatPosToAdelic (η • γ) * c.out =
        k_η * (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) * k_η⁻¹ := by
      change c.out⁻¹ * carayolSimilRatPosToAdelic (η.val.1 * γ * η.val.1⁻¹) * c.out = _
      simp only [k_η, map_mul, map_inv]; group
    rw [hconj, hRight k_η⁻¹ (K.inv_mem hk_in), gPrimeHeckeWeight_left_mul D K I a h hk_in]
  rw [hwt]; congr 1
  have hsm : barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
        (gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val)⁻¹ z =
      (D.toGL2Real τ₀ hsplit d_η.1)⁻¹ • z := by
    let d_bar : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) := ⟨d_η, hd_η_stab⟩
    have hinv_mk : (QuotientGroup.mk d_bar :
        GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c))⁻¹ =
        QuotientGroup.mk d_bar⁻¹ := rfl
    rw [hη_bar, hinv_mk, barSmul_mk]; simp [d_bar, map_inv]
  rw [hsm]
  have hz : z = D.toGL2Real τ₀ hsplit d_η.1 • ((D.toGL2Real τ₀ hsplit d_η.1)⁻¹ • z) := by
    simp [smul_smul]
  conv_lhs => rw [hz]
  exact gPrimeOrbitalTerm_conj D τ₀ hsplit hw_ge hw_par χ hχ_cen d_η η.val.1 hη_d γ _

end GPrimeConjAction

section GPrimeEllipticOrbitEval

open Classical in
lemma gPrime_rat_elliptic_stabilizer_card_one_gen {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) {γ₀ : carayolSimilRatPos D d}
    {d₀ : D.plusGroup τ₀} {e₀ : (cmCompositum F d)ˣ}
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic) :
    MulAction.stabilizer (G'ConjAct D K c.out) γ₀ = ⊥ := by
  let q : PlusBar D τ₀ (D.adelicOrderUnits 𝒪) := QuotientGroup.mk d₀
  have hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ (D.adelicOrderUnits 𝒪)) q.out d₀ :=
    QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
  obtain ⟨u, _, hu_eq⟩ := QuotientGroup.leftRel_apply.mp hrel
  have hell_q : (D.toGL2Real τ₀ hsplit q.out.1).IsElliptic := by
    have hM : D.toGL2Real τ₀ hsplit q.out.1 =
        D.toGL2Real τ₀ hsplit d₀.1 * D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹ := by
      rw [← map_inv, ← map_mul]; congr 1
      exact Units.ext (congrArg Units.val (eq_mul_inv_of_mul_eq (eq_mul_of_inv_mul_eq hu_eq).symm))
    have hinv_u : (centralUnit D u)⁻¹ = centralUnit D u⁻¹ :=
      (eq_inv_of_mul_eq_one_right <| Units.ext <| by
        change algebraMap F D.Carrier u.val * algebraMap F D.Carrier u⁻¹.val = 1
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]).symm
    have h1 : (D.toGL2Real τ₀ hsplit (centralUnit D u)⁻¹).val = (realEmb τ₀ u⁻¹ : ℝ) • 1 := by
      rw [hinv_u]
      let φ := Classical.choice hsplit
      change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier u⁻¹.val)) = _
      rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier u⁻¹.val) =
          algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ u⁻¹.val) by ext <;> simp [quatMap], φ.commutes]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    have htr : (D.toGL2Real τ₀ hsplit q.out.1).val.trace =
        (D.toGL2Real τ₀ hsplit d₀.1).val.trace * (realEmb τ₀ u⁻¹ : ℝ) := by
      rw [hM, Units.val_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
    have hdet : (D.toGL2Real τ₀ hsplit q.out.1).val.det =
        (D.toGL2Real τ₀ hsplit d₀.1).val.det * (realEmb τ₀ u⁻¹ : ℝ) ^ 2 := by
      rw [hM, Units.val_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.det_smul, Fintype.card_fin]
      exact mul_comm _ _
    change (D.toGL2Real τ₀ hsplit q.out.1).val.discr < 0
    rw [Matrix.discr_fin_two, htr, hdet]
    have hhell : (D.toGL2Real τ₀ hsplit d₀.1).val.trace ^ 2 -
        4 * (D.toGL2Real τ₀ hsplit d₀.1).val.det < 0 := by
      simpa [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two] using hell
    nlinarith [sq_pos_of_ne_zero ((map_ne_zero (realEmb τ₀)).mpr (inv_ne_zero u.ne_zero))]
  have hcard1 := gPrime_elliptic_stabilizer_card_one τ₀ hindef hsplit 𝒪 hNeat c q hell_q
  rw [eq_bot_iff]; intro η hη
  change η.val.1 * γ₀ * η.val.1⁻¹ = γ₀ at hη
  have hη' : η.val.1 * γ₀ = γ₀ * η.val.1 := mul_inv_eq_iff_eq_mul.mp hη
  obtain ⟨d_η, _, _, hη_d₀, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η.val
  have hcomm : d_η.1 * d₀.1 * d_η.1⁻¹ = d₀.1 := by
    have hmul : d_η.1 * d₀.1 = d₀.1 * d_η.1 := Units.ext (quatMap_diag_inj D d <| by
      have hc := congrArg (fun x : carayolSimilRatPos D d ↦ e₀⁻¹.val • x.1.val) hη'
      change e₀⁻¹.val • (η.val.1.1.val * γ₀.1.val) = e₀⁻¹.val • (γ₀.1.val * η.val.1.1.val) at hc
      rw [hη_d₀, hγ₀, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, Units.inv_mul,
        one_smul, ← map_mul, ← map_mul, one_smul] at hc
      exact hc)
    rw [hmul, mul_inv_cancel_right]
  have hstab : gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val • q = q := by
    rw [hη_bar]; apply QuotientGroup.eq.mpr; refine ⟨1, (centralStab _ _).one_mem, ?_⟩
    change (d_η.1 * d₀.1 * d_η.1⁻¹)⁻¹ * d₀.1 = centralUnit D 1
    rw [hcomm, inv_mul_cancel]; simp [centralUnit]
  have hbar1 : (⟨⟨gPrimeToGammaBar τ₀ 𝒪 hNeat c η.val, ⟨η.val, rfl⟩⟩, hstab⟩ :
      MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q) = 1 :=
    (Nat.card_eq_one_iff_unique.mp hcard1 |>.1).elim _ _
  have hval1 : η.val = 1 := (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c)
    ((congrArg (fun x : MulAction.stabilizer (gPrimeSubgroupH τ₀ 𝒪 hNeat c) q ↦ x.1.1) hbar1).trans
      (map_one _).symm)
  exact G'ConjAct.ext hval1

lemma gPrime_elliptic_orbital_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c : G'CurveComponents D d K) (γ₀ : carayolSimilRatPos D d)
    (d₀ : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ)
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic) :
    let M := D.toGL2Real τ₀ hsplit d₀.1
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ζ := ellipticMultiplier M z₀
    ∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z =
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
        (χ (New.principalIdele e₀) : ℂ)⁻¹ *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
          (1 - ζ⁻¹)) := by
  intro M z₀ ζ
  let G : UpperHalfPlane → ℂ := fun z ↦
    gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
      gPrimeOrbitalTerm D τ₀ hsplit w χ γ₀ z
  have hG_cont : Continuous G :=
    continuous_const.mul (continuous_gPrimeOrbitalTerm D τ₀ hsplit hw_ge hw_par χ hχ_cen γ₀)
  have hG_eq (z : UpperHalfPlane) :
      G z = (gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
          (χ (New.principalIdele e₀) : ℂ)⁻¹ * ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
            LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹))) *
          orbitalIntegrand (w.k τ₀) M z := by
    dsimp only [G]
    rw [gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀ e₀ hγ₀ z]; ring
  have hM_det : 0 < M.det.val := by rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]; exact d₀.2
  have hG_int : Integrable G := by
    rw [show G = fun z ↦ (gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
        (χ (New.principalIdele e₀) : ℂ)⁻¹ * ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹))) *
        orbitalIntegrand (w.k τ₀) M z from funext hG_eq]
    exact (elliptic_orbital_integral_eq hk₀ hM_det hell).1.const_mul _
  have huf := integral_uhp_eq_tsum_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c hG_cont hG_int
  have hbot := gPrime_rat_elliptic_stabilizer_card_one_gen τ₀ hindef hsplit 𝒪 hNeat c hγ₀ hell
  let Γ_c := G'ConjAct D K c.out
  let H_G := MulAction.stabilizer Γ_c γ₀
  have hmk_out (r : Γ_c ⧸ H_G) : (r.out : Γ_c ⧸ H_G) = r := QuotientGroup.out_eq' r
  have hout_mk (x : Γ_c) : (QuotientGroup.mk x : Γ_c ⧸ H_G).out = x := by
    have hmem : (QuotientGroup.mk x : Γ_c ⧸ H_G).out⁻¹ * x ∈ H_G :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x : Γ_c ⧸ H_G))
    have hmem' : (QuotientGroup.mk x : Γ_c ⧸ H_G).out⁻¹ * x ∈ (⊥ : Subgroup Γ_c) := hbot ▸ hmem
    rw [Subgroup.mem_bot] at hmem'
    exact inv_mul_eq_one.mp hmem'
  let eqv : (Γ_c ⧸ H_G) ≃ gPrimeGammaStab D d K c.out :=
    ⟨fun r ↦ (r.out⁻¹).val, fun x ↦ QuotientGroup.mk ⟨x⁻¹⟩,
      fun r ↦ by
        change QuotientGroup.mk ⟨((r.out⁻¹).val)⁻¹⟩ = r
        have h1 : (⟨((r.out⁻¹).val)⁻¹⟩ : Γ_c) = r.out := G'ConjAct.ext (inv_inv r.out.val)
        rw [h1]; exact hmk_out r,
      fun x ↦ by
        change ((QuotientGroup.mk ⟨x⁻¹⟩ : Γ_c ⧸ H_G).out⁻¹).val = x
        rw [hout_mk ⟨x⁻¹⟩]; exact inv_inv x⟩
  have hcongr (r : Γ_c ⧸ H_G) :
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z =
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          G (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
            (gPrimeToGammaBar τ₀ 𝒪 hNeat c (eqv r)) z) := by
    refine setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      fun z _ ↦ ?_
    rw [gPrimeOrbitalIntegrand_conj_eq D τ₀ hsplit 𝒪 hw_ge hw_par χ hχ_cen hNeat I a h hRight c]
    simp only [eqv, Equiv.coe_fn_mk]
    have hinv_val : (r.out⁻¹).val = r.out.val⁻¹ := rfl
    rw [hinv_val, map_inv]
  rw [tsum_congr hcongr,
    eqv.tsum_eq (fun γ ↦ ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
      G (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
        (gPrimeToGammaBar τ₀ 𝒪 hNeat c γ) z)), ← huf.2]
  simp_rw [hG_eq, integral_const_mul]
  rw [(elliptic_orbital_integral_eq hk₀ hM_det hell).2]

end GPrimeEllipticOrbitEval

end Lib.HilbertGalois.Carayol
