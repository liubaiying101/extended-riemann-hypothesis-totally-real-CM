module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticTrace
public import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportAux
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

/-!
# Native `G'` Orbit Inversion and Conjugacy Invariance

1. `gPrimeConjOrbitInv`, `gPrimeConjOrbitInv_involutive`, and `gPrimeConjOrbitInv_out_inv_mk`:
   exact inversion involution on `G'ConjOrbit D K c_rep`.
2. `isElliptic_of_conj_gPrime` and `gPrime_elliptic_term_conj`: invariance of `IsEllipticGPrimeConjOrbit`
   and `gPrimeEllipticOrbitTerm` under changing the orbit representative `γ₀ ∈ o`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrbitInvAndConj

/-- Inverse map `o ↦ ⟦o.out⁻¹⟧` on `G'ConjOrbit D K c_rep`. -/
def gPrimeConjOrbitInv (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) : G'ConjOrbit D K c_rep → G'ConjOrbit D K c_rep :=
  Quotient.lift (fun γ ↦ Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d)) γ⁻¹)
    fun γ₁ γ₂ h ↦ Quotient.sound <| by
      obtain ⟨η, hη⟩ := MulAction.orbitRel_apply.mp h
      refine MulAction.orbitRel_apply.mpr ⟨η, ?_⟩
      change η.val.1 * γ₂⁻¹ * η.val.1⁻¹ = γ₁⁻¹
      rw [← hη]; change _ = (η.val.1 * γ₂ * η.val.1⁻¹)⁻¹; group

lemma gPrimeConjOrbitInv_involutive (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) : Function.Involutive (gPrimeConjOrbitInv D K c_rep) :=
  fun o ↦ Quotient.inductionOn o fun γ ↦ by
    change gPrimeConjOrbitInv D K c_rep (Quotient.mk _ γ⁻¹) = Quotient.mk _ γ
    change Quotient.mk _ (γ⁻¹)⁻¹ = Quotient.mk _ γ
    rw [inv_inv]

lemma gPrimeConjOrbitInv_out_inv_mk (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) (o : G'ConjOrbit D K c_rep) :
    Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d))
      (gPrimeConjOrbitInv D K c_rep o).out⁻¹ = o := by
  change gPrimeConjOrbitInv D K c_rep
    (Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d))
      (gPrimeConjOrbitInv D K c_rep o).out) = o
  rw [Quotient.out_eq, gPrimeConjOrbitInv_involutive]

lemma isElliptic_of_conj_gPrime (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c : G'CurveComponents D d K) (o : G'ConjOrbit D K c.out)
    {γ₀ : carayolSimilRatPos D d}
    (hmk : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)) γ₀ = o)
    {d₀ : D.plusGroup τ₀} {e₀ : (cmCompositum F d)ˣ}
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic) :
    IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o := by
  let E := cmCompositum F d
  obtain ⟨η, hη⟩ := MulAction.orbitRel_apply.mp (Quotient.eq.mp ((Quotient.out_eq o).trans hmk.symm))
  obtain ⟨d_η, e_η, hd_η, hη_eq⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) η.val.1.2
  let d₁ : D.plusGroup τ₀ := ⟨d_η * d₀.1 * d_η⁻¹, by
    change 0 < realEmb τ₀ (D.nrd (d_η * d₀.1 * d_η⁻¹).val)
    rw [← (toGL2Real_trace_and_det D τ₀ hsplit (d_η * d₀.1 * d_η⁻¹)).2]
    simp only [map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel, one_mul, (toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2]
    exact d₀.2⟩
  let c_e (a : E) : carayolAlg D E := ⟨a, 0, 0, 0⟩
  have hsm (a : E) (x : carayolAlg D E) : a • x = c_e a * x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [c_e, Algebra.smul_def]
  have hcomm (a : E) (q : D.Carrier) :
      c_e a * quatMap (algebraMap F E) q = quatMap (algebraMap F E) q * c_e a := by
    ext <;> simp [c_e, quatMap, mul_comm]
  have hc_one : c_e e_η.val * c_e e_η⁻¹.val = 1 := by ext <;> simp [c_e]
  have ho_eq : o.out.1.val = e₀.val • quatMap (algebraMap F E) d₁.1.val := by
    rw [← hη]
    change η.val.1.1.val * γ₀.1.val * η.val.1.1⁻¹.val = _
    have hη_inv : η.val.1.1⁻¹.val = e_η⁻¹.val • quatMap (algebraMap F E) d_η⁻¹.val := by
      have hm : (e_η.val • quatMap (algebraMap F E) d_η.val) *
          (e_η⁻¹.val • quatMap (algebraMap F E) d_η⁻¹.val) = 1 := by
        calc (e_η.val • quatMap (algebraMap F E) d_η.val) *
              (e_η⁻¹.val • quatMap (algebraMap F E) d_η⁻¹.val)
            = c_e e_η.val * (quatMap (algebraMap F E) d_η.val * c_e e_η⁻¹.val) *
                quatMap (algebraMap F E) d_η⁻¹.val := by simp only [hsm, mul_assoc]
          _ = c_e e_η.val * (c_e e_η⁻¹.val * quatMap (algebraMap F E) d_η.val) *
                quatMap (algebraMap F E) d_η⁻¹.val := by rw [← hcomm e_η⁻¹.val d_η.val]
          _ = (c_e e_η.val * c_e e_η⁻¹.val) *
                (quatMap (algebraMap F E) d_η.val * quatMap (algebraMap F E) d_η⁻¹.val) := by
                simp only [mul_assoc]
          _ = 1 := by rw [hc_one, one_mul, ← map_mul, Units.mul_inv, map_one]
      rw [← hη_eq] at hm
      calc η.val.1.1⁻¹.val = η.val.1.1⁻¹.val * (η.val.1.1.val * _) := by rw [hm, mul_one]
        _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [hη_eq, hγ₀, hη_inv, hsm, hsm, hsm, hsm]
    simp only [d₁, Units.val_mul, map_mul]
    calc (c_e e_η.val * quatMap (algebraMap F E) d_η.val) *
          (c_e e₀.val * quatMap (algebraMap F E) d₀.1.val) *
          (c_e e_η⁻¹.val * quatMap (algebraMap F E) d_η⁻¹.val)
        = c_e e_η.val * (quatMap (algebraMap F E) d_η.val * c_e e₀.val) *
            quatMap (algebraMap F E) d₀.1.val * c_e e_η⁻¹.val *
            quatMap (algebraMap F E) d_η⁻¹.val := by simp only [mul_assoc]
      _ = c_e e_η.val * (c_e e₀.val * quatMap (algebraMap F E) d_η.val) *
            quatMap (algebraMap F E) d₀.1.val * c_e e_η⁻¹.val *
            quatMap (algebraMap F E) d_η⁻¹.val := by rw [← hcomm e₀.val d_η.val]
      _ = c_e e₀.val * c_e e_η.val *
            (quatMap (algebraMap F E) (d_η.val * d₀.1.val) * c_e e_η⁻¹.val) *
            quatMap (algebraMap F E) d_η⁻¹.val := by
            have hec : c_e e_η.val * c_e e₀.val = c_e e₀.val * c_e e_η.val := by
              ext <;> simp [c_e, mul_comm]
            rw [map_mul, ← mul_assoc (c_e e_η.val) (c_e e₀.val), hec]; simp only [mul_assoc]
      _ = c_e e₀.val * (c_e e_η.val * c_e e_η⁻¹.val) *
            (quatMap (algebraMap F E) (d_η.val * d₀.1.val) * quatMap (algebraMap F E) d_η⁻¹.val) := by
            rw [← hcomm e_η⁻¹.val (d_η.val * d₀.1.val)]; simp only [mul_assoc]
      _ = _ := by rw [hc_one, mul_one]; simp only [map_mul, mul_assoc]
  have h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
  obtain ⟨u, _, hdiscr⟩ := gPrime_discr_sign_indep τ₀ hsplit
    (d₂ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩) (e₂ := h90.choose_spec.choose)
    ho_eq h90.choose_spec.choose_spec.2
  have hd1_discr : (D.toGL2Real τ₀ hsplit d₁.1).val.discr = (D.toGL2Real τ₀ hsplit d₀.1).val.discr := by
    let A := D.toGL2Real τ₀ hsplit d_η; let B := D.toGL2Real τ₀ hsplit d₀.1
    have hd1_gl : D.toGL2Real τ₀ hsplit d₁.1 = A * B * A⁻¹ := by
      simp only [d₁, map_mul, map_inv, A, B]
    have htr : (A * B * A⁻¹).val.trace = B.val.trace := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
    have hdet : (A * B * A⁻¹).val.det = B.val.det := by
      have hdg : (A * B * A⁻¹).det = B.det := by
        rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
      exact congrArg Units.val hdg
    rw [hd1_gl, Matrix.discr_fin_two, Matrix.discr_fin_two, htr, hdet]
  change (D.toGL2Real τ₀ hsplit h90.choose).val.discr < 0
  rw [hdiscr, hd1_discr]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero _).mpr u.ne_zero)) hell

open Classical in
private def conjOrbitStabEquiv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (c : G'CurveComponents D d K) (o : G'ConjOrbit D K c.out) {γ₀ : carayolSimilRatPos D d}
    {η : G'ConjAct D K c.out} (hη : η • o.out = γ₀) :
    (G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀) ≃
      (G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out) where
  toFun q := QuotientGroup.mk (q.out * η)
  invFun p := QuotientGroup.mk (p.out * η⁻¹)
  left_inv q := by
    let r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out :=
      QuotientGroup.mk (q.out * η)
    have hst : r.out⁻¹ * (q.out * η) ∈ MulAction.stabilizer (G'ConjAct D K c.out) o.out := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [MulAction.mem_stabilizer_iff] at hst
    have hst' := congrArg (r.out • ·) hst
    rw [← mul_smul, mul_inv_cancel_left] at hst'
    change QuotientGroup.mk (r.out * η⁻¹) = q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    calc q.out • γ₀ = q.out • (η • o.out) := congrArg (q.out • ·) hη.symm
      _ = (q.out * η) • o.out := (mul_smul _ _ _).symm
      _ = r.out • o.out := hst'
      _ = r.out • ((η⁻¹ * η) • o.out) := by rw [inv_mul_cancel, one_smul]
      _ = (r.out * η⁻¹) • (η • o.out) := by simp only [mul_smul]
      _ = (r.out * η⁻¹) • γ₀ := congrArg ((r.out * η⁻¹) • ·) hη
  right_inv p := by
    let r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀ :=
      QuotientGroup.mk (p.out * η⁻¹)
    have hst : r.out⁻¹ * (p.out * η⁻¹) ∈ MulAction.stabilizer (G'ConjAct D K c.out) γ₀ := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [MulAction.mem_stabilizer_iff] at hst
    have hst' := congrArg (r.out • ·) hst
    rw [← mul_smul, mul_inv_cancel_left] at hst'
    change QuotientGroup.mk (r.out * η) = p
    conv_rhs => rw [← QuotientGroup.out_eq' p]
    rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    calc p.out • o.out = p.out • ((η⁻¹ * η) • o.out) := by rw [inv_mul_cancel, one_smul]
      _ = (p.out * η⁻¹) • (η • o.out) := by simp only [mul_smul]
      _ = (p.out * η⁻¹) • γ₀ := congrArg ((p.out * η⁻¹) • ·) hη
      _ = r.out • γ₀ := hst'
      _ = r.out • (η • o.out) := congrArg (r.out • ·) hη.symm
      _ = (r.out * η) • o.out := (mul_smul _ _ _).symm

lemma gPrime_elliptic_term_conj (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
    (c : G'CurveComponents D d K) (o : G'ConjOrbit D K c.out)
    {γ₀ : carayolSimilRatPos D d}
    (hmk : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c.out) (carayolSimilRatPos D d)) γ₀ = o)
    (d₀ : D.plusGroup τ₀) (e₀ : (cmCompositum F d)ˣ)
    (hγ₀ : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hell : (D.toGL2Real τ₀ hsplit d₀.1).IsElliptic)
    (hEll : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o) :
    let M := D.toGL2Real τ₀ hsplit d₀.1
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ζ := ellipticMultiplier M z₀
    gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) *
        (χ (New.principalIdele e₀) : ℂ)⁻¹ *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹)) *
        (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
          (1 - ζ⁻¹)) =
      gPrimeEllipticOrbitTerm D τ₀ hsplit w c_w χ K I a h c o hEll := by
  obtain ⟨η, hη_raw⟩ := MulAction.orbitRel_apply.mp (Quotient.eq.mp (hmk.trans (Quotient.out_eq o).symm))
  have hη : η • o.out = γ₀ := hη_raw
  let e_orb := conjOrbitStabEquiv c o hη
  have he_smul (q : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀) :
      (e_orb q).out • o.out = q.out • γ₀ := by
    have hst : (q.out * η)⁻¹ * (e_orb q).out ∈ MulAction.stabilizer (G'ConjAct D K c.out) o.out := by
      rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' (e_orb q)).symm
    rw [MulAction.mem_stabilizer_iff] at hst
    have h1 := congrArg ((q.out * η) • ·) hst
    rwa [← mul_smul, mul_inv_cancel_left, mul_smul q.out η o.out, hη] at h1
  let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
  let d_o : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e_o := h90.choose_spec.choose
  have h1 := (gPrime_elliptic_orbital_eq D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
    I a h hRight c γ₀ d₀ e₀ hγ₀ hell).symm
  have h2 := gPrime_elliptic_orbital_eq D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
    I a h hRight c o.out d_o e_o h90.choose_spec.choose_spec.2 hEll
  have hcon : (∑' q : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (q.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (q.out • γ₀) z) =
      ∑' q : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          gPrimeHeckeWeight D K I a h
              (c.out⁻¹ * carayolSimilRatPosToAdelic ((e_orb q).out • o.out) * c.out) *
            gPrimeOrbitalTerm D τ₀ hsplit w χ ((e_orb q).out • o.out) z :=
    tsum_congr fun q ↦ by rw [← he_smul q]
  have hts := Equiv.tsum_eq e_orb fun r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) o.out ↦
    ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
      gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • o.out) * c.out) *
        gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • o.out) z
  exact h1.trans (hcon.trans (hts.trans h2))

lemma carayolSimilScaleVal_ratPos_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (γ : carayolSimilRatPos D d) :
    carayolSimilScaleVal (carayolSimilRatPosToAdelic γ⁻¹) =
      (carayolSimilScaleVal (carayolSimilRatPosToAdelic γ))⁻¹ := by
  rw [map_inv, carayolSimilScaleVal_inv]

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gPrime_orbit_tau0_eq {M : GL (Fin 2) ℝ} (hM_pos : 0 < M.det.val) (hell : M.IsElliptic)
    {k₀ k : ℕ} (hk₀ : 3 ≤ k₀) (dp₀ : ℤ) {c_w : ℤ} (isDual : Bool)
    (hc_w : c_w = if isDual then 4 - (k : ℤ) else (k : ℤ)) (hpar : 2 * dp₀ + (k₀ : ℤ) = (k : ℤ)) :
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ξ := UpperHalfPlane.denom M z₀
    let η := starRingEnd ℂ ξ
    (if isDual then η ^ (k₀ - 1) / (η - ξ) else ξ⁻¹ ^ (k₀ - 1) / (ξ⁻¹ - η⁻¹)) *
        (Real.sqrt M.det.val : ℂ) ^ (if isDual then 2 * dp₀ else -(2 * dp₀)) =
      -((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
        ((Real.sqrt M.det.val : ℂ) ^ k₀ * ξ ^ (-(k₀ : ℤ)) / (1 - (ellipticMultiplier M z₀)⁻¹))) := by
  intro z₀ ξ η
  obtain ⟨_, hM_det', hdiff, _⟩ := carayol_elliptic_trace_det_of_fixedPt hM_pos hell
  have hM_det : ξ * η = (M.det.val : ℂ) := by
    rw [hM_det', Matrix.det_fin_two, show (M.det.val : ℂ) = ↑M.val.det from rfl, Matrix.det_fin_two]
    simp
  have hξ_ne : ξ ≠ 0 := UpperHalfPlane.denom_ne_zero M z₀
  have hη_ne : η ≠ 0 := star_ne_zero.mpr hξ_ne
  have hsqrt_ne : (Real.sqrt M.det.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hM_pos)
  have hsq : (Real.sqrt M.det.val : ℂ) ^ 2 = (M.det.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hM_pos.le]
  have hζ : (ellipticMultiplier M z₀)⁻¹ = η / ξ := by simp [ellipticMultiplier, z₀, ξ, η]
  have hk1 : (k₀ : ℤ) = (k₀ - 1 : ℕ) + 1 := by omega
  rw [hζ]
  cases isDual <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have hpow : (Real.sqrt M.det.val : ℂ) ^ (-(2 * dp₀)) * (Real.sqrt M.det.val : ℂ) ^ 2 =
        (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) * (Real.sqrt M.det.val : ℂ) ^ k₀ := by
      rw [← zpow_natCast _ 2, ← zpow_natCast _ k₀, ← zpow_add₀ hsqrt_ne, ← zpow_add₀ hsqrt_ne]
      congr 1; simp [hc_w]; linarith
    have hfrac : ξ⁻¹ ^ (k₀ - 1) / (ξ⁻¹ - η⁻¹) =
        -(Real.sqrt M.det.val : ℂ) ^ 2 * (ξ ^ (-(k₀ : ℤ)) / (1 - η / ξ)) := by
      rw [hsq, ← hM_det, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg, hk1, neg_add,
        zpow_add₀ hξ_ne, _root_.zpow_neg_one, _root_.zpow_neg, _root_.zpow_natCast]
      field_simp [hξ_ne, hη_ne, pow_ne_zero _ hξ_ne, sub_ne_zero.mpr hdiff, sub_ne_zero.mpr hdiff.symm]
      rw [show ξ - η = -(η - ξ) by ring, div_neg, neg_neg]
    rw [hfrac]; linear_combination -(ξ ^ (-(k₀ : ℤ)) / (1 - η / ξ)) * hpow
  · have hpow : (Real.sqrt M.det.val : ℂ) ^ (2 * dp₀) *
        ((Real.sqrt M.det.val : ℂ) ^ 2) ^ (k₀ - 1) =
        (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) * (Real.sqrt M.det.val : ℂ) ^ k₀ := by
      rw [← zpow_natCast _ 2, ← zpow_natCast _ (k₀ - 1), ← _root_.zpow_mul,
        ← zpow_natCast _ k₀, ← zpow_add₀ hsqrt_ne, ← zpow_add₀ hsqrt_ne]
      congr 1; simp [hc_w]; omega
    have hfrac : η ^ (k₀ - 1) / (η - ξ) =
        -(((Real.sqrt M.det.val : ℂ) ^ 2) ^ (k₀ - 1)) * (ξ ^ (-(k₀ : ℤ)) / (1 - η / ξ)) := by
      rw [hsq, ← hM_det, mul_pow, hk1, neg_add, zpow_add₀ hξ_ne, _root_.zpow_neg_one,
        _root_.zpow_neg, _root_.zpow_natCast]
      field_simp [hξ_ne, hη_ne, pow_ne_zero _ hξ_ne, sub_ne_zero.mpr hdiff, sub_ne_zero.mpr hdiff.symm]
      rw [show ξ - η = -(η - ξ) by ring, div_neg, neg_neg]
    rw [hfrac]; linear_combination -(ξ ^ (-(k₀ : ℤ)) / (1 - η / ξ)) * hpow

lemma gPrime_ratPos_inv_hilbert90 {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {γ : carayolSimilRatPos D d} {d₀ : D.Carrierˣ} {e₀ : (cmCompositum F d)ˣ}
    (hγ : γ.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val) :
    (γ⁻¹ : carayolSimilRatPos D d).1.val =
      e₀⁻¹.val • quatMap (algebraMap F (cmCompositum F d)) d₀⁻¹.val := by
  let E := cmCompositum F d
  let c_e (a : E) : carayolAlg D E := ⟨a, 0, 0, 0⟩
  have hsm (a : E) (x : carayolAlg D E) : a • x = c_e a * x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [c_e, Algebra.smul_def]
  have hcomm (a : E) (q : D.Carrier) :
      c_e a * quatMap (algebraMap F E) q = quatMap (algebraMap F E) q * c_e a := by
    ext <;> simp [c_e, quatMap, mul_comm]
  have hc_one : c_e e₀.val * c_e e₀⁻¹.val = 1 := by ext <;> simp [c_e]
  have hm : (e₀.val • quatMap (algebraMap F E) d₀.val) *
      (e₀⁻¹.val • quatMap (algebraMap F E) d₀⁻¹.val) = 1 := by
    rw [hsm, hsm, mul_assoc, ← mul_assoc (quatMap (algebraMap F E) d₀.val),
      ← hcomm e₀⁻¹.val d₀.val]; simp only [mul_assoc]
    rw [← mul_assoc (c_e e₀.val), hc_one, one_mul, ← map_mul, Units.mul_inv, map_one]
  rw [← hγ] at hm
  change γ.1⁻¹.val = _
  calc γ.1⁻¹.val = γ.1⁻¹.val * (γ.1.val * _) := by rw [hm, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma gPrimeHeckeWeight_conj_orbit {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c_rep : carayolSimilAdelic D d) {γ₁ γ₂ : carayolSimilRatPos D d}
    (hmk : Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d)) γ₁ =
      Quotient.mk (MulAction.orbitRel (G'ConjAct D K c_rep) (carayolSimilRatPos D d)) γ₂) :
    gPrimeHeckeWeight D K I a h (c_rep⁻¹ * carayolSimilRatPosToAdelic γ₁ * c_rep) =
      gPrimeHeckeWeight D K I a h (c_rep⁻¹ * carayolSimilRatPosToAdelic γ₂ * c_rep) := by
  obtain ⟨η, hη⟩ := MulAction.orbitRel_apply.mp (Quotient.eq.mp hmk)
  let k : carayolSimilAdelic D d := c_rep⁻¹ * carayolSimilRatPosToAdelic η.val.1 * c_rep
  have hk : k ∈ K := η.val.2
  have heq : c_rep⁻¹ * carayolSimilRatPosToAdelic γ₁ * c_rep =
      k * (c_rep⁻¹ * carayolSimilRatPosToAdelic γ₂ * c_rep) * k⁻¹ := by
    have hη' : η • γ₂ = γ₁ := hη
    rw [← hη', show (η • γ₂) = η.val.1 * γ₂ * η.val.1⁻¹ from rfl, map_mul, map_mul, map_inv]
    dsimp only [k]; group
  rw [heq, hRight _ (K.inv_mem hk)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc k, K.mul_mem_cancel_left hk]

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gPrime_orbit_denom_scale {M : GL (Fin 2) ℝ} (hM_pos : 0 < M.det.val) (hell : M.IsElliptic)
    {k₀ N : ℕ} (hk₀ : 3 ≤ k₀) (hN : 0 < N) (isDual : Bool) :
    let M₀ : GL (Fin 2) ℝ := if isDual then M else M⁻¹
    have _hM₀_pos : 0 < M₀.det.val := by
      dsimp [M₀]; split_ifs; exact hM_pos
      rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hM_pos
    have hM₀_ell : M₀.IsElliptic := by
      dsimp [M₀]; split_ifs <;> [exact hell; exact isElliptic_inv hM_pos hell]
    let gℝ : GL (Fin 2) ℝ := realScalarGL (N : ℝ) (Nat.cast_pos.mpr hN).ne' * M₀
    have hg_ell : gℝ.IsElliptic := realScalarGL_mul_isElliptic (Nat.cast_pos.mpr hN).ne' hM₀_ell
    let μ₁₀ : ℂ := UpperHalfPlane.denom gℝ (UpperHalfPlane.fixedPt gℝ hg_ell)
    let ξ : ℂ := UpperHalfPlane.denom M (UpperHalfPlane.fixedPt M hell)
    let η : ℂ := starRingEnd ℂ ξ
    (if isDual then starRingEnd ℂ μ₁₀ ^ (k₀ - 1) / (starRingEnd ℂ μ₁₀ - μ₁₀)
      else μ₁₀ ^ (k₀ - 1) / (μ₁₀ - starRingEnd ℂ μ₁₀)) =
      (N : ℂ) ^ (k₀ - 2) *
        (if isDual then η ^ (k₀ - 1) / (η - ξ) else ξ⁻¹ ^ (k₀ - 1) / (ξ⁻¹ - η⁻¹)) := by
  intro M₀ _hM₀_pos hM₀_ell gℝ hg_ell μ₁₀ ξ η
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let z₀ := UpperHalfPlane.fixedPt M hell
  have hμ_val : μ₁₀ = (N : ℂ) * (if isDual then ξ else ξ⁻¹) := by
    cases isDual
    · have hM_inv : 0 < (M⁻¹).det.val := by
        rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hM_pos
      have hell_inv : (M⁻¹).IsElliptic := isElliptic_inv hM_pos hell
      have hinv_fix : UpperHalfPlane.fixedPt M⁻¹ hell_inv = z₀ :=
        ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM_inv hell_inv).mp (by
          have hz : M • z₀ = z₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM_pos hell).mpr rfl
          simpa [← mul_smul] using (congrArg ((M⁻¹ : GL (Fin 2) ℝ) • ·) hz).symm)).symm
      have hsc := elliptic_realScalar_fixedPt (Nat.cast_pos.mpr hN) hM_inv hell_inv
      change UpperHalfPlane.denom (realScalarGL _ _ * M⁻¹) (UpperHalfPlane.fixedPt (realScalarGL _ _ * M⁻¹) _) = _
      rw [hsc.2, hinv_fix, elliptic_denom_inv_eq hM_pos hell]; rfl
    · have hsc := elliptic_realScalar_fixedPt (Nat.cast_pos.mpr hN) hM_pos hell
      change UpperHalfPlane.denom (realScalarGL _ _ * M) (UpperHalfPlane.fixedPt (realScalarGL _ _ * M) _) = _
      rw [hsc.2]; rfl
  have hμ_star : starRingEnd ℂ μ₁₀ = (N : ℂ) * (if isDual then η else η⁻¹) := by
    rw [hμ_val, map_mul, Complex.conj_natCast]; cases isDual <;> simp [η]
  have hk2 : k₀ - 1 = (k₀ - 2) + 1 := by omega
  rw [hμ_star, hμ_val]
  cases isDual <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    rw [mul_pow, ← mul_sub, hk2, pow_succ', mul_assoc, mul_div_mul_left _ _ hN0, mul_div_assoc]

end OrbitInvAndConj

end Lib.HilbertGalois.Carayol
