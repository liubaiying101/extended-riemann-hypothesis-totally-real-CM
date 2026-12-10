module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
import Lib.HilbertGalois.Carayol.CarayolGPrimeSupportAux

/-!
# Native `G'` Elliptic Representative Fix Lemma

Isolated helper lemmas for `gPrimeElliptic_rep_fix`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma gPrime_quatMap_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)} {c_rep : carayolSimilAdelic D d}
    {r_g : gPrimeGammaStab D d K c_rep} {d_r : D.Carrierˣ}
    (hd_r : r_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_r.val) :
    (r_g.1⁻¹).1.val = quatMap (algebraMap F (cmCompositum F d)) d_r⁻¹.val := by
  let E := cmCompositum F d
  let q_inv : (carayolAlg D E)ˣ :=
    ⟨quatMap (algebraMap F E) d_r⁻¹.val, quatMap (algebraMap F E) d_r.val,
      (by rw [← map_mul, Units.inv_mul, map_one]),
      (by rw [← map_mul, Units.mul_inv, map_one])⟩
  have h1 : r_g.1.1 * q_inv = 1 := Units.ext <| by
    change r_g.1.1.val * quatMap (algebraMap F E) d_r⁻¹.val = 1
    rw [hd_r, ← map_mul, Units.mul_inv, map_one]
  exact congrArg Units.val (eq_inv_of_mul_eq_one_right h1).symm

private lemma gPrimeElliptic_conj_prod_eq {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} {c_rep : carayolSimilAdelic D d}
    {γ₀ γ_i : carayolSimilRatPos D d} {d₀ d_r d_p d_i : D.plusGroup τ₀}
    {e₀ e_i : (cmCompositum F d)ˣ} {r_g p_g : gPrimeGammaStab D d K c_rep}
    (hγ₀_eq : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hγ_i_eq : γ_i.1.val = e_i.val • quatMap (algebraMap F (cmCompositum F d)) d_i.1.val)
    (hd_r : r_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_r.1.val)
    (hd_p : p_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_p.1.val)
    (hpq : p_g.1 * γ_i = r_g.1 * γ₀ * r_g.1⁻¹) :
    ∃ u : Fˣ, (d_p * d_i).1 = centralUnit D u * (d_r * d₀ * d_r⁻¹).1 := by
  let q := r_g.1 * γ₀ * r_g.1⁻¹
  let d_conj : D.plusGroup τ₀ := d_r * d₀ * d_r⁻¹
  let d_prod : D.plusGroup τ₀ := d_p * d_i
  have hr_inv := gPrime_quatMap_inv hd_r
  have hq_fac : q.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d_conj.1.val := by
    have hq_v : q.1.val = r_g.1.1.val * γ₀.1.val * (r_g.1⁻¹).1.val := by
      change ((r_g.1 * γ₀) * r_g.1⁻¹).1.val = _; simp only [Subgroup.coe_mul, Units.val_mul]
    have hd_conj_val : d_conj.1.val = d_r.1.val * d₀.1.val * d_r.1⁻¹.val := by
      simp only [d_conj, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [hq_v, hd_r, hγ₀_eq, hr_inv, hd_conj_val, mul_smul_comm, smul_mul_assoc, map_mul, map_mul]
  have hq_fac2 : q.1.val = e_i.val • quatMap (algebraMap F (cmCompositum F d)) d_prod.1.val := by
    have hq_v2 : q.1.val = p_g.1.1.val * γ_i.1.val :=
      congrArg (fun x : carayolSimilRatPos D d ↦ x.1.val) hpq.symm
    have hd_prod_val : d_prod.1.val = d_p.1.val * d_i.1.val := by
      simp only [d_prod, Subgroup.coe_mul, Units.val_mul]
    rw [hq_v2, hd_p, hγ_i_eq, hd_prod_val, mul_smul_comm, map_mul]
  obtain ⟨u, hu_eq, _⟩ := gPrime_discr_sign_indep τ₀ hsplit hq_fac hq_fac2
  exact ⟨u, hu_eq⟩

open Classical in
lemma gPrimeElliptic_rep_fix (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (_hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (γ₀ γ_i : carayolSimilRatPos D d)
    (d₀ d_r d_p d_i : D.plusGroup τ₀) (e₀ e_i : (cmCompositum F d)ˣ)
    (r_g p_g : gPrimeGammaStab D d K c.out) (z₀ : UpperHalfPlane)
    (hz₀_fix : D.toGL2Real τ₀ hsplit d₀.1 • z₀ = z₀)
    (hγ₀_eq : γ₀.1.val = e₀.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (hγ_i_eq : γ_i.1.val = e_i.val • quatMap (algebraMap F (cmCompositum F d)) d_i.1.val)
    (hd_r : r_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_r.1.val)
    (hd_p : p_g.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d_p.1.val)
    {hd_p_mem : (gPrimeQuatFactor c)⁻¹ * D.diagEmb d_p.1 * gPrimeQuatFactor c ∈ D.adelicOrderUnits 𝒪}
    (hp_bar : gPrimeToGammaBar τ₀ 𝒪 hNeat c p_g =
      (QuotientGroup.mk ⟨d_p, hd_p_mem⟩ : GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)))
    (hpq : p_g.1 * γ_i = r_g.1 * γ₀ * r_g.1⁻¹) :
    barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
        (gPrimeToGammaBar τ₀ 𝒪 hNeat c p_g)
        (D.toGL2Real τ₀ hsplit d_i.1 • (D.toGL2Real τ₀ hsplit d_r.1 • z₀)) =
      D.toGL2Real τ₀ hsplit d_r.1 • z₀ := by
  obtain ⟨u, hu_eq⟩ := gPrimeElliptic_conj_prod_eq τ₀ hsplit hγ₀_eq hγ_i_eq hd_r hd_p hpq
  have hsm1 : D.toGL2Real τ₀ hsplit (d_p * d_i).1 • (D.toGL2Real τ₀ hsplit d_r.1 • z₀) =
      D.toGL2Real τ₀ hsplit (d_r * d₀ * d_r⁻¹).1 • (D.toGL2Real τ₀ hsplit d_r.1 • z₀) := by
    rw [hu_eq, map_mul, mul_smul, toGL2Real_centralUnit]
  have hsm2 : D.toGL2Real τ₀ hsplit (d_r * d₀ * d_r⁻¹).1 • (D.toGL2Real τ₀ hsplit d_r.1 • z₀) =
      D.toGL2Real τ₀ hsplit d_r.1 • z₀ := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
      mul_smul, mul_smul, inv_smul_smul, hz₀_fix]
  rw [hp_bar, barSmul_mk, ← mul_smul, ← map_mul]
  rw [show d_p.1 * d_i.1 = (d_p * d_i).1 from rfl]
  exact hsm1.trans hsm2

end Lib.HilbertGalois.Carayol
