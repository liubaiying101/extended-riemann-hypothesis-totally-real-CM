module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommExact
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistFLF
import Mathlib.Tactic.Lemma

/-!
# Twist Commutativity for `φ_loc_base` and `res_loc` (`g = 1`)

Proves `tensorPow_φ_loc_comm` (in canonical FLF normal form) and `res_loc_twist_comm`: full
sheaf-level and global-section twist commutativity for `φ_loc_base` and `res_loc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section TwistCommutativity

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo
  ChartBundle.crFin ChartBundle.crInf ChartBundle.crOv ChartBundle.openFin ChartBundle.openInf

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem tensorPow_φ_loc_comm {pe q : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (r : Fin (m_per B pe)) :
    (tensorPowℒMidℰ₀IsoF B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
        (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r)).hom ≫
        φ_loc_base C hcop_pe hpe
          ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega)
          (W_qr B (Or.inl hpe) q r) =
      (((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
          (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)).obj ◁
          φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r)) ≫
        (tensorPow𝒬LocIsoF C hcop_pe q).hom :=
  twist_comm_master
    (X := Spec (.of (mkChartBundle B pe).A_inf))
    (C := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
      (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
    (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
      (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)
    (mkChartBundle B pe).isoY0.inv
    (yMidProj B (dvd_mul_left m pe))
    (π_inf_mid B pe) (π_inf_mid_eq B pe)
    (i_col_full C hcop_pe)
    ((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
      (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q))
    ((FiniteLocallyFreeSheaf.pullback (yZeroProj B (dvd_mul_left m pe))).obj
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj
        (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ))))
    ((Scheme.Modules.pullback
        (X := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
          (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
        (νColim B (pe := pe))).obj
      (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj)
    ((Scheme.Modules.pullback (X := Spec (.of (mkChartBundle B pe).A_inf))
        ((colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
            (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right :
            Spec (.of (mkChartBundle B pe).A_inf) ⟶ _) ≫
          (νColim B (pe := pe)))).obj
      (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj)
    (e_mid_inf B pe q) (e_C_inf B pe q)
    ((Scheme.Modules.pullbackComp (X := Spec (.of (mkChartBundle B pe).A_inf))
      (Y := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
        (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
      (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
        (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)
      (νColim B (pe := pe))).app _)
    (chartGlueDataW B (W_r B (Or.inl hpe) r)).glued
    (chartGlueDataW B (W_qr B (Or.inl hpe) q r)).glued
    ((chartGlueDataW B (W_r B (Or.inl hpe) r)).obj .right)
    ((chartGlueDataW B (W_qr B (Or.inl hpe) q r)).obj .right)
    (M_full B pe)
    ((chartGlueDataW B (W_r B (Or.inl hpe) r)).π .right)
    ((chartGlueDataW B (W_qr B (Or.inl hpe) q r)).π .right)
    (ℱ₀ B (W_r B (Or.inl hpe) r)) (ℱ₀_eq_pf B (W_r B (Or.inl hpe) r))
    (ℰ₀ B (W_r B (Or.inl hpe) r)) (ℰ₀ B (W_qr B (Or.inl hpe) q r))
    (ℰ₀_eq_pf B (W_r B (Or.inl hpe) r)) (ℰ₀_eq_pf2 B (W_qr B (Or.inl hpe) q r))
    (colimTwistIso B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
      (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r)).hom
    (φ_inf_chart B hpe r)
    (colimTwistIso_pi_rightF B hpe r)
    (tensorPowℒMidℰ₀IsoF B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
      (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r)).hom
    (tensorPowℒMidℰ₀Iso_hom_eqF B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
      (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r))
    (ρ_chart_inf B (W_r B (Or.inl hpe) r))
    (ρ_chart_inf_eqF B (W_r B (Or.inl hpe) r))
    (ρ_chart_inf B (W_qr B (Or.inl hpe) q r))
    (ρ_chart_inf_eqF B (W_qr B (Or.inl hpe) q r))
    (p_tw_inf B pe q).hom
    (e_tot_inf_eq B pe q)
    (trivializeChartGen B.RLoc (mkChartBundle B pe).A_inf ((vgMid B (pe * m)).D * q)
      (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
        (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right ≫ νColim B (pe := pe))
      (preimage_colimit_ι_comp_νColim B (pe := pe)).2.1).hom
    (e_can_inf B pe q) (e_can_inf_hom B pe q)
    (φ_chart_full C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r))
    (φ_chart_full C hcop_pe hpe ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega)
      (W_qr B (Or.inl hpe) q r))
    (φ_inf_chart_comp_φ_chart_full C hcop_pe hpe r)
    (𝒬_loc C hcop_pe) (e_full_to_𝒬 C hcop_pe hpe).hom
    (tensorPow𝒬LocIsoF C hcop_pe q).hom
    (e_can_inf_sq_comm C hcop_pe hpe)
    _ (φ_loc_base_eq_pushforward_chart C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r))
    _ (φ_loc_base_eq_pushforward_chart C hcop_pe hpe
        ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega) (W_qr B (Or.inl hpe) q r))

private lemma sectionsIsoLinearEquiv_eqToIso_refl {X : Scheme.{0}} (M : X.Modules) (s : Γ(M, ⊤)) :
    sectionsIsoLinearEquiv (eqToIso (rfl : M = M)) s = s := rfl

private lemma res_loc_eq_bdry {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) (s : A_loc B (Or.inl hpe) k) :
    res_loc C hcop_pe hpe k s = bdrySectionsLinearEquiv C hcop_pe k
      ((φ_loc_base C hcop_pe hpe
        ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
        (by omega) (W_half B (Or.inl hpe) k)).app ⊤ s) := rfl

private lemma φ_loc_base_heq {pe w₁ w₂ : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw : w₁ = w₂)
    (W₁ : BaseCuspWeightForm B pe w₁) (W₂ : BaseCuspWeightForm B pe w₂) (hW : HEq W₁ W₂)
    (ho₁ : Odd w₁) (h13₁ : 13 ≤ w₁) (ho₂ : Odd w₂) (h13₂ : 13 ≤ w₂) (s : Γ(ℰ₀ B W₁, ⊤)) :
    (φ_loc_base C hcop_pe hpe ho₁ h13₁ W₁).app ⊤ s =
    (φ_loc_base C hcop_pe hpe ho₂ h13₂ W₂).app ⊤
      (sectionsIsoLinearEquiv (eqToIso (baseCusp_eq hw W₁ W₂ hW).1) s) := by
  subst hw; cases hW
  exact (congrArg ((φ_loc_base C hcop_pe hpe ho₂ h13₂ W₁).app ⊤)
    (sectionsIsoLinearEquiv_eqToIso_refl (ℰ₀ B W₁) s)).symm

private lemma A_loc_shiftEquiv_eq {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    A_loc_shiftEquiv B hcase q r =
      sectionsIsoLinearEquiv (eqToIso
        (baseCusp_eq (W_half_wt_eq B q r) _ _ (W_half_eq_W_qr B hcase q r)).1) := rfl

private lemma eA_loc_eq {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    eA_loc B hcase q r =
      (A_loc_shiftEquiv B hcase q r).trans
        (sectionsIsoLinearEquiv (tensorPowℒMidℰ₀Iso B (W_r B hcase r) (W_qr B hcase q r)
          (W_qr_aFin B hcase q r) (W_qr_aInf B hcase q r)).symm) := rfl

private lemma eB_loc_twist_eq {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (q k : ℕ) :
    eB_loc_twist C hcop_pe q k =
      (bdrySectionsLinearEquiv C hcop_pe k).symm.trans
        (sectionsIsoLinearEquiv (tensorPow𝒬LocIso C hcop_pe q).symm) := rfl

private lemma flf_twist_comm_to_obj {Y : Scheme.{0}} (L : InvertibleSheaf Y)
    {P₁ P₂ Q : Y.Modules} (eP : L.obj ⊗ P₁ ≅ P₂) (eQ : L.obj ⊗ Q ≅ Q)
    (φ₁ : P₁ ⟶ Q) (φ₂ : P₂ ⟶ Q)
    (h : (eP.hom : ((InvertibleSheaf.toFiniteLocallyFree Y).obj L).obj ⊗ P₁ ⟶ P₂) ≫ φ₂ =
      (((InvertibleSheaf.toFiniteLocallyFree Y).obj L).obj ◁ φ₁) ≫ eQ.hom) :
    eP.hom ≫ φ₂ = (tensorLeft L.obj).map φ₁ ≫ eQ.hom := h

theorem res_loc_twist_comm {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (q : ℕ) (r : Fin (m_per B pe)) :
    (eB_loc_twist C hcop_pe q (2 * (m_per B pe * q + r.1) + 1)).toLinearMap ∘ₗ
        res_loc C hcop_pe hpe (2 * (m_per B pe * q + r.1) + 1) =
      ((Scheme.Modules.sectionsFunctor ⊤).map
          ((tensorLeft (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj).map
            (φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r)))).hom ∘ₗ
        (eA_loc B (Or.inl hpe) q r).toLinearMap := by
  have hres : ∀ s : A_loc B (Or.inl hpe) (2 * (m_per B pe * q + r.1) + 1),
      res_loc C hcop_pe hpe (2 * (m_per B pe * q + r.1) + 1) s =
      bdrySectionsLinearEquiv C hcop_pe (2 * (m_per B pe * q + r.1) + 1)
        ((φ_loc_base C hcop_pe hpe ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega)
          (W_qr B (Or.inl hpe) q r)).app ⊤ (A_loc_shiftEquiv B (Or.inl hpe) q r s)) := fun s ↦ by
    rw [res_loc_eq_bdry, A_loc_shiftEquiv_eq]
    exact congrArg (bdrySectionsLinearEquiv C hcop_pe (2 * (m_per B pe * q + r.1) + 1))
      (φ_loc_base_heq C hcop_pe hpe (W_half_wt_eq B q r) _ _ (W_half_eq_W_qr B (Or.inl hpe) q r)
        ⟨((2 * (m_per B pe * q + r.1) + 1) / 2) % m_per B pe + 6 +
          6 * ((vgMid B (pe * m)).D * (((2 * (m_per B pe * q + r.1) + 1) / 2) / m_per B pe)),
          by ring⟩
        (by omega) ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega) s)
  rw [eA_loc_eq, eB_loc_twist_eq]
  exact sectionsIso_comm_of_hom
    (tensorPowℒMidℰ₀Iso B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
      (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r))
    (tensorPow𝒬LocIso C hcop_pe q)
    ((tensorLeft (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj).map
      (φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r)))
    (φ_loc_base C hcop_pe hpe ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega)
      (W_qr B (Or.inl hpe) q r))
    (flf_twist_comm_to_obj (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)
      (tensorPowℒMidℰ₀Iso B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
        (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r))
      (tensorPow𝒬LocIso C hcop_pe q)
      (φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r))
      (φ_loc_base C hcop_pe hpe ⟨r.1 + 6 + 6 * ((vgMid B (pe * m)).D * q), by ring⟩ (by omega)
        (W_qr B (Or.inl hpe) q r))
      (tensorPow_φ_loc_comm (q := q) C hcop_pe hpe r))
    (A_loc_shiftEquiv B (Or.inl hpe) q r)
    (bdrySectionsLinearEquiv C hcop_pe (2 * (m_per B pe * q + r.1) + 1))
    (res_loc C hcop_pe hpe (2 * (m_per B pe * q + r.1) + 1)) hres

end TwistCommutativity

end Lib.HilbertModularForms.Silliman.DegreeOne
