module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCoherence
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCompat
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesPeriod
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommBdry
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommChart
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistColimBase
import Mathlib.Tactic.Lemma

/-!
# Infinite-Chart Twist Lemmas (`g = 1`)

Isolates the 16-instance chart-level lemmas `φ_inf_chart`, `colimTwistIso_pi_right`, and
`φ_inf_chart_comp_φ_chart_full` so `CuspSheavesCommGOne` stays in a minimal 5-instance context.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfChartTwist

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def φ_inf_chart {pe q : ℕ} [NeZero pe] (B : RLocCyclotomicBridge p hm hcop E)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (r : Fin (m_per B pe)) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let n := (vgMid B (pe * m)).D * q
    (Scheme.Modules.pullback (colι ≫ ν_s)).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ⊗
        (chartGlueDataW B (W_r B (Or.inl hpe) r)).obj .right ⟶
      (chartGlueDataW B (W_qr B (Or.inl hpe) q r)).obj .right :=
  let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.crInf
  let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.crOv; let _ := C_b.domOv
  let _ := C_b.icOv; let _ := C_b.fK; let _ := C_b.algFin; let _ := C_b.fracFin
  let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let W := W_r B (Or.inl hpe) r; let W' := W_qr B (Or.inl hpe) q r
  let n := (vgMid B (pe * m)).D * q
  let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  (absChartTwistIso C_b.rFin C_b.rInf C_b.hFin C_b.hInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1
    W.aFin W'.aFin W.aInf W'.aInf (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13) n
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W')
    (W_qr_aFin B (Or.inl hpe) q r) (haInf_colim_aux B W W' (W_qr_aInf B (Or.inl hpe) q r))
    .right).hom

private lemma pi_glue_subst {F : WalkingSpan ⥤ Scheme.{0}} [HasColimit F]
    [∀ {i j : WalkingSpan} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    (L_C : (colimit F).Modules) (L_X : (F.obj .right).Modules)
    (e_col : (Scheme.Modules.pullback (colimit.ι F .right)).obj L_C ≅ L_X)
    {G₁ G₂ G₁' G₂' : TauCeti.ModulesGlueData F} (hG : G₁ = G₂) (hG' : G₁' = G₂')
    (tw₁ : L_C ⊗ G₁.glued ⟶ G₁'.glued) (tw₂ : L_C ⊗ G₂.glued ⟶ G₂'.glued) (htw : HEq tw₁ tw₂)
    (twX₁ : L_X ⊗ G₁.obj .right ⟶ G₁'.obj .right) (twX₂ : L_X ⊗ G₂.obj .right ⟶ G₂'.obj .right)
    (htwX : HEq twX₁ twX₂)
    (h : tw₂ ≫ G₂'.π .right =
      (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F .right)).homEquiv _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (colimit.ι F .right)) L_C G₂.glued ≫
          (e_col.hom ⊗ₘ
            ((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F .right)).homEquiv _ _).symm
              (G₂.π .right)) ≫ twX₂)) :
    tw₁ ≫ G₁'.π .right =
      (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F .right)).homEquiv _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (colimit.ι F .right)) L_C G₁.glued ≫
          (e_col.hom ⊗ₘ
            ((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F .right)).homEquiv _ _).symm
              (G₁.π .right)) ≫ twX₁) := by
  subst hG; subst hG'; cases htw; cases htwX; exact h

lemma colimTwistIso_pi_right {pe q : ℕ} [NeZero pe]
    (B : RLocCyclotomicBridge p hm hcop E) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (r : Fin (m_per B pe)) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let W := W_r B (Or.inl hpe) r; let W' := W_qr B (Or.inl hpe) q r
    let n := (vgMid B (pe * m)).D * q
    let L_C := (Scheme.Modules.pullback ν_s).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    let e_col := (Scheme.Modules.pullbackComp colι ν_s).app (𝒪_proj1 B.RLoc (n : ℤ)).obj
    ((colimTwistIso B W W' (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r)).hom :
        L_C ⊗ (chartGlueDataW B W).glued ⟶ (chartGlueDataW B W').glued) ≫
        (chartGlueDataW B W').π .right =
      (Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback colι) L_C (chartGlueDataW B W).glued ≫
          (e_col.hom ⊗ₘ
            ((Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv _ _).symm
              ((chartGlueDataW B W).π .right)) ≫
          φ_inf_chart B hpe r) := by
  intro C_b _ _ _ _ _ F colι ν_s W W' n L_C e_col
  let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.domInf; let _ := C_b.icInf
  let _ := C_b.domOv; let _ := C_b.icOv; let _ := C_b.fK; let _ := C_b.algFin
  let _ := C_b.fracFin; let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv
  let _ := C_b.fracOv
  let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  have hD : chartGlueDataW B W =
      chartGlueDataOfRel C_b.rFin C_b.rInf C_b.hFin C_b.hInf W.aFin W.aInf
        (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13)
        (hj_mul_aux B (pe := pe)) (hrel_aux B W) := rfl
  have hD' : chartGlueDataW B W' =
      chartGlueDataOfRel C_b.rFin C_b.rInf C_b.hFin C_b.hInf W'.aFin W'.aInf
        (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13 + 12 * n)
        (hj_mul_aux B (pe := pe)) (hrel_aux B W') := rfl
  have htw : HEq ((colimTwistIso B W W' (W_qr_aFin B (Or.inl hpe) q r)
      (W_qr_aInf B (Or.inl hpe) q r)).hom :
        L_C ⊗ (chartGlueDataW B W).glued ⟶ (chartGlueDataW B W').glued)
      (absColimTwistHom C_b.rFin C_b.rInf C_b.hFin C_b.hInf ν_s
        hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 W.aFin W'.aFin W.aInf W'.aInf
        (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13) n
        (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W')
        (W_qr_aFin B (Or.inl hpe) q r) (haInf_colim_aux B W W' (W_qr_aInf B (Or.inl hpe) q r))
        (hcoord_colim_aux B)) := by
    dsimp only [colimTwistIso, absColimTwistIso]; rw [asIso_hom]; rfl
  have htwX : HEq (φ_inf_chart (q := q) B hpe r)
      (absChartTwistIso C_b.rFin C_b.rInf C_b.hFin C_b.hInf ν_s
        hpre.1 hpre.2.1 hpre.2.2.1 W.aFin W'.aFin W.aInf W'.aInf
        (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13) n
        (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W')
        (W_qr_aFin B (Or.inl hpe) q r) (haInf_colim_aux B W W' (W_qr_aInf B (Or.inl hpe) q r))
        .right).hom := by dsimp only [φ_inf_chart]; rfl
  have hpi := absColimTwistHom_pi C_b.rFin C_b.rInf C_b.hFin C_b.hInf ν_s
    hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 W.aFin W'.aFin W.aInf W'.aInf
    (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) (2 * r.1 + 13) n
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W')
    (W_qr_aFin B (Or.inl hpe) q r) (haInf_colim_aux B W W' (W_qr_aInf B (Or.inl hpe) q r))
    (hcoord_colim_aux B) .right
  dsimp only [absTwistChartHom] at hpi
  exact pi_glue_subst L_C _ e_col hD hD' _ _ htw _ _ htwX hpi

lemma φ_inf_chart_comp_φ_chart_full {pe q : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (r : Fin (m_per B pe)) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let W := W_r B (Or.inl hpe) r; let W' := W_qr B (Or.inl hpe) q r
    let n := (vgMid B (pe * m)).D * q
    let hw_odd : Odd (2 * r.1 + 13) := ⟨r.1 + 6, by ring⟩
    let hw13 : 13 ≤ 2 * r.1 + 13 := by omega
    let hw'_odd : Odd ((2 * r.1 + 13) + 12 * n) := ⟨r.1 + 6 + 6 * n, by ring⟩
    let hw'13 : 13 ≤ (2 * r.1 + 13) + 12 * n := by omega
    let e_triv := trivializeChartGen B.RLoc C_b.A_inf n (colι ≫ ν_s)
      (preimage_colimit_ι_comp_νColim B (pe := pe)).2.1
    φ_inf_chart B hpe r ≫ φ_chart_full C hcop_pe hpe hw'_odd hw'13 W' =
      (e_triv.hom ▷ ((chartGlueDataW B W).obj .right)) ≫
        (λ_ ((chartGlueDataW B W).obj .right)).hom ≫
        φ_chart_full C hcop_pe hpe hw_odd hw13 W := by
  intro C_b _ _ _ _ _ F colι ν_s W W' n hw_odd hw13 hw'_odd hw'13 e_triv
  let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.domInf; let _ := C_b.icInf
  let _ := C_b.domOv; let _ := C_b.icOv; let _ := C_b.fK; let _ := C_b.algFin
  let _ := C_b.fracFin; let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv
  let _ := C_b.fracOv
  let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  let haInf_C := haInf_colim_aux B W W' (W_qr_aInf B (Or.inl hpe) q r)
  let e_shift := absRoot12ShiftInf (A_inf := C_b.A_inf) (A_ov := C_b.A_ov) (K := C_b.K)
    (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) n (hj_mul_aux B (pe := pe)) haInf_C
  have hφ_eq : φ_inf_chart B hpe r =
      (e_triv.hom ▷ (chartGlueDataW B W).obj .right) ≫
        (λ_ ((chartGlueDataW B W).obj .right)).hom ≫
        (tilde.functor (CommRingCat.of C_b.A_inf)).map e_shift.toModuleIso.hom :=
    absChartTwistIso_right_eq_trivialize C_b.rFin C_b.rInf C_b.hFin C_b.hInf ν_s
      hpre.1 hpre.2.1 hpre.2.2.1 W.aFin W'.aFin W.aInf W'.aInf (C_b.rFin C_b.uFin)
      (C_b.rInf C_b.uInf) (2 * r.1 + 13) n (hj_mul_aux B (pe := pe)) (hrel_aux B W)
      (hrel_aux B W') (W_qr_aFin B (Or.inl hpe) q r) haInf_C
  exact (congrArg (· ≫ _) hφ_eq).trans <|
    (Category.assoc _ _ _).trans <|
      congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          congrArg (_ ≫ ·) (φ_chart_full_comp_absRoot12ShiftInf C hcop_pe hpe r)

end InfChartTwist

end Lib.HilbertModularForms.Silliman.DegreeOne
