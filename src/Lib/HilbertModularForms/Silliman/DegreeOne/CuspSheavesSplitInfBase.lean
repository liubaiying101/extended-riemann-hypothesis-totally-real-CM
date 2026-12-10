module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLoc
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Infinity-Chart Bijectivity, Cusp Separation, and `(-1)`-Sign Action (`g = 1`)

Provides:
1. `secToInf_bijective`, `secToInfEquiv`.
2. `exists_infChart_sep_all_cusp`.
3. `baseCocycle_neg_one`, `σ_act_neg_one`.
4. `rLocToAInfInv`, `infInvToAInf_rLocToAInfInv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex IsLocalRing
  Matrix.SpecialLinearGroup MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfSplitBase

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma secToInf_bijective {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : Function.Bijective (secToInf W) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin
  let _ := C_b.crInf; let _ := C_b.domInf; let _ := C_b.icInf
  let _ := C_b.crOv; let _ := C_b.domOv; let _ := C_b.icOv
  let _ := C_b.fK; let _ := C_b.algFin; let _ := C_b.fracFin
  let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
  let D := chartGlueDataW B W
  let U_gl : (colimit F).Opens := C_b.isoY0.inv ⁻¹ᵁ yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)
  have hpb := isPullback_projection_fromSpec (hasInvariantAffineCover_yZero B hmN) (T_inf B hmN)
  have hj_eq : j_inf B pe ''ᵁ ⊤ = (j_inf B pe).opensRange := by
    ext x; exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, trivial, hz⟩⟩
  have hpre_y0 : yMidProj B hmN ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) = (T_inf B hmN).val := by
    rw [hj_eq]
    have h1 := Scheme.preimage_opensRange_of_isPullback hpb
    change yMidProj B hmN ⁻¹ᵁ (j_inf B pe).opensRange =
      (T_inf B hmN).property.1.fromSpec.opensRange at h1
    rw [h1, IsAffineOpen.opensRange_fromSpec]
  have hU_gl : U_gl ≤ (colimit.ι F .right).opensRange := by
    intro x hx
    have hx' : C_b.isoY0.inv x ∈ (T_inf B hmN).val := hpre_y0 ▸ hx
    obtain ⟨u, hu⟩ := hx'
    refine ⟨u, ?_⟩
    have _ := projectiveLineNormalization.isOpenImmersion_specMap_finiteChartRestriction B.RLoc (jUnit hmN)
    have _ := projectiveLineNormalization.isOpenImmersion_specMap_infinityChartRestriction B.RLoc (jUnit hmN)
    have hin : projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ C_b.isoY0.hom =
        colimit.ι F .right := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_isoPushout_hom
    have hpt := congrArg (fun f : Spec _ ⟶ colimit F ↦ f u) hin
    change C_b.isoY0.hom (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) u) =
      colimit.ι F .right u at hpt
    rw [← hpt, hu, ← Scheme.Hom.comp_apply, C_b.isoY0.inv_hom_id]; rfl
  have hD_map : ∀ {i₁ i₂ : WalkingSpan} (g : i₁ ⟶ i₂) (V : (F.obj i₂).Opens),
      V ≤ (F.map g).opensRange → Function.Bijective ((D.map g).app V) :=
    fun g V hV ↦ chartGlueData_map_bijective C_b.rFin C_b.rInf C_b.hFin C_b.hInf
      C_b.uFin C_b.locFin C_b.uInf C_b.locInf W.aFin W.aInf _ g V hV
  have hf1 : Function.Bijective (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom).hom :=
    ConcreteCategory.bijective_of_isIso ((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom
  have hf2 : Function.Bijective (((D.π .right).app U_gl).hom) :=
    D.bijective_π_app hD_map hU_gl
  have hf3 : Function.Bijective (((D.obj .right).presheaf.map
      (eqToHom (infGluedOpen_eq_top B pe).symm).op).hom) :=
    ConcreteCategory.bijective_of_isIso ((D.obj .right).presheaf.map
      (eqToHom (infGluedOpen_eq_top B pe).symm).op)
  exact (chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).symm.bijective.comp
    (hf3.comp (hf2.comp hf1))

def secToInfEquiv {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) ≃+
      (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) :=
  AddEquiv.ofBijective (secToInf W) (secToInf_bijective W)

lemma exists_infChart_sep_all_cusp {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m) (hcop_pe : Nat.Coprime m pe)
    (u₀ : Gamma1CuspsUnram pe m) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) := (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    ∃ f : projectiveLineNormalization.infinityChart B.RLoc (jUnit (dvd_mul_left m pe)),
      cuspEvalHom C hcop_pe u₀.rep u₀.hrep f = 1 ∧
        ∀ u : Gamma1CuspsUnram pe m, u ≠ u₀ → cuspEvalHom C hcop_pe u.rep u.hrep f = 0 := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) := (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  let C_b := mkChartBundle B pe; let _ := C_b.crInf
  let Rinf := projectiveLineNormalization.infinityChart B.RLoc (jUnit (dvd_mul_left m pe))
  have hdiff (u : Gamma1CuspsUnram pe m) (hne : u ≠ u₀) :
      ∃ y : Rinf, IsUnit (cuspEvalHom C hcop_pe u₀.rep u₀.hrep y) ∧
        cuspEvalHom C hcop_pe u.rep u.hrep y = 0 := by
    have hnot : ∃ x : Rinf, IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe u₀.rep u₀.hrep x) ≠
        IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe u.rep u.hrep x) := by
      by_contra hall; push Not at hall
      have horb := cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq B C hN3 hcop_pe
        u₀.rep u.rep u₀.hrep u.hrep hall
      exact hne (by rw [← u.mk_rep, ← u₀.mk_rep]; exact Quotient.sound horb.symm)
    obtain ⟨x, hx⟩ := hnot
    let ev0 := cuspEvalHom C hcop_pe u₀.rep u₀.hrep
    let evu := cuspEvalHom C hcop_pe u.rep u.hrep
    refine ⟨x - algebraMap B.RLoc Rinf (evu x), ?_, by rw [map_sub, evu.commutes]; exact sub_self _⟩
    rw [map_sub, ev0.commutes]
    exact IsLocalRing.notMem_maximalIdeal.mp fun hm' ↦ by
      have hz : IsLocalRing.residue B.RLoc (ev0 x - evu x) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hm'
      rw [map_sub, sub_eq_zero] at hz; exact hx hz
  choose g hg1 hg0 using hdiff
  let S : Finset (Gamma1CuspsUnram pe m) := Finset.univ.filter (fun u ↦ u ≠ u₀)
  let f₀ : Rinf := ∏ u ∈ S.attach, g u.1 (Finset.mem_filter.mp u.2).2
  have hu0 : IsUnit (cuspEvalHom C hcop_pe u₀.rep u₀.hrep f₀) := by
    rw [map_prod]; exact IsUnit.prod_iff.mpr fun u _ ↦ hg1 u.1 _
  refine ⟨algebraMap B.RLoc Rinf hu0.unit⁻¹.1 * f₀, ?_, fun u hne ↦ ?_⟩
  · rw [map_mul, AlgHom.commutes]; exact hu0.val_inv_mul
  · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hf0_z : cuspEvalHom C hcop_pe u.rep u.hrep f₀ = 0 := by
      dsimp only [f₀]; rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach S ⟨u, huS⟩) (hg0 u hne)
    rw [map_mul, hf0_z, mul_zero]

private lemma ext_ofQuotient_split {N : ℕ}
    {F G : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) : F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by rintro _ ⟨p, rfl⟩; induction p using Quotient.inductionOn with | h τ => exact h τ)

lemma baseCocycle_neg_one {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (hw_odd : Odd w) (W : BaseCuspWeightForm B pe w) :
    baseCocycle W (-1) = -1 := by
  let N := pe * m; let hmN : m ∣ N := dvd_mul_left m pe
  have hneg_mem : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by rw [Gamma0_mem]; simp
  have hneg_u : (Gamma0Map N).toHomUnits ⟨-1, hneg_mem⟩ = -1 := Units.ext (by simp [Gamma0Map])
  have hdiam : (diamondOp (w : ℤ) (-1) W.F : ℍ → ℂ) = fun τ ↦ -W.F τ := by
    rw [coe_diamondOp (w : ℤ) (-1) ⟨-1, hneg_mem⟩ hneg_u W.F]
    have hm1 : mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mapGL, Matrix.SpecialLinearGroup.toGL]
    rw [hm1, _root_.ModularForm.slash_neg_one]
    ext τ; change ((-1 : ℂ) ^ (w : ℤ)) * W.F τ = -W.F τ
    rw [zpow_natCast, hw_odd.neg_one_pow, neg_one_mul]
  let A := mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) ((diamondOp (w : ℤ) (-1) W.F).mul (W.F.pow 11)))
    (mul_pow_eleven_qExpansion_mem (diamondOp (w : ℤ) (-1) W.F) W.F (W.hFa_q (-1)) W.hF_q)
  let Bw := mfPow12DivDelta hmN w W.F W.hF_q
  have hB0 : Bw ≠ 0 := mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0
  have hA_eq : A = -Bw := by
    apply Subtype.ext; apply Subtype.ext; refine ext_ofQuotient_split fun τ ↦ ?_
    have hAτ : A.1.1 (ofQuotient (Quotient.mk _ τ)) =
        (((diamondOp (w : ℤ) (-1) W.F τ * W.F τ ^ 11) * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) : ℂ) : OnePoint ℂ) := by
      dsimp only [A]; rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have hBτ : Bw.1.1 (ofQuotient (Quotient.mk _ τ)) =
        ((W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) : ℂ) : OnePoint ℂ) := by
      dsimp only [Bw]; rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
    have hnegτ : (-Bw).1.1 (ofQuotient (Quotient.mk _ τ)) =
        ((-(W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))) : ℂ) : OnePoint ℂ) := by
      change (-Bw.1.1) (ofQuotient (Quotient.mk _ τ)) = _
      exact MeromorphicFunction.neg_apply_of_eq_coe hBτ
    rw [hAτ, hnegτ, congrFun hdiam τ]; congr 1; ring
  change A / Bw = -1; rw [hA_eq, neg_div, div_self hB0]

lemma σ_act_neg_one {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (hw_odd : Odd w) (W : BaseCuspWeightForm B pe w)
    (x : LOneK (pe * m) m (dvd_mul_left m pe)) : σ_act W (-1) x = -x := by
  rw [σ_act, gActionLOneK_neg_one, baseCocycle_neg_one hw_odd W, mul_neg_one]

/-- Scalar map `B.RLoc →+* A_inf_inv B pe` from the structure morphism `j_inf ≫ (yMid ↘ Spec B.RLoc)`. -/
def rLocToAInfInv (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    B.RLoc →+* A_inf_inv B pe :=
  (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).hom.hom.comp
    (((j_inf B pe ≫ (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc))).appTop).hom.comp
      (Scheme.ΓSpecIso (.of B.RLoc)).inv.hom)

lemma infInvToAInf_rLocToAInfInv (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe]
    (c : B.RLoc) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    (infInvToAInf B pe (rLocToAInfInv B pe c) : LOneK (pe * m) m hmN) = algebraMap B.RLoc _ c := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  let _ := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) (T_inf B hmN).property.2
  have hsp : Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫ j_inf B pe =
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yMidProj B hmN := by
    have h1 : Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫ j_inf B pe =
        ((eInfSpecIso B hmN).hom ≫
          AffineInvariantQuotient.projection Γ(yZero B hmN, (T_inf B hmN).val) (ZMod (pe * m))ˣ) ≫
          chartι (yZeroAut B hmN) (T_inf B hmN) := by
      dsimp only [infInvToAInf, j_inf]
      rw [← specMap_eInfRing B hmN, AffineInvariantQuotient.projection_def, ← Spec.map_comp]; rfl
    rw [h1, Category.assoc, ← fromSpec_projection (hasInvariantAffineCover_yZero B hmN) (T_inf B hmN),
      ← Category.assoc, eInfSpecIso_hom_fromSpec B hmN]; rfl
  have hcomp : Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫ j_inf B pe ≫
        (yMid B hmN ↘ Spec (.of B.RLoc)) =
      Spec.map (CommRingCat.ofHom (algebraMap B.RLoc
        (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)))) := by
    rw [← Category.assoc, hsp, Category.assoc, yMidProj_over B hmN,
      projectiveLineNormalization.ιInfinity_over B.RLoc (jUnit hmN)]
  have hspec_eval : ∀ {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] (f : A₁ →+* A₂) (x : A₁),
      (Scheme.ΓSpecIso (.of A₂)).hom ((Spec.map (CommRingCat.ofHom f)).appTop
        ((Scheme.ΓSpecIso (.of A₁)).inv x)) = f x := fun f x ↦ by
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
    have h2 := congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of _ ↦ g x)
      (by rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id] :
        (Scheme.ΓSpecIso (.of _)).inv ≫ (Spec.map (CommRingCat.ofHom f)).appTop ≫
          (Scheme.ΓSpecIso (.of _)).hom = CommRingCat.ofHom f)
    exact h2
  have h1 := congrArg (fun f : Spec (.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) ⟶
      Spec (.of B.RLoc) ↦ (Scheme.ΓSpecIso _).hom (f.appTop ((Scheme.ΓSpecIso (.of B.RLoc)).inv c))) hcomp
  have hL : (Scheme.ΓSpecIso _).hom ((Spec.map (CommRingCat.ofHom (infInvToAInf B pe)) ≫
      j_inf B pe ≫ (yMid B hmN ↘ Spec (.of B.RLoc))).appTop ((Scheme.ΓSpecIso (.of B.RLoc)).inv c)) =
      infInvToAInf B pe (rLocToAInfInv B pe c) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hr : (j_inf B pe ≫ (yMid B hmN ↘ Spec (.of B.RLoc))).appTop ((Scheme.ΓSpecIso (.of B.RLoc)).inv c) =
        (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv (rLocToAInfInv B pe c) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).hom_inv_id _).symm
    rw [hr]; exact hspec_eval (infInvToAInf B pe) (rLocToAInfInv B pe c)
  have hring : infInvToAInf B pe (rLocToAInfInv B pe c) = algebraMap B.RLoc _ c :=
    hL.symm.trans (h1.trans (hspec_eval (algebraMap B.RLoc _) c))
  rw [hring]; rfl

end InfSplitBase

end Lib.HilbertModularForms.Silliman.DegreeOne
