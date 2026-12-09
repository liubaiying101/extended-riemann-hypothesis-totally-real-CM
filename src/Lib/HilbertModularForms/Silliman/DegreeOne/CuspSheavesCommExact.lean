module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommCompat
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommInf
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistFLF
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommGlue
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Exact FLF-Normal-Form Compatibility Lemmas and Master Diagram (`g = 1`)

Provides `let`-free, `HEq`-free FLF-normal-form equations (`tensorPowℒMidℰ₀Iso_hom_eqF`,
`ρ_chart_inf_eqF`, `colimTwistIso_pi_rightF`) and the abstract diagram lemma `twist_comm_master`
used to prove `tensorPow_φ_loc_comm` in `CuspSheavesCommGOne`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ExactCompat

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo
  ChartBundle.crFin ChartBundle.crInf ChartBundle.crOv ChartBundle.openFin ChartBundle.openInf

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem ℱ₀_eq_pf (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    ℱ₀ B W = (Scheme.Modules.pushforward (mkChartBundle B pe).isoY0.inv).obj
      (chartGlueDataW B W).glued := rfl

theorem ℰ₀_eq_pf (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    ℰ₀ B W = (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).obj (ℱ₀ B W) := rfl

theorem ℰ₀_eq_pf2 (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    ℰ₀ B W = (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).obj
      ((Scheme.Modules.pushforward (mkChartBundle B pe).isoY0.inv).obj
        (chartGlueDataW B W).glued) :=
  (ℰ₀_eq_pf B W).trans
    (congrArg (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).obj (ℱ₀_eq_pf B W))

private lemma wrap_whisker_eqToHom {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D : C} {g g' : A ⊗ B ⟶ D} (h : g = g') :
    g = (A ◁ eqToHom (rfl : B = B)) ≫ g' ≫ eqToHom (rfl : D = D) := by
  rw [eqToHom_refl, eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id, h]

private lemma whiskerLeft_eqToHom_comp_eq {C : Type*} [Category* C] [MonoidalCategory C]
    (A B : C) {D : C} (g : A ⊗ B ⟶ D) :
    g = (A ◁ eqToHom (rfl : B = B)) ≫ g := by
  rw [eqToHom_refl, whiskerLeft_id, Category.id_comp]

private lemma eqToHom_refl_comp_eq {C : Type*} [Category* C] {A B : C} (g : A ⟶ B) :
    g = eqToHom (rfl : A = A) ≫ g := by
  rw [eqToHom_refl, Category.id_comp]

private lemma chart_shift_comm {X : Scheme.{0}} {E L M₁ M₂ Q : X.Modules}
    (p_tw : E ⟶ L) (e_triv : L ⟶ 𝟙_ X.Modules) (e_can : E ⟶ 𝟙_ X.Modules)
    (he_can : p_tw ≫ e_triv = e_can)
    (φ₁ : M₁ ⟶ Q) (φ₂ : M₂ ⟶ Q) (φ_inf : L ⊗ M₁ ⟶ M₂)
    (hφ_comp : φ_inf ≫ φ₂ = (e_triv ▷ M₁) ≫ (λ_ M₁).hom ≫ φ₁) :
    ((p_tw ▷ M₁) ≫ φ_inf) ≫ φ₂ =
      (E ◁ φ₁) ≫ (e_can ▷ Q) ≫ (λ_ Q).hom := by
  rw [← he_can, Category.assoc, hφ_comp, ← MonoidalCategory.leftUnitor_naturality φ₁,
    ← Category.assoc (e_triv ▷ _), ← Category.assoc (p_tw ▷ _),
    ← comp_whiskerRight_assoc, whisker_exchange_assoc, Category.assoc]

theorem tensorPowℒMidℰ₀Iso_hom_eqF {pe w q : ℕ} [NeZero pe]
    (B : RLocCyclotomicBridge p hm hcop E)
    (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    (tensorPowℒMidℰ₀IsoF B W W' haFin haInf).hom =
      (((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
          (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q)).obj ◁
          eqToHom (ℰ₀_eq_pf B W)) ≫
        ((pfTensorLeftIso (yMidProj B (dvd_mul_left m pe))
          ((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
            (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q))).hom.app (ℱ₀ B W) ≫
          (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).map
            (((e_mid_inf B pe q).hom.hom ▷ ℱ₀ B W) ≫
              (((FiniteLocallyFreeSheaf.pullback (yZeroProj B (dvd_mul_left m pe))).obj
                  ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj
                    (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)))).obj ◁
                eqToHom (ℱ₀_eq_pf B W)) ≫
              (pfTensorLeftIso (mkChartBundle B pe).isoY0.inv
                ((FiniteLocallyFreeSheaf.pullback (yZeroProj B (dvd_mul_left m pe))).obj
                  ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj
                    (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ))))).hom.app
                  (chartGlueDataW B W).glued ≫
              (Scheme.Modules.pushforward (mkChartBundle B pe).isoY0.inv).map
                (((e_C_inf B pe q).hom ▷ (chartGlueDataW B W).glued) ≫
                  (colimTwistIso B W W' haFin haInf).hom))) ≫
        eqToHom (ℰ₀_eq_pf2 B W').symm :=
  wrap_whisker_eqToHom
    ((tensorPowℒMidℰ₀Iso_hom_eq B W W' haFin haInf).trans <|
      congrArg (fun u ↦
        (pfTensorLeftIso (yMidProj B (dvd_mul_left m pe))
          ((InvertibleSheaf.toFiniteLocallyFree (yMid B (dvd_mul_left m pe))).obj
            (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q))).hom.app (ℱ₀ B W) ≫
        (Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).map
          (((e_mid_inf B pe q).hom.hom ▷ ℱ₀ B W) ≫ u))
        (whiskerLeft_eqToHom_comp_eq _ (ℱ₀ B W) _))

theorem ρ_chart_inf_eqF {pe w : ℕ} [NeZero pe]
    (B : RLocCyclotomicBridge p hm hcop E) (W : BaseCuspWeightForm B pe w) :
    ρ_chart_inf B W =
      eqToHom (ℰ₀_eq_pf2 B W) ≫
        ((Scheme.Modules.pushforward (yMidProj B (dvd_mul_left m pe))).map
            ((Scheme.Modules.pushforward (mkChartBundle B pe).isoY0.inv).map
                ((chartGlueDataW B W).π .right :
                  (chartGlueDataW B W).glued ⟶
                  (Scheme.Modules.pushforward (X := Spec (.of (mkChartBundle B pe).A_inf))
                    (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
                      (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)).obj
                    ((chartGlueDataW B W).obj .right)) ≫
              (Scheme.Modules.pushforwardComp (X := Spec (.of (mkChartBundle B pe).A_inf))
                (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
                  (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)
                (mkChartBundle B pe).isoY0.inv).hom.app ((chartGlueDataW B W).obj .right)) ≫
          (Scheme.Modules.pushforwardComp (X := Spec (.of (mkChartBundle B pe).A_inf))
            ((colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
                (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right :
                Spec (.of (mkChartBundle B pe).A_inf) ⟶ _) ≫
              (mkChartBundle B pe).isoY0.inv)
            (yMidProj B (dvd_mul_left m pe))).hom.app ((chartGlueDataW B W).obj .right) ≫
          (Scheme.Modules.pushforwardCongr (X := Spec (.of (mkChartBundle B pe).A_inf))
            ((π_inf_mid_eq B pe).trans
              (Category.assoc (W := Spec (.of (mkChartBundle B pe).A_inf))
                (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
                  (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)
                (mkChartBundle B pe).isoY0.inv
                (yMidProj B (dvd_mul_left m pe))).symm).symm).hom.app
            ((chartGlueDataW B W).obj .right)) :=
  (eqToHom_refl_comp_eq (ρ_chart_inf B W)).trans <|
    congrArg (eqToHom (ℰ₀_eq_pf2 B W) ≫ ·) (by dsimp only [ρ_chart_inf, ℰ₀, ℱ₀, π_inf_mid])

theorem colimTwistIso_pi_rightF {pe q : ℕ} [NeZero pe]
    (B : RLocCyclotomicBridge p hm hcop E) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (r : Fin (m_per B pe)) :
    @CategoryStruct.comp
      (colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
        (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf)))).Modules _
      ((Scheme.Modules.pullback
          (X := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
            (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
          (νColim B (pe := pe))).obj
        (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj ⊗
        (chartGlueDataW B (W_r B (Or.inl hpe) r)).glued)
      (chartGlueDataW B (W_qr B (Or.inl hpe) q r)).glued
      ((Scheme.Modules.pushforward (X := Spec (.of (mkChartBundle B pe).A_inf))
          (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
            (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)).obj
        ((chartGlueDataW B (W_qr B (Or.inl hpe) q r)).obj .right))
      (colimTwistIso B (W_r B (Or.inl hpe) r) (W_qr B (Or.inl hpe) q r)
        (W_qr_aFin B (Or.inl hpe) q r) (W_qr_aInf B (Or.inl hpe) q r)).hom
      ((chartGlueDataW B (W_qr B (Or.inl hpe) q r)).π .right) =
    (Scheme.Modules.pullbackPushforwardAdjunction (X := Spec (.of (mkChartBundle B pe).A_inf))
        (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
          (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)).homEquiv _ _
      (Functor.OplaxMonoidal.δ
          (Scheme.Modules.pullback (X := Spec (.of (mkChartBundle B pe).A_inf))
            (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
              (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right))
          ((Scheme.Modules.pullback
              (X := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
                (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
              (νColim B (pe := pe))).obj
            (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj)
          (chartGlueDataW B (W_r B (Or.inl hpe) r)).glued ≫
        (((Scheme.Modules.pullbackComp (X := Spec (.of (mkChartBundle B pe).A_inf))
            (Y := colimit (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
              (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))))
            (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
              (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)
            (νColim B (pe := pe))).app
            (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj).hom ⊗ₘ
          ((Scheme.Modules.pullbackPushforwardAdjunction (X := Spec (.of (mkChartBundle B pe).A_inf))
            (colimit.ι (span (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rFin))
              (Spec.map (CommRingCat.ofHom (mkChartBundle B pe).rInf))) .right)).homEquiv
            (chartGlueDataW B (W_r B (Or.inl hpe) r)).glued
            ((chartGlueDataW B (W_r B (Or.inl hpe) r)).obj .right)).symm
            ((chartGlueDataW B (W_r B (Or.inl hpe) r)).π .right)) ≫
        φ_inf_chart B hpe r) := by
  refine (colimTwistIso_pi_right (q := q) B hpe r).trans ?_
  dsimp only

theorem twist_comm_master {X C Y0 Y Z : Scheme.{0}}
    (colι : X ⟶ C) (e0 : C ⟶ Y0) (πMid : Y0 ⟶ Y)
    (π : X ⟶ Y) (hπ : π = colι ≫ e0 ≫ πMid)
    (i_col : Z ⟶ X)
    (E_Y : FiniteLocallyFreeSheaf Y) (E_y0 : FiniteLocallyFreeSheaf Y0)
    (L_C : C.Modules) (L_X : X.Modules)
    (e_mid : (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y ≅ E_y0)
    (e_C : ((FiniteLocallyFreeSheaf.pullback e0).obj E_y0).obj ≅ L_C)
    (e_col : (Scheme.Modules.pullback colι).obj L_C ≅ L_X)
    (D D' : C.Modules) (D_X D'_X : X.Modules) (M_f : Z.Modules)
    (πD : D ⟶ (Scheme.Modules.pushforward colι).obj D_X)
    (πD' : D' ⟶ (Scheme.Modules.pushforward colι).obj D'_X)
    (FM : Y0.Modules) (hFM : FM = (Scheme.Modules.pushforward e0).obj D)
    (P₁ P₂ : Y.Modules)
    (hP₁ : P₁ = (Scheme.Modules.pushforward πMid).obj FM)
    (hP₂ : P₂ = (Scheme.Modules.pushforward πMid).obj ((Scheme.Modules.pushforward e0).obj D'))
    (tw_C : L_C ⊗ D ⟶ D') (tw_X : L_X ⊗ D_X ⟶ D'_X)
    (htw : tw_C ≫ πD' = (Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv _ _
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback colι) L_C D ≫
        (e_col.hom ⊗ₘ ((Scheme.Modules.pullbackPushforwardAdjunction colι).homEquiv D D_X).symm πD) ≫
        tw_X))
    (t_hom : E_Y.obj ⊗ P₁ ⟶ P₂)
    (ht_hom : t_hom =
      (E_Y.obj ◁ eqToHom hP₁) ≫
        ((pfTensorLeftIso πMid E_Y).hom.app FM ≫
          (Scheme.Modules.pushforward πMid).map
            ((e_mid.hom.hom ▷ FM) ≫
              (E_y0.obj ◁ eqToHom hFM) ≫
              (pfTensorLeftIso e0 E_y0).hom.app D ≫
              (Scheme.Modules.pushforward e0).map ((e_C.hom ▷ D) ≫ tw_C))) ≫
        eqToHom hP₂.symm)
    (ρW : P₁ ⟶ (Scheme.Modules.pushforward π).obj D_X)
    (hρW : ρW =
      eqToHom (hP₁.trans (congrArg (Scheme.Modules.pushforward πMid).obj hFM)) ≫
        ((Scheme.Modules.pushforward πMid).map
            ((Scheme.Modules.pushforward e0).map πD ≫
              (Scheme.Modules.pushforwardComp colι e0).hom.app D_X) ≫
          (Scheme.Modules.pushforwardComp (colι ≫ e0) πMid).hom.app D_X ≫
          (Scheme.Modules.pushforwardCongr (hπ.trans (Category.assoc colι e0 πMid).symm).symm).hom.app D_X))
    (ρW' : P₂ ⟶ (Scheme.Modules.pushforward π).obj D'_X)
    (hρW' : ρW' =
      eqToHom hP₂ ≫
        ((Scheme.Modules.pushforward πMid).map
            ((Scheme.Modules.pushforward e0).map πD' ≫
              (Scheme.Modules.pushforwardComp colι e0).hom.app D'_X) ≫
          (Scheme.Modules.pushforwardComp (colι ≫ e0) πMid).hom.app D'_X ≫
          (Scheme.Modules.pushforwardCongr (hπ.trans (Category.assoc colι e0 πMid).symm).symm).hom.app D'_X))
    (p_tw : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ⟶ L_X)
    (hp_tw :
      eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E_Y).obj)
          (hπ.trans (Category.assoc colι e0 πMid).symm)) ≫
        ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
          ((FiniteLocallyFreeSheaf.pullbackComp (colι ≫ e0) πMid).app E_Y)).inv ≫
        ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
          ((FiniteLocallyFreeSheaf.pullbackComp colι e0).app
            ((FiniteLocallyFreeSheaf.pullback πMid).obj E_Y))).inv ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι
          ((FiniteLocallyFreeSheaf.pullback e0).obj
            ((FiniteLocallyFreeSheaf.pullback πMid).obj E_Y))) ≫
        (Scheme.Modules.pullback colι).map
          (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom) ≫
        e_col.hom = p_tw)
    (e_triv : L_X ⟶ 𝟙_ X.Modules)
    (e_can : ((FiniteLocallyFreeSheaf.pullback π).obj E_Y).obj ≅ 𝟙_ X.Modules)
    (he_can : p_tw ≫ e_triv = e_can.hom)
    (φ₁ : D_X ⟶ (Scheme.Modules.pushforward i_col).obj M_f)
    (φ₂ : D'_X ⟶ (Scheme.Modules.pushforward i_col).obj M_f)
    (hφ_comp : tw_X ≫ φ₂ = (e_triv ▷ D_X) ≫ (λ_ D_X).hom ≫ φ₁)
    (Q : Y.Modules)
    (hQ : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward i_col).obj M_f) ⟶ Q)
    (t_Q : E_Y.obj ⊗ Q ⟶ Q)
    (hsq : (pfTensorLeftIso π E_Y).hom.app ((Scheme.Modules.pushforward i_col).obj M_f) ≫
      (Scheme.Modules.pushforward π).map
        ((e_can.hom ▷ (Scheme.Modules.pushforward i_col).obj M_f) ≫ (λ_ _).hom) ≫ hQ =
      (E_Y.obj ◁ hQ) ≫ t_Q)
    (Φ₁ : P₁ ⟶ Q) (hΦ₁ : Φ₁ = ρW ≫ (Scheme.Modules.pushforward π).map φ₁ ≫ hQ)
    (Φ₂ : P₂ ⟶ Q) (hΦ₂ : Φ₂ = ρW' ≫ (Scheme.Modules.pushforward π).map φ₂ ≫ hQ) :
    t_hom ≫ Φ₂ = (E_Y.obj ◁ Φ₁) ≫ t_Q := by
  have ht : t_hom ≫ ρW' =
      (E_Y.obj ◁ ρW) ≫ (pfTensorLeftIso π E_Y).hom.app D_X ≫
        (Scheme.Modules.pushforward π).map ((p_tw ▷ D_X) ≫ tw_X) := by
    subst hπ; subst hFM; subst hP₁; subst hP₂; subst ht_hom; subst hρW; subst hρW'; subst hp_tw
    simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact (Category.assoc _ _ _).trans
      (pfTensorLeftIso_colim_twist_step colι e0 πMid E_Y E_y0 L_C L_X e_mid e_C e_col
        D D' D_X D'_X πD πD' tw_C tw_X htw)
  rw [hΦ₁, hΦ₂]
  exact chart_comm_abstract π i_col E_Y D_X D'_X M_f P₁ P₂ ρW ρW' t_hom φ₁ φ₂ e_can
    ((p_tw ▷ D_X) ≫ tw_X) ht (chart_shift_comm p_tw e_triv e_can.hom he_can φ₁ φ₂ tw_X hφ_comp)
    Q hQ t_Q hsq

end ExactCompat

end Lib.HilbertModularForms.Silliman.DegreeOne
