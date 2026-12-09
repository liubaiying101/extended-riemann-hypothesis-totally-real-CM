module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommChart
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommGlue
import Mathlib.Tactic.Lemma

/-!
# Clean-Context Compatibility Lemmas for `CuspSheavesCommGOne` (`g = 1`)

Isolates `hπ_sq_inf`, `e_can_inf`, `e_can_inf_sq_comm`, and `tensorPowℒMidℰ₀Iso_hom_eq` with only
the minimal `ChartBundle` instances (`crFin`, `crInf`, `crOv`, `openFin`, `openInf`) in scope,
preventing typeclass/definitional blowup in `CuspSheavesCommGOne`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CleanContextCompat

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma pfTensorLeftIso_triv_sq_of_pullbackTwist {R S₁ S₂ S₃ : Type} [CommRing R]
    [CommRing S₁] [CommRing S₂] [CommRing S₃] {Y W : Scheme.{0}} (n : ℕ)
    (q_mor : Spec (.of S₁) ⟶ Spec (.of S₃)) (i_col : Spec (.of S₁) ⟶ Spec (.of S₂))
    (i_bdry : Spec (.of S₃) ⟶ Y) (π_inf : Spec (.of S₂) ⟶ Y)
    (ν_inf : Spec (.of S₂) ⟶ projectiveLine R) (p_b : Spec (.of S₃) ⟶ projectiveLine R)
    (g : Y ⟶ W) (f : projectiveLine R ⟶ W)
    (hsq_i : i_col ≫ π_inf = q_mor ≫ i_bdry)
    (hsq_inf : π_inf ≫ g = ν_inf ≫ f)
    (hsq_b : i_bdry ≫ g = p_b ≫ f)
    (hUZ : i_col ≫ ν_inf = q_mor ≫ p_b)
    (hpre_inf : ν_inf ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 1) = ⊤)
    (hpre_b : p_b ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 1) = ⊤)
    (E : FiniteLocallyFreeSheaf Y) (M : W.Modules)
    (e1 : E.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ (𝒪_proj1 R (n : ℤ)).obj)
    (M_U : (Spec (.of S₁)).Modules) (M_V : (Spec (.of S₃)).Modules)
    (e_qM : (Scheme.Modules.pushforward q_mor).obj M_U ⟶ M_V) :
    let e_inf := pullbackTwistIso π_inf ν_inf g f hsq_inf E M _ e1 e2 ≪≫
      trivializeChartGen R S₂ n ν_inf hpre_inf
    let e_b := pullbackTwistIso i_bdry p_b g f hsq_b E M _ e1 e2 ≪≫
      trivializeChartGen R S₃ n p_b hpre_b
    let e_full : (Scheme.Modules.pushforward π_inf).obj ((Scheme.Modules.pushforward i_col).obj M_U) ⟶
        (Scheme.Modules.pushforward i_bdry).obj M_V :=
      (Scheme.Modules.pushforwardComp i_col π_inf).hom.app M_U ≫
        (Scheme.Modules.pushforwardCongr hsq_i).hom.app M_U ≫
        (Scheme.Modules.pushforwardComp q_mor i_bdry).inv.app M_U ≫
        (Scheme.Modules.pushforward i_bdry).map e_qM
    (pfTensorLeftIso π_inf E).hom.app ((Scheme.Modules.pushforward i_col).obj M_U) ≫
        (Scheme.Modules.pushforward π_inf).map
          ((e_inf.hom ▷ (Scheme.Modules.pushforward i_col).obj M_U) ≫
            (λ_ ((Scheme.Modules.pushforward i_col).obj M_U)).hom) ≫
        e_full =
      (E.obj ◁ e_full) ≫ (pfTensorLeftIso i_bdry E).hom.app M_V ≫
        (Scheme.Modules.pushforward i_bdry).map ((e_b.hom ▷ M_V) ≫ (λ_ M_V).hom) :=
  pfTensorLeftIso_triv_sq_comm q_mor i_col i_bdry π_inf hsq_i E M_U M_V e_qM _ _
    (e_can_triv_compat n q_mor i_col i_bdry π_inf ν_inf p_b g f hsq_i hsq_inf hsq_b hUZ
      hpre_inf hpre_b E M e1 e2)

lemma hπ_sq_inf (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
    let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let colι := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))) .right
    π_inf_mid B pe ≫ yMidVeroneseProj B hmN = (colι ≫ νColim B (pe := pe)) ≫
      ((projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
        (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B (pe * m)).D).inv ≫
        Proj.map (veroneseTGradedHom B (pe * m)) (irrelevant_le_map_veroneseTGradedHom B (pe * m))) := by
  intro hmN _ C_b _ _ _ _ _ colι
  dsimp only [π_inf_mid, νColim, colimIsoY0Inv, colimF]
  rw [Category.assoc, Category.assoc, yMidProj_comp_yMidVeroneseProj_eq B (dvd_mul_left m pe)]
  simp only [Category.assoc]; rfl

def p_tw_inf (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right; let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let E_q : FiniteLocallyFreeSheaf (yMid B hmN) :=
      (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    ((FiniteLocallyFreeSheaf.pullback (π_inf_mid B pe)).obj E_q).obj ≅
      (Scheme.Modules.pullback (colι ≫ ν_s)).obj (𝒪_proj1 B.RLoc (((vgMid B (pe * m)).D * q : ℕ) : ℤ)).obj :=
  let hmN := dvd_mul_left m pe; let _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
  let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
  let colι := colimit.ι F .right; let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
  let E_q : FiniteLocallyFreeSheaf (yMid B hmN) :=
    (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
  let f_proj := (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
    (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B (pe * m)).D).inv ≫
    Proj.map (veroneseTGradedHom B (pe * m)) (irrelevant_le_map_veroneseTGradedHom B (pe * m))
  let M_proj := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (vgMid B (pe * m)).T B.RLoc) (q : ℤ)
  pullbackTwistIso (π_inf_mid B pe) (colι ≫ ν_s) (yMidVeroneseProj B hmN) f_proj (hπ_sq_inf B pe)
    E_q M_proj _ (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 (N := pe * m) B q)

def e_can_inf (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe; let _ := C_b.crInf
    let E_q : FiniteLocallyFreeSheaf (yMid B hmN) :=
      (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    ((FiniteLocallyFreeSheaf.pullback (π_inf_mid B pe)).obj E_q).obj ≅ 𝟙_ (Spec (.of C_b.A_inf)).Modules :=
  let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
  let colι := colimit.ι F .right; let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
  p_tw_inf B pe q ≪≫ trivializeChartGen B.RLoc C_b.A_inf ((vgMid B (pe * m)).D * q) (colι ≫ ν_s)
    (preimage_colimit_ι_comp_νColim B (pe := pe)).2.1

lemma e_can_inf_sq_comm {pe q : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    let hmN := dvd_mul_left m pe
    let E_q : FiniteLocallyFreeSheaf (yMid B hmN) :=
      (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    (pfTensorLeftIso (π_inf_mid B pe) E_q).hom.app
        ((Scheme.Modules.pushforward (i_col_full C hcop_pe)).obj (M_full B pe)) ≫
      (Scheme.Modules.pushforward (π_inf_mid B pe)).map
        (((e_can_inf B pe q).hom ▷
            (Scheme.Modules.pushforward (i_col_full C hcop_pe)).obj (M_full B pe)) ≫
          (λ_ _).hom) ≫
      (e_full_to_𝒬 C hcop_pe hpe).hom =
      (E_q.obj ◁ (e_full_to_𝒬 C hcop_pe hpe).hom) ≫ (tensorPow𝒬LocIso C hcop_pe q).hom := by
  intro hmN E_q
  let _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
  let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let colι := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
    (Spec.map (CommRingCat.ofHom C_b.rInf))) .right
  let f_proj := (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
    (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B (pe * m)).D).inv ≫
    Proj.map (veroneseTGradedHom B (pe * m)) (irrelevant_le_map_veroneseTGradedHom B (pe * m))
  let M_proj := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (vgMid B (pe * m)).T B.RLoc) (q : ℤ)
  have hsq := pfTensorLeftIso_triv_sq_of_pullbackTwist ((vgMid B (pe * m)).D * q)
    (q_bdry B pe) (i_col_full C hcop_pe) (iBdry C hcop_pe)
    (π_inf_mid B pe) (colι ≫ νColim B (pe := pe)) (p_bdry B pe) (yMidVeroneseProj B hmN) f_proj
    (i_col_full_comp_π_inf_mid C hcop_pe hpe) (hπ_sq_inf B pe)
    (iBdry_comp_yMidVeroneseProj C hcop_pe) (i_full_comp_colimInf_eq C hcop_pe hpe).2
    (preimage_colimit_ι_comp_νColim B (pe := pe)).2.1 (hpre_p_bdry B pe) E_q M_proj
    (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 (N := pe * m) B q)
    (M_full B pe) (M_bdry B pe) (e_qM B pe).hom
  have htQ : (tensorPow𝒬LocIso C hcop_pe q).hom =
      (pfTensorLeftIso (iBdry C hcop_pe) E_q).hom.app (M_bdry B pe) ≫
        (Scheme.Modules.pushforward (iBdry C hcop_pe)).map
          (((e_can_bdry C hcop_pe q).hom ▷ (M_bdry B pe)) ≫ (λ_ (M_bdry B pe)).hom) :=
    pfTensorLeftIsoTriv_hom (iBdry C hcop_pe) E_q (M_bdry B pe) (e_can_bdry C hcop_pe q)
  have he_full : (e_full_to_𝒬 C hcop_pe hpe).hom =
      (Scheme.Modules.pushforwardComp (i_col_full C hcop_pe) (π_inf_mid B pe)).hom.app (M_full B pe) ≫
        (Scheme.Modules.pushforwardCongr (i_col_full_comp_π_inf_mid C hcop_pe hpe)).hom.app (M_full B pe) ≫
        (Scheme.Modules.pushforwardComp (q_bdry B pe) (iBdry C hcop_pe)).inv.app (M_full B pe) ≫
        (Scheme.Modules.pushforward (iBdry C hcop_pe)).map (e_qM B pe).hom := rfl
  rw [htQ, he_full]
  exact hsq

private lemma pfTensor_trans_map_hom {X Y : Scheme.{0}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    {L M N : X.Modules} (e1 : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ≅ L)
    (e2 : L ⊗ M ≅ N) :
    ((pfTensorLeftIso f E).app M ≪≫
      (Scheme.Modules.pushforward f).mapIso ((e1 ⊗ᵢ Iso.refl M) ≪≫ e2)).hom =
      (pfTensorLeftIso f E).hom.app M ≫
        (Scheme.Modules.pushforward f).map ((e1.hom ▷ M) ≫ e2.hom) := by
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, tensorHom_id]

private lemma iso_trans_map_hom₂ {X Y : Scheme.{0}} (f : X ⟶ Y)
    {L₀ E_obj FM : Y.Modules} {E_pull L M N : X.Modules}
    (e0 : L₀ ≅ E_obj) (e_pf : E_obj ⊗ FM ≅ (Scheme.Modules.pushforward f).obj (E_pull ⊗ M))
    (e1 : E_pull ≅ L) (e2 : L ⊗ M ≅ N) :
    ((e0 ⊗ᵢ Iso.refl FM) ≪≫ e_pf ≪≫
      (Scheme.Modules.pushforward f).mapIso ((e1 ⊗ᵢ Iso.refl M) ≪≫ e2)).hom =
      (e0.hom ▷ FM) ≫ e_pf.hom ≫
        (Scheme.Modules.pushforward f).map ((e1.hom ▷ M) ≫ e2.hom) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, tensorHom_id]

lemma e_can_inf_hom (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right; let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    (p_tw_inf B pe q).hom ≫ (trivializeChartGen B.RLoc C_b.A_inf ((vgMid B (pe * m)).D * q)
      (colι ≫ ν_s) (preimage_colimit_ι_comp_νColim B (pe := pe)).2.1).hom = (e_can_inf B pe q).hom :=
  (Iso.trans_hom (p_tw_inf B pe q) _).symm

private lemma e_tot_congr {X C Y0 Y Z W : Scheme.{0}}
    (colι : X ⟶ C) (e0 : C ⟶ Y0) (πMid : Y0 ⟶ Y) (ν0 : Y0 ⟶ Z) (g : Y ⟶ W) (f : Z ⟶ W)
    (π : X ⟶ Y) (hπ : π = colι ≫ e0 ≫ πMid) (νC : C ⟶ Z) (hνC : νC = e0 ≫ ν0)
    (hY0 : πMid ≫ g = ν0 ≫ f) (hX : π ≫ g = (colι ≫ νC) ≫ f)
    (E_Y : FiniteLocallyFreeSheaf Y) (E₀ : FiniteLocallyFreeSheaf Z) (M : W.Modules)
    (e1 : E_Y.obj ≅ (Scheme.Modules.pullback g).obj M) (e2 : (Scheme.Modules.pullback f).obj M ≅ E₀.obj)
    (e_y0_tw : ((FiniteLocallyFreeSheaf.pullback πMid).obj E_Y).obj ≅ (Scheme.Modules.pullback ν0).obj E₀.obj)
    (he_y0_tw : e_y0_tw = pullbackTwistIso πMid ν0 g f hY0 E_Y M E₀.obj e1 e2)
    (e_mid : (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y ≅ (FiniteLocallyFreeSheaf.pullback ν0).obj E₀)
    (he_mid : e_mid = (Scheme.Modules.isFiniteLocallyFree Y0).ι.preimageIso
      (e_y0_tw ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν0 E₀).symm))
    (e_C : ((FiniteLocallyFreeSheaf.pullback e0).obj ((FiniteLocallyFreeSheaf.pullback ν0).obj E₀)).obj ≅
      (Scheme.Modules.pullback νC).obj E₀.obj)
    (he_C : HEq e_C
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e0 ((FiniteLocallyFreeSheaf.pullback ν0).obj E₀)) ≪≫
        (Scheme.Modules.pullback e0).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ν0 E₀)) ≪≫
        (Scheme.Modules.pullbackComp e0 ν0).app E₀.obj)) :
    let E_1 := (FiniteLocallyFreeSheaf.pullback πMid).obj E_Y
    let E_2 := (FiniteLocallyFreeSheaf.pullback e0).obj E_1
    let κ_1 := ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((FiniteLocallyFreeSheaf.pullbackComp colι e0).app E_1)).inv
    let κ_2 := ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((FiniteLocallyFreeSheaf.pullbackComp (colι ≫ e0) πMid).app E_Y)).inv
    eqToHom (congrArg (fun k ↦ ((FiniteLocallyFreeSheaf.pullback k).obj E_Y).obj)
        (hπ.trans (Category.assoc colι e0 πMid).symm)) ≫
      κ_2 ≫ κ_1 ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι E_2) ≫
      (Scheme.Modules.pullback colι).map (((FiniteLocallyFreeSheaf.pullback e0).map e_mid.hom).hom ≫ e_C.hom) ≫
      ((Scheme.Modules.pullbackComp colι νC).app E₀.obj).hom =
      (pullbackTwistIso π (colι ≫ νC) g f hX E_Y M E₀.obj e1 e2).hom := by
  subst hπ; subst hνC; subst he_y0_tw; subst he_mid; cases he_C
  simpa using e_tot_eq_pullbackTwistIso colι e0 πMid ν0 g f hY0 E_Y E₀ M e1 e2

lemma π_inf_mid_eq (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right
    let e0 : colimit F ⟶ yZero B (dvd_mul_left m pe) := C_b.isoY0.inv
    π_inf_mid B pe = colι ≫ e0 ≫ yMidProj B (dvd_mul_left m pe) := rfl

lemma νColim_eq (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let e0 : colimit F ⟶ yZero B (dvd_mul_left m pe) := C_b.isoY0.inv
    ν_s = e0 ≫ yZeroProj B (dvd_mul_left m pe) := rfl

def e_mid_inf (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let n := (vgMid B (pe * m)).D * q
    let E_q := (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
    (FiniteLocallyFreeSheaf.pullback (yMidProj B hmN)).obj E_q ≅
      (FiniteLocallyFreeSheaf.pullback (yZeroProj B hmN)).obj E₀ :=
  let hmN := dvd_mul_left m pe; let n := (vgMid B (pe * m)).D * q
  let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
  (Scheme.Modules.isFiniteLocallyFree (yZero B hmN)).ι.preimageIso
    (yMidProjPullbackTensorPowIso B hmN q ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E₀).symm)

def e_C_inf (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let e0 : colimit F ⟶ yZero B hmN := C_b.isoY0.inv
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe); let n := (vgMid B (pe * m)).D * q
    let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
    ((FiniteLocallyFreeSheaf.pullback e0).obj
      ((FiniteLocallyFreeSheaf.pullback (yZeroProj B hmN)).obj E₀)).obj ≅
      (Scheme.Modules.pullback ν_s).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj :=
  let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; have _ := C_b.openFin; have _ := C_b.openInf
  let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
  let e0 : colimit F ⟶ yZero B hmN := C_b.isoY0.inv
  let n := (vgMid B (pe * m)).D * q
  let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
  let E_y0 := (FiniteLocallyFreeSheaf.pullback (yZeroProj B hmN)).obj E₀
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj e0 E_y0) ≪≫
    (Scheme.Modules.pullback e0).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E₀)) ≪≫
    (Scheme.Modules.pullbackComp e0 (yZeroProj B hmN)).app _

lemma tensorPowℒMidℰ₀Iso_hom_eq {pe w q : ℕ} [NeZero pe] (B : RLocCyclotomicBridge p hm hcop E)
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * ((vgMid B (pe * m)).D * q)))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * ((vgMid B (pe * m)).D * q)))) :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let e0 : colimit F ⟶ yZero B hmN := C_b.isoY0.inv
    let E_q := (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    let n := (vgMid B (pe * m)).D * q
    let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
    let E_y0 := (FiniteLocallyFreeSheaf.pullback (yZeroProj B hmN)).obj E₀
    (tensorPowℒMidℰ₀Iso B W W' haFin haInf).hom =
      (pfTensorLeftIso (yMidProj B hmN) E_q).hom.app (ℱ₀ B W) ≫
        (Scheme.Modules.pushforward (yMidProj B hmN)).map
          (((e_mid_inf B pe q).hom.hom ▷ ℱ₀ B W) ≫
            (pfTensorLeftIso e0 E_y0).hom.app (chartGlueDataW B W).glued ≫
            (Scheme.Modules.pushforward e0).map
              (((e_C_inf B pe q).hom ▷ (chartGlueDataW B W).glued) ≫
                (colimTwistIso B W W' haFin haInf).hom)) := by
  intro hmN C_b _ _ _ _ _ F e0 E_q n E₀ E_y0
  let e_ey0 : (Scheme.Modules.pullback (yZeroProj B hmN)).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj ≅ E_y0.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ E₀).symm
  have h1 : (tensorPowℒMidℰ₀Iso B W W' haFin haInf).hom =
      (pfTensorLeftIso (yMidProj B hmN) E_q).hom.app (ℱ₀ B W) ≫
        (Scheme.Modules.pushforward (yMidProj B hmN)).map
          (((yMidProjPullbackTensorPowIso B hmN q).hom ▷ ℱ₀ B W) ≫ (twistPullbackProj1Iso B W W' haFin haInf).hom) := by
    dsimp only [tensorPowℒMidℰ₀Iso]
    exact pfTensor_trans_map_hom (yMidProj B hmN) E_q
      (yMidProjPullbackTensorPowIso B hmN q) (twistPullbackProj1Iso B W W' haFin haInf)
  have h2 : (twistPullbackProj1Iso B W W' haFin haInf).hom =
      (e_ey0.hom ▷ ℱ₀ B W) ≫ (pfTensorLeftIso e0 E_y0).hom.app (chartGlueDataW B W).glued ≫
        (Scheme.Modules.pushforward e0).map
          (((e_C_inf B pe q).hom ▷ (chartGlueDataW B W).glued) ≫ (colimTwistIso B W W' haFin haInf).hom) := by
    dsimp only [twistPullbackProj1Iso, e_C_inf]
    exact iso_trans_map_hom₂ e0 e_ey0
      ((pfTensorLeftIso e0 E_y0).app (chartGlueDataW B W).glued) (e_C_inf B pe q) (colimTwistIso B W W' haFin haInf)
  have he_mid_eq : (e_mid_inf B pe q).hom.hom = (yMidProjPullbackTensorPowIso B hmN q).hom ≫ e_ey0.hom :=
    Functor.map_preimage (Scheme.Modules.isFiniteLocallyFree (yZero B hmN)).ι
      (yMidProjPullbackTensorPowIso B hmN q ≪≫ e_ey0).hom
  exact h1.trans <| congrArg ((pfTensorLeftIso (yMidProj B hmN) E_q).hom.app (ℱ₀ B W) ≫
      (Scheme.Modules.pushforward (yMidProj B hmN)).map ·) <|
    (congrArg (((yMidProjPullbackTensorPowIso B hmN q).hom ▷ ℱ₀ B W) ≫ ·) h2).trans <|
      (comp_whiskerRight_assoc (yMidProjPullbackTensorPowIso B hmN q).hom e_ey0.hom (ℱ₀ B W) _).symm.trans <|
        congrArg (· ▷ ℱ₀ B W ≫ _) he_mid_eq.symm

lemma e_tot_inf_eq (B : RLocCyclotomicBridge p hm hcop E) (pe q : ℕ) [NeZero pe] :
    let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv; have _ := C_b.openFin; have _ := C_b.openInf
    let F := span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))
    let colι := colimit.ι F .right; let e0 : colimit F ⟶ yZero B hmN := C_b.isoY0.inv
    let ν_s : colimit F ⟶ projectiveLine B.RLoc := νColim B (pe := pe)
    let E_q := (InvertibleSheaf.toFiniteLocallyFree (yMid B hmN)).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    let n := (vgMid B (pe * m)).D * q; let E_1 := (FiniteLocallyFreeSheaf.pullback (yMidProj B hmN)).obj E_q
    let E_2 := (FiniteLocallyFreeSheaf.pullback e0).obj E_1
    let κ_1 := ((Scheme.Modules.isFiniteLocallyFree (Spec (.of C_b.A_inf))).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp colι e0).app E_1)).inv
    let κ_2 := ((Scheme.Modules.isFiniteLocallyFree (Spec (.of C_b.A_inf))).ι.mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp (colι ≫ e0) (yMidProj B hmN)).app E_q)).inv
    eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E_q).obj)
        ((π_inf_mid_eq B pe).trans (Category.assoc colι e0 (yMidProj B hmN)).symm)) ≫
      κ_2 ≫ κ_1 ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj colι E_2) ≫
      (Scheme.Modules.pullback colι).map
        (((FiniteLocallyFreeSheaf.pullback e0).map (e_mid_inf B pe q).hom).hom ≫ (e_C_inf B pe q).hom) ≫
      ((Scheme.Modules.pullbackComp colι ν_s).app (𝒪_proj1 B.RLoc (n : ℤ)).obj).hom = (p_tw_inf B pe q).hom := by
  intro hmN C_b _ _ _ _ _ F colι e0 ν_s E_q n E_1 E_2 κ_1 κ_2
  let _ : NeZero (vgMid B (pe * m)).D := ⟨(vgMid B (pe * m)).hD.ne'⟩
  let f_proj := (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
    (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B (pe * m)).D).inv ≫
    Proj.map (veroneseTGradedHom B (pe * m)) (irrelevant_le_map_veroneseTGradedHom B (pe * m))
  let M_proj := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (vgMid B (pe * m)).T B.RLoc) (q : ℤ)
  let E₀ := (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
  have he_y0 : yMidProjPullbackTensorPowIso B hmN q =
      pullbackTwistIso (yMidProj B hmN) (yZeroProj B hmN) (yMidVeroneseProj B hmN) f_proj
        (yMidProj_comp_yMidVeroneseProj_eq B hmN) E_q M_proj _
        (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 (N := pe * m) B q) := by
    dsimp only [yMidProjPullbackTensorPowIso]
  have hp_tw : (p_tw_inf B pe q).hom =
      (pullbackTwistIso (π_inf_mid B pe) (colι ≫ ν_s) (yMidVeroneseProj B hmN) f_proj
        (hπ_sq_inf B pe) E_q M_proj _ (yMidTensorPowPullbackIso B hmN q)
        (twistingSheafPullbackToProj1 (N := pe * m) B q)).hom := by dsimp only [p_tw_inf]
  rw [hp_tw]
  exact e_tot_congr colι e0 (yMidProj B hmN) (yZeroProj B hmN) (yMidVeroneseProj B hmN) f_proj
    (π_inf_mid B pe) (π_inf_mid_eq B pe) ν_s (νColim_eq B pe) (yMidProj_comp_yMidVeroneseProj_eq B hmN)
    (hπ_sq_inf B pe) E_q E₀ M_proj (yMidTensorPowPullbackIso B hmN q)
    (twistingSheafPullbackToProj1 (N := pe * m) B q) (yMidProjPullbackTensorPowIso B hmN q) he_y0
    (e_mid_inf B pe q) rfl (e_C_inf B pe q) (by dsimp only [e_C_inf]; rfl)

end CleanContextCompat

end Lib.HilbertModularForms.Silliman.DegreeOne
