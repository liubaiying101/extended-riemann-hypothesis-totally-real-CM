module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCommBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesConstTermShift
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLocDef
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesPeriod
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Chart-Level Twist Commutativity and `φ_loc_base` Factorization (`g = 1`)

Proves:
1. `pfTensorLeftIso_of_trivial`: for `e : E.obj ≅ 𝟙_ Y.Modules`,
   `(e.hom ▷ f_* M) ≫ (λ_ (f_* M)).hom` factors through `(pfTensorLeftIso f E).hom.app M`.
2. `affineTensorIsoOfSection_eq_trivialize`: expresses `affineTensorIsoOfSection` via `e_triv : L₀ ≅ 𝟙`.
3. `φ_loc_base_eq_pushforward_chart`: factors `φ_loc_base W` through `ρ_chart_inf` and `φ_chart_full`.
4. `φ_chart_full_comp_absRoot12ShiftInf`: twist compatibility on `Spec A_inf`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.InvariantQuotient TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical MatrixGroups nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractProjectionAndTrivialization

universe u

lemma pfTensorLeftIso_of_trivial {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (e : E.obj ≅ 𝟙_ Y.Modules) (M : X.Modules) :
    let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
    let e' : E'.obj ⟶ 𝟙_ X.Modules :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≫
        (Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullbackObjUnitIso f).hom
    (e.hom ▷ (Scheme.Modules.pushforward f).obj M) ≫ (λ_ ((Scheme.Modules.pushforward f).obj M)).hom =
      (pfTensorLeftIso f E).hom.app M ≫
        (Scheme.Modules.pushforward f).map ((e' ▷ M) ≫ (λ_ M).hom) := by
  intro E' e'
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward f).obj M) M).symm.injective
  rw [adj.homEquiv_naturality_right_symm, pfTensorLeftIso_hom_app_eq f E M]
  change (adj.homEquiv _ M).symm ((e.hom ▷ (Scheme.Modules.pushforward f).obj M) ≫
      (λ_ ((Scheme.Modules.pushforward f).obj M)).hom) =
    (adj.homEquiv _ (E'.obj ⊗ M)).symm ((adj.homEquiv _ (E'.obj ⊗ M)) _) ≫ _
  rw [Equiv.symm_apply_apply]
  have hL : (adj.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward f).obj M) M).symm
        ((e.hom ▷ (Scheme.Modules.pushforward f).obj M) ≫
          (λ_ ((Scheme.Modules.pushforward f).obj M)).hom) =
      (Scheme.Modules.pullback f).map (e.hom ▷ (Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pullback f).map (λ_ ((Scheme.Modules.pushforward f).obj M)).hom ≫
        adj.counit.app M := by rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hδnat := Functor.OplaxMonoidal.δ_natural_left (Scheme.Modules.pullback f) e.hom
    ((Scheme.Modules.pushforward f).obj M)
  have hlu := Functor.OplaxMonoidal.left_unitality (Scheme.Modules.pullback f)
    ((Scheme.Modules.pushforward f).obj M)
  rw [Scheme.Modules.pullback_η] at hlu
  have h1 : (Scheme.Modules.pullback f).map (λ_ ((Scheme.Modules.pushforward f).obj M)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (𝟙_ Y.Modules)
          ((Scheme.Modules.pushforward f).obj M) ≫
        ((Scheme.Modules.pullbackObjUnitIso f).hom ▷
          (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj M)) ≫
        (λ_ ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj M))).hom := by
    rw [← cancel_epi ((Scheme.Modules.pullback f).map (λ_ ((Scheme.Modules.pushforward f).obj M)).inv),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _),
      ← Category.assoc ((Scheme.Modules.pullback f).map _), ← hlu, Iso.inv_hom_id]
  rw [hL, h1, ← Category.assoc ((Scheme.Modules.pullback f).map (e.hom ▷ _)),
    ← Category.assoc ((Scheme.Modules.pullback f).map (e.hom ▷ _)), ← hδnat]
  simp only [Category.assoc]
  have hnat_l := MonoidalCategory.leftUnitor_naturality (adj.counit.app M)
  dsimp only [Functor.comp_obj, Functor.id_obj] at hnat_l
  rw [← hnat_l]
  refine congrArg (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
    ((Scheme.Modules.pushforward f).obj M) ≫ ·) ?_
  have hR_simp : ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm).hom ⊗ₘ
        adj.counit.app M) ≫ (e' ▷ M) =
      (((Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullbackObjUnitIso f).hom) ⊗ₘ
        adj.counit.app M) := by
    rw [← tensorHom_id e' M, tensorHom_comp_tensorHom]
    congr 1; dsimp only [e', eqToIso.hom]; rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc _ (e' ▷ M), hR_simp,
    ← Category.assoc ((Scheme.Modules.pullback f).map e.hom ▷ _), ← comp_whiskerRight,
    ← whisker_exchange_assoc, ← Category.assoc _ (_ ▷ M), ← MonoidalCategory.tensorHom_def']

lemma affineTensorIsoOfSection_eq_trivialize {R₀ : Type} [CommRing R₀]
    (L₀ M₀ N₀ : (Spec (.of R₀)).Modules) [L₀.IsQuasicoherent] [M₀.IsQuasicoherent]
    [N₀.IsQuasicoherent] (b : Γ(L₀, ⊤))
    (hb : Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L₀, ⊤) b))
    (eMN : Γ(M₀, ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(N₀, ⊤))
    (e_triv : L₀ ≅ 𝟙_ (Spec (.of R₀)).Modules)
    (he_triv : e_triv.hom.app ⊤ b = (1 : Γ(Spec (.of R₀), ⊤)))
    (φ_MN : M₀ ⟶ N₀) (hφ_MN : ∀ m : Γ(M₀, ⊤), φ_MN.app ⊤ m = eMN m) :
    (affineTensorIsoOfSection L₀ M₀ N₀ b hb eMN).hom =
      (e_triv.hom ▷ M₀) ≫ (λ_ M₀).hom ≫ φ_MN := by
  let lhs := (affineTensorIsoOfSection L₀ M₀ N₀ b hb eMN).hom
  let rhs : L₀ ⊗ M₀ ⟶ N₀ := (e_triv.hom ▷ M₀) ≫ (λ_ M₀).hom ≫ φ_MN
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective (L₀ ⊗ M₀) N₀).1
  apply ModuleCat.hom_ext; ext u
  let u₀ : Γ(L₀ ⊗ M₀, ⊤) := (L₀ ⊗ M₀).moduleSpecΓAddEquiv u
  rw [((L₀ ⊗ M₀).moduleSpecΓAddEquiv.symm_apply_apply u).symm]
  change (moduleSpecΓFunctor.map lhs).hom ((L₀ ⊗ M₀).moduleSpecΓAddEquiv.symm u₀) =
    (moduleSpecΓFunctor.map rhs).hom ((L₀ ⊗ M₀).moduleSpecΓAddEquiv.symm u₀)
  rw [← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality lhs u₀,
      ← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality rhs u₀]
  refine congrArg N₀.moduleSpecΓAddEquiv.symm ?_
  let F := Scheme.Modules.sectionsFunctor (X := Spec (.of R₀)) ⊤; let μ₀ := (Functor.LaxMonoidal.μ F L₀ M₀).hom
  obtain ⟨t, ht⟩ := (Scheme.Modules.bijective_μ_sectionsFunctor L₀ M₀ (isAffineOpen_top _)).2 u₀
  rw [← ht]; clear ht; change (F.map lhs).hom (μ₀ t) = (F.map rhs).hom (μ₀ t)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul l m =>
    obtain ⟨r, hr⟩ := hb.2 l
    let b' : F.obj L₀ := b
    have hl : l = r • b' := hr.symm.trans (LinearMap.toSpanSingleton_apply _ _ b r)
    rw [hl, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    have hL : lhs.app ⊤ (μ₀ (b ⊗ₜ m)) = eMN m :=
      affineTensorIsoOfSection_hom_app_top L₀ M₀ N₀ b hb eMN m
    have hμ_nat := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural_left F e_triv.hom M₀)
      ((b : F.obj L₀) ⊗ₜ[Γ(Spec (.of R₀), ⊤)] m)
    have hlu := ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality F M₀)
      ((1 : Γ(Spec (.of R₀), ⊤)) ⊗ₜ[Γ(Spec (.of R₀), ⊤)] m)
    refine hL.trans ?_; symm
    rw [show rhs = e_triv.hom ▷ M₀ ≫ (λ_ M₀).hom ≫ φ_MN from rfl,
      Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 : (F.map (e_triv.hom ▷ M₀)).hom (μ₀ (b' ⊗ₜ m)) = (Functor.LaxMonoidal.μ F (𝟙_ (Spec (.of R₀)).Modules) M₀).hom
        ((Functor.LaxMonoidal.ε F (1 : Γ(Spec (.of R₀), ⊤))) ⊗ₜ m) := by
      refine hμ_nat.symm.trans ?_
      change (Functor.LaxMonoidal.μ F (𝟙_ (Spec (.of R₀)).Modules) M₀).hom (((F.map e_triv.hom).hom b') ⊗ₜ m) = _
      congr 1; exact congrArg (· ⊗ₜ m) (he_triv.trans (by rw [Scheme.Modules.sectionsFunctor_ε]; rfl))
    have h2 : (F.map (λ_ M₀).hom).hom ((Functor.LaxMonoidal.μ F (𝟙_ (Spec (.of R₀)).Modules) M₀).hom
        ((Functor.LaxMonoidal.ε F (1 : Γ(Spec (.of R₀), ⊤))) ⊗ₜ m)) = m := by
      have hlu' : (F.map (λ_ M₀).hom).hom ((Functor.LaxMonoidal.μ F (𝟙_ (Spec (.of R₀)).Modules) M₀).hom
          ((Functor.LaxMonoidal.ε F (1 : Γ(Spec (.of R₀), ⊤))) ⊗ₜ m)) =
          (λ_ (F.obj M₀)).hom ((1 : Γ(Spec (.of R₀), ⊤)) ⊗ₜ m) := hlu.symm
      exact hlu'.trans (one_smul _ m)
    rw [h1, h2]; exact hφ_MN m

private lemma restrictAdjunction_homEquiv_symm_app_top {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} {N : X.Modules}
    (ψ : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (u₀ : Γ((Scheme.Modules.restrictFunctor j).obj M, ⊤)) :
    let hpre : j ⁻¹ᵁ (j ''ᵁ ⊤) = ⊤ := top_unique fun x _ ↦ ⟨x, trivial, rfl⟩
    (((Scheme.Modules.restrictAdjunction j).homEquiv M N).symm ψ).app ⊤ u₀ =
      N.presheaf.map (eqToHom hpre.symm).op
        (ψ.app (j ''ᵁ ⊤) ((M.restrictAppIso j ⊤).hom u₀)) := by
  intro hpre
  let adj := Scheme.Modules.restrictAdjunction j; let f := (adj.homEquiv M N).symm ψ
  have happ := ConcreteCategory.congr_hom
    (congrArg (Scheme.Modules.Hom.app · (j ''ᵁ ⊤)) (Equiv.apply_symm_apply (adj.homEquiv M N) ψ).symm)
    ((M.restrictAppIso j ⊤).hom u₀)
  rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  have hunit : ((adj.unit.app M).app (j ''ᵁ ⊤)) ((M.restrictAppIso j ⊤).hom u₀) =
      ((Scheme.Modules.restrictFunctor j).obj M).presheaf.map (eqToHom hpre).op u₀ := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    change M.presheaf.map _ ((M.restrictAppIso j ⊤).hom u₀) =
      M.presheaf.map _ ((M.restrictAppIso j ⊤).hom u₀)
    congr 1
  change f.app ⊤ u₀ = N.presheaf.map (eqToHom hpre.symm).op _
  rw [happ]; change f.app ⊤ u₀ = N.presheaf.map (eqToHom hpre.symm).op (f.app (j ⁻¹ᵁ (j ''ᵁ ⊤)) _)
  rw [hunit]
  refine ((NatTrans.naturality_apply f.mapPresheaf (eqToHom hpre.symm).op
    (((Scheme.Modules.restrictFunctor j).obj M).presheaf.map (eqToHom hpre).op u₀)).symm.trans ?_).symm
  refine congrArg (f.app ⊤) ?_
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    eqToHom_trans, eqToHom_refl, op_id, ((Scheme.Modules.restrictFunctor j).obj M).presheaf.map_id,
    ConcreteCategory.id_apply]

private lemma pushforward3_comp_app {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {M : Y.Modules} {N : X.Modules} (π : M ⟶ (Scheme.Modules.pushforward f).obj N) (U : W.Opens)
    (s : Γ((Scheme.Modules.pushforward h).obj ((Scheme.Modules.pushforward g).obj M), U)) :
    ((Scheme.Modules.pushforward h).map ((Scheme.Modules.pushforward g).map π ≫
        (Scheme.Modules.pushforwardComp f g).hom.app N) ≫
      (Scheme.Modules.pushforwardComp (f ≫ g) h).hom.app N ≫
      (Scheme.Modules.pushforwardCongr (Category.assoc f g h)).hom.app N).app U s =
    π.app (g ⁻¹ᵁ (h ⁻¹ᵁ U)) s := by
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  change N.presheaf.map (eqToHom rfl).op (π.app (g ⁻¹ᵁ (h ⁻¹ᵁ U)) s) = _
  rw [eqToHom_refl, op_id, N.presheaf.map_id]; rfl

end AbstractProjectionAndTrivialization

section ChartFactorizationAndShift

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def π_inf_mid (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    let C_b := mkChartBundle B pe; let _ := C_b.crInf
    Spec (.of C_b.A_inf) ⟶ yMid B (dvd_mul_left m pe) :=
  let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  have _ := C_b.openFin; have _ := C_b.openInf
  colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin)) (Spec.map (CommRingCat.ofHom C_b.rInf))) .right ≫
    C_b.isoY0.inv ≫ yMidProj B (dvd_mul_left m pe)

def ρ_chart_inf {pe w : ℕ} [NeZero pe] (B : RLocCyclotomicBridge p hm hcop E)
    (W : BaseCuspWeightForm B pe w) :
    let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
    ℰ₀ B W ⟶ (Scheme.Modules.pushforward (π_inf_mid B pe)).obj ((chartGlueDataW B W).obj .right) :=
  let hmN := dvd_mul_left m pe; let C_b := mkChartBundle B pe
  let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  have _ := C_b.openFin; have _ := C_b.openInf
  let colι := colimit.ι (span (Spec.map (CommRingCat.ofHom C_b.rFin))
    (Spec.map (CommRingCat.ofHom C_b.rInf))) .right
  (Scheme.Modules.pushforward (yMidProj B hmN)).map
      ((Scheme.Modules.pushforward C_b.isoY0.inv).map ((chartGlueDataW B W).π .right) ≫
        (Scheme.Modules.pushforwardComp colι C_b.isoY0.inv).hom.app ((chartGlueDataW B W).obj .right)) ≫
    (Scheme.Modules.pushforwardComp (colι ≫ C_b.isoY0.inv) (yMidProj B hmN)).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (Category.assoc colι C_b.isoY0.inv (yMidProj B hmN))).hom.app _

lemma i_col_full_comp_π_inf_mid {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    i_col_full C hcop_pe ≫ π_inf_mid B pe = q_bdry B pe ≫ iBdry C hcop_pe :=
  (i_full_comp_colimInf_eq C hcop_pe hpe).1

def e_full_to_𝒬 {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    (Scheme.Modules.pushforward (π_inf_mid B pe)).obj ((Scheme.Modules.pushforward (i_col_full C hcop_pe)).obj (M_full B pe)) ≅
      𝒬_loc C hcop_pe :=
  (Scheme.Modules.pushforwardComp (i_col_full C hcop_pe) (π_inf_mid B pe)).app (M_full B pe) ≪≫
    (Scheme.Modules.pushforwardCongr (i_col_full_comp_π_inf_mid C hcop_pe hpe)).app (M_full B pe) ≪≫
    (Scheme.Modules.pushforwardComp (q_bdry B pe) (iBdry C hcop_pe)).symm.app (M_full B pe) ≪≫
    (Scheme.Modules.pushforward (iBdry C hcop_pe)).mapIso (e_qM B pe)

lemma φ_loc_base_eq_pushforward_chart {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w) :
    φ_loc_base C hcop_pe hpe hw_odd hw13 W =
      ρ_chart_inf B W ≫ (Scheme.Modules.pushforward (π_inf_mid B pe)).map
        (φ_chart_full C hcop_pe hpe hw_odd hw13 W) ≫ (e_full_to_𝒬 C hcop_pe hpe).hom := by
  let adj := Scheme.Modules.restrictAdjunction (j_inf B pe)
  let N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W)
  let N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe); have _ : N₁.IsQuasicoherent := inferInstance
  let e_pf : (Scheme.Modules.pushforward (j_inf B pe)).obj N₂ ≅ 𝒬_loc C hcop_pe :=
    (Scheme.Modules.pushforwardComp (i_inf C hcop_pe) (j_inf B pe)).app (M_bdry B pe) ≪≫
      (Scheme.Modules.pushforwardCongr (i_inf_comp_j_inf C hcop_pe)).app (M_bdry B pe)
  rw [← cancel_mono e_pf.inv]; apply (adj.homEquiv (ℰ₀ B W) N₂).symm.injective
  let rhs_base : ℰ₀ B W ⟶ 𝒬_loc C hcop_pe := ρ_chart_inf B W ≫
    (Scheme.Modules.pushforward (π_inf_mid B pe)).map (φ_chart_full C hcop_pe hpe hw_odd hw13 W) ≫
    (e_full_to_𝒬 C hcop_pe hpe).hom
  have hL_adj : (adj.homEquiv (ℰ₀ B W) N₂).symm (φ_loc_base C hcop_pe hpe hw_odd hw13 W ≫ e_pf.inv) =
      φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W := by
    have hdef : φ_loc_base C hcop_pe hpe hw_odd hw13 W =
        adj.homEquiv (ℰ₀ B W) N₂ (φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W) ≫ e_pf.hom := (Category.assoc _ _ _).symm
    rw [hdef, Category.assoc, e_pf.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  rw [hL_adj]; let rhs_inf : N₁ ⟶ N₂ := (adj.homEquiv (ℰ₀ B W) N₂).symm (rhs_base ≫ e_pf.inv)
  change φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W = rhs_inf
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective N₁ N₂).1; apply ModuleCat.hom_ext; ext u
  let u₀ : Γ(N₁, ⊤) := N₁.moduleSpecΓAddEquiv u; rw [(N₁.moduleSpecΓAddEquiv.symm_apply_apply u).symm]
  change (moduleSpecΓFunctor.map (φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W)).hom
      (N₁.moduleSpecΓAddEquiv.symm u₀) =
    (moduleSpecΓFunctor.map rhs_inf).hom (N₁.moduleSpecΓAddEquiv.symm u₀)
  rw [← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality _ u₀,
      ← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality _ u₀]
  refine congrArg N₂.moduleSpecΓAddEquiv.symm ?_
  rw [φ_loc_inf_hom_app_top C hcop_pe hpe hw_odd hw13 W u₀]
  have hpre_j : j_inf B pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) = ⊤ := top_unique fun x _ ↦ ⟨x, trivial, rfl⟩
  have hrhs_app : rhs_inf.app ⊤ u₀ = N₂.presheaf.map (eqToHom hpre_j.symm).op ((e_pf.inv.app (j_inf B pe ''ᵁ ⊤))
      (rhs_base.app (j_inf B pe ''ᵁ ⊤) (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀))) := by
    refine (restrictAdjunction_homEquiv_symm_app_top (j_inf B pe) (rhs_base ≫ e_pf.inv) u₀).trans ?_
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let C_b := mkChartBundle B pe; let _ := C_b.crFin; let _ := C_b.crInf; let _ := C_b.crOv
  let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.fK; let _ := C_b.algInf; let _ := C_b.fracInf
  have _ := C_b.openFin; have _ := C_b.openInf
  let D := chartGlueDataW B W; let hopen := infGluedOpen_eq_top B pe
  let u_top : Γ(D.obj .right, ⊤) := (D.obj .right).presheaf.map (eqToHom hopen.symm).op
    ((D.π .right).app _ (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀))
  have hu_sec : u_top = chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf (secToInf W u₀) :=
    ((chartTopEquiv C_b.A_inf (K := C_b.K) W.aInf).apply_symm_apply u_top).symm
  have hpre_bdry : iBdry C hcop_pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤) = ⊤ := by
    rw [← i_inf_comp_j_inf C hcop_pe, Scheme.Hom.comp_preimage, hpre_j]; rfl
  have hpre_q : q_bdry B pe ⁻¹ᵁ (iBdry C hcop_pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) = ⊤ := by rw [hpre_bdry]; rfl
  have hpre_full : i_col_full C hcop_pe ⁻¹ᵁ (π_inf_mid B pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, i_col_full_comp_π_inf_mid C hcop_pe hpe,
      Scheme.Hom.comp_preimage, hpre_bdry]; rfl
  let f_sec : fullBdryRing B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W u₀)
  let t_full : Γ(M_full B pe, ⊤) := (tilde.toOpen (R := CommRingCat.of (fullBdryRing B pe))
    (ModuleCat.of (fullBdryRing B pe) (fullBdryRing B pe)) ⊤).hom f_sec
  have hφ_sec : (φ_chart_full C hcop_pe hpe hw_odd hw13 W).val.app (.op ⊤) u_top = t_full :=
    (congrArg ((φ_chart_full C hcop_pe hpe hw_odd hw13 W).val.app (.op ⊤)) hu_sec).trans
      (φ_chart_full_app_top C hcop_pe hpe hw_odd hw13 W (secToInf W u₀))
  have hfull_eq : (M_full B pe).presheaf.map (eqToHom hpre_full.symm).op
        ((φ_chart_full C hcop_pe hpe hw_odd hw13 W).app _
          ((D.π .right).app _ (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀))) = t_full :=
    (congrArg (fun ψ ↦ (M_full B pe).presheaf.map ψ _)
      (Subsingleton.elim (eqToHom hpre_full.symm).op
        ((TopologicalSpace.Opens.map (i_col_full C hcop_pe).base).map (eqToHom hopen.symm)).op)).trans
      ((NatTrans.naturality_apply (φ_chart_full C hcop_pe hpe hw_odd hw13 W).mapPresheaf
        (eqToHom hopen.symm).op _).symm.trans hφ_sec)
  have hbdry_eq : (M_bdry B pe).presheaf.map (eqToHom hpre_bdry.symm).op
        ((e_qM B pe).hom.app (iBdry C hcop_pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤))
          ((M_full B pe).presheaf.map (eqToHom hpre_q).op t_full)) =
      (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom (f_sec : bdryMod B pe) := by
    refine (NatTrans.naturality_apply (e_qM B pe).hom.mapPresheaf (eqToHom hpre_bdry.symm).op
      ((M_full B pe).presheaf.map (eqToHom hpre_q).op t_full)).symm.trans ?_
    have h2 : (M_full B pe).presheaf.map (eqToHom (congrArg (q_bdry B pe ⁻¹ᵁ ·) hpre_bdry.symm)).op
        ((M_full B pe).presheaf.map (eqToHom hpre_q).op t_full) = t_full := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]
      erw [Functor.map_apply_eq_self]
    exact (congrArg ((e_qM B pe).hom.val.app (.op ⊤)) h2).trans (e_qM_hom_app_top B pe f_sec)
  have hρ_app : (ρ_chart_inf B W).app (j_inf B pe ''ᵁ ⊤) (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀) =
      (D.π .right).app _ (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀) :=
    pushforward3_comp_app _ C_b.isoY0.inv (yMidProj B (dvd_mul_left m pe)) (D.π .right)
      (j_inf B pe ''ᵁ ⊤) (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀)
  let y_inf : Γ(M_full B pe, i_col_full C hcop_pe ⁻¹ᵁ (π_inf_mid B pe ⁻¹ᵁ (j_inf B pe ''ᵁ ⊤))) :=
    (φ_chart_full C hcop_pe hpe hw_odd hw13 W).app _
      ((ρ_chart_inf B W).app (j_inf B pe ''ᵁ ⊤) (((ℰ₀ B W).restrictAppIso (j_inf B pe) ⊤).hom u₀))
  have hfull_eq' : (M_full B pe).presheaf.map (eqToHom hpre_full.symm).op y_inf = t_full := by
    dsimp only [y_inf]; rw [hρ_app]; exact hfull_eq
  rw [hrhs_app, ← hbdry_eq]
  dsimp only [rhs_base, e_full_to_𝒬, e_pf, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  have hpre_eq : (M_bdry B pe).presheaf.map (eqToHom hpre_bdry.symm).op ((e_qM B pe).hom.app _
      ((M_full B pe).presheaf.map (eqToHom hpre_q).op t_full)) =
      (M_bdry B pe).presheaf.map (eqToHom (congrArg (i_inf C hcop_pe ⁻¹ᵁ ·) hpre_j.symm)).op
        ((M_bdry B pe).presheaf.map (eqToHom (by rw [← i_inf_comp_j_inf C hcop_pe]; rfl)).op
          ((e_qM B pe).hom.app _ ((M_full B pe).presheaf.map (eqToHom hpre_q).op t_full))) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]; rfl
  rw [hpre_eq]; refine congrArg ((M_bdry B pe).presheaf.map _) (congrArg ((M_bdry B pe).presheaf.map _)
    (congrArg ((e_qM B pe).hom.app _) ?_)); rw [← hfull_eq']
  change (M_full B pe).presheaf.map (eqToHom hpre_q).op ((M_full B pe).presheaf.map (eqToHom hpre_full.symm).op y_inf) =
    (M_full B pe).presheaf.map (eqToHom _).op y_inf
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]

private lemma coe_rInf_uInf {pe : ℕ} [NeZero pe] (B : RLocCyclotomicBridge p hm hcop E) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crOv; let _ := C_b.fK; let _ := C_b.algOv
    algebraMap C_b.A_ov C_b.K (C_b.rInf C_b.uInf) =
      (((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) : LOneK (pe * m) m (dvd_mul_left m pe)) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  change ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
    (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) = _
  rw [projectiveLineNormalization.coe_infinityChartRestriction, Units.coe_integralClosureAdjoinGen]

lemma φ_chart_full_comp_absRoot12ShiftInf {pe q : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (r : Fin (m_per B pe)) :
    let C_b := mkChartBundle B pe
    let _ := C_b.crFin; let _ := C_b.domFin; let _ := C_b.icFin; let _ := C_b.crInf
    let _ := C_b.domInf; let _ := C_b.icInf; let _ := C_b.crOv; let _ := C_b.domOv
    let _ := C_b.icOv; let _ := C_b.fK; let _ := C_b.algFin; let _ := C_b.fracFin
    let _ := C_b.algInf; let _ := C_b.fracInf; let _ := C_b.algOv; let _ := C_b.fracOv
    let W := W_r B (Or.inl hpe) r; let W' := W_qr B (Or.inl hpe) q r; let n := (vgMid B (pe * m)).D * q
    let hw_odd : Odd (2 * r.1 + 13) := ⟨r.1 + 6, by ring⟩; let hw13 : 13 ≤ 2 * r.1 + 13 := by omega
    let hw'_odd : Odd ((2 * r.1 + 13) + 12 * n) := ⟨r.1 + 6 + 6 * n, by ring⟩
    let hw'13 : 13 ≤ (2 * r.1 + 13) + 12 * n := by omega
    have haInf_C : algebraMap C_b.A_inf C_b.K W'.aInf =
        algebraMap C_b.A_inf C_b.K W.aInf * (algebraMap C_b.A_ov C_b.K (C_b.rInf C_b.uInf)) ^ (12 * n) := by
      change (W'.aInf.1 : LOneK (pe * m) m (dvd_mul_left m pe)) = _
      rw [W_qr_aInf B (Or.inl hpe) q r, coe_rInf_uInf B]; rfl
    let e_shift := absRoot12ShiftInf (A_inf := C_b.A_inf) (A_ov := C_b.A_ov) (K := C_b.K)
      (C_b.rFin C_b.uFin) (C_b.rInf C_b.uInf) n (hj_mul_aux B (pe := pe)) haInf_C
    (tilde.functor (CommRingCat.of C_b.A_inf)).map e_shift.toModuleIso.hom ≫
        φ_chart_full C hcop_pe hpe hw'_odd hw'13 W' =
      φ_chart_full C hcop_pe hpe hw_odd hw13 W := by
  extract_lets C_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W W' n hw_odd hw13 hw'_odd hw'13 haInf_C e_shift
  dsimp only [φ_chart_full, tildeRoot12PushforwardHom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (evFull C hcop_pe))
    (ModuleCat.of (fullBdryRing B pe) (fullBdryRing B pe))).hom) ?_
  refine ((tilde.functor (CommRingCat.of C_b.A_inf)).map_comp _ _).symm.trans ?_
  refine congrArg (tilde.functor (CommRingCat.of C_b.A_inf)).map ?_
  apply ModuleCat.hom_ext; ext x; apply funext; intro z
  let xK : LOneK (pe * m) m (dvd_mul_left m pe) := x.1
  let eK : LOneK (pe * m) m (dvd_mul_left m pe) := (e_shift x).1
  have hx_eq : xK = eK *
      (((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) : LOneK (pe * m) m (dvd_mul_left m pe)) ^ n := by
    have hK : (x.1 : C_b.K) = (e_shift x).1 * (algebraMap C_b.A_ov C_b.K (C_b.rInf C_b.uInf)) ^ n := by
      change x.1 = (x.1 * (algebraMap C_b.A_ov C_b.K (C_b.rFin C_b.uFin)) ^ n) * _
      rw [mul_assoc, ← mul_pow, hj_mul_aux B (pe := pe), one_pow, mul_one]
    exact hK.trans (congrArg (fun t : LOneK (pe * m) m (dvd_mul_left m pe) ↦ eK * t ^ n) (coe_rInf_uInf B))
  exact cuspConstTermHom_mul_jInvPow C hcop_pe hpe (Or.inl hpe) r z (e_shift x) x hx_eq
    hw_odd hw13 hw'_odd hw'13

end ChartFactorizationAndShift

end Lib.HilbertModularForms.Silliman.DegreeOne
