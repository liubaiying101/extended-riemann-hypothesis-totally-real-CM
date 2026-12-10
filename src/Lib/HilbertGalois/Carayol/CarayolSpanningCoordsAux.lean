module

public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Auxiliary helpers for `CarayolSpanningCoords`

Splits out pullback/isogeny helpers and `carayol_tors_lift` from `CarayolSpanningCoords`
to keep every file under 400 LOC.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

omit [NumberField.IsTotallyReal F] in
lemma carayol_hasClassLaws {T : Scheme} (x : CarayolThetaObject X T) :
    CarayolClassLaws (F := F) (d := d) x.lineBundle.picClass :=
  ⟨fun _ u v ↦ by simpa [CarayolThetaObject.lineBundle, x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.1 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v),
   fun _ u v ↦ by simpa [New.Pic.pairing, CarayolThetaObject.lineBundle,
      x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.2 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)⟩

omit [NumberField.IsTotallyReal F] in
lemma carayol_isGroupBaseChange_pullbackMap {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    New.IsGroupBaseChange f (x.pullbackMap hf) := by
  have h_comp : (x.pullbackMap hf).left ≫ x.toFamily.left = x₀.toFamily.left :=
    x.isGroupBaseChange.isPullback.lift_fst _ _ _
  have h_square : IsPullback ((x.pullbackMap hf).left ≫ x.toFamily.left)
      x₀.groupScheme.hom X.total.hom x₀ := by simpa only [h_comp] using x₀.isGroupBaseChange.isPullback
  have hx₀_bc := x₀.isGroupBaseChange; subst hf
  refine ⟨.of_right h_square (x.pullbackMap rfl).w x.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
  let e := hx₀_bc.pointEquiv ≪≫ₗ (x.isGroupBaseChange.pointEquiv (T := (Over.map f).obj U)).symm
  have he u : (Over.map f).map u ≫ x.pullbackMap rfl = e u :=
    x.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
  exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩

omit [NumberField.IsTotallyReal F] in
lemma carayol_lineBundle_eq_pull {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    x₀.lineBundle = x.lineBundle.pull (x.pullbackMap hf).left :=
  (congrArg X.lineBundle.pull (x.isGroupBaseChange.isPullback.lift_fst _ _ _).symm).trans
    (New.LineBundle.pull_comp _ _ _)

omit [NumberField.IsTotallyReal F] in
lemma carayol_isIsogeny_smul_id {R : CommRingCat} [IsLocalRing R]
    (y : CarayolThetaObject X (Spec R)) {a : 𝓞 (cmCompositum F d)} (ha : a ≠ 0) :
    New.IsIsogeny (a • 𝟙 y.groupScheme) := by
  let N : ℕ := (Ideal.span {a}).absNorm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.span {a}).absNorm_mem
  have hN : N ≠ 0 := by simpa [N]
  have h_comp {b c : 𝓞 (cmCompositum F d)} (h : c * b = N) :
      (N • 𝟙 y.groupScheme).left = (b • 𝟙 y.groupScheme).left ≫ (c • 𝟙 y.groupScheme).left := by
    simp [← Over.comp_left, smul_smul, h, Nat.cast_smul_eq_nsmul]
  have h_fin : LocallyQuasiFinite ((a • 𝟙 y.groupScheme).left ≫ (c • 𝟙 y.groupScheme).left) := by
    rw [← h_comp hc]
    exact New.Variety.locallyQuasiFinite_of_pull_picClass
      (X.embeds.of_isPullback y.isGroupBaseChange.isPullback) (pow_ne_zero 2 hN)
      (New.Variety.pull_nsmul_eq_sq_smul (carayol_hasClassLaws y).1 N)
  have h_onto : Surjective ((c • 𝟙 y.groupScheme).left ≫ (a • 𝟙 y.groupScheme).left) := by
    rw [← h_comp ((mul_comm a c).trans hc)]
    exact New.IsAbelianScheme.nsmul_surjective N hN
  exact New.Variety.isIsogeny_of_locallyQuasiFinite _ (.of_comp _ (c • 𝟙 y.groupScheme).left)
    (.of_comp (c • 𝟙 y.groupScheme).left _)


section Periodic
variable {O : Type} [CommRing O] [New.ValuativeArc O]
  {y : CarayolThetaObject X (Spec (CommRingCat.of O))} (a : CarayolTorusModel (X := X) y)

lemma riemannPhase_eq_of_sub_mem {V : Type} [New.FinComplexSpace V]
    {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L} {u₁ u₂ v₁ v₂ : V}
    (hu₁ : u₁ ∈ B.dualLattice) (hv₂ : v₂ ∈ B.dualLattice) (hu : u₁ - u₂ ∈ L) (hv : v₁ - v₂ ∈ L) :
    B.riemannPhase u₁ v₁ = B.riemannPhase u₂ v₂ := by
  obtain ⟨k₁, hk₁⟩ := hu₁ _ hv; obtain ⟨k₂, hk₂⟩ := hv₂ _ hu
  have h_eq : B.riemannForm u₁ v₁ = B.riemannForm u₂ v₂ + ((k₁ - k₂ : ℤ) : ℝ) := by
    have h1 : B.riemannForm (u₁ - u₂) v₂ = -(k₂ : ℝ) := by rw [New.riemannForm_swap, hk₂]
    have h3 : B.riemannForm u₁ v₁ = B.riemannForm u₂ v₂ + ((k₁ - k₂ : ℤ) : ℝ) := by
      calc B.riemannForm u₁ v₁
          = B.riemannForm u₁ (v₂ + (v₁ - v₂)) := by congr 1; abel
        _ = B.riemannForm u₁ v₂ + B.riemannForm u₁ (v₁ - v₂) := map_add _ _ _
        _ = B.riemannForm (u₂ + (u₁ - u₂)) v₂ + k₁ := by rw [hk₁, show u₂ + (u₁ - u₂) = u₁ by abel]
        _ = B.riemannForm u₂ v₂ + B.riemannForm (u₁ - u₂) v₂ + k₁ := by rw [map_add, LinearMap.add_apply]
        _ = B.riemannForm u₂ v₂ + (-k₂ : ℝ) + k₁ := by rw [h1]
        _ = B.riemannForm u₂ v₂ + ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; ring
    exact h3
  simp only [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_eq, Complex.ofReal_add,
    Complex.ofReal_intCast, mul_add, Complex.exp_add, mul_comm _ (((k₁ - k₂ : ℤ) : ℂ)),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [NumberField.IsTotallyReal F] in
lemma carayol_tors_lift :
    IsUnit (Nat.card H : O) ∧
      ∀ b ∈ a.B.dualLattice, Nat.card H • b ∈ a.uniformisation.lattice ∧
        ∃ Φ : Module.End O ↥(y.lineBundle.H0 O),
          New.Variety.IsTranslationLift y.lineBundle (a.uniformisation.expMap b) Φ ∧
          Submodule.span O (Set.range (New.Variety.coordSection (L := y.lineBundle)
            (X.embeds.isLinearSystem.pull y.toFamily.left))) ≤
            (Submodule.span O (Set.range (New.Variety.coordSection (L := y.lineBundle)
              (X.embeds.isLinearSystem.pull y.toFamily.left)))).comap Φ := by
  have := a.isPosRiemann
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype Lg := Fintype.ofFinite Lg
  let hN : y.lineBundle.IsLinearSystem := X.embeds.isLinearSystem.pull y.toFamily.left
  obtain ⟨c, hc₀⟩ := X.theta_law y y.isGroupBaseChange
  let η : H →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :=
    (y.isGroupBaseChange.pullSection ∘ₗ X.levelPoints).toAddMonoidHom.comp inclH
  have hc : New.Variety.IsThetaStructure Lg η hN c := hc₀
  choose b hb_exp using fun s : H ↦ a.uniformisation.surjective (η s)
  have h_law (s : H) : ∃ U : Module.End O ↥(y.lineBundle.H0 O),
      New.Variety.IsTranslationLift y.lineBundle (a.uniformisation.expMap (b s)) U ∧
      ∀ t : H, U (New.Variety.coordSection hN t) = c s t • New.Variety.coordSection hN (s + t) := by
    obtain ⟨U, hU1, hU2⟩ := hc.theta_law 1 s
    exact ⟨U, by simpa [hb_exp s] using hU1, fun t ↦ by simpa using hU2 t⟩
  choose U hU_lift hU_coord using h_law
  let T := New.Variety.thetaEval a.hasThetaCoords
  have hT_coord (t : H) : T (New.Variety.coordSection hN t) = fun z ↦ a.θ z t :=
    New.Variety.thetaEval_coordSection a.hasThetaCoords t
  choose α hα using fun s : H ↦
    New.Variety.exists_thetaEval_eq_smul_thetaShift a.uniformisation a.hasThetaCoords (b s) (U s) (hU_lift s)
  obtain ⟨t₀, ht₀⟩ := (a.hasThetaCoords.hasFieldCoords 0).exists_ne_zero
  have hα_ne (s : H) : α s ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (hα s (New.Variety.coordSection hN (t₀ - s))) 0
    rw [hU_coord, map_smul, hT_coord, h0, zero_smul] at h1
    simp only [add_sub_cancel, Algebra.smul_def, Pi.smul_apply, Pi.zero_apply] at h1
    exact mul_ne_zero (((c s).val_isUnit _).map (algebraMap O ℂ)).ne_zero ht₀ h1
  have hb_dual (s : H) : b s ∈ a.B.dualLattice := by
    let f : carayolTangentSpace F → ℂ := fun z ↦ a.θ z t₀
    have hf : f ∈ a.B.thetaSpace a.χ := a.hasThetaCoords.mem_thetaSpace t₀
    have h_shift_mem : a.B.thetaShift (b s) f ∈ a.B.thetaSpace a.χ := by
      have h_eq : a.B.thetaShift (b s) f =
          ((α s)⁻¹ * algebraMap O ℂ (c s t₀)) • (fun z ↦ a.θ z (s + t₀)) := by
        have h2 := hα s (New.Variety.coordSection hN t₀)
        rw [hU_coord, map_smul, hT_coord, hT_coord] at h2
        change _ = α s • a.B.thetaShift (b s) f at h2
        rw [← inv_smul_smul₀ (hα_ne s) (a.B.thetaShift (b s) f), ← h2]
        ext z; simp [Algebra.smul_def, mul_assoc]
      rw [h_eq]; exact Submodule.smul_mem _ _ (a.hasThetaCoords.mem_thetaSpace (s + t₀))
    have h_shift_ne : a.B.thetaShift (b s) f ≠ 0 := fun h0 ↦
      ht₀ (by simpa [New.thetaShift_apply, add_neg_cancel] using congrFun h0 (-b s))
    intro l hl
    have h_l1 := New.thetaShift_of_mem h_shift_mem hl
    have h_l2 : a.B.thetaShift l (a.B.thetaShift (b s) f) =
        (a.B.riemannPhase l (b s) * a.χ l) • a.B.thetaShift (b s) f := by
      rw [a.hasThetaCoords.isAppellHumbert.thetaShift_comm l (b s), New.thetaShift_of_mem hf hl,
        map_smul, smul_smul, mul_comm]
    have h_rp : a.B.riemannPhase l (b s) = 1 :=
      mul_right_cancel₀ (a.hasThetaCoords.isAppellHumbert.ne_zero hl)
        ((smul_left_injective ℂ h_shift_ne (h_l1.symm.trans h_l2)).symm.trans (one_mul _).symm)
    rw [New.RealComplexForm.riemannPhase, New.riemannForm_swap, AddChar.map_neg_eq_inv,
      Circle.coe_inv, inv_eq_one, ← Circle.coe_one, Circle.coe_inj,
      Real.fourierChar_eq_one_iff] at h_rp
    exact h_rp
  have h_shift_nz (u : H) {g : carayolTangentSpace F → ℂ} (hg : g ≠ 0) :
      α u • a.B.thetaShift (b u) g ≠ 0 := fun h0 ↦ hg (by
    have h1 := congrArg (a.B.thetaShift (-b u)) h0
    simpa [a.hasThetaCoords.isAppellHumbert.thetaShift_thetaShift, hα_ne u] using h1)
  have hx_ne : T (New.Variety.coordSection hN t₀) ≠ 0 := fun h ↦
    ht₀ (by simpa [hT_coord] using congrFun h 0)
  have h_rp_eq (s l : H) : algebraMap O ℂ (c s l ^ 2) = a.B.riemannPhase (b s) (b l) := by
    let x := New.Variety.coordSection hN t₀
    have h_comm_U : U s (U l x) = (c s l ^ 2) • U l (U s x) := by
      have h_cls : c l s * c s l = 1 := by
        rw [← hc.neg_eq_swap, ← AddChar.map_add_eq_mul, neg_add_cancel, (c s).map_zero_eq_one]
      have h_mul : c l t₀ * c s (l + t₀) = c s l ^ 2 * (c s t₀ * c l s * c l t₀) := by
        rw [AddChar.map_add_eq_mul]
        linear_combination (c s l * c l t₀ * c s t₀) * h_cls.symm
      rw [hU_coord, map_smul, hU_coord, hU_coord, map_smul, hU_coord, smul_smul, smul_smul,
        smul_smul, add_left_comm s l t₀, AddChar.map_add_eq_mul (c l) s t₀,
        mul_assoc (c s l ^ 2), ← mul_assoc (c s t₀), h_mul]
    have h_comm_T : T (U s (U l x)) = a.B.riemannPhase (b s) (b l) • T (U l (U s x)) := by
      have hL : T (U s (U l x)) = (α s * α l) • a.B.thetaShift (b s) (a.B.thetaShift (b l) (T x)) := by
        rw [hα s, hα l, map_smul, smul_smul]
      have hR : T (U l (U s x)) = (α l * α s) • a.B.thetaShift (b l) (a.B.thetaShift (b s) (T x)) := by
        rw [hα l, hα s, map_smul, smul_smul]
      rw [hL, hR, a.hasThetaCoords.isAppellHumbert.thetaShift_comm (b s) (b l), smul_smul, smul_smul]
      congr 1; ring
    have hT_ne : T (U l (U s x)) ≠ 0 := by
      rw [hα l, hα s]; exact h_shift_nz l (h_shift_nz s hx_ne)
    exact smul_left_injective ℂ hT_ne (calc
      algebraMap O ℂ (c s l ^ 2) • T (U l (U s x))
          = (c s l ^ 2) • T (U l (U s x)) := by ext z; simp [Algebra.smul_def]
        _ = T ((c s l ^ 2) • U l (U s x)) := (map_smul T _ _).symm
        _ = T (U s (U l x)) := by rw [← h_comm_U]
        _ = a.B.riemannPhase (b s) (b l) • T (U l (U s x)) := h_comm_T)
  have hT0_ne : T (New.Variety.coordSection hN 0) ≠ 0 := fun h0 ↦ by
    have h1 := hα (-t₀) (New.Variety.coordSection hN t₀)
    rw [hU_coord, neg_add_cancel, map_smul, h0, smul_zero] at h1
    exact h_shift_nz (-t₀) hx_ne h1.symm
  have hc_one_Lg {s l : H} (hs : s ∈ Lg) (hl : l ∈ Lg) : c s l = 1 := by
    have h1 : U s (New.Variety.coordSection hN l) = c s l • New.Variety.coordSection hN 0 := by
      rw [hU_coord, hc.coordSection_eq_of_mem _ (add_mem hs hl)]
    have h2 : U s (New.Variety.coordSection hN l) = New.Variety.coordSection hN 0 := by
      rw [hc.coordSection_eq_of_mem _ hl, hU_coord, (c s).map_zero_eq_one, one_smul, add_zero,
        hc.coordSection_eq_of_mem _ hs]
    have h3 : algebraMap O ℂ (c s l) • T (New.Variety.coordSection hN 0) = (1 : ℂ) • T (New.Variety.coordSection hN 0) := by
      rw [one_smul]
      calc algebraMap O ℂ (c s l) • T (New.Variety.coordSection hN 0)
          = (c s l) • T (New.Variety.coordSection hN 0) := by ext z; simp [Algebra.smul_def]
        _ = T (c s l • New.Variety.coordSection hN 0) := (map_smul T _ _).symm
        _ = T (U s (New.Variety.coordSection hN l)) := by rw [← h1]
        _ = T (New.Variety.coordSection hN 0) := by rw [h2]
    exact IsFractionRing.injective O ℂ ((smul_left_injective ℂ hT0_ne h3).trans (map_one _).symm)
  let L_sub : AddSubgroup a.B.dualLattice := (a.uniformisation.lattice.submoduleOf a.B.dualLattice).toAddSubgroup
  let G := a.B.dualLattice ⧸ L_sub
  have _ : Finite G := a.hasThetaCoords.isAppellHumbert.finite_dualLattice_quotient
  let _ : Fintype G := Fintype.ofFinite G
  let q : H →+ G :=
    { toFun := fun s ↦ QuotientAddGroup.mk ⟨b s, hb_dual s⟩
      map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr
        (show b 0 ∈ a.uniformisation.lattice by rw [a.uniformisation.eq_zero_iff, hb_exp, map_zero])
      map_add' := fun s₁ s₂ ↦ by
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
        change b (s₁ + s₂) - (b s₁ + b s₂) ∈ a.uniformisation.lattice
        rw [a.uniformisation.eq_zero_iff, map_sub, map_add, hb_exp, hb_exp, hb_exp, map_add, sub_self] }
  let rp (x y : G) : ℂ := a.B.riemannPhase x.out.1 y.out.1
  have hrp_mk (u v : a.B.dualLattice) : rp (QuotientAddGroup.mk u) (QuotientAddGroup.mk v) = a.B.riemannPhase u.1 v.1 :=
    riemannPhase_eq_of_sub_mem (QuotientAddGroup.mk u).out.2 v.2
      (show (QuotientAddGroup.mk u : G).out - u ∈ L_sub from
        QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' _))
      (show (QuotientAddGroup.mk v : G).out - v ∈ L_sub from
        QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' _))
  have hrp_add_left (x₁ x₂ y : G) : rp (x₁ + x₂) y = rp x₁ y * rp x₂ y := by
    induction x₁ using QuotientAddGroup.induction_on; induction x₂ using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_add, hrp_mk, hrp_mk, hrp_mk]
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, map_add,
      LinearMap.add_apply, mul_add, Complex.exp_add]
  have hrp_add_right (x y₁ y₂ : G) : rp x (y₁ + y₂) = rp x y₁ * rp x y₂ := by
    induction y₁ using QuotientAddGroup.induction_on; induction y₂ using QuotientAddGroup.induction_on
    induction x using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_add, hrp_mk, hrp_mk, hrp_mk]
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, map_add, mul_add,
      Complex.exp_add]
  have hrp_zero_left (y : G) : rp 0 y = 1 := by
    induction y using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_zero, hrp_mk]; simp [New.RealComplexForm.riemannPhase]
  have hrp_zero_right (x : G) : rp x 0 = 1 := by
    induction x using QuotientAddGroup.induction_on
    rw [← QuotientAddGroup.mk_zero, hrp_mk]; simp [New.RealComplexForm.riemannPhase]
  have hrp_neg_left (x y : G) : rp (-x) y = (rp x y)⁻¹ := by
    have h := hrp_add_left (-x) x y; rw [neg_add_cancel, hrp_zero_left] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  let M : AddSubgroup G := q.range
  let M₀ : AddSubgroup M := (q.rangeRestrict.comp Lg.subtype).range
  have h_ker_Lg (s : H) : (∀ l ∈ Lg, rp (q s) (q l) = 1) → s ∈ Lg := fun h_all ↦ by
    by_contra hs_not
    have h_sum0 := congrArg (algebraMap O ℂ) (hc.sum_sq_eq_zero s hs_not)
    rw [map_sum, map_zero] at h_sum0
    have h_all' (l' : Lg) : algebraMap O ℂ (c s l'.1 ^ 2) = 1 := by
      rw [h_rp_eq]; exact (hrp_mk ⟨b s, hb_dual s⟩ ⟨b l'.1, hb_dual l'.1⟩).symm.trans (h_all l'.1 l'.2)
    have h_sum1 : ∑ l : Lg, algebraMap O ℂ (c s l.1 ^ 2) = (Nat.card Lg : ℂ) := by simp [h_all']
    exact (Nat.cast_ne_zero (R := ℂ)).mpr (Nat.card_pos (α := Lg)).ne' (h_sum1.symm.trans h_sum0)
  have h_comap : (QuotientAddGroup.mk' M₀ |>.comp q.rangeRestrict).ker = Lg := by
    ext s
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨?_, fun hs ↦ ⟨⟨s, hs⟩, rfl⟩⟩
    rintro ⟨⟨l, hl⟩, hql⟩
    refine h_ker_Lg s fun l' hl' ↦ ?_
    change rp (q s) (QuotientAddGroup.mk ⟨b l', hb_dual l'⟩) = 1
    rw [show q s = q l from congrArg Subtype.val hql.symm]
    change rp (QuotientAddGroup.mk ⟨b l, hb_dual l⟩) (QuotientAddGroup.mk ⟨b l', hb_dual l'⟩) = 1
    rw [hrp_mk, ← h_rp_eq, hc_one_Lg hl hl', one_pow, map_one]
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype M₀ := Fintype.ofFinite M₀
  let _ : Fintype (M ⧸ M₀) := Fintype.ofFinite (M ⧸ M₀)
  let _ : Fintype (H ⧸ Lg) := Fintype.ofFinite (H ⧸ Lg)
  have h_quot_equiv (K₁ K₂ : AddSubgroup H) (hK : K₁ = K₂) : Nonempty (H ⧸ K₁ ≃ H ⧸ K₂) := by
    subst hK; exact ⟨Equiv.refl _⟩
  have h_card_quot : Nat.card (H ⧸ Lg) = Nat.card (M ⧸ M₀) := by
    obtain ⟨e_K⟩ := h_quot_equiv Lg _ h_comap.symm
    exact Nat.card_congr (e_K.trans (QuotientAddGroup.quotientKerEquivOfSurjective
      (QuotientAddGroup.mk' M₀ |>.comp q.rangeRestrict)
      ((QuotientAddGroup.mk'_surjective M₀).comp q.rangeRestrict_surjective)).toEquiv)
  let ψ_fun (m : M) : AddChar M₀ ℂ :=
    { toFun := fun l ↦ rp m.1 l.1.1
      map_zero_eq_one' := hrp_zero_right m.1
      map_add_eq_mul' := fun l₁ l₂ ↦ hrp_add_right m.1 l₁.1.1 l₂.1.1 }
  have hψ_well (m₁ m₂ : M) (h12 : (QuotientAddGroup.leftRel M₀).r m₁ m₂) : ψ_fun m₁ = ψ_fun m₂ := by
    rw [QuotientAddGroup.leftRel_apply] at h12
    obtain ⟨⟨l₀, hl₀⟩, hl₀_eq⟩ := h12
    ext ⟨l, ⟨⟨t, ht⟩, rfl⟩⟩
    have hm1 : m₁.1 = m₂.1 + (-q l₀) := by
      have h_sub := congrArg Subtype.val hl₀_eq
      change q l₀ = (-m₁).1 + m₂.1 at h_sub
      rw [AddSubgroup.coe_neg] at h_sub
      rw [h_sub]; abel
    change rp m₁.1 (q t) = rp m₂.1 (q t)
    rw [hm1, hrp_add_left, hrp_neg_left]
    have h1 : rp (q l₀) (q t) = 1 := by
      change rp (QuotientAddGroup.mk ⟨b l₀, hb_dual l₀⟩) (QuotientAddGroup.mk ⟨b t, hb_dual t⟩) = 1
      rw [hrp_mk, ← h_rp_eq, hc_one_Lg hl₀ ht, one_pow, map_one]
    rw [h1, inv_one, mul_one]
  let ψ : M ⧸ M₀ → AddChar M₀ ℂ := Quotient.lift ψ_fun hψ_well
  have hψ_inj : Function.Injective ψ := by
    intro x₁ x₂ hx
    induction x₁ using QuotientAddGroup.induction_on with | H m₁ =>
    induction x₂ using QuotientAddGroup.induction_on with | H m₂ =>
    obtain ⟨s₁, hs₁⟩ := m₁.2; obtain ⟨s₂, hs₂⟩ := m₂.2
    have hs_mem : s₂ - s₁ ∈ Lg := h_ker_Lg (s₂ - s₁) fun l hl ↦ by
      have h_ev := congrArg (fun χ : AddChar M₀ ℂ ↦ χ ⟨q.rangeRestrict l, ⟨⟨l, hl⟩, rfl⟩⟩) hx
      change rp m₁.1 (q l) = rp m₂.1 (q l) at h_ev
      rw [map_sub, sub_eq_add_neg, hrp_add_left, hrp_neg_left, hs₁, hs₂, h_ev, mul_inv_cancel₀]
      rw [← hs₂]
      change rp (QuotientAddGroup.mk ⟨b s₂, hb_dual s₂⟩) (QuotientAddGroup.mk ⟨b l, hb_dual l⟩) ≠ 0
      rw [hrp_mk, New.RealComplexForm.riemannPhase]; exact Circle.coe_ne_zero _
    rw [QuotientAddGroup.eq]
    refine ⟨⟨s₂ - s₁, hs_mem⟩, Subtype.ext ?_⟩
    change q (s₂ - s₁) = (-m₁ + m₂).1
    rw [map_sub, AddSubgroup.coe_add, AddSubgroup.coe_neg, ← hs₁, ← hs₂]; abel
  have h_lin : LinearIndependent ℂ (fun x : M ⧸ M₀ ↦ ((ψ x).toMonoidHom : Multiplicative M₀ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative M₀) ℂ).comp (fun x ↦ (ψ x).toMonoidHom)
      fun x y h ↦ hψ_inj (by ext a; exact congrArg (fun f ↦ f (.ofAdd a)) h)
  have h_le_M0 : Fintype.card (M ⧸ M₀) ≤ Fintype.card M₀ := by
    simpa [Module.finrank_fintype_fun_eq_card] using h_lin.fintype_card_le_finrank
  have hd_le : Module.finrank ℂ (a.B.thetaSpace a.χ) ≤ Fintype.card (H ⧸ Lg) := by
    let θ_img : Submodule ℂ (carayolTangentSpace F → ℂ) :=
      Submodule.span ℂ (Set.range fun s : H ⧸ Lg ↦ (a.θ · s.out))
    have h_sub_img : a.B.thetaSpace a.χ ≤ θ_img := by
      rw [← a.span_theta, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      dsimp only
      let s₀ : H ⧸ Lg := QuotientAddGroup.mk t
      have hl : t - s₀.out ∈ Lg := (QuotientAddGroup.eq_iff_sub_mem).mp (QuotientAddGroup.out_eq' s₀).symm
      have h_eq_t : U s₀.out (New.Variety.coordSection hN (t - s₀.out)) =
          U s₀.out (New.Variety.coordSection hN 0) := by rw [hc.coordSection_eq_of_mem _ hl]
      rw [hU_coord, hU_coord, add_sub_cancel, add_zero, (c s₀.out).map_zero_eq_one, one_smul] at h_eq_t
      have hT_eq := congrArg T h_eq_t
      rw [map_smul, hT_coord, hT_coord] at hT_eq
      have h_u : algebraMap O ℂ (c s₀.out (t - s₀.out)) ≠ 0 :=
        ((c s₀.out).val_isUnit _).map (algebraMap O ℂ) |>.ne_zero
      have h_fun : (fun z ↦ a.θ z t) = (algebraMap O ℂ (c s₀.out (t - s₀.out)))⁻¹ • (fun z ↦ a.θ z s₀.out) := by
        ext z
        have hz := congrFun hT_eq z
        simp only [Pi.smul_apply, Algebra.smul_def] at hz
        rw [Pi.smul_apply, smul_eq_mul, ← hz, inv_mul_cancel_left₀ h_u]
      rw [h_fun]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s₀, rfl⟩)
    have _ : Module.Finite ℂ (a.B.thetaSpace a.χ) := a.hasThetaCoords.isAppellHumbert.finite_thetaSpace
    have _ : Module.Finite ℂ θ_img := Module.Finite.span_of_finite ℂ (Set.finite_range _)
    let _ : Fintype (Set.range fun s : H ⧸ Lg ↦ (a.θ · s.out)) := Set.Finite.fintype (Set.finite_range _)
    let _ := Classical.decEq (carayolTangentSpace F → ℂ)
    exact (Submodule.finrank_mono h_sub_img).trans ((finrank_span_le_card _).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le))
  have hG_card : Nat.card G = Module.finrank ℂ (a.B.thetaSpace a.χ) ^ 2 :=
    a.hasThetaCoords.isAppellHumbert.finrank_thetaSpace_sq.symm
  have hM_top : M = ⊤ := by
    have hM_card : Nat.card M = Nat.card (M ⧸ M₀) * Nat.card M₀ :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup M₀
    have h_le : Nat.card G ≤ Nat.card M := by
      simp only [Nat.card_eq_fintype_card] at hG_card hM_card h_card_quot ⊢
      nlinarith [hd_le, h_le_M0, hG_card, hM_card, h_card_quot]
    exact AddSubgroup.eq_top_of_card_eq M
      ((Nat.card_le_card_of_injective _ Subtype.coe_injective).antisymm h_le)
  refine ⟨hc.isUnit_card, fun x hx ↦ ?_⟩
  obtain ⟨s, hs⟩ : QuotientAddGroup.mk ⟨x, hx⟩ ∈ M := hM_top ▸ trivial
  have hx_sub : x - b s ∈ a.uniformisation.lattice :=
    show ⟨x, hx⟩ - ⟨b s, hb_dual s⟩ ∈ L_sub from QuotientAddGroup.eq_iff_sub_mem.mp hs.symm
  have hx_exp : a.uniformisation.expMap x = a.uniformisation.expMap (b s) := by
    rw [← sub_add_cancel x (b s), map_add, (a.uniformisation.eq_zero_iff _).mp hx_sub, zero_add]
  refine ⟨?_, U s, by simpa [hx_exp] using hU_lift s, Submodule.span_le.mpr ?_⟩
  · rw [a.uniformisation.eq_zero_iff, map_nsmul, hx_exp, hb_exp s, ← map_nsmul,
      show Nat.card H • s = 0 from by rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero, map_zero]
  · rintro _ ⟨t, rfl⟩
    change (U s) (New.Variety.coordSection hN t) ∈ Submodule.span O (Set.range (New.Variety.coordSection hN))
    rw [hU_coord]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s + t, rfl⟩)

end Periodic

end Helpers

end Lib.HilbertGalois.Carayol
