module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMUniversalAbelian
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Concrete RM Family Packaging with Good-Reduction Arc Property

Adapts `exists_rmConcreteFamily` from `RMThetaJointHolomorphic` to also export the
good-reduction-arc conjunct `RMGoodReductionArcProp` from `exists_rmUniversalFamily`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmIntAction_rmLevelLift_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (M : ℕ)
    (τ : HilbertHalfSpace F) (d : 𝓞 F) (ω : RMLevelIndex P e M) :
    rmIntAction d (rmLevelLift P e M τ ω) - rmLevelLift P e M τ (rmLevelIndexSmul P e M d ω) ∈ rmLattice P τ := by
  classical
  let ω' := rmLevelIndexSmul P e M d ω; let x0 : F := if ω.1 = 0 then 0 else rmThetaLift P e M ω.1
  let x1 : F := if ω.2 = 0 then 0 else rmDualLift1 P e M ω.2; let y0 : F := if ω'.1 = 0 then 0 else rmThetaLift P e M ω'.1
  let y1 : F := if ω'.2 = 0 then 0 else rmDualLift1 P e M ω'.2
  have hl0 (a : RMThetaIndex P e M) : rmThetaLift P e M a - (if a = 0 then 0 else rmThetaLift P e M a) ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h <;> [simpa [h] using rmThetaLift_zero_mem_lat P e M; simp]
  have hl1 (b : RMDualIndex1 P e M) : rmDualLift1 P e M b - (if b = 0 then 0 else rmDualLift1 P e M b) ∈ rmLatIdeal1 P := by
    split_ifs with h <;> [simpa [h] using (show rmDualLift1 P e M (0 : RMDualIndex1 P e M) ∈ rmLatIdeal1 P from
      (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp (Quotient.out_eq (0 : RMDualIndex1 P e M))); simp]
  have hd0 : (d : F) * x0 - y0 ∈ rmLatIdeal0 (F := F) := by
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) d (hl0 ω.1); rw [Algebra.smul_def] at hsm
    rw [show (d : F) * x0 - y0 = -((d : F) * (rmThetaLift P e M ω.1 - x0)) + ((d : F) * rmThetaLift P e M ω.1 - rmThetaLift P e M ω'.1) + (rmThetaLift P e M ω'.1 - y0) by ring]
    exact add_mem (add_mem (neg_mem hsm) ((Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e M))).mp (Quotient.out_eq ω'.1).symm)) (hl0 ω'.1)
  have hd1 : (d : F) * x1 - y1 ∈ rmLatIdeal1 P := by
    have hsm := Submodule.smul_mem ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) d (hl1 ω.2); rw [Algebra.smul_def] at hsm
    rw [show (d : F) * x1 - y1 = -((d : F) * (rmDualLift1 P e M ω.2 - x1)) + ((d : F) * rmDualLift1 P e M ω.2 - rmDualLift1 P e M ω'.2) + (rmDualLift1 P e M ω'.2 - y1) by ring]
    exact add_mem (add_mem (neg_mem hsm) ((Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp (Quotient.out_eq ω'.2).symm)) (hl1 ω'.2)
  rw [show rmIntAction d (rmLevelLift P e M τ ω) - rmLevelLift P e M τ ω' = rmPeriodMap τ ![(d : F) * x0 - y0, (d : F) * x1 - y1] by
    rw [rmLevelLift, rmIntAction_rmPeriodMap, rmLevelLift, ← map_sub]; congr 1; ext j; fin_cases j <;> rfl]
  exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨hd0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hd1⟩, rfl⟩

private lemma isReduced_of_flat_of_isDense_isIntegral_fibre {X S : Scheme.{0}}
    (f : X ⟶ S) [Flat f] [IsReduced S] {η : Spec (CommRingCat.of ℂ) ⟶ S}
    (hη_dense : IsDenseFamily (fun _ : Unit ↦ η)) (h_fib : IsReduced (pullback f η)) : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ (f x))
    obtain ⟨W, hW, hxW, hWU0⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxU); have hWU : W ≤ f ⁻¹ᵁ U := hWU0
    obtain ⟨_, hs₀U⟩ := hη_dense.exists_mem_open U.isOpen ⟨f x, hfxU⟩; have hηU : LandsIn η U := landsIn_iff_mem.mpr hs₀U
    let ψ : Γ(S, U) ⟶ CommRingCat.of ℂ := New.PointFn.evalSection η hηU
    have hψ_comp : Spec.map ψ ≫ hU.fromSpec = η := New.PointFn.map_evalSection_fromSpec hU hηU; have h_sep : New.IsSeparatingFamily (fun _ : Unit ↦ η) := ⟨inferInstance, hη_dense⟩
    have hψ_inj : Function.Injective ψ.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_ext := h_sep.pointFn_ext (New.PointFn.isRegularOn_ofSection a) (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
        (fun _ _ ↦ by rw [New.PointFn.ofSection_eq hηU, New.PointFn.ofSection_eq hηU, map_zero]; exact ha) Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec, New.PointFn.ofSection_map_fromSpec] at h_ext
    let A : Type := Γ(S, U); let B : Type := Γ(X, W); let : CommRing A := inferInstance; let : CommRing B := inferInstance
    algebraize [(f.appLE U W hWU).hom, ψ.hom]; have h_mod_flat : Module.Flat A B := HasRingHomProperty.appLE @Flat f inferInstance ⟨U, hU⟩ ⟨W, hW⟩ hWU
    have h_inc_inj : Function.Injective (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := ℂ)).toRingHom := by
      have h_comp := (Module.Flat.lTensor_preserves_injective_linearMap (M := B) (Algebra.linearMap A ℂ) hψ_inj).comp (TensorProduct.rid A B).symm.injective
      intro b₁ b₂ hb; apply h_comp
      change LinearMap.lTensor (R := A) B (Algebra.linearMap A ℂ) (b₁ ⊗ₜ[A] (1 : A)) = LinearMap.lTensor (R := A) B (Algebra.linearMap A ℂ) (b₂ ⊗ₜ[A] (1 : A))
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; exact hb
    let P0 := pullback (Spec.map (f.appLE U W hWU)) (Spec.map ψ)
    let g : P0 ⟶ pullback f η := pullback.lift (pullback.fst _ _ ≫ hW.fromSpec) (pullback.snd _ _)
      (by rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc, pullback.condition, Category.assoc, hψ_comp])
    have hg_pb : IsPullback g (pullback.fst _ _) (pullback.fst f η) hW.fromSpec :=
      ⟨⟨by simp [g]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd f η) ((cancel_mono hU.fromSpec).1 (by
          rw [Category.assoc, Category.assoc, hψ_comp, hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc, ← s.condition, Category.assoc, pullback.condition, Category.assoc])))
        (fun s ↦ by apply pullback.hom_ext <;> simp [g, s.condition]) (fun s ↦ by simp)
        (fun s m hm₁ hm₂ ↦ by apply pullback.hom_ext; · { simpa [g] using hm₂ }; · { rw [pullback.lift_snd, ← hm₁, Category.assoc]; simp [g] })⟩⟩
    have hg_open : IsOpenImmersion g := MorphismProperty.of_isPullback hg_pb.flip inferInstance
    have : IsReduced P0 := isReduced_of_isOpenImmersion g; have : IsReduced (Spec (CommRingCat.of (TensorProduct A B ℂ))) := isReduced_of_isOpenImmersion (pullbackSpecIso A B ℂ).inv
    have : _root_.IsReduced (TensorProduct A B ℂ) := isReduced_of_injective (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct A B ℂ))).inv.hom (ConcreteCategory.bijective_of_isIso _).1
    have : _root_.IsReduced B := isReduced_of_injective _ h_inc_inj; have : IsReduced (Spec (CommRingCat.of B)) := inferInstance
    obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW; exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
  exact isReduced_of_isReduced_stalk X

/-- The exported good-reduction-arc property of `exists_rmUniversalFamily` (`RMUniversalAbelian.lean:81-86`). -/
def RMGoodReductionArcProp {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) : Prop :=
  ∀ (τ : HilbertHalfSpace F) {v : Valuation ℂ NNReal},
    HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) v r →
    v (Nat.card (RMLevelIndex P e (r * r * n))) = 1 →
    ∀ α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left,
      specMap v.valuationSubring.subtype ≫ α = (C.point τ).left → LandsIn α X.U_ab

/-- `exists_rmConcreteFamily` (`RMThetaJointHolomorphic.lean:143`), keeping the good-reduction-arc
conjunct of `exists_rmUniversalFamily`. -/
theorem exists_rmConcreteFamily_goodArc (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    (C0 : RMNullClosure P he hn hr (by omega) i ιO) :
    ∃ (X : RMConcreteFamily P he hn hr (by omega) i ιO C)
      (fam : RMUniversalFamily F X.U_ab.toScheme C0.scheme.left),
      fam.abelian.toOver = X.A_U ∧
      (∀ τ : HilbertHalfSpace F, X.ηU τ ≫ fam.thetaNullProj = (C0.point τ).left) ∧
      RMGoodReductionArcProp X := by
  obtain ⟨U_ab, fam, hAb, hMod, N_U, ηU, h_peak, h_dim, hN_U, h_par, _, h_pt, hu_all, ⟨σ, hσ_pull⟩, h_goodArc⟩ :=
    exists_rmUniversalFamily P he hn hr hr3 hpad i h_deg ιO hT C C0
  let u (τ : HilbertHalfSpace F) := Classical.choose (hu_all τ); have hu_spec (τ : HilbertHalfSpace F) := Classical.choose_spec (hu_all τ)
  obtain ⟨τ₀, hτ₀_spec, hτ₀_dense⟩ := exists_generic_rmHalfSpace P he hn hr (by omega) i ιO C
  have h_pt_eq (τ' : HilbertHalfSpace F) : U_ab.ι (ηU τ' (IsLocalRing.closedPoint ℂ)) = (C.point τ').left (IsLocalRing.closedPoint ℂ) := by
    rw [← Scheme.Hom.comp_apply (ηU τ') U_ab.ι (IsLocalRing.closedPoint ℂ), (h_pt τ').1]
  have h_spec_U (τ : HilbertHalfSpace F) : ηU τ₀ (IsLocalRing.closedPoint ℂ) ⤳ ηU τ (IsLocalRing.closedPoint ℂ) := by
    rw [← U_ab.ι.isOpenEmbedding.isInducing.specializes_iff, h_pt_eq, h_pt_eq]; exact hτ₀_spec τ
  have h_dense_U : IsDenseFamily (fun _ : Unit ↦ ηU τ₀) := by
    rw [IsDenseFamily, denseRange_iff_closure_range, U_ab.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
    rw [show (fun x : U_ab.toScheme ↦ U_ab.ι x) ∘ (fun _ : Unit ↦ ηU τ₀ (IsLocalRing.closedPoint ℂ)) =
      fun _ : Unit ↦ (C.point τ₀).left (IsLocalRing.closedPoint ℂ) from funext fun _ ↦ h_pt_eq τ₀, hτ₀_dense.closure_range, Set.preimage_univ]
  have hU_red : IsReduced U_ab.toScheme := by have : IsReduced C.scheme.left := C.isSeparatingFamily.1; exact isReduced_of_isOpenImmersion U_ab.ι
  have hσ_at (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
      toUnit (Over.mk (ηU τ)) ≫ σ ω = (isGroupBaseChange_counit (O := 𝓞 F) (A := fam.abelian.toOver) (ηU τ)).pointEquiv
        ((u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := fam.abelian.toOver) (ηU τ)
    let t_pt : (Over.map (ηU τ)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ fam.abelian.toOver := toUnit (Over.mk (ηU τ)) ≫ σ ω
    let p := gbc.pointEquiv.symm t_pt; let q := (u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)
    suffices h_eq : p = q from gbc.pointEquiv.symm_apply_eq.mp h_eq
    refine OverMorphism.ext ((hN_U.of_isPullback gbc.isPullback).eq_of_isHomogeneousCoords
      (p.w.trans q.w.symm) ?_ ((hu_spec τ).1.hasFieldCoords _) (LineBundle.exists_landsIn _ _))
    have hp_left : p.left ≫ ((Over.mapPullbackAdj (ηU τ)).counit.app fam.abelian.toOver).left = ηU τ ≫ (σ ω).left := by
      have h_app := congrArg CommaMorphism.left (gbc.pointEquiv.apply_symm_apply t_pt); rwa [gbc.pointEquiv_apply] at h_app
    rw [LineBundle.IsHomogeneousCoords.pull_iff, hp_left, ← LineBundle.IsHomogeneousCoords.pull_iff, hσ_pull ω,
      LineBundle.IsHomogeneousCoords.pull_iff, (h_pt τ).1]
    exact isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ ω
  have hη_sep : IsSeparatingFamily fun _ : Unit ↦ (toUnit (Over.mk (ηU τ₀))).left := ⟨hU_red, h_dense_U⟩; have : IsProper fam.abelian.toOver.hom := hN_U.isProper
  have hσ_add (ω₁ ω₂ : RMLevelIndex P e (r ^ i * (r * r * n))) : σ (ω₁ + ω₂) = σ ω₁ + σ ω₂ := by
    refine hη_sep.hom_ext fun _ ↦ sub_eq_zero.1 ?_; rw [comp_add, hσ_at, hσ_at, hσ_at]
    change (isGroupBaseChange_counit (O := 𝓞 F) (A := fam.abelian.toOver) (ηU τ₀)).pointEquiv _ - (_ + _) = 0
    rw [← map_add, ← map_add, ← map_sub, ← map_sub, ((u τ₀).eq_zero_iff _).mp ((hu_spec τ₀).2.1 ▸ neg_mem_iff.mp (by simpa [neg_sub] using rmLevelLift_add_sub_mem' P e (r ^ i * (r * r * n)) τ₀ ω₁ ω₂)), map_zero]
  have hσ_smul (d : 𝓞 F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : σ (rmLevelIndexSmul P e (r ^ i * (r * r * n)) d ω) = d • σ ω := by
    refine hη_sep.hom_ext fun _ ↦ sub_eq_zero.1 ?_; rw [ModuleObj.comp_smul, hσ_at, hσ_at]
    change (isGroupBaseChange_counit (O := 𝓞 F) (A := fam.abelian.toOver) (ηU τ₀)).pointEquiv _ - d • _ = 0
    rw [← map_smul, ← (hu_spec τ₀).2.2 d _, ← map_sub, ← map_sub, ((u τ₀).eq_zero_iff _).mp ((hu_spec τ₀).2.1 ▸ neg_mem_iff.mp (by simpa [neg_sub] using rmIntAction_rmLevelLift_sub_mem P e (r ^ i * (r * r * n)) τ₀ d ω)), map_zero]
  let instF := ‹Fintype (RMLevelIndex P e (r * r * n))›
  refine ⟨{ U_ab := U_ab, A_U := fam.abelian.toOver, isAbelian := hAb, rmModule := hMod, N_U := N_U, ηU := ηU, σ := σ, u := u,
            peak := (by intro inst; rw [Subsingleton.elim inst instF]; exact h_peak), relDim := h_dim, embeds := hN_U, parallelogram := h_par,
            ηU_eq := fun τ ↦ (h_pt τ).1, u_theta := fun τ ↦ (hu_spec τ).1, u_lattice := fun τ ↦ (hu_spec τ).2.1, u_smul := fun τ ↦ (hu_spec τ).2.2,
            σ_pull := hσ_pull, σ_at := hσ_at, σ_add := hσ_add, σ_smul := hσ_smul, τ₀ := τ₀, τ₀_spec := h_spec_U, τ₀_dense := h_dense_U, eU_sep := ?_ },
    fam, rfl, (fun τ ↦ (h_pt τ).2), h_goodArc⟩
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := fam.abelian.toOver) (ηU τ₀)
  have hAb₀ : New.IsAbelianScheme ((Over.pullback (ηU τ₀)).obj fam.abelian.toOver) :=
    New.IsAbelianScheme.mk (toSmooth := MorphismProperty.of_isPullback gbc.isPullback hAb.toSmooth) (toIsProper := MorphismProperty.of_isPullback gbc.isPullback hAb.toIsProper)
      fun m hm ↦ MorphismProperty.of_isPullback (.of_bot (by simp_rw [Over.w, gbc.isPullback]) (gbc.nsmul_id_comp m).symm gbc.isPullback) (hAb.nsmul_surjective m hm)
  have : AlgebraicGeometry.IsIntegral ((Over.pullback (ηU τ₀)).obj fam.abelian.toOver).left := inferInstance
  have h_fib_red : IsReduced (pullback fam.abelian.toOver.hom (ηU τ₀)) := by change IsReduced ((Over.pullback (ηU τ₀)).obj fam.abelian.toOver).left; infer_instance
  have : Smooth fam.abelian.toOver.hom := hAb.toSmooth; have : LocallyOfFiniteType fam.abelian.toOver.hom := inferInstance
  refine ⟨isReduced_of_flat_of_isDense_isIntegral_fibre fam.abelian.toOver.hom h_dense_U h_fib_red,
    h_dense_U.of_fibres fam.abelian.toOver.hom fam.abelian.toOver.hom.isOpenMap fun _ y hy ↦ ?_⟩
  let t_pt : (Over.map (ηU τ₀)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ fam.abelian.toOver := Over.homMk y hy
  obtain ⟨z, hz⟩ := (u τ₀).surjective (gbc.pointEquiv.symm t_pt); refine ⟨(τ₀, z), ?_⟩
  have h_eq := congrArg (fun x ↦ (gbc.pointEquiv x).left) hz; rw [gbc.pointEquiv_apply] at h_eq; exact h_eq.trans (congrArg CommaMorphism.left (gbc.pointEquiv.apply_symm_apply t_pt))
