module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelClosure
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
public import Lib.Shimura.AbelianScheme.Pairings
import Lib.Adelic.Hecke.ClassSums
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMUniversalAbelian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Concrete RM Family Packaging and Joint Holomorphicity of RM Uniformisations

Packages the concrete RM universal abelian family into `RMConcreteFamily` (inhabited by
`exists_rmConcreteFamily`) and proves joint complex-analyticity of RM theta coordinates and
uniformisations in `(τ, z)`.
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

/-- Concrete universal RM abelian family over an open abelian locus `U_ab ⊆ C.scheme.left`,
unconditionally inhabited by `exists_rmConcreteFamily` from `W2f.exists_rmUniversalFamily`. -/
structure RMConcreteFamily (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    (C : RMLevelClosure P he hn hr hr1 i ιO) : Type 1 where
  U_ab : C.scheme.left.Opens
  A_U : Over U_ab.toScheme
  [isAbelian : New.IsAbelianScheme A_U]
  [rmModule : ModuleObj (𝓞 F) A_U]
  N_U : LineBundle A_U.left (RMLevelIndex P e (r * r * n))
  ηU : HilbertHalfSpace F → (Spec (CommRingCat.of ℂ) ⟶ U_ab.toScheme)
  σ : RMLevelIndex P e (r ^ i * (r * r * n)) → (𝟙_ (Over U_ab.toScheme) ⟶ A_U)
  u : ∀ τ : HilbertHalfSpace F,
    Uniformisation ((Over.pullback (ηU τ)).obj A_U) (RMComplexSpace F)
  peak : ∀ [Fintype (RMLevelIndex P e (r * r * n))],
    U_ab ≤ peakChartsOpen (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
      (levelCoordBundle C)
  relDim : SmoothOfRelativeDimension (Module.finrank ℚ F) A_U.hom
  embeds : N_U.IsProjEmbedding A_U.hom
  parallelogram : N_U.picClass.ParallelogramLaw
  ηU_eq : ∀ τ : HilbertHalfSpace F, ηU τ ≫ U_ab.ι = (C.point τ).left
  u_theta : ∀ τ : HilbertHalfSpace F,
    HasThetaCoords (u τ).lattice (atGeneric (u τ).expMap)
      (N_U.pull ((Over.mapPullbackAdj (ηU τ)).counit.app A_U).left)
      (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ)
      (flip (rmLevelThetaCoord P e n r τ))
  u_lattice : ∀ τ : HilbertHalfSpace F, (u τ).lattice = rmLattice P τ
  u_smul : ∀ (τ : HilbertHalfSpace F) (d : 𝓞 F) (z : RMComplexSpace F),
    (u τ).expMap (rmIntAction d z) = d • (u τ).expMap z
  σ_pull : ∀ ω, N_U.pull (σ ω).left = (levelCoordBundle C ω).pull U_ab.ι
  σ_at : ∀ (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F),
    toUnit (Over.mk (ηU τ)) ≫ σ ω =
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A_U) (ηU τ)).pointEquiv
        ((u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))
  σ_add : ∀ ω₁ ω₂, σ (ω₁ + ω₂) = σ ω₁ + σ ω₂
  σ_smul : ∀ (d : 𝓞 F) ω, σ (rmLevelIndexSmul P e (r ^ i * (r * r * n)) d ω) = d • σ ω
  τ₀ : HilbertHalfSpace F
  τ₀_spec : ∀ τ : HilbertHalfSpace F,
    ηU τ₀ (IsLocalRing.closedPoint ℂ) ⤳ ηU τ (IsLocalRing.closedPoint ℂ)
  τ₀_dense : IsDenseFamily (fun _ : Unit ↦ ηU τ₀)
  eU_sep : IsSeparatingFamily fun s : HilbertHalfSpace F × RMComplexSpace F ↦
    ((isGroupBaseChange_counit (O := 𝓞 F) (A := A_U) (ηU s.1)).pointEquiv
      ((u s.1).expMap s.2)).left

attribute [instance] RMConcreteFamily.isAbelian RMConcreteFamily.rmModule RMConcreteFamily.relDim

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

/-- Concrete inhabitation of `RMConcreteFamily` directly from `W2f.exists_rmUniversalFamily`. -/
theorem exists_rmConcreteFamily (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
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
      (∀ τ : HilbertHalfSpace F, X.ηU τ ≫ fam.thetaNullProj = (C0.point τ).left) := by
  obtain ⟨U_ab, fam, hAb, hMod, N_U, ηU, h_peak, h_dim, hN_U, h_par, _, h_pt, hu_all, ⟨σ, hσ_pull⟩, _⟩ :=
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
    fam, rfl, fun τ ↦ (h_pt τ).2⟩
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

theorem rmClassicalTheta_joint_analyticAt {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (r : ℕ) (a : F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) (z₀ : RMComplexSpace F) :
    AnalyticAt ℂ
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        rmClassicalTheta e n (fun w ↦ UpperHalfPlane.ofComplex (q.1 w)) a ((r : ℂ) • q.2))
      (τ₀, z₀) := by
  classical
  have : Countable (𝓞 F) := (RingOfIntegers.basis F).repr.toEquiv.injective.countable
  let : MeasurableSpace (𝓞 F) := ⊤; let : MeasurableSingletonClass (𝓞 F) := ⟨fun _ ↦ trivial⟩
  let m₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (τ₀ w).im) / 2
  have hm₀ : 0 < m₀ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hτ₀ w)
  let R : ℝ := (r : ℝ) * (‖z₀‖ + 1); let c (w : InfinitePlace F) : ℝ := Real.pi * (n : ℝ) * realEmb w e
  have hc (w : InfinitePlace F) : 0 < c w := mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ c w * (m₀ / 2); have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ mul_pos (hc w) (half_pos hm₀)
  let K : ℝ := Real.exp (∑ w : InfinitePlace F, c w * (2 * R ^ 2 / m₀))
  let term (q : (InfinitePlace F → ℂ) × RMComplexSpace F) (m : 𝓞 F) : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((m : F) + a) : ℂ) ^ 2 * q.1 w + 2 * (realEmb w ((m : F) + a) : ℂ) * ((r : ℂ) * q.2 w)))
  let g (m : 𝓞 F) : ℝ := K * Real.exp (-δ * ∑ w : InfinitePlace F, realEmb w ((m : F) + a) ^ 2)
  have h_im_pos {τ : InfinitePlace F → ℂ} (hτ : τ ∈ Metric.ball τ₀ m₀) (w : InfinitePlace F) : m₀ < (τ w).im := by
    have hdiff : |(τ w - τ₀ w).im| < m₀ := (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm (τ - τ₀) w).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hτ))
    have h2 : 2 * m₀ ≤ (τ₀ w).im := by have := Finset.inf'_le (fun v : InfinitePlace F ↦ (τ₀ v).im) (Finset.mem_univ w); dsimp [m₀] at *; linarith
    linarith [(abs_lt.mp hdiff).1, show (τ w - τ₀ w).im = (τ w).im - (τ₀ w).im from rfl]
  have hterm_bd {q : (InfinitePlace F → ℂ) × RMComplexSpace F} (hq : q ∈ Metric.ball τ₀ m₀ ×ˢ Metric.ball z₀ 1) (m : 𝓞 F) : ‖term q m‖ ≤ g m := by
    rw [Complex.norm_exp]; dsimp only [g, K]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((m : F) + a) : ℂ) ^ 2 * q.1 w + 2 * (realEmb w ((m : F) + a) : ℂ) * ((r : ℂ) * q.2 w))).re =
        ∑ w : InfinitePlace F, -(c w * (realEmb w ((m : F) + a) ^ 2 * (q.1 w).im + 2 * realEmb w ((m : F) + a) * ((r : ℝ) * (q.2 w).im))) := by
      rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [c, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_zero, zero_add, ← Complex.ofReal_pow]; ring
    rw [hre, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun w _ ↦ ?_
    have hzR : ‖q.2‖ ≤ ‖z₀‖ + 1 := by have h1 : ‖q.2 - z₀‖ < 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using hq.2); have h2 := norm_add_le (q.2 - z₀) z₀; rw [sub_add_cancel] at h2; linarith
    have hzw : |(r : ℝ) * (q.2 w).im| ≤ R := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]; exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm q.2 w).trans hzR)) (Nat.cast_nonneg r)
    have hsq : 0 ≤ m₀ / 2 * (|realEmb w ((m : F) + a)| - 2 * R / m₀) ^ 2 := mul_nonneg (half_pos hm₀).le (sq_nonneg _)
    have hid : m₀ / 2 * (|realEmb w ((m : F) + a)| - 2 * R / m₀) ^ 2 = m₀ / 2 * realEmb w ((m : F) + a) ^ 2 - 2 * R * |realEmb w ((m : F) + a)| + 2 * R ^ 2 / m₀ := by rw [sub_sq, sq_abs]; field_simp [hm₀.ne']
    have habs : -(|realEmb w ((m : F) + a)| * R) ≤ realEmb w ((m : F) + a) * ((r : ℝ) * (q.2 w).im) := (abs_le.mp ((abs_mul (realEmb w ((m : F) + a)) ((r : ℝ) * (q.2 w).im)).symm ▸ mul_le_mul_of_nonneg_left hzw (abs_nonneg _))).1
    have him_le : m₀ * realEmb w ((m : F) + a) ^ 2 ≤ (q.1 w).im * realEmb w ((m : F) + a) ^ 2 := mul_le_mul_of_nonneg_right (h_im_pos hq.1 w).le (sq_nonneg _)
    have hcomp : m₀ / 2 * realEmb w ((m : F) + a) ^ 2 - 2 * R ^ 2 / m₀ ≤ realEmb w ((m : F) + a) ^ 2 * (q.1 w).im + 2 * realEmb w ((m : F) + a) * ((r : ℝ) * (q.2 w).im) := by linarith
    have hδw : δ ≤ c w * (m₀ / 2) := Finset.inf'_le _ (Finset.mem_univ w); nlinarith [hc w, sq_nonneg (realEmb w ((m : F) + a)), hcomp]
  have hg_sum : Summable g := by
    let τc : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (δ / c w), by simp [div_pos hδ (hc w)]⟩
    refine (Complex.reCLM.summable (summable_rmThetaTerm he hn τc a 0)).mul_left K |>.congr fun m ↦ ?_
    have hexp : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((m : F) + a) : ℂ) ^ 2 * (τc w : ℂ) + 2 * (realEmb w ((m : F) + a) : ℂ) * (0 : RMComplexSpace F) w) = ((-δ * ∑ w : InfinitePlace F, realEmb w ((m : F) + a) ^ 2 : ℝ) : ℂ) := by
      simp only [τc, Pi.zero_apply, mul_zero, add_zero, Finset.mul_sum]; push_cast; refine Finset.sum_congr rfl fun w _ ↦ ?_; have hcw : (c w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc w).ne'
      calc Real.pi * Complex.I * ((n : ℂ) * (realEmb w e : ℂ) * ((realEmb w ((m : F) + a) : ℂ) ^ 2 * (Complex.I * ((δ : ℂ) / (c w : ℂ)))))
          = (c w : ℂ) * ((realEmb w ((m : F) + a) : ℂ) ^ 2 * ((δ : ℂ) / (c w : ℂ))) * Complex.I ^ 2 := by simp only [c]; push_cast; ring
        _ = -(δ : ℂ) * (realEmb w ((m : F) + a) : ℂ) ^ 2 := by rw [Complex.I_sq]; field_simp [hcw]
    change K * (rmThetaTerm e n τc a 0 m).re = g m; rw [rmThetaTerm, hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hg_int : MeasureTheory.Integrable g MeasureTheory.Measure.count := MeasureTheory.integrable_count_iff.mpr (hg_sum.congr fun m ↦ (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).symm)
  have h_nhds : Metric.ball τ₀ m₀ ×ˢ Metric.ball z₀ 1 ∈ 𝓝 (τ₀, z₀) := by rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Metric.ball_mem_nhds τ₀ hm₀) (Metric.ball_mem_nhds z₀ zero_lt_one)
  refine (New.analyticAt_integral hg_int (fun _ ↦ Measurable.aestronglyMeasurable Measurable.of_discrete)
    (Filter.eventually_of_mem h_nhds fun q hq m ↦ ⟨by fun_prop, hterm_bd hq m⟩)).congr (Filter.eventually_of_mem h_nhds fun q hq ↦ ?_)
  have hint_q : MeasureTheory.Integrable (term q) MeasureTheory.Measure.count := MeasureTheory.integrable_count_iff.mpr (Summable.of_norm_bounded hg_sum (hterm_bd hq)).norm
  dsimp only; rw [MeasureTheory.integral_countable hint_q]; simp_rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.count_singleton, ENNReal.toReal_one, one_smul, rmClassicalTheta, rmThetaTerm, Pi.smul_apply, smul_eq_mul, term]
  refine tsum_congr fun m ↦ congrArg Complex.exp (congrArg _ (Finset.sum_congr rfl fun w _ ↦ ?_)); rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hm₀.trans (h_im_pos hq.1 w)), UpperHalfPlane.coe_mk]

theorem rmLevelThetaCoord_scaled_joint_analyticAt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n))
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) (z₀ : RMComplexSpace F) :
    AnalyticAt ℂ
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        (rmGaussFactor e (r * r * n) hτ q.2)⁻¹ * rmLevelThetaCoord P e n r hτ s q.2)
      (τ₀, z₀) := by
  classical
  have _ := hr; let y : Fin 2 → F := ![if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1, if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2]
  let hτ₀' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ₀ w); let c_mult : ℂ := (rmRescaledMult P e n r hτ₀' (rmPeriodMap hτ₀' y))⁻¹
  have h_eq (hτ : HilbertHalfSpace F) (z : RMComplexSpace F) :
      (rmGaussFactor e (r * r * n) hτ z)⁻¹ * rmLevelThetaCoord P e n r hτ s z =
        c_mult * Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) * Complex.I * (z w + rmPeriodMap hτ y w / 2)) *
          rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • (z + rmPeriodMap hτ y)) := by
    have hmult : (rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ = c_mult := by simp only [c_mult, rmRescaledMult]; rw [rmMultiplier_rmPeriodMap_const e (r * r * n) hτ hτ₀' y]
    have hgauss_smul (u : RMComplexSpace F) : rmGaussFactor e n hτ ((r : ℂ) • u) = rmGaussFactor e (r * r * n) hτ u := by
      simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; exact congrArg Complex.exp (Finset.sum_congr rfl fun w _ ↦ by push_cast; ring)
    have hgauss_cancel : (rmGaussFactor e (r * r * n) hτ z)⁻¹ * (Complex.exp (-(rmAutomorphyForm e (r * r * n) hτ (rmPeriodMap hτ y) z +
            rmAutomorphyForm e (r * r * n) hτ (rmPeriodMap hτ y) (rmPeriodMap hτ y) / 2)) * rmGaussFactor e (r * r * n) hτ (z + rmPeriodMap hτ y)) =
        Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) * Complex.I * (z w + rmPeriodMap hτ y w / 2)) := by
      rw [rmGaussFactor_add]; have hnz : rmGaussFactor e (r * r * n) hτ z ≠ 0 := Complex.exp_ne_zero _
      rw [show ∀ a b : ℂ, (rmGaussFactor e (r * r * n) hτ z)⁻¹ * (a * (b * rmGaussFactor e (r * r * n) hτ z)) = a * b from fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]
      congr 1; simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have him : ((hτ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ w).im_pos.ne'
      have hconj : rmPeriodMap hτ y w - starRingEnd ℂ (rmPeriodMap hτ y w) = (realEmb w (y 0) : ℂ) * (2 * Complex.I * ((hτ w).im : ℂ)) := by
        have htau : (hτ w : ℂ) = (hτ w).re + Complex.I * (hτ w).im := by rw [← Complex.re_add_im (hτ w)]; simp [mul_comm Complex.I]
        simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, htau, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [show -(↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) * starRingEnd ℂ (rmPeriodMap hτ y w) * z w +
              ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) * starRingEnd ℂ (rmPeriodMap hτ y w) * rmPeriodMap hτ y w / 2) +
            ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) * (rmPeriodMap hτ y w * z w + rmPeriodMap hτ y w ^ 2 / 2) =
          ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) * ((rmPeriodMap hτ y w - starRingEnd ℂ (rmPeriodMap hτ y w)) * (z w + rmPeriodMap hτ y w / 2)) by ring, hconj]
      push_cast; field_simp [him]
    simp only [rmLevelThetaCoord, show rmLevelLift P e (r * r * n) hτ s = rmPeriodMap hτ y from rfl, Pi.smul_apply, smul_eq_mul, thetaShift_apply_apply, rmLagTheta0, rmThetaCoord, hgauss_smul]
    rw [show (rmGaussFactor e (r * r * n) hτ z)⁻¹ * ((rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ * (Complex.exp _ *
            (rmGaussFactor e (r * r * n) hτ (z + rmPeriodMap hτ y) * rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • (z + rmPeriodMap hτ y))))) =
        (rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ * ((rmGaussFactor e (r * r * n) hτ z)⁻¹ * (Complex.exp _ * rmGaussFactor e (r * r * n) hτ (z + rmPeriodMap hτ y))) *
          rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • (z + rmPeriodMap hτ y)) by ring, hmult, hgauss_cancel]
  simp_rw [h_eq]; have h_fst := (ContinuousLinearMap.fst ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (τ₀, z₀); have h_snd := (ContinuousLinearMap.snd ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (τ₀, z₀)
  have h_pm : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (q.1 w)) y) (τ₀, z₀) := by change AnalyticAt ℂ ((fun τ : InfinitePlace F → ℂ ↦ rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) y) ∘ ContinuousLinearMap.fst ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)) (τ₀, z₀); exact (rmPeriodMap_ofHalfSpace_analyticAt y hτ₀).comp h_fst
  have han_exp : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
      Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) * Complex.I * (q.2 w + rmPeriodMap hτ y w / 2))) (τ₀, z₀) :=
    AnalyticAt.cexp (Finset.analyticAt_fun_sum _ fun w _ ↦ analyticAt_const.mul ((((ContinuousLinearMap.proj (R := ℂ) w).analyticAt _).comp h_snd).add
      ((((ContinuousLinearMap.proj (R := ℂ) w).analyticAt _).comp h_pm).div analyticAt_const two_ne_zero)))
  exact (analyticAt_const.mul han_exp).mul ((rmClassicalTheta_joint_analyticAt he.2.1 hn.pos.ne' r (rmThetaLift P e n 0) hτ₀ (z₀ + rmPeriodMap hτ₀' y)).comp_of_eq (h_fst.prod (h_snd.add h_pm)) rfl)

theorem rmUniformisation_holomorphicAt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) (z₀ : RMComplexSpace F) :
    HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        atGeneric (X.u hτ).expMap q.2 ≫
          ((Over.mapPullbackAdj (X.ηU hτ)).counit.app X.A_U).left)
      (τ₀, z₀) := by
  classical
  have _ := hr; have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hτ_fn (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
  let φ (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ X.A_U.left :=
    atGeneric (X.u (hτ_fn q)).expMap q.2 ≫ ((Over.mapPullbackAdj (X.ηU (hτ_fn q))).counit.app X.A_U).left
  let p (q : (InfinitePlace F → ℂ) × RMComplexSpace F) (s : RMLevelIndex P e (r * r * n)) : ℂ :=
    (rmGaussFactor e (r * r * n) (hτ_fn q) q.2)⁻¹ * rmLevelThetaCoord P e n r (hτ_fn q) s q.2
  have hp_an (s : RMLevelIndex P e (r * r * n)) : AnalyticAt ℂ (fun q ↦ p q s) (τ₀, z₀) := rmLevelThetaCoord_scaled_joint_analyticAt P he hn hr s hτ₀ z₀
  have hp_coords (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : X.N_U.IsHomogeneousCoords (φ q) (p q) := by
    have h1 := ((X.u_theta (hτ_fn q)).hasFieldCoords q.2).smul (u := (rmGaussFactor e (r * r * n) (hτ_fn q) q.2)⁻¹) (inv_ne_zero (Complex.exp_ne_zero _)).isUnit
    rwa [LineBundle.IsHomogeneousCoords.pull_iff] at h1
  obtain ⟨s₀, hs₀⟩ := (hp_coords (τ₀, z₀)).exists_ne_zero
  have h_near_s₀ : ∀ᶠ q in 𝓝 (τ₀, z₀), LandsIn (φ q) (X.N_U.opens s₀) := by filter_upwards [(hp_an s₀).continuousAt.eventually_ne hs₀] with q hq; exact (hp_coords q s₀).1.mpr hq.isUnit
  have hC_hol : HolomorphicAt (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ (C.point (hτ_fn q)).left) (τ₀, z₀) := fun U f hf hU ↦ by
    obtain ⟨h_near, h_an⟩ := holomorphicAt_rmLevelClosure_point P he hn hr hr1 i ιO C hτ₀ hf hU
    exact ⟨Filter.Tendsto.eventually (p := fun τ : InfinitePlace F → ℂ ↦ LandsIn (C.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left U) continuous_fst.continuousAt h_near, AnalyticAt.comp (g := fun τ : InfinitePlace F → ℂ ↦ f (CommRingCat.of ℂ) (C.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) h_an ((ContinuousLinearMap.fst ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (τ₀, z₀))⟩
  obtain ⟨V, hV, h_landsV⟩ := exists_isAffineOpen_landsIn (X.ηU (hτ_fn (τ₀, z₀)))
  let V_C : C.scheme.left.Opens := (V.ι ≫ X.U_ab.ι).opensRange
  have h_landsV_C : LandsIn (C.point (hτ_fn (τ₀, z₀))).left V_C := by rw [← X.ηU_eq]; exact fun x _ ↦ ⟨⟨X.ηU (hτ_fn (τ₀, z₀)) x, h_landsV (Set.mem_univ x)⟩, rfl⟩
  have h_near_V : ∀ᶠ q in 𝓝 (τ₀, z₀), LandsIn (X.ηU (hτ_fn q)) V := by
    filter_upwards [(hC_hol (New.PointFn.isRegularOn_ofSection (0 : Γ(C.scheme.left, V_C))) h_landsV_C).1] with q hq x _
    obtain ⟨y, hy⟩ := hq (Set.mem_univ x)
    have hy' : X.U_ab.ι (V.ι y) = X.U_ab.ι (X.ηU (hτ_fn q) x) := by rw [← Scheme.Hom.comp_apply V.ι X.U_ab.ι y, ← Scheme.Hom.comp_apply (X.ηU (hτ_fn q)) X.U_ab.ι x, X.ηU_eq]; exact hy
    change X.ηU (hτ_fn q) x ∈ V; rw [← X.U_ab.ι.isOpenEmbedding.injective hy']; exact y.2
  have h_sec_V (c : Γ(X.U_ab.toScheme, V)) : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ New.PointFn.ofSection c (CommRingCat.of ℂ) (X.ηU (hτ_fn q))) (τ₀, z₀) := by
    let e_iso := (V.ι ≫ X.U_ab.ι).isoOpensRange; let c_C : Γ(C.scheme.left, V_C) := V_C.topIso.hom (e_iso.inv.appTop (V.topIso.inv c))
    refine (hC_hol (New.PointFn.isRegularOn_ofSection c_C) h_landsV_C).2.congr ?_
    filter_upwards [h_near_V] with q hqV; obtain ⟨tV, htV⟩ := hqV.exists_lift
    have hpt : (C.point (hτ_fn q)).left = (tV ≫ e_iso.hom) ≫ V_C.ι := by
      rw [← X.ηU_eq, ← htV, Category.assoc, Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp, ← Category.assoc]
      change tV ≫ (V.ι ≫ X.U_ab.ι) = tV ≫ (e_iso.hom ≫ e_iso.inv) ≫ (V.ι ≫ X.U_ab.ι); rw [Iso.hom_inv_id, Category.id_comp]
    rw [hpt, New.PointFn.ofSection_topIso_hom, New.PointFn.ofSection_appTop, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← New.PointFn.ofSection_topIso_hom, show V.topIso.hom (V.topIso.inv c) = c from ConcreteCategory.congr_hom V.topIso.inv_hom_id c, htV]
  let P_V := pullback X.A_U.hom hV.fromSpec; let N_V := X.N_U.pull (pullback.fst X.A_U.hom hV.fromSpec)
  have hN_V : N_V.IsProjEmbedding (pullback.snd X.A_U.hom hV.fromSpec) := X.embeds.of_isPullback (.of_hasPullback _ _)
  obtain ⟨h_aff, π, hπ_surj, -, hπ_ev⟩ := hN_V.exists_affine_chart s₀
  have hφ_over (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : φ q ≫ X.A_U.hom = X.ηU (hτ_fn q) := by
    change (atGeneric (X.u (hτ_fn q)).expMap q.2 ≫ pullback.fst _ _) ≫ X.A_U.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]; simpa using (Over.w ((X.u (hτ_fn q)).expMap q.2)) =≫ X.ηU (hτ_fn q)
  let η_V (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ Spec Γ(X.U_ab.toScheme, V) :=
    if h : LandsIn (X.ηU (hτ_fn q)) V then Spec.map (New.PointFn.evalSection (X.ηU (hτ_fn q)) h) else Spec.map (New.PointFn.evalSection (X.ηU (hτ_fn (τ₀, z₀))) h_landsV)
  have hη_V_eq {q : (InfinitePlace F → ℂ) × RMComplexSpace F} (hq : LandsIn (X.ηU (hτ_fn q)) V) : η_V q ≫ hV.fromSpec = X.ηU (hτ_fn q) := by
    simp only [η_V, hq, ↓reduceDIte]; exact New.PointFn.map_evalSection_fromSpec hV hq
  let φ_V (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ P_V :=
    if h : LandsIn (X.ηU (hτ_fn q)) V then pullback.lift (φ q) (η_V q) (by rw [hφ_over, hη_V_eq h]) else pullback.lift (φ (τ₀, z₀)) (η_V (τ₀, z₀)) (by rw [hφ_over, hη_V_eq h_landsV])
  have hφ_V_near : ∀ᶠ q in 𝓝 (τ₀, z₀), LandsIn (φ_V q) (N_V.opens s₀) ∧ φ_V q ≫ pullback.fst X.A_U.hom hV.fromSpec = φ q := by
    filter_upwards [h_near_V, h_near_s₀] with q hqV hqs₀
    have hfst : φ_V q ≫ pullback.fst X.A_U.hom hV.fromSpec = φ q := by simp [φ_V, hqV]
    refine ⟨?_, hfst⟩; change LandsIn (φ_V q) (pullback.fst X.A_U.hom hV.fromSpec ⁻¹ᵁ X.N_U.opens s₀); rwa [New.landsIn_preimage, hfst]
  have hφ_V_hol : HolomorphicAt φ_V (τ₀, z₀) := by
    let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
    refine New.HasGermAt.of_affine h_aff (hφ_V_near.mono fun _ h ↦ h.1) (hπ_surj.forall.mpr fun P_poly ↦ ?_)
    have hF_an : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ ∑ m ∈ P_poly.support,
        New.PointFn.ofSection (P_poly.coeff m) (CommRingCat.of ℂ) (X.ηU (hτ_fn q)) * ∏ j : RMLevelIndex P e (r * r * n), (p q j / p q s₀) ^ m j) (τ₀, z₀) :=
      Finset.analyticAt_fun_sum _ fun m _ ↦ (h_sec_V (P_poly.coeff m)).mul (Finset.analyticAt_fun_prod _ fun j _ ↦ ((hp_an j).div (hp_an s₀) hs₀).pow _)
    refine hF_an.congr ?_
    filter_upwards [h_near_V, h_near_s₀, (hp_an s₀).continuousAt.eventually_ne hs₀] with q hqV hqs₀ hp_ne
    have h_in : LandsIn (φ_V q) (N_V.opens s₀) := by change LandsIn (φ_V q) (pullback.fst X.A_U.hom hV.fromSpec ⁻¹ᵁ X.N_U.opens s₀); rw [New.landsIn_preimage]; simpa [φ_V, hqV] using hqs₀
    rw [hπ_ev h_in P_poly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_ring : (Spec.preimage (φ_V q ≫ pullback.snd X.A_U.hom hV.fromSpec)).hom (P_poly.coeff m) = New.PointFn.ofSection (P_poly.coeff m) (CommRingCat.of ℂ) (X.ηU (hτ_fn q)) := by
      rw [show φ_V q ≫ pullback.snd X.A_U.hom hV.fromSpec = Spec.map (New.PointFn.evalSection (X.ηU (hτ_fn q)) hqV) by simp [φ_V, η_V, hqV]]
      change (Scheme.Spec.preimage (Scheme.Spec.map _)).unop.hom _ = _; rw [Scheme.Spec.preimage_map]; exact (New.PointFn.ofSection_eq hqV _).symm
    rw [h_ring]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ m j) ?_
    change p q j / p q s₀ = X.N_U.transition s₀ j (CommRingCat.of ℂ) (φ_V q ≫ pullback.fst _ _)
    rw [show φ_V q ≫ pullback.fst X.A_U.hom hV.fromSpec = φ q by simp [φ_V, hqV], (hp_coords q s₀).2 j hp_ne.isUnit, Ring.inverse_eq_inv', div_eq_mul_inv]
  intro U f hf hU; obtain ⟨h_near, h_an⟩ := (hφ_V_hol.comp_hom (pullback.fst X.A_U.hom hV.fromSpec)) hf (by rwa [hφ_V_near.self_of_nhds.2] : LandsIn (φ_V (τ₀, z₀) ≫ pullback.fst X.A_U.hom hV.fromSpec) U)
  exact ⟨by filter_upwards [h_near, hφ_V_near] with q hq hq_eq; change LandsIn (φ q) U; rwa [← hq_eq.2],
    h_an.congr (by filter_upwards [hφ_V_near] with q hq_eq; change f (CommRingCat.of ℂ) (φ_V q ≫ pullback.fst X.A_U.hom hV.fromSpec) = f (CommRingCat.of ℂ) (φ q); rw [hq_eq.2])⟩

end Lib.HilbertModularForms.Geometry.Engine
