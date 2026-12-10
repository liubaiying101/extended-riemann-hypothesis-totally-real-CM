module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMPairingDiag
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedTwoTorsion_lift_exists
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {Y : Over Xsh.U_sh.toScheme} (w : Y ⟶ Xsh.A_U) (hw : (2 : ℕ) • w = 0) :
    ∃ u : Y ⟶ (rmShiftedTwoTorsion Xsh).toOver, u ≫ rmShiftedTwoTorsionι Xsh = w := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    rmShiftedAbelianScheme_isCommMonObj Xsh
  let : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  let : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  let : LocallyOfFinitePresentation
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  let f := AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)
  let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso
    (limit.isLimit (parallelPair f 0))
  have he_ker : e_ker.inv.hom.hom ≫ rmShiftedTwoTorsionι Xsh = (Limits.kernel.ι f).hom.hom :=
    congrArg (fun g ↦ g.hom.hom)
      ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp
        (limit.isLimit (parallelPair f 0)) .zero)
  let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    Over.homMk w.left w.w
  have hw' : w' ≫ f.hom.hom = SemiCartesianMonoidalCategory.toUnit Y ≫ MonObj.one :=
    rmShiftedNSMulHom_kernel_eq Xsh 2 w' w rfl hw
  let u := TauCeti.GroupScheme.kernelLift (f := f) w' hw'
  refine ⟨u ≫ e_ker.inv.hom.hom, ?_⟩
  have h1 : (u ≫ e_ker.inv.hom.hom) ≫ rmShiftedTwoTorsionι Xsh =
      u ≫ (e_ker.inv.hom.hom ≫ rmShiftedTwoTorsionι Xsh) := Category.assoc _ _ _
  have h2 : u ≫ (e_ker.inv.hom.hom ≫ rmShiftedTwoTorsionι Xsh) = u ≫ (Limits.kernel.ι f).hom.hom :=
    congrArg (fun k : (kernel f).X ⟶
      (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X ↦ u ≫ k) he_ker
  exact h1.trans (h2.trans ((TauCeti.GroupScheme.kernelLift_ι w' hw').trans
    (Over.OverMorphism.ext rfl)))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedTwoTorsion_baseChange_etale
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (δ : RMTwoTorsionIndex P) :
    Etale (Limits.pullback.snd (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU (Xsh.τ₀, δ))) := by
  let p := (Xsh.τ₀, δ)
  let Gℂ := (Over.pullback (Xsh.ηU p)).obj (rmShiftedTwoTorsion Xsh).toOver
  have hpb := IsPullback.of_hasPullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU p)
  have : Flat Gℂ.hom := MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).flat
  have : LocallyOfFinitePresentation Gℂ.hom :=
    MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have : FormallyUnramified Gℂ.hom := by
    refine FormallyUnramified.of_hom_ext Gℂ.hom fun R S φ hφ_surj hφ_sq g₁ g₂ hg_red hg_base ↦ ?_
    let t := g₁ ≫ Gℂ.hom; let ιℂ := (Over.pullback (Xsh.ηU p)).map (rmShiftedTwoTorsionι Xsh)
    have := mono_rmShiftedTwoTorsionι Xsh; have : Mono ιℂ := (Over.pullback _).map_mono _
    let x₁ : Over.mk t ⟶ Gℂ := Over.homMk g₁ rfl
    let x₂ : Over.mk t ⟶ Gℂ := Over.homMk g₂ hg_base.symm
    let y : Over.mk t ⟶ xshFiber Xsh (Xsh.ηU p) := x₁ ≫ ιℂ - x₂ ≫ ιℂ
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
    have h_nat : (Over.map (Xsh.ηU p)).map ιℂ ≫ xshToFamily Xsh (Xsh.ηU p) =
        ((Over.mapPullbackAdj (Xsh.ηU p)).counit.app (rmShiftedTwoTorsion Xsh).toOver) ≫
          rmShiftedTwoTorsionι Xsh :=
      (Over.mapPullbackAdj (Xsh.ηU p)).counit.naturality (rmShiftedTwoTorsionι Xsh)
    have h_two_pt (x : Over.mk t ⟶ Gℂ) : (2 : ℕ) • (x ≫ ιℂ) = 0 := h_gbc.pointEquiv.injective <| by
      rw [map_nsmul, map_zero, h_gbc.pointEquiv_apply, (Over.map _).map_comp, Category.assoc,
        h_nat, ← Category.assoc, ← comp_nsmul, rmShiftedTwoTorsionι_two_smul Xsh, AddMonObj.comp_zero]
    have hy2 : (2 : ℕ) • y = 0 := by dsimp only [y]; rw [smul_sub, h_two_pt, h_two_pt, sub_self]
    have : New.IsSqZeroExt φ := ⟨hφ_surj, fun {a b} ha hb ↦ by
      have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha hb
      rwa [hφ_sq] at hab⟩
    have hy_inf : New.IsInfinitesimal φ y := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
      apply Over.OverMorphism.ext; simp [x₁, x₂, reassoc_of% hg_red]
    have h2_unit : IsUnit ((2 : ℕ) : R) := by
      simpa only [map_natCast] using (by norm_num : IsUnit ((2 : ℕ) : ℂ)).map
        (Scheme.Spec.preimage t).unop.hom
    have hy0 : y = 0 := (hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero
      (xshFiber_smoothOfRelativeDimension Xsh (Xsh.ηU p))
      (SemiCartesianMonoidalCategory.toUnit _) 2).1 h2_unit hy2
    exact congrArg CommaMorphism.left ((cancel_mono ιℂ).1 (sub_eq_zero.mp hy0))
  exact Etale.of_formallyUnramified_of_flat Gℂ.hom

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma isReduced_of_flat_of_isDense_finite_fibre {X S : Scheme.{0}}
    (f : X ⟶ S) [Flat f] [IsReduced S] {ι : Type} [Finite ι]
    {η : ι → (Spec (CommRingCat.of ℂ) ⟶ S)} (hη_dense : IsDenseFamily η)
    (h_fib : ∀ i : ι, IsReduced (pullback f (η i))) : IsReduced X := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ (f x))
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxU)
    let ι_U := {j : ι // LandsIn (η j) U}
    let A : Type := Γ(S, U); let B : Type := Γ(X, W)
    let ψ_all : A →+* (ι_U → ℂ) := RingHom.pi fun j ↦ (New.PointFn.evalSection (η j.1) j.2).hom
    have h_sep : New.IsSeparatingFamily η := ⟨inferInstance, hη_dense⟩
    have hψ_inj : Function.Injective ψ_all := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_ext := h_sep.pointFn_ext
        (New.PointFn.isRegularOn_ofSection a) (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
        (fun j hj ↦ by
          rw [New.PointFn.ofSection_eq hj, New.PointFn.ofSection_eq hj, map_zero]
          exact congrFun ha ⟨j, hj⟩)
        Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
        New.PointFn.ofSection_map_fromSpec] at h_ext
    algebraize [(f.appLE U W hWU).hom]
    have : Module.Flat A B := HasRingHomProperty.appLE @Flat f inferInstance ⟨U, hU⟩ ⟨W, hW⟩ hWU
    let ψ_alg : Algebra A (ι_U → ℂ) := ψ_all.toAlgebra
    let ψ_lin : (letI := ψ_alg; A →ₗ[A] (ι_U → ℂ)) :=
      letI := ψ_alg
      { toFun := ψ_all, map_add' := ψ_all.map_add,
        map_smul' := fun r x ↦ by
          change ψ_all (r * x) = algebraMap A (ι_U → ℂ) r * ψ_all x
          rw [map_mul]; rfl }
    have h_ten_inj : Function.Injective (letI := ψ_alg; LinearMap.lTensor B ψ_lin) :=
      letI := ψ_alg
      Module.Flat.lTensor_preserves_injective_linearMap ψ_lin hψ_inj
    let fibAlg (j : ι_U) : Algebra A ℂ := (New.PointFn.evalSection (η j.1) j.2).hom.toAlgebra
    let fibMod (j : ι_U) : Module A ℂ := (fibAlg j).toModule
    let fibSpace (j : ι_U) : Type := let := fibMod j; TensorProduct A B ℂ
    let (j : ι_U) : AddCommMonoid (fibSpace j) :=
      let := fibMod j; inferInstanceAs (AddCommMonoid (TensorProduct A B ℂ))
    let (j : ι_U) : Module A (fibSpace j) :=
      let := fibMod j; inferInstanceAs (Module A (TensorProduct A B ℂ))
    let e_pi : (let := ψ_alg.toModule; TensorProduct A B (ι_U → ℂ)) →ₗ[A]
        ((j : ι_U) → fibSpace j) :=
      let := ψ_alg.toModule
      TensorProduct.lift
        { toFun b :=
            ({ toFun := fun g j ↦ let := fibMod j; TensorProduct.tmul A b (g j)
               map_add' := fun g₁ g₂ ↦ funext fun j ↦ by
                 let := fibMod j; exact TensorProduct.tmul_add b (g₁ j) (g₂ j)
               map_smul' := fun a g ↦ funext fun j ↦ by
                 let := fibAlg j
                 change b ⊗ₜ[A] (ψ_all a j * g j) = (a • (b ⊗ₜ[A] g j) : fibSpace j)
                 have h_alg : ψ_all a j = algebraMap A ℂ a := rfl
                 rw [h_alg, ← Algebra.smul_def, ← TensorProduct.smul_tmul]
                 exact (TensorProduct.smul_tmul' a b (g j)).symm } :
              (ι_U → ℂ) →ₗ[A] ((j : ι_U) → fibSpace j))
          map_add' b₁ b₂ := LinearMap.ext fun g ↦ funext fun j ↦
            let := fibMod j; TensorProduct.add_tmul b₁ b₂ (g j)
          map_smul' a b := LinearMap.ext fun g ↦ funext fun j ↦ by
            let := fibMod j; exact TensorProduct.smul_tmul' a b (g j) }
    let _ : Fintype ι_U := Fintype.ofFinite ι_U
    let _ : DecidableEq ι_U := Classical.decEq ι_U
    let mod_cod : Module A (ι_U → ℂ) := ψ_alg.toModule
    let e_inv : ((j : ι_U) → fibSpace j) →ₗ[A]
        (let := ψ_alg.toModule; TensorProduct A B (ι_U → ℂ)) :=
      let := ψ_alg.toModule
      ∑ j : ι_U,
        (let := fibMod j; let := mod_cod
         LinearMap.lTensor B
           ({ toFun := fun x : ℂ ↦ Pi.single (M := fun _ : ι_U ↦ ℂ) j x
              map_add' := fun x y ↦ by
                ext k; by_cases hk : k = j <;> simp [hk]
              map_smul' := fun a x ↦ funext fun k ↦ by
                by_cases hk : k = j
                · subst hk
                  change Pi.single (M := fun _ : ι_U ↦ ℂ) k
                    ((New.PointFn.evalSection (η k.1) k.2).hom a * x) k =
                    (ψ_all a k * Pi.single (M := fun _ : ι_U ↦ ℂ) k x k)
                  simp [ψ_all]
                · change Pi.single (M := fun _ : ι_U ↦ ℂ) j
                    ((New.PointFn.evalSection (η j.1) j.2).hom a * x) k =
                    (ψ_all a k * Pi.single (M := fun _ : ι_U ↦ ℂ) j x k)
                  simp [Pi.single_eq_of_ne hk] } : (let := fibMod j; let := mod_cod; ℂ →ₗ[A] (ι_U → ℂ)))).comp
          (LinearMap.proj j)
    have h_left_inv : ∀ z, e_inv (e_pi z) = z := fun z ↦ by
      let := ψ_alg.toModule
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul b g =>
        simp only [e_pi, e_inv, TensorProduct.lift.tmul, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk]
        change ∑ j : ι_U, (b ⊗ₜ[A] Pi.single j (g j)) = b ⊗ₜ[A] g
        rw [← TensorProduct.tmul_sum, Finset.univ_sum_single g]
    have h_ev_inj : Function.Injective fun b : B ↦ fun j : ι_U ↦
        (let := fibMod j; (b ⊗ₜ[A] (1 : ℂ) : fibSpace j)) := by
      intro b₁ b₂ hb
      apply (TensorProduct.rid A B).symm.injective
      apply h_ten_inj
      apply Function.LeftInverse.injective h_left_inv
      have h_eq_pi (b : B) :
          e_pi ((let := ψ_alg.toModule; LinearMap.lTensor B ψ_lin) ((TensorProduct.rid A B).symm b)) =
            fun j : ι_U ↦ (let := fibMod j; (b ⊗ₜ[A] (1 : ℂ) : fibSpace j)) := by
        ext j
        simp [e_pi, ψ_lin, ψ_all]
      rw [h_eq_pi b₁, h_eq_pi b₂]
      exact hb
    have h_red_j (j : ι_U) :
        let := (New.PointFn.evalSection (η j.1) j.2).hom.toAlgebra
        _root_.IsReduced (TensorProduct A B ℂ) := by
      let ψj := New.PointFn.evalSection (η j.1) j.2
      have hψ_comp : Spec.map ψj ≫ hU.fromSpec = η j.1 := New.PointFn.map_evalSection_fromSpec hU j.2
      let P0 := pullback (Spec.map (f.appLE U W hWU)) (Spec.map ψj)
      let g : P0 ⟶ pullback f (η j.1) := pullback.lift (pullback.fst _ _ ≫ hW.fromSpec) (pullback.snd _ _)
        (by rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc,
          pullback.condition, Category.assoc, hψ_comp])
      have hg_pb : IsPullback g (pullback.fst _ _) (pullback.fst f (η j.1)) hW.fromSpec :=
        ⟨⟨by simp [g]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd f (η j.1))
          ((cancel_mono hU.fromSpec).1 (by
            rw [Category.assoc, Category.assoc, hψ_comp, hU.SpecMap_appLE_fromSpec f hW hWU,
              ← Category.assoc, ← s.condition, Category.assoc, pullback.condition, Category.assoc])))
          (fun s ↦ by apply pullback.hom_ext <;> simp [g, s.condition]) (fun _ ↦ by simp)
          (fun s m hm₁ hm₂ ↦ by
            apply pullback.hom_ext; · simpa [g] using hm₂
            · rw [pullback.lift_snd, ← hm₁, Category.assoc]; simp [g])⟩⟩
      have : IsOpenImmersion g := MorphismProperty.of_isPullback hg_pb.flip inferInstance
      have : IsReduced (pullback f (η j.1)) := h_fib j.1
      have : IsReduced P0 := isReduced_of_isOpenImmersion g
      let _ : Algebra A ℂ := ψj.hom.toAlgebra
      have : IsReduced (Spec (CommRingCat.of (TensorProduct A B ℂ))) :=
        isReduced_of_isOpenImmersion (pullbackSpecIso A B ℂ).inv
      exact isReduced_of_injective
        (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct A B ℂ))).inv.hom
        (ConcreteCategory.bijective_of_isIso _).1
    have : _root_.IsReduced (∀ j : ι_U,
        let := (New.PointFn.evalSection (η j.1) j.2).hom.toAlgebra
        TensorProduct A B ℂ) :=
      ⟨fun x hx ↦ funext fun j ↦
        (h_red_j j).eq_zero (x j) (hx.map (Pi.evalRingHom _ j))⟩
    let inc : B →+* (∀ j : ι_U,
        let := (New.PointFn.evalSection (η j.1) j.2).hom.toAlgebra
        TensorProduct A B ℂ) :=
      RingHom.pi fun j ↦
        let := (New.PointFn.evalSection (η j.1) j.2).hom.toAlgebra
        (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := ℂ)).toRingHom
    have : _root_.IsReduced B := isReduced_of_injective inc h_ev_inj
    have : IsReduced (Spec (CommRingCat.of B)) := inferInstance
    obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW
    exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
  exact isReduced_of_isReduced_stalk X

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmTP_shiftedTwoTorsion_isReduced_and_dense
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    IsReduced (rmShiftedTwoTorsion Xsh).carrier ∧
      ∃ (I : Type) (pts : I → (Spec (CommRingCat.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)),
        IsDenseFamily pts ∧
          ∀ j : I, ∃ p : HilbertHalfSpace F × RMTwoTorsionIndex P,
            pts j ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU p := by
  have : IsReduced Xsh.U_sh.toScheme := isReduced_uSh Xsh
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have h_fib_red (δ : RMTwoTorsionIndex P) :
      IsReduced (pullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU (Xsh.τ₀, δ))) := by
    have := rmShiftedTwoTorsion_baseChange_etale Xsh δ
    have : Smooth (Limits.pullback.snd (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU (Xsh.τ₀, δ))) :=
      inferInstance
    exact (Limits.pullback.snd (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU (Xsh.τ₀, δ))).isReduced_of_smooth
  refine ⟨isReduced_of_flat_of_isDense_finite_fibre (rmShiftedTwoTorsion Xsh).structureMap
    Xsh.τ₀_dense h_fib_red, ?_⟩
  exact ⟨Σ δ : RMTwoTorsionIndex P,
      { y : Spec (CommRingCat.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier //
          y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ) },
    fun j ↦ j.2.1,
    Xsh.τ₀_dense.of_fibres _ (rmShiftedTwoTorsion Xsh).structureMap.isOpenMap
      fun δ y hy ↦ ⟨⟨δ, y, hy⟩, rfl⟩,
    fun j ↦ ⟨(Xsh.τ₀, j.1), j.2.2⟩⟩


end Lib.HilbertModularForms.Geometry.Engine
