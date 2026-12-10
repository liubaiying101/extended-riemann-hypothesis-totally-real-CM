module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShiftedTwoTorsionι_two_smul
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (2 : ℕ) • rmShiftedTwoTorsionι Xsh = 0 := by
  have : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    rmShiftedAbelianScheme_isCommMonObj Xsh
  have : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  have : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  have : LocallyOfFinitePresentation
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  let f := AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)
  have h := congrArg (fun g ↦ g.hom.hom) (FiniteFlatCommGroupScheme.ofKernelι_comp f)
  rw [Grp.comp_hom_hom] at h
  change _ = toUnit (rmShiftedTwoTorsion Xsh).toOver ≫ (AddMonObj.zero : 𝟙_ _ ⟶ Xsh.A_U) at h
  have hto : AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh 2) =
      (((2 : 𝓞 F) • 𝟙 Xsh.A_U : Xsh.A_U ⟶ Xsh.A_U) :
        (rmShiftedAbelianScheme Xsh).toOver ⟶ (rmShiftedAbelianScheme Xsh).toOver) :=
    AbelianScheme.toOverHom_homMk _ _ _
  have h_lhs : (FiniteFlatCommGroupScheme.ofKernelι f).hom.hom ≫ f.hom.hom =
      (2 : ℕ) • rmShiftedTwoTorsionι Xsh := by
    change rmShiftedTwoTorsionι Xsh ≫ f.hom.hom = _
    rw [AbelianScheme.toGrpFunctor_map_hom_hom,
      show (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh 2) : Xsh.A_U ⟶ Xsh.A_U) =
        (2 : ℕ) • 𝟙 Xsh.A_U from hto.trans (Nat.cast_smul_eq_nsmul (𝓞 F) 2 (𝟙 Xsh.A_U))]
    change rmShiftedTwoTorsionι Xsh ≫ ((2 : ℕ) • 𝟙 Xsh.A_U) = 2 • rmShiftedTwoTorsionι Xsh
    rw [comp_nsmul, Category.comp_id]
  exact h_lhs.symm.trans (h.trans (AddMonObj.comp_zero _))

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma mono_rmShiftedTwoTorsionι
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Mono (rmShiftedTwoTorsionι Xsh) := by
  have : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X :=
    rmShiftedAbelianScheme_isCommMonObj Xsh
  have : IsFinite (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).isFinite
  have : Flat (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    (rmShiftedNSMulHom_isIsogeny Xsh two_ne_zero).flat
  have : LocallyOfFinitePresentation
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)).hom.hom.left :=
    AbelianScheme.locallyOfFinitePresentation_toOverHom_left (rmShiftedNSMulHom Xsh 2)
  have : Mono (FiniteFlatCommGroupScheme.ofKernelι
      (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2))) :=
    Limits.mono_of_isLimit_fork (FiniteFlatCommGroupScheme.isLimitOfKernelι _)
  exact (Grp.forget (Over Xsh.U_sh.toScheme)).map_mono
    (FiniteFlatCommGroupScheme.ofKernelι (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh 2)))

private def Fibℂ {κ : Type} (_ : κ) : Type := ℂ

private instance {κ : Type} (k : κ) : CommRing (Fibℂ k) := inferInstanceAs (CommRing ℂ)

lemma isReduced_of_flat_of_isDenseFamily_fibre {X S : Scheme.{0}} {κ : Type} [Finite κ]
    (f : X ⟶ S) [Flat f] [IsReduced S] {ηpt : κ → (Spec (.of ℂ) ⟶ S)}
    (hη_dense : IsDenseFamily ηpt) (h_fib : ∀ k, IsReduced (pullback f (ηpt k))) :
    IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ (f x))
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxU)
    let I := { k : κ // LandsIn (ηpt k) U }
    let := Fintype.ofFinite I; classical
    let ψ (k : I) := New.PointFn.evalSection (ηpt k.1) k.2
    let ψProd : Γ(S, U) →+* ((k : I) → Fibℂ k) := RingHom.pi fun k ↦ (ψ k).hom
    have hψ_inj : Function.Injective ψProd := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_ext := New.IsSeparatingFamily.pointFn_ext ⟨inferInstance, hη_dense⟩
        (New.PointFn.isRegularOn_ofSection a) (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
        (fun k hk ↦ by
          rw [New.PointFn.ofSection_eq hk, New.PointFn.ofSection_eq hk, map_zero]
          exact congrFun ha ⟨k, hk⟩)
        Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
        New.PointFn.ofSection_map_fromSpec] at h_ext
    let _ (k : I) : Algebra Γ(S, U) (Fibℂ k) := (ψ k).hom.toAlgebra
    let _ : Algebra Γ(S, U) Γ(X, W) := (f.appLE U W hWU).hom.toAlgebra
    have : Module.Flat Γ(S, U) Γ(X, W) :=
      HasRingHomProperty.appLE @Flat f inferInstance ⟨U, hU⟩ ⟨W, hW⟩ hWU
    have h_inc_inj : Function.Injective (RingHom.pi fun k : I ↦
        (Algebra.TensorProduct.includeLeftRingHom : Γ(X, W) →+* TensorProduct Γ(S, U) Γ(X, W) (Fibℂ k))) := by
      have h1 := (Module.Flat.lTensor_preserves_injective_linearMap (M := Γ(X, W))
        (Algebra.linearMap Γ(S, U) ((k : I) → Fibℂ k)) hψ_inj).comp
        (TensorProduct.rid Γ(S, U) Γ(X, W)).symm.injective
      have h2 := (TensorProduct.piRight Γ(S, U) Γ(S, U) Γ(X, W) (Fibℂ (κ := I))).injective.comp h1
      intro b₁ b₂ hb; apply h2
      ext k
      have hk := congrFun hb k
      simp only [RingHom.pi_apply, Algebra.TensorProduct.includeLeftRingHom_apply] at hk
      simpa only [Function.comp_apply, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
        Algebra.linearMap_apply, map_one, Pi.one_apply, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul] using hk
    have h_red_k (k : I) : _root_.IsReduced (TensorProduct Γ(S, U) Γ(X, W) (Fibℂ k)) := by
      have hψk : Spec.map (ψ k) ≫ hU.fromSpec = ηpt k.1 := New.PointFn.map_evalSection_fromSpec hU k.2
      let P0 := pullback (Spec.map (f.appLE U W hWU)) (Spec.map (ψ k))
      let g : P0 ⟶ pullback f (ηpt k.1) := pullback.lift (pullback.fst _ _ ≫ hW.fromSpec) (pullback.snd _ _)
        (by rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc,
          pullback.condition, Category.assoc, hψk])
      have hg_pb : IsPullback g (pullback.fst _ _) (pullback.fst f (ηpt k.1)) hW.fromSpec :=
        ⟨⟨by simp [g]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd f (ηpt k.1))
          ((cancel_mono hU.fromSpec).1 (by
            rw [Category.assoc, Category.assoc, hψk, hU.SpecMap_appLE_fromSpec f hW hWU,
              ← Category.assoc, ← s.condition, Category.assoc, pullback.condition, Category.assoc])))
          (fun s ↦ by apply pullback.hom_ext <;> simp [g, s.condition]) (fun _ ↦ by simp)
          (fun s m hm₁ hm₂ ↦ by
            apply pullback.hom_ext; · simpa [g] using hm₂
            · rw [pullback.lift_snd, ← hm₁, Category.assoc]; simp [g])⟩⟩
      have : IsOpenImmersion g := MorphismProperty.of_isPullback hg_pb.flip inferInstance
      have : IsReduced P0 := isReduced_of_isOpenImmersion g
      let _ : Algebra Γ(S, U) ℂ := (ψ k).hom.toAlgebra
      let h_pb_iso : Spec (CommRingCat.of (TensorProduct Γ(S, U) Γ(X, W) ℂ)) ⟶ P0 :=
        (pullbackSpecIso Γ(S, U) Γ(X, W) ℂ).inv ≫
          (pullback.congrHom (show Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) Γ(X, W))) =
              Spec.map (f.appLE U W hWU) from rfl)
            (show Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) ℂ)) =
              Spec.map (ψ k) from rfl)).hom
      have : IsIso h_pb_iso := by dsimp only [h_pb_iso]; infer_instance
      have : IsReduced (Spec (CommRingCat.of (TensorProduct Γ(S, U) Γ(X, W) ℂ))) :=
        isReduced_of_isOpenImmersion h_pb_iso
      have h_red_C : _root_.IsReduced (TensorProduct Γ(S, U) Γ(X, W) ℂ) := isReduced_of_injective
        (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct Γ(S, U) Γ(X, W) ℂ))).inv.hom
        (ConcreteCategory.bijective_of_isIso _).1
      let eFib : Fibℂ k ≃ₐ[Γ(S, U)] ℂ :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      let eT : TensorProduct Γ(S, U) Γ(X, W) (Fibℂ k) ≃+* TensorProduct Γ(S, U) Γ(X, W) ℂ :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, W) ≃ₐ[Γ(S, U)] Γ(X, W)) eFib).toRingEquiv
      have := h_red_C
      exact isReduced_of_injective eT.toRingHom eT.injective
    have : _root_.IsReduced (∀ k : I, TensorProduct Γ(S, U) Γ(X, W) (Fibℂ k)) :=
      ⟨fun _ hx ↦ funext fun k ↦ have := h_red_k k; IsNilpotent.eq_zero (IsNilpotent.map hx (Pi.evalRingHom _ k))⟩
    have : _root_.IsReduced Γ(X, W) := isReduced_of_injective _ h_inc_inj
    have : IsReduced (Spec (CommRingCat.of Γ(X, W))) := inferInstance
    obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW
    exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
  exact isReduced_of_isReduced_stalk X

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShiftedTwoTorsion_isReduced_and_dense
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    IsReduced (rmShiftedTwoTorsion Xsh).carrier ∧
      IsDenseFamily (fun y : { y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier //
        ∃ δ₀, y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀) } ↦ y.1) := by
  have : IsReduced Csh.scheme.left := Csh.isSeparatingFamily.1
  have : IsReduced Xsh.U_sh.toScheme := isReduced_of_isOpenImmersion Xsh.U_sh.ι
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have h_fib (δ₀ : RMTwoTorsionIndex P) :
      IsReduced (pullback (rmShiftedTwoTorsion Xsh).structureMap (Xsh.ηU (Xsh.τ₀, δ₀))) := by
    let ηpt := Xsh.ηU (Xsh.τ₀, δ₀)
    let Gℂ := (Over.pullback ηpt).obj (rmShiftedTwoTorsion Xsh).toOver
    have hpb := IsPullback.of_hasPullback (rmShiftedTwoTorsion Xsh).structureMap ηpt
    have : IsFinite Gℂ.hom := MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).finite
    have : Flat Gℂ.hom := MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).flat
    have : LocallyOfFinitePresentation Gℂ.hom :=
      MorphismProperty.of_isPullback hpb (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
    have : FormallyUnramified Gℂ.hom := by
      refine FormallyUnramified.of_hom_ext Gℂ.hom fun R S φ hφ_surj hφ_sq g₁ g₂ hg_red hg_base ↦ ?_
      let t := g₁ ≫ Gℂ.hom; let ιℂ := (Over.pullback ηpt).map (rmShiftedTwoTorsionι Xsh)
      have := mono_rmShiftedTwoTorsionι Xsh; have : Mono ιℂ := (Over.pullback _).map_mono _
      let x₁ : Over.mk t ⟶ Gℂ := Over.homMk g₁ rfl
      let x₂ : Over.mk t ⟶ Gℂ := Over.homMk g₂ hg_base.symm
      let A_η := (Over.pullback ηpt).obj Xsh.A_U
      let y : Over.mk t ⟶ A_η := x₁ ≫ ιℂ - x₂ ≫ ιℂ
      have h_gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) ηpt
      have h_nat : (Over.map ηpt).map ιℂ ≫ ((Over.mapPullbackAdj ηpt).counit.app Xsh.A_U) =
          ((Over.mapPullbackAdj ηpt).counit.app (rmShiftedTwoTorsion Xsh).toOver) ≫
            rmShiftedTwoTorsionι Xsh :=
        (Over.mapPullbackAdj ηpt).counit.naturality (rmShiftedTwoTorsionι Xsh)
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
      have hdim : SmoothOfRelativeDimension (Module.finrank ℚ F) A_η.hom :=
        (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
          (IsPullback.of_hasPullback Xsh.A_U.hom ηpt) Xsh.relDim
      have hy0 : y = 0 := (hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero
        hdim (toUnit _) 2).1 h2_unit hy2
      exact congrArg CommaMorphism.left ((cancel_mono ιℂ).1 (sub_eq_zero.mp hy0))
    have : Etale Gℂ.hom := Etale.of_formallyUnramified_of_flat Gℂ.hom
    have : IsAffine Gℂ.left := isAffine_of_isAffineHom Gℂ.hom
    let φ : CommRingCat.of ℂ ⟶ Γ(Gℂ.left, ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ Gℂ.hom.appTop
    have hspec : Spec.map φ = Gℂ.left.isoSpec.inv ≫ Gℂ.hom := by
      rw [show Gℂ.hom = Gℂ.left.isoSpec.hom ≫ Spec.map φ from by
        rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
          AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id], Iso.inv_hom_id_assoc]
    have : Etale (Spec.map φ) := by rw [hspec]; infer_instance
    have hφ_et : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance
    let _ : Algebra ℂ Γ(Gℂ.left, ⊤) := φ.hom.toAlgebra
    have : Algebra.Etale ℂ Γ(Gℂ.left, ⊤) := RingHom.etale_algebraMap.mpr hφ_et
    have : _root_.IsReduced Γ(Gℂ.left, ⊤) := New.Variety.isReduced_of_etale (A := ℂ) (B := Γ(Gℂ.left, ⊤)) inferInstance
    have : IsReduced (Spec Γ(Gℂ.left, ⊤)) := inferInstance
    exact isReduced_of_isOpenImmersion Gℂ.left.isoSpec.hom
  have := (rmShiftedTwoTorsion Xsh).flat; have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  exact ⟨isReduced_of_flat_of_isDenseFamily_fibre (rmShiftedTwoTorsion Xsh).structureMap
    Xsh.τ₀_dense h_fib, Xsh.τ₀_dense.of_fibres _ (rmShiftedTwoTorsion Xsh).structureMap.isOpenMap
    fun δ₀ y hy ↦ ⟨⟨y, δ₀, hy⟩, rfl⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
