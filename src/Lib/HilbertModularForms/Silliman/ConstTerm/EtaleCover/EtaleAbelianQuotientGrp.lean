module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientGrpAux
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.GroupScheme.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# Étale Abelian Scheme Quotients `A / G` over Arbitrary Bases

Packages the quotient abelian scheme `Q_Ab : AbelianScheme S` and finite étale isogeny
`π_Ab : A ⟶ Q_Ab` with kernel `G` whenever `G ↪ A` is a closed finite étale subgroup scheme
admitting a `ClosedInProjSpace` structure (or `HasRelStableAffineCover`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open scoped MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

/-- Output package for the quotient abelian scheme `A / G` over `S`. -/
structure QuotientAbelianData {S : Scheme.{0}} (g : ℕ)
    (G : FiniteFlatCommGroupScheme S) (A : AbelianScheme S) (i : G.toOver ⟶ A.toOver)
    [IsMonHom i] where
  quotient : AbelianScheme S
  π : A ⟶ quotient
  [comm : IsCommMonObj quotient.toOver]
  [smoothDim : SmoothOfRelativeDimension g quotient.toOver.hom]
  [etale : Etale (AbelianScheme.toOverHom π).left]
  [finite : IsFinite (AbelianScheme.toOverHom π).left]
  [flat : Flat (AbelianScheme.toOverHom π).left]
  [surj : Surjective (AbelianScheme.toOverHom π).left]
  [lfp : LocallyOfFinitePresentation (AbelianScheme.toOverHom π).left]
  kernel_incl : i ≫ AbelianScheme.toOverHom π = toUnit G.toOver ≫ η[quotient.toOver]
  hkp : let _ := subgroupModObj i
    IsKernelPair (AbelianScheme.toOverHom π).left (snd G.toOver A.toOver).left
      (ModObj.smul (M := G.toOver) (X := A.toOver)).left
  kernelIso : kernel (AbelianScheme.toGrpFunctor.map π) ≅ Grp.mk G.toOver
  desc : ∀ (B : AbelianScheme S) (f : A ⟶ B),
    i ≫ AbelianScheme.toOverHom f = toUnit G.toOver ≫ η[B.toOver] →
    ∃! ψ : quotient ⟶ B, π ≫ ψ = f

attribute [instance] QuotientAbelianData.comm QuotientAbelianData.smoothDim
  QuotientAbelianData.etale QuotientAbelianData.finite QuotientAbelianData.flat
  QuotientAbelianData.surj QuotientAbelianData.lfp

/-- Package a quotient `(Q, π)` of `(A, G, i)` with kernel pair into `QuotientAbelianData`. -/
def quotientAbelianSchemeOfKernelPair {S : Scheme.{0}} (g : ℕ)
    (G : FiniteFlatCommGroupScheme S) [Etale G.structureMap]
    (A : AbelianScheme S) [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom]
    (i : G.toOver ⟶ A.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    (Q : Over S) (π : A.toOver ⟶ Q)
    [IsFinite π.left] [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    (hkp : let _ := subgroupModObj i
      IsKernelPair π.left (snd G.toOver A.toOver).left
        (ModObj.smul (M := G.toOver) (X := A.toOver)).left)
    (hdesc : ∀ {Z : Scheme.{0}} (f : A.toOver.left ⟶ Z),
      (snd G.toOver A.toOver).left ≫ f =
        (let _ := subgroupModObj i; (ModObj.smul (M := G.toOver) (X := A.toOver)).left) ≫ f →
      ∃! g' : Q.left ⟶ Z, π.left ≫ g' = f) :
    QuotientAbelianData g G A i := by
  have : Mono i.left := inferInstance
  have : Mono i := ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_mono i.left).mp (congrArg CommaMorphism.left h))⟩
  let res := quotientSeparatedAndGrp G A i Q π hkp
  let grpQ := res.1
  have hsepQ := res.2.1
  have hcommQ := res.2.2.1
  have hmonπ := res.2.2.2
  let _ := grpQ; let _ := hcommQ; let _ := hmonπ
  have hpb_ker : IsPullback i (toUnit G.toOver) π η[Q] :=
    isPullback_kernel_quotientπ G A i Q π hkp
  let π_grp : Grp.mk A.toOver ⟶ Grp.mk Q := Grp.homMk π
  let e_ker : kernel π_grp ≅ Grp.mk G.toOver := by
    let fk : KernelFork π_grp := KernelFork.ofι (Grp.homMk i : Grp.mk G.toOver ⟶ Grp.mk A.toOver)
      (Grp.hom_ext _ _ (by dsimp [π_grp]; simpa using hpb_ker.w))
    have hlim : IsLimit fk := KernelFork.IsLimit.ofι _ _
      (fun {W} (k : W ⟶ Grp.mk A.toOver) hk ↦
        let f_W := hpb_ker.lift k.hom.hom (toUnit W.X) (by
          have hk' := congrArg (fun x ↦ x.hom.hom) hk
          dsimp [π_grp] at hk'
          simpa using hk')
        have : Mono i := ‹Mono i›
        have : IsMonHom f_W :=
          ⟨(cancel_mono i).mp (by simp [f_W, hpb_ker.lift_fst, IsMonHom.one_hom]),
            (cancel_mono i).mp (by
              dsimp [f_W]
              rw [Category.assoc, hpb_ker.lift_fst, IsMonHom.mul_hom,
                Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
                hpb_ker.lift_fst])⟩
        (Grp.homMk f_W : W ⟶ Grp.mk G.toOver))
      (fun {W} k hk ↦ Grp.hom_ext _ _ (by dsimp only; exact hpb_ker.lift_fst _ _ _))
      (fun {W} k hk m hm ↦ Grp.hom_ext _ _ ((cancel_mono i).mp
        ((congrArg (fun x ↦ x.hom.hom) hm).trans (hpb_ker.lift_fst _ _ _).symm)))
    exact (kernelIsKernel π_grp).conePointUniqueUpToIso hlim
  have hEt_ker : Etale (kernel π_grp).X.hom := by
    have hIso : IsIso e_ker.hom.hom.hom.left :=
      ((Over.forget S).mapIso ((Grp.forget (Over S)).mapIso e_ker)).isIso_hom
    have hcomp : e_ker.hom.hom.hom.left ≫ G.structureMap = (kernel π_grp).X.hom :=
      Over.w e_ker.hom.hom.hom
    rw [← hcomp]
    have : IsOpenImmersion e_ker.hom.hom.hom.left := inferInstance
    exact MorphismProperty.comp_mem @Etale _ _ inferInstance ‹Etale G.structureMap›
  have : Surjective π_grp.hom.hom.left := ‹Surjective π.left›
  have : Flat π_grp.hom.hom.left := ‹Flat π.left›
  have : IsFinite π_grp.hom.hom.left := ‹IsFinite π.left›
  have : QuasiCompact π_grp.hom.hom.left := inferInstance
  have hEt_π : Etale π.left := (Grp.etale_iff_etale_kernel π_grp).mpr hEt_ker
  have hSm_π : Smooth π.left := inferInstance
  have hLFP_comp : LocallyOfFinitePresentation (π.left ≫ Q.hom) := by
    rw [Over.w π]
    exact inferInstance
  have hLFP_Q : LocallyOfFinitePresentation Q.hom :=
    LocallyOfFinitePresentation.of_comp_surjective π.left Q.hom
  have : IsProper A.toOver.hom := A.isProper
  have hUC_comp : UniversallyClosed (π.left ≫ Q.hom) := by
    rw [Over.w π]; infer_instance
  have hUC_Q : UniversallyClosed Q.hom := UniversallyClosed.of_comp_surjective π.left Q.hom
  have hProp_Q : IsProper Q.hom := ⟨⟩
  have : LocallyQuasiFinite π.left := LocallyQuasiFinite.of_formallyUnramified _
  have : PureRelativeDimension 0 π.left := inferInstance
  have : SmoothOfRelativeDimension 0 π.left :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      π.left).mpr ⟨hSm_π, inferInstance⟩
  have hSm0g : SmoothOfRelativeDimension (0 + g) (π.left ≫ Q.hom) := by
    rw [Nat.zero_add, Over.w π]; infer_instance
  have hSmDim_Q : SmoothOfRelativeDimension g Q.hom :=
    SmoothOfRelativeDimension.of_comp_surjective (m := 0) π.left Q.hom
  have hConn_Q : GeometricallyConnected Q.hom := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
    let A_y := pullback A.toOver.hom y
    let Q_y := pullback Q.hom y
    let π_y : A_y ⟶ Q_y := pullback.lift (pullback.fst A.toOver.hom y ≫ π.left)
      (pullback.snd A.toOver.hom y) (by rw [Category.assoc, Over.w π, pullback.condition])
    have hpb_y : IsPullback π_y (pullback.fst A.toOver.hom y) (pullback.fst Q.hom y) π.left := by
      refine IsPullback.of_isLimit' ⟨by simp [π_y]⟩ (PullbackCone.IsLimit.mk _
        (fun c ↦ pullback.lift c.snd (c.fst ≫ pullback.snd Q.hom y) (by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc, c.condition,
            Category.assoc, Over.w π]))
        (fun c ↦ pullback.hom_ext (by simp [π_y, c.condition]) (by simp [π_y]))
        (fun c ↦ pullback.lift_fst _ _ _)
        (fun c m hm1 hm2 ↦ pullback.hom_ext (hm2.trans (pullback.lift_fst _ _ _).symm) (by
          rw [pullback.lift_snd]
          have h := congrArg (· ≫ pullback.snd Q.hom y) hm1
          simpa [π_y] using h)))
    have : Surjective π_y := MorphismProperty.of_isPullback hpb_y.flip inferInstance
    have : ConnectedSpace A_y :=
      GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
    exact π_y.surjective.connectedSpace π_y.continuous
  let Q_Ab : AbelianScheme S :=
    { toOver := Q, grpObj := grpQ, isProper := hProp_Q
      smooth := SmoothOfRelativeDimension.smooth g Q.hom, geometricallyConnected := hConn_Q }
  let π_Ab : A ⟶ Q_Ab := AbelianScheme.homMk π (IsMonHom.one_hom π) (IsMonHom.mul_hom π)
  have hπ_eq : AbelianScheme.toOverHom π_Ab = π := AbelianScheme.toOverHom_homMk _ _ _
  refine
    { quotient := Q_Ab
      π := π_Ab
      comm := hcommQ
      smoothDim := hSmDim_Q
      etale := by rw [hπ_eq]; exact hEt_π
      finite := by rw [hπ_eq]; exact ‹IsFinite π.left›
      flat := by rw [hπ_eq]; exact ‹Flat π.left›
      surj := by rw [hπ_eq]; exact ‹Surjective π.left›
      lfp := by rw [hπ_eq]; exact ‹LocallyOfFinitePresentation π.left›
      kernel_incl := by rw [hπ_eq]; exact hpb_ker.w
      hkp := by rw [hπ_eq]; exact hkp
      kernelIso := kernelIsoOfEq (Grp.hom_ext (AbelianScheme.toGrpFunctor.map π_Ab) π_grp hπ_eq) ≪≫ e_ker
      desc := fun B f hf ↦ ?_ }
  have hinv_f : (snd G.toOver A.toOver).left ≫ (AbelianScheme.toOverHom f).left =
      (let _ := subgroupModObj i; (ModObj.smul (M := G.toOver) (X := A.toOver)).left) ≫
        (AbelianScheme.toOverHom f).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    refine congrArg CommaMorphism.left ?_
    let _ := subgroupModObj i
    rw [subgroupModObj_smul, Category.assoc, IsMonHom.mul_hom (AbelianScheme.toOverHom f),
      ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, hf]
    have hfac : (toUnit G.toOver ≫ η[B.toOver]) ⊗ₘ AbelianScheme.toOverHom f =
        (snd G.toOver A.toOver ≫ AbelianScheme.toOverHom f) ≫
          ((λ_ B.toOver).inv ≫ (η[B.toOver] ▷ B.toOver)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hone : ((λ_ B.toOver).inv ≫ (η[B.toOver] ▷ B.toOver)) ≫ μ[B.toOver] = 𝟙 B.toOver := by
      rw [Category.assoc, MonObj.one_mul, Iso.inv_hom_id]
    rw [hfac, Category.assoc, hone, Category.comp_id]
  obtain ⟨ψ_l, hψ_fac, hψ_uniq⟩ := hdesc (AbelianScheme.toOverHom f).left hinv_f
  have : Epi π.left := Flat.epi_of_flat_of_surjective _
  let ψ_over : Q_Ab.toOver ⟶ B.toOver := Over.homMk ψ_l ((cancel_epi π.left).1 (by
    rw [← Category.assoc, hψ_fac, Over.w π, Over.w (AbelianScheme.toOverHom f)]))
  have hπψ : π ≫ ψ_over = AbelianScheme.toOverHom f := Over.OverMorphism.ext hψ_fac
  have hpb1 : IsPullback (pullback.fst A.toOver.hom A.toOver.hom)
      (π ▷ A.toOver).left π.left (pullback.fst Q.hom A.toOver.hom) := by
    refine IsPullback.of_bot ?_ (Over.whiskerRight_left_fst π).symm (.of_hasPullback _ _)
    simpa only [Over.whiskerRight_left_snd, Over.w] using IsPullback.of_hasPullback A.toOver.hom _
  have hflat1 : Flat (π ▷ A.toOver).left := MorphismProperty.of_isPullback hpb1 inferInstance
  have hsurj1 : Surjective (π ▷ A.toOver).left := MorphismProperty.of_isPullback hpb1 inferInstance
  have : Epi (π ▷ A.toOver).left := @Flat.epi_of_flat_of_surjective _ _ _ hflat1 hsurj1
  have : Epi (π ▷ A.toOver) := Over.epi_of_epi_left (π ▷ A.toOver)
  have hpb2 : IsPullback (pullback.snd Q.hom A.toOver.hom)
      (Q ◁ π).left π.left (pullback.snd Q.hom Q.hom) := by
    refine IsPullback.of_bot ?_ (Over.whiskerLeft_left_snd π).symm
      (IsPullback.of_hasPullback Q.hom Q.hom).flip
    simpa only [Over.whiskerLeft_left_fst, Over.w] using
      (IsPullback.of_hasPullback Q.hom A.toOver.hom).flip
  have hflat2 : Flat (Q ◁ π).left := MorphismProperty.of_isPullback hpb2 inferInstance
  have hsurj2 : Surjective (Q ◁ π).left := MorphismProperty.of_isPullback hpb2 inferInstance
  have : Epi (Q ◁ π).left := @Flat.epi_of_flat_of_surjective _ _ _ hflat2 hsurj2
  have : Epi (Q ◁ π) := Over.epi_of_epi_left (Q ◁ π)
  have : Epi (π ⊗ₘ π) := by rw [MonoidalCategory.tensorHom_def]; exact epi_comp _ _
  let ψ_Ab : Q_Ab ⟶ B := AbelianScheme.homMk ψ_over
    (by rw [← IsMonHom.one_hom π, Category.assoc, hπψ, IsMonHom.one_hom])
    ((cancel_epi (π ⊗ₘ π)).1 (by
      rw [← Category.assoc, ← IsMonHom.mul_hom π, Category.assoc, hπψ,
        IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, hπψ]))
  have hψ_eq : AbelianScheme.toOverHom ψ_Ab = ψ_over := AbelianScheme.toOverHom_homMk _ _ _
  refine ⟨ψ_Ab, AbelianScheme.toOverHom_injective (by
    change AbelianScheme.toOverFunctor.map (π_Ab ≫ ψ_Ab) = _
    rw [AbelianScheme.toOverFunctor.map_comp]
    exact (congrArg₂ (· ≫ ·) hπ_eq hψ_eq).trans hπψ), fun ψ' hψ' ↦ ?_⟩
  apply AbelianScheme.hom_ext
  have hψ'_eq := congrArg (fun x ↦ (AbelianScheme.toOverHom x).left) hψ'
  change (AbelianScheme.toOverFunctor.map (π_Ab ≫ ψ')).left = _ at hψ'_eq
  rw [AbelianScheme.toOverFunctor.map_comp] at hψ'_eq
  change (AbelianScheme.toOverHom π_Ab ≫ AbelianScheme.toOverHom ψ').left = _ at hψ'_eq
  rw [hπ_eq, Over.comp_left] at hψ'_eq
  exact (hψ_uniq _ hψ'_eq).trans (congrArg CommaMorphism.left hψ_eq).symm

/-- Construct the quotient abelian scheme `A / G` over arbitrary base `S` whenever `A` admits a
`ClosedInProjSpace` structure and `G ↪ A` is finite étale closed. -/
def etaleQuotientOfClosedInProjSpace {S : Scheme.{0}} (g : ℕ)
    (G : FiniteFlatCommGroupScheme S) [Etale G.structureMap]
    (A : AbelianScheme S) [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (i : G.toOver ⟶ A.toOver) [IsMonHom i] [IsClosedImmersion i.left] :
    QuotientAbelianData g G A i :=
  let _ := subgroupModObj i
  have : Mono i.left := inferInstance
  have : Mono i := ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_mono i.left).mp (congrArg CommaMorphism.left h))⟩
  have : Mono (ModObj.leftSMul G.toOver A.toOver) := mono_leftSMul_subgroupModObj i
  have hcov := hasRelStableAffineCover_of_closedInProjSpace A C G i
  have hex := exists_groupActionQuotient_isTorsor G A.toOver hcov
  let Q := hex.choose
  let π := hex.choose_spec.choose
  have hp := hex.choose_spec.choose_spec
  have : IsFinite π.left := hp.1
  have : Flat π.left := hp.2.1
  have : Surjective π.left := hp.2.2.1
  have : LocallyOfFinitePresentation π.left := hp.2.2.2.1
  quotientAbelianSchemeOfKernelPair g G A i Q π hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
