module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.Main
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorFamily
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Overlap Compatibility for Glued Theta-Chart Minors

Defines `rmThetaOpen`, `RMThetaChartCtx`, `rmMinorCtxOfAffine`, and proves that
`RMChartMinorCtx.localMinor` agrees on overlaps between any two affine opens `V₁, V₂ ⊆ X.U_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section GluedThetaMinorOverlap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Non-affine open `D_+(θ_{m₀}) ⊆ X.U_ab` where `θ_{m₀}` does not vanish. -/
def rmThetaOpen (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n)) : X.U_ab.toScheme.Opens :=
  (rmThetaNullProj X) ⁻¹ᵁ (ProjSpace.hyperplaneBundle _).opens m₀

/-- Theta-chart context on `ι_f : U_f ⟶ X.U_ab.toScheme` without an affine-open constraint on all
of `U_f`, requiring only `New.LandsIn ι_f (rmThetaOpen X m₀)`. -/
structure RMThetaChartCtx (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} (ι_f : U_f ⟶ X.U_ab.toScheme) where
  m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n)
  hι_m₀ : New.LandsIn ι_f (rmThetaOpen X m₀)

lemma RMThetaChartCtx.htop_Dθ {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMThetaChartCtx X ι_f) :
    ⊤ ≤ ι_f ⁻¹ᵁ rmThetaOpen X ctx.m₀ :=
  ((landsIn_iff_preimage_eq_top_gen ι_f (rmThetaOpen X ctx.m₀)).mp ctx.hι_m₀).ge

lemma ctx_V'_le_rmThetaOpen (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f) :
    ctx.V' ≤ rmThetaOpen X ctx.m₀ := by
  rintro y ⟨w, hw, hwy⟩
  have hw0 : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
    dsimp only [RMChartMinorCtx.A_V, RMChartMinorCtx.j_V]
    erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
    exact Limits.pullback.lift_fst _ _ _
  have h0 := congrArg (fun f : Spec (.of Γ(X.U_ab.toScheme, ctx.V)) ⟶ (rmAbelianScheme X).toScheme ↦ f w) hw0
  change ctx.j_V (ctx.A_V.zeroSection w) = (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) at h0
  have hw_in : ctx.hV.fromSpec w ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀ := by
    change (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) ∈ X.N_U.opens ctx.m₀
    rw [← h0]; exact hw
  rw [rmZeroSection_preimage_opens_eq X ctx.m₀] at hw_in
  change y ∈ rmThetaOpen X ctx.m₀; rw [← hwy]; exact hw_in

lemma mem_ctx_V'_iff (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)
    (y : X.U_ab.toScheme) :
    y ∈ ctx.V' ↔ y ∈ ctx.V ⊓ rmThetaOpen X ctx.m₀ := by
  refine ⟨fun hy ↦ ⟨?_, ctx_V'_le_rmThetaOpen X ctx hy⟩, fun ⟨hyV, hyθ⟩ ↦ ?_⟩
  · obtain ⟨w, _, hw⟩ := hy
    change y ∈ ctx.V; rw [← hw, ← SetLike.mem_coe, ← ctx.hV.range_fromSpec]; exact ⟨w, rfl⟩
  · obtain ⟨w, hw⟩ : ∃ w, ctx.hV.fromSpec w = y := by
      change y ∈ (ctx.V : Set X.U_ab.toScheme) at hyV
      rw [← ctx.hV.range_fromSpec] at hyV; exact hyV
    refine ⟨w, ?_, hw⟩
    have hw0 : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
      dsimp only [RMChartMinorCtx.A_V, RMChartMinorCtx.j_V]
      erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
      exact Limits.pullback.lift_fst _ _ _
    have h0 := congrArg (fun f : Spec (.of Γ(X.U_ab.toScheme, ctx.V)) ⟶ (rmAbelianScheme X).toScheme ↦ f w) hw0
    change ctx.j_V (ctx.A_V.zeroSection w) = (rmAbelianScheme X).zeroSection (ctx.hV.fromSpec w) at h0
    change ctx.j_V (ctx.A_V.zeroSection w) ∈ X.N_U.opens ctx.m₀
    rw [h0, hw]
    change y ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀
    rw [rmZeroSection_preimage_opens_eq X ctx.m₀]; exact hyθ

/-- Canonical `RMChartMinorCtx` on `(V ⊓ rmThetaOpen X m₀).ι` for any affine open `V ⊆ X.U_ab`. -/
def rmMinorCtxOfAffine (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (V : X.U_ab.toScheme.affineOpens) (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n)) :
    RMChartMinorCtx X (V.1 ⊓ rmThetaOpen X m₀).ι where
  V := V.1
  hV := V.2
  m₀ := m₀
  hι_V := fun x _ ↦ (x.2 : (x.1 : X.U_ab.toScheme) ∈ V.1 ⊓ rmThetaOpen X m₀).1
  hι_m₀ := fun x _ ↦ (x.2 : (x.1 : X.U_ab.toScheme) ∈ V.1 ⊓ rmThetaOpen X m₀).2

private lemma ofSection_fromSpec_eq' {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    (s : Γ(Y, U)) : PointFn.ofSection s (CommRingCat.of Γ(Y, U)) hU.fromSpec = s := by
  have h1 : PointFn.ofSection s (CommRingCat.of Γ(Y, U))
      (Spec.map (𝟙 (CommRingCat.of Γ(Y, U))) ≫ hU.fromSpec) = s := by
    simp only [PointFn.ofSection_map_fromSpec]; rfl
  simpa [Spec.map_id] using h1

private lemma section_eq_of_fromSpec' {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    {s₁ s₂ : Γ(Y, U)}
    (h : PointFn.ofSection s₁ (CommRingCat.of Γ(Y, U)) hU.fromSpec =
      PointFn.ofSection s₂ (CommRingCat.of Γ(Y, U)) hU.fromSpec) :
    s₁ = s₂ := by
  rwa [ofSection_fromSpec_eq', ofSection_fromSpec_eq'] at h

lemma pullbackSectionsLE_fromSpec_injective {Y : Scheme.{0}} (M : Y.Modules)
    {U : Y.Opens} (hU : IsAffineOpen U) (hle : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    Function.Injective (hU.fromSpec.pullbackSectionsLE M U ⊤ hle) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have himg : hU.fromSpec ''ᵁ ⊤ = U := by
    ext x
    change (∃ y ∈ (⊤ : (Spec (.of Γ(Y, U))).Opens), hU.fromSpec y = x) ↔ x ∈ U
    simp only [TopologicalSpace.Opens.mem_top, true_and]
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; rfl
  have hle_top : ⊤ ≤ hU.fromSpec ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤) := by
    rw [hU.fromSpec.image_top_eq_opensRange, hU.fromSpec.preimage_opensRange]
  have h1 : (hU.fromSpec.pullbackSectionsLE M U ⊤ hle : Γ(M, U) → _) =
      hU.fromSpec.pullbackSectionsLE M (hU.fromSpec ''ᵁ ⊤) ⊤ hle_top ∘
        M.presheaf.map (eqToHom himg).op := by
    ext s; exact (hU.fromSpec.pullbackSectionsLE_map M U ⊤ hle (eqToHom himg) hle_top s).symm
  have h2 : (hU.fromSpec.pullbackSectionsLE M (hU.fromSpec ''ᵁ ⊤) ⊤ hle_top :
      Γ(M, hU.fromSpec ''ᵁ ⊤) → _) =
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app M).app ⊤ ∘
        (M.restrictAppIso hU.fromSpec ⊤).inv :=
    funext fun s ↦ (M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv hU.fromSpec ⊤ s).symm
  rw [h1, h2]
  exact ((ConcreteCategory.bijective_of_isIso _).1.comp (ConcreteCategory.bijective_of_isIso _).1).comp
    (ConcreteCategory.bijective_of_isIso _).1

private lemma cotangent_pullback_eqToHom {R : Type} [CommRing R] (B : AbelianScheme (Spec (.of R)))
    {O₁ O₂ : B.toScheme.Opens} (hO : O₁ = O₂)
    (h1 : B.zeroSection ⁻¹ᵁ O₁ = ⊤) (h2 : B.zeroSection ⁻¹ᵁ O₂ = ⊤)
    (s₁ : Γ(B.toScheme, O₁)) (s₂ : Γ(B.toScheme, O₂))
    (hs : B.toScheme.presheaf.map (eqToHom hO.symm).op s₁ = s₂) :
    let _ : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
    ((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R)).presheaf.map (eqToHom h1.symm).op
      (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R) O₁
        ((B.toScheme.universalDerivation R).d (X := op O₁) s₁)) =
    ((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R)).presheaf.map (eqToHom h2.symm).op
      (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R) O₂
        ((B.toScheme.universalDerivation R).d (X := op O₂) s₂)) := by
  subst hO
  have hs' : s₁ = s₂ := by simpa using hs
  subst hs'; rfl

lemma localMinor_overlap_affine [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (V₁ V₂ : X.U_ab.toScheme.affineOpens) (U : X.U_ab.toScheme.Opens) (hU : IsAffineOpen U)
    (hU1 : U ≤ (rmMinorCtxOfAffine X V₁ m₀).V')
    (hU2 : U ≤ (rmMinorCtxOfAffine X V₂ m₀).V') :
    let ctx₁ := rmMinorCtxOfAffine X V₁ m₀
    let ctx₂ := rmMinorCtxOfAffine X V₂ m₀
    (rmHodgeLine X).obj.presheaf.map (homOfLE hU1).op (ctx₁.localMinor m) =
      (rmHodgeLine X).obj.presheaf.map (homOfLE hU2).op (ctx₂.localMinor m) := by
  intro ctx₁ ctx₂
  let R' := Γ(X.U_ab.toScheme, U)
  let f : Spec (.of R') ⟶ X.U_ab.toScheme := hU.fromSpec
  have hf_U : New.LandsIn f U := by simpa [Spec.map_id] using landsIn_fromSpec hU (𝟙 _)
  have hf1' : New.LandsIn f ctx₁.V' := hf_U.mono hU1
  have hf2' : New.LandsIn f ctx₂.V' := hf_U.mono hU2
  have hf1V : New.LandsIn f ctx₁.V := fun x hx ↦ ((mem_ctx_V'_iff X ctx₁ (f x)).mp (hf1' hx)).1
  have hf2V : New.LandsIn f ctx₂.V := fun x hx ↦ ((mem_ctx_V'_iff X ctx₂ (f x)).mp (hf2' hx)).1
  obtain ⟨t₁, ht₁⟩ := hf1V.exists_lift
  obtain ⟨t₂, ht₂⟩ := hf2V.exists_lift
  let φ₁ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx₁.V)) := t₁ ≫ ctx₁.hV.isoSpec.hom
  let φ₂ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx₂.V)) := t₂ ≫ ctx₂.hV.isoSpec.hom
  have hφ₁ : φ₁ ≫ ctx₁.hV.fromSpec = f := by
    dsimp only [φ₁]; rw [Category.assoc, ctx₁.hV.isoSpec_hom_fromSpec]; exact ht₁
  have hφ₂ : φ₂ ≫ ctx₂.hV.fromSpec = f := by
    dsimp only [φ₂]; rw [Category.assoc, ctx₂.hV.isoSpec_hom_fromSpec]; exact ht₂
  have hW₁ : New.LandsIn φ₁ ctx₁.W_V := fun x hx ↦ by
    have hfx : f x ∈ ctx₁.V' := hf1' hx
    obtain ⟨w, hw, hw_eq⟩ := hfx
    have hweq : ctx₁.hV.fromSpec w = ctx₁.hV.fromSpec (φ₁ x) := by
      have h2 := congrArg (fun g : Spec (.of R') ⟶ X.U_ab.toScheme ↦ g x) hφ₁
      exact hw_eq.trans h2.symm
    change φ₁ x ∈ ctx₁.W_V
    rw [← ctx₁.hV.isOpenImmersion_fromSpec.base_open.injective hweq]
    exact hw
  have hW₂ : New.LandsIn φ₂ ctx₂.W_V := fun x hx ↦ by
    have hfx : f x ∈ ctx₂.V' := hf2' hx
    obtain ⟨w, hw, hw_eq⟩ := hfx
    have hweq : ctx₂.hV.fromSpec w = ctx₂.hV.fromSpec (φ₂ x) := by
      have h2 := congrArg (fun g : Spec (.of R') ⟶ X.U_ab.toScheme ↦ g x) hφ₂
      exact hw_eq.trans h2.symm
    change φ₂ x ∈ ctx₂.W_V
    rw [← ctx₂.hV.isOpenImmersion_fromSpec.base_open.injective hweq]
    exact hw
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) ctx₁.A_V.toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) ctx₁.hV.fromSpec
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) ctx₂.A_V.toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) ctx₂.hV.fromSpec
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) ((rmAbelianScheme X).baseChange f).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) f
  have hU_top : ⊤ ≤ f ⁻¹ᵁ U := ((landsIn_iff_preimage_eq_top_gen f U).mp hf_U).ge
  apply pullbackSectionsLE_fromSpec_injective (rmHodgeLine X).obj hU hU_top
  have hle1 : ⊤ ≤ f ⁻¹ᵁ ctx₁.V' := ((landsIn_iff_preimage_eq_top_gen f ctx₁.V').mp hf1').ge
  have hle2 : ⊤ ≤ f ⁻¹ᵁ ctx₂.V' := ((landsIn_iff_preimage_eq_top_gen f ctx₂.V').mp hf2').ge
  have hmap1 := Scheme.Hom.pullbackSectionsLE_map f (rmHodgeLine X).obj ctx₁.V' ⊤ hle1 (homOfLE hU1) hU_top
    (ctx₁.localMinor m)
  have hmap2 := Scheme.Hom.pullbackSectionsLE_map f (rmHodgeLine X).obj ctx₂.V' ⊤ hle2 (homOfLE hU2) hU_top
    (ctx₂.localMinor m)
  change f.pullbackSectionsLE (rmHodgeLine X).obj U ⊤ hU_top _ =
    f.pullbackSectionsLE (rmHodgeLine X).obj U ⊤ hU_top _
  rw [hmap1, hmap2]
  have hinj_mod : Function.Injective ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) R' f).hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso _).1
  apply hinj_mod
  have hsp1 := ctx₁.localMinor_spec m f φ₁ hφ₁ hW₁
  have hsp2 := ctx₂.localMinor_spec m f φ₂ hφ₂ hW₂
  have hch1 := pullback_chartHodgeSection_gen ctx₁.A_V (Module.finrank ℚ F) (ctx₁.N_V.opens m₀)
    (fun k ↦ ctx₁.π_V (MvPolynomial.X (m k))) φ₁ hW₁ ((rmAbelianScheme X).baseChange f)
    (baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁)
    (isPullback_baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁)
    (zeroSection_baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁)
  have hch2 := pullback_chartHodgeSection_gen ctx₂.A_V (Module.finrank ℚ F) (ctx₂.N_V.opens m₀)
    (fun k ↦ ctx₂.π_V (MvPolynomial.X (m k))) φ₂ hW₂ ((rmAbelianScheme X).baseChange f)
    (baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂)
    (isPullback_baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂)
    (zeroSection_baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂)
  change _ = _ at hsp1 hsp2
  have hm1 : (hodgeLinePullbackModIso (rmAbelianScheme X) (Module.finrank ℚ F) ctx₁.hV.fromSpec f φ₁ hφ₁).hom =
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ₁ (hodgeLine _ ctx₁.A_V _)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso (Module.finrank ℚ F) φ₁ _
          (isPullback_baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁)
          (zeroSection_baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁))).hom := rfl
  have hm2 : (hodgeLinePullbackModIso (rmAbelianScheme X) (Module.finrank ℚ F) ctx₂.hV.fromSpec f φ₂ hφ₂).hom =
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ₂ (hodgeLine _ ctx₂.A_V _)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso (Module.finrank ℚ F) φ₂ _
          (isPullback_baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂)
          (zeroSection_baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂))).hom := rfl
  erw [hsp1, hsp2, hm1, hm2, hch1, hch2]
  congr 1; congr 1
  ext k
  let B := (rmAbelianScheme X).baseChange f
  let j_B := Limits.pullback.fst (rmAbelianScheme X).toOver.hom f
  let N_B := X.N_U.pull j_B
  let p_φ₁ := baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁
  let p_φ₂ := baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂
  have hp1_eq : (p_φ₁ ⁻¹ᵁ ctx₁.N_V.opens m₀ : B.toScheme.Opens) = (N_B.opens m₀ : B.toScheme.Opens) := by
    ext x; change ctx₁.j_V (p_φ₁ x) ∈ X.N_U.opens m₀ ↔ j_B x ∈ X.N_U.opens m₀
    have hpf : p_φ₁ ≫ ctx₁.j_V = j_B := Limits.pullback.lift_fst _ _ _
    rw [← Scheme.Hom.comp_apply, hpf]; rfl
  have hp2_eq : (p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀ : B.toScheme.Opens) = (N_B.opens m₀ : B.toScheme.Opens) := by
    ext x; change ctx₂.j_V (p_φ₂ x) ∈ X.N_U.opens m₀ ↔ j_B x ∈ X.N_U.opens m₀
    have hpf : p_φ₂ ≫ ctx₂.j_V = j_B := Limits.pullback.lift_fst _ _ _
    rw [← Scheme.Hom.comp_apply, hpf]; rfl
  have hpre_eq : p_φ₁ ⁻¹ᵁ ctx₁.N_V.opens m₀ = p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀ := hp1_eq.trans hp2_eq.symm
  have hsec_eq' : B.toScheme.presheaf.map (eqToHom hpre_eq.symm).op
        (p_φ₁.app (ctx₁.N_V.opens m₀) (ctx₁.π_V (MvPolynomial.X (m k)))) =
      p_φ₂.app (ctx₂.N_V.opens m₀) (ctx₂.π_V (MvPolynomial.X (m k))) := by
    refine B.toScheme.sheaf.eq_of_locally_eq'
      (fun W : {W : B.toScheme.Opens // IsAffineOpen W ∧ W ≤ p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀} ↦ W.1)
      (p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀) (fun W ↦ homOfLE W.2.2)
      (fun x hx ↦ by
        obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWN⟩ :=
          B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx (p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀).isOpen
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWN⟩, hxW⟩) _ _ fun W ↦ ?_
    apply section_eq_of_fromSpec' W.2.1
    let t := W.2.1.fromSpec
    have htW : New.LandsIn t W.1 := by simpa [Spec.map_id] using landsIn_fromSpec W.2.1 (𝟙 _)
    have hle_c1 : W.1 ≤ p_φ₁ ⁻¹ᵁ ctx₁.N_V.opens m₀ := W.2.2.trans hpre_eq.ge
    have h1 : PointFn.ofSection (B.toScheme.presheaf.map (homOfLE W.2.2).op
        (B.toScheme.presheaf.map (eqToHom hpre_eq.symm).op
          (p_φ₁.app (ctx₁.N_V.opens m₀) (ctx₁.π_V (MvPolynomial.X (m k)))))) (.of Γ(B.toScheme, W.1)) t =
        N_B.transition m₀ (m k) (.of Γ(B.toScheme, W.1)) t := by
      have happ_t := PointFn.ofSection_appLE (p := p_φ₁) hle_c1
        (ctx₁.π_V (MvPolynomial.X (m k))) htW
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have heq_map : (eqToHom hpre_eq.symm).op ≫ (homOfLE (W.2.2 : W.1 ≤ p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀)).op =
          (homOfLE hle_c1).op := Subsingleton.elim _ _
      rw [heq_map]
      erw [happ_t]
      have ht_nv1 : New.LandsIn (t ≫ p_φ₁) (ctx₁.N_V.opens m₀) :=
        New.landsIn_preimage.mp (htW.mono hle_c1)
      erw [ctx₁.hπ_ev ht_nv1 (MvPolynomial.X (m k)), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact congrArg (X.N_U.transition m₀ (m k) (.of Γ(B.toScheme, W.1)))
        (by erw [Category.assoc, Limits.pullback.lift_fst]; rfl)
    have h2 : PointFn.ofSection (B.toScheme.presheaf.map (homOfLE W.2.2).op
        (p_φ₂.app (ctx₂.N_V.opens m₀) (ctx₂.π_V (MvPolynomial.X (m k))))) (.of Γ(B.toScheme, W.1)) t =
        N_B.transition m₀ (m k) (.of Γ(B.toScheme, W.1)) t := by
      have happ_t := PointFn.ofSection_appLE (p := p_φ₂) W.2.2
        (ctx₂.π_V (MvPolynomial.X (m k))) htW
      erw [happ_t]
      have ht_nv2 : New.LandsIn (t ≫ p_φ₂) (ctx₂.N_V.opens m₀) :=
        New.landsIn_preimage.mp (htW.mono W.2.2)
      erw [ctx₂.hπ_ev ht_nv2 (MvPolynomial.X (m k)), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact congrArg (X.N_U.transition m₀ (m k) (.of Γ(B.toScheme, W.1)))
        (by erw [Category.assoc, Limits.pullback.lift_fst]; rfl)
    exact h1.trans h2.symm
  have hzb1 : B.zeroSection ⁻¹ᵁ (p_φ₁ ⁻¹ᵁ ctx₁.N_V.opens m₀) = ⊤ := by
    change (B.zeroSection ≫ p_φ₁) ⁻¹ᵁ ctx₁.N_V.opens m₀ = ⊤
    rw [zeroSection_baseChangeLift (rmAbelianScheme X) ctx₁.hV.fromSpec f φ₁ hφ₁]
    exact (landsIn_iff_preimage_eq_top_gen φ₁ ctx₁.W_V).mp hW₁
  have hzb2 : B.zeroSection ⁻¹ᵁ (p_φ₂ ⁻¹ᵁ ctx₂.N_V.opens m₀) = ⊤ := by
    change (B.zeroSection ≫ p_φ₂) ⁻¹ᵁ ctx₂.N_V.opens m₀ = ⊤
    rw [zeroSection_baseChangeLift (rmAbelianScheme X) ctx₂.hV.fromSpec f φ₂ hφ₂]
    exact (landsIn_iff_preimage_eq_top_gen φ₂ ctx₂.W_V).mp hW₂
  exact cotangent_pullback_eqToHom B hpre_eq hzb1 hzb2 _ _ hsec_eq'

end GluedThetaMinorOverlap

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
