module

public import Lib.HilbertModularForms.Geometry.Engine.NormalizationCompact
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.Tactic.Lemma

/-!
# Abstract Consecutive-Weight Nonvanishing Sections

Proves over abstract scheme and sheaf variables:
1. `evalViaTriv₁_ne_zero_of_mem_nonvanishingLocus`: a global section of `ω^{⊗ k}` whose
   nonvanishing locus contains `η x` evaluates to a nonzero complex number under `evalViaTriv₁`.
2. `exists_open_section_nonvanishing_of_affine_pushforward`: if `U' ⊆ Y'` is an open with
   quasi-coherent pushforward `U'.ι_* ω`, then over any affine open `V' ⊆ Y'` containing `U'.ι x`,
   there is a section of `ω` over `U'.ι ⁻¹ᵁ V'` nonvanishing at `x`.
3. `exists_consec_nonvanishing_sections_abstract`: given a finite morphism `π : Y' ⟶ Y_base`,
   an ample line bundle `ℒ` on `Y_base` pulling back along `U'.ι ≫ π` to `ω^{⊗ d_wt}`, and a
   point `x : U'`, produces `k₀ : ℕ` and global sections `s₀ : Γ(ω^{⊗ k₀}, ⊤)`,
   `s₁ : Γ(ω^{⊗ (k₀ + 1)}, ⊤)` both nonvanishing at `x`.
4. `isAmple_s7QuotientProjModel_ℒ_even`: `LineBundleClass.mk Q.ℒ_even` is ample on
   `quotient L.σY'` for every `Q : S7QuotientProjModel L`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections

section SpecCEval

private lemma fromUnitSpecℂ_injective : Function.Injective fromUnitSpecℂ := by
  intro x y hxy
  have h1 : fromSpecℂTop (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) x) =
      fromSpecℂTop (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) y) := hxy
  have h2 : (Scheme.ΓSpecIso (.of ℂ)).hom.hom
        (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) x) =
      (Scheme.ΓSpecIso (.of ℂ)).hom.hom
        (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) y) := h1
  have h3 := congrArg (Scheme.ΓSpecIso (.of ℂ)).inv.hom h2
  rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at h3
  exact (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ))).injective h3

/-- If `η x` lies in the nonvanishing locus of `s : Γ(ω^{⊗ k}, ⊤)`, then
`evalViaTriv₁ η triv k s ≠ 0`. -/
theorem evalViaTriv₁_ne_zero_of_mem_nonvanishingLocus {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (η : Spec (.of ℂ) ⟶ U')
    (triv : (InvertibleSheaf.pullback η).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (x : Spec (.of ℂ)) (hx : η x ∈ (TauCeti.tensorPow ω k).obj.nonvanishingLocus s) :
    evalViaTriv₁ η triv k s ≠ 0 := by
  let Ψ : (Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj ≅
      𝟙_ (Spec (.of ℂ)).Modules :=
    eqToIso (InvertibleSheaf.pullback_obj_obj η (TauCeti.tensorPow ω k)).symm ≪≫
      (SheafOfModules.isInvertible (Spec (.of ℂ))).ι.mapIso
        (monoidalTensorPowIso (InvertibleSheaf.pullback η) ω k ≪≫
          TauCeti.tensorPowMapIso triv k ≪≫ TauCeti.tensorPowUnitIso k)
  let t_pb : Γ((Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj, ⊤) :=
    η.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s
  have hx1 : x ∈ ((Scheme.Modules.pullback η).obj (TauCeti.tensorPow ω k).obj).nonvanishingLocus
      t_pb := by
    have hpb := Scheme.Hom.nonvanishingLocus_pullbackSections (M := (TauCeti.tensorPow ω k).obj) η s
    exact hpb.symm ▸ hx
  have hx2 : x ∈ (𝟙_ (Spec (.of ℂ)).Modules).nonvanishingLocus (Ψ.hom.app ⊤ t_pb) := by
    rwa [Scheme.Modules.nonvanishingLocus_hom_app Ψ t_pb]
  intro h0
  have hzero : Ψ.hom.app ⊤ t_pb = 0 :=
    fromUnitSpecℂ_injective (h0.trans (map_zero fromUnitSpecℂ).symm)
  rw [hzero] at hx2
  have hx3 : x ∈ Scheme.Modules.nonvanishingLocus
      (SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf)
      (show Γ(SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf, ⊤) from (0 : Γ(Spec (.of ℂ), ⊤))) :=
    hx2
  rw [Scheme.Modules.nonvanishingLocus_unit, Scheme.basicOpen_zero] at hx3
  exact hx3

end SpecCEval

section LocalAffineSection

/-- On an open `U' ⊆ Y'` with quasi-coherent pushforward `U'.ι_* ω`, over any affine open
`V' ⊆ Y'` containing `U'.ι x`, there is a section of `ω` over `U'.ι ⁻¹ᵁ V'` nonvanishing at `x`. -/
theorem exists_open_section_nonvanishing_of_affine_pushforward
    {Y' : Scheme.{0}} (U' : Y'.Opens) (ω : InvertibleSheaf U'.toScheme)
    [hqc : ((Scheme.Modules.pushforward U'.ι).obj ω.obj).IsQuasicoherent]
    {V' : Y'.Opens} (hV' : IsAffineOpen V')
    (x : U'.toScheme) (hxV' : U'.ι x ∈ V') :
    ∃ t : Γ(ω.obj, U'.ι ⁻¹ᵁ V'), x ∈ ω.obj.nonvanishingLocus t := by
  let ℱ : Y'.Modules := (Scheme.Modules.pushforward U'.ι).obj ω.obj
  have hxU' : U'.ι x ∈ U' := x.2
  obtain ⟨f, hfU', hxf⟩ := hV'.exists_basicOpen_le ⟨U'.ι x, hxU'⟩ hxV'
  have hD_le : Y'.basicOpen f ≤ U'.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact hfU'
  have hB_aff : IsAffineOpen (U'.ι ⁻¹ᵁ Y'.basicOpen f) :=
    (hV'.basicOpen f).preimage_of_isOpenImmersion U'.ι hD_le
  have hxB : x ∈ U'.ι ⁻¹ᵁ Y'.basicOpen f := hxf
  obtain ⟨t_B, ht_B⟩ := Scheme.Modules.exists_mem_nonvanishingLocus_of_isAffineOpen ω.obj hB_aff hxB
  obtain ⟨n, t, ht⟩ := ℱ.exists_pow_smul_eq_map hV' f rfl (Y'.basicOpen_le f) t_B
  let t_ω : Γ(ω.obj, U'.ι ⁻¹ᵁ V') := t
  refine ⟨t_ω, (inf_le_right : (U'.ι ⁻¹ᵁ Y'.basicOpen f) ⊓ ω.obj.nonvanishingLocus t_ω ≤ _) ?_⟩
  rw [← Scheme.Modules.nonvanishingLocus_map
      (homOfLE (Scheme.Hom.preimage_mono U'.ι (Y'.basicOpen_le f))) t_ω]
  have ht' : ((U'.ι.app (Y'.basicOpen f)).hom
        (Y'.presheaf.map (homOfLE (Y'.basicOpen_le f)).op f)) ^ n • t_B =
      ω.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono U'.ι (Y'.basicOpen_le f))).op t_ω := by
    rw [← map_pow]
    exact ht
  rw [← ht', Scheme.Modules.nonvanishingLocus_smul]
  refine ⟨?_, ht_B⟩
  rw [SetLike.mem_coe, U'.toScheme.mem_basicOpen _ x hxB]
  have hu : IsUnit (Y'.presheaf.map (homOfLE (Y'.basicOpen_le f)).op f) :=
    Y'.toRingedSpace.isUnit_res_basicOpen f
  exact ((hu.map (U'.ι.app (Y'.basicOpen f)).hom).pow n).map _

end LocalAffineSection

section AbstractConsecSections

private lemma whiskerRight_app_tmulRight_aux {X : Scheme.{0}} {F F' L : X.Modules} (g : F ⟶ F')
    {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    (g ▷ L).app U (Scheme.Modules.tmulRight F e t) =
      Scheme.Modules.tmulRight F' e (g.app U t) := by
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) g L)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
  exact h.symm

private lemma tensorHom_app_tmulRight_aux {X : Scheme.{0}} {F F' L L' : X.Modules}
    (g₁ : F ⟶ F') (g₂ : L ⟶ L') {U : X.Opens} (e : Γ(L, U)) (t : Γ(F, U)) :
    (g₁ ⊗ₘ g₂).app U (Scheme.Modules.tmulRight F e t) =
      Scheme.Modules.tmulRight F' (g₂.app U e) (g₁.app U t) := by
  rw [MonoidalCategory.tensorHom_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    whiskerRight_app_tmulRight_aux, Scheme.Modules.whiskerLeft_app_tmulRight]

private lemma pullback_tensorPow_iso {U' Y_base : Scheme.{0}} (jπ : U' ⟶ Y_base)
    (ℒ L₀ : InvertibleSheaf Y_base) (ω : InvertibleSheaf U') (d_wt n₀ n : ℕ)
    (e₀ : L₀ ≅ TauCeti.tensorPow ℒ n₀)
    (eℒ : (InvertibleSheaf.pullback jπ).obj ℒ ≅ TauCeti.tensorPow ω d_wt) :
    Nonempty ((Scheme.Modules.pullback jπ).obj (TauCeti.tensorPow L₀.obj n) ≅
      (TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj) := by
  have h1 : (Scheme.Modules.pullback jπ).obj (TauCeti.tensorPow L₀.obj n) ≅
      ((InvertibleSheaf.pullback jπ).obj (TauCeti.tensorPow L₀ n)).obj :=
    (Scheme.Modules.pullback jπ).mapIso (eqToIso (InvertibleSheaf.tensorPow_obj L₀ n)).symm ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj jπ (TauCeti.tensorPow L₀ n)).symm
  have h2 : (InvertibleSheaf.pullback jπ).obj (TauCeti.tensorPow L₀ n) ≅
      TauCeti.tensorPow ω (d_wt * (n₀ * n)) :=
    (InvertibleSheaf.pullback jπ).mapIso (TauCeti.tensorPowMapIso e₀ n) ≪≫
      (InvertibleSheaf.pullback jπ).mapIso (Rationality.HodgeFrame.tensorPowMulIso ℒ n₀ n).symm ≪≫
      monoidalTensorPowIso (InvertibleSheaf.pullback jπ) ℒ (n₀ * n) ≪≫
      TauCeti.tensorPowMapIso eℒ (n₀ * n) ≪≫
      (Rationality.HodgeFrame.tensorPowMulIso ω d_wt (n₀ * n)).symm
  exact ⟨h1 ≪≫ (SheafOfModules.isInvertible U').ι.mapIso h2⟩

private lemma adj_symm_app_pullbackSections {Z Y : Scheme.{0}} (g : Z ⟶ Y) {ℰ : Y.Modules}
    {N : Z.Modules} (f : ℰ ⟶ (Scheme.Modules.pushforward g).obj N) (V : Y.Opens)
    (t : Γ(ℰ, V)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv ℰ N).symm f).app (g ⁻¹ᵁ V)
        (g.pullbackSections ℰ V t) =
      f.app V t := by
  let α := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv ℰ N).symm f
  have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g α V t
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **Abstract Consecutive-Weight Nonvanishing Sections:**
Given a finite morphism `π : Y' ⟶ Y_base`, an open `U' ⊆ Y'`, an invertible sheaf `ω` on `U'`
whose pushforward `U'.ι_* (ω^{⊗ 1})` (and `π_* U'.ι_* (ω^{⊗ 1})`) is quasi-coherent, an ample line
bundle `ℒ` on `Y_base` whose pullback along `U'.ι ≫ π` is isomorphic to `ω^{⊗ d_wt}`, and any point
`x : U'`, there exists `k₀ : ℕ` together with global sections `s₀ : Γ(ω^{⊗ k₀}, ⊤)` and
`s₁ : Γ(ω^{⊗ (k₀ + 1)}, ⊤)` both nonvanishing at `x`. -/
theorem exists_consec_nonvanishing_sections_abstract
    {Y' Y_base : Scheme.{0}} (π : Y' ⟶ Y_base) [IsFinite π]
    (U' : Y'.Opens) (ω : InvertibleSheaf U'.toScheme)
    [((Scheme.Modules.pushforward U'.ι).obj (TauCeti.tensorPow ω 1).obj).IsQuasicoherent]
    [((Scheme.Modules.pushforward π).obj
        ((Scheme.Modules.pushforward U'.ι).obj (TauCeti.tensorPow ω 1).obj)).IsQuasicoherent]
    (ℒ : InvertibleSheaf Y_base) (hℒ_amp : (LineBundleClass.mk ℒ).IsAmple)
    (d_wt : ℕ)
    (eℒ : (InvertibleSheaf.pullback (U'.ι ≫ π)).obj ℒ ≅ TauCeti.tensorPow ω d_wt)
    (x : U'.toScheme) :
    ∃ k₀ : ℕ,
      (∃ s₀ : Γ((TauCeti.tensorPow ω k₀).obj, ⊤),
        x ∈ (TauCeti.tensorPow ω k₀).obj.nonvanishingLocus s₀) ∧
      (∃ s₁ : Γ((TauCeti.tensorPow ω (k₀ + 1)).obj, ⊤),
        x ∈ (TauCeti.tensorPow ω (k₀ + 1)).obj.nonvanishingLocus s₁) := by
  let jπ : U'.toScheme ⟶ Y_base := U'.ι ≫ π
  let y : Y_base := jπ x
  have : CompactSpace Y_base := hℒ_amp.compactSpace
  have : QuasiSeparatedSpace Y_base := hℒ_amp.quasiSeparatedSpace
  obtain ⟨n₀, -, L₀, hL₀, σ, hyV, hAffV⟩ := hℒ_amp.exists_isAffineOpen_nonvanishingLocus y
  have hL₀_eq : LineBundleClass.mk L₀ = LineBundleClass.mk (TauCeti.tensorPow ℒ n₀) :=
    hL₀.trans (LineBundleClass.mk_tensorPow ℒ n₀).symm
  obtain ⟨e₀_mod⟩ := LineBundleClass.mk_eq_mk_iff.mp hL₀_eq
  let e₀ : L₀ ≅ TauCeti.tensorPow ℒ n₀ := ObjectProperty.isoMk _ e₀_mod
  let V : Y_base.Opens := L₀.obj.nonvanishingLocus σ
  have hAffV' : IsAffineOpen (π ⁻¹ᵁ V) := hAffV.preimage π
  have hxV' : U'.ι x ∈ π ⁻¹ᵁ V := hyV
  obtain ⟨t, ht_nv⟩ := exists_open_section_nonvanishing_of_affine_pushforward U'
    (TauCeti.tensorPow ω 1) hAffV' x hxV'
  let ℳ₁ : Y_base.Modules := (Scheme.Modules.pushforward π).obj
    ((Scheme.Modules.pushforward U'.ι).obj (TauCeti.tensorPow ω 1).obj)
  have hext := Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection
    (L := L₀.obj) ℳ₁ (U := ⊤) (by simpa using isCompact_univ)
    (by simpa using isQuasiSeparated_univ) σ (show Γ(ℳ₁, V) from t)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hext
  let n : ℕ := max N 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
  obtain ⟨t', ht'⟩ := hN n (le_max_left N 1)
  obtain ⟨φ₀⟩ := pullback_tensorPow_iso jπ ℒ L₀ ω d_wt n₀ n e₀ eℒ
  -- Even-weight global section `s₀`
  let pb_σ : Γ((Scheme.Modules.pullback jπ).obj (TauCeti.tensorPow L₀.obj n), ⊤) :=
    jπ.pullbackSections (TauCeti.tensorPow L₀.obj n) ⊤ (Scheme.Modules.tensorPowSection σ n)
  let s₀ : Γ((TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj, ⊤) := φ₀.hom.app ⊤ pb_σ
  have hs₀_nv : x ∈ (TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj.nonvanishingLocus s₀ := by
    dsimp only [s₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app φ₀ pb_σ]
    have hpb := Scheme.Hom.nonvanishingLocus_pullbackSections
      (M := TauCeti.tensorPow L₀.obj n) jπ (Scheme.Modules.tensorPowSection σ n)
    have hpow := Scheme.Modules.nonvanishingLocus_tensorPowSection σ hn_pos
    have hx_pb : x ∈ ((Scheme.Modules.pullback jπ).obj (TauCeti.tensorPow L₀.obj n)).nonvanishingLocus
        pb_σ := hpb.symm ▸ (hpow.symm ▸ hyV)
    exact hx_pb
  -- Odd-weight global section `s₁`
  let counit₁ : (Scheme.Modules.pullback jπ).obj ℳ₁ ⟶ (TauCeti.tensorPow ω 1).obj :=
    ((Scheme.Modules.pullbackPushforwardAdjunction jπ).homEquiv ℳ₁
      (TauCeti.tensorPow ω 1).obj).symm
      ((Scheme.Modules.pushforwardComp U'.ι π).hom.app (TauCeti.tensorPow ω 1).obj)
  let e_add : (TauCeti.tensorPow ω 1).obj ⊗ (TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj ≅
      (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj :=
    (SheafOfModules.isInvertible U'.toScheme).ι.mapIso
      (TauCeti.tensorPowAddIso ω 1 (d_wt * (n₀ * n)))
  let Φ₁ : (Scheme.Modules.pullback jπ).obj (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n) ⟶
      (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj :=
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback jπ) ℳ₁ (TauCeti.tensorPow L₀.obj n) ≫
      (counit₁ ⊗ₘ φ₀.hom) ≫ e_add.hom
  let pb_t' : Γ((Scheme.Modules.pullback jπ).obj (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n), ⊤) :=
    jπ.pullbackSections (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n) ⊤ t'
  let s₁ : Γ((TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj, ⊤) := Φ₁.app ⊤ pb_t'
  -- Identify `s₁` restricted to `W := jπ ⁻¹ᵁ V`
  let W : U'.toScheme.Opens := jπ ⁻¹ᵁ V
  let jV : V ⟶ ⊤ := homOfLE (L₀.obj.nonvanishingLocus_le σ)
  let jW : W ⟶ ⊤ := homOfLE le_top
  let tW : Γ((TauCeti.tensorPow ω 1).obj, W) := t
  have htW_nv : x ∈ (TauCeti.tensorPow ω 1).obj.nonvanishingLocus tW := ht_nv
  have hres_s₁ : (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.presheaf.map jW.op s₁ =
      e_add.hom.app W (Scheme.Modules.tmulRight (TauCeti.tensorPow ω 1).obj
        ((TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj.presheaf.map jW.op s₀) tW) := by
    have hnat1 : (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.presheaf.map jW.op
          (Φ₁.app ⊤ pb_t') =
        Φ₁.app W (((Scheme.Modules.pullback jπ).obj
          (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n)).presheaf.map jW.op pb_t') :=
      (Φ₁.naturality_apply jW pb_t').symm
    have hpb_t' : ((Scheme.Modules.pullback jπ).obj (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n)).presheaf.map
          jW.op pb_t' =
        jπ.pullbackSections (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n) V
          ((ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n).presheaf.map jV.op t') := by
      have h1 := Scheme.Hom.presheaf_map_pullbackSectionsLE jπ (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n)
        ⊤ ⊤ jπ.preimage_top.ge jW t'
      have h2 := (Scheme.Hom.pullbackSectionsLE_map jπ (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n)
        ⊤ W (jW.le.trans jπ.preimage_top.ge) jV le_rfl t').symm
      rw [Scheme.Hom.pullbackSectionsLE_top] at h1
      rw [Scheme.Hom.pullbackSectionsLE_self] at h2
      exact h1.trans h2
    have hpb_σ : ((Scheme.Modules.pullback jπ).obj (TauCeti.tensorPow L₀.obj n)).presheaf.map
          jW.op pb_σ =
        jπ.pullbackSections (TauCeti.tensorPow L₀.obj n) V
          (Scheme.Modules.tensorPowSection (L₀.obj.presheaf.map jV.op σ) n) := by
      have h1 := Scheme.Hom.presheaf_map_pullbackSectionsLE jπ (TauCeti.tensorPow L₀.obj n)
        ⊤ ⊤ jπ.preimage_top.ge jW (Scheme.Modules.tensorPowSection σ n)
      have h2 := (Scheme.Hom.pullbackSectionsLE_map jπ (TauCeti.tensorPow L₀.obj n)
        ⊤ W (jW.le.trans jπ.preimage_top.ge) jV le_rfl (Scheme.Modules.tensorPowSection σ n)).symm
      rw [Scheme.Hom.pullbackSectionsLE_top] at h1
      rw [Scheme.Hom.pullbackSectionsLE_self] at h2
      exact (h1.trans h2).trans (congrArg _ (Scheme.Modules.map_tensorPowSection jV σ n))
    have hres_s₀ : (TauCeti.tensorPow ω (d_wt * (n₀ * n))).obj.presheaf.map jW.op s₀ =
        φ₀.hom.app W (jπ.pullbackSections (TauCeti.tensorPow L₀.obj n) V
          (Scheme.Modules.tensorPowSection (L₀.obj.presheaf.map jV.op σ) n)) :=
      (φ₀.hom.naturality_apply jW pb_σ).symm.trans (congrArg (φ₀.hom.app W) hpb_σ)
    have hδ_app : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback jπ) ℳ₁
          (TauCeti.tensorPow L₀.obj n)).app W
          (jπ.pullbackSections (ℳ₁ ⊗ TauCeti.tensorPow L₀.obj n) V
            (Scheme.Modules.tmulRight ℳ₁
              (Scheme.Modules.tensorPowSection (L₀.obj.presheaf.map jV.op σ) n)
              (show Γ(ℳ₁, V) from t))) =
        Scheme.Modules.tmulRight ((Scheme.Modules.pullback jπ).obj ℳ₁)
          (jπ.pullbackSections (TauCeti.tensorPow L₀.obj n) V
            (Scheme.Modules.tensorPowSection (L₀.obj.presheaf.map jV.op σ) n))
          (jπ.pullbackSections ℳ₁ V (show Γ(ℳ₁, V) from t)) := by
      rw [Scheme.Modules.tmulRight_apply, Scheme.Hom.δ_app_pullbackSections_μ,
        ← Scheme.Modules.tmulRight_apply]
    have hcounit_t : counit₁.app W (jπ.pullbackSections ℳ₁ V (show Γ(ℳ₁, V) from t)) = tW := by
      have h := adj_symm_app_pullbackSections jπ
        ((Scheme.Modules.pushforwardComp U'.ι π).hom.app (TauCeti.tensorPow ω 1).obj)
        V (show Γ(ℳ₁, V) from t)
      rw [Scheme.Modules.pushforwardComp_hom_app_app] at h
      exact h
    change (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.presheaf.map jW.op
      (Φ₁.app ⊤ pb_t') = _
    rw [hnat1, hpb_t', ht']
    change e_add.hom.app W ((counit₁ ⊗ₘ φ₀.hom).app W
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback jπ) ℳ₁ (TauCeti.tensorPow L₀.obj n)).app W
        (jπ.pullbackSections _ V _))) = _
    rw [hδ_app, tensorHom_app_tmulRight_aux, hcounit_t, ← hres_s₀]
  have hs₁_nv : x ∈ (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.nonvanishingLocus s₁ := by
    have hx_res : x ∈ (TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.nonvanishingLocus
        ((TauCeti.tensorPow ω (d_wt * (n₀ * n) + 1)).obj.presheaf.map jW.op s₁) := by
      rw [hres_s₁, Scheme.Modules.nonvanishingLocus_hom_app e_add,
        Scheme.Modules.nonvanishingLocus_tmulRight]
      refine ⟨htW_nv, ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact ⟨hyV, hs₀_nv⟩
    rw [Scheme.Modules.nonvanishingLocus_map] at hx_res
    exact hx_res.2
  exact ⟨d_wt * (n₀ * n), ⟨s₀, hs₀_nv⟩, ⟨s₁, hs₁_nv⟩⟩

end AbstractConsecSections

section QuotientModelAmple

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `Q.ℒ_even` is ample on `quotient L.σY'` for every `Q : S7QuotientProjModel L`. -/
theorem isAmple_s7QuotientProjModel_ℒ_even {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel L) :
    (LineBundleClass.mk Q.ℒ_even).IsAmple := by
  let j := projSymImmersionExplicit L.E.O' Q.T_Ver Q.j_Ver
  let tw : InvertibleSheaf _ :=
    ⟨Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule L.E.O' (Q.T_Ver →₀ L.E.O')) (1 : ℕ),
      inferInstance⟩
  have hamp_proj : (LineBundleClass.mk tw).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf L.E.O' (Q.T_Ver →₀ L.E.O') one_pos
  have hamp_pb : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj tw)).IsAmple :=
    isAmple_pullback_of_isFinite j tw hamp_proj
  have heq : LineBundleClass.mk Q.ℒ_even ^ Q.d =
      LineBundleClass.mk ((InvertibleSheaf.pullback j).obj tw) := by
    rw [← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr Q.hℒ_even_iso
  exact LineBundleClass.IsAmple.of_pow Q.hd (heq.symm ▸ hamp_pb)

end QuotientModelAmple

end Lib.HilbertModularForms.Silliman.ConstTerm.ConsecWeightSections
