module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedGermEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.RingFiberLoc
import Mathlib.Tactic.HaveI

/-!
# Formal Cusp-Stalk Trivialization

`cuspStalkTrivEquiv` and `cuspStalkTrivEquiv_germ`:
`AdicCompletion 𝔪_z (ℳ_Y'.presheaf.stalk z) ≃ₗ[T] T` agreeing with `pullCuspFormalSeries`
on `AdicCompletion.of _ _ (ℳ_Y'.presheaf.germ W z hzW s)` for every open `W ∋ z`.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField TensorProduct Classical
namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
@[expose] def cuspStalkV_z {L : S7LevelCoverInput p F 𝔫} (z : L.Y') : L.Y'.Opens := (exists_isAffineOpen_mem L.Y' z).choose
lemma cuspStalkV_z_mem {L : S7LevelCoverInput p F 𝔫} (z : L.Y') : z ∈ cuspStalkV_z z := (exists_isAffineOpen_mem L.Y' z).choose_spec.1
lemma cuspStalkV_z_affine {L : S7LevelCoverInput p F 𝔫} (z : L.Y') : IsAffineOpen (cuspStalkV_z z) := (exists_isAffineOpen_mem L.Y' z).choose_spec.2

private lemma cuspTrivPreimage_le {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) {T : Type} [CommRing T] (I_aug : Ideal T)
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z) :
    (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ W) := fun u _ ↦ by
  have hc := congrArg (fun φ : (formalPuncturedCusp T I_aug).toScheme ⟶ L.Y' ↦ φ u) hι_z
  change H.U'.ι (ι_z u) = _ at hc; change H.U'.ι (ι_z u) ∈ W; rw [hc]
  exact range_adicCompletion_fromSpecStalk_subset z W hzW T e (formalPuncturedCusp T I_aug).ι ⟨u, rfl⟩

private lemma pullCuspSection_res {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    [IsLocalRing T] (I_aug : Ideal T)
    {z : L.Y'} {W₁ W₂ : L.Y'.Opens} (hz₁ : z ∈ W₁) (hz₂ : z ∈ W₂) (hle : W₂ ≤ W₁)
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W₁)) :
    pullCuspSection H hz₁ e ι_z hι_z triv_z k s = pullCuspSection H hz₂ e ι_z hι_z triv_z k
      (((TauCeti.tensorPow H.ω k).obj).presheaf.map (homOfLE (Set.preimage_mono hle)).op s) := by
  have hpre₁ := cuspTrivPreimage_le H I_aug hz₁ e ι_z hι_z
  have hpre₂ := cuspTrivPreimage_le H I_aug hz₂ e ι_z hι_z
  rw [pullCuspSection_eq_pullbackSectionsLE H hz₁ e ι_z hι_z triv_z k hpre₁ s,
    pullCuspSection_eq_pullbackSectionsLE H hz₂ e ι_z hι_z triv_z k hpre₂]
  exact congrArg _ (Scheme.Hom.pullbackSectionsLE_map ι_z (TauCeti.tensorPow H.ω k).obj
    (H.U'.ι ⁻¹ᵁ W₁) ⊤ hpre₁ (homOfLE (Set.preimage_mono hle)) hpre₂ s).symm

def cuspStalkE1_abs
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {T : Type} [CommRing T] (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z) (k : ℕ) :=
  @affineCompletedStalkEquiv_aux L.Y' (isLocallyNoetherian_Y' Q) H.hNormalY'
    (cuspStalkV_z z) (cuspStalkV_z_affine z) H.U' H.hU'_dense H.hU'_codim
    (TauCeti.tensorPow H.ω k) z (cuspStalkV_z_mem z) _ T _
    (stalkToTAlgebra L.Y' z T e)
    (@openToTAlgebra L.Y' (cuspStalkV_z z) z (cuspStalkV_z_mem z) T _ (stalkToTAlgebra L.Y' z T e))
    rfl I_aug hcodim_T e (fun _ ↦ rfl) (stalkToSpecMap L.Y' z T e) rfl
    (openToSpecMap (cuspStalkV_z z) (cuspStalkV_z_affine z) z (cuspStalkV_z_mem z) T e) rfl
    ι_z hι_z

private lemma cuspStalkE1_abs_germ
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {T : Type} [CommRing T] (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z) (k : ℕ)
    (s_V : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ cuspStalkV_z z))
    (hUV_top : (⊤ : ((stalkToSpecMap L.Y' z T e) ⁻¹ᵁ H.U').toScheme.Opens) ≤
      ((stalkToSpecMap L.Y' z T e).resLE H.U' _ le_rfl) ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ cuspStalkV_z z))
    (hpreV : (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤
      ι_z ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ cuspStalkV_z z)) :
    cuspStalkE1_abs H I_aug hcodim_T e ι_z hι_z k
      (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ
          (cuspStalkV_z z) z (cuspStalkV_z_mem z) s_V)) =
      ι_z.pullbackSectionsLE (TauCeti.tensorPow H.ω k).obj (H.U'.ι ⁻¹ᵁ cuspStalkV_z z) ⊤ hpreV s_V := by
  have h := @affineCompletedStalkEquiv_germ_aux L.Y' (isLocallyNoetherian_Y' Q) H.hNormalY'
    (cuspStalkV_z z) (cuspStalkV_z_affine z) H.U' H.hU'_dense H.hU'_codim
    (TauCeti.tensorPow H.ω k) z (cuspStalkV_z_mem z) _ T _
    (stalkToTAlgebra L.Y' z T e)
    (@openToTAlgebra L.Y' (cuspStalkV_z z) z (cuspStalkV_z_mem z) T _ (stalkToTAlgebra L.Y' z T e))
    rfl I_aug hcodim_T e (fun _ ↦ rfl) (stalkToSpecMap L.Y' z T e) rfl
    (openToSpecMap (cuspStalkV_z z) (cuspStalkV_z_affine z) z (cuspStalkV_z_mem z) T e) rfl
    ι_z hι_z s_V hUV_top hpreV
  rw [← h]
  have hfn : cuspStalkE1_abs H I_aug hcodim_T e ι_z hι_z k =
      @affineCompletedStalkEquiv_aux L.Y' (isLocallyNoetherian_Y' Q) H.hNormalY'
        (cuspStalkV_z z) (cuspStalkV_z_affine z) H.U' H.hU'_dense H.hU'_codim
        (TauCeti.tensorPow H.ω k) z (cuspStalkV_z_mem z) _ T _
        (stalkToTAlgebra L.Y' z T e)
        (@openToTAlgebra L.Y' (cuspStalkV_z z) z (cuspStalkV_z_mem z) T _ (stalkToTAlgebra L.Y' z T e))
        rfl I_aug hcodim_T e (fun _ ↦ rfl) (stalkToSpecMap L.Y' z T e) rfl
        (openToSpecMap (cuspStalkV_z z) (cuspStalkV_z_affine z) z (cuspStalkV_z_mem z) T e) rfl
        ι_z hι_z := rfl
  rw [hfn]

section AbstractTriv

variable {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
  {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
  (I_aug : Ideal T)

def cuspStalkETriv_abs (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) :
    let U_form := formalPuncturedCusp T I_aug
    letI : U_form.toScheme.Over (Spec (.of T)) := ⟨U_form.ι⟩
    Γ(((InvertibleSheaf.pullback ι_z).obj (TauCeti.tensorPow H.ω k)).obj, ⊤) ≃ₗ[T]
      Γ((𝟙_ U_form.toScheme.Modules : U_form.toScheme.Modules), ⊤) :=
  let U_form := formalPuncturedCusp T I_aug
  let _ : U_form.toScheme.Over (Spec (.of T)) := ⟨U_form.ι⟩
  let φ_triv := pullbackPowUnitIso ι_z triv_z k
  { toFun := fun x ↦ (φ_triv.hom.app ⊤) x
    invFun := fun x ↦ (φ_triv.inv.app ⊤) x
    left_inv := fun x ↦ by
      change (φ_triv.hom.app ⊤ ≫ φ_triv.inv.app ⊤) x = x
      rw [← Scheme.Modules.Hom.comp_app, φ_triv.hom_inv_id]; rfl
    right_inv := fun x ↦ by
      change (φ_triv.inv.app ⊤ ≫ φ_triv.hom.app ⊤) x = x
      rw [← Scheme.Modules.Hom.comp_app, φ_triv.inv_hom_id]; rfl
    map_add' := fun x y ↦ map_add (φ_triv.hom.app ⊤).hom x y
    map_smul' := fun _ _ ↦ by erw [φ_triv.hom.app_smul]; rfl }

def cuspStalkETop_abs (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x) :
    let U_form := formalPuncturedCusp T I_aug
    letI : U_form.toScheme.Over (Spec (.of T)) := ⟨U_form.ι⟩
    Γ((𝟙_ U_form.toScheme.Modules : U_form.toScheme.Modules), ⊤) ≃ₗ[T] T :=
  let U_form := formalPuncturedCusp T I_aug
  let _ : U_form.toScheme.Over (Spec (.of T)) := ⟨U_form.ι⟩
  let e_hart : Γ(U_form.toScheme, ⊤) ≃+* T :=
    (puncturedCuspToSpecSections T I_aug).trans
      (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T)
  { toFun := fun s ↦ e_hart s
    invFun := fun t ↦ e_hart.symm t
    left_inv := e_hart.left_inv
    right_inv := e_hart.right_inv
    map_add' := e_hart.map_add
    map_smul' := fun t s ↦ by
      let s0 : Γ(U_form.toScheme, ⊤) := s
      change e_hart (baseRingToGlobalSections T U_form.toScheme t * s0) = t * e_hart s0
      rw [map_mul, baseRingToGlobalSections_apply]; congr 1
      exact hartogs_comp_puncturedCuspGlobalRingHom T I_aug hcodim_T t }

def cuspStalkTriv_abs
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) :
    let ℳ_Y' := (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj
    letI : Module T (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (ℳ_Y'.presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (ℳ_Y'.presheaf.stalk z) ≃ₗ[T] T :=
  let _ : (formalPuncturedCusp T I_aug).toScheme.Over (Spec (.of T)) :=
    ⟨(formalPuncturedCusp T I_aug).ι⟩
  (cuspStalkE1_abs H I_aug hcodim_T e ι_z hι_z k).trans
    ((cuspStalkETriv_abs H I_aug ι_z triv_z k).trans (cuspStalkETop_abs I_aug hcodim_T))

lemma cuspStalkTriv_abs_smul_adic
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z))
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.stalk z)) :
    e r * cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k x = cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k (r • x) := by
  let _ : Module T (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.stalk z)) :=
    Module.compHom _ e.symm.toRingHom
  have h1 := (cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k).map_smul (e r) x
  have hx : (e r • x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.stalk z)) =
      r • x :=
    congrArg (· • x) (e.symm_apply_apply r)
  rw [hx, smul_eq_mul] at h1
  exact h1.symm

private lemma cuspStalkTriv_abs_germ_V (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)] (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme) (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (s_V : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ cuspStalkV_z z)) :
    cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ (cuspStalkV_z z) z (cuspStalkV_z_mem z) s_V)) =
      ((puncturedCuspToSpecSections T I_aug).trans (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T))
        (pullCuspSection H (cuspStalkV_z_mem z) e ι_z hι_z triv_z k s_V) := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' Q; let V_z := cuspStalkV_z z
  have hzV_z := cuspStalkV_z_mem z; have hV_z := cuspStalkV_z_affine z; let f_z := stalkToSpecMap L.Y' z T e
  let f_V := openToSpecMap V_z hV_z z hzV_z T e
  let e_hart := (puncturedCuspToSpecSections T I_aug).trans (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T)
  have hpreV := cuspTrivPreimage_le H I_aug hzV_z e ι_z hι_z
  have hUV_top : (⊤ : (f_z ⁻¹ᵁ H.U').toScheme.Opens) ≤ (f_z.resLE H.U' (f_z ⁻¹ᵁ H.U') le_rfl) ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ V_z) := fun w _ ↦ by
    change H.U'.ι ((f_z.resLE H.U' (f_z ⁻¹ᵁ H.U') le_rfl) w) ∈ V_z
    have hf_V : f_V ≫ V_z.ι = f_z := by
      dsimp only [f_V, f_z, openToSpecMap, stalkToSpecMap]
      rw [Category.assoc, hV_z.isoSpec_inv_ι, ← hV_z.fromSpecStalk_eq_fromSpecStalk hzV_z,
        IsAffineOpen.fromSpecStalk, ← Category.assoc, ← Spec.map_comp]; rfl
    have hcomp := congrArg (fun φ : (f_z ⁻¹ᵁ H.U').toScheme ⟶ L.Y' ↦ φ w) (f_z.resLE_comp_ι (U := H.U') (V := f_z ⁻¹ᵁ H.U') le_rfl)
    have hpt := congrArg (fun φ : Spec (.of T) ⟶ L.Y' ↦ φ ((f_z ⁻¹ᵁ H.U').ι w)) hf_V
    change H.U'.ι ((f_z.resLE H.U' (f_z ⁻¹ᵁ H.U') le_rfl) w) = f_z ((f_z ⁻¹ᵁ H.U').ι w) at hcomp
    change V_z.ι (f_V ((f_z ⁻¹ᵁ H.U').ι w)) = f_z ((f_z ⁻¹ᵁ H.U').ι w) at hpt
    rw [hcomp, ← hpt]; exact (f_V ((f_z ⁻¹ᵁ H.U').ι w)).2
  have htriv : cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k =
      (cuspStalkE1_abs H I_aug hcodim_T e ι_z hι_z k).trans
        ((cuspStalkETriv_abs H I_aug ι_z triv_z k).trans (cuspStalkETop_abs I_aug hcodim_T)) := rfl
  rw [htriv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, cuspStalkE1_abs_germ H I_aug hcodim_T e ι_z hι_z k s_V hUV_top hpreV]
  exact congrArg e_hart (pullCuspSection_eq_pullbackSectionsLE H hzV_z e ι_z hι_z triv_z k hpreV s_V).symm

private lemma cuspStalkTriv_abs_germ [IsLocalRing T]
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x) {z : L.Y'} [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (W : L.Y'.Opens) (hzW : z ∈ W) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ W z hzW s)) =
      ((puncturedCuspToSpecSections T I_aug).trans (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T))
        (pullCuspSection H hzW e ι_z hι_z triv_z k s) := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' Q; have : IsNormalScheme L.Y' := H.hNormalY'
  let ℳ_Y' := (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj
  have hqc := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω k)
  have : ℳ_Y'.IsQuasicoherent := hqc.1; have : ℳ_Y'.IsFiniteType := hqc.2
  let V_z := cuspStalkV_z z; have hzV_z := cuspStalkV_z_mem z; have hV_z := cuspStalkV_z_affine z
  obtain ⟨f, hfW, hzf⟩ := hV_z.exists_basicOpen_le (V := W) ⟨z, hzW⟩ hzV_z
  let D_f : L.Y'.Opens := L.Y'.basicOpen f; have hDV : D_f ≤ V_z := L.Y'.basicOpen_le f
  let s_D : Γ(ℳ_Y', D_f) := ℳ_Y'.presheaf.map (homOfLE hfW).op s
  have := ℳ_Y'.isLocalizedModule_basicOpenRestrict hV_z f
  obtain ⟨⟨s_V, ⟨_, n, rfl⟩⟩, hs_eq⟩ := IsLocalizedModule.surj (Submonoid.powers f) (ℳ_Y'.basicOpenRestrict f) s_D
  change f ^ n • s_D = ℳ_Y'.basicOpenRestrict f s_V at hs_eq
  have hgerm_eq : (L.Y'.presheaf.germ V_z z hzV_z f ^ n) • ℳ_Y'.presheaf.germ W z hzW s = ℳ_Y'.presheaf.germ V_z z hzV_z s_V := by
    have h1 := congrArg (ℳ_Y'.presheaf.germ D_f z hzf) hs_eq
    have hsm : ℳ_Y'.presheaf.germ D_f z hzf (f ^ n • s_D) = (L.Y'.presheaf.germ V_z z hzV_z f ^ n) • ℳ_Y'.presheaf.germ W z hzW s := by
      have hf_smul : f ^ n • s_D = L.Y'.presheaf.map (homOfLE hDV).op (f ^ n) • s_D := rfl
      rw [hf_smul, ℳ_Y'.germ_smul, L.Y'.presheaf.germ_res_apply (homOfLE hDV) z hzf (f ^ n),
        map_pow, ℳ_Y'.presheaf.germ_res_apply (homOfLE hfW) z hzf s]
    have h2 : ℳ_Y'.presheaf.germ D_f z hzf (ℳ_Y'.basicOpenRestrict f s_V) = ℳ_Y'.presheaf.germ V_z z hzV_z s_V := by
      rw [Scheme.Modules.basicOpenRestrict_apply]; exact ℳ_Y'.presheaf.germ_res_apply (homOfLE hDV) z hzf s_V
    exact hsm.symm.trans (h1.trans h2)
  let t_f := e (algebraMap (L.Y'.presheaf.stalk z) _ (L.Y'.presheaf.germ V_z z hzV_z f))
  have ht_ne : t_f ^ n ≠ 0 := by
    have hnot : f ∉ (hV_z.primeIdealOf ⟨z, hzV_z⟩).asIdeal := (hV_z.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hzV_z⟩ f).mp hzf
    let : Algebra Γ(L.Y', V_z) (L.Y'.presheaf.stalk z) := L.Y'.presheaf.algebra_section_stalk ⟨z, hzV_z⟩
    have : IsLocalization.AtPrime (L.Y'.presheaf.stalk z) (hV_z.primeIdealOf ⟨z, hzV_z⟩).asIdeal := hV_z.isLocalization_stalk ⟨z, hzV_z⟩
    exact (((IsLocalization.AtPrime.isUnit_to_map_iff _ _ f).mpr hnot).map (algebraMap _ _) |>.map e.toRingHom).pow n |>.ne_zero
  let s_V_om : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ V_z) := s_V
  have hLHS : t_f ^ n * cuspStalkTriv_abs H I_aug hcodim_T e ι_z hι_z triv_z k
        (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
          (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ W z hzW s)) =
      ((puncturedCuspToSpecSections T I_aug).trans (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T))
        (pullCuspSection H hzV_z e ι_z hι_z triv_z k s_V_om) := by
    let r_f : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) :=
      algebraMap (L.Y'.presheaf.stalk z) _ (L.Y'.presheaf.germ V_z z hzV_z f ^ n)
    have ht_eq : t_f ^ n = e r_f := by
      dsimp only [t_f, r_f]; rw [← map_pow, ← map_pow]
    have hsm_hat : r_f • AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
          (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ
            W z hzW s) =
        AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
          (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ
            (cuspStalkV_z z) z (cuspStalkV_z_mem z) s_V_om) := by
      dsimp only [ℳ_Y', r_f] at hgerm_eq ⊢
      rw [← hgerm_eq, LinearMap.map_smul, ← IsScalarTower.algebraMap_smul (AdicCompletion
        (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.germ V_z z hzV_z f ^ n)]
    rw [ht_eq, cuspStalkTriv_abs_smul_adic H I_aug hcodim_T e ι_z hι_z triv_z k r_f _, hsm_hat]
    exact cuspStalkTriv_abs_germ_V H I_aug hcodim_T e ι_z hι_z triv_z k s_V_om
  let s_D_om : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ D_f) := s_D
  have hRHS : t_f ^ n * ((puncturedCuspToSpecSections T I_aug).trans
          (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T))
          (pullCuspSection H hzW e ι_z hι_z triv_z k s) =
      ((puncturedCuspToSpecSections T I_aug).trans
          (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T))
        (pullCuspSection H hzV_z e ι_z hι_z triv_z k s_V_om) := by
    let e_hart := (puncturedCuspToSpecSections T I_aug).trans
      (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim_T)
    change t_f ^ n * e_hart _ = e_hart _
    have h1 : pullCuspSection H hzW e ι_z hι_z triv_z k s = pullCuspSection H hzf e ι_z hι_z triv_z k s_D_om :=
      pullCuspSection_res H I_aug hzW hzf hfW e ι_z hι_z triv_z k s
    have h2 : pullCuspSection H hzV_z e ι_z hι_z triv_z k s_V_om = pullCuspSection H hzf e ι_z hι_z triv_z k
        (ℳ_Y'.basicOpenRestrict f s_V : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ D_f)) := by
      rw [pullCuspSection_res H I_aug hzV_z hzf hDV e ι_z hι_z triv_z k s_V_om]
      congr 1; exact (Scheme.Modules.basicOpenRestrict_apply ℳ_Y' f s_V).symm
    have h3 : pullCuspSection H hzf e ι_z hι_z triv_z k
          ((f ^ n • s_D : Γ(ℳ_Y', D_f)) : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ D_f)) =
        puncturedCuspGlobalRingHom T I_aug (t_f ^ n) * pullCuspSection H hzf e ι_z hι_z triv_z k s_D_om := by
      have hsm_U : ((f ^ n • s_D : Γ(ℳ_Y', D_f)) : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ D_f)) =
          (H.U'.ι.app D_f (L.Y'.presheaf.map (homOfLE hDV).op (f ^ n))) • s_D_om := rfl
      rw [hsm_U, pullCuspSection_smul]; congr 2; rw [L.Y'.presheaf.germ_res_apply (homOfLE hDV) z hzf (f ^ n), map_pow, map_pow, map_pow]
    rw [h2, ← congrArg (fun x : Γ(ℳ_Y', D_f) ↦ pullCuspSection H hzf e ι_z hι_z triv_z k x) hs_eq,
      h3, map_mul, hartogs_comp_puncturedCuspGlobalRingHom T I_aug hcodim_T, ← h1]
  exact mul_left_cancel₀ ht_ne (hLHS.trans hRHS.symm)

end AbstractTriv

/-- `T`-linear equivalence `AdicCompletion 𝔪_z (ℳ_Y'.presheaf.stalk z) ≃ₗ[T] T`
matching `pullCuspFormalSeries` on germs from ANY open `W ∋ z` (`cuspStalkTrivEquiv_germ`). -/
def cuspStalkTrivEquiv
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (_hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) (FormalRingQ0Lat.augIdeal A)).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) :
    let T := FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A
    let ℳ_Y' := (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj
    letI : Module T (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (ℳ_Y'.presheaf.stalk z)) := Module.compHom _ e.symm.toRingHom
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (ℳ_Y'.presheaf.stalk z) ≃ₗ[T] T :=
    let _ : IsDomain (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) := isDomain_formalRingQ0Lat
    let _ : IsNoetherianRing (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne A
    let _ := hIC; cuspStalkTriv_abs H (FormalRingQ0Lat.augIdeal A) (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) e ι_z hι_z triv_z k

theorem cuspStalkTrivEquiv_germ
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (_hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) (FormalRingQ0Lat.augIdeal A)).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (W : L.Y'.Opens) (hzW : z ∈ W) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC _hzU e ι_z hι_z triv_z k
      (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z)) _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ W z hzW s)) =
      pullCuspFormalSeries H hg hU_fin hL_ne A hIC hzW e ι_z hι_z triv_z k s := by
  let _ := hU_fin; have _ : IsDomain (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) := isDomain_formalRingQ0Lat
  have _ : IsNoetherianRing (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne A
  have _ := hIC; have _ : IsLocalRing (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) := isLocalRing_formalRingQ0Lat
  have hfn : cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC _hzU e ι_z hι_z triv_z k =
      cuspStalkTriv_abs H (FormalRingQ0Lat.augIdeal A) (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) e ι_z hι_z triv_z k := rfl
  have h := cuspStalkTriv_abs_germ H (FormalRingQ0Lat.augIdeal A) (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) e ι_z hι_z triv_z k W hzW s
  have hrhs : ((puncturedCuspToSpecSections (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A) (FormalRingQ0Lat.augIdeal A)).trans
      (formalPuncturedCusp_sectionsEquiv_of_isNormal _ _ (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne))) =
      (puncturedCuspToSpecSections _ _).trans (formalPuncturedCusp_sectionsEquiv hg hL_ne A) := by congr 1
  rw [hfn, h]; exact congrArg (fun φ ↦ φ (pullCuspSection H hzW e ι_z hι_z triv_z k s)) hrhs

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
