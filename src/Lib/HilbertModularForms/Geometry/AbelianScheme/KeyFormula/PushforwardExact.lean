module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactPi
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Exactness of Pushforward, Vanishing Propagation, and Left Kernel Local Freeness

For a quasi-compact quasi-separated morphism `f : X ⟶ Y`:
1. `shortExact_pushforward_of_isZero_higherDirectImage_one`: a short exact sequence of
   quasicoherent sheaves `0 → M₁ → M₂ → M₃ → 0` with `R¹ f_* M₁ = 0` stays short exact under `f_*`.
2. `isZero_higherDirectImage_X₃_of_shortExact` & `isZero_higherDirectImage_X₁_of_shortExact`:
   higher direct image vanishing propagation along short exact sequences of quasicoherent sheaves.
3. `isFiniteLocallyFree_of_shortExact_left`: if `0 → K → E → Q → 0` is short exact with `K`
   quasicoherent and `E, Q` finite locally free, then `K` is finite locally free with
   `rank K x + rank Q x = rank E x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Exactness and Vanishing Propagation for Higher Direct Images -/

/-- Restricting a short exact sequence along an open immersion preserves short exactness. -/
lemma shortExact_map_restrictFunctor {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (S.map (Scheme.Modules.restrictFunctor j)).ShortExact := by
  have : (Scheme.Modules.restrictFunctor j).IsLeftAdjoint :=
    (Scheme.Modules.restrictAdjunction j).isLeftAdjoint
  exact hS.map_of_exact (Scheme.Modules.restrictFunctor j)

lemma subsingleton_cohomology_restrict_of_isZero_higherDirectImage
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    (h0 : IsZero ((f.higherDirectImage q).obj M)) {U : Y.Opens} (hU : IsAffineOpen U) :
    Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) q) := by
  have hsubΓ : Subsingleton Γ((f.higherDirectImage q).obj M, U) := by
    refine ⟨fun a b ↦ ?_⟩
    have hid : Scheme.Modules.Hom.app (𝟙 ((f.higherDirectImage q).obj M)) U = 0 := by
      rw [h0.eq_of_src (𝟙 _) 0]; rfl
    have ha : a = 0 := by simpa using ConcreteCategory.congr_hom hid a
    have hb : b = 0 := by simpa using ConcreteCategory.congr_hom hid b
    rw [ha, hb]
  have hsubOn : Subsingleton (cohomologyOn M q (f ⁻¹ᵁ U)) :=
    (f.higherDirectImageSectionsAddEquiv M q hU).injective.subsingleton
  have heq : (f ⁻¹ᵁ U).ι.opensRange = f ⁻¹ᵁ U := Scheme.Opens.opensRange_ι _
  let e : cohomologyOn M q (f ⁻¹ᵁ U) ≅ AddCommGrpCat.of (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) q) :=
    eqToIso (congrArg (cohomologyOn M q) heq.symm) ≪≫
      Scheme.Modules.cohomologyOnOpensRangeIso (f ⁻¹ᵁ U).ι M q
  exact e.symm.addCommGroupIsoToAddEquiv.injective.subsingleton

lemma isZero_higherDirectImage_of_forall_subsingleton_cohomology_restrict
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    (h : ∀ (U : Y.Opens), IsAffineOpen U → Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) q)) :
    IsZero ((f.higherDirectImage q).obj M) := by
  let F := (f.higherDirectImage q).obj M
  have : F.IsQuasicoherent := inferInstance
  rw [Scheme.Modules.isZero_iff_of_iSup_eq_top (fun U : Y.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top Y)]
  rintro ⟨U, hU⟩
  have : IsAffine U.toScheme := hU
  have : (F.restrict U.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm inferInstance
  have hsubR := h U hU
  have heq : (f ⁻¹ᵁ U).ι.opensRange = f ⁻¹ᵁ U := Scheme.Opens.opensRange_ι _
  let e : cohomologyOn M q (f ⁻¹ᵁ U) ≅ AddCommGrpCat.of (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) q) :=
    eqToIso (congrArg (cohomologyOn M q) heq.symm) ≪≫
      Scheme.Modules.cohomologyOnOpensRangeIso (f ⁻¹ᵁ U).ι M q
  have hsubOn : Subsingleton (cohomologyOn M q (f ⁻¹ᵁ U)) :=
    e.addCommGroupIsoToAddEquiv.injective.subsingleton
  have hsubΓ : Subsingleton Γ(F, U) :=
    (f.higherDirectImageSectionsAddEquiv M q hU).symm.injective.subsingleton
  have himg : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    ext x; constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  let eTop : Γ(F.restrict U.ι, ⊤) ≅ Γ(F, U) :=
    F.restrictAppIso U.ι ⊤ ≪≫ eqToIso (congrArg (fun V ↦ Γ(F, V)) himg)
  have : Subsingleton Γ(F.restrict U.ι, ⊤) :=
    eTop.addCommGroupIsoToAddEquiv.injective.subsingleton
  exact (F.restrict U.ι).isZero_of_subsingleton_sections_top

/-- **Exactness of pushforward when `R¹ f_* M₁ = 0`:** for a qcqs morphism `f` and a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` of quasicoherent sheaves with `R¹ f_* M₁ = 0`, the pushed-forward
sequence `0 → f_* M₁ → f_* M₂ → f_* M₃ → 0` is short exact. -/
theorem shortExact_pushforward_of_isZero_higherDirectImage_one
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h1 : IsZero ((f.higherDirectImage 1).obj S.X₁)) :
    (S.map (Scheme.Modules.pushforward f)).ShortExact := by
  have : (Scheme.Modules.pushforward f).Additive :=
    (Scheme.Modules.pushforward f).additive_of_preserves_binary_products
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (Scheme.Modules.pushforward f)).mp inferInstance S hS
  have hepi : Epi ((Scheme.Modules.pushforward f).map S.g) := by
    apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    intro U hU
    rw [Scheme.Modules.pushforward_map_app]
    let j := (f ⁻¹ᵁ U).ι
    have hSj : (S.map (Scheme.Modules.restrictFunctor j)).ShortExact :=
      shortExact_map_restrictFunctor j hS
    have hsub1 : Subsingleton (Cohomology (S.X₁.restrict j) 1) :=
      subsingleton_cohomology_restrict_of_isZero_higherDirectImage f S.X₁ 1 h1 hU
    have hsurjTop : Function.Surjective (((Scheme.Modules.restrictFunctor j).map S.g).app ⊤) :=
      sections_surjective hSj hsub1
    have himg : j ''ᵁ (⊤ : (f ⁻¹ᵁ U).toScheme.Opens) = f ⁻¹ᵁ U := by
      ext x; constructor
      · rintro ⟨y, -, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
    have hcomm := Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom j S.g ⊤
    intro y
    change ∃ z : Γ(S.X₂, f ⁻¹ᵁ U), S.g.app (f ⁻¹ᵁ U) z = y
    let e2 : Γ(S.X₂.restrict j, ⊤) ≅ Γ(S.X₂, f ⁻¹ᵁ U) :=
      S.X₂.restrictAppIso j ⊤ ≪≫ eqToIso (congrArg (fun V ↦ Γ(S.X₂, V)) himg)
    let e3 : Γ(S.X₃.restrict j, ⊤) ≅ Γ(S.X₃, f ⁻¹ᵁ U) :=
      S.X₃.restrictAppIso j ⊤ ≪≫ eqToIso (congrArg (fun V ↦ Γ(S.X₃, V)) himg)
    obtain ⟨x, hx⟩ := hsurjTop (e3.inv y)
    refine ⟨e2.hom x, ?_⟩
    have hsq : ((Scheme.Modules.restrictFunctor j).map S.g).app ⊤ ≫ e3.hom =
        e2.hom ≫ S.g.app (f ⁻¹ᵁ U) := by
      have hnat_eq : ∀ {V₁ V₂ : X.Opens} (h : V₁ = V₂),
          S.g.app V₁ ≫ (eqToIso (congrArg (fun V ↦ Γ(S.X₃, V)) h)).hom =
            (eqToIso (congrArg (fun V ↦ Γ(S.X₂, V)) h)).hom ≫ S.g.app V₂ := by
        rintro V _ rfl; simp
      dsimp only [e2, e3, Iso.trans_hom]
      rw [← Category.assoc, hcomm, Category.assoc, hnat_eq himg, ← Category.assoc]
    have hstep := ConcreteCategory.congr_hom hsq x
    simp only [ConcreteCategory.comp_apply] at hstep
    exact (hstep.symm.trans (congrArg e3.hom hx)).trans (Iso.inv_hom_id_apply e3 y)
  exact { exact := h.1, mono_f := h.2, epi_g := hepi }

/-- Vanishing propagation to `X₃`: `R^q f_* M₂ = 0` and `R^{q+1} f_* M₁ = 0` imply
`R^q f_* M₃ = 0`. -/
theorem isZero_higherDirectImage_X₃_of_shortExact
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] {q : ℕ}
    (h2 : IsZero ((f.higherDirectImage q).obj S.X₂))
    (h1 : IsZero ((f.higherDirectImage (q + 1)).obj S.X₁)) :
    IsZero ((f.higherDirectImage q).obj S.X₃) := by
  refine isZero_higherDirectImage_of_forall_subsingleton_cohomology_restrict f S.X₃ q fun U hU ↦ ?_
  let j := (f ⁻¹ᵁ U).ι
  have hSj : (S.map (Scheme.Modules.restrictFunctor j)).ShortExact :=
    shortExact_map_restrictFunctor j hS
  exact subsingleton_cohomology_X₃ hSj q (q + 1) rfl
    (subsingleton_cohomology_restrict_of_isZero_higherDirectImage f S.X₂ q h2 hU)
    (subsingleton_cohomology_restrict_of_isZero_higherDirectImage f S.X₁ (q + 1) h1 hU)

/-- Vanishing propagation to `X₁`: `R^q f_* M₃ = 0` and `R^{q+1} f_* M₂ = 0` imply
`R^{q+1} f_* M₁ = 0`. -/
theorem isZero_higherDirectImage_X₁_of_shortExact
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] {q : ℕ}
    (h3 : IsZero ((f.higherDirectImage q).obj S.X₃))
    (h2 : IsZero ((f.higherDirectImage (q + 1)).obj S.X₂)) :
    IsZero ((f.higherDirectImage (q + 1)).obj S.X₁) := by
  refine isZero_higherDirectImage_of_forall_subsingleton_cohomology_restrict f S.X₁ (q + 1)
    fun U hU ↦ ?_
  let j := (f ⁻¹ᵁ U).ι
  have hSj : (S.map (Scheme.Modules.restrictFunctor j)).ShortExact :=
    shortExact_map_restrictFunctor j hS
  exact subsingleton_cohomology_X₁ hSj q (q + 1) rfl
    (subsingleton_cohomology_restrict_of_isZero_higherDirectImage f S.X₃ q h3 hU)
    (subsingleton_cohomology_restrict_of_isZero_higherDirectImage f S.X₂ (q + 1) h2 hU)

/-! ### 2. Local Freeness and Rank Additivity for Kernels of Finite Locally Free Surjections -/

private lemma module_shortExact_split {R : CommRingCat.{0}} {M₁ M₂ M₃ : ModuleCat.{0} R}
    {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) [Module.Projective R M₃] :
    Nonempty (M₂ ≅ M₁ ⊞ M₃) := by
  have : Mono (ShortComplex.mk f g w).f := hS.mono_f
  have : Mono f := hS.mono_f
  have hg_surj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp hS.epi_g
  obtain ⟨s_lin, hs_lin⟩ := Module.projective_lifting_property g.hom LinearMap.id hg_surj
  let s : M₃ ⟶ M₂ := ModuleCat.ofHom s_lin
  have hsg : s ≫ g = 𝟙 M₃ := by
    ext x; exact LinearMap.congr_fun hs_lin x
  have hker : (𝟙 M₂ - g ≫ s) ≫ g = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsg, Category.comp_id, sub_self]
  let r : M₂ ⟶ M₁ := hS.exact.lift (𝟙 M₂ - g ≫ s) hker
  have hrf : r ≫ f = 𝟙 M₂ - g ≫ s := hS.exact.lift_f (𝟙 M₂ - g ≫ s) hker
  have hfr : f ≫ r = 𝟙 M₁ := by
    rw [← cancel_mono f, Category.assoc, hrf, Preadditive.comp_sub, Category.comp_id,
      Category.id_comp, ← Category.assoc, w, zero_comp, sub_zero]
  have hsr : s ≫ r = 0 := by
    rw [← cancel_mono f, Category.assoc, hrf, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hsg, Category.id_comp, sub_self, zero_comp]
  exact ⟨{
    hom := biprod.lift r g
    inv := biprod.desc f s
    hom_inv_id := by rw [biprod.lift_desc, hrf, sub_add_cancel]
    inv_hom_id := by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hfr, hsg, w, hsr] }⟩

/-- If `0 → K → E → Q → 0` is short exact with `K` quasicoherent and `E, Q` finite locally free,
then `K` is finite locally free and `rank K x + rank Q x = rank E x` at every point `x`. -/
theorem isFiniteLocallyFree_of_shortExact_left {Y : Scheme.{0}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
    (E Q : FiniteLocallyFreeSheaf Y) (eE : S.X₂ ≅ E.obj) (eQ : S.X₃ ≅ Q.obj) :
    ∃ (hK : Scheme.Modules.isFiniteLocallyFree Y S.X₁),
      ∀ x : Y, FiniteLocallyFreeSheaf.rank ⟨S.X₁, hK⟩ x + Q.rank x = E.rank x := by
  have : S.X₂.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso eE.symm
      ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj E).property
  have : S.X₃.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso eQ.symm
      ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj Q).property
  have hAff (U : Y.Opens) (hU : IsAffineOpen U) :
      Nonempty (moduleSpecΓFunctor.obj (S.X₂.restrict hU.fromSpec) ≅
        moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec) ⊞
          moduleSpecΓFunctor.obj (S.X₃.restrict hU.fromSpec)) ∧
      (Module.Finite Γ(Y, U) (moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec)) ∧
        Module.Projective Γ(Y, U) (moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec))) := by
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let R := Γ(Y, U)
    let SU := S.map (Scheme.Modules.restrictFunctor hU.fromSpec)
    have hSU : SU.ShortExact := shortExact_map_restrictFunctor hU.fromSpec hS
    have : SU.X₂.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent _).prop_of_iso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app S.X₂).symm inferInstance
    have : SU.X₃.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent _).prop_of_iso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app S.X₃).symm inferInstance
    let EU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
    let QU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj Q
    let eEU : SU.X₂ ≅ EU.obj :=
      (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app S.X₂ ≪≫
        (Scheme.Modules.pullback hU.fromSpec).mapIso eE ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E).symm
    let eQU : SU.X₃ ≅ QU.obj :=
      (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app S.X₃ ≪≫
        (Scheme.Modules.pullback hU.fromSpec).mapIso eQ ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec Q).symm
    have hEU_fp := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ EU
    have hQU_fp := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ QU
    have : Module.Finite R (moduleSpecΓFunctor.obj EU.obj) := hEU_fp.1
    have : Module.Projective R (moduleSpecΓFunctor.obj EU.obj) := hEU_fp.2
    have : Module.Projective R (moduleSpecΓFunctor.obj QU.obj) := hQU_fp.2
    let eM2 := ((moduleSpecΓFunctor (R := R)).mapIso eEU).toLinearEquiv
    let eM3 := ((moduleSpecΓFunctor (R := R)).mapIso eQU).toLinearEquiv
    have : Module.Finite R (moduleSpecΓFunctor.obj SU.X₂) := Module.Finite.equiv eM2.symm
    have : Module.Projective R (moduleSpecΓFunctor.obj SU.X₂) := Module.Projective.of_equiv eM2.symm
    have : Module.Projective R (moduleSpecΓFunctor.obj SU.X₃) := Module.Projective.of_equiv eM3.symm
    have hSΓ : (SU.map (moduleSpecΓFunctor (R := R))).ShortExact :=
      shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hSU
    obtain ⟨eSplit⟩ := module_shortExact_split hSΓ
    refine ⟨⟨eSplit⟩, ?_⟩
    let i1 : moduleSpecΓFunctor.obj SU.X₁ →ₗ[R] moduleSpecΓFunctor.obj SU.X₂ :=
      (biprod.inl ≫ eSplit.inv).hom
    let p1 : moduleSpecΓFunctor.obj SU.X₂ →ₗ[R] moduleSpecΓFunctor.obj SU.X₁ :=
      (eSplit.hom ≫ biprod.fst).hom
    have hp1i1 : p1.comp i1 = LinearMap.id := by
      ext v
      have hcomp : (biprod.inl ≫ eSplit.inv) ≫ (eSplit.hom ≫ biprod.fst) = 𝟙 _ := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
      exact ConcreteCategory.congr_hom hcomp v
    have hsurj : Function.Surjective p1 := fun v ↦ ⟨i1 v, LinearMap.congr_fun hp1i1 v⟩
    exact ⟨Module.Finite.of_surjective p1 hsurj, Module.Projective.of_split i1 p1 hp1i1⟩
  have hK : Scheme.Modules.isFiniteLocallyFree Y S.X₁ := by
    rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen]
    intro U hU
    obtain ⟨-, hfin, hproj⟩ := hAff U hU
    have : Module.Finite Γ(Y, U) (moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec)) := hfin
    have : Module.Projective Γ(Y, U) (moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec)) := hproj
    let eΓ : Γ(S.X₁, U) ≃ₗ[Γ(Y, U)] moduleSpecΓFunctor.obj (S.X₁.restrict hU.fromSpec) :=
      S.X₁.fromSpecSectionsEquiv hU
    exact ⟨Module.Finite.equiv eΓ.symm, Module.Projective.of_equiv eΓ.symm⟩
  refine ⟨hK, fun x ↦ ?_⟩
  let K : FiniteLocallyFreeSheaf Y := ⟨S.X₁, hK⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hrange : Set.range hU.fromSpec = (U : Set Y) := by
    rw [← hU.fromSpec.coe_opensRange, IsAffineOpen.opensRange_fromSpec]
  obtain ⟨p, hp⟩ : ∃ p : Spec Γ(Y, U), hU.fromSpec p = x := by
    have : x ∈ Set.range hU.fromSpec := hrange.symm ▸ hxU
    exact this
  obtain ⟨⟨eSplit⟩, -⟩ := hAff U hU
  let R := Γ(Y, U)
  let KU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj K
  let EU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
  let QU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj Q
  have isoTilde (F : Y.Modules) [F.IsQuasicoherent] (FLF : FiniteLocallyFreeSheaf Y)
      (eF : F ≅ FLF.obj) :
      tilde (moduleSpecΓFunctor.obj (F.restrict hU.fromSpec)) ≅
        ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj FLF).obj :=
    have : (F.restrict hU.fromSpec).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent _).prop_of_iso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F).symm inferInstance
    @asIso _ _ _ _ (F.restrict hU.fromSpec).fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _) ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F ≪≫
      (Scheme.Modules.pullback hU.fromSpec).mapIso eF ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec FLF).symm
  have : PreservesBinaryBiproducts (tilde.functor R) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tilde.functor R)
  let eBip : EU.obj ≅ (KU ⊞ QU).obj :=
    (isoTilde S.X₂ E eE).symm ≪≫ (tilde.functor R).mapIso eSplit ≪≫
      (tilde.functor R).mapBiprod _ _ ≪≫
      biprod.mapIso (isoTilde S.X₁ K (Iso.refl _)) (isoTilde S.X₃ Q eQ) ≪≫
      (flfBiprodObjIso KU QU).symm
  rw [← hp, ← FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec K p,
    ← FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec Q p,
    ← FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec E p,
    ← FiniteLocallyFreeSheaf.rank_biprod_apply KU QU p]
  exact (DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso eBip) p).symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
