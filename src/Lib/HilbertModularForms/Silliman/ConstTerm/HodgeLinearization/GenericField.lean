module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexIdealIsog
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeIsoDescentAdapter
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMConjugateRigidity
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Generic Complex Points, `Aut(ℂ/K)` Base-Change Equivalence, and Faithfulness

1. `exists_functionField_alg_of_genericPoint`: turns a dominant `η : Spec ℂ ⟶ W` into
   `Algebra ↥W.functionField ℂ` factoring `η` through `genericPt W`.
2. `genericComplexPt eSpec`, `semilinearFiberAut`, `genericBaseChangeIso`: canonical isomorphism
   `(C ×_W Spec K(W)) ×_{Spec K} Spec ℂ ≅ (C.baseChange η_W).toScheme` intertwining `autAction`
   with `semilinearFiberAut`, natural in zero sections, and matching `X.fiberMap`.
3. `invertibleHom_ext_of_genericComplexPt`: invertible-sheaf morphisms on integral `W` agree iff
   their pullbacks along `η_W` agree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField Over
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section GenericComplexPoint

variable {W : Scheme.{0}} [IsIntegral W]

/-- Any complex point `η : Spec (.of ℂ) ⟶ W` sending a point to `genericPoint W` is dominant. -/
lemma isDominant_of_apply_eq_genericPoint (η : Spec (.of ℂ) ⟶ W)
    (hη : ∃ x : Spec (.of ℂ), η x = genericPoint W) : IsDominant η := by
  obtain ⟨x, hx⟩ := hη
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset ?_ (genericPoint_spec W))⟩
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨x, hx⟩)

/-- Any dominant complex point `η : Spec (.of ℂ) ⟶ W` induces an `Algebra ↥W.functionField ℂ`
factoring `η` through `genericPt W` via `specFunctionFieldIso W`. -/
theorem exists_functionField_alg_of_genericPoint (η : Spec (.of ℂ) ⟶ W)
    (hη : ∃ x : Spec (.of ℂ), η x = genericPoint W) :
    ∃ alg : @Algebra ↥W.functionField ℂ Field.toCommRing.toCommSemiring _,
      @specAlgMap ↥W.functionField ℂ Field.toCommRing _ alg ≫
        (specFunctionFieldIso W).inv ≫ genericPt W = η := by
  have : IsDominant η := isDominant_of_apply_eq_genericPoint η hη
  obtain ⟨ψ, hψ⟩ := exists_functionField_hom_of_dominant_Spec η
  let : CommRing ↥W.functionField := Field.toCommRing
  let alg : Algebra ↥W.functionField ℂ := RingHom.toAlgebra ψ.hom
  refine ⟨alg, ?_⟩
  have hmap : @specAlgMap ↥W.functionField ℂ Field.toCommRing _ alg ≫
      (specFunctionFieldIso W).inv = Spec.map ψ := by
    let eR : CommRingCat.of ↥W.functionField ≅ W.functionField :=
      { hom := ConcreteCategory.ofHom (C := CommRingCat)
          { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        inv := ConcreteCategory.ofHom (C := CommRingCat)
          { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        hom_inv_id := rfl, inv_hom_id := rfl }
    change Spec.map (CommRingCat.ofHom (algebraMap ↥W.functionField ℂ)) ≫ Spec.map eR.inv =
      Spec.map ψ
    rw [← Spec.map_comp]
    rfl
  rw [← Category.assoc, hmap, hψ]

variable {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))

/-- The generic complex point `Spec (.of ℂ) ⟶ W` determined by `K ↪ ℂ` and `eSpec`. -/
def genericComplexPt : Spec (.of ℂ) ⟶ W :=
  specAlgMap K ℂ ≫ eSpec.inv ≫ genericPt W

lemma genericComplexPt_apply (x : Spec (.of ℂ)) :
    genericComplexPt eSpec x = genericPoint W := by
  change (specAlgMap K ℂ ≫ eSpec.inv ≫ genericPt W) x = genericPoint W
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hpt : eSpec.inv (specAlgMap K ℂ x) = IsLocalRing.closedPoint W.functionField :=
    @Subsingleton.elim (Spec W.functionField) inferInstance _ _
  rw [hpt]; exact Scheme.fromSpecStalk_closedPoint

lemma isDominant_genericComplexPt : IsDominant (genericComplexPt eSpec) :=
  isDominant_of_apply_eq_genericPoint (genericComplexPt eSpec)
    ⟨(IsLocalRing.closedPoint ℂ : Spec (.of ℂ)), genericComplexPt_apply eSpec _⟩

@[reassoc (attr := simp)]
lemma autSpec_comp_genericComplexPt (σ : ℂ ≃ₐ[K] ℂ) :
    New.specMap σ.toRingHom ≫ genericComplexPt eSpec = genericComplexPt eSpec := by
  dsimp only [genericComplexPt]
  change (autSpec (K := K) σ).hom ≫ specAlgMap K ℂ ≫ eSpec.inv ≫ genericPt W = _
  rw [autSpec_hom_specAlgMap_assoc]

/-- Semilinear self-map of `(C.baseChange η).toScheme` over a `σ`-fixed complex point `η`. -/
def semilinearFiberAut {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    (C.baseChange η).toScheme ⟶ (C.baseChange η).toScheme :=
  show pullback C.toOver.hom η ⟶ pullback C.toOver.hom η from
    pullback.lift (pullback.fst C.toOver.hom η)
      (pullback.snd C.toOver.hom η ≫ New.specMap σ.toRingHom)
      (by rw [Category.assoc, hσ, pullback.condition])

@[reassoc (attr := simp)]
lemma semilinearFiberAut_fst {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    semilinearFiberAut C hσ ≫ BoundaryFrame.bcFst C η = BoundaryFrame.bcFst C η :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma semilinearFiberAut_snd {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    semilinearFiberAut C hσ ≫ BoundaryFrame.bcSnd C η =
      BoundaryFrame.bcSnd C η ≫ New.specMap σ.toRingHom :=
  pullback.lift_snd ..

lemma semilinearFiberAut_comp_baseChangeMap {S : Scheme.{0}} {C₁ C₂ : AbelianScheme S}
    (π : C₁ ⟶ C₂) {η : Spec (.of ℂ) ⟶ S} {σ : ℂ ≃+* ℂ}
    (hσ : New.specMap σ.toRingHom ≫ η = η) :
    semilinearFiberAut C₁ hσ ≫ (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η π)).left =
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η π)).left ≫
        semilinearFiberAut C₂ hσ := by
  have hfst : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η π)).left ≫
      BoundaryFrame.bcFst C₂ η = BoundaryFrame.bcFst C₁ η ≫ (AbelianScheme.toOverHom π).left :=
    pullback.lift_fst ..
  have hsnd : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η π)).left ≫
      BoundaryFrame.bcSnd C₂ η = BoundaryFrame.bcSnd C₁ η := pullback.lift_snd ..
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, hfst, Category.assoc, semilinearFiberAut_fst, hfst,
      semilinearFiberAut_fst_assoc]
  · rw [Category.assoc, hsnd, semilinearFiberAut_snd, Category.assoc, semilinearFiberAut_snd,
      ← Category.assoc, hsnd]

/-- Canonical `Spec ℂ`-isomorphism between `(C ×_W Spec K(W)) ×_{Spec K} Spec ℂ` and
`(C.baseChange (genericComplexPt eSpec)).toScheme`. -/
def genericBaseChangeIso (C : AbelianScheme W) :
    pullback (genericFiberOver eSpec C) (specAlgMap K ℂ) ≅
      (C.baseChange (genericComplexPt eSpec)).toScheme :=
  let hom_m : pullback (genericFiberOver eSpec C) (specAlgMap K ℂ) ⟶
      pullback C.toOver.hom (genericComplexPt eSpec) :=
    pullback.lift
      (pullback.fst (genericFiberOver eSpec C) (specAlgMap K ℂ) ≫
        pullback.fst C.toOver.hom (genericPt W))
      (pullback.snd (genericFiberOver eSpec C) (specAlgMap K ℂ)) <| by
        rw [Category.assoc, pullback.condition,
          show pullback.snd C.toOver.hom (genericPt W) ≫ genericPt W =
            (genericFiberOver eSpec C) ≫ eSpec.inv ≫ genericPt W by
            dsimp only [genericFiberOver]; rw [Category.assoc, Iso.hom_inv_id_assoc],
          ← Category.assoc, pullback.condition, Category.assoc]; rfl
  let inv_m : pullback C.toOver.hom (genericComplexPt eSpec) ⟶
      pullback (genericFiberOver eSpec C) (specAlgMap K ℂ) :=
    pullback.lift
      (pullback.lift (pullback.fst C.toOver.hom (genericComplexPt eSpec))
        (pullback.snd C.toOver.hom (genericComplexPt eSpec) ≫ specAlgMap K ℂ ≫ eSpec.inv)
        (by rw [Category.assoc, Category.assoc]; exact pullback.condition))
      (pullback.snd C.toOver.hom (genericComplexPt eSpec)) <| by
        dsimp only [genericFiberOver]
        rw [← Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
  have hhi : hom_m ≫ inv_m = 𝟙 _ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [hom_m, inv_m]
      · rw [← cancel_mono eSpec.hom]
        simp only [hom_m, inv_m, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          pullback.lift_snd, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        exact (pullback.condition (f := genericFiberOver eSpec C) (g := specAlgMap K ℂ)).symm
    · simp [hom_m, inv_m]
  have hih : inv_m ≫ hom_m = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [hom_m, inv_m]
  { hom := hom_m, inv := inv_m, hom_inv_id := hhi, inv_hom_id := hih }

@[reassoc (attr := simp)]
lemma genericBaseChangeIso_hom_fst (C : AbelianScheme W) :
    (genericBaseChangeIso eSpec C).hom ≫ BoundaryFrame.bcFst C (genericComplexPt eSpec) =
      pullback.fst (genericFiberOver eSpec C) (specAlgMap K ℂ) ≫
        pullback.fst C.toOver.hom (genericPt W) := by
  dsimp only [genericBaseChangeIso]; exact pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma genericBaseChangeIso_hom_snd (C : AbelianScheme W) :
    (genericBaseChangeIso eSpec C).hom ≫ BoundaryFrame.bcSnd C (genericComplexPt eSpec) =
      pullback.snd (genericFiberOver eSpec C) (specAlgMap K ℂ) := by
  dsimp only [genericBaseChangeIso]; exact pullback.lift_snd ..

@[reassoc (attr := simp)]
lemma genericBaseChangeIso_inv_snd (C : AbelianScheme W) :
    (genericBaseChangeIso eSpec C).inv ≫
        pullback.snd (genericFiberOver eSpec C) (specAlgMap K ℂ) =
      BoundaryFrame.bcSnd C (genericComplexPt eSpec) := by
  dsimp only [genericBaseChangeIso]; exact pullback.lift_snd ..

/-- `genericBaseChangeIso` intertwines `autAction` with `semilinearFiberAut`. -/
lemma genericBaseChangeIso_autAction (C : AbelianScheme W) (σ : ℂ ≃ₐ[K] ℂ) :
    (autAction (genericFiberOver eSpec C) σ).hom ≫ (genericBaseChangeIso eSpec C).hom =
      (genericBaseChangeIso eSpec C).hom ≫
        semilinearFiberAut C (autSpec_comp_genericComplexPt eSpec σ) := by
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, genericBaseChangeIso_hom_fst, Category.assoc, semilinearFiberAut_fst,
      genericBaseChangeIso_hom_fst, autAction_hom_fst_assoc]
  · rw [Category.assoc, genericBaseChangeIso_hom_snd, Category.assoc, semilinearFiberAut_snd,
      ← Category.assoc, genericBaseChangeIso_hom_snd, autAction_hom_snd]; rfl

/-- `genericBaseChangeIso` sends the base-changed generic zero section to the fiber zero section. -/
lemma genericBaseChangeIso_zero (C : AbelianScheme W) :
    Descent.baseChangeMap (K := K) (L := ℂ)
        (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec C)
        (genericZeroOver eSpec C) (genericZeroOver_comp eSpec C) ≫
        (genericBaseChangeIso eSpec C).hom =
      pullback.snd (𝟙 (Spec (.of K))) (specAlgMap K ℂ) ≫
        (C.baseChange (genericComplexPt eSpec)).zeroSection := by
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, genericBaseChangeIso_hom_fst, Descent.baseChangeMap_fst_assoc,
      Category.assoc (pullback.snd ..), zeroSection_bcFst]
    dsimp only [genericZeroOver, genericZero, genericComplexPt]
    have hpb : pullback.fst (𝟙 (Spec (.of K))) (specAlgMap K ℂ) =
        pullback.snd (𝟙 (Spec (.of K))) (specAlgMap K ℂ) ≫ specAlgMap K ℂ := by
      simpa using pullback.condition (f := 𝟙 (Spec (.of K))) (g := specAlgMap K ℂ)
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc, hpb]
    simp only [Category.assoc]
  · rw [Category.assoc, genericBaseChangeIso_hom_snd, Descent.baseChangeMap_snd,
      Category.assoc (pullback.snd ..), zeroSection_bcSnd, Category.comp_id]

/-- For `C = (rmAbelianScheme X).baseChange u` with `η ≫ u = X.ηU τ`, `abelianBaseChangeCompIso`
intertwines `semilinearFiberAut C hσ` with `(X.fiberMap hσ_τ).left`. -/
lemma semilinearFiberAut_rmConcreteFamily_comp
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (u : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ : HilbertHalfSpace F} (hηu : η ≫ u = X.ηU τ)
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    let A := (rmAbelianScheme X).baseChange u
    let e_iso : A.baseChange η ≅ (rmAbelianScheme X).baseChange (X.ηU τ) :=
      abelianBaseChangeCompIso (rmAbelianScheme X) u η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hηu)
    have hσ_τ : New.specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ := by
      rw [← hηu, ← Category.assoc, hσ]
    semilinearFiberAut A hσ ≫ (AbelianScheme.toOverHom e_iso.hom).left =
      (AbelianScheme.toOverHom e_iso.hom).left ≫ (X.fiberMap hσ_τ).left := by
  intro A e_iso hσ_τ
  have he_fst : (AbelianScheme.toOverHom e_iso.hom).left ≫
      BoundaryFrame.bcFst (rmAbelianScheme X) (X.ηU τ) =
      BoundaryFrame.bcFst A η ≫ BoundaryFrame.bcFst (rmAbelianScheme X) u := by
    have hcomp : ∀ {q : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : η ≫ u = q),
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X) u η ≪≫
            eqToIso (congrArg (rmAbelianScheme X).baseChange hq)).hom).left ≫
          BoundaryFrame.bcFst (rmAbelianScheme X) q =
        BoundaryFrame.bcFst A η ≫ BoundaryFrame.bcFst (rmAbelianScheme X) u := by
      intro q hq; subst hq
      have h1 : (abelianBaseChangeCompIso (rmAbelianScheme X) u η ≪≫
          eqToIso (congrArg (rmAbelianScheme X).baseChange rfl)).hom =
          (abelianBaseChangeCompIso (rmAbelianScheme X) u η).hom := Category.comp_id _
      rw [h1]; dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
      erw [AbelianScheme.toOverHom_isoMk_inv]
      exact overPullbackComp_inv_left_comp_bcFst u η (rmAbelianScheme X)
    exact hcomp hηu
  have he_snd : (AbelianScheme.toOverHom e_iso.hom).left ≫
      BoundaryFrame.bcSnd (rmAbelianScheme X) (X.ηU τ) = BoundaryFrame.bcSnd A η :=
    Over.w (AbelianScheme.toOverHom e_iso.hom)
  let qf : ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme ⟶
      ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme := (X.fiberMap hσ_τ).left
  have hfib_fst : qf ≫ BoundaryFrame.bcFst (rmAbelianScheme X) (X.ηU τ) =
      BoundaryFrame.bcFst (rmAbelianScheme X) (X.ηU τ) :=
    (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).isPullback.lift_fst ..
  have hfib_snd : qf ≫ BoundaryFrame.bcSnd (rmAbelianScheme X) (X.ηU τ) =
      BoundaryFrame.bcSnd (rmAbelianScheme X) (X.ηU τ) ≫ New.specMap σ.toRingHom :=
    (X.fiberMap hσ_τ).w
  refine bc_hom_ext ?_ ?_
  · change (semilinearFiberAut A hσ ≫ (AbelianScheme.toOverHom e_iso.hom).left) ≫ _ =
      ((AbelianScheme.toOverHom e_iso.hom).left ≫ qf) ≫ _
    rw [Category.assoc, he_fst, Category.assoc, hfib_fst, he_fst, semilinearFiberAut_fst_assoc]
  · change (semilinearFiberAut A hσ ≫ (AbelianScheme.toOverHom e_iso.hom).left) ≫ _ =
      ((AbelianScheme.toOverHom e_iso.hom).left ≫ qf) ≫ _
    rw [Category.assoc, he_snd, semilinearFiberAut_snd, Category.assoc, hfib_snd,
      ← Category.assoc, he_snd]

end GenericComplexPoint

section GenericFaithfulness

/-- On `Spec (.of K)` for a field `K ↪ ℂ`, pullback of invertible-sheaf morphisms along
`specAlgMap K ℂ` detects equality whenever one morphism is an isomorphism. -/
theorem invertibleHom_ext_of_specAlgMap {K : Type} [Field K] [Algebra K ℂ]
    {L M : InvertibleSheaf (Spec (.of K))} {a b : L ⟶ M} [IsIso b]
    (h : (InvertibleSheaf.pullback (specAlgMap K ℂ)).map a =
      (InvertibleSheaf.pullback (specAlgMap K ℂ)).map b) : a = b := by
  let f : L ⟶ L := a ≫ inv b
  suffices hf : f = 𝟙 L by calc a = f ≫ b := by simp [f]
    _ = b := by rw [hf, Category.id_comp]
  have hf_pb : (InvertibleSheaf.pullback (specAlgMap K ℂ)).map f = 𝟙 _ := by
    dsimp only [f]
    rw [Functor.map_comp, h, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  obtain ⟨r, hr⟩ := (Scheme.Modules.globalSectionsAction_bijective L.obj).2 { asHom := f.hom }
  have hr' : L.obj.globalSectionsSmul r = f.hom := by
    simpa [Scheme.Modules.globalSectionsAction_apply] using congrArg (·.asHom) hr
  have hpb_hom : ((InvertibleSheaf.pullback (specAlgMap K ℂ)).map f).hom =
      ((InvertibleSheaf.pullback (specAlgMap K ℂ)).obj L).obj.globalSectionsSmul
        ((specAlgMap K ℂ).appTop r) := by
    rw [InvertibleSheaf.pullback_map, ← hr', Scheme.Modules.pullback_map_globalSectionsSmul]
    have hconj : ∀ {P Q : (Spec (.of ℂ)).Modules} (heq : P = Q) (s : Γ(Spec (.of ℂ), ⊤)),
        eqToHom heq ≫ Q.globalSectionsSmul s ≫ eqToHom heq.symm = P.globalSectionsSmul s := by
      intro P Q heq s; subst heq; simp
    exact hconj (InvertibleSheaf.pullback_obj_obj (specAlgMap K ℂ) L) _
  have hr_app : (specAlgMap K ℂ).appTop r = 1 :=
    (Scheme.Modules.globalSectionsAction_bijective
      ((InvertibleSheaf.pullback (specAlgMap K ℂ)).obj L).obj).1 <| by
      rw [Scheme.Modules.globalSectionsAction_apply, Scheme.Modules.globalSectionsAction_apply,
        ← hpb_hom, hf_pb, Scheme.Modules.globalSectionsSmul_one]; rfl
  have hinj : Function.Injective (specAlgMap K ℂ).appTop.hom := by
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K ℂ))
    have heq : (specAlgMap K ℂ).appTop.hom =
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp (algebraMap K ℂ)).comp
          (Scheme.ΓSpecIso (.of K)).hom.hom := by
      ext x
      have h1 := ConcreteCategory.congr_hom hnat ((Scheme.ΓSpecIso (.of K)).hom.hom x)
      have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id x
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_id, RingHom.id_apply] at h1 h2 ⊢
      rw [h2] at h1; exact h1.symm
    rw [heq]
    exact (((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).1.comp
      (algebraMap K ℂ).injective).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1)
  apply ObjectProperty.hom_ext
  rw [← hr', hinj (hr_app.trans (map_one _).symm), Scheme.Modules.globalSectionsSmul_one]; rfl

/-- **Generic complex-point extensionality for invertible-sheaf morphisms:**
on an integral scheme `W`, two morphisms `a, b : L ⟶ M` (with `IsIso b`) agreeing after pullback
along `genericComplexPt eSpec : Spec (.of ℂ) ⟶ W` are equal on all of `W`. -/
theorem invertibleHom_ext_of_genericComplexPt {W : Scheme.{0}} [IsIntegral W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    {L M : InvertibleSheaf W} {a b : L ⟶ M} [IsIso b]
    (h : (InvertibleSheaf.pullback (genericComplexPt eSpec)).map a =
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map b) : a = b := by
  refine invertibleHom_ext_of_generic ?_
  have h1 : (InvertibleSheaf.pullback (eSpec.inv ≫ genericPt W)).map a =
      (InvertibleSheaf.pullback (eSpec.inv ≫ genericPt W)).map b :=
    invertibleHom_ext_of_specAlgMap (K := K) <|
      (map_eq_map_iff_of_iso
        (InvertibleSheaf.pullbackComp (specAlgMap K ℂ) (eSpec.inv ≫ genericPt W))).mpr h
  have h2 := (map_eq_map_iff_of_iso (InvertibleSheaf.pullbackComp eSpec.inv (genericPt W))).mpr h1
  have h3 := (map_eq_map_iff_of_iso (InvertibleSheaf.pullbackComp eSpec.hom eSpec.inv)).mp
    (congrArg (InvertibleSheaf.pullback eSpec.hom).map h2)
  rw [eSpec.hom_inv_id] at h3
  exact (map_eq_map_iff_of_iso (InvertibleSheaf.pullbackId (Spec W.functionField))).mp h3

end GenericFaithfulness

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
