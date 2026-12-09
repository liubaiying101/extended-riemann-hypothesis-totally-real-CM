module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary Lemmas for Top Direct Images (Link 6)

1. `isFiniteLocallyFree_cokernel_koszulDualEval`: when `s : Fin d → Γ(M, ⊤)` globally generates
   `M`, `𝒬 := cokernel (koszulDualEvalMap M s)` is finite locally free on `X`.
2. `isIso_of_bijective_on_affineOpens`: affine-open bijectivity criterion for sheaf isomorphisms.
3. `bijective_of_surjective_same_rank`: surjective map between finite projective modules of the
   same rank at every prime is bijective.
4. `higherDirectImageRestrictEquiv` and `higherDirectImageRestrictEquiv_naturality`: natural
   identification `H^k(X_U, F|_{X_U}) ≃+ Γ(R^k f_* F, U)` over affine opens `U ⊆ Y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Local Freeness of `cokernel (koszulDualEvalMap M s)` -/

private def cokernelLiftIso {C : Type*} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasZeroObject C] {X Y : C} {d : ℕ} (f : Fin d → (X ⟶ Y)) (i : Fin d) [IsIso (f i)]
    [HasCokernel (biproduct.lift f)] :
    cokernel (biproduct.lift f) ≅ ⨁ (fun _ : {j : Fin d // j ≠ i} ↦ Y) := by
  let g : (⨁ (fun _ : Fin d ↦ Y)) ⟶ ⨁ (fun _ : {j : Fin d // j ≠ i} ↦ Y) :=
    biproduct.lift fun j : {j : Fin d // j ≠ i} ↦
      biproduct.π (fun _ : Fin d ↦ Y) j.1 -
        biproduct.π (fun _ : Fin d ↦ Y) i ≫ inv (f i) ≫ f j.1
  have hfg : biproduct.lift f ≫ g = 0 := by
    apply biproduct.hom_ext; intro j
    rw [Category.assoc, zero_comp, biproduct.lift_π, Preadditive.comp_sub, biproduct.lift_π,
      ← Category.assoc, biproduct.lift_π, IsIso.hom_inv_id_assoc, sub_self]
  let hom : cokernel (biproduct.lift f) ⟶ ⨁ (fun _ : {j : Fin d // j ≠ i} ↦ Y) :=
    cokernel.desc (biproduct.lift f) g hfg
  let h : (⨁ (fun _ : {j : Fin d // j ≠ i} ↦ Y)) ⟶ ⨁ (fun _ : Fin d ↦ Y) :=
    biproduct.desc fun j : {j : Fin d // j ≠ i} ↦ biproduct.ι (fun _ : Fin d ↦ Y) j.1
  let invM : (⨁ (fun _ : {j : Fin d // j ≠ i} ↦ Y)) ⟶ cokernel (biproduct.lift f) :=
    h ≫ cokernel.π (biproduct.lift f)
  have hgh : g ≫ h = 𝟙 (⨁ (fun _ : Fin d ↦ Y)) -
      biproduct.π (fun _ : Fin d ↦ Y) i ≫ inv (f i) ≫ biproduct.lift f := by
    apply biproduct.hom_ext'; intro k; apply biproduct.hom_ext; intro l
    have hcomp_sum : g ≫ h ≫ biproduct.π (fun _ : Fin d ↦ Y) l =
        if hl : l = i then 0
        else biproduct.π (fun _ : Fin d ↦ Y) l -
          biproduct.π (fun _ : Fin d ↦ Y) i ≫ inv (f i) ≫ f l := by
      by_cases hl : l = i
      · rw [dite_eq_left_of_eq_true (eq_true hl)]
        have hh0 : h ≫ biproduct.π (fun _ : Fin d ↦ Y) l = 0 := by
          apply biproduct.hom_ext'; intro j
          rw [comp_zero, ← Category.assoc, biproduct.ι_desc, biproduct.ι_π_ne _ (hl ▸ j.2)]
        rw [hh0, comp_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hl)]
        have hh1 : h ≫ biproduct.π (fun _ : Fin d ↦ Y) l =
            biproduct.π (fun _ : {j : Fin d // j ≠ i} ↦ Y) ⟨l, hl⟩ := by
          apply biproduct.hom_ext'; intro j
          rw [← Category.assoc, biproduct.ι_desc]
          by_cases hjl : j = ⟨l, hl⟩
          · subst hjl; simp
          · have hjl' : j.1 ≠ l := fun h1 ↦ hjl (Subtype.ext h1)
            rw [biproduct.ι_π_ne _ hjl', biproduct.ι_π_ne _ hjl]
        rw [hh1, biproduct.lift_π]
    rw [Category.assoc, Category.assoc, hcomp_sum, Preadditive.comp_sub, Preadditive.sub_comp,
      Category.comp_id, Category.assoc (biproduct.ι _ k), Category.assoc (biproduct.π _ i),
      Category.assoc (inv (f i)), biproduct.lift_π]
    by_cases hl : l = i
    · subst hl
      rw [dite_eq_left_of_eq_true (eq_true rfl), comp_zero, IsIso.inv_hom_id, Category.comp_id,
        sub_self]
    · rw [dite_eq_right_of_eq_false (eq_false hl), Preadditive.comp_sub,
        ← Category.assoc (biproduct.ι _ k)]
  refine { hom := hom, inv := invM, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply coequalizer.hom_ext
    simp only [hom, invM, Category.comp_id, cokernel.π_desc_assoc]
    rw [← Category.assoc, hgh, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, Category.assoc, cokernel.condition, comp_zero, comp_zero, sub_zero]
  · apply biproduct.hom_ext'; intro k; apply biproduct.hom_ext; intro l
    dsimp only [invM, hom]
    rw [Category.assoc, Category.assoc, Category.assoc, cokernel.π_desc_assoc, Category.comp_id,
      ← Category.assoc (biproduct.ι _ k) h, biproduct.ι_desc,
      biproduct.lift_π, Preadditive.comp_sub, ← Category.assoc (biproduct.ι _ k.1),
      biproduct.ι_π_ne _ k.2, zero_comp, sub_zero]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hkl' : k.1 ≠ l.1 := fun h1 ↦ hkl (Subtype.ext h1)
      rw [biproduct.ι_π_ne _ hkl', biproduct.ι_π_ne _ hkl]

/-- When `s : Fin d → Γ(M, ⊤)` globally generates `M`, `cokernel (koszulDualEvalMap M s)` is
finite locally free on `X`. -/
theorem isFiniteLocallyFree_cokernel_koszulDualEval {X : Scheme.{0}} {d : ℕ}
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) :
    Scheme.Modules.isFiniteLocallyFree X (cokernel (koszulDualEvalMap M s)) := by
  let U : Fin d → X.Opens := fun i ↦ M.obj.nonvanishingLocus (s i)
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U (by
    rw [TopologicalSpace.IsOpenCover]; exact hcov)
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰]
  intro i
  let P := Scheme.Modules.pullback (𝒰.f i)
  have : P.Additive := P.additive_of_preserves_binary_products
  let eUnit : P.obj (𝟙_ X.Modules) ≅ 𝟙_ (𝒰.X i).Modules := Scheme.Modules.pullbackObjUnitIso (𝒰.f i)
  let eBip : P.obj (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅ ⨁ (fun _ : Fin d ↦ 𝟙_ (𝒰.X i).Modules) :=
    P.mapBiproduct (fun _ : Fin d ↦ 𝟙_ X.Modules) ≪≫ biproduct.mapIso (fun _ ↦ eUnit)
  let f : Fin d → (P.obj M.dual.obj ⟶ 𝟙_ (𝒰.X i).Modules) :=
    fun j ↦ P.map (koszulEv M s j) ≫ eUnit.hom
  have hfi : IsIso (f i) := by
    have : IsIso (P.map (koszulEv M s i)) := isIso_pullback_koszulEv_of_nonvanishingLocus M s i
    infer_instance
  have hcomm : P.map (koszulDualEvalMap M s) ≫ eBip.hom = biproduct.lift f := by
    apply biproduct.hom_ext; intro j
    rw [Category.assoc, biproduct.lift_π]
    have hπ : eBip.hom ≫ biproduct.π (fun _ : Fin d ↦ 𝟙_ (𝒰.X i).Modules) j =
        P.map (biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) j) ≫ eUnit.hom := by
      dsimp only [eBip]
      rw [Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, biproduct.map_π, ← Category.assoc,
        Functor.mapBiproduct_hom]
      erw [biproduct.lift_π]
    rw [hπ, ← Category.assoc, ← P.map_comp, koszulDualEvalMap, biproduct.lift_π]
  let eCok : P.obj (cokernel (koszulDualEvalMap M s)) ≅
      ⨁ (fun _ : {j : Fin d // j ≠ i} ↦ 𝟙_ (𝒰.X i).Modules) :=
    PreservesCokernel.iso P (koszulDualEvalMap M s) ≪≫
      cokernel.mapIso _ _ (Iso.refl _) eBip (by simpa using hcomm) ≪≫
      cokernelLiftIso f i
  let fam : {j : Fin d // j ≠ i} → FiniteLocallyFreeSheaf (𝒰.X i) := fun _ ↦
    (InvertibleSheaf.toFiniteLocallyFree (𝒰.X i)).obj (InvertibleSheaf.trivial (𝒰.X i))
  let F : FiniteLocallyFreeSheaf (𝒰.X i) := ⨁ fam
  let eTriv : 𝟙_ (𝒰.X i).Modules ≅ (InvertibleSheaf.trivial (𝒰.X i)).obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ eqToIso (InvertibleSheaf.trivial_obj _).symm
  let eF : P.obj (cokernel (koszulDualEvalMap M s)) ≅ F.obj :=
    eCok ≪≫ biproduct.mapIso (fun _ ↦ eTriv) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree (𝒰.X i)).ι.mapBiproduct fam).symm
  exact (Scheme.Modules.isFiniteLocallyFree (𝒰.X i)).prop_of_iso eF.symm F.property

/-! ### 2. Affine Bijectivity, Projective Rank & Higher-Direct-Image Sections -/

/-- A morphism of `𝒪_S`-modules that is bijective on sections over every affine open is an iso. -/
theorem isIso_of_bijective_on_affineOpens {S : Scheme.{0}} {F G : S.Modules} (φ : F ⟶ G)
    (hbij : ∀ (U : S.Opens), IsAffineOpen U → Function.Bijective (φ.app U)) : IsIso φ := by
  have hepi : Epi φ := Scheme.Modules.Hom.epi_of_surjective_on_affineOpens φ
    fun U hU ↦ (hbij U hU).2
  have hmono : Mono φ := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro W g hg
    refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
    ext x
    simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
    apply TopCat.Presheaf.section_ext ⟨F.presheaf, F.isSheaf⟩ V
    intro y hyV
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hyV V.isOpen
    have hUV' : U ≤ V := hUV
    have hres_eq : F.presheaf.map (homOfLE hUV').op (g.app V x) =
        g.app U (W.presheaf.map (homOfLE hUV').op x) :=
      (ConcreteCategory.congr_hom (g.val.naturality (homOfLE hUV').op) x).symm
    have h0 : g.app U (W.presheaf.map (homOfLE hUV').op x) = 0 := by
      apply (hbij U hU).1
      rw [map_zero]
      have hcomp := congrArg (fun α : W ⟶ G ↦ α.app U (W.presheaf.map (homOfLE hUV').op x)) hg
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using hcomp
    have hgerm := TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hUV') y hyU (g.app V x)
    change F.presheaf.germ V y hyV (g.app V x) = F.presheaf.germ V y hyV 0
    rw [← hgerm, hres_eq, h0, map_zero, map_zero]
  exact isIso_of_mono_of_epi φ

/-- A surjective `R`-linear map between finite projective `R`-modules of the same rank at every
prime is bijective. -/
theorem bijective_of_surjective_same_rank {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R P] [Module.Projective R P]
    [Module.Finite R Q] [Module.Projective R Q] (φ : P →ₗ[R] Q)
    (hsurj : Function.Surjective φ)
    (hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) P p = Module.rankAtStalk (R := R) Q p) :
    Function.Bijective φ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id hsurj
  have hφs : ∀ q : Q, φ (s q) = q := fun q ↦ LinearMap.congr_fun hs q
  let e : P ≃ₗ[R] LinearMap.ker φ × Q :=
    { toFun := fun x ↦ (⟨x - s (φ x), by simp [LinearMap.mem_ker, hφs]⟩, φ x)
      invFun := fun pq ↦ pq.1.1 + s pq.2
      left_inv := fun x ↦ by simp
      right_inv := fun pq ↦ by ext <;> simp [hφs]
      map_add' := fun x y ↦ by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext <;> simp [smul_sub] }
  let proj1 : P →ₗ[R] LinearMap.ker φ := (LinearMap.fst R (LinearMap.ker φ) Q).comp e.toLinearMap
  let incl1 : LinearMap.ker φ →ₗ[R] P := e.symm.toLinearMap.comp (LinearMap.inl R (LinearMap.ker φ) Q)
  have hpi : proj1.comp incl1 = LinearMap.id := by
    ext ⟨x, hx⟩; simp [proj1, incl1, e, LinearMap.mem_ker.mp hx]
  have : Module.Finite R (LinearMap.ker φ) :=
    Module.Finite.of_surjective proj1 fun v ↦ ⟨incl1 v, LinearMap.congr_fun hpi v⟩
  have : Module.Projective R (LinearMap.ker φ) := Module.Projective.of_split incl1 proj1 hpi
  have hsub : Subsingleton (LinearMap.ker φ) := by
    refine (Module.support_eq_empty_iff (R := R)).mp (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let K := p.asIdeal.ResidueField
    let eK : (K ⊗[R] P) ≃ₗ[K] (K ⊗[R] LinearMap.ker φ) × (K ⊗[R] Q) :=
      (LinearEquiv.baseChange R K P (LinearMap.ker φ × Q) e).trans
        (TensorProduct.prodRight R K K (LinearMap.ker φ) Q)
    have hdim := eK.finrank_eq.trans (Module.finrank_prod (R := K))
    rw [← Module.rankAtStalk_eq (M := P) p, ← Module.rankAtStalk_eq (M := Q) p, hrk p] at hdim
    have hdim0 : Module.finrank K (K ⊗[R] LinearMap.ker φ) = 0 := by omega
    have : Module.Finite K (K ⊗[R] LinearMap.ker φ) := Module.Finite.base_change R _ _
    exact not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hdim0) hp
  refine ⟨fun x y hxy ↦ ?_, hsurj⟩
  exact sub_eq_zero.mp (congrArg Subtype.val (Subsingleton.elim (⟨x - y, by simp [hxy]⟩ : LinearMap.ker φ) 0))

/-- Additive equivalence `H^k(X_U, F|_{X_U}) ≃+ Γ(R^k f_* F, U)` over an affine open `U ⊆ Y`. -/
def higherDirectImageRestrictEquiv {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (k : ℕ)
    {U : Y.Opens} (hU : IsAffineOpen U) :
    AddCommGrpCat.of (Cohomology (F.restrict (f ⁻¹ᵁ U).ι) k) ≃+
      Γ((f.higherDirectImage k).obj F, U) :=
  (((Scheme.Modules.cohomologyOnOpensRangeNatIso (f ⁻¹ᵁ U).ι k).app F).symm ≪≫
    eqToIso (congrArg (cohomologyOn F k) (Scheme.Opens.opensRange_ι _))).addCommGroupIsoToAddEquiv.trans
    (f.higherDirectImageSectionsAddEquiv F k hU)

private lemma cohomologyOnOpensRangeNatIso_inv_naturality {X Y : Scheme.{0}} (j : Y ⟶ X)
    [IsOpenImmersion j] {F₁ F₂ : X.Modules} (ψ : F₁ ⟶ F₂) (k : ℕ)
    (x : Cohomology (F₁.restrict j) k) :
    cohomologyOnMap ψ k j.opensRange
        (((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.app F₁) x) =
      ((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.app F₂)
        (cohomologyMap ((Scheme.Modules.restrictFunctor j).map ψ) k x) := by
  have hnat := ConcreteCategory.congr_hom
    ((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.naturality ψ) x
  change ((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.app F₂)
        (((Scheme.Modules.restrictFunctor j ⋙ cohomologyFunctor Y k).map ψ) x) =
      cohomologyOnMap ψ k j.opensRange
        (((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.app F₁) x) at hnat
  have hL : ((Scheme.Modules.restrictFunctor j ⋙ cohomologyFunctor Y k).map ψ) x =
      cohomologyMap ((Scheme.Modules.restrictFunctor j).map ψ) k x := by
    rw [Functor.comp_map, Scheme.Modules.cohomologyFunctor_map]
    exact AddCommGrpCat.ofHom_apply (cohomologyMap ((Scheme.Modules.restrictFunctor j).map ψ) k) x
  exact hnat.symm.trans (congrArg ((Scheme.Modules.cohomologyOnOpensRangeNatIso j k).inv.app F₂) hL)

/-- Naturality of `higherDirectImageRestrictEquiv` in `ψ : F₁ ⟶ F₂`. -/
theorem higherDirectImageRestrictEquiv_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] {F₁ F₂ : X.Modules} [F₁.IsQuasicoherent] [F₂.IsQuasicoherent]
    (ψ : F₁ ⟶ F₂) (k : ℕ) {U : Y.Opens} (hU : IsAffineOpen U)
    (x : Cohomology (F₁.restrict (f ⁻¹ᵁ U).ι) k) :
    ((f.higherDirectImage k).map ψ).app U (higherDirectImageRestrictEquiv f F₁ k hU x) =
      higherDirectImageRestrictEquiv f F₂ k hU
        (cohomologyMap ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ψ) k x) := by
  have h2 := f.higherDirectImageSectionsAddEquiv_naturality k ψ hU
  change ((f.higherDirectImage k).map ψ).app U (f.higherDirectImageSectionsAddEquiv F₁ k hU
      ((eqToIso (congrArg (cohomologyOn F₁ k) (Scheme.Opens.opensRange_ι _))).hom
        (((Scheme.Modules.cohomologyOnOpensRangeNatIso (f ⁻¹ᵁ U).ι k).inv.app F₁) x))) =
    f.higherDirectImageSectionsAddEquiv F₂ k hU
      ((eqToIso (congrArg (cohomologyOn F₂ k) (Scheme.Opens.opensRange_ι _))).hom
        (((Scheme.Modules.cohomologyOnOpensRangeNatIso (f ⁻¹ᵁ U).ι k).inv.app F₂)
          (cohomologyMap ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ψ) k x)))
  rw [← h2]
  refine congrArg (f.higherDirectImageSectionsAddEquiv F₂ k hU) ?_
  have h3 : ∀ {V₁ V₂ : X.Opens} (hV : V₁ = V₂) (z : cohomologyOn F₁ k V₁),
      cohomologyOnMap ψ k V₂ ((eqToIso (congrArg (cohomologyOn F₁ k) hV)).hom z) =
        (eqToIso (congrArg (cohomologyOn F₂ k) hV)).hom (cohomologyOnMap ψ k V₁ z) := by
    rintro V _ rfl z; simp
  rw [h3 (Scheme.Opens.opensRange_ι _)]
  congr 1
  exact cohomologyOnOpensRangeNatIso_inv_naturality (f ⁻¹ᵁ U).ι ψ k x

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
