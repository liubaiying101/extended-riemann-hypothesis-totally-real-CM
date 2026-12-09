module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AffineKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1Bicomplex
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechCup
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1ExternalCup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Total Complex Isomorphism for the External Tensor Product

For compact separated schemes `X, Y` over `Spec (.of K)` (`K` a field) with finite affine covers
`U, V`, this file constructs `tensorIsoTot`, an isomorphism in `CochainComplex AddCommGrpCat.{u} ℕ`
identifying `(Č•(U, 𝒪_X) ⊗_K Č•(V, 𝒪_Y))` with `(cechBi (fstCov K X Y U) (sndCov K X Y V) _).total (.up ℕ)`.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)

/-- Preimage cover `p₁⁻¹(U)` on `X ×_K Y`. -/
@[expose] def fstCov (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    (U : ι → X.Opens) : ι → (prodScheme K X Y).Opens :=
  fun i ↦ prodFst K X Y ⁻¹ᵁ U i

/-- Preimage cover `p₂⁻¹(V)` on `X ×_K Y`. -/
@[expose] def sndCov (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    (V : κ → Y.Opens) : κ → (prodScheme K X Y).Opens :=
  fun j ↦ prodSnd K X Y ⁻¹ᵁ V j

theorem fstCov_iSup (hUcov : ⨆ i, U i = ⊤) : ⨆ i, fstCov K X Y U i = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ trivial : prodFst K X Y x ∈ ⨆ i, U i)
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

private lemma opens_pi_eq_finset_inf {Z : Scheme.{u}} {n : ℕ} (F : Fin (n + 1) → Z.Opens) :
    (∏ᶜ F) = Finset.univ.inf F :=
  le_antisymm (Finset.le_inf fun i _ ↦ leOfHom (Pi.π F i))
    (leOfHom (Pi.lift fun i ↦ homOfLE (Finset.inf_le (Finset.mem_univ i))))

private lemma opens_map_finset_inf {Z₁ Z₂ : Scheme.{u}} (f : Z₁ ⟶ Z₂) {α : Type*} (s : Finset α)
    (F : α → Z₂.Opens) : f ⁻¹ᵁ (s.inf F) = s.inf fun i ↦ f ⁻¹ᵁ F i := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s _ ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih]; ext x; rfl

private lemma opens_prod_eq_inf {Z : Scheme.{u}} (A B : Z.Opens) : (A ⨯ B) = A ⊓ B :=
  le_antisymm (le_inf (leOfHom Limits.prod.fst) (leOfHom Limits.prod.snd))
    (leOfHom (Limits.prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right)))

theorem prodInterOpen_eq {p q : ℕ} (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) :
    prodInterOpen K U V a b =
      ((∏ᶜ fun i ↦ fstCov K X Y U (a i)) ⨯ (∏ᶜ fun j ↦ sndCov K X Y V (b j))) := by
  dsimp only [prodInterOpen, fstCov, sndCov]
  rw [opens_prod_eq_inf, opens_pi_eq_finset_inf, opens_pi_eq_finset_inf,
    opens_pi_eq_finset_inf, opens_pi_eq_finset_inf,
    opens_map_finset_inf, opens_map_finset_inf]

/-- Forgetful functor from `K`-modules to abelian groups. -/
abbrev modGrp : ModuleCat.{u} K ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u}

/-- Structure sheaf of `X ×_K Y` as a presheaf of `K`-modules. -/
abbrev prodAlgMod (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] :
    (prodScheme K X Y).Opensᵒᵖ ⥤ ModuleCat.{u} K :=
  structureAlgPresheaf K (prodScheme K X Y) ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K)

/-- Structure sheaf of `X ×_K Y` as a presheaf of abelian groups. -/
abbrev prodAlgGrp (X Y : Scheme.{u}) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] :
    (prodScheme K X Y).Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  prodAlgMod K X Y ⋙ modGrp K

section DegreeIso

variable [Fintype ι] [Fintype κ]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))

private def biProjAB {p q : ℕ} (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)) :
    (modGrp K).obj (MonoidalCategory.tensorObj
        ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).X q)) ⟶
      (prodAlgGrp K X Y).obj (op ((∏ᶜ fun i ↦ fstCov K X Y U (ab.1 i)) ⨯
        (∏ᶜ fun j ↦ sndCov K X Y V (ab.2 j)))) :=
  letI : ∀ ab' : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
      Module K Γ(prodScheme K X Y, prodInterOpen K U V ab'.1 ab'.2) := fun ab' ↦
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app
      (op (prodInterOpen K U V ab'.1 ab'.2))).hom.toAlgebra.toModule
  (modGrp K).map (ModuleCat.ofHom ((LinearMap.proj ab).comp
      (cechTensorProdEquiv K U V hU hV p q).toLinearMap)) ≫
    (prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V ab.1 ab.2).ge).op

private def biInjAB {p q : ℕ} (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)) :
    (prodAlgGrp K X Y).obj (op ((∏ᶜ fun i ↦ fstCov K X Y U (ab.1 i)) ⨯
        (∏ᶜ fun j ↦ sndCov K X Y V (ab.2 j)))) ⟶
      (modGrp K).obj (MonoidalCategory.tensorObj
        ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).X q)) :=
  letI := Classical.decEq ((Fin (p + 1) → ι) × (Fin (q + 1) → κ))
  letI : ∀ ab' : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
      Module K Γ(prodScheme K X Y, prodInterOpen K U V ab'.1 ab'.2) := fun ab' ↦
    (((prodScheme K X Y).baseRingToStructurePresheaf K).app
      (op (prodInterOpen K U V ab'.1 ab'.2))).hom.toAlgebra.toModule
  (prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V ab.1 ab.2).le).op ≫
    (modGrp K).map (ModuleCat.ofHom ((cechTensorProdEquiv K U V hU hV p q).symm.toLinearMap.comp
      (LinearMap.single K (fun ab' : (Fin (p + 1) → ι) × (Fin (q + 1) → κ) ↦
        Γ(prodScheme K X Y, prodInterOpen K U V ab'.1 ab'.2)) ab)))

omit [Fintype ι] [Fintype κ] in
private lemma prodAlgGrp_homOfLE_cancel {U₁ U₂ : (prodScheme K X Y).Opens}
    (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₁) (s : (prodAlgGrp K X Y).obj (.op U₁)) :
    ((prodAlgGrp K X Y).map (homOfLE h₁).op)
      (((prodAlgGrp K X Y).map (homOfLE h₂).op) s) = s := by
  rw [← AddCommGrpCat.comp_apply, ← (prodAlgGrp K X Y).map_comp, ← op_comp, homOfLE_comp,
    show homOfLE (le_refl U₁) = 𝟙 U₁ from Subsingleton.elim _ _, op_id, (prodAlgGrp K X Y).map_id]
  rfl

private lemma biProjAB_apply {p q : ℕ} (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ))
    (z : (modGrp K).obj (MonoidalCategory.tensorObj
        ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).X q))) :
    biProjAB K U V hU hV ab z =
      ((prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V ab.1 ab.2).ge).op)
        (cechTensorProdEquiv K U V hU hV p q z ab) := rfl

private lemma biInjAB_apply {p q : ℕ} (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ))
    (s : (prodAlgGrp K X Y).obj (op ((∏ᶜ fun i ↦ fstCov K X Y U (ab.1 i)) ⨯
      (∏ᶜ fun j ↦ sndCov K X Y V (ab.2 j))))) :
    letI := Classical.decEq ((Fin (p + 1) → ι) × (Fin (q + 1) → κ))
    letI : ∀ ab' : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
        Module K Γ(prodScheme K X Y, prodInterOpen K U V ab'.1 ab'.2) := fun ab' ↦
      (((prodScheme K X Y).baseRingToStructurePresheaf K).app
        (op (prodInterOpen K U V ab'.1 ab'.2))).hom.toAlgebra.toModule
    biInjAB K U V hU hV ab s =
      (cechTensorProdEquiv K U V hU hV p q).symm (LinearMap.single K
        (fun ab' : (Fin (p + 1) → ι) × (Fin (q + 1) → κ) ↦
          Γ(prodScheme K X Y, prodInterOpen K U V ab'.1 ab'.2)) ab
        (((prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V ab.1 ab.2).le).op) s)) := rfl

private lemma addCommGrp_sum_apply {α : Type*} (s : Finset α) {A B : AddCommGrpCat.{u}}
    (f : α → (A ⟶ B)) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih]

private lemma addCommGrp_zsmul_apply {A B : AddCommGrpCat.{u}} (n : ℤ) (f : A ⟶ B) (x : A) :
    (n • f) x = n • f x := by
  change (AddCommGrpCat.Hom.hom (n • f)) x = n • f x
  rw [AddCommGrpCat.hom_zsmul]; rfl

private lemma biInjAB_comp_biProjAB_self {p q : ℕ} (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)) :
    biInjAB K U V hU hV ab ≫ biProjAB K U V hU hV ab = 𝟙 _ := by
  let : DecidableEq ((Fin (p + 1) → ι) × (Fin (q + 1) → κ)) := Classical.decEq _
  ext s
  change biProjAB K U V hU hV ab (biInjAB K U V hU hV ab s) = s
  rw [biInjAB_apply, biProjAB_apply, (cechTensorProdEquiv K U V hU hV p q).apply_symm_apply]
  erw [LinearMap.single_apply, Pi.single_eq_same]
  exact prodAlgGrp_homOfLE_cancel K _ _ s

private lemma biInjAB_comp_biProjAB_ne {p q : ℕ} {cd ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)}
    (h : cd ≠ ab) :
    biInjAB K U V hU hV cd ≫ biProjAB K U V hU hV ab = 0 := by
  let : DecidableEq ((Fin (p + 1) → ι) × (Fin (q + 1) → κ)) := Classical.decEq _
  ext s
  change biProjAB K U V hU hV ab (biInjAB K U V hU hV cd s) = 0
  rw [biInjAB_apply, biProjAB_apply, (cechTensorProdEquiv K U V hU hV p q).apply_symm_apply]
  erw [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm h)]
  exact map_zero _

private lemma sum_biProjAB_comp_biInjAB {p q : ℕ} :
    ∑ ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
      biProjAB K U V hU hV ab ≫ biInjAB K U V hU hV ab = 𝟙 _ := by
  let : DecidableEq ((Fin (p + 1) → ι) × (Fin (q + 1) → κ)) := Classical.decEq _
  let e := cechTensorProdEquiv K U V hU hV p q
  ext z
  rw [addCommGrp_sum_apply, AddCommGrpCat.id_apply]
  have hterm (ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)) :
      (biProjAB K U V hU hV ab ≫ biInjAB K U V hU hV ab) z =
        e.symm (Pi.single ab (e z ab)) := by
    change biInjAB K U V hU hV ab (biProjAB K U V hU hV ab z) = _
    rw [biProjAB_apply, biInjAB_apply]; erw [prodAlgGrp_homOfLE_cancel]; rfl
  simp_rw [hterm]
  rw [← map_sum]
  conv_rhs => rw [← e.symm_apply_apply z]
  congr 1; ext cd; simp [Finset.sum_apply]

/-- Additive isomorphism in bidegree `(p, q)` between `Č^p(U) ⊗_K Č^q(V)` and `((cechBi).X p).X q`. -/
def cechBiAddIso (p q : ℕ) :
    (modGrp K).obj (MonoidalCategory.tensorObj
        ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).X q)) ≅
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).X p).X q where
  hom := (Pi.lift fun a : Fin (p + 1) → ι ↦
    (Pi.lift fun b : Fin (q + 1) → κ ↦ biProjAB K U V hU hV (a, b)) ≫
      (cechXIso (sndCov K X Y V) ((prod.functor.obj (∏ᶜ fun i ↦ fstCov K X Y U (a i))).op ⋙
        prodAlgGrp K X Y) q).inv) ≫
    (cechXIso (fstCov K X Y U)
      ((presheafCechComplex (sndCov K X Y V) (prodAlgGrp K X Y)).X q) p).inv
  inv := ∑ ab : (Fin (p + 1) → ι) × (Fin (q + 1) → κ),
    cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) ab.1 ab.2 ≫
      biInjAB K U V hU hV ab
  hom_inv_id := by
    have hcomp (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) :
        ((Pi.lift fun a' ↦ (Pi.lift fun b' ↦ biProjAB K U V hU hV (a', b')) ≫
            (cechXIso (sndCov K X Y V) ((prod.functor.obj (∏ᶜ fun i ↦ fstCov K X Y U (a' i))).op ⋙
              prodAlgGrp K X Y) q).inv) ≫
          (cechXIso (fstCov K X Y U)
            ((presheafCechComplex (sndCov K X Y V) (prodAlgGrp K X Y)).X q) p).inv) ≫
            cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b =
          biProjAB K U V hU hV (a, b) := by
      dsimp only [cechBiComp]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
      erw [Pi.lift_comp_π_assoc]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]; erw [Pi.lift_comp_π]
    rw [Preadditive.comp_sum]
    exact (Finset.sum_congr rfl fun ab _ ↦ by
      rw [← Category.assoc]; exact congrArg (· ≫ biInjAB K U V hU hV ab) (hcomp ab.1 ab.2)).trans
      (sum_biProjAB_comp_biInjAB K U V hU hV)
  inv_hom_id := by
    classical
    refine (cancel_mono (cechXIso (fstCov K X Y U)
      ((presheafCechComplex (sndCov K X Y V) (prodAlgGrp K X Y)).X q) p).hom).1
      (Pi.hom_ext _ _ fun a ↦ ?_)
    refine (cancel_mono (cechXIso (sndCov K X Y V)
      ((prod.functor.obj (∏ᶜ fun i ↦ fstCov K X Y U (a i))).op ⋙ prodAlgGrp K X Y) q).hom).1
      (Pi.hom_ext _ _ fun b ↦ ?_)
    have hterm (cd : (Fin (p + 1) → ι) × (Fin (q + 1) → κ)) :
        cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) cd.1 cd.2 ≫
          biInjAB K U V hU hV cd ≫ biProjAB K U V hU hV (a, b) =
          if cd = (a, b) then
            cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b else 0 := by
      split_ifs with hcd
      · subst hcd; rw [biInjAB_comp_biProjAB_self, Category.comp_id]
      · rw [biInjAB_comp_biProjAB_ne K U V hU hV hcd, comp_zero]
    rw [Category.id_comp]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [Pi.lift_comp_π_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]; erw [Pi.lift_comp_π]
    rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

theorem cechBiAddIso_hom_tmul {p q : ℕ}
    (x : (cechAlgebraComplex U (structureAlgPresheaf K X)).X p)
    (y : (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q)
    (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) :
    cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b
        ((cechBiAddIso K U V hU hV p q).hom (x ⊗ₜ[K] y)) =
      ((prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V a b).ge).op)
        (((prodFst K X Y).appLE _ (prodInterOpen K U V a b) inf_le_left).hom (cechComponent a x) *
          ((prodSnd K X Y).appLE _ (prodInterOpen K U V a b) inf_le_right).hom
            (cechComponent b y)) := by
  have hcomp : (cechBiAddIso K U V hU hV p q).hom ≫
      cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b =
      biProjAB K U V hU hV (a, b) := by
    dsimp only [cechBiAddIso, cechBiComp]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [Pi.lift_comp_π_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]; erw [Pi.lift_comp_π]
  rw [← AddCommGrpCat.comp_apply, hcomp]
  change ((prodAlgGrp K X Y).map (homOfLE (prodInterOpen_eq K U V a b).ge).op)
    (cechTensorProdEquiv K U V hU hV p q (x ⊗ₜ[K] y) (a, b)) = _
  rw [cechTensorProdEquiv_tmul K U V hU hV x y a b]

omit [Fintype ι] [Fintype κ] in
private lemma cechBi_hom_ext {p q : ℕ} {M₀ : AddCommGrpCat.{u}} {f g : M₀ ⟶
    ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).X p).X q}
    (h : ∀ a b, f ≫ cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b =
      g ≫ cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b) : f = g := by
  refine (cancel_mono (cechXIso (fstCov K X Y U) _ p).hom).1 (Pi.hom_ext _ _ fun a ↦ ?_)
  refine (cancel_mono (cechXIso (sndCov K X Y V)
    ((prod.functor.obj (∏ᶜ fun i ↦ fstCov K X Y U (a i))).op ⋙ prodAlgGrp K X Y) q).hom).1
    (Pi.hom_ext _ _ fun b ↦ ?_)
  simpa only [cechBiComp, Category.assoc] using h a b

omit [Fintype ι] [Fintype κ] in
private lemma cechBiComp_d_fst' {p q : ℕ} (a : Fin (p + 2) → ι) (b : Fin (q + 1) → κ) :
    ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).d p (p + 1)).f q ≫
        cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b =
      ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
        (cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) (a ∘ k.succAbove) b ≫
          (prodAlgGrp K X Y).map (homOfLE (leOfHom (Limits.prod.lift
            (Pi.lift fun i ↦ Limits.prod.fst ≫ Pi.π _ (k.succAbove i))
            Limits.prod.snd))).op) := by
  dsimp only [cechBiComp]; simp only [Category.assoc]
  erw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π]; rfl

omit [Fintype ι] [Fintype κ] in
private lemma cechBiComp_d_snd' {p q : ℕ} (a : Fin (p + 1) → ι) (b : Fin (q + 2) → κ) :
    ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).X p).d q (q + 1) ≫
        cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a b =
      ∑ l : Fin (q + 2), (-1 : ℤ) ^ (l : ℕ) •
        (cechBiComp (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y) a (b ∘ l.succAbove) ≫
          (prodAlgGrp K X Y).map (homOfLE (leOfHom (Limits.prod.lift Limits.prod.fst
            (Pi.lift fun j ↦ Limits.prod.snd ≫ Pi.π _ (l.succAbove j))))).op) := by
  dsimp only [cechBiComp]; simp only [Category.assoc]
  erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]; congr 1

omit [Fintype ι] [Fintype κ] in
private lemma prodAlgGrp_map_mul {U₁ U₂ : (prodScheme K X Y).Opens} (h : U₁ ⟶ U₂)
    (r s : (prodScheme K X Y).presheaf.obj (.op U₂)) :
    ((prodAlgGrp K X Y).map h.op) (r * s) =
      ((prodScheme K X Y).presheaf.map h.op).hom r *
        ((prodScheme K X Y).presheaf.map h.op).hom s :=
  map_mul ((prodScheme K X Y).presheaf.map h.op).hom r s

omit [Fintype ι] [Fintype κ] in
private lemma prodAlgGrp_appLE {Z : Scheme.{u}} (f : prodScheme K X Y ⟶ Z) {U₁ : Z.Opens}
    {V₁ V₂ : (prodScheme K X Y).Opens} (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ V₁)
    (s : Z.presheaf.obj (.op U₁)) :
    ((prodScheme K X Y).presheaf.map (homOfLE h₂).op).hom ((f.appLE U₁ V₁ h₁).hom s) =
      (f.appLE U₁ V₂ (h₂.trans h₁)).hom s := by
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

omit [Fintype ι] [Fintype κ] in
private lemma prodAlgGrp_appLE_res {Z : Scheme.{u}} (f : prodScheme K X Y ⟶ Z) {U₁ U₂ : Z.Opens}
    {V₁ V₂ : (prodScheme K X Y).Opens} (hU : U₁ ⟶ U₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ V₁)
    (s : Z.presheaf.obj (.op U₂)) :
    ((prodScheme K X Y).presheaf.map (homOfLE h₂).op).hom
        ((f.appLE U₁ V₁ h₁).hom ((Z.presheaf.map hU.op).hom s)) =
      (f.appLE U₂ V₂ (h₂.trans (h₁.trans (leOfHom ((Opens.map f.base).map hU))))).hom s := by
  rw [prodAlgGrp_appLE K f h₁ h₂]; erw [← CommRingCat.comp_apply]
  change ((Z.presheaf.map hU.op ≫ f.app U₁) ≫ _).hom s = _
  rw [f.naturality hU.op, Category.assoc]; erw [← Functor.map_comp, ← op_comp]; rfl

theorem cechBiAddIso_d_fst (p q : ℕ) :
    (modGrp K).map (((cechAlgebraComplex U (structureAlgPresheaf K X)).d p (p + 1)) ▷
        (cechAlgebraComplex V (structureAlgPresheaf K Y)).X q) ≫
      (cechBiAddIso K U V hU hV (p + 1) q).hom =
    (cechBiAddIso K U V hU hV p q).hom ≫
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).d p (p + 1)).f q := by
  refine cechBi_hom_ext K U V fun a b ↦ ?_
  ext z; refine TensorProduct.inductionOn z (fun x y ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ by
    simp only [map_add, AddCommGrpCat.comp_apply] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
  change cechBiComp _ _ _ a b ((cechBiAddIso K U V hU hV (p + 1) q).hom
      ((((cechAlgebraComplex U (structureAlgPresheaf K X)).d p (p + 1)).hom x) ⊗ₜ[K] y)) =
    (((cechBi _ _ _).d p (p + 1)).f q ≫ cechBiComp _ _ _ a b)
      ((cechBiAddIso K U V hU hV p q).hom (x ⊗ₜ[K] y))
  rw [cechBiAddIso_hom_tmul, cechBiComp_d_fst', cechComponent_d, addCommGrp_sum_apply]
  have hsum : ((prodFst K X Y).appLE _ (prodInterOpen K U V a b) inf_le_left).hom
      (∑ m : Fin (p + 2), (-1 : ℤ) ^ (m : ℕ) • cechFace a m.succAbove x) =
      ∑ m : Fin (p + 2), (-1 : ℤ) ^ (m : ℕ) • ((prodFst K X Y).appLE _
        (prodInterOpen K U V a b) inf_le_left).hom (cechFace a m.succAbove x) := by
    erw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by erw [map_zsmul]
  erw [hsum]; rw [Finset.sum_mul]; erw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc]; erw [map_zsmul, addCommGrp_zsmul_apply, AddCommGrpCat.comp_apply,
    cechBiAddIso_hom_tmul]; congr 1
  erw [cechFace_apply, ← AddCommGrpCat.comp_apply, ← (prodAlgGrp K X Y).map_comp, ← op_comp,
    homOfLE_comp, prodAlgGrp_map_mul, prodAlgGrp_map_mul]; congr 1
  · erw [prodAlgGrp_appLE_res, prodAlgGrp_appLE]; rfl
  · erw [prodAlgGrp_appLE, prodAlgGrp_appLE]

theorem cechBiAddIso_d_snd (p q : ℕ) :
    (modGrp K).map ((cechAlgebraComplex U (structureAlgPresheaf K X)).X p ◁
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).d q (q + 1))) ≫
      (cechBiAddIso K U V hU hV p (q + 1)).hom =
    (cechBiAddIso K U V hU hV p q).hom ≫
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).X p).d q (q + 1) := by
  refine cechBi_hom_ext K U V fun a b ↦ ?_
  ext z; refine TensorProduct.inductionOn z (fun x y ↦ ?_) fun z₁ z₂ h₁ h₂ ↦ by
    simp only [map_add, AddCommGrpCat.comp_apply] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
  change cechBiComp _ _ _ a b ((cechBiAddIso K U V hU hV p (q + 1)).hom
      (x ⊗ₜ[K] (((cechAlgebraComplex V (structureAlgPresheaf K Y)).d q (q + 1)).hom y))) =
    (((cechBi _ _ _).X p).d q (q + 1) ≫ cechBiComp _ _ _ a b)
      ((cechBiAddIso K U V hU hV p q).hom (x ⊗ₜ[K] y))
  rw [cechBiAddIso_hom_tmul, cechBiComp_d_snd', cechComponent_d, addCommGrp_sum_apply]
  have hsum : ((prodSnd K X Y).appLE _ (prodInterOpen K U V a b) inf_le_right).hom
      (∑ l : Fin (q + 2), (-1 : ℤ) ^ (l : ℕ) • cechFace b l.succAbove y) =
      ∑ l : Fin (q + 2), (-1 : ℤ) ^ (l : ℕ) • ((prodSnd K X Y).appLE _
        (prodInterOpen K U V a b) inf_le_right).hom (cechFace b l.succAbove y) := by
    erw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by erw [map_zsmul]
  erw [hsum]; rw [Finset.mul_sum]; erw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm]; erw [map_zsmul, addCommGrp_zsmul_apply, AddCommGrpCat.comp_apply,
    cechBiAddIso_hom_tmul]; congr 1
  erw [cechFace_apply, ← AddCommGrpCat.comp_apply, ← (prodAlgGrp K X Y).map_comp, ← op_comp,
    homOfLE_comp, prodAlgGrp_map_mul, prodAlgGrp_map_mul]; congr 1
  · erw [prodAlgGrp_appLE, prodAlgGrp_appLE]
  · erw [prodAlgGrp_appLE_res, prodAlgGrp_appLE]; rfl

end DegreeIso

end Lib.HilbertModularForms.Geometry.Crystalline
