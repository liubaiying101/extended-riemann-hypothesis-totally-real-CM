module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1BicomplexKunneth
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Tactic.Lemma

/-!
# Total Complex Comparison and Quasi-Isomorphism for `externalCupMap`

For compact separated schemes `X, Y` over `Spec (.of K)` (`K` a field) with finite affine covers
`U, V`, this file:
1. Constructs the cochain isomorphism
   `tensorIsoTot : ((modGrp K).mapHomologicalComplex (.up ℕ)).obj (CU ⊗ CV) ≅ (cechBi ...).total (.up ℕ)`.
2. Proves compatibility of `tensorIsoTot.hom ≫ cupZMap` with `(modGrp K).map (externalCupMap K U V)`.
3. Deduces `QuasiIso (externalCupMap K U V)` in `CochainComplex (ModuleCat.{u} K) ℕ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section TotalIso

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)

def piTen (n : ℕ) (x : ℕ × ℕ) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)))).X n ⟶
      (modGrp K).obj (MonoidalCategory.tensorObj
        ((cechAlgebraComplex U (structureAlgPresheaf K X)).X x.1)
        ((cechAlgebraComplex V (structureAlgPresheaf K Y)).X x.2)) :=
  (modGrp K).map (HomologicalComplex.mapBifunctorDesc fun p q _ ↦
    if h : (p, q) = x then eqToHom (congrArg (fun z : ℕ × ℕ ↦
      (cechAlgebraComplex U (structureAlgPresheaf K X)).X z.1 ⊗
        (cechAlgebraComplex V (structureAlgPresheaf K Y)).X z.2) h) else 0)

private lemma ιTensorObj_comp_piTen (p q n : ℕ) (hpq : p + q = n) (x : ℕ × ℕ) :
    (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
      piTen K U V n x =
    if h : (p, q) = x then (modGrp K).map (eqToHom (congrArg (fun z : ℕ × ℕ ↦
      (cechAlgebraComplex U (structureAlgPresheaf K X)).X z.1 ⊗
        (cechAlgebraComplex V (structureAlgPresheaf K Y)).X z.2) h)) else 0 := by
  dsimp only [piTen]
  rw [← (modGrp K).map_comp, HomologicalComplex.ι_mapBifunctorDesc]
  split_ifs
  · rfl
  · exact (modGrp K).map_zero _ _

theorem sum_piTen_comp_ιTensorObj (n : ℕ) :
    ∑ x ∈ (Finset.antidiagonal n).attach,
      piTen K U V n x.1 ≫
        (modGrp K).map (HomologicalComplex.ιTensorObj
          (cechAlgebraComplex U (structureAlgPresheaf K X))
          (cechAlgebraComplex V (structureAlgPresheaf K Y))
          x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2)) = 𝟙 _ := by
  dsimp only [piTen]
  simp_rw [← (modGrp K).map_comp]
  rw [← (modGrp K).map_sum]
  change (modGrp K).map _ = (modGrp K).map (𝟙 _)
  congr 1
  refine HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := cechAlgebraComplex U (structureAlgPresheaf K X))
    (K₂ := cechAlgebraComplex V (structureAlgPresheaf K Y))
    (F := MonoidalCategory.curriedTensor (ModuleCat.{u} K)) (c := .up ℕ) fun p q hpq ↦ ?_
  change p + q = n at hpq
  rw [Preadditive.comp_sum, Category.comp_id]
  simp_rw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
  have hmem : (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ :
      { x // x ∈ Finset.antidiagonal n }) ∈ (Finset.antidiagonal n).attach :=
    Finset.mem_attach _ _
  have hterm : ∀ x ∈ (Finset.antidiagonal n).attach,
      ((if h : (p, q) = x.1 then eqToHom (congrArg (fun z : ℕ × ℕ ↦
          (cechAlgebraComplex U (structureAlgPresheaf K X)).X z.1 ⊗
            (cechAlgebraComplex V (structureAlgPresheaf K Y)).X z.2) h) else 0) ≫
        HomologicalComplex.ιTensorObj
          (cechAlgebraComplex U (structureAlgPresheaf K X))
          (cechAlgebraComplex V (structureAlgPresheaf K Y))
          x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2)) =
      if x = ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ then
        HomologicalComplex.ιTensorObj
          (cechAlgebraComplex U (structureAlgPresheaf K X))
          (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq else 0 := by
    rintro ⟨⟨a, b⟩, hab⟩ _
    by_cases h1 : (p, q) = (a, b) <;>
      by_cases h2 : (⟨(a, b), hab⟩ : { x // x ∈ Finset.antidiagonal n }) =
        ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
      simp [h2]
    · exact absurd (Subtype.ext h1.symm) h2
    · exact absurd (congrArg Subtype.val h2).symm h1
    · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hmem]

section
variable [Fintype ι] [Fintype κ]

private def tensorTotInvHom
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) (n : ℕ) :
    ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ)).X n ⟶
      (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)))).X n :=
  (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).totalDesc fun p q hpq ↦
    (cechBiAddIso K U V hU hV p q).inv ≫
      (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq)

private def tensorTotPiece
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (p q n : ℕ) (hpq : p + q = n) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)))).X n ⟶
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ)).X n :=
  piTen K U V n (p, q) ≫ (cechBiAddIso K U V hU hV p q).hom ≫
    (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).ιTotal (.up ℕ) p q n hpq

private def tensorTotHom
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) (n : ℕ) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)))).X n ⟶
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ)).X n :=
  AddCommGrpCat.ofHom
    { toFun := fun z ↦ ∑ x ∈ (Finset.antidiagonal n).attach,
        (tensorTotPiece K U V hU hV x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2)) z
      map_zero' := by simp_rw [map_zero]; exact Finset.sum_const_zero
      map_add' := fun a b ↦ by simp_rw [map_add]; exact Finset.sum_add_distrib }

private lemma ιTensorObj_comp_tensorTotPiece_self
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    {p q n : ℕ} (hpq : p + q = n) :
    (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
      tensorTotPiece K U V hU hV p q n hpq =
    (cechBiAddIso K U V hU hV p q).hom ≫
      (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).ιTotal (.up ℕ) p q n hpq := by
  dsimp only [tensorTotPiece]
  rw [← Category.assoc, ιTensorObj_comp_piTen]
  split_ifs
  · change (modGrp K).map (𝟙 _) ≫ _ = _
    rw [(modGrp K).map_id, Category.id_comp]
  · contradiction

private lemma ιTensorObj_comp_tensorTotPiece_ne
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    {p q a b n : ℕ} (hpq : p + q = n) (hab : a + b = n) (hne : (p, q) ≠ (a, b)) :
    (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
      tensorTotPiece K U V hU hV a b n hab = 0 := by
  dsimp only [tensorTotPiece]
  rw [← Category.assoc, ιTensorObj_comp_piTen]
  split_ifs
  · contradiction
  · rw [zero_comp]

private lemma ιTensorObj_comp_tensorTotHom
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (p q n : ℕ) (hpq : p + q = n) :
    (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
      tensorTotHom K U V hU hV n =
    (cechBiAddIso K U V hU hV p q).hom ≫
      (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).ιTotal (.up ℕ) p q n hpq := by
  ext z
  have hof : ∀ w, (tensorTotHom K U V hU hV n) w = ∑ x ∈ (Finset.antidiagonal n).attach,
      (tensorTotPiece K U V hU hV x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2)) w :=
    fun _ ↦ rfl
  rw [AddCommGrpCat.comp_apply, hof]
  have hmem : (⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ :
      { x // x ∈ Finset.antidiagonal n }) ∈ (Finset.antidiagonal n).attach :=
    Finset.mem_attach _ _
  have hterm : ∀ x ∈ (Finset.antidiagonal n).attach,
      (tensorTotPiece K U V hU hV x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2))
        (((modGrp K).map (HomologicalComplex.ιTensorObj _ _ p q n hpq)) z) =
      if x = ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩ then
        ((cechBiAddIso K U V hU hV p q).hom ≫
          (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).ιTotal (.up ℕ) p q n hpq)
          z else 0 := by
    rintro ⟨⟨a, b⟩, hab⟩ _
    rw [← AddCommGrpCat.comp_apply]
    by_cases h2 : (⟨(a, b), hab⟩ : { x // x ∈ Finset.antidiagonal n }) =
        ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg Subtype.val h2)
      rw [ιTensorObj_comp_tensorTotPiece_self]; split_ifs; rfl
    · have h1 : (p, q) ≠ (a, b) := fun h ↦ h2 (Subtype.ext h.symm)
      rw [ιTensorObj_comp_tensorTotPiece_ne K U V hU hV hpq (Finset.mem_antidiagonal.mp hab) h1]
      split_ifs; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs; rfl

private def tensorTotInv
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) :
    (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ) ⟶
      ((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y))) where
  f := tensorTotInvHom K U V hU hV
  comm' n j hnj := by
    obtain rfl : n + 1 = j := hnj
    let CU := cechAlgebraComplex U (structureAlgPresheaf K X)
    let CV := cechAlgebraComplex V (structureAlgPresheaf K Y)
    let bi := cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)
    apply HomologicalComplex₂.total.hom_ext; intro p q hpq; change p + q = n at hpq
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      reassoc_of% (HomologicalComplex₂.ι_D₁ bi (.up ℕ) n (n + 1)),
      reassoc_of% (HomologicalComplex₂.ι_D₂ bi (.up ℕ) n (n + 1)),
      reassoc_of% (HomologicalComplex₂.d₁_eq bi (.up ℕ) (rfl : (ComplexShape.up ℕ).Rel p (p + 1)) q
        (n + 1) (by change p + 1 + q = n + 1; omega)),
      reassoc_of% (HomologicalComplex₂.d₂_eq bi (.up ℕ) p (rfl : (ComplexShape.up ℕ).Rel q (q + 1))
        (n + 1) (by change p + (q + 1) = n + 1; omega))]
    dsimp only [tensorTotInvHom, bi]
    simp only [Units.smul_def, Preadditive.zsmul_comp, Category.assoc]
    rw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc,
      HomologicalComplex₂.ι_totalDesc]
    change _ ≫ (modGrp K).map ((HomologicalComplex.tensorObj CU CV).d n (n + 1)) =
      (1 : ℤ) • _ + (((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) • _
    rw [one_zsmul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hten : (modGrp K).map (HomologicalComplex.ιTensorObj CU CV p q n hpq) ≫
        (modGrp K).map ((HomologicalComplex.tensorObj CU CV).d n (n + 1)) =
        (modGrp K).map ((CU.d p (p + 1) ▷ CV.X q) ≫
          HomologicalComplex.ιTensorObj CU CV (p + 1) q (n + 1) (by omega)) +
        (-1 : ℤ) ^ p • (modGrp K).map ((CU.X p ◁ CV.d q (q + 1)) ≫
          HomologicalComplex.ιTensorObj CU CV p (q + 1) (n + 1) (by omega)) := by
      rw [← (modGrp K).map_comp, ← (modGrp K).map_zsmul, ← (modGrp K).map_add]
      congr 1
      change HomologicalComplex.ιMapBifunctor CU CV (MonoidalCategory.curriedTensor (ModuleCat.{u} K))
          (.up ℕ) p q n hpq ≫
          (HomologicalComplex.mapBifunctor CU CV (MonoidalCategory.curriedTensor (ModuleCat.{u} K))
            (.up ℕ)).d n (n + 1) = _
      rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
        HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
        HomologicalComplex.mapBifunctor.d₁_eq CU CV _ (.up ℕ)
          (rfl : (ComplexShape.up ℕ).Rel p (p + 1)) q (n + 1) (by change p + 1 + q = n + 1; omega),
        HomologicalComplex.mapBifunctor.d₂_eq CU CV _ (.up ℕ) p
          (rfl : (ComplexShape.up ℕ).Rel q (q + 1)) (n + 1) (by change p + (q + 1) = n + 1; omega)]
      simp only [Units.smul_def]
      change (1 : ℤ) • _ + (((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) • _ = _
      rw [one_zsmul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; rfl
    dsimp only [CU, CV] at hten
    rw [Category.assoc, hten, Preadditive.comp_add, Preadditive.comp_zsmul, (modGrp K).map_comp,
      (modGrp K).map_comp]
    have h1 : (cechBiAddIso K U V hU hV p q).inv ≫
        (modGrp K).map (CU.d p (p + 1) ▷ CV.X q) =
        ((bi.d p (p + 1)).f q) ≫ (cechBiAddIso K U V hU hV (p + 1) q).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact cechBiAddIso_d_fst K U V hU hV p q
    have h2 : (cechBiAddIso K U V hU hV p q).inv ≫
        (modGrp K).map (CU.X p ◁ CV.d q (q + 1)) =
        ((bi.X p).d q (q + 1)) ≫ (cechBiAddIso K U V hU hV p (q + 1)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact cechBiAddIso_d_snd K U V hU hV p q
    dsimp only [CU, CV, bi] at h1 h2
    rw [← Category.assoc ((cechBiAddIso K U V hU hV p q).inv), h1,
      ← Category.assoc ((cechBiAddIso K U V hU hV p q).inv), h2,
      Category.assoc, Category.assoc]

private def tensorIsoTotX
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) (n : ℕ) :
    (((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)))).X n ≅
      ((cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ)).X n where
  hom := tensorTotHom K U V hU hV n
  inv := (tensorTotInv K U V hU hV).f n
  hom_inv_id := by
    refine Eq.trans ?_ (sum_piTen_comp_ιTensorObj K U V n)
    rw [← Category.id_comp (tensorTotHom K U V hU hV n),
      ← sum_piTen_comp_ιTensorObj K U V n, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Category.assoc (piTen K U V n x.1), ιTensorObj_comp_tensorTotHom]
    dsimp only [tensorTotInv, tensorTotInvHom]
    rw [Category.assoc (piTen K U V n x.1),
      Category.assoc ((cechBiAddIso K U V hU hV x.1.1 x.1.2).hom),
      HomologicalComplex₂.ι_totalDesc, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext; intro p q hpq; change p + q = n at hpq
    dsimp only [tensorTotInv, tensorTotInvHom]
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc, ιTensorObj_comp_tensorTotHom,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-- Isomorphism in `CochainComplex AddCommGrpCat.{u} ℕ` between `Č•(U, 𝒪_X) ⊗_K Č•(V, 𝒪_Y)` and
the total complex of the product Čech bicomplex `cechBi`. -/
def tensorIsoTot
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) :
    ((modGrp K).mapHomologicalComplex (.up ℕ)).obj (HomologicalComplex.tensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y))) ≅
      (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).total (.up ℕ) :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorIsoTotX K U V hU hV n).symm)
    (fun n j _ ↦ (tensorTotInv K U V hU hV).comm n j)).symm

theorem ι_tensorIsoTot_hom
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    {p q n : ℕ} (hpq : p + q = n) :
    (modGrp K).map (HomologicalComplex.ιTensorObj
        (cechAlgebraComplex U (structureAlgPresheaf K X))
        (cechAlgebraComplex V (structureAlgPresheaf K Y)) p q n hpq) ≫
      (tensorIsoTot K U V hU hV).hom.f n =
    (cechBiAddIso K U V hU hV p q).hom ≫
      (cechBi (fstCov K X Y U) (sndCov K X Y V) (prodAlgGrp K X Y)).ιTotal (.up ℕ) p q n hpq :=
  ιTensorObj_comp_tensorTotHom K U V hU hV p q n hpq

end

end TotalIso

section Compatibility

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)

lemma prodCover_le_prodCov (ab : ι × κ) :
    prodCover K U V ab ≤ prodCov (fstCov K X Y U) (sndCov K X Y V) ab := le_rfl

lemma prodCov_le_prodCover (ab : ι × κ) :
    prodCov (fstCov K X Y U) (sndCov K X Y V) ab ≤ prodCover K U V ab := le_rfl

private def prodCovToProdCover :
    FormalCoproduct.mk _ (prodCover K U V) ⟶
      FormalCoproduct.mk _ (prodCov (fstCov K X Y U) (sndCov K X Y V)) :=
  ⟨id, fun ab ↦ homOfLE (prodCover_le_prodCov K U V ab)⟩

private def prodCoverToProdCov :
    FormalCoproduct.mk _ (prodCov (fstCov K X Y U) (sndCov K X Y V)) ⟶
      FormalCoproduct.mk _ (prodCover K U V) :=
  ⟨id, fun ab ↦ homOfLE (prodCov_le_prodCover K U V ab)⟩

/-- Isomorphism between the Čech complex on `prodCov (fstCov U) (sndCov V)` and `prodCover U V`. -/
def cechProdCovIso :
    (cechComplexFunctor (prodCov (fstCov K X Y U) (sndCov K X Y V))).obj (prodAlgGrp K X Y) ≅
      (cechComplexFunctor (prodCover K U V)).obj (prodAlgGrp K X Y) where
  hom := cechComplexMap (prodAlgGrp K X Y) (prodCovToProdCover K U V)
  inv := cechComplexMap (prodAlgGrp K X Y) (prodCoverToProdCov K U V)
  hom_inv_id := by
    rw [← cechComplexMap_comp, show prodCoverToProdCov K U V ≫ prodCovToProdCover K U V = 𝟙 _ by
      ext1
      · rfl
      · exact Subsingleton.elim _ _]
    exact cechComplexMap_id _
  inv_hom_id := by
    rw [← cechComplexMap_comp, show prodCovToProdCover K U V ≫ prodCoverToProdCov K U V = 𝟙 _ by
      ext1
      · rfl
      · exact Subsingleton.elim _ _]
    exact cechComplexMap_id _

theorem cechProdCovIso_hom_f_π (n : ℕ) (c : Fin (n + 1) → ι × κ) :
    (cechProdCovIso K U V).hom.f n ≫
        (cechXIso (prodCover K U V) (prodAlgGrp K X Y) n).hom ≫ Pi.π _ c =
      (cechXIso (prodCov (fstCov K X Y U) (sndCov K X Y V)) (prodAlgGrp K X Y) n).hom ≫
        Pi.π _ c ≫ (prodAlgGrp K X Y).map
          (Limits.Pi.map fun m ↦ homOfLE (prodCover_le_prodCov K U V (c m))).op := by
  dsimp only [cechProdCovIso, prodCovToProdCover]
  erw [cechXIso_hom_π, cechComplexMap_f_π, cechXIso_hom_π_assoc]
  rfl

end Compatibility

end Lib.HilbertModularForms.Geometry.Crystalline
