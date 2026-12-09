module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamSheaf
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.ComplexShape.Signs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.DeRham.BaseChange

/-!
# Ordered Čech–de Rham Bicomplex and Algebraic de Rham Cohomology

For a scheme `X` over `Spec R` equipped with a finite ordered affine open cover `U : Fin N → X.Opens`
whose nonempty finite intersections are affine (automatic on separated schemes), constructs the
first-quadrant cohomological bicomplex `cechDeRhamBicomplex R X U` (`(p, q) ↦ ∏_{σ} Ω^q(U_σ)`
over strictly increasing `(p+1)`-tuples `σ`), its total complex `totalCechDeRham`, and algebraic
de Rham cohomology `DeRhamCohomology R X U k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Strictly increasing `(p + 1)`-tuples in `Fin N`, indexing the `p`-th column of the ordered
Čech–de Rham complex. -/
abbrev OrderedTuple (N p : ℕ) : Type :=
  {σ : Fin (p + 1) → Fin N // StrictMono σ}

/-- Intersection open `U_{σ(0)} ⊓ ... ⊓ U_{σ(p)}` attached to an ordered tuple `σ`. -/
def tupleOpen {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) {p : ℕ}
    (σ : OrderedTuple N p) : X.Opens :=
  Finset.univ.inf (fun i : Fin (p + 1) ↦ U (σ.1 i))

/-- Face map omitting the `i`-th index of an ordered `(p + 2)`-tuple. -/
def tupleFace {N p : ℕ} (σ : OrderedTuple N (p + 1)) (i : Fin (p + 2)) : OrderedTuple N p :=
  ⟨fun j ↦ σ.1 (i.succAbove j), σ.2.comp (Fin.strictMono_succAbove i)⟩

/-- `tupleOpen` on the `(p + 2)`-tuple `σ` is contained in `tupleOpen` on the face `tupleFace σ i`. -/
lemma tupleOpen_le_tupleFace {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) {p : ℕ}
    (σ : OrderedTuple N (p + 1)) (i : Fin (p + 2)) :
    tupleOpen U σ ≤ tupleOpen U (tupleFace σ i) := by
  refine Finset.le_inf fun j _ ↦ ?_
  exact Finset.inf_le (Finset.mem_univ (i.succAbove j))

/-- The `p`-th column cochain complex `∏_{σ} Ω•_{Γ(X, U_σ)/R}` of the ordered Čech–de Rham
bicomplex. -/
def cechDeRhamCol (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (p : ℕ) : CochainComplex (ModuleCat.{u} R) ℕ :=
  ∏ᶜ fun σ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U σ)

/-- The Čech coboundary morphism `cechDeRhamCol R X U p ⟶ cechDeRhamCol R X U (p + 1)` of
de Rham complexes. -/
def cechDeRhamDelta (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (p : ℕ) :
    cechDeRhamCol R X U p ⟶ cechDeRhamCol R X U (p + 1) :=
  Pi.lift fun σ ↦ ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    (Pi.π (fun τ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U τ)) (tupleFace σ i) ≫
      affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ i))

private def cechDeRhamπ (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) {p : ℕ} (σ : OrderedTuple N p) :
    cechDeRhamCol R X U p ⟶ affineDeRhamComplex R X (tupleOpen U σ) := Pi.π _ σ

private lemma cechDeRhamCol_hom_ext {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {N p : ℕ} (U : Fin N → X.Opens)
    {W : CochainComplex (ModuleCat.{u} R) ℕ} {f g : W ⟶ cechDeRhamCol R X U p}
    (h : ∀ σ : OrderedTuple N p, f ≫ cechDeRhamπ R X U σ = g ≫ cechDeRhamπ R X U σ) : f = g :=
  Pi.hom_ext _ _ h

@[reassoc]
private lemma cechDeRhamDelta_π (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) (p : ℕ)
    (σ : OrderedTuple N (p + 1)) :
    cechDeRhamDelta R X U p ≫ cechDeRhamπ R X U σ =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cechDeRhamπ R X U (tupleFace σ i) ≫
          affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ i)) := Pi.lift_comp_π _ _

private lemma tupleFace_tupleFace_of_lt {N p : ℕ} (σ : OrderedTuple N (p + 2))
    (i : Fin (p + 3)) (j : Fin (p + 2)) (hj : (j : ℕ) < (i : ℕ)) :
    tupleFace (tupleFace σ i) j =
      tupleFace (tupleFace σ j.castSucc) (i.pred (Fin.ne_of_gt (Nat.zero_lt_of_lt hj))) := by
  ext k; dsimp [tupleFace]
  rw [← Fin.succAbove_succAbove_succAbove_predAbove i j k,
    Fin.succAbove_of_castSucc_lt i j hj, Fin.predAbove_of_castSucc_lt j i hj]

private lemma pi_comp_affineDeRhamRestriction_congr {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {N p : ℕ} (U : Fin N → X.Opens)
    {W : X.Opens} {τ₁ τ₂ : OrderedTuple N p} (hτ : τ₁ = τ₂)
    (h₁ : W ≤ tupleOpen U τ₁) (h₂ : W ≤ tupleOpen U τ₂) :
    cechDeRhamπ R X U τ₁ ≫ affineDeRhamRestriction R X h₁ =
      cechDeRhamπ R X U τ₂ ≫ affineDeRhamRestriction R X h₂ := by subst hτ; rfl

theorem cechDeRhamDelta_comp (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) (p : ℕ) :
    cechDeRhamDelta R X U p ≫ cechDeRhamDelta R X U (p + 1) = 0 := by
  refine cechDeRhamCol_hom_ext U fun σ ↦ ?_
  rw [zero_comp, Category.assoc, cechDeRhamDelta_π, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, cechDeRhamDelta_π_assoc, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Category.assoc, ← affineDeRhamRestriction_comp, Finset.smul_sum,
    smul_smul]
  rw [← Finset.sum_product']
  let P := Fin (p + 3) × Fin (p + 2)
  let S : Finset P := Finset.univ.filter fun ij ↦ (ij.2 : ℕ) < (ij.1 : ℕ)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij ↦
    (ij.2.castSucc, ij.1.pred (Fin.ne_of_gt (Nat.zero_lt_of_lt (Finset.mem_filter.mp hij).2)))
  refine Finset.sum_bij φ ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [S, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castSucc, Fin.val_pred, not_lt] at hij ⊢; lia
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hj, hi⟩
    exact Prod.ext (Fin.pred_inj.mp hi) (Fin.castSucc_inj.mp hj)
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hij'
    refine ⟨(j'.succ, Fin.castLT i' (by lia)), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLT, Fin.val_succ]; lia
    · ext <;> simp [φ]
  · rintro ⟨i, j⟩ hij
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    dsimp only [φ]; rw [← neg_smul]; congr 1
    · have hi : (i : ℕ) = (i.pred (Fin.ne_of_gt (Nat.zero_lt_of_lt hij)) : ℕ) + 1 := by
        simp [Fin.val_pred]; lia
      have hpow : (-1 : ℤ) ^ (i : ℕ) =
          -((-1 : ℤ) ^ (i.pred (Fin.ne_of_gt (Nat.zero_lt_of_lt hij)) : ℕ)) := by
        conv_lhs => rw [hi, pow_succ]
        ring
      rw [hpow, Fin.val_castSucc]; ring
    · exact pi_comp_affineDeRhamRestriction_congr U (tupleFace_tupleFace_of_lt σ i j hij) _ _

/-- The first-quadrant ordered Čech–de Rham bicomplex of `X` over `Spec R` for cover `U`. -/
def cechDeRhamBicomplex (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (cechDeRhamCol R X U) (cechDeRhamDelta R X U) (cechDeRhamDelta_comp R X U)

/-- The total ordered Čech–de Rham complex `Tot• Č(U, Ω•_{X/R})`. -/
def totalCechDeRham (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (cechDeRhamBicomplex R X U).total (ComplexShape.up ℕ)

/-- Degree-`k` algebraic de Rham cohomology `H^k_dR(X/R)` computed via the ordered Čech–de Rham
total complex of `U`. -/
def DeRhamCohomology (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (k : ℕ) : ModuleCat.{u} R :=
  (totalCechDeRham R X U).homology k

private def mapHomologicalComplexTotalIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasFiniteCoproducts C] [HasFiniteCoproducts D]
    (F : C ⥤ D) [F.Additive] (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (K.total (ComplexShape.up ℕ)) ≅
      HomologicalComplex₂.total
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ))
        (ComplexShape.up ℕ) := by
  let π := ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
  let FK : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  have hc (n : ℕ) : IsColimit (F.mapCocone (K.toGradedObject.cofanMapObj π n)) :=
    isColimitOfPreserves F (K.toGradedObject.isColimitCofanMapObj π n)
  let cocone (n : ℕ) : Cocone (Discrete.functor (K.toGradedObject.mapObjFun π n) ⋙ F) :=
    ⟨(HomologicalComplex₂.total FK (ComplexShape.up ℕ)).X n,
      Discrete.natTrans fun ⟨⟨p, q⟩, h⟩ ↦ HomologicalComplex₂.ιTotal FK (ComplexShape.up ℕ) p q n h⟩
  let isoX (n : ℕ) :
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (K.total (ComplexShape.up ℕ))).X n ≅
        (HomologicalComplex₂.total FK (ComplexShape.up ℕ)).X n :=
    { hom := (hc n).desc (cocone n)
      inv := HomologicalComplex₂.totalDesc FK fun p q h ↦
        F.map (K.ιTotal (ComplexShape.up ℕ) p q n h)
      hom_inv_id := by
        refine (hc n).hom_ext fun ⟨⟨p, q⟩, h⟩ ↦ ?_
        have h1 := (hc n).fac (cocone n) ⟨⟨p, q⟩, h⟩
        erw [Category.comp_id, ← Category.assoc, h1, HomologicalComplex₂.ι_totalDesc]; rfl
      inv_hom_id := by
        refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
        rw [Category.comp_id]
        exact (Category.assoc _ _ _).symm.trans
          (((HomologicalComplex₂.ι_totalDesc FK _ p q h) =≫ _).trans
            ((hc n).fac (cocone n) ⟨⟨p, q⟩, h⟩)) }
  refine HomologicalComplex.Hom.isoOfComponents isoX fun n m hnm ↦ ?_
  obtain rfl : n + 1 = m := hnm
  refine (hc n).hom_ext fun ⟨⟨p, q⟩, hpq⟩ ↦ ?_
  have hpq' : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) = n := hpq
  have hp1 : π (p + 1, q) = n + 1 := by simp [π] at hpq ⊢; omega
  have hq1 : π (p, q + 1) = n + 1 := by simp [π] at hpq ⊢; omega
  change (F.mapCocone (K.toGradedObject.cofanMapObj π n)).ι.app ⟨⟨p, q⟩, hpq⟩ ≫
      (isoX n).hom ≫ (HomologicalComplex₂.total FK (ComplexShape.up ℕ)).d n (n + 1) =
    F.map (K.ιTotal (ComplexShape.up ℕ) p q n hpq') ≫
      F.map ((K.total (ComplexShape.up ℕ)).d n (n + 1)) ≫ (isoX (n + 1)).hom
  have hfac₁ : (F.mapCocone (K.toGradedObject.cofanMapObj π n)).ι.app ⟨⟨p, q⟩, hpq⟩ ≫ (isoX n).hom =
      HomologicalComplex₂.ιTotal FK (ComplexShape.up ℕ) p q n hpq' := (hc n).fac (cocone n) ⟨⟨p, q⟩, hpq⟩
  have hfac_p : F.map (K.ιTotal (ComplexShape.up ℕ) (p + 1) q (n + 1) hp1) ≫ (isoX (n + 1)).hom =
      HomologicalComplex₂.ιTotal FK (ComplexShape.up ℕ) (p + 1) q (n + 1) hp1 :=
    (hc (n + 1)).fac (cocone (n + 1)) ⟨⟨p + 1, q⟩, hp1⟩
  have hfac_q : F.map (K.ιTotal (ComplexShape.up ℕ) p (q + 1) (n + 1) hq1) ≫ (isoX (n + 1)).hom =
      HomologicalComplex₂.ιTotal FK (ComplexShape.up ℕ) p (q + 1) (n + 1) hq1 :=
    (hc (n + 1)).fac (cocone (n + 1)) ⟨⟨p, q + 1⟩, hq1⟩
  rw [← Category.assoc, hfac₁, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁ FK (ComplexShape.up ℕ) n (n + 1) p q hpq',
    HomologicalComplex₂.ι_D₂ FK (ComplexShape.up ℕ) n (n + 1) p q hpq',
    HomologicalComplex₂.d₁_eq FK _ (ComplexShape.up_mk p (p + 1) rfl) q (n + 1) hp1,
    HomologicalComplex₂.d₂_eq FK _ p (ComplexShape.up_mk q (q + 1) rfl) (n + 1) hq1,
    ← Category.assoc, ← F.map_comp, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁ K (ComplexShape.up ℕ) n (n + 1) p q hpq',
    HomologicalComplex₂.ι_D₂ K (ComplexShape.up ℕ) n (n + 1) p q hpq',
    HomologicalComplex₂.d₁_eq K _ (ComplexShape.up_mk p (p + 1) rfl) q (n + 1) hp1,
    HomologicalComplex₂.d₂_eq K _ p (ComplexShape.up_mk q (q + 1) rfl) (n + 1) hq1,
    F.map_add, Preadditive.add_comp]
  simp only [Units.smul_def, F.map_zsmul, Preadditive.zsmul_comp, F.map_comp, Category.assoc,
    hfac_p, hfac_q]; rfl

private lemma tupleOpen_isAffineOpen {X : Scheme.{u}} {N p : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (σ : OrderedTuple N p) : IsAffineOpen (tupleOpen U σ) := by
  have hs : (Finset.univ.image σ.1).Nonempty := ⟨σ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  simpa [tupleOpen, Finset.inf_image, Function.comp_def] using hU _ hs

private lemma preimage_tupleOpen {X Y : Scheme.{u}} (g : Y ⟶ X) {N p : ℕ}
    (U : Fin N → X.Opens) (σ : OrderedTuple N p) :
    g ⁻¹ᵁ tupleOpen U σ = tupleOpen (fun i ↦ g ⁻¹ᵁ U i) σ := by ext x; simp [tupleOpen]

private def affineDeRhamBaseChangeIso (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (W : X.Opens) (hW : IsAffineOpen W) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex _).obj
        (affineDeRhamComplex R X W) ≅
      affineDeRhamComplex R' Y (g ⁻¹ᵁ W) :=
  let : Algebra R Γ(X, W) := sectionsAlgebraOver R X W
  let : Algebra R' Γ(Y, g ⁻¹ᵁ W) := sectionsAlgebraOver R' Y (g ⁻¹ᵁ W)
  let : Algebra Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ W) := ((g.app W).hom.comp (algebraMap R Γ(X, W))).toAlgebra
  have : IsScalarTower R Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' Γ(Y, g ⁻¹ᵁ W) :=
    AlgebraicGeometry.Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
  have : Algebra.IsPushout R R' Γ(X, W) Γ(Y, g ⁻¹ᵁ W) :=
    AlgebraicGeometry.Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW
  TauCeti.DeRham.complexBaseChangeIso R R' Γ(X, W) Γ(Y, g ⁻¹ᵁ W)

open scoped ChangeOfRings in
private lemma affineDeRhamBaseChangeIso_naturality (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {V W : X.Opens} (hVW : V ≤ W) (hW : IsAffineOpen W) (hV : IsAffineOpen V) :
    (affineDeRhamBaseChangeIso R R' H W hW).hom ≫
        affineDeRhamRestriction R' Y ((TopologicalSpace.Opens.map g.base).monotone hVW) =
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex _).map
          (affineDeRhamRestriction R X hVW) ≫
        (affineDeRhamBaseChangeIso R R' H V hV).hom := by
  ext q : 1
  let : Algebra R Γ(X, W) := sectionsAlgebraOver R X W; let : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  let : Algebra R' Γ(Y, g ⁻¹ᵁ W) := sectionsAlgebraOver R' Y _; let : Algebra R' Γ(Y, g ⁻¹ᵁ V) := sectionsAlgebraOver R' Y _
  let : Algebra Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra; let : Algebra Γ(X, V) Γ(Y, g ⁻¹ᵁ V) := (g.app V).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ W) := ((g.app W).hom.comp (algebraMap R Γ(X, W))).toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ V) := ((g.app V).hom.comp (algebraMap R Γ(X, V))).toAlgebra
  have : IsScalarTower R Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have : IsScalarTower R Γ(X, V) Γ(Y, g ⁻¹ᵁ V) := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' Γ(Y, g ⁻¹ᵁ W) := AlgebraicGeometry.Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
  have : IsScalarTower R R' Γ(Y, g ⁻¹ᵁ V) := AlgebraicGeometry.Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g V H.toCommSq
  have : Algebra.IsPushout R R' Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := AlgebraicGeometry.Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW
  have : Algebra.IsPushout R R' Γ(X, V) Γ(Y, g ⁻¹ᵁ V) := AlgebraicGeometry.Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hV
  let : Module R ((affineDeRhamComplex R' Y (g ⁻¹ᵁ V)).X q) := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' ((affineDeRhamComplex R' Y (g ⁻¹ᵁ V)).X q) := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [← cancel_epi (ModuleCat.extendScalarsAlgebraMapIso ((affineDeRhamComplex R X W).X q)).inv]
  refine ModuleCat.hom_ext (TauCeti.DeRham.baseChange_forms_hom_ext fun c v ↦ ?_)
  have hnat (x : Γ(X, W)) : sectionsResAlgHom R' Y ((TopologicalSpace.Opens.map g.base).monotone hVW)
      ((g.app W).hom x) = (g.app V).hom (sectionsResAlgHom R X hVW x) :=
    (congrArg (fun φ : CommRingCat.of Γ(X, W) ⟶ _ ↦ φ.hom x) (g.c.naturality (homOfLE hVW).op)).symm
  have h1 : ((affineDeRhamBaseChangeIso R R' H W hW).hom.f q).hom
      ((1 : R') ⊗ₜ[R, algebraMap R R'] TauCeti.DeRham.elementary R c v) =
      TauCeti.DeRham.elementary R' ((g.app W).hom c) ((g.app W).hom ∘ v) :=
    (TauCeti.DeRham.complexBaseChangeIso_hom_f_tmul R R' Γ(X, W) Γ(Y, g ⁻¹ᵁ W) q (1 : R')
      (TauCeti.DeRham.elementary R c v)).trans (by simp; rfl)
  have h2 : (ModuleCat.extendScalars (algebraMap R R')).map ((affineDeRhamRestriction R X hVW).f q)
      ((1 : R') ⊗ₜ[R, algebraMap R R'] TauCeti.DeRham.elementary R c v) =
      (1 : R') ⊗ₜ[R, algebraMap R R'] TauCeti.DeRham.elementary R
        (sectionsResAlgHom R X hVW c) (sectionsResAlgHom R X hVW ∘ v) :=
    (ModuleCat.ExtendScalars.map_tmul (algebraMap R R') _ (1 : R') _).trans (congrArg _
      ((TauCeti.DeRham.complexMap_f_apply (sectionsResAlgHom R X hVW) q _).trans
        (TauCeti.DeRham.pullback_elementary (sectionsResAlgHom R X hVW) c v)))
  have h3 : ((affineDeRhamBaseChangeIso R R' H V hV).hom.f q).hom
      ((1 : R') ⊗ₜ[R, algebraMap R R'] TauCeti.DeRham.elementary R
        (sectionsResAlgHom R X hVW c) (sectionsResAlgHom R X hVW ∘ v)) =
      TauCeti.DeRham.elementary R' ((g.app V).hom (sectionsResAlgHom R X hVW c))
        ((g.app V).hom ∘ sectionsResAlgHom R X hVW ∘ v) :=
    (TauCeti.DeRham.complexBaseChangeIso_hom_f_tmul R R' Γ(X, V) Γ(Y, g ⁻¹ᵁ V) q (1 : R') _).trans (by simp; rfl)
  have h0 : (ModuleCat.extendScalarsAlgebraMapIso ((affineDeRhamComplex R X W).X q)).inv
      ((1 : R') ⊗ₜ[R] TauCeti.DeRham.elementary R c v) =
      (1 : R') ⊗ₜ[R, algebraMap R R'] TauCeti.DeRham.elementary R c v :=
    ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _
  change ((affineDeRhamRestriction R' Y ((TopologicalSpace.Opens.map g.base).monotone hVW)).f q).hom
      (((affineDeRhamBaseChangeIso R R' H W hW).hom.f q).hom
        ((ModuleCat.extendScalarsAlgebraMapIso ((affineDeRhamComplex R X W).X q)).inv
          ((1 : R') ⊗ₜ[R] TauCeti.DeRham.elementary R c v))) =
    ((affineDeRhamBaseChangeIso R R' H V hV).hom.f q).hom
      ((ModuleCat.extendScalars (algebraMap R R')).map ((affineDeRhamRestriction R X hVW).f q)
        ((ModuleCat.extendScalarsAlgebraMapIso ((affineDeRhamComplex R X W).X q)).inv
          ((1 : R') ⊗ₜ[R] TauCeti.DeRham.elementary R c v)))
  erw [h0, h1, h2, h3]
  exact (TauCeti.DeRham.complexMap_f_apply _ q _).trans ((TauCeti.DeRham.pullback_elementary _ _ _).trans
    (by congr 1; exacts [hnat c, funext fun i ↦ hnat (v i)]))

/-- Arbitrary base change of the Čech–de Rham total complex along `R → R'` on `Y = X ×_{Spec R} Spec R'`:
when finite nonempty intersections of `U` are affine, `R' ⊗_R Tot(Č(U, Ω•_{X/R})) ≅ Tot(Č(g⁻¹ U, Ω•_{Y/R'}))`. -/
theorem nonempty_totalCechDeRham_baseChange_iso (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) :
    Nonempty (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        _).obj (totalCechDeRham R X U) ≅
      totalCechDeRham R' Y (fun i ↦ g ⁻¹ᵁ U i)) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  let MF := F.mapHomologicalComplex (ComplexShape.up ℕ)
  have : MF.Additive := inferInstanceAs (((ModuleCat.extendScalars.{u, u, u}
    (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℕ)).Additive)
  let U' : Fin N → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let resEq {p : ℕ} (σ : OrderedTuple N p) :
      affineDeRhamComplex R' Y (g ⁻¹ᵁ tupleOpen U σ) ≅ affineDeRhamComplex R' Y (tupleOpen U' σ) :=
    { hom := affineDeRhamRestriction R' Y (le_of_eq (preimage_tupleOpen g U σ).symm)
      inv := affineDeRhamRestriction R' Y (le_of_eq (preimage_tupleOpen g U σ))
      hom_inv_id := by rw [← affineDeRhamRestriction_comp, affineDeRhamRestriction_id]
      inv_hom_id := by rw [← affineDeRhamRestriction_comp, affineDeRhamRestriction_id] }
  let e {p : ℕ} (σ : OrderedTuple N p) :=
    affineDeRhamBaseChangeIso R R' H (tupleOpen U σ) (tupleOpen_isAffineOpen U hU σ) ≪≫ resEq σ
  let colIso (p : ℕ) : MF.obj (cechDeRhamCol R X U p) ≅ cechDeRhamCol R' Y U' p :=
    let f : OrderedTuple N p → CochainComplex (ModuleCat.{u} R) ℕ :=
      fun σ ↦ affineDeRhamComplex R X (tupleOpen U σ)
    let hc := isLimitOfPreserves MF (productIsProduct f)
    let cone : Cone (Discrete.functor f ⋙ MF) :=
      ⟨cechDeRhamCol R' Y U' p, Discrete.natTrans fun ⟨σ⟩ ↦ cechDeRhamπ R' Y U' σ ≫ (e σ).inv⟩
    { hom := Pi.lift fun σ ↦ MF.map (cechDeRhamπ R X U σ) ≫ (e σ).hom
      inv := hc.lift cone
      hom_inv_id := by
        refine hc.hom_ext fun ⟨σ⟩ ↦ ?_
        have hfac := hc.fac cone ⟨σ⟩
        erw [Category.id_comp, Category.assoc, hfac, ← Category.assoc, Pi.lift_comp_π,
          Category.assoc, (e σ).hom_inv_id, Category.comp_id]; rfl
      inv_hom_id := by
        refine cechDeRhamCol_hom_ext U' fun σ ↦ ?_
        have hfac : hc.lift cone ≫ MF.map (cechDeRhamπ R X U σ) =
            cechDeRhamπ R' Y U' σ ≫ (e σ).inv := hc.fac cone ⟨σ⟩
        have hl : (Pi.lift fun τ ↦ MF.map (cechDeRhamπ R X U τ) ≫ (e τ).hom) ≫
            cechDeRhamπ R' Y U' σ = MF.map (cechDeRhamπ R X U σ) ≫ (e σ).hom := Pi.lift_comp_π _ σ
        erw [Category.id_comp, Category.assoc, hl, reassoc_of% hfac, (e σ).inv_hom_id,
          Category.comp_id] }
  have colIso_comm (p : ℕ) : (colIso p).hom ≫ cechDeRhamDelta R' Y U' p =
      MF.map (cechDeRhamDelta R X U p) ≫ (colIso (p + 1)).hom := by
    refine cechDeRhamCol_hom_ext U' fun σ ↦ ?_
    have hπ {q : ℕ} (τ : OrderedTuple N q) : (colIso q).hom ≫ cechDeRhamπ R' Y U' τ =
        MF.map (cechDeRhamπ R X U τ) ≫ (e τ).hom := by
      dsimp only [colIso, cechDeRhamπ]; exact Pi.lift_comp_π _ τ
    rw [Category.assoc, cechDeRhamDelta_π, Preadditive.comp_sum, Category.assoc, hπ σ,
      ← MF.map_comp_assoc, cechDeRhamDelta_π, MF.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.comp_zsmul, MF.map_zsmul, Preadditive.zsmul_comp, ← Category.assoc, hπ]
    congr 1; rw [MF.map_comp]; simp only [Category.assoc]; congr 1
    have hres : (resEq (tupleFace σ i)).hom ≫
        affineDeRhamRestriction R' Y (tupleOpen_le_tupleFace U' σ i) =
        affineDeRhamRestriction R' Y ((TopologicalSpace.Opens.map g.base).monotone
          (tupleOpen_le_tupleFace U σ i)) ≫ (resEq σ).hom := by
      simp only [resEq, ← affineDeRhamRestriction_comp]
    dsimp only [e]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hres, ← Category.assoc,
      affineDeRhamBaseChangeIso_naturality R R' H (tupleOpen_le_tupleFace U σ i)
        (tupleOpen_isAffineOpen U hU (tupleFace σ i)) (tupleOpen_isAffineOpen U hU σ),
      Category.assoc]
  let bicomplexIso : (MF.mapHomologicalComplex (ComplexShape.up ℕ)).obj (cechDeRhamBicomplex R X U) ≅
      cechDeRhamBicomplex R' Y U' :=
    HomologicalComplex.Hom.isoOfComponents colIso fun p q hpq ↦ by
      obtain rfl : p + 1 = q := hpq
      rw [Functor.mapHomologicalComplex_obj_d]
      dsimp only [cechDeRhamBicomplex]; rw [CochainComplex.of_d, CochainComplex.of_d]; exact colIso_comm p
  exact ⟨mapHomologicalComplexTotalIso F (cechDeRhamBicomplex R X U) ≪≫
    HomologicalComplex₂.total.mapIso bicomplexIso (ComplexShape.up ℕ)⟩

end Lib.HilbertModularForms.Geometry.Crystalline
