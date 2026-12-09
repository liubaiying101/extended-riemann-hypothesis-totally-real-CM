module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondAlgebraicity
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Complex Function-Field Evaluation and Finite-Dimensionality Criterion

Provides:
- `dominantFunctionFieldMap π : Y.functionField ⟶ X.functionField` for any dominant morphism
  `π : X ⟶ Y` between irreducible schemes, with `germToFunctionField_comp_dominantFunctionFieldMap`,
  `dominantFunctionFieldMap_id`, `dominantFunctionFieldMap_comp`, and
  `specMap_dominantFunctionFieldMap_comp_fromSpecStalk`;
- `evalFunctionFieldHom pt hdense hW_aff hW_pt : X.functionField →+* ℂ` for an integral scheme `X`
  with a dense complex point `pt : Spec ℂ ⟶ X` landing in an affine open `W`, agreeing with
  `evalAtComplexPoint pt hW'` on every open `W'` containing `pt`;
- `finiteDimensional_functionField_of_algebraic_eval`: if `π : U ⟶ Z` is a dominant morphism of
  integral schemes over `Spec R` (`LocallyOfFiniteType sU`), and `pt_U : Spec ℂ ⟶ U` is dense and
  lands in an affine open `W` whose sections evaluate algebraically over `K(Z)`, then
  `FiniteDimensional Z.functionField U.functionField`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits
open New New.PointFn New.Variety
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section DominantFunctionField

universe u

/-- A dominant morphism between irreducible schemes sends the generic point to the generic point. -/
theorem genericPoint_map_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (π : X ⟶ Y) [IsDominant π] :
    π (genericPoint X) = genericPoint Y := by
  refine ((genericPoint_spec Y).eq ?_).symm
  rw [isGenericPoint_def, ← Set.univ_subset_iff, ← π.denseRange.closure_range]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, rfl⟩
  exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map π.continuous)

/-- The field homomorphism `K(Y) ⟶ K(X)` induced by a dominant morphism `π : X ⟶ Y` between
irreducible schemes. -/
def dominantFunctionFieldMap {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (π : X ⟶ Y) [IsDominant π] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (show π (genericPoint X) ⤳ genericPoint Y by
    rw [genericPoint_map_of_isDominant π]) ≫ π.stalkMap (genericPoint X)

lemma germToFunctionField_comp_dominantFunctionFieldMap {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y] (π : X ⟶ Y) [IsDominant π]
    (U : Y.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U : X.Opens)] :
    Y.germToFunctionField U ≫ dominantFunctionFieldMap π =
      π.app U ≫ X.germToFunctionField (π ⁻¹ᵁ U) := by
  rw [dominantFunctionFieldMap, Scheme.germToFunctionField, ← Category.assoc,
    Y.presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

lemma dominantFunctionFieldMap_id (X : Scheme.{u}) [IrreducibleSpace X] :
    dominantFunctionFieldMap (𝟙 X) = 𝟙 X.functionField := by
  simp [dominantFunctionFieldMap, TopCat.Presheaf.stalkSpecializes_refl]

lemma dominantFunctionFieldMap_comp {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] [IrreducibleSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant f] [IsDominant g] :
    dominantFunctionFieldMap (f ≫ g) =
      dominantFunctionFieldMap g ≫ dominantFunctionFieldMap f := by
  refine Z.presheaf.stalk_hom_ext fun U hU ↦ ?_
  have : Nonempty U := ⟨⟨genericPoint Z, hU⟩⟩
  have hU_g : genericPoint Y ∈ g ⁻¹ᵁ U := by
    change g (genericPoint Y) ∈ U; rwa [genericPoint_map_of_isDominant g]
  have : Nonempty (g ⁻¹ᵁ U : Y.Opens) := ⟨⟨genericPoint Y, hU_g⟩⟩
  have hU_fg : genericPoint X ∈ (f ≫ g) ⁻¹ᵁ U := by
    change (f ≫ g) (genericPoint X) ∈ U; rwa [genericPoint_map_of_isDominant (f ≫ g)]
  have : Nonempty ((f ≫ g) ⁻¹ᵁ U : X.Opens) := ⟨⟨genericPoint X, hU_fg⟩⟩
  change Z.germToFunctionField U ≫ dominantFunctionFieldMap (f ≫ g) =
    Z.germToFunctionField U ≫ (dominantFunctionFieldMap g ≫ dominantFunctionFieldMap f)
  rw [germToFunctionField_comp_dominantFunctionFieldMap (f ≫ g) U,
    ← Category.assoc, germToFunctionField_comp_dominantFunctionFieldMap g U,
    Category.assoc, germToFunctionField_comp_dominantFunctionFieldMap f (g ⁻¹ᵁ U),
    ← Category.assoc, Scheme.Hom.comp_app]
  rfl

lemma specMap_dominantFunctionFieldMap_comp_fromSpecStalk {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y] (π : X ⟶ Y) [IsDominant π] :
    Spec.map (dominantFunctionFieldMap π) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ π := by
  rw [dominantFunctionFieldMap, Spec.map_comp, Category.assoc,
    Y.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

end DominantFunctionField

section ComplexEvalHelpers

/-- Subfield of `ℂ` consisting of all elements algebraic over a subfield `K ≤ ℂ`. -/
def algebraicSubfield (K : Subfield ℂ) : Subfield ℂ where
  carrier := {z : ℂ | IsAlgebraic K z}
  mul_mem' hx hy := IsAlgebraic.mul hx hy
  one_mem' := isAlgebraic_algebraMap (1 : K)
  add_mem' hx hy := IsAlgebraic.add hx hy
  zero_mem' := isAlgebraic_algebraMap (0 : K)
  neg_mem' hx := IsAlgebraic.neg hx
  inv_mem' _ hx := IsAlgebraic.inv hx

theorem isAlgebraic_of_isIntegral_over_algebraic {K : Subfield ℂ} {A : Type*} [CommRing A]
    (f : A →+* ℂ) (hf : ∀ a : A, IsAlgebraic K (f a)) {z : ℂ}
    (hz : ∃ p : Polynomial A, p.Monic ∧ Polynomial.eval₂ f z p = 0) : IsAlgebraic K z := by
  let L := algebraicSubfield K
  have hK_le : K ≤ L := fun x hx ↦ isAlgebraic_algebraMap (⟨x, hx⟩ : K)
  let fL : A →+* L := f.codRestrict L.toSubring hf
  obtain ⟨p, hp_mon, hp_ev⟩ := hz
  have hz_L : IsAlgebraic L z := by
    refine ⟨p.map fL, (hp_mon.map fL).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp_ev
  let : Algebra K L := (Subfield.inclusion hK_le).toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K L := ⟨fun x ↦ by
    obtain ⟨q, hq0, hq⟩ := x.2
    refine ⟨q, hq0, Subtype.ext ?_⟩
    change ((algebraMap L ℂ) (Polynomial.aeval x q)) = 0
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq K L ℂ]
    exact hq⟩
  let M := IntermediateField.adjoin L ({z} : Set ℂ)
  have : FiniteDimensional L M := IntermediateField.adjoin.finiteDimensional hz_L.isIntegral
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.of_finite L M
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K L M
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic
    (R := K) (⟨z, IntermediateField.mem_adjoin_simple_self L z⟩ : M)
  refine ⟨q, hq0, ?_⟩
  have hval : (algebraMap M ℂ) (Polynomial.aeval (⟨z, IntermediateField.mem_adjoin_simple_self L z⟩ : M) q) = 0 := by
    rw [hq, map_zero]
  have : IsScalarTower K M ℂ := IsScalarTower.of_algebraMap_eq' rfl
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at hval
  simpa [Polynomial.aeval_def, ← IsScalarTower.algebraMap_eq K M ℂ] using hval

theorem eq_zero_of_evalAtComplexPoint_zero_of_dense {Y : Scheme.{0}} [IsReduced Y]
    {η : Spec (.of ℂ) ⟶ Y} (hη : IsDenseFamily fun _ : Unit ↦ η) {U : Y.Opens}
    (hU : LandsIn η U) {s : Γ(Y, U)} (hs : evalAtComplexPoint η hU s = 0) : s = 0 := by
  have hsep : IsSeparatingFamily fun _ : Unit ↦ η := ⟨inferInstance, hη⟩
  refine Y.sheaf.eq_of_locally_eq' (fun V : {V : Y.Opens // IsAffineOpen V ∧ V ≤ U} ↦ V.1) U
    (fun V ↦ homOfLE V.2.2) (fun x hx ↦ by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hxV⟩) s 0 fun V ↦ ?_
  have hV_l : LandsIn V.2.1.fromSpec V.1 := by simpa using landsIn_fromSpec V.2.1 (𝟙 _)
  have h_ext := hsep.pointFn_ext (isRegularOn_ofSection s) (isRegularOn_ofSection (0 : Γ(Y, U)))
    (fun _ _ ↦ by
      change evalAtComplexPoint η hU s = ofSection (0 : Γ(Y, U)) (.of ℂ) η
      rw [hs, ofSection_eq hU, map_zero]) Γ(Y, V.1) V.2.1.fromSpec (hV_l.mono V.2.2)
  have hev (r : Γ(Y, U)) :
      ofSection r Γ(Y, V.1) V.2.1.fromSpec = Y.presheaf.map (homOfLE V.2.2).op r := by
    rw [← ofSection_map (s := r) (homOfLE V.2.2).op hV_l]
    simpa using ofSection_map_fromSpec V.2.1 (Y.presheaf.map (homOfLE V.2.2).op r) (𝟙 Γ(Y, V.1))
  change Y.presheaf.map (homOfLE V.2.2).op s = Y.presheaf.map (homOfLE V.2.2).op 0
  rwa [hev, hev] at h_ext

theorem isAlgebraic_of_ringHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ι : L →+* ℂ) {x : L}
    (hx : IsAlgebraic (ι.comp (algebraMap K L)).fieldRange (ι x)) : IsAlgebraic K x := by
  let φ : K →+* ℂ := ι.comp (algebraMap K L)
  let eK : K ≃+* φ.fieldRange := RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun a b hab ↦ φ.injective (congrArg Subtype.val hab),
      fun ⟨y, hy⟩ ↦ by rcases hy with ⟨a, rfl⟩; exact ⟨a, rfl⟩⟩
  obtain ⟨p, hp0, hp_ev⟩ := hx
  let q : Polynomial K := p.map eK.symm.toRingHom
  refine ⟨q, (Polynomial.map_ne_zero_iff eK.symm.injective).mpr hp0, ι.injective ?_⟩
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : ι.comp (algebraMap K L) = (algebraMap φ.fieldRange ℂ).comp eK.toRingHom := by
    ext a; rfl
  rw [hcomp]
  have hq_map : q.map eK.toRingHom = p := by simp [q, Polynomial.map_map]
  rw [← Polynomial.eval₂_map, hq_map]
  simpa [Polynomial.aeval_def] using hp_ev

/-- Canonical embedding `K(X) →+* ℂ` induced by a dense complex point `pt : Spec ℂ ⟶ X` landing in
an affine open `W`. -/
def evalFunctionFieldHom {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (pt : Spec (.of ℂ) ⟶ X) (hdense : IsDenseFamily fun _ : Unit ↦ pt)
    {W : X.Opens} (hW_aff : IsAffineOpen W) (hW_pt : LandsIn pt W) : X.functionField →+* ℂ :=
  haveI : Nonempty W := ⟨⟨pt (IsLocalRing.closedPoint ℂ), hW_pt trivial⟩⟩
  haveI : IsFractionRing Γ(X, W) X.functionField := functionField_isFractionRing_of_isAffineOpen X W hW_aff
  have hev_inj : Function.Injective (evalAtComplexPoint pt hW_pt) :=
    (injective_iff_map_eq_zero _).mpr fun _ hs ↦
      eq_zero_of_evalAtComplexPoint_zero_of_dense hdense hW_pt hs
  IsLocalization.lift (M := nonZeroDivisors Γ(X, W)) (g := evalAtComplexPoint pt hW_pt) fun y ↦
    (hev_inj.ne_iff.mpr (nonZeroDivisors.ne_zero y.2) |>.trans_eq (map_zero _)).isUnit

lemma evalFunctionFieldHom_germ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (pt : Spec (.of ℂ) ⟶ X) (hdense : IsDenseFamily fun _ : Unit ↦ pt)
    {W : X.Opens} (hW_aff : IsAffineOpen W) (hW_pt : LandsIn pt W) [Nonempty W]
    (s : Γ(X, W)) :
    evalFunctionFieldHom pt hdense hW_aff hW_pt (X.germToFunctionField W s) =
      evalAtComplexPoint pt hW_pt s := by
  have : IsFractionRing Γ(X, W) X.functionField := functionField_isFractionRing_of_isAffineOpen X W hW_aff
  exact IsLocalization.lift_eq _ s

lemma evalFunctionFieldHom_germ_open {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (pt : Spec (.of ℂ) ⟶ X) (hdense : IsDenseFamily fun _ : Unit ↦ pt)
    {W : X.Opens} (hW_aff : IsAffineOpen W) (hW_pt : LandsIn pt W)
    {W' : X.Opens} (hW'_pt : LandsIn pt W') [Nonempty W'] (s : Γ(X, W')) :
    evalFunctionFieldHom pt hdense hW_aff hW_pt (X.germToFunctionField W' s) =
      evalAtComplexPoint pt hW'_pt s := by
  have : Nonempty W := ⟨⟨pt (IsLocalRing.closedPoint ℂ), hW_pt trivial⟩⟩
  obtain ⟨U₁, -, hU₁_mem, hU₁_le⟩ := exists_isAffineOpen_mem_and_subset
    (U := W ⊓ W') ⟨hW_pt trivial, hW'_pt trivial⟩
  obtain ⟨r, hr_le, hr_mem⟩ := hW_aff.exists_basicOpen_le
    (V := U₁) ⟨pt (IsLocalRing.closedPoint ℂ), hU₁_mem⟩ (hW_pt trivial)
  have hbasic_W : X.basicOpen r ≤ W := hr_le.trans (hU₁_le.trans inf_le_left)
  have hbasic_W' : X.basicOpen r ≤ W' := hr_le.trans (hU₁_le.trans inf_le_right)
  have hbasic_pt : LandsIn pt (X.basicOpen r) := fun z _ ↦ by
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
  have : Nonempty (X.basicOpen r) := ⟨⟨pt (IsLocalRing.closedPoint ℂ), hbasic_pt trivial⟩⟩
  have hloc := hW_aff.isLocalization_basicOpen r
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r)
    (X.presheaf.map (homOfLE hbasic_W').op s)
  have ha' : X.presheaf.map (homOfLE hbasic_W').op s * X.presheaf.map (homOfLE hbasic_W).op (r ^ n) =
      X.presheaf.map (homOfLE hbasic_W).op a := ha
  have hgerma : X.germToFunctionField W' s * X.germToFunctionField W (r ^ n) =
      X.germToFunctionField W a := by
    have hg1 := ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE hbasic_W')
      (genericPoint X) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) s
    have hg2 := ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE hbasic_W)
      (genericPoint X) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) (r ^ n)
    have hg3 := ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE hbasic_W)
      (genericPoint X) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) a
    change X.germToFunctionField W' s * X.germToFunctionField W (r ^ n) = X.germToFunctionField W a
    rw [← hg1, ← hg2, ← hg3]
    simp only [ConcreteCategory.comp_apply]
    rw [← map_mul]
    exact congrArg (X.germToFunctionField (X.basicOpen r)) ha'
  have hr_ne : evalAtComplexPoint pt hW_pt r ≠ 0 :=
    ((landsIn_basicOpen hW_pt r).1 hbasic_pt).ne_zero
  have heval_a : evalAtComplexPoint pt hW'_pt s * evalAtComplexPoint pt hW_pt (r ^ n) =
      evalAtComplexPoint pt hW_pt a := by
    have h1 := congrArg (ofSection · (.of ℂ) pt) ha'
    rw [ofSection_eq hbasic_pt, map_mul, ← ofSection_eq hbasic_pt, ← ofSection_eq hbasic_pt,
      ofSection_map _ _ hbasic_pt, ofSection_map _ _ hbasic_pt, ofSection_map _ _ hbasic_pt] at h1
    exact h1
  have hι_a := congrArg (evalFunctionFieldHom pt hdense hW_aff hW_pt) hgerma
  rw [map_mul, evalFunctionFieldHom_germ, evalFunctionFieldHom_germ, ← heval_a] at hι_a
  exact mul_right_cancel₀ (by rw [map_pow]; exact pow_ne_zero n hr_ne) hι_a

/-- **Finite-Dimensionality Criterion:** if `π : U ⟶ Z` is a dominant morphism of integral schemes
over `Spec R` (`LocallyOfFiniteType sU`), and `pt_U : Spec ℂ ⟶ U` is dense, lands in an affine open
`W ⊆ U`, and every section on `W` evaluates algebraically over `K(Z)`, then `K(U) / K(Z)` is
finite-dimensional. -/
theorem finiteDimensional_functionField_of_algebraic_eval
    {R : Type} [CommRing R]
    {U Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Z]
    (sU : U ⟶ Spec (.of R)) [LocallyOfFiniteType sU] (sZ : Z ⟶ Spec (.of R))
    (π : U ⟶ Z) [IsDominant π] (hπ_base : π ≫ sZ = sU)
    (pt_U : Spec (.of ℂ) ⟶ U) (hdense : IsDenseFamily fun _ : Unit ↦ pt_U)
    {W : U.Opens} (hW_aff : IsAffineOpen W) (hW_pt : LandsIn pt_U W)
    (hW_alg : ∀ s : Γ(U, W), IsAlgebraic
      ((evalFunctionFieldHom pt_U hdense hW_aff hW_pt).comp
        (dominantFunctionFieldMap π).hom).fieldRange (evalAtComplexPoint pt_U hW_pt s)) :
    letI : Algebra Z.functionField U.functionField := (dominantFunctionFieldMap π).hom.toAlgebra
    FiniteDimensional Z.functionField U.functionField := by
  classical
  let : Algebra Z.functionField U.functionField := (dominantFunctionFieldMap π).hom.toAlgebra
  have : Nonempty W := ⟨⟨pt_U (IsLocalRing.closedPoint ℂ), hW_pt trivial⟩⟩
  have : IsFractionRing Γ(U, W) U.functionField :=
    functionField_isFractionRing_of_isAffineOpen U W hW_aff
  let ι_U := evalFunctionFieldHom pt_U hdense hW_aff hW_pt
  let : Algebra R Γ(U, W) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ sU.appLE ⊤ W (fun _ _ ↦ trivial)).hom.toAlgebra
  have hFT : Algebra.FiniteType R Γ(U, W) :=
    RingHom.finiteType_algebraMap.mp (sU.finiteType_ΓSpecIso_inv_comp_appLE hW_aff)
  obtain ⟨S, hS⟩ := hFT
  let T : Finset U.functionField := S.image (U.germToFunctionField W)
  let L_adj := IntermediateField.adjoin Z.functionField (T : Set U.functionField)
  have hT_int : ∀ x ∈ (T : Set U.functionField), IsIntegral Z.functionField x := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    refine isAlgebraic_iff_isIntegral.mp (isAlgebraic_of_ringHom_injective ι_U ?_)
    rw [evalFunctionFieldHom_germ]; exact hW_alg a
  have hfin_adj : FiniteDimensional Z.functionField L_adj :=
    IntermediateField.finiteDimensional_adjoin hT_int
  have htop_adj : L_adj = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors Γ(U, W)) x
    have hmem_W (u : Γ(U, W)) : U.germToFunctionField W u ∈ L_adj := by
      have hu : u ∈ Algebra.adjoin R (S : Set Γ(U, W)) := hS ▸ trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
      · intro s hs
        exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      · intro r
        have hcomp_R : U.germToFunctionField W (algebraMap R Γ(U, W) r) =
            dominantFunctionFieldMap π
              (Z.germToFunctionField ⊤ (sZ.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) := by
          apply ι_U.injective
          have htop_U : LandsIn pt_U (π ⁻¹ᵁ ⊤) := fun _ _ ↦ trivial
          have : Nonempty (π ⁻¹ᵁ ⊤ : U.Opens) := ⟨⟨pt_U (IsLocalRing.closedPoint ℂ), trivial⟩⟩
          rw [evalFunctionFieldHom_germ, ← ConcreteCategory.comp_apply,
            germToFunctionField_comp_dominantFunctionFieldMap, ConcreteCategory.comp_apply,
            evalFunctionFieldHom_germ_open pt_U hdense hW_aff hW_pt htop_U]
          change ofSection (sU.appLE ⊤ W (fun _ _ ↦ trivial) ((Scheme.ΓSpecIso (.of R)).inv r))
              (.of ℂ) pt_U =
            ofSection (π.app ⊤ (sZ.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) (.of ℂ) pt_U
          rw [ofSection_appLE sU (U := ⊤) (W := W) (fun _ _ ↦ trivial) _ hW_pt,
            Scheme.Hom.app_eq_appLE, ofSection_appLE π le_rfl _ htop_U,
            ofSection_appTop, Category.assoc, hπ_base]
        rw [hcomp_R]; exact L_adj.algebraMap_mem _
      · intro u₁ u₂ _ _ h₁ h₂; simpa [map_add] using L_adj.add_mem h₁ h₂
      · intro u₁ u₂ _ _ h₁ h₂; simpa [map_mul] using L_adj.mul_mem h₁ h₂
    have hb_ne : U.germToFunctionField W b ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hb <|
        eq_zero_of_evalAtComplexPoint_zero_of_dense hdense hW_pt <| by
          rw [← evalFunctionFieldHom_germ pt_U hdense hW_aff hW_pt b, h0, map_zero]
    have hx_eq : x = U.germToFunctionField W a * (U.germToFunctionField W b)⁻¹ := by
      have hx' : x * U.germToFunctionField W b = U.germToFunctionField W a := hx
      rw [← hx', mul_inv_cancel_right₀ hb_ne]
    rw [hx_eq]
    exact L_adj.mul_mem (hmem_W a) (L_adj.inv_mem (hmem_W b))
  have eTop : L_adj ≃ₗ[Z.functionField] U.functionField :=
    (LinearEquiv.ofEq L_adj.toSubmodule ⊤ (by rw [htop_adj]; rfl)).trans Submodule.topEquiv
  exact Module.Finite.equiv eTop

end ComplexEvalHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm
