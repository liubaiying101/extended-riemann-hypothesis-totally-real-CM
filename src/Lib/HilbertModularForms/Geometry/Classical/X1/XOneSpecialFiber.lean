module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Lib.HilbertModularForms.Geometry.Classical.X1.ConnectedSpecialFiber
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspSmooth
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneXOneImmersion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Special Fiber of `X₁(M')_O`: Dominance, Finite Cohomology, Connectedness, and Irreducibility

Proves for any discrete valuation ring `O` (`CharZero O`, `5 ∣ M'`, `IsUnit (M' : O)`):
- `isDominant_xOne`: `X₁(M')_O ⟶ Spec O` is dominant;
- `finite_cohomology_xOne`: `Hⁿ(X₁(M')_O, 𝒪)` is finite over `O` for all `n` (via Čech
  comparison along the finite morphism `xOneToProjLine : X₁(M')_O ⟶ ℙ¹_O`);
- `connectedSpace_xOne_specialFiber` & `isIntegral_xOne_specialFiber` (when `O` is complete,
  via `ConnectedSpecialFiber` + `smooth_xOne` — Opus `P6`);
- `isIntegral_and_geometricallyIntegral_xOne_specialFiber_of_section`: upgrading any `k`-rational
  section of `X₁(M')_k` to `GeometricallyIntegral` and `IrreducibleSpace` over every field extension
  `K / k` (including `𝔽̄₂`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits MonoidalCategory Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Dominance

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
private lemma smooth_baseRingToGlobalSections_yOne
    (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    let Y := (EllObj.yOne (Spec (.of O)) M').base
    let _ : Y.Over (Spec (.of O)) := ⟨(EllObj.yOne (Spec (.of O)) M').structureMap⟩
    RingHom.Smooth (baseRingToGlobalSections O Y : O →+* Γ(Y, ⊤)) := by
  intro Y _
  have _ : IsAffine Y := isAffine_yOneBase O hM'
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  have hsm : Smooth (Y ↘ Spec (.of O)) :=
    EllObj.smooth_yOne_structureMap (Spec (.of O)) M'
      (spec_residueField_ne_zero_of_isUnit hM') hM'4
  have h_app : RingHom.Smooth ((Y ↘ Spec (.of O)).appLE ⊤ ⊤ le_top).hom :=
    HasRingHomProperty.appLE @Smooth (Y ↘ Spec (.of O)) hsm
      ⟨⊤, isAffineOpen_top (Spec (.of O))⟩ ⟨⊤, isAffineOpen_top Y⟩ le_top
  have h_inv : RingHom.Smooth (Scheme.ΓSpecIso (.of O)).inv.hom :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (baseRingToGlobalSections O Y : O →+* Γ(Y, ⊤)) =
      ((Y ↘ Spec (.of O)).appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom := by
    ext r
    rw [RingHom.comp_apply]
    have heq_app : (Y ↘ Spec (.of O)).appLE ⊤ ⊤ le_top = (Y ↘ Spec (.of O)).appTop := by
      simp [Scheme.Hom.appTop, Scheme.Hom.appLE]
      exact Category.comp_id _
    rw [heq_app]
    exact baseRingToGlobalSections_apply O Y r
  rw [heq]
  exact RingHom.Smooth.comp h_inv h_app

omit [IsDiscreteValuationRing O] in
private lemma injective_of_smooth_ringHom {O A : Type} [CommRing O] [IsDomain O]
    [CommRing A] [IsDomain A] {f : O →+* A} (hsm : RingHom.Smooth f) :
    Function.Injective f := by
  let _ : Algebra O A := f.toAlgebra
  have _ : Algebra.Smooth O A := hsm
  have _ : FaithfulSMul O A := inferInstance
  exact FaithfulSMul.algebraMap_injective O A

/-- `X₁(M')_O ⟶ Spec O` is dominant. -/
theorem isDominant_xOne : IsDominant (xOne O h5M hM' ↘ Spec (.of O)) := by
  let Y := (EllObj.yOne (Spec (.of O)) M').base
  let _ : Y.Over (Spec (.of O)) := ⟨(EllObj.yOne (Spec (.of O)) M').structureMap⟩
  have _ : IsAffine Y := isAffine_yOneBase O hM'
  have _ : IsDomain Γ(Y, ⊤) := inferInstanceAs (IsDomain (yOneBaseRing O M'))
  let f : O →+* Γ(Y, ⊤) := (baseRingToGlobalSections O Y : O →+* Γ(Y, ⊤))
  have hinj : Function.Injective f :=
    injective_of_smooth_ringHom (smooth_baseRingToGlobalSections_yOne O h5M hM')
  have hdom_spec : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
    rw [isDominant_iff, DenseRange, dense_iff_inter_open]
    intro U hU ⟨y, hyU⟩
    obtain ⟨_, ⟨x, rfl⟩, hyx, hxU⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := O)).isOpen_iff.mp hU y hyU
    have hx0 : x ≠ 0 := fun hx0 ↦ hyx (by simp [hx0])
    have hbotU : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O) ∈ U :=
      hxU (by simpa [PrimeSpectrum.mem_basicOpen] using hx0)
    have hbot : (Spec.map (CommRingCat.ofHom f)).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, ⊤)) = ⟨⊥, Ideal.isPrime_bot⟩ := by
      apply PrimeSpectrum.ext; ext r
      exact RingHom.mem_ker.trans (hinj.eq_iff' (map_zero _))
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, hbotU, ⟨⟨⊥, Ideal.isPrime_bot⟩, hbot⟩⟩
  have h_y : Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom f) = Y ↘ Spec (.of O) := by
    have hring : (Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop =
        CommRingCat.ofHom f := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact (baseRingToGlobalSections_apply O Y r).symm
    change Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = _
    rw [← hring, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
    have hspec_id : (Spec (.of O)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv = 𝟙 _ := by simp
    rw [hspec_id, Category.comp_id]
  have hdom_y : IsDominant (Y ↘ Spec (.of O)) := by
    rw [← h_y]; infer_instance
  have hcomp_dom : IsDominant (yOneToXOne O h5M hM' ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
    rw [yOneToXOne_over O h5M hM']; exact hdom_y
  exact IsDominant.of_comp (yOneToXOne O h5M hM') _

end Dominance

section FiniteCohomology

private def pushforwardPresheafIso {X Y : Scheme.{0}} (R : Type) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (π : X ⟶ Y) [π.IsOver (Spec (.of R))]
    (M : X.Modules) :
    (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pushforward π).obj M) ≅
      (TopologicalSpace.Opens.map π.base).op ⋙ (sectionsBasePresheafFunctor R).obj M :=
  NatIso.ofComponents
    (fun W ↦ (pushforwardSectionsBaseLinearEquiv R π M W.unop).toModuleIso)
    (fun {W₁ W₂} f ↦ by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (m : Γ((Scheme.Modules.pushforward π).obj M, W₁.unop)) ↦ ?_
      change (pushforwardSectionsBaseLinearEquiv R π M W₂.unop)
          (((Scheme.Modules.pushforward π).obj M).presheaf.map f m) =
        M.presheaf.map ((TopologicalSpace.Opens.map π.base).map f.unop).op
          ((pushforwardSectionsBaseLinearEquiv R π M W₁.unop) m)
      have h1 : (pushforwardSectionsBaseLinearEquiv R π M W₁.unop) m = m :=
        pushforwardSectionsBaseLinearEquiv_apply R π M W₁.unop m
      have h2 : (pushforwardSectionsBaseLinearEquiv R π M W₂.unop)
          (((Scheme.Modules.pushforward π).obj M).presheaf.map f m) =
          (((Scheme.Modules.pushforward π).obj M).presheaf.map f m) :=
        pushforwardSectionsBaseLinearEquiv_apply R π M W₂.unop _
      rw [h1, h2]
      rfl)

private def strictMonoCechComplexPushforwardIso {X Y : Scheme.{0}} (R : Type) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (π : X ⟶ Y) [π.IsOver (Spec (.of R))]
    {ι : Type} [LinearOrder ι] (U : ι → Y.Opens) (M : X.Modules) :
    (strictMonoCechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pushforward π).obj M)) ≅
      (strictMonoCechComplexFunctor (fun i ↦ π ⁻¹ᵁ U i)).obj
        ((sectionsBasePresheafFunctor R).obj M) := by
  let P := (sectionsBasePresheafFunctor R).obj ((Scheme.Modules.pushforward π).obj M)
  let Q := (sectionsBasePresheafFunctor R).obj M
  let ePre := pushforwardPresheafIso R π M
  let V : ι → X.Opens := fun i ↦ π ⁻¹ᵁ U i
  let hpi (n : ℕ) (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      (TopologicalSpace.Opens.map π.base).obj (∏ᶜ fun j ↦ U (a.1 j)) ≅ ∏ᶜ fun j ↦ V (a.1 j) :=
    asIso (Limits.piComparison (TopologicalSpace.Opens.map π.base) (fun j ↦ U (a.1 j)))
  let facIso (n : ℕ) (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) ≅ Q.obj (op (∏ᶜ fun j ↦ V (a.1 j))) :=
    ePre.app (op (∏ᶜ fun j ↦ U (a.1 j))) ≪≫
      Q.mapIso ((hpi n a).symm.op :
        op ((TopologicalSpace.Opens.map π.base).obj (∏ᶜ fun j ↦ U (a.1 j))) ≅
          op (∏ᶜ fun j ↦ V (a.1 j)))
  let compHom (n : ℕ) :
      ((strictMonoCechComplexFunctor U).obj P).X n ⟶
        ((strictMonoCechComplexFunctor V).obj Q).X n :=
    (isLimitStrictMonoCechComplexFan V Q n).lift
      (Fan.mk _ fun k ↦ strictMonoCechComplexπ U P k ≫ (facIso n k).hom)
  let compInv (n : ℕ) :
      ((strictMonoCechComplexFunctor V).obj Q).X n ⟶
        ((strictMonoCechComplexFunctor U).obj P).X n :=
    (isLimitStrictMonoCechComplexFan U P n).lift
      (Fan.mk _ fun k ↦ strictMonoCechComplexπ V Q k ≫ (facIso n k).inv)
  let compIso (n : ℕ) :
      ((strictMonoCechComplexFunctor U).obj P).X n ≅
        ((strictMonoCechComplexFunctor V).obj Q).X n :=
    { hom := compHom n
      inv := compInv n
      hom_inv_id := by
        refine (isLimitStrictMonoCechComplexFan U P n).hom_ext fun ⟨k⟩ ↦ ?_
        have hinv : compInv n ≫ strictMonoCechComplexπ U P k =
            strictMonoCechComplexπ V Q k ≫ (facIso n k).inv :=
          (isLimitStrictMonoCechComplexFan U P n).fac _ ⟨k⟩
        have hhom : compHom n ≫ strictMonoCechComplexπ V Q k =
            strictMonoCechComplexπ U P k ≫ (facIso n k).hom :=
          (isLimitStrictMonoCechComplexFan V Q n).fac _ ⟨k⟩
        change (compHom n ≫ compInv n) ≫ strictMonoCechComplexπ U P k =
          strictMonoCechComplexπ U P k
        rw [Category.assoc, hinv, ← Category.assoc, hhom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      inv_hom_id := by
        refine (isLimitStrictMonoCechComplexFan V Q n).hom_ext fun ⟨k⟩ ↦ ?_
        have hinv : compInv n ≫ strictMonoCechComplexπ U P k =
            strictMonoCechComplexπ V Q k ≫ (facIso n k).inv :=
          (isLimitStrictMonoCechComplexFan U P n).fac _ ⟨k⟩
        have hhom : compHom n ≫ strictMonoCechComplexπ V Q k =
            strictMonoCechComplexπ U P k ≫ (facIso n k).hom :=
          (isLimitStrictMonoCechComplexFan V Q n).fac _ ⟨k⟩
        change (compInv n ≫ compHom n) ≫ strictMonoCechComplexπ V Q k =
          strictMonoCechComplexπ V Q k
        rw [Category.assoc, hhom, ← Category.assoc, hinv, Category.assoc, Iso.inv_hom_id,
          Category.comp_id] }
  refine HomologicalComplex.Hom.isoOfComponents compIso ?_
  intro n n' hnn'
  rcases hnn' with rfl
  refine (isLimitStrictMonoCechComplexFan V Q (n + 1)).hom_ext fun ⟨k⟩ ↦ ?_
  change (compIso n).hom ≫ ((strictMonoCechComplexFunctor V).obj Q).d n (n + 1) ≫
      strictMonoCechComplexπ V Q k =
    ((strictMonoCechComplexFunctor U).obj P).d n (n + 1) ≫
      (compIso (n + 1)).hom ≫ strictMonoCechComplexπ V Q k
  have hpi_rhs : (compIso (n + 1)).hom ≫ strictMonoCechComplexπ V Q k =
      strictMonoCechComplexπ U P k ≫ (facIso (n + 1) k).hom :=
    (isLimitStrictMonoCechComplexFan V Q (n + 1)).fac _ ⟨k⟩
  rw [hpi_rhs, strictMonoCechComplexFunctor_obj_d_comp_π]
  conv_rhs => rw [← Category.assoc, strictMonoCechComplexFunctor_obj_d_comp_π]
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  have hpi_lhs : (compIso n).hom ≫
      strictMonoCechComplexπ V Q ⟨k.1 ∘ m.succAbove, k.2.comp m.strictMono_succAbove⟩ =
      strictMonoCechComplexπ U P ⟨k.1 ∘ m.succAbove, k.2.comp m.strictMono_succAbove⟩ ≫
        (facIso n ⟨k.1 ∘ m.succAbove, k.2.comp m.strictMono_succAbove⟩).hom :=
    (isLimitStrictMonoCechComplexFan V Q n).fac _
      ⟨⟨k.1 ∘ m.succAbove, k.2.comp m.strictMono_succAbove⟩⟩
  rw [← Category.assoc ((compIso n).hom), hpi_lhs, Category.assoc]
  conv_rhs => rw [Category.assoc]
  congr 1
  let fU := Pi.lift fun x ↦ Pi.π (fun j ↦ U (k.1 j)) (m.succAbove x)
  have hnat := ePre.hom.naturality fU.op
  change (ePre.app (op (∏ᶜ fun j ↦ U (k.1 (m.succAbove j))))).hom ≫
      Q.map (hpi n ⟨k.1 ∘ m.succAbove, k.2.comp m.strictMono_succAbove⟩).symm.op.hom ≫
      Q.map (Pi.lift fun x ↦ Pi.π (fun j ↦ V (k.1 j)) (m.succAbove x)).op =
    P.map fU.op ≫ (ePre.app (op (∏ᶜ fun j ↦ U (k.1 j)))).hom ≫ Q.map (hpi (n + 1) k).symm.op.hom
  have hnat' : (ePre.app (op (∏ᶜ fun j ↦ U (k.1 (m.succAbove j))))).hom ≫
      ((TopologicalSpace.Opens.map π.base).op ⋙ Q).map fU.op =
      P.map fU.op ≫ (ePre.app (op (∏ᶜ fun j ↦ U (k.1 j)))).hom := hnat.symm
  rw [← Category.assoc (P.map fU.op), ← hnat', Category.assoc]
  congr 1
  change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
  rw [← Q.map_comp, ← Q.map_comp]
  congr 1

lemma nonempty_linearEquiv_cohomology_pushforward_of_isFinite
    {X Y : Scheme.{0}} (R : Type) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (π : X ⟶ Y) [π.IsOver (Spec (.of R))] [IsFinite π]
    {ι : Type} [Finite ι] [LinearOrder ι] (U : ι → Y.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Nonempty (Cohomology M n ≃ₗ[R] Cohomology ((Scheme.Modules.pushforward π).obj M) n) := by
  let N := (Scheme.Modules.pushforward π).obj M
  have _ : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward M π
  let V : ι → X.Opens := fun i ↦ π ⁻¹ᵁ U i
  have hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf V) := by
    intro s hs
    have hinf : s.inf V = π ⁻¹ᵁ s.inf U := by
      induction s using Finset.cons_induction with
      | empty => exact (Finset.not_nonempty_empty hs).elim
      | cons a s ha ih =>
          by_cases hs' : s.Nonempty
          · rw [Finset.inf_cons, Finset.inf_cons, ih hs']; rfl
          · have hs_empty := Finset.not_nonempty_iff_eq_empty.mp hs'
            subst hs_empty; simp [V]
    rw [hinf]
    exact (hU s hs).preimage π
  have hcoverV : ⨆ i, V i = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    have hx : π.base x ∈ ⨆ i, U i := hcover ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact ⟨i, hi⟩
  obtain ⟨eM⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) V M hV hcoverV n
  obtain ⟨eN⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U N hU hcover n
  let eStrict := strictMonoCechComplexPushforwardIso R π U M
  let eExt : (orderedCechComplex R U N).homology n ≅ (orderedCechComplex R V M).homology n :=
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f n) ≪≫
      HomologicalComplex.homologyMapIso eStrict n ≪≫
      (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f n)).symm
  exact ⟨eM.symm.trans (eExt.symm.toLinearEquiv.trans eN)⟩

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

/-- `Hⁿ(X₁(M')_O, 𝒪)` is finitely generated over `O` for every `n : ℕ`. -/
theorem finite_cohomology_xOne (n : ℕ) :
    Module.Finite O (Cohomology (𝟙_ (xOne O h5M hM').Modules) n) := by
  let π := xOneToProjLine O h5M hM'
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O)
  let U : Fin 2 → (projectiveLine O).Opens := fun i ↦ Proj.basicOpen 𝒜 (projectiveLine.coord O i)
  have hU : ∀ s : Finset (Fin 2), s.Nonempty → IsAffineOpen (s.inf U) := by
    intro s hs
    have hcases : (0 ∈ s ∧ 1 ∉ s) ∨ (1 ∈ s ∧ 0 ∉ s) ∨ (0 ∈ s ∧ 1 ∈ s) := by
      rcases hs with ⟨i, hi⟩
      fin_cases i
      · by_cases h1 : 1 ∈ s <;> [exact Or.inr (Or.inr ⟨hi, h1⟩); exact Or.inl ⟨hi, h1⟩]
      · by_cases h0 : 0 ∈ s <;> [exact Or.inr (Or.inr ⟨h0, hi⟩); exact Or.inr (Or.inl ⟨hi, h0⟩)]
    rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
    · have hs_eq : s = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_singleton]
      exact projectiveLine.isAffineOpen_basicOpen_coord O 0
    · have hs_eq : s = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_singleton]
      exact projectiveLine.isAffineOpen_basicOpen_coord O 1
    · have hs_eq : s = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_insert, Finset.inf_singleton, ← Proj.basicOpen_mul]
      exact Proj.isAffineOpen_basicOpen 𝒜 (projectiveLine.coord O 0 * projectiveLine.coord O 1)
        (by simpa using projectiveLine.coord_pow_mul_coord_pow_mem O (a := 1) (b := 1) rfl)
        (by decide)
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_pushforward_of_isFinite O π U hU
    (projectiveLine.iSup_basicOpen_coord_eq_top O) (𝟙_ (xOne O h5M hM').Modules) n
  let N := (Scheme.Modules.pushforward π).obj (𝟙_ (xOne O h5M hM').Modules)
  have _ : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ π
  have _ : N.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite π (𝟙_ _)
  have _ : N.IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation N
  have _ : Module.Finite O (Cohomology N n) := finite_cohomology_of_isProjectiveOver O N n
  exact Module.Finite.equiv e.symm

end FiniteCohomology

section SpecialFiber

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [IsAdicComplete (maximalIdeal O) O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

/-- The special fiber `X₁(M')_k := X₁(M')_O ×_O Spec (ResidueField O)`. -/
abbrev xOne_specialFiber := specialFiber O (xOne O h5M hM' ↘ Spec (.of O))

/-- **Unconditional connectedness** of `X₁(M')_k` over any complete DVR `O` (`5 ∣ M'`, `M' ∈ Oˣ`). -/
theorem connectedSpace_xOne_specialFiber :
    ConnectedSpace (xOne_specialFiber O h5M hM').left := by
  have _ : IsDominant (xOne O h5M hM' ↘ Spec (.of O)) := isDominant_xOne O h5M hM'
  have _ : IsProper (xOne O h5M hM' ↘ Spec (.of O)) := isProper_xOne O h5M hM'
  have _ : CompactSpace (xOne O h5M hM') := inferInstance
  have _ : IsSeparated (terminal.from (xOne O h5M hM')) := by
    have : IsSeparated ((xOne O h5M hM' ↘ Spec (.of O)) ≫ terminal.from (Spec (.of O))) :=
      inferInstance
    rwa [Subsingleton.elim ((xOne O h5M hM' ↘ Spec (.of O)) ≫ terminal.from (Spec (.of O)))
      (terminal.from (xOne O h5M hM'))] at this
  have hlift := exists_idempotent_lift_of_finite_cohomology_completeDVR O
    (xOne O h5M hM' ↘ Spec (.of O))
    (flat_stalk_of_isIntegral_isDominant_dvr (xOne O h5M hM' ↘ Spec (.of O)))
    (finite_cohomology_xOne O h5M hM')
  have _ : IsDomain Γ(xOne O h5M hM', ⊤) := inferInstance
  exact connectedSpace_specialFiber_of_idempotent_lift O (xOne O h5M hM' ↘ Spec (.of O)) hlift

omit [IsAdicComplete (maximalIdeal O) O] in
/-- `X₁(M')_k ⟶ Spec k` is smooth. -/
theorem smooth_xOne_specialFiber : Smooth (xOne_specialFiber O h5M hM').hom := by
  have _ := smooth_xOne O h5M hM'
  exact MorphismProperty.of_isPullback (isPullback_specialFiber O (xOne O h5M hM' ↘ Spec (.of O)))
    inferInstance

/-- **Unconditional integrality** of `X₁(M')_k` over any complete DVR `O` (`5 ∣ M'`, `M' ∈ Oˣ`). -/
theorem isIntegral_xOne_specialFiber :
    AlgebraicGeometry.IsIntegral (xOne_specialFiber O h5M hM').left := by
  have _ : ConnectedSpace (xOne_specialFiber O h5M hM').left :=
    connectedSpace_xOne_specialFiber O h5M hM'
  have _ : Smooth (xOne_specialFiber O h5M hM').hom := smooth_xOne_specialFiber O h5M hM'
  have _ : IsLocallyNoetherian (xOne_specialFiber O h5M hM').left :=
    LocallyOfFiniteType.isLocallyNoetherian (xOne_specialFiber O h5M hM').hom
  have _ : ∀ z : (xOne_specialFiber O h5M hM').left,
      IsRegularLocalRing ((xOne_specialFiber O h5M hM').left.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (xOne_specialFiber O h5M hM').hom
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk
    (xOne_specialFiber O h5M hM').left

/-- **Opus `P6` Geometric Integrality & `𝔽̄₂`-Irreducibility**: any `k`-rational section of
`X₁(M')_k` yields `GeometricallyIntegral`, hence `IsIntegral` and `IrreducibleSpace` over every
field extension `K / k` (including `𝔽̄₂`). -/
theorem isIntegral_and_geometricallyIntegral_xOne_specialFiber_of_section
    (s : Spec (.of (ResidueField O)) ⟶ (xOne_specialFiber O h5M hM').left)
    (hs : s ≫ (xOne_specialFiber O h5M hM').hom = 𝟙 _) :
    ConnectedSpace (xOne_specialFiber O h5M hM').left ∧
      AlgebraicGeometry.IsIntegral (xOne_specialFiber O h5M hM').left ∧
      GeometricallyIntegral (xOne_specialFiber O h5M hM').hom ∧
      (∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ Spec (.of (ResidueField O))),
        AlgebraicGeometry.IsIntegral (pullback (xOne_specialFiber O h5M hM').hom g) ∧
        IrreducibleSpace ↥(pullback (xOne_specialFiber O h5M hM').hom g)) := by
  have hconn := connectedSpace_xOne_specialFiber O h5M hM'
  have hint := isIntegral_xOne_specialFiber O h5M hM'
  have _ := smooth_xOne_specialFiber O h5M hM'
  have hgi := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section hs
  refine ⟨hconn, hint, hgi, fun K _ g ↦ ?_⟩
  have hk := GeometricallyIntegral.geometrically_isIntegral _ _ _
    (IsPullback.of_hasPullback (xOne_specialFiber O h5M hM').hom g)
  exact ⟨hk, inferInstanceAs (IrreducibleSpace ↥(pullback (xOne_specialFiber O h5M hM').hom g))⟩

end SpecialFiber

end Lib.HilbertModularForms.Geometry.Classical.X1
