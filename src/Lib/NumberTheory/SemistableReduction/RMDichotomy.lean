module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.RMToricDichotomyAlg
public import Lib.NumberTheory.SemistableReduction.NeronHensel
public import Lib.NumberTheory.SemistableReduction.RMDichotomyUnramified
public import Lib.NumberTheory.SemistableReduction.UnramifiedDVRLift
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# RM Semistable Dichotomy (`I_Dich`)

Defines the four semistable-reduction and torus interfaces (`NeronSpreadOutProp`,
`NeronIdentityComponentProp`, `EllDivisibleTateRankProp`, `FrobScalarTorusProp`) and proves
`i_dich_of_interfaces`, establishing `I_Dich X`.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing Limits MonoidalCategory CartesianMonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry.Neron
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField CategoryTheory.MonObj

attribute [local instance] CategoryTheory.Functor.grpObjObj
namespace Lib.NumberTheory.SemistableReduction

/-! ### 1. Semistable-reduction and torus interfaces -/

/-- S1 (`1.p`): Spreading out the Néron model over a finite étale local DVR extension `(V₁, E₁)` with compatible `R`-action and generic-fibre isomorphism. -/
def NeronSpreadOutProp (R : Type) [CommRing R] : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Finite (IsLocalRing.ResidueField V)] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (E : Type) [Field E] [Algebra V E] [IsFractionRing V E] [CharZero E] [Algebra E (FractionRing (strictHenselizationDVR V))]
    [IsScalarTower V E (FractionRing (strictHenselizationDVR V))] (A : TauCeti.AlgebraicGeometry.AbelianVariety E) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (rm : R → (A.toOver ⟶ A.toOver)), (∀ d, IsMonHom (rm d)) → rm 1 = 𝟙 A.toOver → (∀ a b, rm (a * b) = rm a ≫ rm b) →
    (∀ a b, rm (a + b) = lift (rm a) (rm b) ≫ MonObj.mul) → NeronExistsSh V (A.baseChange (FractionRing (strictHenselizationDVR V))) →
    ∃ (V₁ : Type) (_ : CommRing V₁) (_ : IsDomain V₁) (_ : IsDiscreteValuationRing V₁) (_ : Finite (IsLocalRing.ResidueField V₁))
      (_ : Algebra V V₁) (_ : Module.Finite V V₁) (_ : Algebra.Etale V V₁) (_ : IsLocalHom (algebraMap V V₁))
      (E₁ : Type) (_ : Field E₁) (_ : Algebra V₁ E₁) (_ : IsFractionRing V₁ E₁) (_ : Algebra E E₁) (_ : Algebra V E₁)
      (_ : IsScalarTower V V₁ E₁) (_ : IsScalarTower V E E₁) (𝒜 : Over (Spec (CommRingCat.of V₁))) (_ : GrpObj 𝒜) (_ : IsCommMonObj 𝒜)
      (_ : SmoothOfRelativeDimension g 𝒜.hom) (_ : IsSeparated 𝒜.hom) (_ : QuasiCompact 𝒜.hom)
      (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ (A.baseChange E₁).toOver) (_ : IsMonHom e.hom) (act : R → (𝒜 ⟶ 𝒜)),
      NeronMappingProperty (Spec.algebraMap (strictHenselizationDVR V₁) (FractionRing (strictHenselizationDVR V₁)))
        ((Over.pullback (Spec.algebraMap V₁ (strictHenselizationDVR V₁))).obj 𝒜) ∧
      (∀ d, IsMonHom (act d)) ∧ act 1 = 𝟙 𝒜 ∧ (∀ a b, act (a * b) = act a ≫ act b) ∧ (∀ a b, act (a + b) = lift (act a) (act b) ≫ MonObj.mul) ∧
      (∀ d, (Over.pullback (Spec.algebraMap V₁ E₁)).map (act d) ≫ e.hom ≫ eqToHom (A.baseChange_toOver E₁) =
        e.hom ≫ eqToHom (A.baseChange_toOver E₁) ≫ (Over.pullback (Spec.algebraMap E E₁)).map (rm d))

/-- S1 (`1.n`): Open identity component `G ↪ 𝒜k` of the special fibre, with finite cokernel on `Kbar`-points, compatible `R`-action, and properness criterion for abelian-scheme reduction. -/
def NeronIdentityComponentProp (R : Type) [CommRing R] : Prop :=
  ∀ (V₁ : Type) [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁] [Finite (IsLocalRing.ResidueField V₁)]
    (E₁ : Type) [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁] (A₁ : TauCeti.AlgebraicGeometry.AbelianVariety E₁) (g : ℕ)
    (𝒜 : Over (Spec (CommRingCat.of V₁))) [GrpObj 𝒜] [IsCommMonObj 𝒜] [SmoothOfRelativeDimension g 𝒜.hom] [IsSeparated 𝒜.hom] [QuasiCompact 𝒜.hom]
    (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ A₁.toOver) [IsMonHom e.hom] (act : R → (𝒜 ⟶ 𝒜)),
    NeronMappingProperty (Spec.algebraMap (strictHenselizationDVR V₁) (FractionRing (strictHenselizationDVR V₁)))
      ((Over.pullback (Spec.algebraMap V₁ (strictHenselizationDVR V₁))).obj 𝒜) →
    (∀ d, IsMonHom (act d)) → act 1 = 𝟙 𝒜 → (∀ a b, act (a * b) = act a ≫ act b) → (∀ a b, act (a + b) = lift (act a) (act b) ≫ MonObj.mul) →
    let k₁ := IsLocalRing.ResidueField V₁; let 𝒜k := (Over.pullback (Spec.algebraMap V₁ k₁)).mapCommGrp.obj (CommGrp.mk 𝒜)
    ∃ (G : Over (Spec (CommRingCat.of k₁))) (_ : GrpObj G) (_ : IsCommMonObj G) (_ : SmoothOfRelativeDimension g G.hom)
      (_ : GeometricallyConnected G.hom) (_ : LocallyOfFiniteType G.hom) (_ : QuasiCompact G.hom) (_ : IsSeparated G.hom)
      (j : G ⟶ 𝒜k.X) (_ : IsOpenImmersion j.left) (_ : IsMonHom j),
      (∃ actG : R → (G ⟶ G), (∀ d, IsMonHom (actG d)) ∧ actG 1 = 𝟙 G ∧ (∀ a b, actG (a * b) = actG a ≫ actG b) ∧
        (∀ a b, actG (a + b) = lift (actG a) (actG b) ≫ MonObj.mul) ∧ (∀ d, actG d ≫ j = j ≫ (Over.pullback (Spec.algebraMap V₁ k₁)).map (act d))) ∧
      (∀ (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k₁ Kbar], Finite (Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ 𝒜k.X) ⧸
        (postcompAddHom (Over.mk (Spec.algebraMap k₁ Kbar)) (InducedCategory.homMk (Grp.homMk j) : CommGrp.mk G ⟶ 𝒜k)).range)) ∧
      (IsProper G.hom → ∃ 𝒜_ab : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (CommRingCat.of V₁)),
        Nonempty (𝒜_ab.baseChange (Spec.algebraMap V₁ E₁) ≅ TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety A₁))

/-- S2 (`2.G4`): Tate-module rank `t + 2a` and properness criterion from Chevalley decomposition. -/
def EllDivisibleTateRankProp : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [PerfectField k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G]
    (g : ℕ) [SmoothOfRelativeDimension g G.hom] [Smooth G.hom] [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar] (ℓ : ℕ) [Fact ℓ.Prime],
    (ℓ : k) ≠ 0 → ChevalleyLite k G → (∀ B : TauCeti.AlgebraicGeometry.AbelianVariety k, MulByDegree k B) →
    ∃ t u a : ℕ, t + u + a = g ∧ Module.finrank ℤ_[ℓ] (TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G))) = t + 2 * a ∧ (t = 0 ∧ u = 0 → IsProper G.hom)

/-- S2 (`2.G1` + `2.G6`): A nonzero `q²`-eigenvector of `Frob²` on `T_ℓ(G(Kbar))` forces a nontrivial `R`-module character lattice `X` of rank `≤ g`, and rank `g` gives a split torus. -/
def FrobScalarTorusProp (R : Type) [CommRing R] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ) (ha : Nat.card k = p ^ a)
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] (g : ℕ) [SmoothOfRelativeDimension g G.hom] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] (actG : R → (G ⟶ G)),
    (∀ d, IsMonHom (actG d)) → actG 1 = 𝟙 G → (∀ x y, actG (x * y) = actG x ≫ actG y) → (∀ x y, actG (x + y) = lift (actG x) (actG y) ≫ MonObj.mul) →
    ChevalleyLite k G → (∀ B : TauCeti.AlgebraicGeometry.AbelianVariety k, MulByDegree k B) →
    ∀ (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    (∃ w : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G)), w ≠ 0 ∧
      let Frob := TauCeti.TateModule.mapLinearMap (p := ℓ) (postcompAddHom (Over.mk (Spec.algebraMap k Kbar)) (qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk G)))
      Frob (Frob w) = ((Nat.card k : ℤ_[ℓ]) ^ 2) • w) →
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module R X) (_ : Module.Finite ℤ X) (_ : Module.IsTorsionFree ℤ X), 1 ≤ Module.finrank ℤ X ∧ Module.finrank ℤ X ≤ g ∧
      (Module.finrank ℤ X = g → ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : Finite k')
        (eT : (TauCeti.SplitTorus.groupScheme k' (Fin g)).X ≅ (Over.pullback (Spec.algebraMap k k')).obj G), IsMonHom eT.hom)

/-! ### 2. Auxiliary algebraic and categorical lemmas -/

private lemma galActionStrictHenselizationDVR_pow (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Finite (IsLocalRing.ResidueField V)] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    (σ : Field.absoluteGaloisGroup (adicField V E)) (m : ℕ) : galActionStrictHenselizationDVR V E (σ ^ m) = (galActionStrictHenselizationDVR V E σ) ^ m := by
  let eV := strictHenselizationDVREquivIntegerMaximalUnramified V E
  let φ : Field.absoluteGaloisGroup (adicField V E) →* RingAut (strictHenselizationDVR V) :=
    { toFun := galActionStrictHenselizationDVR V E
      map_one' := RingEquiv.ext fun x ↦ by change eV.symm (((TauCeti.restrictMaximalUnramifiedHom (adicField V E) 1).integerAlgEquivOfMemInteger _) (eV x)) = x; rw [eV.symm_apply_eq]; apply Subtype.ext; simp [AlgEquiv.coe_integerAlgEquivOfMemInteger_apply]
      map_mul' := fun g h ↦ RingEquiv.ext fun x ↦ by
        change eV.symm (((TauCeti.restrictMaximalUnramifiedHom (adicField V E) (g * h)).integerAlgEquivOfMemInteger _) (eV x)) = eV.symm (((TauCeti.restrictMaximalUnramifiedHom (adicField V E) g).integerAlgEquivOfMemInteger _) (eV (eV.symm (((TauCeti.restrictMaximalUnramifiedHom (adicField V E) h).integerAlgEquivOfMemInteger _) (eV x)))))
        rw [RingEquiv.apply_symm_apply]; congr 1; apply Subtype.ext; simp [AlgEquiv.coe_integerAlgEquivOfMemInteger_apply] }
  exact map_pow φ σ m

private lemma injective_of_finite_algHom_to_inj {R A S : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Algebra R A] [Module.Finite R A] [Algebra R S] (f : A →ₐ[R] S) (hinj : Function.Injective (algebraMap R S)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨p, hp_monic, hpx⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  have haux : ∀ (n : ℕ) (q : Polynomial R), q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval x q = 0 → False := fun n ↦ by
    induction n with
    | zero => intro q hqn hq0 hqx; have hqC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hqn); rw [hqC, Polynomial.aeval_C] at hqx; exact hq0 (by rw [hqC, hinj (by rw [← f.commutes, hqx, map_zero, map_zero] : algebraMap R S (q.coeff 0) = algebraMap R S 0), map_zero])
    | succ n ih =>
      intro q hqn hq0 hqx; by_cases hc : q.coeff 0 = 0
      · have hne : q.divX ≠ 0 := fun h ↦ hq0 (by rw [← Polynomial.X_mul_divX_add q, h, hc, mul_zero, map_zero, zero_add])
        exact ih q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) hne ((mul_eq_zero.mp (by simpa [hc, hqx] using (congrArg (Polynomial.aeval x) (Polynomial.X_mul_divX_add q)).symm)).resolve_left hx0)
      · have h := congrArg (fun p ↦ f (Polynomial.aeval x p)) (Polynomial.X_mul_divX_add q)
        simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hx, zero_mul, zero_add, f.commutes, hqx, map_zero] at h; exact hc (hinj (by rw [h, map_zero]))
  exact haux p.natDegree p le_rfl hp_monic.ne_zero hpx

private lemma pullback_one_left_fst {X Y : Scheme} (s : Y ⟶ X) (A : Over X) [GrpObj A] :
    (η[(Over.pullback s).obj A]).left ≫ pullback.fst A.hom s = s ≫ η[A].left := by
  have h1 := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst s (Grp.mk A) (𝟙_ (Over Y))
  change (1 : 𝟙_ (Over Y) ⟶ (Over.pullback s).obj A).left ≫ pullback.fst A.hom s = (𝟙_ (Over Y)).hom ≫ s ≫ η[A].left at h1
  simp only [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Over.tensorUnit_hom] at h1; exact h1

private lemma pullback_mul_left_fst {X Y : Scheme} (s : Y ⟶ X) (A : Over X) [GrpObj A] :
    (μ[(Over.pullback s).obj A]).left ≫ pullback.fst A.hom s =
      pullback.lift (pullback.fst _ _ ≫ pullback.fst A.hom s) (pullback.snd _ _ ≫ pullback.fst A.hom s)
        (by have h : pullback.fst ((Over.pullback s).obj A).hom ((Over.pullback s).obj A).hom ≫ pullback.snd A.hom s = pullback.snd _ _ ≫ pullback.snd A.hom s := pullback.condition
            simpa only [Category.assoc, pullback.condition] using congrArg (· ≫ s) h) ≫ μ[A].left := by
  let B := (Over.pullback s).obj A; have h1 := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst s (Grp.mk A) (B ⊗ B) (fst B B) (snd B B)
  change ((fst B B * snd B B : B ⊗ B ⟶ B)).left ≫ pullback.fst A.hom s = _ at h1; simp only [B, Hom.mul_def, lift_fst_snd] at h1 ⊢; exact h1

private lemma isMonHom_of_fst_eq {X Y : Scheme} {s : Y ⟶ X} {A : Over X} [GrpObj A] {B : Over Y} [GrpObj B]
    (φ : B ⟶ (Over.pullback s).obj A) (h1 : η[B].left ≫ φ.left ≫ pullback.fst A.hom s = s ≫ η[A].left)
    (h2 : μ[B].left ≫ φ.left ≫ pullback.fst A.hom s =
      pullback.lift (pullback.fst B.hom B.hom ≫ φ.left ≫ pullback.fst A.hom s) (pullback.snd B.hom B.hom ≫ φ.left ≫ pullback.fst A.hom s)
        (by have hw (u : (B ⊗ B).left ⟶ B.left) : (u ≫ φ.left ≫ pullback.fst A.hom s) ≫ A.hom = u ≫ B.hom ≫ s :=
              (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc φ.left, ← Over.pullback_obj_hom, Over.w])
            exact (hw _).trans (by rw [← Category.assoc, pullback.condition, Category.assoc, ← hw])) ≫ μ[A].left) : IsMonHom φ where
  one_hom := Over.OverMorphism.ext <| pullback.hom_ext (by rw [Over.comp_left, Category.assoc, h1, pullback_one_left_fst])
    (by rw [Over.comp_left, Category.assoc, ← Over.pullback_obj_hom, Over.w, Over.w]; exact (Over.w η[(Over.pullback s).obj A]).symm)
  mul_hom := Over.OverMorphism.ext <| pullback.hom_ext
    (by conv_lhs => rw [Over.comp_left, Category.assoc, h2]
        conv_rhs => rw [Over.comp_left, Category.assoc, pullback_mul_left_fst, ← Category.assoc]
        congr 1; apply pullback.hom_ext <;> simp)
    (by simpa only [← Over.comp_left, ← Over.pullback_obj_hom] using (Over.w (μ[B] ≫ φ)).trans (Over.w ((φ ⊗ₘ φ) ≫ μ[(Over.pullback s).obj A])).symm)

private lemma isMonHom_inv {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y : C} [MonObj X] [MonObj Y] (e : X ≅ Y) [IsMonHom e.hom] : IsMonHom e.inv where
  one_hom := (cancel_mono e.hom).1 (by rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsMonHom.one_hom e.hom])
  mul_hom := (cancel_mono e.hom).1 (by rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, IsMonHom.mul_hom e.hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, e.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp])

private lemma isMonHom_pullbackCompIsoOfEq_hom {X Y Z : Scheme} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z} (h : a ≫ b = d) (A : Over Z) [GrpObj A] :
    IsMonHom (M := (Over.pullback a).obj ((Over.pullback b).obj A)) (N := (Over.pullback d).obj A) ((Over.pullbackCompIsoOfEq h).hom.app A) := by
  let φ₀ : (Over.pullback a).obj ((Over.pullback b).obj A) ⟶ (Over.pullback d).obj A := (Over.pullbackCompIsoOfEq h).hom.app A
  exact isMonHom_of_fst_eq φ₀
    (by rw [show φ₀.left = ((Over.pullbackCompIsoOfEq h).hom.app A).left from rfl, Over.pullbackCompIsoOfEq_hom_app_left_fst, ← Category.assoc]
        exact (congrArg (· ≫ pullback.fst A.hom b) (pullback_one_left_fst a ((Over.pullback b).obj A))).trans (by rw [Category.assoc, pullback_one_left_fst, ← Category.assoc, h]))
    (by conv_lhs => rw [show φ₀.left = ((Over.pullbackCompIsoOfEq h).hom.app A).left from rfl, Over.pullbackCompIsoOfEq_hom_app_left_fst, ← Category.assoc]
        refine (congrArg (· ≫ pullback.fst A.hom b) (pullback_mul_left_fst a ((Over.pullback b).obj A))).trans ?_
        rw [Category.assoc, pullback_mul_left_fst, ← Category.assoc]; congr 1; apply pullback.hom_ext
        · conv_lhs => rw [Category.assoc, pullback.lift_fst, ← Category.assoc _ (pullback.fst _ _), pullback.lift_fst, Category.assoc]
          rw [pullback.lift_fst, show φ₀.left = ((Over.pullbackCompIsoOfEq h).hom.app A).left from rfl, Over.pullbackCompIsoOfEq_hom_app_left_fst]; rfl
        · conv_lhs => rw [Category.assoc, pullback.lift_snd, ← Category.assoc _ (pullback.snd _ _), pullback.lift_snd, Category.assoc]
          rw [pullback.lift_snd, show φ₀.left = ((Over.pullbackCompIsoOfEq h).hom.app A).left from rfl, Over.pullbackCompIsoOfEq_hom_app_left_fst]; rfl)

private lemma isMonHom_pullbackPullbackIsoOfComm_hom {S S' s s' : Scheme} {g : S' ⟶ S} {i : s ⟶ S} {i' : s' ⟶ S'} {t : s' ⟶ s} (h : i' ≫ g = t ≫ i) (A : Over S) [GrpObj A] :
    IsMonHom (M := (Over.pullback i').obj ((Over.pullback g).obj A)) (N := (Over.pullback t).obj ((Over.pullback i).obj A)) ((Over.pullbackPullbackIsoOfComm h).hom.app A) := by
  let ψ₀ : (Over.pullback i').obj ((Over.pullback g).obj A) ⟶ (Over.pullback (t ≫ i)).obj A := (Over.pullbackCompIsoOfEq h).hom.app A
  let ψ₁ : (Over.pullback t).obj ((Over.pullback i).obj A) ≅ (Over.pullback (t ≫ i)).obj A :=
    { hom := (Over.pullbackCompIsoOfEq (rfl : t ≫ i = t ≫ i)).hom.app A, inv := (Over.pullbackCompIsoOfEq (rfl : t ≫ i = t ≫ i)).inv.app A, hom_inv_id := ((Over.pullbackCompIsoOfEq rfl).app A).hom_inv_id, inv_hom_id := ((Over.pullbackCompIsoOfEq rfl).app A).inv_hom_id }
  have hψ₀ : IsMonHom ψ₀ := isMonHom_pullbackCompIsoOfEq_hom h A
  have hψ₁ : IsMonHom ψ₁.hom := isMonHom_pullbackCompIsoOfEq_hom rfl A
  have hψ₁' : IsMonHom ψ₁.inv := isMonHom_inv ψ₁
  have heq : ((Over.pullbackPullbackIsoOfComm h).hom.app A : (Over.pullback i').obj ((Over.pullback g).obj A) ⟶ (Over.pullback t).obj ((Over.pullback i).obj A)) = ψ₀ ≫ ψ₁.inv := by
    dsimp only [ψ₀, ψ₁]; rw [Over.pullbackPullbackIsoOfComm_hom_app, Over.pullbackCompIsoOfEq_hom_app, Category.assoc]; congr 1
    conv_rhs => rw [Over.pullbackCompIsoOfEq_inv_app, eqToHom_refl, Category.id_comp]
  rw [heq]; infer_instance

private lemma isMonHom_of_pullback_map {X Y : Scheme} (s : Y ⟶ X) {A B : Over X} [GrpObj A] [GrpObj B] (f : A ⟶ B) [IsMonHom f] : IsMonHom ((Over.pullback s).map f) :=
  have hw : ((Over.pullback s).map f).left ≫ pullback.fst B.hom s = pullback.fst A.hom s ≫ f.left := (Over.isPullback_pullback_map_left s f).w
  isMonHom_of_fst_eq _ (by rw [hw, ← Category.assoc, pullback_one_left_fst, Category.assoc, ← Over.comp_left, IsMonHom.one_hom f])
    (by conv_lhs => rw [hw, ← Category.assoc, pullback_mul_left_fst, Category.assoc, ← Over.comp_left, IsMonHom.mul_hom f, Over.comp_left, ← Category.assoc]
        congr 1; apply pullback.hom_ext <;> simp)

private lemma isMonHom_baseChange_toOver {K L : Type} [Field K] [Field L] [Algebra K L] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    IsMonHom (eqToHom (A.baseChange_toOver L)) where one_hom := A.baseChange_one L; mul_hom := A.baseChange_mul L

/-! ### 3. Modular Galois & toric base-change helpers -/

section Helpers
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e₀ : F}
  {he : IsOddPolChoice P p0 e₀} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e₀ (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO} {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}

private lemma rm_end_laws (arc : RMGenericArc X z₀) :
    (∀ d, IsMonHom (arc.rmEnd d)) ∧ arc.rmEnd 1 = 𝟙 arc.abelianVariety.toOver ∧
      (∀ a b, arc.rmEnd (a * b) = arc.rmEnd a ≫ arc.rmEnd b) ∧ (∀ a b, arc.rmEnd (a + b) = lift (arc.rmEnd a) (arc.rmEnd b) ≫ MonObj.mul) := by
  let : GrpObj X.A_U := X.abelianScheme.grpObj
  refine ⟨fun d ↦ by have hadd : IsAddMonHom (d • 𝟙 X.A_U) := inferInstance; have : IsMonHom (d • 𝟙 X.A_U : X.A_U ⟶ X.A_U) := ⟨hadd.zero_hom, hadd.add_hom⟩; exact isMonHom_of_pullback_map arc.genPoint (d • 𝟙 X.A_U),
    by change (Over.pullback arc.genPoint).map ((1 : 𝓞 F) • 𝟙 X.A_U) = _; rw [one_smul]; exact (Over.pullback arc.genPoint).map_id X.A_U,
    fun a b ↦ by change (Over.pullback arc.genPoint).map ((a * b) • 𝟙 X.A_U) = (Over.pullback arc.genPoint).map (a • 𝟙 X.A_U) ≫ (Over.pullback arc.genPoint).map (b • 𝟙 X.A_U); rw [← Functor.map_comp, New.ModuleObj.comp_smul, Category.comp_id, smul_smul, mul_comm b a],
    fun a b ↦ by have h0 : ((a + b) • 𝟙 X.A_U : X.A_U ⟶ X.A_U) = (a • 𝟙 X.A_U) * (b • 𝟙 X.A_U) := (by rw [add_smul]; exact (Hom.mul_def _ _).symm); change (Over.pullback arc.genPoint).map ((a + b) • 𝟙 X.A_U) = _; rw [h0, Functor.map_mul, Hom.mul_def]; rfl⟩

private lemma neronEsh_equiv_exists (arc : RMGenericArc X z₀) {V₁ E₁ : Type} [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    [Finite (IsLocalRing.ResidueField V₁)] [Algebra arc.V V₁] [Module.Finite arc.V V₁] [Algebra.Etale arc.V V₁] [IsLocalHom (algebraMap arc.V V₁)]
    [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁] [Algebra arc.E E₁] [Algebra arc.V E₁] [IsScalarTower arc.V V₁ E₁] [IsScalarTower arc.V arc.E E₁]
    (𝒜 : Over (Spec (CommRingCat.of V₁))) [GrpObj 𝒜] [IsCommMonObj 𝒜] (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ (arc.abelianVariety.baseChange E₁).toOver) [IsMonHom e.hom]
    (ι₁ : V₁ →ₐ[arc.V] strictHenselizationDVR arc.V) (hι₁_loc : IsLocalHom ι₁.toRingHom) [Algebra V₁ (strictHenselizationDVR arc.V)]
    (hAlg : ∀ v : V₁, algebraMap V₁ (strictHenselizationDVR arc.V) v = ι₁ v) (f : ℕ)
    (τ₁ : (strictHenselizationDVR arc.V) ≃ₐ[V₁] (strictHenselizationDVR arc.V))
    (hτ₁_pow : ∀ x, τ₁ x = galActionStrictHenselizationDVR arc.V arc.E ((TauCeti.arithFrobLift (adicField arc.V arc.E)) ^ f) x) :
    ∃ neronEshEquiv : Additive (Over.mk (Spec.algebraMap (strictHenselizationDVR arc.V) (FractionRing (strictHenselizationDVR arc.V))) ⟶ ((Over.pullback (Spec.algebraMap V₁ (strictHenselizationDVR arc.V))).mapCommGrp.obj (CommGrp.mk 𝒜)).X) ≃+
      Additive (Over.mk (Spec.algebraMap arc.E (FractionRing (strictHenselizationDVR arc.V))) ⟶ arc.abelianVariety.toOver),
      ∀ z, neronEshEquiv (galoisActionEsh (CommGrp.mk 𝒜) τ₁ z) = rmPointsEshGaloisAction arc ((TauCeti.arithFrobLift (adicField arc.V arc.E)) ^ f) (neronEshEquiv z) := by
  let Vsh := strictHenselizationDVR arc.V; let Esh := FractionRing Vsh; have : IsScalarTower arc.V V₁ Vsh := IsScalarTower.of_algebraMap_eq fun a ↦ (ι₁.commutes a).symm.trans (hAlg ((algebraMap arc.V V₁) a)).symm
  have : IsLocalHom (algebraMap V₁ Vsh) := ⟨fun x hx ↦ IsLocalHom.map_nonunit (f := ι₁.toRingHom) x (by change IsUnit (ι₁ x); rw [← hAlg x]; exact hx)⟩
  have hι₁E_inj : Function.Injective ((algebraMap Vsh Esh).comp ι₁.toRingHom) := (IsFractionRing.injective Vsh Esh).comp (injective_of_finite_algHom_to_inj ι₁ fun a b h ↦ algebraMap_V_Esh_injective arc (by rw [IsScalarTower.algebraMap_apply arc.V Vsh Esh, IsScalarTower.algebraMap_apply arc.V Vsh Esh, h]))
  let ι₁E : E₁ →+* Esh := IsFractionRing.lift hι₁E_inj; have hι₁E_V₁ (v : V₁) : ι₁E (algebraMap V₁ E₁ v) = algebraMap Vsh Esh (ι₁ v) := IsFractionRing.lift_algebraMap hι₁E_inj v
  have hι₁E_E : ι₁E.comp (algebraMap arc.E E₁) = algebraMap arc.E Esh := IsFractionRing.ringHom_ext (A := arc.V) fun a ↦ by simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply arc.V arc.E E₁, ← IsScalarTower.algebraMap_apply arc.V arc.E Esh, IsScalarTower.algebraMap_apply arc.V V₁ E₁, hι₁E_V₁, ι₁.commutes]; rfl
  let σ := TauCeti.arithFrobLift (adicField arc.V arc.E); let τ₁R : Vsh ≃+* Vsh := τ₁.toRingEquiv; have hτ₁_eq : galActionStrictHenselizationDVR arc.V arc.E (σ ^ f) = τ₁R := RingEquiv.ext fun x ↦ (hτ₁_pow x).symm; let τ₁E : Esh ≃+* Esh := IsFractionRing.ringEquivOfRingEquiv τ₁R
  have hτ₁_fix (v : V₁) : τ₁R (ι₁ v) = ι₁ v := by change τ₁ (ι₁ v) = _; rw [← hAlg v, τ₁.commutes]
  have hτ₁E_ι₁E : (τ₁E : Esh →+* Esh).comp ι₁E = ι₁E := IsFractionRing.ringHom_ext (A := V₁) fun v ↦ by change τ₁E (ι₁E (algebraMap V₁ E₁ v)) = _; rw [hι₁E_V₁, IsFractionRing.ringEquivOfRingEquiv_algebraMap, hτ₁_fix v]
  let 𝒜₀ : CommGrp (Over (Spec (CommRingCat.of V₁))) := CommGrp.mk 𝒜; let hsq_Esh : Spec.map (CommRingCat.ofHom ι₁E) ≫ Spec.algebraMap V₁ E₁ = Spec.algebraMap Vsh Esh ≫ Spec.algebraMap V₁ Vsh := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun v ↦ (hι₁E_V₁ v).trans (congrArg (algebraMap Vsh Esh) (hAlg v).symm))
  let hsq_E : Spec.map (CommRingCat.ofHom ι₁E) ≫ Spec.algebraMap arc.E E₁ = Spec.algebraMap arc.E Esh := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hι₁E_E]
  let iso_base₁ : (Over.map (Spec.algebraMap V₁ Vsh)).obj (Over.mk (Spec.algebraMap Vsh Esh)) ≅ (Over.map (Spec.algebraMap V₁ E₁)).obj (Over.mk (Spec.map (CommRingCat.ofHom ι₁E))) := Over.isoMk (Iso.refl _) (by dsimp; rw [Category.id_comp, hsq_Esh])
  let e_iso : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ (Over.pullback (Spec.algebraMap arc.E E₁)).obj arc.abelianVariety.toOver := e ≪≫ eqToIso (arc.abelianVariety.baseChange_toOver E₁)
  have : IsMonHom (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom := by change IsMonHom (eqToHom (arc.abelianVariety.baseChange_toOver E₁)); exact isMonHom_baseChange_toOver arc.abelianVariety (L := E₁)
  have he_iso_mon : IsMonHom e_iso.hom := by dsimp only [e_iso, Iso.trans_hom]; infer_instance
  let e_tgt : ((Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.obj 𝒜₀).X ⟶ ((Over.pullback (Spec.algebraMap arc.E E₁)).mapCommGrp.obj (CommGrp.mk arc.abelianVariety.toOver)).X := e_iso.hom
  let e_inv : ((Over.pullback (Spec.algebraMap arc.E E₁)).mapCommGrp.obj (CommGrp.mk arc.abelianVariety.toOver)).X ⟶ ((Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.obj 𝒜₀).X := e_iso.inv
  have : IsMonHom e_tgt := ⟨by dsimp only [e_tgt]; exact he_iso_mon.one_hom, by dsimp only [e_tgt]; exact he_iso_mon.mul_hom⟩
  let m₁ : ((Over.map (Spec.algebraMap V₁ Vsh)).obj (Over.mk (Spec.algebraMap Vsh Esh)) ⟶ 𝒜) ≃* ((Over.map (Spec.algebraMap V₁ E₁)).obj (Over.mk (Spec.map (CommRingCat.ofHom ι₁E))) ⟶ 𝒜) := { toFun := fun p ↦ iso_base₁.inv ≫ p, invFun := fun q ↦ iso_base₁.hom ≫ q, left_inv := fun _ ↦ (by simp only [Iso.hom_inv_id_assoc]), right_inv := fun _ ↦ (by simp only [Iso.inv_hom_id_assoc]), map_mul' := fun p q ↦ MonObj.comp_mul _ p q }
  let m₂ : (Over.mk (Spec.map (CommRingCat.ofHom ι₁E)) ⟶ ((Over.pullback (Spec.algebraMap V₁ E₁)).mapCommGrp.obj 𝒜₀).X) ≃* (Over.mk (Spec.map (CommRingCat.ofHom ι₁E)) ⟶ ((Over.pullback (Spec.algebraMap arc.E E₁)).mapCommGrp.obj (CommGrp.mk arc.abelianVariety.toOver)).X) :=
    { toFun := fun p ↦ p ≫ e_tgt, invFun := fun q ↦ q ≫ e_inv,
      left_inv := fun p ↦ (by dsimp only; rw [Category.assoc]; exact (congrArg (p ≫ ·) (Over.OverMorphism.ext (congrArg Over.Hom.left e_iso.hom_inv_id))).trans (Category.comp_id p)),
      right_inv := fun q ↦ (by dsimp only; rw [Category.assoc]; exact (congrArg (q ≫ ·) (Over.OverMorphism.ext (congrArg Over.Hom.left e_iso.inv_hom_id))).trans (Category.comp_id q)), map_mul' := fun p q ↦ MonObj.mul_comp p q e_tgt }
  let iso_base₂ : Over.mk (Spec.algebraMap arc.E Esh) ≅ (Over.map (Spec.algebraMap arc.E E₁)).obj (Over.mk (Spec.map (CommRingCat.ofHom ι₁E))) := Over.isoMk (Iso.refl _) (by dsimp; rw [Category.id_comp, hsq_E])
  let m₃ : ((Over.map (Spec.algebraMap arc.E E₁)).obj (Over.mk (Spec.map (CommRingCat.ofHom ι₁E))) ⟶ arc.abelianVariety.toOver) ≃* (Over.mk (Spec.algebraMap arc.E Esh) ⟶ arc.abelianVariety.toOver) :=
    { toFun := fun p ↦ iso_base₂.hom ≫ p, invFun := fun q ↦ iso_base₂.inv ≫ q, left_inv := fun _ ↦ (by simp only [Iso.inv_hom_id_assoc]), right_inv := fun _ ↦ (by simp only [Iso.hom_inv_id_assoc]), map_mul' := fun p q ↦ MonObj.comp_mul _ p q }
  let e₁ := commGrpBaseChangeEquiv (Spec.algebraMap V₁ Vsh) 𝒜₀ (Over.mk (Spec.algebraMap Vsh Esh)); let e₂ := commGrpBaseChangeEquiv (Spec.algebraMap V₁ E₁) 𝒜₀ (Over.mk (Spec.map (CommRingCat.ofHom ι₁E)))
  let e₃ := commGrpBaseChangeEquiv (Spec.algebraMap arc.E E₁) (CommGrp.mk arc.abelianVariety.toOver) (Over.mk (Spec.map (CommRingCat.ofHom ι₁E)))
  let neronEshMul := e₁.trans (m₁.trans (e₂.symm.trans (m₂.trans (e₃.trans m₃))))
  refine ⟨MulEquiv.toAdditive neronEshMul, fun z ↦ Additive.toMul.injective (Over.OverMorphism.ext ?_)⟩
  let βVsh : (Over.map (Spec.algebraMap V₁ Vsh)).obj (Over.mk (Spec.algebraMap Vsh Esh)) ⟶ (Over.map (Spec.algebraMap V₁ Vsh)).obj (Over.mk (Spec.algebraMap Vsh Esh)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (τ₁E : Esh →+* Esh))) (by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun v ↦ by simp only [RingHom.comp_apply, RingHom.coe_coe, τ₁E, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; apply congrArg (algebraMap Vsh Esh); rw [hAlg v]; exact hτ₁_fix v))
  let βE : Over.mk (Spec.map (CommRingCat.ofHom ι₁E)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom ι₁E)) := Over.homMk (Spec.map (CommRingCat.ofHom (τ₁E : Esh →+* Esh))) (by dsimp; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ₁E_ι₁E])
  let p : Over.mk (Spec.algebraMap Vsh Esh) ⟶ ((Over.pullback (Spec.algebraMap V₁ Vsh)).mapCommGrp.obj 𝒜₀).X := Additive.toMul z
  have h1 : e₁ (Additive.toMul (galoisActionEsh 𝒜₀ τ₁ z)) = βVsh ≫ e₁ p := e₁.apply_symm_apply _
  have h2 : m₁ (βVsh ≫ e₁ p) = (Over.map (Spec.algebraMap V₁ E₁)).map βE ≫ m₁ (e₁ p) := Over.OverMorphism.ext (by simp only [m₁, MulEquiv.coe_mk, Equiv.coe_fn_mk, Over.comp_left, Over.homMk_left, Over.map_map_left, βVsh, βE]; rw [show iso_base₁.inv.left = 𝟙 _ from rfl, Category.id_comp, Category.id_comp])
  have h3 : e₂.symm ((Over.map (Spec.algebraMap V₁ E₁)).map βE ≫ m₁ (e₁ p)) = βE ≫ e₂.symm (m₁ (e₁ p)) := e₂.injective (by rw [MulEquiv.apply_symm_apply, commGrpBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply])
  have h4 : m₃ (e₃ (m₂ (βE ≫ e₂.symm (m₁ (e₁ p))))) = rmGalSpecEsh arc (σ ^ f) ≫ m₃ (e₃ (m₂ (e₂.symm (m₁ (e₁ p))))) := by
    rw [show m₂ (βE ≫ e₂.symm (m₁ (e₁ p))) = βE ≫ m₂ (e₂.symm (m₁ (e₁ p))) from Over.OverMorphism.ext (by dsimp only [m₂, MulEquiv.coe_mk, Equiv.coe_fn_mk]; simp only [Over.comp_left, Category.assoc]), commGrpBaseChangeEquiv_naturality]
    apply Over.OverMorphism.ext; dsimp only [m₃, e₃, MulEquiv.coe_mk, Equiv.coe_fn_mk, βE, rmGalSpecEsh, τ₁E]; simp only [Over.comp_left, Over.map_map_left, Over.homMk_left, RingEquiv.toRingHom_eq_coe]; rw [show iso_base₂.hom.left = 𝟙 _ from rfl, Category.id_comp, Category.id_comp, ← hτ₁_eq]
  rw [show Additive.toMul ((MulEquiv.toAdditive neronEshMul) (galoisActionEsh 𝒜₀ τ₁ z)) = m₃ (e₃ (m₂ (e₂.symm (m₁ (e₁ (Additive.toMul (galoisActionEsh 𝒜₀ τ₁ z))))))) from rfl, show Additive.toMul (rmPointsEshGaloisAction arc (σ ^ f) (MulEquiv.toAdditive neronEshMul z)) = rmGalSpecEsh arc (σ ^ f) ≫ m₃ (e₃ (m₂ (e₂.symm (m₁ (e₁ p))))) from rfl]
  exact congrArg Over.Hom.left ((congrArg (fun x ↦ m₃ (e₃ (m₂ (e₂.symm (m₁ x))))) h1).trans <| (congrArg (fun x ↦ m₃ (e₃ (m₂ (e₂.symm x)))) h2).trans <| (congrArg (fun x ↦ m₃ (e₃ (m₂ x))) h3).trans h4)

private lemma toric_baseChange_witness (arc : RMGenericArc X z₀) {V₁ E₁ : Type} [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    [Finite (IsLocalRing.ResidueField V₁)] [Algebra arc.V V₁] [Module.Finite arc.V V₁] [Algebra.Etale arc.V V₁] [IsLocalHom (algebraMap arc.V V₁)]
    [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁] [Algebra arc.E E₁] [Algebra arc.V E₁] [IsScalarTower arc.V V₁ E₁] [IsScalarTower arc.V arc.E E₁]
    (𝒜 : Over (Spec (CommRingCat.of V₁))) [GrpObj 𝒜] [IsCommMonObj 𝒜] [SmoothOfRelativeDimension (Module.finrank ℚ F) 𝒜.hom] [IsSeparated 𝒜.hom] [QuasiCompact 𝒜.hom]
    (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ (arc.abelianVariety.baseChange E₁).toOver) [IsMonHom e.hom] (act : 𝓞 F → (𝒜 ⟶ 𝒜))
    (hN₁ : NeronMappingProperty (Spec.algebraMap (strictHenselizationDVR V₁) (FractionRing (strictHenselizationDVR V₁))) ((Over.pullback (Spec.algebraMap V₁ (strictHenselizationDVR V₁))).obj 𝒜))
    (hact_mon : ∀ d, IsMonHom (act d)) (hact_one : act 1 = 𝟙 𝒜) (hact_mul : ∀ a b, act (a * b) = act a ≫ act b) (hact_add : ∀ a b, act (a + b) = lift (act a) (act b) ≫ MonObj.mul)
    (hact_compat : ∀ d, (Over.pullback (Spec.algebraMap V₁ E₁)).map (act d) ≫ e.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E₁) = e.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E₁) ≫ (Over.pullback (Spec.algebraMap arc.E E₁)).map (arc.rmEnd d))
    (G : Over (Spec (CommRingCat.of (IsLocalRing.ResidueField V₁)))) [GrpObj G] (j : G ⟶ ((Over.pullback (Spec.algebraMap V₁ (IsLocalRing.ResidueField V₁))).mapCommGrp.obj (CommGrp.mk 𝒜)).X)
    [IsOpenImmersion j.left] [IsMonHom j] (k' : Type) [Field k'] [Algebra (IsLocalRing.ResidueField V₁) k'] [Finite k']
    (eT : (TauCeti.SplitTorus.groupScheme k' (Fin (Module.finrank ℚ F))).X ≅ (Over.pullback (Spec.algebraMap (IsLocalRing.ResidueField V₁) k')).obj G) [IsMonHom eT.hom] : RMArcPurelyToric arc := by
  let g := Module.finrank ℚ F; let k₁ := IsLocalRing.ResidueField V₁; obtain ⟨V', _, _, _, _, _, _, _, _, ⟨eRes⟩⟩ := exists_finite_etale_dvr_of_finite_field_ext V₁ k'; let E' := FractionRing V'
  let : Algebra arc.V V' := ((algebraMap V₁ V').comp (algebraMap arc.V V₁)).toAlgebra; have : IsScalarTower arc.V V₁ V' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite arc.V V' := Module.Finite.trans V₁ V'; have : Algebra.Etale arc.V V' := Algebra.Etale.comp arc.V V₁ V'; have : IsLocalHom (algebraMap arc.V V') := ⟨fun x hx ↦ IsLocalHom.map_nonunit (f := algebraMap arc.V V₁) x (IsLocalHom.map_nonunit (f := algebraMap V₁ V') (algebraMap arc.V V₁ x) hx)⟩; have : Module.FaithfullyFlat V₁ V' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hV₁E'_inj : Function.Injective ((algebraMap V' E').comp (algebraMap V₁ V')) := (IsFractionRing.injective V' E').comp (FaithfulSMul.algebraMap_injective V₁ V')
  let : Algebra E₁ E' := (IsFractionRing.lift hV₁E'_inj).toAlgebra; have hE₁E'_V₁ (v : V₁) : algebraMap E₁ E' (algebraMap V₁ E₁ v) = algebraMap V' E' (algebraMap V₁ V' v) := IsFractionRing.lift_algebraMap hV₁E'_inj v
  let : Algebra arc.E E' := ((algebraMap E₁ E').comp (algebraMap arc.E E₁)).toAlgebra; have : IsScalarTower arc.V V' E' := inferInstance
  have : IsScalarTower arc.V arc.E E' := ⟨fun a x e ↦ by simp only [Algebra.smul_def, map_mul, mul_assoc]; congr 1; change algebraMap E₁ E' (algebraMap arc.E E₁ (algebraMap arc.V arc.E a)) = algebraMap arc.V E' a; rw [← IsScalarTower.algebraMap_apply arc.V arc.E E₁, IsScalarTower.algebraMap_apply arc.V V₁ E₁, hE₁E'_V₁]; exact (IsScalarTower.algebraMap_apply arc.V V' E' a).symm⟩
  have : Smooth 𝒜.hom := SmoothOfRelativeDimension.smooth g 𝒜.hom; let 𝒜' := (Over.pullback (Spec.algebraMap V₁ V')).obj 𝒜; have : Smooth 𝒜'.hom := inferInstanceAs (Smooth (pullback.snd 𝒜.hom (Spec.algebraMap V₁ V'))); have : IsSeparated 𝒜'.hom := inferInstanceAs (IsSeparated (pullback.snd 𝒜.hom (Spec.algebraMap V₁ V'))); have : QuasiCompact 𝒜'.hom := inferInstanceAs (QuasiCompact (pullback.snd 𝒜.hom (Spec.algebraMap V₁ V')))
  let hsq_E' : Spec.algebraMap V' E' ≫ Spec.algebraMap V₁ V' = Spec.algebraMap E₁ E' ≫ Spec.algebraMap V₁ E₁ := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun v ↦ (hE₁E'_V₁ v).symm)
  let htri_E : Spec.algebraMap E₁ E' ≫ Spec.algebraMap arc.E E₁ = Spec.algebraMap arc.E E' := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let pp_E' : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜' ⟶ (Over.pullback (Spec.algebraMap E₁ E')).obj ((Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜) := (Over.pullbackPullbackIsoOfComm hsq_E').hom.app 𝒜
  let c_E : (Over.pullback (Spec.algebraMap E₁ E')).obj ((Over.pullback (Spec.algebraMap arc.E E₁)).obj arc.abelianVariety.toOver) ⟶ (Over.pullback (Spec.algebraMap arc.E E')).obj arc.abelianVariety.toOver := (Over.pullbackCompIsoOfEq htri_E).hom.app arc.abelianVariety.toOver
  let e' : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜' ≅ (arc.abelianVariety.baseChange E').toOver := ((Over.pullbackPullbackIsoOfComm hsq_E').app 𝒜) ≪≫ ((Over.pullback (Spec.algebraMap E₁ E')).mapIso e) ≪≫ ((Over.pullback (Spec.algebraMap E₁ E')).mapIso (eqToIso (arc.abelianVariety.baseChange_toOver E₁))) ≪≫ ((Over.pullbackCompIsoOfEq htri_E).app arc.abelianVariety.toOver) ≪≫ (eqToIso (arc.abelianVariety.baseChange_toOver E')).symm
  have he'_mon : IsMonHom e'.hom := by
    have : IsMonHom pp_E' := isMonHom_pullbackPullbackIsoOfComm_hom hsq_E' 𝒜; have := isMonHom_of_pullback_map (Spec.algebraMap E₁ E') e.hom; have : IsMonHom (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom := by change IsMonHom (eqToHom (arc.abelianVariety.baseChange_toOver E₁)); exact isMonHom_baseChange_toOver arc.abelianVariety (L := E₁)
    have := isMonHom_of_pullback_map (Spec.algebraMap E₁ E') (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom; have : IsMonHom c_E := isMonHom_pullbackCompIsoOfEq_hom htri_E arc.abelianVariety.toOver; have : IsMonHom (eqToIso (arc.abelianVariety.baseChange_toOver E')).hom := by change IsMonHom (eqToHom (arc.abelianVariety.baseChange_toOver E')); exact isMonHom_baseChange_toOver arc.abelianVariety (L := E')
    have := isMonHom_inv (eqToIso (arc.abelianVariety.baseChange_toOver E')); change IsMonHom (pp_E' ≫ (Over.pullback (Spec.algebraMap E₁ E')).map e.hom ≫ (Over.pullback (Spec.algebraMap E₁ E')).map (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom ≫ c_E ≫ (eqToIso (arc.abelianVariety.baseChange_toOver E')).inv); have := CategoryTheory.instIsMonHomComp c_E (eqToIso (arc.abelianVariety.baseChange_toOver E')).inv; have := CategoryTheory.instIsMonHomComp ((Over.pullback (Spec.algebraMap E₁ E')).map (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom) (c_E ≫ (eqToIso (arc.abelianVariety.baseChange_toOver E')).inv); have := CategoryTheory.instIsMonHomComp ((Over.pullback (Spec.algebraMap E₁ E')).map e.hom) ((Over.pullback (Spec.algebraMap E₁ E')).map (eqToIso (arc.abelianVariety.baseChange_toOver E₁)).hom ≫ c_E ≫ (eqToIso (arc.abelianVariety.baseChange_toOver E')).inv); exact CategoryTheory.instIsMonHomComp pp_E' _
  let act' : 𝓞 F → (𝒜' ⟶ 𝒜') := fun d ↦ (Over.pullback (Spec.algebraMap V₁ V')).map (act d)
  have hact'_compat (d : 𝓞 F) : (Over.pullback (Spec.algebraMap V' E')).map (act' d) ≫ e'.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E') = e'.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E') ≫ (Over.pullback (Spec.algebraMap arc.E E')).map (arc.rmEnd d) := by
    have he_eq : e'.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E') = (Over.pullbackPullbackIsoOfComm hsq_E').hom.app 𝒜 ≫ (Over.pullback (Spec.algebraMap E₁ E')).map (e.hom ≫ eqToHom (arc.abelianVariety.baseChange_toOver E₁)) ≫ (Over.pullbackCompIsoOfEq htri_E).hom.app arc.abelianVariety.toOver := by simp only [e', Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_comp]
    have hnat1 : (Over.pullback (Spec.algebraMap V' E')).map ((Over.pullback (Spec.algebraMap V₁ V')).map (act d)) ≫ (Over.pullbackPullbackIsoOfComm hsq_E').hom.app 𝒜 = (Over.pullbackPullbackIsoOfComm hsq_E').hom.app 𝒜 ≫ (Over.pullback (Spec.algebraMap E₁ E')).map ((Over.pullback (Spec.algebraMap V₁ E₁)).map (act d)) := (Over.pullbackPullbackIsoOfComm hsq_E').hom.naturality (act d)
    have hnat2 : (Over.pullback (Spec.algebraMap E₁ E')).map ((Over.pullback (Spec.algebraMap arc.E E₁)).map (arc.rmEnd d)) ≫ (Over.pullbackCompIsoOfEq htri_E).hom.app arc.abelianVariety.toOver = (Over.pullbackCompIsoOfEq htri_E).hom.app arc.abelianVariety.toOver ≫ (Over.pullback (Spec.algebraMap arc.E E')).map (arc.rmEnd d) := (Over.pullbackCompIsoOfEq htri_E).hom.naturality (arc.rmEnd d)
    rw [← Category.assoc e'.hom, he_eq]; dsimp only [act']; rw [← Category.assoc, hnat1, Category.assoc]; conv_lhs => rhs; rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hact_compat d, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, hnat2]
    rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
  let k'₁ := IsLocalRing.ResidueField V'; let : Algebra k' k'₁ := eRes.symm.toRingHom.toAlgebra
  have htri_k : Spec.algebraMap k' k'₁ ≫ Spec.algebraMap k₁ k' = Spec.algebraMap k₁ k'₁ := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun x ↦ eRes.symm.commutes x)
  have hsq_k : Spec.algebraMap V' k'₁ ≫ Spec.algebraMap V₁ V' = Spec.algebraMap k₁ k'₁ ≫ Spec.algebraMap V₁ k₁ := by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun v ↦ (IsLocalRing.ResidueField.algebraMap_residue (R := V₁) (S := V') v).symm)
  let φ_tor : (TauCeti.SplitTorus.groupScheme k'₁ (Fin g)).X ⟶ (Over.pullback (Spec.algebraMap k' k'₁)).obj (TauCeti.SplitTorus.groupScheme k' (Fin g)).X := (splitTorusBaseChangeIso k' k'₁ g).hom.hom.hom
  let c_k : (Over.pullback (Spec.algebraMap k' k'₁)).obj ((Over.pullback (Spec.algebraMap k₁ k')).obj G) ⟶ (Over.pullback (Spec.algebraMap k₁ k'₁)).obj G := (Over.pullbackCompIsoOfEq htri_k).hom.app G
  let pp_k : (Over.pullback (Spec.algebraMap V' k'₁)).obj 𝒜' ≅ (Over.pullback (Spec.algebraMap k₁ k'₁)).obj ((Over.pullback (Spec.algebraMap V₁ k₁)).obj 𝒜) :=
    { hom := (Over.pullbackPullbackIsoOfComm hsq_k).hom.app 𝒜, inv := (Over.pullbackPullbackIsoOfComm hsq_k).inv.app 𝒜, hom_inv_id := ((Over.pullbackPullbackIsoOfComm hsq_k).app 𝒜).hom_inv_id, inv_hom_id := ((Over.pullbackPullbackIsoOfComm hsq_k).app 𝒜).inv_hom_id }
  let j_k : G ⟶ (Over.pullback (Spec.algebraMap V₁ k₁)).obj 𝒜 := j
  let j' : (TauCeti.SplitTorus.groupScheme k'₁ (Fin g)).X ⟶ (Over.pullback (Spec.algebraMap V' k'₁)).obj 𝒜' := φ_tor ≫ (Over.pullback (Spec.algebraMap k' k'₁)).map eT.hom ≫ c_k ≫ (Over.pullback (Spec.algebraMap k₁ k'₁)).map j_k ≫ pp_k.inv
  have hj'_open : IsOpenImmersion j'.left := by have : IsIso φ_tor := by change IsIso ((Grp.forget₂Mon _ ⋙ Mon.forget _).map (splitTorusBaseChangeIso k' k'₁ g).hom); infer_instance
                                                have : IsIso φ_tor.left := inferInstance; have : IsIso ((Over.pullback (Spec.algebraMap k' k'₁)).map eT.hom).left := inferInstance; have : IsIso c_k.left := inferInstance; have : IsIso pp_k.inv.left := inferInstance; have : IsOpenImmersion j_k.left := ‹IsOpenImmersion j.left›; have : IsOpenImmersion ((Over.pullback (Spec.algebraMap k₁ k'₁)).map j_k).left := MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left (Spec.algebraMap k₁ k'₁) j_k).flip ‹_›; dsimp only [j']; rw [Over.comp_left, Over.comp_left, Over.comp_left, Over.comp_left]; infer_instance
  have hj'_mon : IsMonHom j' := by have : IsMonHom φ_tor := ⟨(splitTorusBaseChangeIso k' k'₁ g).hom.hom.isMonHom_hom.one_hom, (splitTorusBaseChangeIso k' k'₁ g).hom.hom.isMonHom_hom.mul_hom⟩; have : IsMonHom j_k := ⟨‹IsMonHom j›.one_hom, ‹IsMonHom j›.mul_hom⟩; have := isMonHom_of_pullback_map (Spec.algebraMap k' k'₁) eT.hom; have : IsMonHom c_k := isMonHom_pullbackCompIsoOfEq_hom htri_k G; have := isMonHom_of_pullback_map (Spec.algebraMap k₁ k'₁) j_k; have : IsMonHom pp_k.hom := isMonHom_pullbackPullbackIsoOfComm_hom hsq_k 𝒜; have := isMonHom_inv pp_k; dsimp only [j']; have := CategoryTheory.instIsMonHomComp ((Over.pullback (Spec.algebraMap k₁ k'₁)).map j_k) pp_k.inv; have := CategoryTheory.instIsMonHomComp c_k ((Over.pullback (Spec.algebraMap k₁ k'₁)).map j_k ≫ pp_k.inv); have := CategoryTheory.instIsMonHomComp ((Over.pullback (Spec.algebraMap k' k'₁)).map eT.hom) (c_k ≫ (Over.pullback (Spec.algebraMap k₁ k'₁)).map j_k ≫ pp_k.inv); exact CategoryTheory.instIsMonHomComp φ_tor _
  exact ⟨V', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜', inferInstance, inferInstance, inferInstance, inferInstance, e', he'_mon, act', neronMappingProperty_baseChange_of_finite_etale 𝒜 hN₁, fun d ↦ isMonHom_of_pullback_map _ (act d), by dsimp only [act']; rw [hact_one, CategoryTheory.Functor.map_id], fun a b ↦ by dsimp only [act']; rw [hact_mul, CategoryTheory.Functor.map_comp], fun a b ↦ by dsimp only [act']; rw [hact_add, ← Hom.mul_def, CategoryTheory.Functor.map_mul, Hom.mul_def], hact'_compat, ⟨j', hj'_open, hj'_mon⟩⟩

end Helpers

/-! ### 4. Main Theorem: Discharging `I_Dich X` -/

/-- **Main Milestone 2 Theorem**: discharges `I_Dich X` for any `RMConcreteFamily X` from `NeronExistsSh`, `ChevalleyLite`, `MulByDegree`, and the four S1/S2 geometric interfaces. -/
theorem i_dich_of_interfaces
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hNeron : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (A : TauCeti.AlgebraicGeometry.AbelianVariety (FractionRing (strictHenselizationDVR V))), NeronExistsSh V A)
    (hChev : ∀ (k : Type) [Field k] [PerfectField k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G]
      [Smooth G.hom] [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom], ChevalleyLite k G)
    (hMul : ∀ (K : Type) [Field K] (B : TauCeti.AlgebraicGeometry.AbelianVariety K), MulByDegree K B)
    (hSpread : NeronSpreadOutProp (𝓞 F)) (hIdComp : NeronIdentityComponentProp (𝓞 F)) (hEllDiv : EllDivisibleTateRankProp) (hFrobTorus : FrobScalarTorusProp (𝓞 F)) : I_Dich X := by
  intro z₀ arc; obtain ⟨ℓ, hℓ_prime, hℓr, hℓ_unitV, _, hℓ_cop⟩ := exists_odd_prime_dvd_r_isUnit arc hT; have : Fact ℓ.Prime := ⟨hℓ_prime⟩; set g : ℕ := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g arc.abelianVariety.toOver.hom := inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd X.A_U.hom arc.genPoint))
  obtain ⟨hrm_mon, hrm_one, hrm_mul, hrm_add⟩ := rm_end_laws arc
  obtain ⟨V₁, _, _, _, _, _, _, _, _, E₁, _, _, _, _, _, _, _, 𝒜, _, _, _, _, _, e, he_mon, act, hN₁, hact_mon, hact_one, hact_mul, hact_add, hact_compat⟩ := hSpread arc.V arc.E arc.abelianVariety g arc.rmEnd hrm_mon hrm_one hrm_mul hrm_add (hNeron arc.V _)
  let Vsh := strictHenselizationDVR arc.V; obtain ⟨ι₁, hι₁_loc, eSh, f, _, hcard_k₁, hτ₁_fix, hτ₁_frob⟩ := exists_strictHenselization_compat_of_finite_etale arc V₁
  let : Algebra V₁ Vsh := ι₁.toRingHom.toAlgebra; have : IsScalarTower arc.V V₁ Vsh := IsScalarTower.of_algebraMap_eq fun a ↦ (ι₁.commutes a).symm; have : IsLocalHom (algebraMap V₁ Vsh) := hι₁_loc
  let σ := TauCeti.arithFrobLift (adicField arc.V arc.E); let τ₁Alg : Vsh ≃ₐ[V₁] Vsh := { (galActionStrictHenselizationDVR arc.V arc.E σ) ^ f with commutes' := hτ₁_fix }
  let 𝒜₀ : CommGrp (Over (Spec (CommRingCat.of V₁))) := CommGrp.mk 𝒜; have : Smooth 𝒜.hom := SmoothOfRelativeDimension.smooth g 𝒜.hom; have hN_Vsh := neronMappingProperty_of_algEquiv eSh 𝒜 hN₁
  let 𝒜_Vsh := (Over.pullback (Spec.algebraMap V₁ Vsh)).mapCommGrp.obj 𝒜₀; have : Smooth 𝒜_Vsh.X.hom := by rw [Functor.mapCommGrp_obj_X]; dsimp; infer_instance
  obtain ⟨neronEshEquiv, hneronEsh_gal⟩ := neronEsh_equiv_exists arc 𝒜 e ι₁ hι₁_loc (fun _ ↦ rfl) f τ₁Alg fun x ↦ congrArg (fun φ : Vsh ≃+* Vsh ↦ φ x) (galActionStrictHenselizationDVR_pow arc.V arc.E σ f).symm
  let k₁ := IsLocalRing.ResidueField V₁; let Kbar := IsLocalRing.ResidueField Vsh; let 𝒜k := (Over.pullback (Spec.algebraMap V₁ k₁)).mapCommGrp.obj 𝒜₀
  obtain ⟨G, _, _, _, _, _, _, _, j, hj_open, hj_mon, ⟨actG, hactG_mon, hactG_one, hactG_mul, hactG_add, _⟩, hfin_coker, hgood⟩ := hIdComp V₁ E₁ (arc.abelianVariety.baseChange E₁) g 𝒜 e act hN₁ hact_mon hact_one hact_mul hact_add
  have : Smooth G.hom := SmoothOfRelativeDimension.smooth g G.hom; have : IsAlgClosed Kbar := IsAlgClosed.of_ringEquiv _ _ (strictHenselizationResidueEquiv arc.V).symm
  have hℓ_unitV₁ : IsUnit (ℓ : V₁) := by simpa only [map_natCast] using hℓ_unitV.map (algebraMap arc.V V₁)
  have hℓ_unitVsh : IsUnit (ℓ : Vsh) := by simpa only [map_natCast] using hℓ_unitV.map (algebraMap arc.V Vsh)
  have hℓ_k₁ : (ℓ : k₁) ≠ 0 := by simpa only [map_natCast] using (hℓ_unitV₁.map (IsLocalRing.residue V₁)).ne_zero
  let : Fintype k₁ := Fintype.ofFinite k₁; let p := ringChar k₁; have hp_ne : p ≠ 0 := fun h0 ↦ by have : CharP k₁ 0 := ringChar.of_eq h0; have : CharZero k₁ := CharP.charP_to_charZero _; exact not_finite k₁
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k₁ _).resolve_right hp_ne⟩; obtain ⟨a₁, _, ha₁'⟩ := FiniteField.card k₁ p; have ha₁ : Nat.card k₁ = p ^ (a₁ : ℕ) := by rw [Nat.card_eq_fintype_card, ha₁']
  let jPts := postcompAddHom (Over.mk (Spec.algebraMap k₁ Kbar)) (InducedCategory.homMk (Grp.homMk j) : CommGrp.mk G ⟶ 𝒜k)
  have hjPts_inj : Function.Injective jPts := fun x y hxy ↦ Additive.toMul.injective <| Over.OverMorphism.ext <| (cancel_mono j.left).1 <| congrArg (fun z ↦ (Additive.toMul z).left) hxy
  have hSpecRes : Spec.algebraMap k₁ Kbar = Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V₁ Vsh))) := rfl
  let e_res : Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ 𝒜k.X) ≃+ Additive (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V₁ Vsh)))) ⟶ 𝒜k.X) :=
    MulEquiv.toAdditive { toFun := fun p ↦ eqToHom (congrArg Over.mk hSpecRes.symm) ≫ p, invFun := fun q ↦ eqToHom (congrArg Over.mk hSpecRes) ≫ q, left_inv := fun _ ↦ (by simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]), right_inv := fun _ ↦ (by simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]), map_mul' := fun p q ↦ MonObj.comp_mul _ p q }
  let Φ_nh := (neronHenselTateEquiv 𝒜_Vsh hN_Vsh hℓ_unitVsh).trans (TauCeti.TateModule.mapLinearEquiv (specialFiberPointEquiv (Vsh := Vsh) 𝒜₀))
  let Ψ := (tateModuleEquivOfFiniteCokernel jPts hjPts_inj (hfin_coker Kbar) ℓ).trans <| (TauCeti.TateModule.mapLinearEquiv e_res).trans <| Φ_nh.symm.trans (TauCeti.TateModule.mapLinearEquiv neronEshEquiv)
  rcases rm_monodromy_tate_dichotomy arc hℓr hℓ_cop (hMul _ _) with h_inert | ⟨t, ht0, ht_fix, ht_frob⟩
  · left; have hbij_esh : Function.Bijective (rmTateEshToTate arc ℓ) := ⟨rmTateEshToTate_injective arc ℓ, fun x ↦ (mem_range_rmTateEshToTate_iff arc ℓ (hMul _ _) x).mpr fun k_g hk_g ↦ by rw [h_inert k_g hk_g]; rfl⟩
    have hfin_G : Module.finrank ℤ_[ℓ] (TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ G))) = 2 * g := by rw [(Ψ.trans (LinearEquiv.ofBijective (rmTateEshToTate arc ℓ) hbij_esh)).finrank_eq, finrank_rmTateModule arc ℓ (hMul _ _)]
    obtain ⟨t₀, u₀, a₀, _, hrank, hprop⟩ := hEllDiv k₁ G g Kbar ℓ hℓ_k₁ (hChev k₁ G) (hMul k₁); rw [hfin_G] at hrank; obtain ⟨𝒜_ab, ⟨e_ab⟩⟩ := hgood (hprop (by omega))
    exact ⟨V₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜_ab, ⟨e_ab⟩⟩
  · right; obtain ⟨t_sh, ht_sh⟩ := (mem_range_rmTateEshToTate_iff arc ℓ (hMul _ _) t).mpr ht_fix; let w := Ψ.symm t_sh
    have hw0 : w ≠ 0 := fun hw ↦ ht0 <| by have h := congrArg Ψ hw; rw [map_zero, Ψ.apply_symm_apply] at h; rw [← ht_sh, h, map_zero]
    let FrobG := TauCeti.TateModule.mapLinearMap (p := ℓ) (postcompAddHom (Over.mk (Spec.algebraMap k₁ Kbar)) (qPowerFrobeniusCommGrpHom k₁ (a₁ : ℕ) ha₁ (CommGrp.mk G)))
    have hΨ_frob (z : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ G))) : Ψ (FrobG z) = TauCeti.TateModule.mapLinearMap (rmPointsEshGaloisAction arc (σ ^ f)) (Ψ z) := by
      let Frob𝒜k := TauCeti.TateModule.mapLinearMap (p := ℓ) (postcompAddHom (Over.mk (Spec.algebraMap k₁ Kbar)) (qPowerFrobeniusCommGrpHom k₁ (a₁ : ℕ) ha₁ 𝒜k))
      let Frob𝒜k' := TauCeti.TateModule.mapLinearMap (p := ℓ) (postcompAddHom (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V₁ Vsh))))) (qPowerFrobeniusCommGrpHom k₁ (a₁ : ℕ) ha₁ 𝒜k))
      have h1 : tateModuleEquivOfFiniteCokernel jPts hjPts_inj (hfin_coker Kbar) ℓ (FrobG z) = Frob𝒜k (tateModuleEquivOfFiniteCokernel jPts hjPts_inj (hfin_coker Kbar) ℓ z) := by refine TauCeti.TateModule.ext fun k ↦ Subtype.ext <| Additive.toMul.injective ?_; simp only [tateModuleEquivOfFiniteCokernel_apply, FrobG, Frob𝒜k, TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]; change (Additive.toMul _ ≫ _) ≫ j = (Additive.toMul _ ≫ j) ≫ _; rw [Category.assoc, Category.assoc]; congr 1; exact (comp_qPowerFrobeniusOver k₁ (a₁ : ℕ) ha₁ j).symm
      have h2 (u) : TauCeti.TateModule.mapLinearEquiv (p := ℓ) e_res (Frob𝒜k u) = Frob𝒜k' (TauCeti.TateModule.mapLinearEquiv (p := ℓ) e_res u) := by refine TauCeti.TateModule.ext fun k ↦ Subtype.ext <| Additive.toMul.injective ?_; simp only [TauCeti.TateModule.mapLinearEquiv_apply, Frob𝒜k, Frob𝒜k', TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]; change eqToHom (congrArg Over.mk hSpecRes.symm) ≫ (Additive.toMul (TauCeti.TateModule.proj k u : Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ 𝒜k.X)) ≫ _) = (eqToHom (congrArg Over.mk hSpecRes.symm) ≫ Additive.toMul (TauCeti.TateModule.proj k u : Additive (Over.mk (Spec.algebraMap k₁ Kbar) ⟶ 𝒜k.X))) ≫ _; exact (Category.assoc _ _ _).symm
      have h3 (u) : Φ_nh.symm (Frob𝒜k' u) = TauCeti.TateModule.mapLinearMap (p := ℓ) (galoisActionEsh 𝒜₀ τ₁Alg) (Φ_nh.symm u) := Φ_nh.injective (by conv_lhs => rw [Φ_nh.apply_symm_apply, ← Φ_nh.apply_symm_apply u]; exact (neronHenselTateEquiv_frobenius_compat (V := V₁) (Vsh := Vsh) (a₁ : ℕ) ha₁ 𝒜₀ hN_Vsh τ₁Alg (fun x ↦ by rw [← ha₁]; exact hτ₁_frob x) hℓ_unitVsh (Φ_nh.symm u)).symm)
      have h4 (u) : TauCeti.TateModule.mapLinearEquiv (p := ℓ) neronEshEquiv (TauCeti.TateModule.mapLinearMap (p := ℓ) (galoisActionEsh 𝒜₀ τ₁Alg) u) = TauCeti.TateModule.mapLinearMap (p := ℓ) (rmPointsEshGaloisAction arc (σ ^ f)) (TauCeti.TateModule.mapLinearEquiv (p := ℓ) neronEshEquiv u) := by refine TauCeti.TateModule.ext fun k ↦ Subtype.ext ?_; simp only [TauCeti.TateModule.mapLinearEquiv_apply, TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]; exact hneronEsh_gal _
      dsimp only [Ψ, LinearEquiv.trans_apply]; rw [h1, h2, h3, h4]
    have hw_frob : FrobG (FrobG w) = ((Nat.card k₁ : ℤ_[ℓ]) ^ 2) • w := by
      apply Ψ.injective; apply rmTateEshToTate_injective arc ℓ; rw [hΨ_frob, hΨ_frob, rmTateEshToTate_galois, rmTateEshToTate_galois, show Ψ w = t_sh from Ψ.apply_symm_apply t_sh, ht_sh]
      rw [show (rmLocalGaloisRep arc ℓ (σ ^ f)) ((rmLocalGaloisRep arc ℓ (σ ^ f)) t) = (rmLocalGaloisRep arc ℓ (σ ^ f * σ ^ f)) t from (congrArg (fun φ ↦ φ t) (map_mul (rmLocalGaloisRep arc ℓ) (σ ^ f) (σ ^ f))).symm]
      have hpow_frob (m : ℕ) : rmLocalGaloisRep arc ℓ ((σ * σ) ^ m) t = ((Nat.card (IsLocalRing.ResidueField arc.V) : ℤ_[ℓ]) ^ (2 * m)) • t := by
        induction m with | zero => rw [pow_zero, map_one, mul_zero, pow_zero, one_smul]; rfl | succ m ih => rw [pow_succ, map_mul]; change (rmLocalGaloisRep arc ℓ ((σ * σ) ^ m)) ((rmLocalGaloisRep arc ℓ (σ * σ)) t) = _; rw [ht_frob, map_smul, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm 2]
      rw [show σ ^ f * σ ^ f = (σ * σ) ^ f from (Commute.refl σ).mul_pow f ▸ rfl, hpow_frob f, hcard_k₁, Nat.cast_pow, pow_mul', map_smul, map_smul, Ψ.apply_symm_apply, ht_sh]
    obtain ⟨X_tor, _, _, _, _, hX1, hXg, hX_split⟩ := hFrobTorus k₁ (a₁ : ℕ) ha₁ G g actG hactG_mon hactG_one hactG_mul hactG_add (hChev k₁ G) (hMul k₁) Kbar ℓ hℓ_k₁ ⟨w, hw0, hw_frob⟩
    obtain ⟨k', _, _, _, eT, heT_mon⟩ := hX_split (by rcases rm_toric_rank_dichotomy (F := F) (X := X_tor) hXg with h0 | heq <;> [omega; exact heq])
    exact toric_baseChange_witness arc 𝒜 e act hN₁ hact_mon hact_one hact_mul hact_add hact_compat G j k' eT

end Lib.NumberTheory.SemistableReduction
