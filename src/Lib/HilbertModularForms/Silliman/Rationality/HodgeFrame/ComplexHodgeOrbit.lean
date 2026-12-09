module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSheaf
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeEval
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Complex Hodge Line Basis `dzWedge` & Transformation under Linear Maps (`ComplexHodgeOrbit`)

Constructs:
1. `cotangentCoordEquiv u`: `Γ(cotangentAtZero A, ⊤) ≃ₗ[ℂ] (Fin g → ℂ)` and `cotangentBasis u`.
2. `cotangentDetIso A g`: `⋀^g (cotangentAtZero A) ≅ (hodgeLine ℂ A g).obj`.
3. `dzWedge u : Γ((hodgeLine ℂ A g).obj, ⊤)`, `dzWedge_ne_zero u`, and
   `dzWedge_comp`: `dzWedge u₂ = Φ.toLinearMap.det • dzWedge u₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

/-- Canonical coordinate equivalence `Γ(cotangentAtZero A, ⊤) ≃ₗ[ℂ] (Fin g → ℂ)` from `u`. -/
def cotangentCoordEquiv {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    Γ(cotangentAtZero A, ⊤) ≃ₗ[ℂ] (Fin g → ℂ) :=
  let ePlace : Fin g ≃ InfinitePlace F := (Fintype.equivFinOfCardEq hg).symm
  let toCoord : Γ(cotangentAtZero A, ⊤) →ₗ[ℂ] (Fin g → ℂ) :=
    { toFun ω i := uniformisationCotangentDualMap u h0 (Pi.single (ePlace i) 1) ω
      map_add' ω₁ ω₂ := funext fun i ↦ map_add _ ω₁ ω₂
      map_smul' c ω := funext fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          (uniformisationCotangentDualMap u h0 (Pi.single (ePlace i) 1)).map_smul, smul_eq_mul] }
  have hinj : Function.Injective toCoord := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    have hdual : ∀ v : RMComplexSpace F, uniformisationCotangentDualMap u h0 v ω = 0 := fun v ↦ by
      have hv : v = ∑ w : InfinitePlace F, v w • Pi.single w (1 : ℂ) := by
        conv_lhs => rw [← Finset.univ_sum_single v]
        exact Finset.sum_congr rfl fun w _ ↦ by
          ext u'; by_cases hu : u' = w <;> simp [hu]
      rw [hv, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun w _ ↦ by
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hwi := congrFun hω (ePlace.symm w)
        dsimp only [toCoord, LinearMap.coe_mk, AddHom.coe_mk] at hwi
        rw [ePlace.apply_symm_apply] at hwi
        rw [hwi, Pi.zero_apply, mul_zero]
    have _ : FiniteDimensional ℂ Γ(cotangentAtZero A, ⊤) := (cotangentAtZero_properties A g).1
    refine (Module.forall_dual_apply_eq_zero_iff ℂ ω).mp fun φ ↦ ?_
    obtain ⟨v, hv⟩ := (uniformisationCotangentDual u h0 g hg).surjective φ
    rw [← hv]
    exact hdual v
  have _ : FiniteDimensional ℂ Γ(cotangentAtZero A, ⊤) := (cotangentAtZero_properties A g).1
  have hfin : Module.finrank ℂ Γ(cotangentAtZero A, ⊤) = Module.finrank ℂ (Fin g → ℂ) := by
    rw [(cotangentAtZero_properties A g).2, Module.finrank_fin_fun]
  LinearEquiv.ofBijective toCoord
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Dual basis of `Γ(cotangentAtZero A, ⊤)` associated with `u`. -/
def cotangentBasis {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    Module.Basis (Fin g) ℂ Γ(cotangentAtZero A, ⊤) :=
  Module.Basis.ofEquivFun (cotangentCoordEquiv u h0 g hg)

lemma cotangentBasis_apply {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) (i : Fin g) :
    cotangentBasis u h0 g hg i = (cotangentCoordEquiv u h0 g hg).symm (Pi.single i 1) := by
  simp [cotangentBasis, Module.Basis.coe_ofEquivFun]

/-- Canonical isomorphism `⋀^g (cotangentAtZero A) ≅ (hodgeLine ℂ A g).obj` on `Spec (.of ℂ)`. -/
def cotangentDetIso (A : AbelianScheme (Spec (.of ℂ))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).obj (cotangentAtZero A) ≅
      (hodgeLine ℂ A g).obj :=
  let _ := abelianOverSpecC A
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let E := (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ A.toScheme g)
  have hE : cotangentAtZero A = E.obj.obj := by
    dsimp only [E, cotangentAtZero]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  let e1 := (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).mapIso (eqToIso hE)
  let e2 : (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).obj E.obj.obj ≅
      ((FiniteLocallyFreeSheaf.determinant (Spec (.of ℂ)) g).obj E).obj :=
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E).symm
  let e3 := (SheafOfModules.isInvertible (Spec (.of ℂ))).ι.mapIso
    (((FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).app
      (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ A.toScheme g)).symm)
  let e4 : ((InvertibleSheaf.pullback A.zeroSection).obj
        ((FiniteLocallyFreeSheaf.determinant A.toScheme g).obj
          (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ A.toScheme g))).obj ≅
      (hodgeLine ℂ A g).obj :=
    Iso.refl _
  e1 ≪≫ e2 ≪≫ e3 ≪≫ e4

/-- The canonical nonvanishing top differential `dz₁ ∧ … ∧ dz_g ∈ Γ((hodgeLine ℂ A g).obj, ⊤)`. -/
def dzWedge {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    Γ((hodgeLine ℂ A g).obj, ⊤) :=
  ((cotangentDetIso A g).hom.val.app (op ⊤))
    ((cotangentAtZero A).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
      (cotangentBasis u h0 g hg))

/-- `ℂ`-multilinear alternating wedge `Γ(cotangentAtZero A, ⊤)^g → Γ((hodgeLine ℂ A g).obj, ⊤)`. -/
def hodgeAlternatingWedge (A : AbelianScheme (Spec (.of ℂ))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    Γ(cotangentAtZero A, ⊤) [⋀^Fin g]→ₗ[ℂ] Γ((hodgeLine ℂ A g).obj, ⊤) where
  toFun m := ((cotangentDetIso A g).hom.val.app (op ⊤))
    ((cotangentAtZero A).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g (op ⊤) m)
  map_update_add' m i x y := by
    have heq : ‹DecidableEq (Fin g)› = instDecidableEqFin g := Subsingleton.elim _ _
    cases heq
    erw [((cotangentAtZero A).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g
      (op ⊤)).map_update_add m i x y]
    exact map_add ((cotangentDetIso A g).hom.val.app (op ⊤)).hom _ _
  map_update_smul' m i c x := by
    have heq : ‹DecidableEq (Fin g)› = instDecidableEqFin g := Subsingleton.elim _ _
    cases heq
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
    have ha := ((cotangentAtZero A).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g
      (op ⊤)).map_update_smul m i (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c) x
    erw [ha, ((cotangentDetIso A g).hom.val.app (op ⊤)).hom.map_smul,
      ← Scheme.Modules.base_smul_globalSections]
  map_eq_zero_of_eq' m i j h hij := by
    have h0 := ((cotangentAtZero A).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g
      (op ⊤)).map_eq_zero_of_eq m h hij
    exact (congrArg ((cotangentDetIso A g).hom.val.app (op ⊤)) h0).trans
      (map_zero ((cotangentDetIso A g).hom.val.app (op ⊤)).hom)

lemma hodgeAlternatingWedge_basis {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    hodgeAlternatingWedge A g (cotangentBasis u h0 g hg) = dzWedge u h0 g hg := by
  change ((cotangentDetIso A g).hom.val.app (op ⊤))
      ((cotangentAtZero A).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g (op ⊤)
        (cotangentBasis u h0 g hg)) = dzWedge u h0 g hg
  erw [SheafOfModules.exteriorPowerAlternatingMap_apply]
  rfl

lemma alternatingMap_eq_det_smul {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℂ M) (f : M [⋀^ι]→ₗ[ℂ] N) (v : ι → M) :
    f v = e.det v • f e := by
  let g : M [⋀^ι]→ₗ[ℂ] N :=
    { toFun w := e.det w • f e
      map_update_add' w i x y := by
        convert (congrArg (· • f e) (e.det.map_update_add w i x y)).trans (add_smul _ _ _)
      map_update_smul' w i c x := by
        rw [RingHom.id_apply]
        convert (congrArg (· • f e) (e.det.map_update_smul w i c x)).trans (smul_assoc _ _ _)
      map_eq_zero_of_eq' w i j h hij := by
        convert (congrArg (· • f e) (e.det.map_eq_zero_of_eq w h hij)).trans (zero_smul _ _) }
  have hfg : f = g := Module.Basis.ext_alternating e fun i hi ↦ by
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (e ∘ σ) = e.det (e ∘ σ) • f e
    rw [f.map_perm, e.det.map_perm, e.det_self, Units.smul_def, Units.smul_def,
      smul_assoc, one_smul]
  exact congrArg (fun h : M [⋀^ι]→ₗ[ℂ] N ↦ h v) hfg

theorem dzWedge_ne_zero {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    dzWedge u h0 g hg ≠ 0 := by
  let _ := abelianOverSpecC A
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of ℂ)) := ‹_›
  have hqc : (cotangentAtZero A).IsQuasicoherent := by
    let E := (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
      (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ A.toScheme g)
    have hE : cotangentAtZero A = E.obj.obj := by
      dsimp only [E, cotangentAtZero]
      rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj,
        FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
    rw [hE]; infer_instance
  let M : ModuleCat (CommRingCat.of ℂ) := moduleSpecΓFunctor.obj (cotangentAtZero A)
  have hiso : IsIso (Scheme.Modules.fromTildeΓ (cotangentAtZero A)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (cotangentAtZero A)
  let bΓ : Module.Basis (Fin g) ℂ M :=
    (cotangentBasis u h0 g hg).map
      (Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv (cotangentAtZero A))
  let m' : Fin g → M := fun i ↦ bΓ i
  have hm_eq (i : Fin g) : (Scheme.Modules.fromTildeΓ (cotangentAtZero A)).val.app (op ⊤)
      (tilde.toOpen M ⊤ (m' i)) = cotangentBasis u h0 g hg i := by
    have hnat := (Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality
      (Scheme.Modules.fromTildeΓ (cotangentAtZero A)) (tilde.toOpen M ⊤ (m' i))).symm
    erw [Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top] at hnat
    have hcomp : (moduleSpecΓFunctor.map (Scheme.Modules.fromTildeΓ (cotangentAtZero A)))
        (tilde.toOpen M ⊤ (m' i)) = m' i := by
      change (tilde.toOpen ((modulesSpecToSheaf.obj (cotangentAtZero A)).presheaf.obj (op ⊤)) ⊤ ≫
          (modulesSpecToSheaf.map (Scheme.Modules.fromTildeΓ (cotangentAtZero A))).hom.app
            (op ⊤)) (m' i) = m' i
      rw [Scheme.Modules.toOpen_fromTildeΓ_app (cotangentAtZero A) ⊤,
        Subsingleton.elim (homOfLE le_top : (⊤ : (Spec (.of ℂ)).Opens) ⟶ ⊤) (𝟙 ⊤),
        op_id, (modulesSpecToSheaf.obj (cotangentAtZero A)).obj.map_id]
      rfl
    refine hnat.trans ?_
    rw [hcomp]
    dsimp only [m', bΓ]
    rw [Module.Basis.map_apply, Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv_apply]
    exact (cotangentAtZero A).moduleSpecΓAddEquiv.apply_symm_apply _
  have hm'_ne : ModuleCat.exteriorPower.mk m' ≠ (0 : M.exteriorPower g) := by
    let s : Set.powersetCard (Fin g) g := ⟨Finset.univ, by simp⟩
    let σ : Equiv.Perm (Fin g) := Equiv.ofBijective
      (fun j ↦ (Set.powersetCard.ofFinEmbEquiv.symm s j : Fin g))
      (Finite.injective_iff_bijective.1 (Subtype.coe_injective.comp
        ((s.1.orderIsoOfFin s.2).injective)))
    have hdual : exteriorPower.ιMultiDual ℂ g bΓ s (exteriorPower.ιMulti ℂ g m') =
        (Equiv.Perm.sign σ : ℂ) := by
      rw [exteriorPower.ιMultiDual_apply_ιMulti]
      have hmat : (Matrix.of fun i j ↦
            bΓ.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (m' i)) =
          (1 : Matrix (Fin g) (Fin g) ℂ).submatrix id σ := by
        ext i j; dsimp [m', σ, Matrix.one_apply]
        rw [bΓ.coord_apply, bΓ.repr_self, Finsupp.single_apply, eq_comm]
      rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]
    intro hz
    have hz' : exteriorPower.ιMulti ℂ g m' = 0 := hz
    rw [hz', map_zero] at hdual
    exact Int.cast_ne_zero.mpr (Units.ne_zero _) hdual.symm
  have hw_tilde : (tilde M).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
      (fun i ↦ tilde.toOpen M ⊤ (m' i)) ≠ 0 := by
    intro hz
    have hz1 := congrArg ((tildeExteriorPowerIso g M).inv.val.app (op ⊤)) hz
    rw [tildeExteriorPowerIso_inv_toOpen_mk, map_zero] at hz1
    have _ : IsIso (tilde.toOpen (M.exteriorPower g) ⊤) :=
      (tilde.isoTop (M.exteriorPower g)).isIso_hom
    exact hm'_ne ((ConcreteCategory.bijective_of_isIso (tilde.toOpen (M.exteriorPower g) ⊤)).1
      (hz1.trans (map_zero _).symm))
  have hw_top : (cotangentAtZero A).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
      (cotangentBasis u h0 g hg) ≠ 0 := by
    let isoExt := (SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).mapIso
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (cotangentAtZero A)) hiso)
    have hmap : (isoExt.hom.val.app (op ⊤))
        ((tilde M).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
          (fun i ↦ tilde.toOpen M ⊤ (m' i))) =
      (cotangentAtZero A).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
        (cotangentBasis u h0 g hg) := by
      have hmk := SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec (.of ℂ)).sheaf) g
        (Scheme.Modules.fromTildeΓ (cotangentAtZero A)) (op ⊤) (fun i ↦ tilde.toOpen M ⊤ (m' i))
      exact hmk.trans (congrArg _ (funext fun i ↦ hm_eq i))
    rw [← hmap]
    intro hz
    have _ : IsIso (isoExt.hom.val.app (op ⊤)) :=
      ⟨⟨isoExt.inv.val.app (op ⊤),
        congrArg (fun φ ↦ φ.val.app (op ⊤)) isoExt.hom_inv_id,
        congrArg (fun φ ↦ φ.val.app (op ⊤)) isoExt.inv_hom_id⟩⟩
    exact hw_tilde ((ConcreteCategory.bijective_of_isIso (isoExt.hom.val.app (op ⊤))).1
      (hz.trans (map_zero _).symm))
  have _ : IsIso ((cotangentDetIso A g).hom.val.app (op ⊤)) :=
    ⟨⟨(cotangentDetIso A g).inv.val.app (op ⊤),
      congrArg (fun φ ↦ φ.val.app (op ⊤)) (cotangentDetIso A g).hom_inv_id,
      congrArg (fun φ ↦ φ.val.app (op ⊤)) (cotangentDetIso A g).inv_hom_id⟩⟩
  intro hz
  exact hw_top ((ConcreteCategory.bijective_of_isIso ((cotangentDetIso A g).hom.val.app (op ⊤))).1
    (hz.trans (map_zero _).symm))

theorem dzWedge_comp {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    {u₁ u₂ : Uniformisation A.toOver (RMComplexSpace F)}
    (h0₁ : A.zeroSection = (u₁.expMap 0).left) (h0₂ : A.zeroSection = (u₂.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F) (hΦ : ∀ z, u₁.expMap z = u₂.expMap (Φ z)) :
    dzWedge u₂ h0₂ g hg = Φ.toLinearMap.det • dzWedge u₁ h0₁ g hg := by
  let ePlace : Fin g ≃ InfinitePlace F := (Fintype.equivFinOfCardEq hg).symm
  let b₁ := cotangentBasis u₁ h0₁ g hg
  let b₂ := cotangentBasis u₂ h0₂ g hg
  have hdet : b₁.det b₂ = Φ.toLinearMap.det := by
    let eCoord : (Fin g → ℂ) ≃ₗ[ℂ] RMComplexSpace F :=
      LinearEquiv.funCongrLeft ℂ ℂ ePlace.symm
    let ΦFin : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      eCoord.symm.toLinearMap ∘ₗ Φ.toLinearMap ∘ₗ eCoord.toLinearMap
    have hΦdet : Φ.toLinearMap.det = ΦFin.det :=
      (LinearMap.det_conj Φ.toLinearMap eCoord.symm).symm
    rw [hΦdet, b₁.det_apply, ← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin g)) ΦFin,
      ← Matrix.det_transpose (LinearMap.toMatrix (Pi.basisFun ℂ (Fin g)) (Pi.basisFun ℂ (Fin g)) ΦFin)]
    congr 1; ext i j
    rw [b₁.toMatrix_apply, Matrix.transpose_apply]
    have hrepr : b₁.repr (b₂ j) i =
        uniformisationCotangentDualMap u₁ h0₁ (Pi.single (ePlace i) 1) (b₂ j) := by
      rfl
    rw [hrepr, uniformisationCotangentDual_comp h0₁ h0₂ Φ hΦ]
    have hexp : Φ (Pi.single (ePlace i) 1) =
        ∑ k : Fin g, Φ (Pi.single (ePlace i) 1) (ePlace k) • Pi.single (ePlace k) (1 : ℂ) := by
      ext w
      rw [Finset.sum_apply, Finset.sum_eq_single (ePlace.symm w) (fun k _ hk ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (fun heq ↦
          hk (ePlace.symm_apply_eq.mpr heq).symm), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ePlace.apply_symm_apply]
    rw [hexp, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcoord (k : Fin g) : uniformisationCotangentDualMap u₂ h0₂ (Pi.single (ePlace k) 1) (b₂ j) =
        if k = j then 1 else 0 := by
      have h := congrFun ((cotangentCoordEquiv u₂ h0₂ g hg).apply_symm_apply (Pi.single j (1 : ℂ))) k
      rw [← cotangentBasis_apply u₂ h0₂ g hg j] at h
      exact h.trans (by simp [Pi.single_apply, eq_comm])
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hcoord k, hk])
      (fun h ↦ absurd (Finset.mem_univ j) h), hcoord j]
    simp only [↓reduceIte, mul_one, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    have hfun : (LinearMap.funLeft ℂ ℂ (⇑ePlace.symm)) (Pi.single i (1 : ℂ)) =
        Pi.single (ePlace i) (1 : ℂ) := by
      ext w; simp [Pi.single_apply, ePlace.symm_apply_eq]
    change Φ (Pi.single (ePlace i) 1) (ePlace j) =
      Φ (eCoord (Pi.single i (1 : ℂ))) (ePlace j)
    dsimp [eCoord]
    rw [hfun]
  rw [← hodgeAlternatingWedge_basis u₂ h0₂ g hg, ← hodgeAlternatingWedge_basis u₁ h0₁ g hg]
  change hodgeAlternatingWedge A g b₂ = _
  rw [alternatingMap_eq_det_smul b₁ (hodgeAlternatingWedge A g) b₂]
  rw [hdet]

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
