module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianHodgeOmega
public import Lib.HilbertModularForms.Geometry.Crystalline.HodgeFiltrationSeq
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux5
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for AbelianOmegaPullback (Part 6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma nonempty_forms_iso_homology_fil1_zero (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hIso : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      Nonempty (A.toScheme.relativeDifferentials R ≅
        (Scheme.Modules.pullback A.toOver.hom).obj (abelianHodgeSheaf R A))) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Nonempty (Γ(TauCeti.AlgebraicGeometry.differentialForms R (A.toScheme ↘ Spec (.of R)) 1, ⊤) ≃ₗ[R]
      (cechDeRhamFil1 R A.toScheme U).homology 1) := by
  let X := A.toScheme; let π := A.toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  have : π.IsOver (Spec (.of R)) := ⟨by
    change π ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = π; simp⟩
  let K := cechDeRhamBicomplex R X U
  let T := (HomologicalComplex₂.rowsSuccUp K).total (ComplexShape.up ℕ)
  let eFil : (cechDeRhamFil1 R X U).homology 1 ≅ T.homology 0 :=
    HomologicalComplex.extendHomologyIso T (ComplexShape.embeddingUpNatAdd 1)
      (ComplexShape.embeddingUpNatAdd_f 1 0)
  let ι0 : ((HomologicalComplex₂.rowsSuccUp K).X 0).X 0 ⟶ T.X 0 :=
    (HomologicalComplex₂.rowsSuccUp K).ιTotal (ComplexShape.up ℕ) 0 0 0 (zero_add 0)
  let π0 : T.X 0 ⟶ ((HomologicalComplex₂.rowsSuccUp K).X 0).X 0 :=
    (HomologicalComplex₂.rowsSuccUp K).totalDesc fun p q _ ↦
      if hp : p = 0 then if hq : q = 0 then eqToHom (by subst hp hq; rfl) else 0 else 0
  have hιπ0 : ι0 ≫ π0 = 𝟙 _ := by
    dsimp [ι0, π0]
    rw [HomologicalComplex₂.ι_totalDesc]
    simp
  have hπι0 : π0 ≫ ι0 = 𝟙 _ := by
    refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp at h; omega
    simp [π0, ι0]; rw [Category.comp_id]
  let π10 : T.X 1 ⟶ ((HomologicalComplex₂.rowsSuccUp K).X 1).X 0 :=
    (HomologicalComplex₂.rowsSuccUp K).totalDesc fun p q _ ↦
      if hp : p = 1 then if hq : q = 0 then eqToHom (by subst hp hq; rfl) else 0 else 0
  let π01 : T.X 1 ⟶ ((HomologicalComplex₂.rowsSuccUp K).X 0).X 1 :=
    (HomologicalComplex₂.rowsSuccUp K).totalDesc fun p q _ ↦
      if hp : p = 0 then if hq : q = 1 then eqToHom (by subst hp hq; rfl) else 0 else 0
  have hd_h : ι0 ≫ T.d 0 1 ≫ π10 = (cechDeRhamDelta R X U 0).f 1 := by
    change ι0 ≫ T.d 0 1 ≫ π10 = (K.rowsSuccUp.d 0 1).f 0
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.d₁_eq _ _ (ComplexShape.up_mk 0 1 rfl) 0 1 rfl,
      HomologicalComplex₂.d₂_eq _ _ 0 (ComplexShape.up_mk 0 1 rfl) 1 rfl]
    simp [π10]
  have hd_v : ι0 ≫ T.d 0 1 ≫ π01 = ((K.X 0).d 1 2) := by
    change ι0 ≫ T.d 0 1 ≫ π01 = (K.rowsSuccUp.X 0).d 0 1
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.d₁_eq _ _ (ComplexShape.up_mk 0 1 rfl) 0 1 rfl,
      HomologicalComplex₂.d₂_eq _ _ 0 (ComplexShape.up_mk 0 1 rfl) 1 rfl]
    simp [π01]
  let M1 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1
  let F1 : TopCat.Sheaf AddCommGrpCat X := ⟨M1.presheaf, M1.isSheaf⟩
  let σ₀ (i : Fin N) : OrderedTuple N 0 := ⟨fun _ ↦ i, fun _ _ h ↦ absurd h (by lia)⟩
  have hσ₀ (i : Fin N) : tupleOpen U (σ₀ i) = U i := by
    ext x; simp [tupleOpen, σ₀]
  have hσ₀_iso (i : Fin N) : IsIso (affineDeRhamToForms R X 1 (tupleOpen U (σ₀ i))) := by
    rw [hσ₀ i]; exact isIso_affineDeRhamToForms R X 1 (by simpa using hU {i} ⟨i, Finset.mem_singleton_self i⟩)
  let glueSec (z : LinearMap.ker (T.d 0 1).hom) (i : Fin N) : Γ(M1, U i) :=
    M1.presheaf.map (homOfLE (hσ₀ i).ge).op
      ((affineDeRhamToForms R X 1 (tupleOpen U (σ₀ i))).hom
        ((colProj (U := U) 0 1 (σ₀ i)).hom (π0 z.1)))
  have hcompat (z : LinearMap.ker (T.d 0 1).hom) (i j : Fin N) :
      M1.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (glueSec z i) =
        M1.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (glueSec z j) := by
    have hlt (a b : Fin N) (hab : a < b) :
        M1.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op (glueSec z a) =
          M1.presheaf.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op (glueSec z b) := by
      let τ : OrderedTuple N 1 := ⟨![a, b], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
      have hτ0 : tupleFace τ 0 = σ₀ b := by ext k; fin_cases k; rfl
      have hτ1 : tupleFace τ 1 = σ₀ a := by ext k; fin_cases k; rfl
      have hdz : ((colProj (U := U) 1 1 τ).hom) (((cechDeRhamDelta R X U 0).f 1).hom (π0 z.1)) = 0 := by
        have hcomp : ((cechDeRhamDelta R X U 0).f 1).hom (π0 z.1) = π10 ((T.d 0 1).hom (ι0 (π0 z.1))) := by
          change _ = (ι0 ≫ T.d 0 1 ≫ π10).hom (π0 z.1)
          rw [hd_h]; rfl
        have hz_eq : (T.d 0 1).hom (ι0 (π0 z.1)) = 0 := by
          have : ι0 (π0 z.1) = z.1 := by
            rw [← ConcreteCategory.comp_apply, hπι0, ConcreteCategory.id_apply]
          rw [this]; exact LinearMap.mem_ker.mp z.2
        rw [hcomp, hz_eq]
        erw [_root_.map_zero, _root_.map_zero]
      have hdp := ConcreteCategory.congr_hom (cechDeRhamDelta_zero_proj U τ) (π0 z.1)
      have hcomp_app : ((cechDeRhamDelta R X U 0).f 1 ≫ colProj (U := U) 1 1 τ).hom (π0 z.1) =
          (colProj (U := U) 1 1 τ).hom (((cechDeRhamDelta R X U 0).f 1).hom (π0 z.1)) := rfl
      erw [hcomp_app, hdz] at hdp
      have hsub_app (f g : (cechDeRhamCol R X U 0).X 1 ⟶
          (affineDeRhamComplex R X (tupleOpen U τ)).X 1) :
          (f - g).hom (π0 z.1) = f.hom (π0 z.1) - g.hom (π0 z.1) := rfl
      have hsub : ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1).hom
            ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1)) =
          ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1).hom
            ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1)) := by
        refine sub_eq_zero.mp ?_
        have hc0 : ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1).hom
              ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1)) =
            (colProj (U := U) 0 1 (tupleFace τ 0) ≫
              (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1).hom (π0 z.1) := rfl
        have hc1 : ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1).hom
              ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1)) =
            (colProj (U := U) 0 1 (tupleFace τ 1) ≫
              (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1).hom (π0 z.1) := rfl
        rw [hc0, hc1]
        erw [← hsub_app, ← hdp]
      have hnat0 : (affineDeRhamToForms R X 1 (tupleOpen U τ)).hom
            (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1).hom
              ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1))) =
          M1.presheaf.map (homOfLE (tupleOpen_le_tupleFace U τ 0)).op
            ((affineDeRhamToForms R X 1 (tupleOpen U (tupleFace τ 0))).hom
              ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1))) :=
        ConcreteCategory.congr_hom (affineDeRhamToForms_naturality R X 1
          (tupleOpen_le_tupleFace U τ 0)) ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1))
      have hnat1 : (affineDeRhamToForms R X 1 (tupleOpen U τ)).hom
            (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1).hom
              ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1))) =
          M1.presheaf.map (homOfLE (tupleOpen_le_tupleFace U τ 1)).op
            ((affineDeRhamToForms R X 1 (tupleOpen U (tupleFace τ 1))).hom
              ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1))) :=
        ConcreteCategory.congr_hom (affineDeRhamToForms_naturality R X 1
          (tupleOpen_le_tupleFace U τ 1)) ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1))
      have heqτ : tupleOpen U τ = U a ⊓ U b := by
        ext x; simp [tupleOpen, τ, Fin.forall_fin_two]
      have hcast {V : X.Opens} {σ₁ σ₂ : OrderedTuple N 0} (hσ : σ₁ = σ₂)
          (h₁ : V ≤ tupleOpen U σ₁) (h₂ : V ≤ tupleOpen U σ₂)
          (y : (cechDeRhamCol R X U 0).X 1) :
          M1.presheaf.map (homOfLE h₁).op
            ((affineDeRhamToForms R X 1 (tupleOpen U σ₁)).hom ((colProj (U := U) 0 1 σ₁).hom y)) =
          M1.presheaf.map (homOfLE h₂).op
            ((affineDeRhamToForms R X 1 (tupleOpen U σ₂)).hom ((colProj (U := U) 0 1 σ₂).hom y)) := by
        subst hσ; rfl
      have hl1 : M1.presheaf.map (homOfLE inf_le_right).op (glueSec z b) =
          M1.presheaf.map (homOfLE heqτ.ge).op
            ((affineDeRhamToForms R X 1 (tupleOpen U τ)).hom
              (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1).hom
                ((colProj (U := U) 0 1 (tupleFace τ 0)).hom (π0 z.1)))) := by
        rw [hnat0]
        dsimp only [glueSec]
        erw [← M1.presheaf.map_comp_apply, ← M1.presheaf.map_comp_apply]
        exact (hcast hτ0 _ _ (π0 z.1)).symm
      have hl2 : M1.presheaf.map (homOfLE inf_le_left).op (glueSec z a) =
          M1.presheaf.map (homOfLE heqτ.ge).op
            ((affineDeRhamToForms R X 1 (tupleOpen U τ)).hom
              (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1).hom
                ((colProj (U := U) 0 1 (tupleFace τ 1)).hom (π0 z.1)))) := by
        rw [hnat1]
        dsimp only [glueSec]
        erw [← M1.presheaf.map_comp_apply, ← M1.presheaf.map_comp_apply]
        exact (hcast hτ1 _ _ (π0 z.1)).symm
      exact hl2.trans ((congrArg (fun x ↦ M1.presheaf.map (homOfLE heqτ.ge).op
        ((affineDeRhamToForms R X 1 (tupleOpen U τ)).hom x)) hsub.symm).trans hl1.symm)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt i j hij
    · congr 1
    · have h' := congrArg (M1.presheaf.map (homOfLE (inf_comm (a := U i) (b := U j)).le).op)
        (hlt j i hij).symm
      rw [← ConcreteCategory.comp_apply, ← M1.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← M1.presheaf.map_comp] at h'
      exact h'
  have hglue (z : LinearMap.ker (T.d 0 1).hom) :
      ∃! g : Γ(M1, ⊤), ∀ i : Fin N, F1.obj.map (U i).leTop.op g = glueSec z i :=
    F1.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop) (le_of_eq hcover.symm)
      (glueSec z) (hcompat z)
  let ψ : LinearMap.ker (T.d 0 1).hom →ₗ[R] Γ(M1, ⊤) :=
    { toFun z := (hglue z).exists.choose
      map_add' z₁ z₂ := (hglue (z₁ + z₂)).unique (hglue (z₁ + z₂)).exists.choose_spec fun i ↦ by
        change M1.presheaf.map (U i).leTop.op _ = glueSec (z₁ + z₂) i
        rw [_root_.map_add, (hglue z₁).exists.choose_spec i, (hglue z₂).exists.choose_spec i]
        dsimp only [glueSec]; erw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add]
      map_smul' r z := (hglue (r • z)).unique (hglue (r • z)).exists.choose_spec fun i ↦ by
        let _ := Scheme.Modules.sectionsBaseModule R M1 (U i)
        let _ := Scheme.Modules.sectionsBaseModule R M1 (tupleOpen U (σ₀ i))
        rw [RingHom.id_apply, base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
        change M1.presheaf.map (U i).leTop.op _ = glueSec (r • z) i
        rw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R M1 (U i).leTop r _,
          show ((X.baseRingToStructurePresheaf R).app (op (U i)) r •
            M1.presheaf.map (U i).leTop.op (hglue z).exists.choose) =
            r • M1.presheaf.map (U i).leTop.op (hglue z).exists.choose from rfl,
          (hglue z).exists.choose_spec i]
        dsimp only [glueSec]
        erw [_root_.map_smul, _root_.map_smul, _root_.map_smul]
        erw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R M1
          (homOfLE (hσ₀ i).ge) r _]; rfl }
  let ι10 : ((HomologicalComplex₂.rowsSuccUp K).X 1).X 0 ⟶ T.X 1 :=
    (HomologicalComplex₂.rowsSuccUp K).ιTotal (ComplexShape.up ℕ) 1 0 1 (add_zero 1)
  let ι01 : ((HomologicalComplex₂.rowsSuccUp K).X 0).X 1 ⟶ T.X 1 :=
    (HomologicalComplex₂.rowsSuccUp K).ιTotal (ComplexShape.up ℕ) 0 1 1 (zero_add 1)
  have hT1 : π10 ≫ ι10 + π01 ≫ ι01 = 𝟙 (T.X 1) := by
    refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    have hpq : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by simp at h; omega
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [π10, π01, ι10, ι01] <;> rw [Category.comp_id]
  have hψ_surj : Function.Surjective ψ := fun ω ↦ by
    have hσ_iso (σ : OrderedTuple N 0) : IsIso (affineDeRhamToForms R X 1 (tupleOpen U σ)) :=
      isIso_affineDeRhamToForms R X 1 (by
        simpa [tupleOpen, Finset.inf_image, Function.comp_def] using
          hU (Finset.univ.image σ.1) ⟨σ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩)
    let c (σ : OrderedTuple N 0) : ModuleCat.of R R ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X 1 :=
      have := hσ_iso σ
      moduleToSpan ((affineDeRhamComplex R X (tupleOpen U σ)).X 1)
        ((inv (affineDeRhamToForms R X 1 (tupleOpen U σ))).hom
          (M1.presheaf.map (tupleOpen U σ).leTop.op ω))
    let y : (cechDeRhamCol R X U 0).X 1 := (cechDeRhamColLiftHom R X U 0 1 (ModuleCat.of R R) c).hom (1 : R)
    have hy_proj (σ : OrderedTuple N 0) :
        have := hσ_iso σ
        (colProj (U := U) 0 1 σ).hom y = (inv (affineDeRhamToForms R X 1 (tupleOpen U σ))).hom
          (M1.presheaf.map (tupleOpen U σ).leTop.op ω) := by
      rw [colProj_colLiftHom]; exact moduleToSpan_one _ _
    have hdh : π10 ((T.d 0 1).hom (ι0 y)) = 0 := by
      have h1 : π10 ((T.d 0 1).hom (ι0 y)) = ((cechDeRhamDelta R X U 0).f 1).hom y := by
        change (ι0 ≫ T.d 0 1 ≫ π10).hom y = _; rw [hd_h]; rfl
      rw [h1]
      refine col_ext fun τ ↦ ?_
      erw [_root_.map_zero]
      have hdp := ConcreteCategory.congr_hom (cechDeRhamDelta_zero_proj U τ) y
      rw [ConcreteCategory.comp_apply] at hdp
      rw [hdp]
      have hτ_aff : IsAffineOpen (tupleOpen U τ) := by
        simpa [tupleOpen, Finset.inf_image, Function.comp_def] using
          hU (Finset.univ.image τ.1) ⟨τ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have := isIso_affineDeRhamToForms R X 1 hτ_aff
      apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 1 (tupleOpen U τ))).1
      have hsub_app (f g : (cechDeRhamCol R X U 0).X 1 ⟶
          (affineDeRhamComplex R X (tupleOpen U τ)).X 1) :
          (f - g).hom y = f.hom y - g.hom y := rfl
      erw [_root_.map_zero, hsub_app, _root_.map_sub]
      have hface (k : Fin 2) : (affineDeRhamToForms R X 1 (tupleOpen U τ)).hom
          (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ k)).f 1).hom
            ((colProj (U := U) 0 1 (tupleFace τ k)).hom y)) =
          M1.presheaf.map (tupleOpen U τ).leTop.op ω := by
        have := hσ_iso (tupleFace τ k)
        have hnat := ConcreteCategory.congr_hom (affineDeRhamToForms_naturality R X 1
          (tupleOpen_le_tupleFace U τ k)) ((colProj (U := U) 0 1 (tupleFace τ k)).hom y)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        erw [Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply] at hnat
        erw [hnat, hy_proj (tupleFace τ k)]
        have heq := ConcreteCategory.congr_hom (IsIso.inv_hom_id
          (affineDeRhamToForms R X 1 (tupleOpen U (tupleFace τ k))))
          (M1.presheaf.map (tupleOpen U (tupleFace τ k)).leTop.op ω)
        erw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at heq
        erw [heq, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
      exact sub_eq_zero.mpr (by erw [hface 0, hface 1])
    have hdv : π01 ((T.d 0 1).hom (ι0 y)) = 0 := by
      have h1 : π01 ((T.d 0 1).hom (ι0 y)) = ((K.X 0).d 1 2).hom y := by
        change (ι0 ≫ T.d 0 1 ≫ π01).hom y = _; rw [hd_v]
      rw [h1]
      refine col_ext (p := 0) (q := 2) fun σ ↦ ?_
      erw [_root_.map_zero]
      have hcomm : (colProj (U := U) 0 2 σ).hom (((K.X 0).d 1 2).hom y) =
          ((affineDeRhamComplex R X (tupleOpen U σ)).d 1 2).hom ((colProj (U := U) 0 1 σ).hom y) :=
        ConcreteCategory.congr_hom
          ((Pi.π (fun τ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U τ)) σ).comm 1 2).symm y
      rw [hcomm]
      have hσ_aff : IsAffineOpen (tupleOpen U σ) := by
        simpa [tupleOpen, Finset.inf_image, Function.comp_def] using
          hU (Finset.univ.image σ.1) ⟨σ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have := isIso_affineDeRhamToForms R X 2 hσ_aff
      have := hσ_iso σ
      apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 2 (tupleOpen U σ))).1
      rw [_root_.map_zero, hy_proj σ]
      have hloc : (affineDeRhamToForms R X 2 (tupleOpen U σ)).hom
          (((affineDeRhamComplex R X (tupleOpen U σ)).d 1 2).hom
            ((inv (affineDeRhamToForms R X 1 (tupleOpen U σ))).hom
              (M1.presheaf.map (tupleOpen U σ).leTop.op ω))) =
          extDerivGlobalLoc R X ω hσ_aff := rfl
      rw [hloc, ← extDerivGlobal_spec R X ω hσ_aff, extDerivGlobal_abelian_eq_zero R A h0 hIso ω,
        _root_.map_zero]
      rfl
    have hz_ker : ι0 y ∈ LinearMap.ker (T.d 0 1).hom := by
      rw [LinearMap.mem_ker]
      calc (T.d 0 1).hom (ι0 y) = (π10 ≫ ι10 + π01 ≫ ι01).hom ((T.d 0 1).hom (ι0 y)) := by
            rw [hT1, ModuleCat.hom_id, LinearMap.id_apply]
        _ = ι10.hom (π10 ((T.d 0 1).hom (ι0 y))) + ι01.hom (π01 ((T.d 0 1).hom (ι0 y))) := rfl
        _ = 0 := by rw [hdh, hdv, _root_.map_zero, _root_.map_zero, add_zero]
    refine ⟨⟨ι0 y, hz_ker⟩, ?_⟩
    refine TopCat.Sheaf.eq_of_locally_eq' F1 U ⊤ (fun i ↦ (U i).leTop)
      (le_of_eq hcover.symm) _ _ fun i ↦ ?_
    change F1.obj.map (U i).leTop.op ((hglue ⟨ι0 y, hz_ker⟩).exists.choose) = _
    rw [(hglue ⟨ι0 y, hz_ker⟩).exists.choose_spec i]
    dsimp only [glueSec]
    have hπy : π0 (ι0 y) = y := by erw [← ConcreteCategory.comp_apply, hιπ0, ConcreteCategory.id_apply]
    have := hσ_iso (σ₀ i)
    rw [hπy, hy_proj (σ₀ i)]
    have heq := ConcreteCategory.congr_hom
      (IsIso.inv_hom_id (affineDeRhamToForms R X 1 (tupleOpen U (σ₀ i))))
      (M1.presheaf.map (tupleOpen U (σ₀ i)).leTop.op ω)
    erw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at heq
    rw [heq, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hψ_ker : ∀ z, ψ z = 0 ↔ (z : T.X 0) ∈ LinearMap.range (T.d 0 0).hom := by
    intro z
    have hd0 : T.d 0 0 = 0 := T.shape 0 0 (by simp)
    rw [hd0, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot]
    constructor
    · intro hz0
      have hgi (i : Fin N) : glueSec z i = 0 := by
        rw [← (hglue z).exists.choose_spec i]
        change M1.presheaf.map (U i).leTop.op (ψ z) = 0
        rw [hz0, _root_.map_zero]
      have hproj (σ : OrderedTuple N 0) : (colProj (U := U) 0 1 σ).hom (π0 z.1) = 0 := by
        have hσeq : σ = σ₀ (σ.1 0) := by ext k; fin_cases k; rfl
        rw [hσeq]
        have hg := hgi (σ.1 0)
        dsimp only [glueSec] at hg
        have hback : (M1.presheaf.map (homOfLE (hσ₀ (σ.1 0)).ge).op ≫
            M1.presheaf.map (homOfLE (hσ₀ (σ.1 0)).le).op)
            ((affineDeRhamToForms R X 1 (tupleOpen U (σ₀ (σ.1 0)))).hom
              ((colProj (U := U) 0 1 (σ₀ (σ.1 0))).hom (π0 z.1))) = 0 := by
          erw [ConcreteCategory.comp_apply]
          exact (congrArg (M1.presheaf.map (homOfLE (hσ₀ (σ.1 0)).le).op) hg).trans (_root_.map_zero _)
        erw [← M1.presheaf.map_comp,
          show (homOfLE (hσ₀ (σ.1 0)).ge).op ≫ (homOfLE (hσ₀ (σ.1 0)).le).op =
            𝟙 (op (tupleOpen U (σ₀ (σ.1 0)))) from Subsingleton.elim _ _,
          M1.presheaf.map_id, ConcreteCategory.id_apply] at hback
        have := hσ₀_iso (σ.1 0)
        exact (ConcreteCategory.bijective_of_isIso
          (affineDeRhamToForms R X 1 (tupleOpen U (σ₀ (σ.1 0))))).1
          (hback.trans (_root_.map_zero _).symm)
      have hπ0 : π0 z.1 = 0 := col_ext fun σ ↦ (hproj σ).trans (_root_.map_zero _).symm
      calc z.1 = ι0 (π0 z.1) := by rw [← ConcreteCategory.comp_apply, hπι0, ConcreteCategory.id_apply]
        _ = 0 := by rw [hπ0, _root_.map_zero]
    · intro hz0
      have hz' : z = 0 := Subtype.ext hz0
      rw [hz', _root_.map_zero]
  let eT0 : T.homology 0 ≃ₗ[R] Γ(M1, ⊤) :=
    T.homologyLinearEquivOfSurjective (m := 1) (by simp) (p := 0) CochainComplex.prev_nat_zero
      ψ hψ_surj hψ_ker
  exact ⟨eT0.symm.trans eFil.symm.toLinearEquiv⟩
end Lib.HilbertModularForms.Geometry.Crystalline
