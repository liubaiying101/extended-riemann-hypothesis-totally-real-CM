module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary Lemmas for the Koszul Complex of a Globally Generated Line Bundle

1. `braiding_self_invertible`: `(β_ L.obj L.obj).hom = 𝟙 (L.obj ⊗ L.obj)` for any `InvertibleSheaf X`.
2. `koszulEv` and `koszulContract`: contraction maps `L^{⊗(p+1)} ⟶ L^{⊗ p}` attached to global
   sections `s : Fin d → Γ(M, ⊤)` (`L = M⁻¹`), satisfying `koszulContract_comm`.
3. `isIso_pullback_koszulContract_of_nonvanishingLocus`: over `U = M.nonvanishingLocus (s i)`,
   `koszulContract M s p i` pulls back to an isomorphism.
4. `exact_of_iSup_eq_top`, `mono_of_iSup_eq_top`, `epi_of_iSup_eq_top`, and
   `exact_of_contracting_homotopy`: open-cover exactness and contracting-homotopy criteria.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- In any braided monoidal category, the self-braiding of the tensor unit is the identity. -/
lemma braiding_tensorUnit_self {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal]
  exact Iso.hom_inv_id (ρ_ (𝟙_ C))

/-- The self-braiding of an invertible sheaf `L.obj ⊗ L.obj ⟶ L.obj ⊗ L.obj` is the identity. -/
theorem braiding_self_invertible {X : Scheme.{0}} (L : InvertibleSheaf X) :
    (β_ L.obj L.obj).hom = 𝟙 (L.obj ⊗ L.obj) := by
  obtain ⟨ι, W, hW, htriv⟩ :=
    (SheafOfModules.isInvertible_iff_exists_isOpenCover (X := X) (M := L.obj)).mp L.property
  refine Scheme.Modules.hom_ext_of_iSup_eq_top W hW fun i ↦ ?_
  let P := Scheme.Modules.pullback (W i).ι
  let rIso := Scheme.Modules.restrictFunctorIsoPullback (W i).ι
  let eL : 𝟙_ (W i : Scheme).Modules ≅ P.obj L.obj :=
    (htriv i).some ≪≫ rIso.app L.obj
  have hβ_P : (β_ (P.obj L.obj) (P.obj L.obj)).hom = 𝟙 (P.obj L.obj ⊗ P.obj L.obj) := by
    have hnat := BraidedCategory.braiding_naturality eL.hom eL.hom
    rw [braiding_tensorUnit_self, Category.id_comp] at hnat
    have : IsIso (eL.hom ⊗ₘ eL.hom) := inferInstance
    exact (cancel_epi (eL.hom ⊗ₘ eL.hom)).mp (hnat.trans (Category.comp_id _).symm)
  have hP_map : P.map (β_ L.obj L.obj).hom = P.map (𝟙 (L.obj ⊗ L.obj)) := by
    have hbr := Functor.LaxBraided.braided (F := P) L.obj L.obj
    rw [hβ_P, Category.id_comp] at hbr
    have : IsIso (Functor.LaxMonoidal.μ P L.obj L.obj) := inferInstance
    rw [CategoryTheory.Functor.map_id]
    exact (cancel_epi (Functor.LaxMonoidal.μ P L.obj L.obj)).mp
      (hbr.trans (Category.comp_id _).symm)
  have hnat1 := rIso.hom.naturality (β_ L.obj L.obj).hom
  have hnat2 := rIso.hom.naturality (𝟙 (L.obj ⊗ L.obj))
  rw [hP_map] at hnat1
  exact (cancel_mono (rIso.hom.app (L.obj ⊗ L.obj))).mp (hnat1.trans hnat2.symm)

/-- Evaluation morphism `M⁻¹ ⟶ 𝒪_X` induced by a global section `s i : Γ(M, ⊤)`. -/
def koszulEv {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (i : Fin d) : (InvertibleSheaf.dual M).obj ⟶ 𝟙_ X.Modules :=
  (λ_ (InvertibleSheaf.dual M).obj).inv ≫
    (M.obj.unitHomEquivTop.symm (s i) ▷ (InvertibleSheaf.dual M).obj) ≫
    (InvertibleSheaf.evaluationDualIso M).hom

/-- Contraction map `(M⁻¹)^{⊗(p+1)} ⟶ (M⁻¹)^{⊗ p}` using `s i : Γ(M, ⊤)`. -/
def koszulContract {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (p : ℕ) (i : Fin d) :
    (TauCeti.tensorPow (InvertibleSheaf.dual M) (p + 1)).obj ⟶
      (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj :=
  (koszulEv M s i ▷ (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj) ≫
    (λ_ (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj).hom

/-- Contractions commute: `c_{p+1}(i) ≫ c_p(j) = c_{p+1}(j) ≫ c_p(i)`. -/
theorem koszulContract_comm {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (p : ℕ) (i j : Fin d) :
    koszulContract M s (p + 1) i ≫ koszulContract M s p j =
      koszulContract M s (p + 1) j ≫ koszulContract M s p i := by
  let L := InvertibleSheaf.dual M
  let P := (TauCeti.tensorPow L p).obj
  let fi := koszulEv M s i
  let fj := koszulEv M s j
  have hswap : fi ⊗ₘ fj = fj ⊗ₘ fi := by
    have hnat := BraidedCategory.braiding_naturality fi fj
    rw [braiding_self_invertible L, braiding_tensorUnit_self, Category.id_comp, Category.comp_id] at hnat
    exact hnat
  have hfac (a b : L.obj ⟶ 𝟙_ X.Modules) :
      ((a ▷ (L.obj ⊗ P)) ≫ (λ_ (L.obj ⊗ P)).hom) ≫ ((b ▷ P) ≫ (λ_ P).hom) =
        (α_ L.obj L.obj P).inv ≫ ((a ⊗ₘ b) ▷ P) ≫ (λ_ (𝟙_ X.Modules)).hom ▷ P ≫ (λ_ P).hom := by
    calc ((a ▷ (L.obj ⊗ P)) ≫ (λ_ (L.obj ⊗ P)).hom) ≫ ((b ▷ P) ≫ (λ_ P).hom)
        = (a ▷ (L.obj ⊗ P)) ≫ ((λ_ (L.obj ⊗ P)).hom ≫ (b ▷ P)) ≫ (λ_ P).hom := by
          simp only [Category.assoc]
      _ = (a ▷ (L.obj ⊗ P)) ≫ ((𝟙_ X.Modules ◁ (b ▷ P)) ≫ (λ_ (𝟙_ X.Modules ⊗ P)).hom) ≫ (λ_ P).hom := by
          rw [← leftUnitor_naturality]
      _ = ((a ▷ (L.obj ⊗ P)) ≫ (𝟙_ X.Modules ◁ (b ▷ P))) ≫ (λ_ (𝟙_ X.Modules ⊗ P)).hom ≫ (λ_ P).hom := by
          simp only [Category.assoc]
      _ = (α_ L.obj L.obj P).inv ≫ (((a ⊗ₘ b) ▷ P) ≫ (α_ (𝟙_ X.Modules) (𝟙_ X.Modules) P).hom) ≫
            (λ_ (𝟙_ X.Modules ⊗ P)).hom ≫ (λ_ P).hom := by
          have hassoc : (a ▷ (L.obj ⊗ P)) ≫ (𝟙_ X.Modules ◁ (b ▷ P)) =
              (α_ L.obj L.obj P).inv ≫ ((a ⊗ₘ b) ▷ P) ≫ (α_ (𝟙_ X.Modules) (𝟙_ X.Modules) P).hom := by
            rw [← tensorHom_def, ← tensorHom_id, ← tensorHom_id,
              ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
          rw [hassoc, Category.assoc]
      _ = (α_ L.obj L.obj P).inv ≫ ((a ⊗ₘ b) ▷ P) ≫ (λ_ (𝟙_ X.Modules)).hom ▷ P ≫ (λ_ P).hom := by
          simp only [Category.assoc]
          congr 2
          rw [leftUnitor_tensor_hom]
          simp [Category.assoc]
  change ((fi ▷ (L.obj ⊗ P)) ≫ (λ_ (L.obj ⊗ P)).hom) ≫ ((fj ▷ P) ≫ (λ_ P).hom) =
    ((fj ▷ (L.obj ⊗ P)) ≫ (λ_ (L.obj ⊗ P)).hom) ≫ ((fi ▷ P) ≫ (λ_ P).hom)
  rw [hfac fi fj, hfac fj fi, hswap]

/-- Over `U = M.nonvanishingLocus (s i)`, the evaluation map `koszulEv M s i` pulls back to an iso. -/
theorem isIso_pullback_koszulEv_of_nonvanishingLocus {X : Scheme.{0}} {d : ℕ}
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) (i : Fin d) :
    IsIso ((Scheme.Modules.pullback (M.obj.nonvanishingLocus (s i)).ι).map (koszulEv M s i)) := by
  let U := M.obj.nonvanishingLocus (s i)
  let σ : 𝟙_ X.Modules ⟶ M.obj := M.obj.unitHomEquivTop.symm (s i)
  have hσ_app : ∀ V ≤ U, IsIso (σ.app V) := fun V hVU ↦ by
    have hV : V ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hVU
    have hinj := Scheme.Modules.injective_smul_of_le_nonvanishingLocus hV
    have hsurj := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hV
    have heq : (fun r : Γ(X, V) ↦ σ.app V r) =
        fun r : Γ(X, V) ↦ r • M.obj.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (s i) := by
      funext r
      exact M.obj.unitHomEquivTop_symm_val_app (s i) V r
    have hbij : Function.Bijective (σ.app V) := by
      change Function.Bijective (fun r : Γ(X, V) ↦ σ.app V r)
      rw [heq]; exact ⟨hinj, hsurj⟩
    exact (ConcreteCategory.isIso_iff_bijective (σ.app V)).mpr hbij
  have hσ_res : IsIso ((Scheme.Modules.restrictFunctor U.ι).map σ) :=
    Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app σ U hσ_app
  have hσ_pb : IsIso ((Scheme.Modules.pullback U.ι).map σ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) σ).mp hσ_res
  let P := Scheme.Modules.pullback U.ι
  have hwr : IsIso (P.map (σ ▷ (InvertibleSheaf.dual M).obj)) := by
    have hnat := Functor.LaxMonoidal.μ_natural P σ (𝟙 (InvertibleSheaf.dual M).obj)
    rw [tensorHom_id, CategoryTheory.Functor.map_id, tensorHom_id] at hnat
    have : IsIso (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) (InvertibleSheaf.dual M).obj) := inferInstance
    have : IsIso (Functor.LaxMonoidal.μ P M.obj (InvertibleSheaf.dual M).obj) := inferInstance
    have : IsIso (P.map σ ▷ P.obj (InvertibleSheaf.dual M).obj) := inferInstance
    have h1 : IsIso (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) (InvertibleSheaf.dual M).obj ≫
        P.map (σ ▷ (InvertibleSheaf.dual M).obj)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) (InvertibleSheaf.dual M).obj) _
  change IsIso (P.map ((λ_ (InvertibleSheaf.dual M).obj).inv ≫
    (σ ▷ (InvertibleSheaf.dual M).obj) ≫ (InvertibleSheaf.evaluationDualIso M).hom))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Over `U = M.nonvanishingLocus (s i)`, the contraction `koszulContract M s p i` pulls back to an iso. -/
theorem isIso_pullback_koszulContract_of_nonvanishingLocus {X : Scheme.{0}} {d : ℕ}
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) (p : ℕ) (i : Fin d) :
    IsIso ((Scheme.Modules.pullback (M.obj.nonvanishingLocus (s i)).ι).map (koszulContract M s p i)) := by
  let U := M.obj.nonvanishingLocus (s i)
  let P := Scheme.Modules.pullback U.ι
  let Q := (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj
  have : IsIso (P.map (koszulEv M s i)) := isIso_pullback_koszulEv_of_nonvanishingLocus M s i
  have hwr : IsIso (P.map (koszulEv M s i ▷ Q)) := by
    have hnat := Functor.LaxMonoidal.μ_natural P (koszulEv M s i) (𝟙 Q)
    rw [tensorHom_id, CategoryTheory.Functor.map_id, tensorHom_id] at hnat
    have : IsIso (Functor.LaxMonoidal.μ P (InvertibleSheaf.dual M).obj Q) := inferInstance
    have : IsIso (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) Q) := inferInstance
    have : IsIso (P.map (koszulEv M s i) ▷ P.obj Q) := inferInstance
    have h1 : IsIso (Functor.LaxMonoidal.μ P (InvertibleSheaf.dual M).obj Q ≫
        P.map (koszulEv M s i ▷ Q)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ P (InvertibleSheaf.dual M).obj Q) _
  change IsIso (P.map ((koszulEv M s i ▷ Q) ≫ (λ_ Q).hom))
  rw [Functor.map_comp]
  infer_instance

/-- Contracting homotopy implies exactness in any abelian category. -/
theorem exact_of_contracting_homotopy {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex C) (r : S.X₂ ⟶ S.X₁) (h : S.X₃ ⟶ S.X₂)
    (hhtpy : r ≫ S.f + S.g ≫ h = 𝟙 S.X₂) : S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hsplit : (S.iCycles ≫ r) ≫ S.toCycles = 𝟙 S.cycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, ShortComplex.toCycles_i, Category.id_comp,
      Category.assoc]
    calc S.iCycles ≫ r ≫ S.f
        = S.iCycles ≫ (r ≫ S.f + S.g ≫ h) := by
          rw [Preadditive.comp_add, ← Category.assoc S.iCycles S.g, S.iCycles_g, zero_comp, add_zero]
      _ = S.iCycles := by rw [hhtpy, Category.comp_id]
  exact epi_of_epi_fac hsplit

/-- Open-cover exactness in `X.Modules`: `S` is exact if `pullback (U i).ι` maps `S` to an exact
short complex for every `i` in an open cover `iSup U = ⊤`. -/
theorem exact_of_iSup_eq_top {X : Scheme.{0}} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (S : ShortComplex X.Modules)
    (h : ∀ i, (S.map (Scheme.Modules.pullback (U i).ι)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Scheme.Modules.isZero_iff_of_iSup_eq_top U hU]
  intro i
  have hR : (S.map (Scheme.Modules.restrictFunctor (U i).ι)).Exact :=
    ShortComplex.exact_of_iso
      (ShortComplex.mapNatIso S (Scheme.Modules.restrictFunctorIsoPullback (U i).ι).symm) (h i)
  have hHz : IsZero (S.map (Scheme.Modules.restrictFunctor (U i).ι)).homology :=
    (ShortComplex.exact_iff_isZero_homology _).mp hR
  exact hHz.of_iso (S.mapHomologyIso (Scheme.Modules.restrictFunctor (U i).ι)).symm

/-- Open-cover monomorphism criterion in `X.Modules`. -/
theorem mono_of_iSup_eq_top {X : Scheme.{0}} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ i, Mono ((Scheme.Modules.pullback (U i).ι).map f)) : Mono f := by
  have hz : IsZero (kernel f) := by
    rw [Scheme.Modules.isZero_iff_of_iSup_eq_top U hU]
    intro i
    let rIso := Scheme.Modules.restrictFunctorIsoPullback (U i).ι
    have : Mono ((Scheme.Modules.restrictFunctor (U i).ι).map f) := by
      have hnat : (Scheme.Modules.restrictFunctor (U i).ι).map f ≫ rIso.hom.app N =
          rIso.hom.app M ≫ (Scheme.Modules.pullback (U i).ι).map f := rIso.hom.naturality f
      have := h i
      have : Mono (rIso.hom.app M ≫ (Scheme.Modules.pullback (U i).ι).map f) := mono_comp _ _
      rw [← hnat] at this
      exact mono_of_mono ((Scheme.Modules.restrictFunctor (U i).ι).map f) (rIso.hom.app N)
    have hK : IsZero (kernel ((Scheme.Modules.restrictFunctor (U i).ι).map f)) :=
      (Limits.IsZero.iff_id_eq_zero (X := _)).mpr <|
        Mono.right_cancellation (f := kernel.ι ((Scheme.Modules.restrictFunctor (U i).ι).map f)) _ _ <| by
          rw [Category.id_comp, zero_comp]
          exact Mono.right_cancellation (f := (Scheme.Modules.restrictFunctor (U i).ι).map f) _ _ (by simp)
    exact hK.of_iso (PreservesKernel.iso (Scheme.Modules.restrictFunctor (U i).ι) f)
  exact Preadditive.mono_of_isZero_kernel f hz

/-- Open-cover epimorphism criterion in `X.Modules`. -/
theorem epi_of_iSup_eq_top {X : Scheme.{0}} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ i, Epi ((Scheme.Modules.pullback (U i).ι).map f)) : Epi f := by
  have hz : IsZero (cokernel f) := by
    rw [Scheme.Modules.isZero_iff_of_iSup_eq_top U hU]
    intro i
    let rIso := Scheme.Modules.restrictFunctorIsoPullback (U i).ι
    have : Epi ((Scheme.Modules.restrictFunctor (U i).ι).map f) := by
      have hnat : (Scheme.Modules.restrictFunctor (U i).ι).map f ≫ rIso.hom.app N =
          rIso.hom.app M ≫ (Scheme.Modules.pullback (U i).ι).map f := rIso.hom.naturality f
      have := h i
      have : Epi (rIso.hom.app M ≫ (Scheme.Modules.pullback (U i).ι).map f) := epi_comp _ _
      have h2 : (rIso.hom.app M ≫ (Scheme.Modules.pullback (U i).ι).map f) ≫ rIso.inv.app N =
          (Scheme.Modules.restrictFunctor (U i).ι).map f := by rw [← hnat]; simp
      rw [← h2]; exact epi_comp _ _
    have hC : IsZero (cokernel ((Scheme.Modules.restrictFunctor (U i).ι).map f)) :=
      (Limits.IsZero.iff_id_eq_zero (X := _)).mpr <|
        Epi.left_cancellation (f := cokernel.π ((Scheme.Modules.restrictFunctor (U i).ι).map f)) _ _ <| by
          rw [Category.comp_id, comp_zero]
          exact Epi.left_cancellation (f := (Scheme.Modules.restrictFunctor (U i).ι).map f) _ _ (by simp)
    exact hC.of_iso (PreservesCokernel.iso (Scheme.Modules.restrictFunctor (U i).ι) f)
  exact Preadditive.epi_of_isZero_cokernel f hz

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
