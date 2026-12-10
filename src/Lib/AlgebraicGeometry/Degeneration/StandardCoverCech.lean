module

public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Rigid.Affinoid.StandardCover

/-!
# Standard-Cover Čech Acyclicity Wrappers for Affinoid Algebras

Unpacks `TauCeti.AffinoidSubdomain.quasiIso_cechAugmentation_of_span_eq_top` into concrete
gluing and degree-1 cocycle splitting lemmas for standard rational covers of any affinoid
Banach `K`-algebra `A`:
* `existsUnique_gluing_of_standardCover`
* `exists_splitting_cocycle_of_standardCover`
* `exists_splitting_cocycle_of_standardCover_add`
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite TauCeti
namespace Lib.AlgebraicGeometry.Degeneration

universe u
private abbrev sectionsPresheaf (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (A : Type u) [CommRing A] [Algebra K A] : (AffinoidSubdomain K A)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  AffinoidSubdomain.presheaf ⋙ forget₂ (CommAlgCat K) CommRingCat ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

private lemma sectionsPresheaf_map_apply {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type u} [CommRing A] [Algebra K A] {U V : AffinoidSubdomain K A} (f : U ⟶ V) (x : V.sections) :
    (sectionsPresheaf K A).map f.op x = AffinoidSubdomain.restrict f.le x := by
  rw [show f = homOfLE f.le from Subsingleton.elim _ _]; rfl

private lemma sectionsPresheaf_map_obj_apply {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type u} [CommRing A] [Algebra K A] {U V : AffinoidSubdomain K A}
    (f : U ⟶ V) (x : (sectionsPresheaf K A).obj (op V)) :
    ((sectionsPresheaf K A).map f.op x : U.sections) = AffinoidSubdomain.restrict f.le x := by
  rw [show f = homOfLE f.le from Subsingleton.elim _ _]; rfl

private lemma cech_d_pi {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type u} [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)] {T : Finset A}
    (U : T → AffinoidSubdomain K A) {n : ℕ} (k : Fin (n + 2) → T) (x : ((cechComplexFunctor U).obj (sectionsPresheaf K A)).X n) :
    (Pi.π _ k : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k j))))
        ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) (n + 1)).hom (((cechComplexFunctor U).obj (sectionsPresheaf K A)).d n (n + 1) x)) =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (sectionsPresheaf K A).map (Pi.lift fun j ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove j)).op
          ((Pi.π _ (k ∘ m.succAbove) : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k (m.succAbove j)))))
            ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) n).hom x)) := by
  have h := ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π U (sectionsPresheaf K A) n k) x
  refine h.trans <| (DFunLike.congr_fun (map_sum AddCommGrpCat.homAddEquiv _ _) x).trans <|
    (AddMonoidHom.finsetSum_apply _ _ x).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  change (AddCommGrpCat.homAddEquiv ((-1 : ℤ) ^ (m : ℕ) • _)) x = _
  rw [map_zsmul, AddMonoidHom.zsmul_apply, AddCommGrpCat.homAddEquiv_apply]; rfl

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- **Degree-0 Čech gluing on standard rational covers**. -/
theorem existsUnique_gluing_of_standardCover {T : Finset A} (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set A) = ⊤) (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (s : ∀ t : T, (U t).sections) (hs : ∀ t₁ t₂ : T, AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (s t₁) =
      AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (s t₂)) :
    ∃! a : A, ∀ t : T, (U t).toSections a = s t := by
  have hQ := AffinoidSubdomain.quasiIso_cechAugmentation_of_span_eq_top hT hspan U hU
  have hsh := (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff _ _).2
    ((TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff U isTerminalTop (sectionsPresheaf K A)).1 (hQ.quasiIsoAt 0))
  have hπ : (fun i ↦ isTerminalTop.from (U i)) = fun i ↦ homOfLE le_top := funext fun _ ↦ Subsingleton.elim _ _
  rw [hπ, Presieve.isSheafFor_arrows_iff] at hsh
  obtain ⟨g, hg, huniq⟩ := hsh s ((Presieve.Arrows.compatible_homOfLE_iff
    (P := sectionsPresheaf K A ⋙ forget AddCommGrpCat) (fun _ ↦ le_top) s).2 fun t₁ t₂ ↦ hs t₁ t₂)
  let e := AffinoidSubdomain.globalSectionsAlgEquiv hA.out
  refine ⟨e g, fun t ↦ ?_, fun a' ha' ↦ ?_⟩
  · have hg' : (⊤ : AffinoidSubdomain K A).toSections (e g) = g := by
      change (AffinoidSubdomain.univ hA.out).toSections (e g) = g
      rw [← AffinoidSubdomain.globalSectionsAlgEquiv_symm_apply hA.out (e g)]; exact e.symm_apply_apply g
    rw [← AffinoidSubdomain.restrict_toSections (le_top : U t ≤ ⊤) (e g), hg']; exact hg t
  · have hg' : g = (⊤ : AffinoidSubdomain K A).toSections a' := (huniq _ fun t ↦ by
      change AffinoidSubdomain.restrict (le_top : U t ≤ ⊤) ((⊤ : AffinoidSubdomain K A).toSections a') = s t
      rw [AffinoidSubdomain.restrict_toSections]; exact ha' t).symm
    rw [hg']; exact (AffinoidSubdomain.globalSectionsAlgEquiv_toSections hA.out a').symm

/-- **Degree-1 Čech acyclicity on standard rational covers**. -/
theorem exists_splitting_cocycle_of_standardCover {T : Finset A} (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set A) = ⊤) (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (c : ∀ t₁ t₂ : T, (U t₁ ⊓ U t₂).sections)
    (hc : ∀ t₁ t₂ t₃ : T,
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂) (c t₁ t₂) -
        AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃) (c t₁ t₃) +
        AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃) (c t₂ t₃) = 0) :
    ∃ h : ∀ t : T, (U t).sections, ∀ t₁ t₂ : T,
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (h t₁) -
        AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (h t₂) = c t₁ t₂ := by
  have hQ := AffinoidSubdomain.quasiIso_cechAugmentation_of_span_eq_top hT hspan U hU
  have hex1 : ((cechComplexFunctor U).obj (sectionsPresheaf K A)).ExactAt 1 :=
    ((TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff U isTerminalTop (sectionsPresheaf K A)).1 hQ).2 0
  have hshort := (HomologicalComplex.exactAt_iff' ((cechComplexFunctor U).obj (sectionsPresheaf K A)) 0 1 2 (by simp) (by simp)).mp hex1
  have le_pair (k : Fin 2 → T) : (∏ᶜ fun j ↦ U (k j)) ≤ U (k 0) ⊓ U (k 1) := le_inf (Pi.π (fun j ↦ U (k j)) 0).le (Pi.π (fun j ↦ U (k j)) 1).le
  have pair_le (k : Fin 2 → T) : U (k 0) ⊓ U (k 1) ≤ (∏ᶜ fun j ↦ U (k j)) :=
    (Pi.lift (fun j : Fin 2 ↦ match j with | 0 => homOfLE inf_le_left | 1 => homOfLE inf_le_right : ∀ j : Fin 2, U (k 0) ⊓ U (k 1) ⟶ U (k j))).le
  let xPart (k : Fin 2 → T) : (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k j))) := AffinoidSubdomain.restrict (le_pair k) (-c (k 0) (k 1))
  let xHom (k : Fin 2 → T) := (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (xPart k)
  let x : ((cechComplexFunctor U).obj (sectionsPresheaf K A)).X 1 := (TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).inv (Pi.lift xHom (ULift.up 1))
  have hx_pi (k : Fin 2 → T) : (Pi.π _ k : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k j)))) ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).hom x) = xPart k := by
    have hx' : (TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).hom x = Pi.lift xHom (ULift.up 1) :=
      ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).inv_hom_id (Pi.lift xHom (ULift.up 1))
    rw [hx']; exact (ConcreteCategory.congr_hom (Pi.lift_comp_π xHom k) (ULift.up 1)).trans (AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one (xPart k))
  have hcocycle : ((cechComplexFunctor U).obj (sectionsPresheaf K A)).d 1 2 x = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 2).hom).1 inferInstance
    rw [map_zero]; apply Concrete.limit_ext; rintro ⟨k⟩
    refine (cech_d_pi U k x).trans ?_
    rw [Fin.sum_univ_three]
    have le_triple : (∏ᶜ fun j : Fin 3 ↦ U (k j)) ≤ U (k 0) ⊓ U (k 1) ⊓ U (k 2) := le_inf (le_inf (Pi.π _ 0).le (Pi.π _ 1).le) (Pi.π _ 2).le
    have h012 := congrArg (AffinoidSubdomain.restrict le_triple) (hc (k 0) (k 1) (k 2))
    simp only [map_add, map_sub, map_zero, ← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp] at h012
    have hterm (m : Fin 3) (i₀ i₁ : Fin 3) (h₀ : m.succAbove 0 = i₀) (h₁ : m.succAbove 1 = i₁) :
        (-1 : ℤ) ^ (m : ℕ) • (sectionsPresheaf K A).map (Pi.lift fun j ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove j)).op
          ((Pi.π _ (k ∘ m.succAbove) : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k (m.succAbove j))))) ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).hom x)) =
        (-1 : ℤ) ^ (m : ℕ) • (-AffinoidSubdomain.restrict (le_inf (Pi.π _ i₀).le (Pi.π _ i₁).le) (c (k i₀) (k i₁))) := by
      subst h₀ h₁; congr 1; rw [hx_pi, sectionsPresheaf_map_obj_apply]
      change AffinoidSubdomain.restrict _ (AffinoidSubdomain.restrict _ _) = _; rw [← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp, map_neg]; rfl
    rw [hterm 0 1 2 rfl rfl, hterm 1 0 2 rfl rfl, hterm 2 0 1 rfl rfl]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, Fin.val_two, even_two, Even.neg_one_pow]
    have hsum012 : (-AffinoidSubdomain.restrict (le_inf (Pi.π _ 1).le (Pi.π _ 2).le) (c (k 1) (k 2)) +
        -(-AffinoidSubdomain.restrict (le_inf (Pi.π _ 0).le (Pi.π _ 2).le) (c (k 0) (k 2))) +
        -AffinoidSubdomain.restrict (le_inf (Pi.π _ 0).le (Pi.π _ 1).le) (c (k 0) (k 1)) : (∏ᶜ fun j : Fin 3 ↦ U (k j)).sections) = 0 := by
      rw [← neg_eq_zero, ← h012]; abel
    rw [map_zero]; exact hsum012
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff_function_exact _).mp hshort x |>.mp hcocycle
  have hsingle (t : T) : U t ≤ ∏ᶜ fun _ : Fin 1 ↦ U t := (Pi.lift fun _ ↦ 𝟙 (U t)).le
  let h : ∀ t : T, (U t).sections := fun t ↦ AffinoidSubdomain.restrict (hsingle t) ((Pi.π _ (fun _ : Fin 1 ↦ t) : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun _ : Fin 1 ↦ U t))) ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 0).hom y))
  refine ⟨h, fun t₁ t₂ ↦ ?_⟩
  let k : Fin 2 → T := ![t₁, t₂]
  have hyk := congrArg (fun z ↦ (Pi.π _ k : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k j)))) ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 1).hom z)) hy
  rw [hx_pi k] at hyk
  have hd := hyk.symm.trans (cech_d_pi U k y)
  rw [Fin.sum_univ_two] at hd
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul] at hd
  have hd0 := congrArg ((sectionsPresheaf K A).map (homOfLE (pair_le k)).op) hd
  rw [map_add, map_neg] at hd0
  have hleft : (sectionsPresheaf K A).map (homOfLE (pair_le k)).op (xPart k) =
      (-c (k 0) (k 1) : (sectionsPresheaf K A).obj (op (U (k 0) ⊓ U (k 1)))) := by
    rw [sectionsPresheaf_map_obj_apply]; dsimp [xPart]
    rw [← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp, AffinoidSubdomain.restrict_refl, AlgHom.id_apply]
  have h01_aux (k' : Fin 1 → T) (t : T) (hk' : k' = fun _ ↦ t) (f : ∏ᶜ (fun j ↦ U (k j)) ⟶ ∏ᶜ (fun j ↦ U (k' j)))
      (hle : U (k 0) ⊓ U (k 1) ≤ U t) :
      (sectionsPresheaf K A).map (homOfLE (pair_le k)).op ((sectionsPresheaf K A).map f.op
        ((Pi.π _ k' : _ ⟶ (sectionsPresheaf K A).obj (op (∏ᶜ fun j ↦ U (k' j)))) ((TauCeti.CategoryTheory.cechXIso U (sectionsPresheaf K A) 0).hom y))) =
      (AffinoidSubdomain.restrict hle (h t) : (sectionsPresheaf K A).obj (op (U (k 0) ⊓ U (k 1)))) := by
    subst hk'; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      show (homOfLE (pair_le k) ≫ f) = (homOfLE hle ≫ homOfLE (hsingle t)) from Subsingleton.elim _ _,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, sectionsPresheaf_map_obj_apply, sectionsPresheaf_map_obj_apply]
  have h0 := h01_aux (k ∘ Fin.succAbove 0) t₂ (funext fun j ↦ by fin_cases j; rfl) (Pi.lift fun j ↦ Pi.π (fun j ↦ U (k j)) (Fin.succAbove 0 j)) inf_le_right
  have h1 := h01_aux (k ∘ Fin.succAbove 1) t₁ (funext fun j ↦ by fin_cases j; rfl) (Pi.lift fun j ↦ Pi.π (fun j ↦ U (k j)) (Fin.succAbove 1 j)) inf_le_left
  have hd0' : (-c t₁ t₂ : (U t₁ ⊓ U t₂).sections) = AffinoidSubdomain.restrict inf_le_right (h t₂) + -AffinoidSubdomain.restrict inf_le_left (h t₁) :=
    (hleft.symm.trans hd0).trans (congrArg₂ (fun a b ↦ a + -b) h0 h1)
  exact ((by abel : AffinoidSubdomain.restrict inf_le_left (h t₁) - AffinoidSubdomain.restrict inf_le_right (h t₂) =
    -(AffinoidSubdomain.restrict inf_le_right (h t₂) + -AffinoidSubdomain.restrict inf_le_left (h t₁))).trans
    (congrArg Neg.neg hd0').symm).trans (neg_neg _)

/-- Additive-cocycle variant of `exists_splitting_cocycle_of_standardCover`. -/
theorem exists_splitting_cocycle_of_standardCover_add {T : Finset A} (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set A) = ⊤) (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (c : ∀ t₁ t₂ : T, (U t₁ ⊓ U t₂).sections)
    (hc : ∀ t₁ t₂ t₃ : T,
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂) (c t₁ t₂) +
        AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃) (c t₂ t₃) =
        AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃) (c t₁ t₃)) :
    ∃ h : ∀ t : T, (U t).sections, ∀ t₁ t₂ : T,
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (h t₁) -
        AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (h t₂) = c t₁ t₂ :=
  exists_splitting_cocycle_of_standardCover hT hspan U hU c fun t₁ t₂ t₃ ↦ by
    have h := hc t₁ t₂ t₃; rw [← sub_eq_zero] at h; simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
end Lib.AlgebraicGeometry.Degeneration
