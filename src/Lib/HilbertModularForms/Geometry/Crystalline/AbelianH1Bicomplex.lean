module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Čech Bicomplex for Product Covers

Constructs the Čech bicomplex `cechBi U' V' N` in `AddCommGrpCat.{u}`, the diagonal cochain map
`cupZMap U' V' N : (cechBi U' V' N).total (.up ℕ) ⟶ Č•(prodCov U' V', N)`, and proves `cupZMap`
induces an isomorphism on degree-0 cohomology for any presheaf `N`.
-/

public section
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite TauCeti TauCeti.CategoryTheory
universe u
namespace Lib.HilbertModularForms.Geometry.Crystalline

variable {Z : TopCat.{u}} {ι κ : Type u} (U' : ι → Opens Z) (V' : κ → Opens Z)

/-- Product open family `(a, b) ↦ U' a ⊓ V' b` on a topological space `Z`. -/
@[expose] def prodCov : ι × κ → Opens Z := fun ab ↦ U' ab.1 ⊓ V' ab.2

/-- Restriction presheaf functor `N ↦ (W ↦ N(W ⊓ -))`. -/
abbrev resFunctor (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (Opens Z)ᵒᵖ ⥤ (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  prod.functor.op ⋙ Functor.opHom (Opens Z) (Opens Z) ⋙
    (Functor.whiskeringRight (Opens Z)ᵒᵖ (Opens Z)ᵒᵖ AddCommGrpCat.{u}).obj N

/-- Presheaf-valued Čech complex `W ↦ Č•(V', N(W ⊓ -))`. -/
abbrev presheafCechComplex (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    CochainComplex ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ where
  X q := (resFunctor N ⋙ cechComplexFunctor V') ⋙ HomologicalComplex.eval AddCommGrpCat.{u} (.up ℕ) q
  d q q' := Functor.whiskerLeft (resFunctor N ⋙ cechComplexFunctor V')
    (HomologicalComplex.dNatTrans AddCommGrpCat.{u} (.up ℕ) q q')
  shape q q' h := by ext W; simp [HomologicalComplex.shape _ _ _ h]
  d_comp_d' q q' q'' _ _ := by ext W; simp

/-- Functoriality of `presheafCechComplex` in the presheaf `N`. -/
@[expose] def presheafCechComplexMap {N₁ N₂ : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : N₁ ⟶ N₂) :
    presheafCechComplex V' N₁ ⟶ presheafCechComplex V' N₂ where
  f q := Functor.whiskerLeft prod.functor.op
    (Functor.whiskerLeft (Functor.opHom (Opens Z) (Opens Z))
      (Functor.whiskerRight ((Functor.whiskeringRight (Opens Z)ᵒᵖ (Opens Z)ᵒᵖ AddCommGrpCat.{u}).map α)
        (cechComplexFunctor V' ⋙ HomologicalComplex.eval AddCommGrpCat.{u} (.up ℕ) q)))
  comm' q q' _ := by
    ext W : 2
    dsimp only [presheafCechComplex, resFunctor, Functor.comp_obj, Functor.op_obj,
      Functor.opHom_obj, Functor.whiskeringRight_obj_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, HomologicalComplex.dNatTrans_app, NatTrans.comp_app]
    exact ((cechComplexFunctor V').map
      (Functor.whiskerLeft (prod.functor.obj W.unop).op α)).comm q q'

/-- Čech bicomplex in `AddCommGrpCat.{u}` associated to two open families `U'` and `V'`. -/
abbrev cechBi (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ) :=
  HomologicalComplex₂.flip
    (((cechComplexFunctor U').mapHomologicalComplex (.up ℕ)).obj (presheafCechComplex V' N))

/-- Map of Čech bicomplexes induced by a morphism of presheaves. -/
@[expose] def cechBiMap {N₁ N₂ : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : N₁ ⟶ N₂) :
    cechBi U' V' N₁ ⟶ cechBi U' V' N₂ :=
  (HomologicalComplex₂.flipFunctor _ _ _).map
    (((cechComplexFunctor U').mapHomologicalComplex (.up ℕ)).map (presheafCechComplexMap V' α))

/-- Projection onto the `(a, b)` factor of `((cechBi U' V' N).X p).X q`. -/
@[expose] def cechBiComp (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) {p q : ℕ}
    (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) :
    ((cechBi U' V' N).X p).X q ⟶
      N.obj (op ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j)))) :=
  (cechXIso U' ((presheafCechComplex V' N).X q) p).hom ≫ Pi.π _ a ≫
    (cechXIso V' ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) q).hom ≫ Pi.π _ b

lemma prodCov_le_inter {p q n : ℕ} (h : p + q = n) (c : Fin (n + 1) → ι × κ) :
    (∏ᶜ fun l ↦ prodCov U' V' (c l)) ≤
      ((∏ᶜ fun i : Fin (p + 1) ↦ U' (c (Fin.castLE (by omega) i)).1) ⨯
        (∏ᶜ fun j : Fin (q + 1) ↦ V' (c (Fin.cast (by omega) (Fin.natAdd p j))).2)) :=
  leOfHom (Limits.prod.lift
    (Pi.lift fun i : Fin (p + 1) ↦
      Pi.π (fun l ↦ prodCov U' V' (c l)) (Fin.castLE (by omega) i) ≫ homOfLE inf_le_left)
    (Pi.lift fun j : Fin (q + 1) ↦
      Pi.π (fun l ↦ prodCov U' V' (c l)) (Fin.cast (by omega) (Fin.natAdd p j)) ≫
        homOfLE inf_le_right))

private theorem sum_neg_one_pow_zsmul_succAbove_bimap {G : Type*} [AddCommGroup G] {p q : ℕ}
    (F : (Fin (p + 1) → Fin (p + q + 2)) → (Fin (q + 1) → Fin (p + q + 2)) → G) :
    ∑ j : Fin (p + q + 2), (-1 : ℤ) ^ (j : ℕ) •
        F (j.succAbove ∘ Fin.castLE (by omega))
          (j.succAbove ∘ fun i ↦ Fin.cast (by omega) (Fin.natAdd p i)) =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          F (Fin.castLE (by omega) ∘ i.succAbove)
            (fun i ↦ Fin.cast (by omega) (Fin.natAdd (p + 1) i))) +
        (-1 : ℤ) ^ p • (∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
          F (Fin.castLE (by omega))
            ((fun i ↦ Fin.cast (by omega) (Fin.natAdd p i)) ∘ i.succAbove)) := by
  have hF {σ σ' : Fin (p + 1) → Fin (p + q + 2)} {τ τ' : Fin (q + 1) → Fin (p + q + 2)}
      (hσ : ∀ i, (σ i : ℕ) = σ' i) (hτ : ∀ i, (τ i : ℕ) = τ' i) : F σ τ = F σ' τ' := by
    rw [show σ = σ' from funext fun i ↦ Fin.ext (hσ i),
      show τ = τ' from funext fun i ↦ Fin.ext (hτ i)]
  rw [← Fin.sum_congr' _ (show p + 1 + (q + 1) = p + q + 2 by omega), Fin.sum_univ_add,
    Finset.smul_sum, Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1)]
  have key {P₁ P₂ Q₁ Q₂ S T : G} (h₁ : P₁ = Q₁) (h₂ : P₂ = Q₂) (h : S + T = 0) :
      P₁ + P₂ = Q₁ + S + (T + Q₂) := by rw [h₁, h₂, add_assoc Q₁, ← add_assoc S, h, zero_add]
  refine key (Finset.sum_congr rfl fun x _ ↦ ?_) (Finset.sum_congr rfl fun x _ ↦ ?_) ?_
  · congr 1
    refine hF (fun i ↦ ?_) (fun i ↦ ?_) <;>
      · unfold Fin.succAbove; dsimp only [Function.comp_apply]
        split_ifs <;> simp only [Fin.val_cast, Fin.val_castLE, Fin.val_castAdd, Fin.val_natAdd,
          Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
  · rw [smul_smul, ← pow_add]
    congr 1
    · congr 1; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    · refine hF (fun i ↦ ?_) (fun i ↦ ?_) <;>
        · unfold Fin.succAbove; dsimp only [Function.comp_apply]
          split_ifs <;> simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd,
            Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
  · simp only [Fin.val_last, Fin.val_zero, pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul,
      neg_add_eq_zero]
    congr 1
    refine hF (fun i ↦ ?_) (fun i ↦ ?_) <;>
      · unfold Fin.succAbove; dsimp only [Function.comp_apply]
        split_ifs <;> simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd,
          Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, Fin.lt_def] at * <;> omega

private lemma cechBiComp_d_fst {N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}} {p q : ℕ}
    (a : Fin (p + 2) → ι) (b : Fin (q + 1) → κ) :
    ((cechBi U' V' N).d p (p + 1)).f q ≫ cechBiComp U' V' N a b =
      ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
        (cechBiComp U' V' N (a ∘ k.succAbove) b ≫
          N.map (homOfLE (leOfHom (Limits.prod.lift
            (Pi.lift fun i ↦ Limits.prod.fst ≫ Pi.π _ (k.succAbove i))
            Limits.prod.snd))).op) := by
  dsimp only [cechBiComp]; simp only [Category.assoc]
  erw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π]; rfl

private lemma cechBiComp_d_snd {N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}} {p q : ℕ}
    (a : Fin (p + 1) → ι) (b : Fin (q + 2) → κ) :
    ((cechBi U' V' N).X p).d q (q + 1) ≫ cechBiComp U' V' N a b =
      ∑ l : Fin (q + 2), (-1 : ℤ) ^ (l : ℕ) • (cechBiComp U' V' N a (b ∘ l.succAbove) ≫
        N.map (homOfLE (leOfHom (Limits.prod.lift Limits.prod.fst
          (Pi.lift fun j ↦ Limits.prod.snd ≫ Pi.π _ (l.succAbove j))))).op) := by
  dsimp only [cechBiComp]; simp only [Category.assoc]
  erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]; congr 1

/-- Diagonal cochain map `Tot(cechBi U' V' N) ⟶ Č•(prodCov U' V', N)`. -/
@[expose] def cupZMap (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (cechBi U' V' N).total (.up ℕ) ⟶ (cechComplexFunctor (prodCov U' V')).obj N where
  f n := (cechBi U' V' N).totalDesc fun p q hpq ↦
    Pi.lift fun c : Fin (n + 1) → ι × κ ↦
      cechBiComp U' V' N
        (fun i : Fin (p + 1) ↦ (c (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq)) i)).1)
        (fun j : Fin (q + 1) ↦ (c (Fin.cast (Nat.add_assoc p q 1 ▸
          congrArg (· + 1) (show p + q = n from hpq)) (Fin.natAdd p j))).2) ≫
        N.map (homOfLE (prodCov_le_inter U' V' hpq c)).op
  comm' n j hnj := by
    obtain rfl : n + 1 = j := hnj
    apply HomologicalComplex₂.total.hom_ext; intro p q hpq; change p + q = n at hpq
    refine (cancel_mono (cechXIso (prodCov U' V') N (n + 1)).hom).1 ?_
    refine Pi.hom_ext _ _ fun c ↦ ?_; simp only [Category.assoc]
    erw [HomologicalComplex₂.ι_totalDesc_assoc]
    rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π]; erw [Preadditive.comp_sum]
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      reassoc_of% (HomologicalComplex₂.ι_D₁ (cechBi U' V' N) (.up ℕ) n (n + 1)),
      reassoc_of% (HomologicalComplex₂.ι_D₂ (cechBi U' V' N) (.up ℕ) n (n + 1)),
      reassoc_of% (HomologicalComplex₂.d₁_eq (cechBi U' V' N) (.up ℕ) (rfl : (ComplexShape.up ℕ).Rel p (p + 1)) q (n + 1) (by change p + 1 + q = n + 1; omega)),
      reassoc_of% (HomologicalComplex₂.d₂_eq (cechBi U' V' N) (.up ℕ) p (rfl : (ComplexShape.up ℕ).Rel q (q + 1)) (n + 1) (by change p + (q + 1) = n + 1; omega)),
      Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc]
    erw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc_assoc]
    rw [cechXIso_hom_π]; erw [Pi.lift_comp_π, Pi.lift_comp_π]
    rw [Finset.sum_congr rfl fun (j' : Fin (n + 2)) _ ↦ show _ = (-1 : ℤ) ^ (j' : ℕ) •
        (cechBiComp U' V' N (fun i ↦ ((c ∘ j'.succAbove) (Fin.castLE (Nat.succ_le_succ (Nat.le.intro hpq)) i)).1)
          (fun l ↦ ((c ∘ j'.succAbove) (Fin.cast (Nat.add_assoc p q 1 ▸
            congrArg (· + 1) (show p + q = n from hpq)) (Fin.natAdd p l))).2) ≫
          N.map (homOfLE (leOfHom ((Pi.lift fun x ↦ Pi.π (fun m ↦ prodCov U' V' (c m))
            (j'.succAbove x)) ≫ homOfLE (prodCov_le_inter U' V' hpq (c ∘ j'.succAbove))))).op) from by
      erw [Preadditive.comp_zsmul, cechXIso_hom_π_assoc, Pi.lift_comp_π_assoc, Category.assoc, ← N.map_comp, ← op_comp]
      exact congrArg (fun φ ↦ (-1 : ℤ) ^ (j' : ℕ) • (cechBiComp U' V' N _ _ ≫ N.map (op φ))) (Subsingleton.elim _ _)]
    change _ = (1 : ℤ) • _ + (((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) • _; rw [one_zsmul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    erw [← Category.assoc (((cechBi U' V' N).d p (p + 1)).f q), ← Category.assoc (((cechBi U' V' N).X p).d q (q + 1)),
      cechBiComp_d_fst, cechBiComp_d_snd, Preadditive.sum_comp, Preadditive.sum_comp]
    subst hpq
    refine (sum_neg_one_pow_zsmul_succAbove_bimap fun σ τ ↦
      cechBiComp U' V' N (fun i ↦ (c (σ i)).1) (fun l ↦ (c (τ l)).2) ≫
        N.map (homOfLE (leOfHom (Limits.prod.lift
          (Pi.lift fun i ↦ Pi.π (fun m ↦ prodCov U' V' (c m)) (σ i) ≫ homOfLE inf_le_left)
          (Pi.lift fun l ↦ Pi.π (fun m ↦ prodCov U' V' (c m)) (τ l) ≫ homOfLE inf_le_right)))).op).trans
      (congrArg₂ (· + (-1 : ℤ) ^ p • ·)
        (Finset.sum_congr rfl fun _ _ ↦ by erw [Preadditive.zsmul_comp, Category.assoc, ← N.map_comp, ← op_comp, homOfLE_comp]; rfl)
        (Finset.sum_congr rfl fun _ _ ↦ by erw [Preadditive.zsmul_comp, Category.assoc, ← N.map_comp, ← op_comp, homOfLE_comp]; rfl)).symm

theorem cupZMap_naturality {N₁ N₂ : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : N₁ ⟶ N₂) :
    HomologicalComplex₂.total.map (cechBiMap U' V' α) (.up ℕ) ≫ cupZMap U' V' N₂ =
      cupZMap U' V' N₁ ≫ (cechComplexFunctor (prodCov U' V')).map α := by
  ext n : 1; apply HomologicalComplex₂.total.hom_ext; intro p q hpq
  refine (cancel_mono (cechXIso (prodCov U' V') N₂ n).hom).1 ?_
  refine Pi.hom_ext _ _ fun c ↦ ?_; unfold cupZMap
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  erw [HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc_assoc]
  erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π]
  rw [cechXIso_hom_π_assoc, cechXIso_hom_π]
  erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    ← Category.assoc (((cechBiMap U' V' α).f p).f q),
    Category.assoc (cechBiComp U' V' N₁ _ _), α.naturality _,
    ← Category.assoc (cechBiComp U' V' N₁ _ _)]
  refine congrArg (· ≫ N₂.map _) ?_
  dsimp only [cechBiMap, cechBiComp, HomologicalComplex₂.flipFunctor, presheafCechComplexMap]
  simp only [Category.assoc]; erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc]
  congr 2; erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π]; rfl

theorem isIso_homologyMap_cupZMap_zero (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsIso (HomologicalComplex.homologyMap (cupZMap U' V' N) 0) := by
  rw [(IsIso.eq_inv_comp _).mpr (HomologicalComplex.homologyπ_naturality (cupZMap U' V' N) 0)]
  have hf0 : IsIso ((cupZMap U' V' N).f 0) := by
    let inv0 : ((cechComplexFunctor (prodCov U' V')).obj N).X 0 ⟶
        ((cechBi U' V' N).total (.up ℕ)).X 0 :=
      (Pi.lift fun a : Fin 1 → ι ↦ (Pi.lift fun b : Fin 1 → κ ↦
          (cechXIso (prodCov U' V') N 0).hom ≫ Pi.π _ (fun _ ↦ (a 0, b 0)) ≫
            N.map (homOfLE (show (prod.functor.obj (∏ᶜ fun i : Fin 1 ↦ U' (a i))).obj
                (∏ᶜ fun j : Fin 1 ↦ V' (b j)) ≤ ∏ᶜ fun _ : Fin 1 ↦ prodCov U' V' (a 0, b 0) from
              leOfHom (Pi.lift fun _ ↦ homOfLE (le_trans
                (le_inf (leOfHom Limits.prod.fst) (leOfHom Limits.prod.snd))
                (inf_le_inf (leOfHom (Pi.π _ 0)) (leOfHom (Pi.π _ 0))))))).op) ≫
          (cechXIso V' ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) 0).inv) ≫
        (cechXIso U' ((presheafCechComplex V' N).X 0) 0).inv ≫
        (cechBi U' V' N).ιTotal (.up ℕ) 0 0 0 rfl
    refine ⟨inv0, ?_, ?_⟩
    · apply HomologicalComplex₂.total.hom_ext; intro p q hpq; change p + q = 0 at hpq
      rcases (by omega : p = 0 ∧ q = 0) with ⟨rfl, rfl⟩
      rw [Category.comp_id, ← Category.id_comp ((cechBi U' V' N).ιTotal (.up ℕ) 0 0 0 hpq)]
      dsimp only [inv0]
      simp only [← Category.assoc]
      refine congrArg (· ≫ (cechBi U' V' N).ιTotal (.up ℕ) 0 0 0 rfl) ?_
      refine (cancel_mono (cechXIso U' ((presheafCechComplex V' N).X 0) 0).hom).1 ?_
      refine Pi.hom_ext _ _ fun a ↦ ?_
      refine (cancel_mono (cechXIso V' ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) 0).hom).1 ?_
      refine Pi.hom_ext _ _ fun b ↦ ?_
      unfold cupZMap; simp only [Category.assoc]; rw [Category.id_comp]
      erw [HomologicalComplex₂.ι_totalDesc_assoc]
      rw [Iso.inv_hom_id_assoc]; erw [Pi.lift_comp_π_assoc,
        Category.assoc _ (cechXIso V' _ 0).inv, Iso.inv_hom_id_assoc, Pi.lift_comp_π,
        cechXIso_hom_π_assoc, Pi.lift_comp_π_assoc]
      have hsimp : ∀ {a₁ a₂ : Fin 1 → ι} {b₁ b₂ : Fin 1 → κ} {W₀ : Opens Z} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h₁ : W₀ ≤ ((∏ᶜ fun i ↦ U' (a₁ i)) ⨯ ∏ᶜ fun j ↦ V' (b₁ j)))
          (h₂ : ((∏ᶜ fun i ↦ U' (a₂ i)) ⨯ ∏ᶜ fun j ↦ V' (b₂ j)) ≤ W₀),
          (cechBiComp U' V' N a₁ b₁ ≫ N.map (homOfLE h₁).op) ≫ N.map (homOfLE h₂).op = cechBiComp U' V' N a₂ b₂ := by
        rintro a₁ _ b₁ _ _ rfl rfl _ _
        rw [Category.assoc, ← N.map_comp, ← op_comp, homOfLE_comp,
          show homOfLE _ = 𝟙 _ from Subsingleton.elim _ _, op_id, N.map_id, Category.comp_id]
      erw [hsimp (funext fun i ↦ congrArg a (Subsingleton.elim 0 i))
        (funext fun j ↦ congrArg b (Subsingleton.elim 0 j)), Category.id_comp]; rfl
    · refine (cancel_mono (cechXIso (prodCov U' V') N 0).hom).1 ?_; refine Pi.hom_ext _ _ fun c ↦ ?_
      rw [Category.assoc, Category.id_comp]; dsimp only [inv0]; unfold cupZMap
      simp only [Category.assoc]; erw [HomologicalComplex₂.ι_totalDesc_assoc]
      rw [cechXIso_hom_π]; erw [Pi.lift_comp_π]; dsimp only [cechBiComp]; simp only [Category.assoc]
      erw [Iso.inv_hom_id_assoc, Pi.lift_comp_π_assoc, Category.assoc _ (cechXIso V' _ 0).inv,
        Iso.inv_hom_id_assoc, Pi.lift_comp_π_assoc, Category.assoc, Category.assoc, cechXIso_hom_π_assoc,
        ← N.map_comp, ← op_comp, homOfLE_comp]
      have hpi_eq : ∀ {F : (Fin 1 → ι × κ) → Opens Z} (x y : Fin 1 → ι × κ) (hxy : x = y) hle,
          Pi.π (fun i ↦ N.obj (op (F i))) x ≫ N.map (homOfLE hle).op = Pi.π (fun i ↦ N.obj (op (F i))) y := by
        rintro F x _ rfl _; rw [show homOfLE _ = 𝟙 _ from Subsingleton.elim _ _, op_id, N.map_id, Category.comp_id]
      erw [hpi_eq _ c (funext fun i ↦ congrArg c (Subsingleton.elim 0 i))]; rfl
  have hpi_ext : ∀ {α : Type u} {G : α → AddCommGrpCat.{u}} (x : ↑(∏ᶜ G)), (∀ i, (Pi.π G i).hom x = 0) → x = 0 :=
    fun {α G} x hx ↦ by
      have h0 : AddCommGrpCat.ofHom ((zmultiplesHom (↑(∏ᶜ G)) x).comp
          { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }) = 0 :=
        Pi.hom_ext _ _ fun i ↦ by
          ext ⟨k⟩; rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
            Function.comp_apply, zero_comp, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]; dsimp; rw [map_zsmul, hx i, smul_zero]
      simpa using congrArg (fun φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ∏ᶜ G ↦ φ.hom ⟨1⟩) h0
  let T := (cechBi U' V' N).total (.up ℕ); let C := (cechComplexFunctor (prodCov U' V')).obj N
  let g : C.cycles 0 ⟶ T.X 0 := C.iCycles 0 ≫ inv ((cupZMap U' V' N).f 0)
  let invTot0 : T.X 0 ⟶ ((cechBi U' V' N).X 0).X 0 := (cechBi U' V' N).totalDesc fun p q hpq ↦
    eqToHom (by have ⟨hp0, hq0⟩ : p = 0 ∧ q = 0 := (by change p + q = 0 at hpq; omega); rw [hp0, hq0])
  have hinvTot0 : invTot0 ≫ (cechBi U' V' N).ιTotal (.up ℕ) 0 0 0 rfl = 𝟙 (T.X 0) := by
    apply HomologicalComplex₂.total.hom_ext; intro p q hpq; change p + q = 0 at hpq
    rcases (by omega : p = 0 ∧ q = 0) with ⟨rfl, rfl⟩
    dsimp only [invTot0]; rw [HomologicalComplex₂.ι_totalDesc_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hg : g ≫ T.d 0 1 = 0 := by
    ext w; let z := g.hom w
    have hcomp : g ≫ T.d 0 1 ≫ (cupZMap U' V' N).f 1 = 0 := by
      dsimp only [g]; rw [← (cupZMap U' V' N).comm 0 1, Category.assoc, IsIso.inv_hom_id_assoc, C.iCycles_d]
    have hw1 : ((cupZMap U' V' N).f 1).hom ((T.d 0 1).hom z) = 0 := by
      dsimp only [z]; rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← AddCommGrpCat.hom_comp, hcomp]; rfl
    let z₀ := invTot0.hom z
    have hd_eq : (T.d 0 1).hom z =
        ((cechBi U' V' N).ιTotal (.up ℕ) 1 0 1 rfl).hom ((((cechBi U' V' N).d 0 1).f 0).hom z₀) +
        ((cechBi U' V' N).ιTotal (.up ℕ) 0 1 1 rfl).hom ((((cechBi U' V' N).X 0).d 0 1).hom z₀) := by
      have hz₀ : ((cechBi U' V' N).ιTotal (.up ℕ) 0 0 0 rfl).hom z₀ = z := by
        dsimp only [z₀]; rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, hinvTot0]; rfl
      rw [← hz₀, ← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, HomologicalComplex₂.total_d,
        Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
        HomologicalComplex₂.d₁_eq (cechBi U' V' N) (.up ℕ) (rfl : (ComplexShape.up ℕ).Rel 0 1) 0 1 rfl,
        HomologicalComplex₂.d₂_eq (cechBi U' V' N) (.up ℕ) 0 (rfl : (ComplexShape.up ℕ).Rel 0 1) 1 rfl]
      simp
    have hcomp_eq : ∀ {p q : ℕ} (hpq : p + q = 1) {a : Fin (p + 1) → ι} {b : Fin (q + 1) → κ}
        (c : Fin 2 → ι × κ) (ha' : (fun i ↦ (c (Fin.castLE (by omega) i)).1) = a)
        (hb' : (fun j ↦ (c (Fin.cast (by omega) (Fin.natAdd p j))).2) = b) (hle),
        (cechBi U' V' N).ιTotal (.up ℕ) p q 1 hpq ≫ (cupZMap U' V' N).f 1 ≫
          ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c) =
          cechBiComp U' V' N a b ≫ N.map (homOfLE hle).op := by
      intro p q hpq a b c ha' hb' hle; unfold cupZMap
      erw [HomologicalComplex₂.ι_totalDesc_assoc]; rw [cechXIso_hom_π]; erw [Pi.lift_comp_π]
      have h : ∀ {a₁ a₂ : Fin (p + 1) → ι} {b₁ b₂ : Fin (q + 1) → κ} {W₀ : Opens Z} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h₁ : W₀ ≤ ((∏ᶜ fun i ↦ U' (a₁ i)) ⨯ ∏ᶜ fun j ↦ V' (b₁ j))) (h₂ : W₀ ≤ ((∏ᶜ fun i ↦ U' (a₂ i)) ⨯ ∏ᶜ fun j ↦ V' (b₂ j))),
          cechBiComp U' V' N a₁ b₁ ≫ N.map (homOfLE h₁).op = cechBiComp U' V' N a₂ b₂ ≫ N.map (homOfLE h₂).op := by
        rintro a₁ _ b₁ _ _ rfl rfl _ _; rfl
      exact h ha' hb' _ _
    have hkill : ∀ {U₀ V₀ : Opens Z} {c : Fin 2 → ι × κ} (hle : (∏ᶜ fun m ↦ prodCov U' V' (c m)) ≤ (U₀ ⨯ V₀)),
        ((U₀ ⨯ V₀) ≤ ∏ᶜ fun m ↦ prodCov U' V' (c m)) → ∀ (y : N.obj (op (U₀ ⨯ V₀))),
        (N.map (homOfLE hle).op).hom y = 0 → y = 0 := fun hle hle' y hy ↦ by
      have := congrArg (N.map (homOfLE hle').op).hom hy
      simpa only [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← N.map_comp, ← op_comp, homOfLE_comp,
        show homOfLE _ = 𝟙 _ from Subsingleton.elim _ _, op_id, N.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply, map_zero] using this
    have hfold : ∀ {A : AddCommGrpCat.{u}} (φ : A ⟶ T.X 1) (c : Fin 2 → ι × κ) (x : ↑A),
        ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c).hom (((cupZMap U' V' N).f 1).hom (φ.hom x)) =
          (φ ≫ (cupZMap U' V' N).f 1 ≫ (cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c).hom x := fun _ _ _ ↦ rfl
    have hcancel : ∀ {X Y : AddCommGrpCat.{u}} (e : X ≅ Y) {x : ↑X}, e.hom.hom x = 0 → x = 0 :=
      fun e _ hx ↦ by simpa [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp] using congrArg e.inv.hom hx
    have hstep : ∀ {A : AddCommGrpCat.{u}} {k : ℕ} {W₀ W₁ W₂ : Opens Z} (f : A ⟶ N.obj (op W₁))
        (h₁ : W₂ ≤ W₁) (h₂ : W₀ ≤ W₂), ((-1 : ℤ) ^ k • (f ≫ N.map (homOfLE h₁).op)) ≫
          N.map (homOfLE h₂).op = (-1 : ℤ) ^ k • (f ≫ N.map (homOfLE (h₂.trans h₁)).op) :=
      fun f h₁ h₂ ↦ by rw [Preadditive.zsmul_comp, Category.assoc, ← N.map_comp, ← op_comp, homOfLE_comp]
    have hdiff : ∀ {p q : ℕ} {a₁ a₂ : Fin (p + 1) → ι} {b₁ b₂ : Fin (q + 1) → κ} {W₀ : Opens Z} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (h₁ : W₀ ≤ ((∏ᶜ fun i ↦ U' (a₁ i)) ⨯ ∏ᶜ fun j ↦ V' (b₁ j))) (h₂ : W₀ ≤ ((∏ᶜ fun i ↦ U' (a₂ i)) ⨯ ∏ᶜ fun j ↦ V' (b₂ j))),
        (cechBiComp U' V' N a₁ b₁ ≫ N.map (homOfLE h₁).op) + -(cechBiComp U' V' N a₂ b₂ ≫ N.map (homOfLE h₂).op) = 0 := by
      rintro _ _ a₁ _ b₁ _ _ rfl rfl _ _; exact add_neg_cancel _
    have hfst : (((cechBi U' V' N).d 0 1).f 0).hom z₀ = 0 := by
      refine hcancel (cechXIso U' _ _) (hpi_ext _ fun (a : Fin 2 → ι) ↦
        hcancel (cechXIso V' ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) _)
          (hpi_ext _ fun (b : Fin 1 → κ) ↦ ?_))
      let c : Fin 2 → ι × κ := ![(a 0, b 0), (a 1, b 0)]
      have hc := congrArg (((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c).hom) hw1
      rw [hd_eq, map_add, map_add, hfold, hfold, map_zero] at hc
      have hm01 : ((cechBi U' V' N).X 0).d 0 1 ≫ (cechBi U' V' N).ιTotal (.up ℕ) 0 1 1 rfl ≫
          (cupZMap U' V' N).f 1 ≫ ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c) = 0 := by
        unfold cupZMap; erw [HomologicalComplex₂.ι_totalDesc_assoc]; rw [cechXIso_hom_π]; erw [Pi.lift_comp_π]
        erw [← Category.assoc (((cechBi U' V' N).X 0).d 0 1), cechBiComp_d_snd, Preadditive.sum_comp]
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; erw [hstep, hstep]
        rw [pow_zero, one_zsmul, pow_one, neg_smul, one_zsmul]
        exact hdiff rfl (funext fun l ↦ by simp [Fin.eq_zero l, c]) _ _
      have ha' : (fun i : Fin 2 ↦ (c (Fin.castLE (by omega) i)).1) = a := funext fun i ↦ by fin_cases i <;> rfl
      have hb' : (fun j : Fin 1 ↦ (c (Fin.cast (by omega) (Fin.natAdd 1 j))).2) = b := funext fun j ↦ by simp [Fin.eq_zero j, c]
      have hle : (∏ᶜ fun m ↦ prodCov U' V' (c m)) ≤ ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j))) := by rw [← ha', ← hb']; exact prodCov_le_inter U' V' (show 1 + 0 = 1 by omega) c
      rw [show (((cechBi U' V' N).ιTotal (.up ℕ) 0 1 1 rfl ≫ (cupZMap U' V' N).f 1 ≫ ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c)).hom ((((cechBi U' V' N).X 0).d 0 1).hom z₀)) = 0 from by
        simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using congrArg (fun φ ↦ AddCommGrpCat.Hom.hom φ z₀) hm01,
        add_zero, hcomp_eq (show 1 + 0 = 1 by omega) c ha' hb' hle] at hc; simp only [cechBiComp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hc
      refine hkill hle (leOfHom (Pi.lift fun l ↦ homOfLE (match l with
        | 0 => le_inf (leOfHom (Limits.prod.fst ≫ Pi.π _ 0)) (leOfHom (Limits.prod.snd ≫ Pi.π _ 0))
        | 1 => le_inf (leOfHom (Limits.prod.fst ≫ Pi.π _ 1)) (leOfHom (Limits.prod.snd ≫ Pi.π _ 0))))) _ hc
    have hsnd : (((cechBi U' V' N).X 0).d 0 1).hom z₀ = 0 := by
      refine hcancel (cechXIso U' _ _) (hpi_ext _ fun (a : Fin 1 → ι) ↦
        hcancel (cechXIso V' ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) _)
          (hpi_ext _ fun (b : Fin 2 → κ) ↦ ?_))
      let c : Fin 2 → ι × κ := ![(a 0, b 0), (a 0, b 1)]
      have hc := congrArg (((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c).hom) hw1
      rw [hd_eq, map_add, map_add, hfold, hfold, map_zero] at hc
      have hm10 : ((cechBi U' V' N).d 0 1).f 0 ≫ (cechBi U' V' N).ιTotal (.up ℕ) 1 0 1 rfl ≫
          (cupZMap U' V' N).f 1 ≫ ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c) = 0 := by
        unfold cupZMap; erw [HomologicalComplex₂.ι_totalDesc_assoc]; rw [cechXIso_hom_π]; erw [Pi.lift_comp_π]
        erw [← Category.assoc (((cechBi U' V' N).d 0 1).f 0), cechBiComp_d_fst, Preadditive.sum_comp]
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; erw [hstep, hstep]
        rw [pow_zero, one_zsmul, pow_one, neg_smul, one_zsmul]
        exact hdiff (funext fun i ↦ by simp [Fin.eq_zero i, c]) rfl _ _
      have ha' : (fun i : Fin 1 ↦ (c (Fin.castLE (by omega) i)).1) = a := funext fun i ↦ by simp [Fin.eq_zero i, c]
      have hb' : (fun j : Fin 2 ↦ (c (Fin.cast (by omega) (Fin.natAdd 0 j))).2) = b := funext fun j ↦ by fin_cases j <;> rfl
      have hle : (∏ᶜ fun m ↦ prodCov U' V' (c m)) ≤ ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j))) := by rw [← ha', ← hb']; exact prodCov_le_inter U' V' (show 0 + 1 = 1 by omega) c
      rw [show (((cechBi U' V' N).ιTotal (.up ℕ) 1 0 1 rfl ≫ (cupZMap U' V' N).f 1 ≫ ((cechXIso (prodCov U' V') N 1).hom ≫ Pi.π _ c)).hom ((((cechBi U' V' N).d 0 1).f 0).hom z₀)) = 0 from by
        simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using congrArg (fun φ ↦ AddCommGrpCat.Hom.hom φ z₀) hm10,
        zero_add, hcomp_eq (show 0 + 1 = 1 by omega) c ha' hb' hle] at hc; simp only [cechBiComp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hc
      refine hkill hle (leOfHom (Pi.lift fun l ↦ homOfLE (match l with
        | 0 => le_inf (leOfHom (Limits.prod.fst ≫ Pi.π _ 0)) (leOfHom (Limits.prod.snd ≫ Pi.π _ 0))
        | 1 => le_inf (leOfHom (Limits.prod.fst ≫ Pi.π _ 0)) (leOfHom (Limits.prod.snd ≫ Pi.π _ 1))))) _ hc
    change (T.d 0 1).hom z = 0; rw [hd_eq, hfst, hsnd, map_zero, map_zero, add_zero]
  have hcyc : IsIso (HomologicalComplex.cyclesMap (cupZMap U' V' N) 0) := by
    refine ⟨T.liftCycles g 1 (by simp) hg, ?_, ?_⟩
    · apply (cancel_mono (T.iCycles 0)).1
      rw [Category.assoc, Category.id_comp, T.liftCycles_i]; dsimp only [g]; rw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · apply (cancel_mono (C.iCycles 0)).1; rw [Category.assoc, Category.id_comp, HomologicalComplex.cyclesMap_i, T.liftCycles_i_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ hcyc inferInstance)
end Lib.HilbertModularForms.Geometry.Crystalline
end
