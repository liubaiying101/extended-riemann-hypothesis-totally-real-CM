module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.EtaleDiamondLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinElem
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinTwisted
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalCocycleOne
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice

/-!
# Per-Element Global Hodge Isomorphism and Unit Coherence

Defines the per-element global Hodge isomorphism `orbitBetaIso D h : (σW h⁻¹)^* ω₀ ≅ ω₀` on all
of `W`, proves its complex generic-point evaluation `orbitBetaIso_pullback_eval`, and proves unit
coherence `orbitBetaIso_one` on all of `W` by reduction to `Spec (.of ℂ)` via
`invertibleHom_ext_of_genericComplexPt` and `moebius_hodge_one_spec`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section PullbackCoherenceHelpers

lemma globalHodgeLineBaseChangeIso_eqToHom {S S' : Scheme.{0}} {f₁ f₂ : S' ⟶ S}
    (hf : f₁ = f₂) (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    have := smooth_baseChange A g f₁; have := smooth_baseChange A g f₂
    have : Etale (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange hf)).inv).left :=
      isIso_toOverHom_of_isIso _
    eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine S A g)) hf) ≫
        (globalHodgeLineBaseChangeIso f₂ A g).hom =
      (globalHodgeLineBaseChangeIso f₁ A g).hom ≫
        (hodgeIso_of_etaleIsog S' g (eqToIso (congrArg A.baseChange hf)).inv).hom := by
  subst hf; intro _ _ _
  have : Etale (AbelianScheme.toOverHom (𝟙 (A.baseChange f₁))).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  have h1 : (hodgeIso_of_etaleIsog S' g (eqToIso (congrArg A.baseChange (rfl : f₁ = f₁))).inv).hom = 𝟙 _ := by
    change (hodgeIso_of_etaleIsog S' g (𝟙 (A.baseChange f₁))).hom = 𝟙 _; rw [hodgeIso_of_etaleIsog_id]; rfl
  rw [h1, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma pullback_globalSectionsSmulIso {S S' : Scheme.{0}} (f : S' ⟶ S) (L : InvertibleSheaf S) (u : Γ(S, ⊤)ˣ) :
    (InvertibleSheaf.pullback f).map (globalSectionsSmulIso L u).hom =
      (globalSectionsSmulIso ((InvertibleSheaf.pullback f).obj L) (Units.map f.appTop.hom.toMonoidHom u)).hom := by
  apply ObjectProperty.hom_ext; rw [InvertibleSheaf.pullback_map]
  simp only [globalSectionsSmulIso, ObjectProperty.homMk_hom, Scheme.Modules.pullback_map_globalSectionsSmul, Units.coe_map]
  have hconj : ∀ {P Q : S'.Modules} (heq : P = Q) (s : Γ(S', ⊤)),
      eqToHom heq ≫ Q.globalSectionsSmul s ≫ eqToHom heq.symm = P.globalSectionsSmul s := by
    intro _ _ heq _; subst heq; simp
  exact hconj (InvertibleSheaf.pullback_obj_obj f L) _

lemma globalSectionsSmulIso_natural {S : Scheme.{0}} {L M : InvertibleSheaf S} (φ : L ⟶ M) (u : Γ(S, ⊤)ˣ) :
    (globalSectionsSmulIso L u).hom ≫ φ = φ ≫ (globalSectionsSmulIso M u).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, globalSectionsSmulIso, ObjectProperty.homMk_hom]
  exact Scheme.Modules.globalSectionsSmul_naturality φ.hom (u : Γ(S, ⊤))

lemma globalSectionsSmulIso_mul {S : Scheme.{0}} (L : InvertibleSheaf S) (u v : Γ(S, ⊤)ˣ) :
    (globalSectionsSmulIso L u).hom ≫ (globalSectionsSmulIso L v).hom = (globalSectionsSmulIso L (u * v)).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, globalSectionsSmulIso, ObjectProperty.homMk_hom,
    Units.val_mul, ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]

lemma units_map_appTop_inv_nat {W : Scheme.{0}} (η : Spec (.of ℂ) ⟶ W) {N : ℕ}
    (hNW : IsUnit (N : Γ(W, ⊤))) (hN0 : N ≠ 0) :
    Units.map η.appTop.hom.toMonoidHom hNW.unit⁻¹ = (isUnit_natCast_specComplex hN0).unit⁻¹ := by
  apply Units.ext
  have h1 : Units.map η.appTop.hom.toMonoidHom hNW.unit = (isUnit_natCast_specComplex hN0).unit := by
    apply Units.ext; change η.appTop.hom (hNW.unit : Γ(W, ⊤)) = _
    rw [IsUnit.unit_spec, IsUnit.unit_spec, map_natCast]
  rw [map_inv, h1]

lemma etale_toOverHom_comp {S : Scheme.{0}} {A B C : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ C)
    [hf : Etale (AbelianScheme.toOverHom f).left] [hg : Etale (AbelianScheme.toOverHom g).left] :
    Etale (AbelianScheme.toOverHom (f ≫ g)).left := by
  rw [AbelianScheme.toOverHom_comp, Over.comp_left]; exact MorphismProperty.comp_mem @Etale _ _ hf hg

lemma invertiblePullback_assoc_inv {A B C D : Scheme.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (L : InvertibleSheaf D) :
    (InvertibleSheaf.pullbackComp f (g ≫ h)).inv.app L ≫
        (InvertibleSheaf.pullback f).map ((InvertibleSheaf.pullbackComp g h).inv.app L) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (Category.assoc f g h).symm) ≫
        (InvertibleSheaf.pullbackComp (f ≫ g) h).inv.app L ≫
        (InvertibleSheaf.pullbackComp f g).inv.app ((InvertibleSheaf.pullback h).obj L) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have heq : (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L)
      (Category.assoc f g h).symm)).hom =
      eqToHom (congrArg (fun k ↦ ((InvertibleSheaf.pullback k).obj L).obj)
        (Category.assoc f g h).symm) := by
    have : ∀ {X Y : InvertibleSheaf A} (p : X = Y), (eqToHom p).hom = eqToHom (congrArg (·.obj) p) := by
      rintro X _ rfl; rfl
    exact this _
  rw [heq, eqToHom_trans_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc f g h L.obj]
  have hstep : ∀ {M₁ M₂ : C.Modules} (p : M₁ = M₂) {N₁ N₂ : A.Modules}
      (q₁ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M₁) = N₁)
      (h12 : N₁ = N₂),
      (Scheme.Modules.pullbackComp f g).inv.app M₁ ≫ eqToHom q₁ ≫ eqToHom h12 =
        eqToHom (congrArg (Scheme.Modules.pullback (f ≫ g)).obj p) ≫
          (Scheme.Modules.pullbackComp f g).inv.app M₂ ≫
          eqToHom ((congrArg (fun M ↦ (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
            p.symm).trans (q₁.trans h12)) := by
    rintro M _ rfl N₁ N₂ q₁ h12; subst q₁; subst h12; simp
  rw [hstep (InvertibleSheaf.pullback_obj_obj h L).symm, eqToHom_trans_assoc]

lemma hodgeIso_of_etaleIsog_inv {S : Scheme.{0}} {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (e : A ≅ B) :
    have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
    have : Etale (AbelianScheme.toOverHom e.inv).left := isIso_toOverHom_of_isIso e.inv
    (hodgeIso_of_etaleIsog S g e.inv).hom = (hodgeIso_of_etaleIsog S g e.hom).inv := by
  intro _ _
  have : Etale (AbelianScheme.toOverHom (e.hom ≫ e.inv)).left := etale_toOverHom_comp e.hom e.inv
  have : Etale (AbelianScheme.toOverHom (𝟙 A)).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  have hc := congrArg Iso.hom
    ((hodgeIso_of_etaleIsog_comp S g e.hom e.inv).symm.trans
      ((hodgeIso_of_etaleIsog_congr S g e.hom_inv_id).trans (hodgeIso_of_etaleIsog_id S A g)))
  dsimp only [Iso.trans_hom, Iso.refl_hom] at hc
  exact ((Iso.eq_comp_inv (hodgeIso_of_etaleIsog S g e.hom)).mpr hc).trans (Category.id_comp _)

lemma hodgeIso_conj_eq {A₁ A₂ B₁ B₂ : AbelianScheme (Spec (.of ℂ))} (g : ℕ)
    [SmoothOfRelativeDimension g A₁.toOver.hom] [SmoothOfRelativeDimension g A₂.toOver.hom]
    [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (φ : A₁ ⟶ A₂) [Etale (AbelianScheme.toOverHom φ).left] :
    have : Etale (AbelianScheme.toOverHom e₁.inv).left := isIso_toOverHom_of_isIso e₁.inv
    have : Etale (AbelianScheme.toOverHom e₂.hom).left := isIso_toOverHom_of_isIso e₂.hom
    have : Etale (AbelianScheme.toOverHom (e₁.inv ≫ φ ≫ e₂.hom)).left :=
      have := etale_toOverHom_comp φ e₂.hom; etale_toOverHom_comp e₁.inv (φ ≫ e₂.hom)
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g φ).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e₂.hom).inv ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (e₁.inv ≫ φ ≫ e₂.hom)).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e₁.inv).inv := by
  intro _ _ _
  have : Etale (AbelianScheme.toOverHom (φ ≫ e₂.hom)).left := etale_toOverHom_comp φ e₂.hom
  have h1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e₁.inv (φ ≫ e₂.hom))
  have h2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g φ e₂.hom)
  dsimp only [Iso.trans_hom] at h1 h2
  rw [h1, h2, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma baseChangeComp_eqToIso_sq {S₁ S₂ : Scheme.{0}} (A : AbelianScheme S₂) (u : S₁ ⟶ S₂)
    {q₁ q₂ : Spec (.of ℂ) ⟶ S₁} (hq : q₁ = q₂) {x₁ x₂ : Spec (.of ℂ) ⟶ S₂} (hx : x₁ = x₂)
    (h1 : q₁ ≫ u = x₁) (h2 : q₂ ≫ u = x₂) :
    (eqToIso (congrArg (A.baseChange u).baseChange hq)).hom ≫
        (abelianBaseChangeCompIso A u q₂ ≪≫ eqToIso (congrArg A.baseChange h2)).hom =
      (abelianBaseChangeCompIso A u q₁ ≪≫ eqToIso (congrArg A.baseChange h1)).hom ≫
        (eqToIso (congrArg A.baseChange hx)).hom := by
  subst hq; subst hx; subst h1
  dsimp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom]
  rw [Category.id_comp, Category.comp_id, Category.comp_id]

end PullbackCoherenceHelpers

section OrbitBetaOne

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
  {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
  [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
  [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O)}
  {C : RMLevelClosure (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO}
  {X : RMConcreteFamily (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO C}
  {W : Scheme.{0}} [IsIntegral W] [IsNormalScheme W] [IsLocallyNoetherian W]
  {u₀ : W ⟶ X.U_ab.toScheme} {G : Type} [Group G] {σW : G →* Aut W}
  {K : Type} [Field K] [Algebra K ℂ] {eSpec : Spec W.functionField ≅ Spec (.of K)}

/-- Chosen descended `Spec (.of K)`-isomorphism `Q_h|_{pK} ≅ A_h|_{pK}` for `h : G`. -/
def orbitElemK (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    (D.Q h).quotient.baseChange D.pK ≅ (D.A_h h).baseChange D.pK :=
  (D.exists_orbitElementHodgeExtension h).choose

/-- Chosen global Hodge isomorphism `globalHodgeLine W (D.A_h h) g ≅ globalHodgeLine W (D.Q h).quotient g`. -/
def orbitElemHodgeIso (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    globalHodgeLine W (D.A_h h) D.g ≅ globalHodgeLine W (D.Q h).quotient D.g :=
  (D.exists_orbitElementHodgeExtension h).choose_spec.choose

/-- Per-element global Hodge isomorphism `orbitBetaIso D h : (σW h⁻¹)^* ω₀ ≅ ω₀` on all of `W`. -/
def orbitBetaIso (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    (InvertibleSheaf.pullback (σW h⁻¹).asIso.hom).obj D.ω₀ ≅ D.ω₀ :=
  globalHodgeLineBaseChangeIso (σW h⁻¹).asIso.hom D.A₀ D.g ≪≫
    orbitElemHodgeIso D h ≪≫
    hodgeIso_of_etaleIsog W D.g (D.Q h).π ≪≫
    globalSectionsSmulIso D.ω₀ (D.uUnit h)

/-- Complex evaluation of `orbitBetaIso D h` at ANY generic complex point `η' = η₂ ≫ D.pK`. -/
theorem orbitBetaIso_pullback_eval
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) :
    let η' := η₂ ≫ D.pK
    let f_h := (σW h⁻¹).asIso.hom
    let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂
    let ψ_ℂ : D.A₀.baseChange η' ⟶ D.A₀.baseChange (η' ≫ f_h) :=
      BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫
        (abelianBaseChangeCompIso D.A₀ f_h η').hom
    have := smooth_baseChange D.A₀ D.g η'
    have := smooth_baseChange D.A₀ D.g (η' ≫ f_h)
    have : Etale (AbelianScheme.toOverHom ψ_ℂ).left :=
      have := etale_baseChangeMap η' (D.Q h).π
      have := isIso_toOverHom_of_isIso e_η'.hom
      have := isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f_h η').hom
      have := etale_toOverHom_comp e_η'.hom (abelianBaseChangeCompIso D.A₀ f_h η').hom
      etale_toOverHom_comp (BoundaryFrame.baseChangeMap η' (D.Q h).π) _
    let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit⁻¹
    (InvertibleSheaf.pullbackComp η' f_h).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback η').map (orbitBetaIso D h).hom ≫
        (globalHodgeLineBaseChangeIso η' D.A₀ D.g).hom =
      (globalHodgeLineBaseChangeIso (η' ≫ f_h) D.A₀ D.g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ_ℂ).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g) u_ℂ).hom := by
  intro η' f_h e_η' ψ_ℂ _ _ _ u_ℂ
  have := smooth_baseChange (D.A_h h) D.g η'
  have := smooth_baseChange (D.Q h).quotient D.g η'
  have : Etale (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η' (D.Q h).π)).left :=
    etale_baseChangeMap η' (D.Q h).π
  have : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeCompIso D.A₀ f_h η').hom).left :=
    isIso_toOverHom_of_isIso _
  have hEt23 : Etale (AbelianScheme.toOverHom (e_η'.hom ≫ (abelianBaseChangeCompIso D.A₀ f_h η').hom)).left :=
    etale_toOverHom_comp e_η'.hom (abelianBaseChangeCompIso D.A₀ f_h η').hom
  have heval' : (InvertibleSheaf.pullback η').map (orbitElemHodgeIso D h).hom ≫
        (globalHodgeLineBaseChangeIso η' (D.Q h).quotient D.g).hom =
      (globalHodgeLineBaseChangeIso η' (D.A_h h) D.g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_η'.hom).hom :=
    ((D.exists_orbitElementHodgeExtension h).choose_spec.choose_spec.2 η₂).symm
  have hcomp1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g
    (BoundaryFrame.baseChangeMap η' (D.Q h).π) (e_η'.hom ≫ (abelianBaseChangeCompIso D.A₀ f_h η').hom))
  have hcomp2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g
    e_η'.hom (abelianBaseChangeCompIso D.A₀ f_h η').hom)
  dsimp only [Iso.trans_hom] at hcomp1 hcomp2
  have hbc := globalHodgeLineBaseChangeIso_comp f_h η' D.A₀ D.g
  calc (InvertibleSheaf.pullbackComp η' f_h).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback η').map (orbitBetaIso D h).hom ≫
        (globalHodgeLineBaseChangeIso η' D.A₀ D.g).hom
      = (InvertibleSheaf.pullbackComp η' f_h).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback η').map (globalHodgeLineBaseChangeIso f_h D.A₀ D.g).hom ≫
        (InvertibleSheaf.pullback η').map (orbitElemHodgeIso D h).hom ≫
        ((InvertibleSheaf.pullback η').map (hodgeIso_of_etaleIsog W D.g (D.Q h).π).hom ≫
          (globalHodgeLineBaseChangeIso η' D.A₀ D.g).hom) ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g) u_ℂ).hom := by
        dsimp only [orbitBetaIso, Iso.trans_hom]
        simp only [Functor.map_comp, Category.assoc]
        rw [pullback_globalSectionsSmulIso,
          units_map_appTop_inv_nat η' (D.hN_unit h) (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h)),
          globalSectionsSmulIso_natural]
    _ = ((InvertibleSheaf.pullbackComp η' f_h).inv.app D.ω₀ ≫
          (InvertibleSheaf.pullback η').map (globalHodgeLineBaseChangeIso f_h D.A₀ D.g).hom ≫
          (globalHodgeLineBaseChangeIso η' (D.A_h h) D.g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_η'.hom).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g (BoundaryFrame.baseChangeMap η' (D.Q h).π)).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g) u_ℂ).hom := by
        rw [globalHodgeLineBaseChangeIso_natural η' D.g (D.Q h).π]
        simp only [Category.assoc, reassoc_of% heval']
    _ = (globalHodgeLineBaseChangeIso (η' ≫ f_h) D.A₀ D.g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ_ℂ).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g) u_ℂ).hom := by
        rw [← hbc, hcomp1, hcomp2]; simp only [Category.assoc]

/-- Unit coherence `(orbitBetaIso D 1).hom = rhs₁` on all of `W`, proved by reduction to
`Spec (.of ℂ)` via `invertibleHom_ext_of_genericComplexPt` and `moebius_hodge_one_spec`. -/
theorem orbitBetaIso_one (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    (orbitBetaIso D 1).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) (aut_inv_one_hom σW)) ≫
        (InvertibleSheaf.pullbackId W).hom.app D.ω₀ := by
  let f₁ : W ⟶ W := (σW (1 : G)⁻¹).asIso.hom
  have hf₁ : f₁ = 𝟙 W := aut_inv_one_hom σW
  have hηf₁ : D.η_W ≫ f₁ = D.η_W := by rw [hf₁, Category.comp_id]
  refine invertibleHom_ext_of_genericComplexPt eSpec ?_
  refine (cancel_epi ((InvertibleSheaf.pullbackComp D.η_W f₁).inv.app D.ω₀)).mp ?_
  refine (cancel_mono ((globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom)).mp ?_
  simp only [Category.assoc]
  have hL_eval := orbitBetaIso_pullback_eval D 1 (specAlgMap K ℂ)
  change (InvertibleSheaf.pullbackComp D.η_W f₁).inv.app D.ω₀ ≫
      (InvertibleSheaf.pullback D.η_W).map (orbitBetaIso D 1).hom ≫
      (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom = _ at hL_eval
  rw [show (InvertibleSheaf.pullbackComp D.η_W f₁).inv.app D.ω₀ ≫
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map (orbitBetaIso D 1).hom ≫
      (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom = _ from hL_eval]
  have hR_pb : (InvertibleSheaf.pullbackComp D.η_W f₁).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback D.η_W).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hf₁) ≫
            (InvertibleSheaf.pullbackId W).hom.app D.ω₀) ≫
        (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hηf₁) ≫
        (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom := by
    have hgen : ∀ (f' : W ⟶ W) (hf' : f' = 𝟙 W) (hη' : D.η_W ≫ f' = D.η_W),
        (InvertibleSheaf.pullbackComp D.η_W f').inv.app D.ω₀ ≫
          (InvertibleSheaf.pullback D.η_W).map
            (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hf') ≫
              (InvertibleSheaf.pullbackId W).hom.app D.ω₀) =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hη') := by
      intro f' hf' hη'; subst hf'
      rw [eqToHom_refl, Category.id_comp, invertiblePullback_right_unitality]
    rw [← Category.assoc, hgen f₁ hf₁ hηf₁]
  rw [hR_pb, globalHodgeLineBaseChangeIso_eqToHom hηf₁ D.A₀ D.g]
  refine congrArg ((globalHodgeLineBaseChangeIso (D.η_W ≫ f₁) D.A₀ D.g).hom ≫ ·) ?_
  have := smooth_baseChange D.A₀ D.g D.η_W; have := smooth_baseChange D.A₀ D.g (D.η_W ≫ f₁)
  let e_id : D.A₀.baseChange (D.η_W ≫ f₁) ≅ D.A₀.baseChange D.η_W := eqToIso (congrArg D.A₀.baseChange hηf₁)
  let eA₀ : D.A₀.baseChange D.η_W ≅ (rmAbelianScheme X).baseChange (X.ηU D.τ₁) :=
    abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.η_W ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange D.hη₀)
  let eA₁ : D.A₀.baseChange (D.η_W ≫ f₁) ≅ (rmAbelianScheme X).baseChange (X.ηU (D.γ 1 • D.τ₁)) :=
    abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ f₁) ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act 1))
  let e₁_rm : (rmAbelianScheme X).baseChange (X.ηU (D.γ 1 • D.τ₁)) ≅ (rmAbelianScheme X).baseChange (X.ηU D.τ₁) :=
    eqToIso (congrArg (rmAbelianScheme X).baseChange D.hη_one)
  have he_sq : e_id.hom ≫ eA₀.hom = eA₁.hom ≫ e₁_rm.hom :=
    baseChangeComp_eqToIso_sq (rmAbelianScheme X) u₀ hηf₁ D.hη_one (D.hη_act 1) D.hη₀
  let e_η := (abelianBaseChangeCompIso (D.Q 1).quotient D.pK (specAlgMap K ℂ)).symm ≪≫
    (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso (orbitElemK D 1) ≪≫
    abelianBaseChangeCompIso (D.A_h 1) D.pK (specAlgMap K ℂ)
  let ψ₁ : D.A₀.baseChange D.η_W ⟶ D.A₀.baseChange (D.η_W ≫ f₁) :=
    BoundaryFrame.baseChangeMap D.η_W (D.Q 1).π ≫ e_η.hom ≫ (abelianBaseChangeCompIso D.A₀ f₁ D.η_W).hom
  let φ₁ : (rmAbelianScheme X).baseChange (X.ηU D.τ₁) ⟶ (rmAbelianScheme X).baseChange (X.ηU (D.γ 1 • D.τ₁)) :=
    eA₀.inv ≫ ψ₁ ≫ eA₁.hom
  have : Etale (AbelianScheme.toOverHom ψ₁).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap D.η_W (D.Q 1).π)
      (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η.hom)
        (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f₁ D.η_W).hom))
  have : Etale (AbelianScheme.toOverHom φ₁).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ₁).left›
        (isIso_toOverHom_of_isIso eA₁.hom))
  have hφ₁_exp : ∀ z : RMComplexSpace F,
      (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁ =
        (X.u (D.γ 1 • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ 1) D.τ₁ z) := by
    have hψ : φ₁ = eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q 1).π ≫ e_η.hom ≫
        (abelianBaseChangeCompIso D.A₀ f₁ D.η_W ≪≫ eA₁).hom :=
      congrArg (eA₀.inv ≫ ·) ((Category.assoc ..).trans
        (congrArg (BoundaryFrame.baseChangeMap D.η_W (D.Q 1).π ≫ ·) (Category.assoc ..)))
    intro z; rw [hψ]
    exact (D.exists_orbitElementHodgeExtension 1).choose_spec.choose_spec.1 z
  obtain ⟨α₁, β₁, hα₁, hβ₁, hideal, γ_c, hγc, hγ₁_eq⟩ := D.h_one_decomp
  have hone_rm := moebius_hodge_one_spec P he hn hr hr3 hpad i 𝔫 hT X (D.h𝔞_ne 1) hα₁ hβ₁ hideal
    hγc hγ₁_eq D.hη_one φ₁ hφ₁_exp
  have : SmoothOfRelativeDimension D.g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU D.τ₁)
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU (D.γ 1 • D.τ₁))
  have : Etale (AbelianScheme.toOverHom eA₀.inv).left := isIso_toOverHom_of_isIso eA₀.inv
  have : Etale (AbelianScheme.toOverHom eA₀.hom).left := isIso_toOverHom_of_isIso eA₀.hom
  have : Etale (AbelianScheme.toOverHom eA₁.hom).left := isIso_toOverHom_of_isIso eA₁.hom
  have : Etale (AbelianScheme.toOverHom e_id.inv).left := isIso_toOverHom_of_isIso e_id.inv
  have : Etale (AbelianScheme.toOverHom e_id.hom).left := isIso_toOverHom_of_isIso e_id.hom
  have : Etale (AbelianScheme.toOverHom e₁_rm.hom).left := isIso_toOverHom_of_isIso e₁_rm.hom
  have : Etale (AbelianScheme.toOverHom (φ₁ ≫ e₁_rm.hom)).left := etale_toOverHom_comp φ₁ e₁_rm.hom
  have : Etale (AbelianScheme.toOverHom (e_id.hom ≫ eA₀.hom)).left := etale_toOverHom_comp e_id.hom eA₀.hom
  have : Etale (AbelianScheme.toOverHom (eA₁.hom ≫ e₁_rm.hom)).left := etale_toOverHom_comp eA₁.hom e₁_rm.hom
  have hhe : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_id.inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₁.hom).inv ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e₁_rm.hom).inv ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₀.inv).inv := by
    have h1 := congrArg Iso.inv
      ((hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g e_id.hom eA₀.hom).symm.trans
        ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) D.g he_sq).trans
          (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g eA₁.hom e₁_rm.hom)))
    dsimp only [Iso.trans_inv] at h1
    have hA₀ : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₀.hom).hom =
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₀.inv).inv := hodgeIso_of_etaleIsog_inv D.g eA₀.symm
    rw [hodgeIso_of_etaleIsog_inv D.g e_id, ← hA₀, ← Category.assoc, ← Iso.comp_inv_eq]; exact h1
  let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne 1))).unit⁻¹
  have hmid : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g φ₁).hom ≫ (globalSectionsSmulIso _ u_ℂ).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e₁_rm.hom).inv := by
    have hone_iso : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g (φ₁ ≫ e₁_rm.hom)).hom ≫
        (globalSectionsSmulIso _ u_ℂ).hom = 𝟙 _ := by apply ObjectProperty.hom_ext; exact hone_rm
    have hcomp_rm := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g φ₁ e₁_rm.hom)
    dsimp only [Iso.trans_hom] at hcomp_rm
    rw [← cancel_epi (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e₁_rm.hom).hom,
      Iso.hom_inv_id, ← Category.assoc, ← hcomp_rm]; exact hone_iso
  change (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom ≫ (globalSectionsSmulIso _ u_ℂ).hom =
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_id.inv).hom
  rw [hodgeIso_conj_eq D.g eA₀ eA₁ ψ₁, hhe, Category.assoc, Category.assoc,
    ← globalSectionsSmulIso_natural, ← Category.assoc _ (globalSectionsSmulIso _ u_ℂ).hom, hmid]

end OrbitBetaOne

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
