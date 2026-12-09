module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.IdealTorsionEtaleAux
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
import Mathlib.Tactic.Lemma

/-!
# Zero-Section Cotangent Additivity Auxiliary Lemmas

Auxiliary lemmas for `EtaleCover/EtaleHodgeIsoMult.lean`:
- `mulByNatAbelian`: `[m]_A : A ⟶ A` as an `AbelianScheme` morphism.
- `exteriorPower_map_globalSectionsSmul`: `(⋀^g)(smul r) = smul (r ^ g)` globally.
- `sectionCotangentPull`, `sectionCotangentPull_id`, `sectionCotangentPull_comp`,
  `sectionCotangentPull_factor_spec`, `zeroCotangentPull_mul_over`:
  additivity `e_A^* (f₁ * f₂)^* = e_A^* f₁^* + e_A^* f₂^*` on `e_A^* Ω¹_{A/R}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section MultByNatAux

/-- Endomorphism `[m]_A : A ⟶ A` of a commutative abelian scheme over `S`. -/
def mulByNatAbelian {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (m : ℕ) :
    A ⟶ A :=
  AbelianScheme.homMk (mulByNatOver A m)
    (IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom)
    (IsMonHom.mul_hom (mulByNatHom A m).hom.hom.hom)

@[simp]
lemma toOverHom_mulByNatAbelian {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (m : ℕ) :
    AbelianScheme.toOverHom (mulByNatAbelian A m) = mulByNatOver A m :=
  AbelianScheme.toOverHom_homMk _ _ _

/-- `g`-th exterior power scales `M.globalSectionsSmul r` by `r ^ g`. -/
lemma exteriorPower_map_globalSectionsSmul {X : Scheme.{u}} (M : X.Modules) (g : ℕ)
    (r : Γ(X, ⊤)) :
    (SheafOfModules.exteriorPower X.sheaf g).map (M.globalSectionsSmul r) =
      Scheme.Modules.globalSectionsSmul ((SheafOfModules.exteriorPower X.sheaf g).obj M) (r ^ g) := by
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext
  intro U m
  have hmk := SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) g
    (M.globalSectionsSmul r) U m
  change (ConcreteCategory.hom (((SheafOfModules.exteriorPower X.sheaf g).map
      (M.globalSectionsSmul r)).val.app U)) (SheafOfModules.exteriorPowerMk M U m) = _
  rw [hmk]
  have hsmul (i : Fin g) : (ConcreteCategory.hom ((M.globalSectionsSmul r).val.app U)) (m i) =
      X.presheaf.map U.unop.leTop.op r • m i := by
    change (M.globalSectionsSmul r).app U.unop (m i) = _
    rw [Scheme.Modules.globalSectionsSmul_app]
    exact M.smul_apply _ _
  simp_rw [hsmul]
  let EM : X.Modules := (SheafOfModules.exteriorPower X.sheaf g).obj M
  have hrhs : (ConcreteCategory.hom ((Scheme.Modules.globalSectionsSmul EM (r ^ g)).val.app U))
      (SheafOfModules.exteriorPowerMk M U m) =
      X.presheaf.map U.unop.leTop.op (r ^ g) •
        SheafOfModules.exteriorPowerMk (R := X.sheaf) M U m := by
    change (EM.globalSectionsSmul (r ^ g)).app U.unop _ = _
    rw [Scheme.Modules.globalSectionsSmul_app]
    exact EM.smul_apply _ _
  rw [hrhs]
  have h1 : SheafOfModules.exteriorPowerMk (R := X.sheaf) M U
      (fun i ↦ X.presheaf.map U.unop.leTop.op r • m i) =
      (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U)
        (fun i ↦ X.presheaf.map U.unop.leTop.op r • m i) :=
    (SheafOfModules.exteriorPowerAlternatingMap_apply (R := X.sheaf) M g U _).symm
  have h2 : (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U) m =
      SheafOfModules.exteriorPowerMk (R := X.sheaf) M U m :=
    SheafOfModules.exteriorPowerAlternatingMap_apply (R := X.sheaf) M g U m
  have h3 : (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U)
        (fun i ↦ X.presheaf.map U.unop.leTop.op r • m i) =
      (X.presheaf.map U.unop.leTop.op r ^ g) •
        (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U) m := by
    calc (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U)
          (fun i ↦ X.presheaf.map U.unop.leTop.op r • m i)
        = (∏ i : Fin g, X.presheaf.map U.unop.leTop.op r) •
            (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U) m :=
          (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U).toMultilinearMap.map_smul_univ
            (fun _ ↦ X.presheaf.map U.unop.leTop.op r) m
      _ = (X.presheaf.map U.unop.leTop.op r ^ g) •
            (SheafOfModules.exteriorPowerAlternatingMap (R := X.sheaf) M g U) m := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : X.presheaf.map U.unop.leTop.op (r ^ g) = (X.presheaf.map U.unop.leTop.op r) ^ g :=
    map_pow _ r g
  exact h1.trans (h3.trans (by rw [h2, ← hpow]))

/-- Pullback of `cotangentMap R g` along sections `sX : Spec R ⟶ X`, `sY : Spec R ⟶ Y`. -/
def sectionCotangentPull (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (g : X ⟶ Y) [g.IsOver (Spec (.of R))]
    (sX : Spec (.of R) ⟶ X) (sY : Spec (.of R) ⟶ Y) (hs : sX ≫ g = sY) :
    (Scheme.Modules.pullback sY).obj (Y.relativeDifferentials R) ⟶
      (Scheme.Modules.pullback sX).obj (X.relativeDifferentials R) :=
  (Scheme.Modules.pullbackCongr hs.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp sX g).inv.app _ ≫
    (Scheme.Modules.pullback sX).map (cotangentMap R g)

lemma sectionCotangentPull_congr (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] {g₁ g₂ : X ⟶ Y}
    [g₁.IsOver (Spec (.of R))] [g₂.IsOver (Spec (.of R))] (hg : g₁ = g₂)
    (sX : Spec (.of R) ⟶ X) (sY : Spec (.of R) ⟶ Y)
    (hs₁ : sX ≫ g₁ = sY) (hs₂ : sX ≫ g₂ = sY) :
    sectionCotangentPull R g₁ sX sY hs₁ = sectionCotangentPull R g₂ sX sY hs₂ := by
  subst hg; rfl

lemma sectionCotangentPull_id (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (sX : Spec (.of R) ⟶ X) :
    sectionCotangentPull R (𝟙 X) sX sX (Category.comp_id sX) = 𝟙 _ := by
  dsimp only [sectionCotangentPull]
  rw [cotangentMap_id, ← Scheme.Modules.pullbackComp_id_hom sX _, Iso.inv_hom_id_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

lemma sectionCotangentPull_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) [g₁.IsOver (Spec (.of R))] [g₂.IsOver (Spec (.of R))]
    (sX : Spec (.of R) ⟶ X) (sY : Spec (.of R) ⟶ Y) (sZ : Spec (.of R) ⟶ Z)
    (h₁ : sX ≫ g₁ = sY) (h₂ : sY ≫ g₂ = sZ) :
    sectionCotangentPull R (g₁ ≫ g₂) sX sZ (by rw [← Category.assoc, h₁, h₂]) =
      sectionCotangentPull R g₂ sY sZ h₂ ≫ sectionCotangentPull R g₁ sX sY h₁ := by
  dsimp only [sectionCotangentPull]
  rw [cotangentMap_comp R g₁ g₂, Functor.map_comp, Functor.map_comp, Category.assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  have hs12 : sX ≫ (g₁ ≫ g₂) = sZ := by rw [← Category.assoc, h₁, h₂]
  have hcongr : (Scheme.Modules.pullbackCongr hs12.symm).hom.app (Z.relativeDifferentials R) ≫
      eqToHom (by simp [hs12]) ≫
      (Scheme.Modules.pullbackComp (sX ≫ g₁) g₂).inv.app (Z.relativeDifferentials R) =
      (Scheme.Modules.pullbackCongr h₂.symm).hom.app (Z.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackComp sY g₂).inv.app (Z.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr h₁.symm).hom.app
          ((Scheme.Modules.pullback g₂).obj (Z.relativeDifferentials R)) := by
    subst h₁; simp [Scheme.Modules.pullbackCongr]
  simp only [Category.assoc]
  slice_lhs 1 3 => rw [hcongr]
  simp only [Category.assoc]
  have hn1 := (Scheme.Modules.pullbackCongr h₁.symm).hom.naturality (cotangentMap R g₂)
  have hn2 := (Scheme.Modules.pullbackComp sX g₁).inv.naturality (cotangentMap R g₂)
  dsimp only [Functor.comp_map] at hn1 hn2
  slice_rhs 3 4 => rw [hn1]
  simp only [Category.assoc]
  slice_rhs 4 5 => rw [hn2]
  simp only [Category.assoc]

lemma sectionCotangentPull_factor_spec (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (g : X ⟶ Y) [g.IsOver (Spec (.of R))]
    (sX : Spec (.of R) ⟶ X) (sY : Spec (.of R) ⟶ Y) (hs : sX ≫ g = sY)
    (hsY : sY ≫ (Y ↘ Spec (.of R)) = 𝟙 _)
    (hfac : g = (X ↘ Spec (.of R)) ≫ sY) :
    sectionCotangentPull R g sX sY hs = 0 := by
  subst hfac
  have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by simp [specOverSpec_over]
  have : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) := ⟨by rw [hid, Category.comp_id]⟩
  have : sY.IsOver (Spec (.of R)) := ⟨by rw [hsY, hid]⟩
  have hz0 : cotangentMap R sY = 0 :=
    (isZero_relativeDifferentials_spec R).eq_of_tgt (cotangentMap R sY) 0
  have hcot : cotangentMap R ((X ↘ Spec (.of R)) ≫ sY) = 0 := by
    rw [cotangentMap_comp R (X ↘ Spec (.of R)) sY, hz0, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  dsimp only [sectionCotangentPull]
  rw [hcot, Functor.map_zero, Limits.comp_zero, Limits.comp_zero]

lemma zeroSection_comp_one_over {S : Scheme.{u}} (A B : AbelianScheme S) :
    A.zeroSection ≫ (1 : A.toOver ⟶ B.toOver).left = B.zeroSection := by
  have : η[A.toOver] ≫ (1 : A.toOver ⟶ B.toOver) = η[B.toOver] := by
    rw [Hom.one_def, ← Category.assoc]
    have : η[A.toOver] ≫ toUnit A.toOver = 𝟙 _ := Subsingleton.elim _ _
    rw [this, Category.id_comp]
  exact congrArg Over.Hom.left this

lemma zeroCotangentPull_one_over (R : Type u) [CommRing R] (A B : AbelianScheme (Spec (.of R))) :
    haveI : (1 : A.toOver ⟶ B.toOver).left.IsOver (Spec (.of R)) :=
      ⟨Over.w (1 : A.toOver ⟶ B.toOver)⟩
    sectionCotangentPull R (1 : A.toOver ⟶ B.toOver).left A.zeroSection B.zeroSection
      (zeroSection_comp_one_over A B) = 0 :=
  sectionCotangentPull_factor_spec R (1 : A.toOver ⟶ B.toOver).left A.zeroSection B.zeroSection
    (zeroSection_comp_one_over A B) (AbelianScheme.zeroSection_comp_toOver_hom B) rfl

lemma zeroSection_prod_comp_fst {S : Scheme.{u}} (B : AbelianScheme S) :
    (B.prod B).zeroSection ≫ pullback.fst B.toOver.hom B.toOver.hom = B.zeroSection :=
  congrArg Over.Hom.left (IsMonHom.one_hom (CartesianMonoidalCategory.fst B.toOver B.toOver))

lemma zeroSection_prod_comp_snd {S : Scheme.{u}} (B : AbelianScheme S) :
    (B.prod B).zeroSection ≫ pullback.snd B.toOver.hom B.toOver.hom = B.zeroSection :=
  congrArg Over.Hom.left (IsMonHom.one_hom (CartesianMonoidalCategory.snd B.toOver B.toOver))

lemma zeroSection_comp_mul {S : Scheme.{u}} (B : AbelianScheme S) :
    (B.prod B).zeroSection ≫ (μ[B.toOver]).left = B.zeroSection := by
  have h1 : η[B.toOver ⊗ B.toOver] =
      CartesianMonoidalCategory.lift η[B.toOver] η[B.toOver] := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (IsMonHom.one_hom (CartesianMonoidalCategory.fst B.toOver B.toOver)).trans (by simp)
    · exact (IsMonHom.one_hom (CartesianMonoidalCategory.snd B.toOver B.toOver)).trans (by simp)
  have h2 : η[B.toOver ⊗ B.toOver] ≫ μ[B.toOver] = η[B.toOver] := by
    rw [h1, ← Hom.mul_def]
    change (1 : 𝟙_ (Over S) ⟶ B.toOver) * 1 = 1
    exact mul_one 1
  exact congrArg Over.Hom.left h2

private lemma over_zeroSection_lift {S : Scheme.{u}} {A B : AbelianScheme S}
    (g₁ g₂ : A.toOver ⟶ B.toOver)
    (hg₁ : A.zeroSection ≫ g₁.left = B.zeroSection)
    (hg₂ : A.zeroSection ≫ g₂.left = B.zeroSection) :
    A.zeroSection ≫ (CartesianMonoidalCategory.lift g₁ g₂).left = (B.prod B).zeroSection := by
  have h1 : η[A.toOver] ≫ g₁ = η[B.toOver] := by ext; exact hg₁
  have h2 : η[A.toOver] ≫ g₂ = η[B.toOver] := by ext; exact hg₂
  have hLift : η[A.toOver] ≫ CartesianMonoidalCategory.lift g₁ g₂ = η[B.toOver ⊗ B.toOver] := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, h1]
      exact (IsMonHom.one_hom (CartesianMonoidalCategory.fst B.toOver B.toOver)).symm
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, h2]
      exact (IsMonHom.one_hom (CartesianMonoidalCategory.snd B.toOver B.toOver)).symm
  exact congrArg Over.Hom.left hLift

lemma zeroSection_comp_mul_over {S : Scheme.{u}} {A B : AbelianScheme S}
    (f₁ f₂ : A.toOver ⟶ B.toOver)
    (hf₁ : A.zeroSection ≫ f₁.left = B.zeroSection)
    (hf₂ : A.zeroSection ≫ f₂.left = B.zeroSection) :
    A.zeroSection ≫ (f₁ * f₂).left = B.zeroSection := by
  rw [Hom.mul_def]
  calc A.zeroSection ≫ (CartesianMonoidalCategory.lift f₁ f₂ ≫ μ[B.toOver]).left
      = (A.zeroSection ≫ (CartesianMonoidalCategory.lift f₁ f₂).left) ≫
          (μ[B.toOver]).left := by rw [Over.comp_left, ← Category.assoc]
    _ = (B.prod B).zeroSection ≫ (μ[B.toOver]).left := by
          rw [over_zeroSection_lift f₁ f₂ hf₁ hf₂]
    _ = B.zeroSection := zeroSection_comp_mul B

lemma zeroCotangentPull_mul_over (R : Type u) [CommRing R] {A B : AbelianScheme (Spec (.of R))}
    (f₁ f₂ : A.toOver ⟶ B.toOver)
    (hf₁ : A.zeroSection ≫ f₁.left = B.zeroSection)
    (hf₂ : A.zeroSection ≫ f₂.left = B.zeroSection) :
    haveI : f₁.left.IsOver (Spec (.of R)) := ⟨Over.w f₁⟩
    haveI : f₂.left.IsOver (Spec (.of R)) := ⟨Over.w f₂⟩
    haveI : (f₁ * f₂).left.IsOver (Spec (.of R)) := ⟨Over.w (f₁ * f₂)⟩
    sectionCotangentPull R (f₁ * f₂).left A.zeroSection B.zeroSection
        (zeroSection_comp_mul_over f₁ f₂ hf₁ hf₂) =
      sectionCotangentPull R f₁.left A.zeroSection B.zeroSection hf₁ +
        sectionCotangentPull R f₂.left A.zeroSection B.zeroSection hf₂ := by
  have hmul := zeroSection_comp_mul_over f₁ f₂ hf₁ hf₂
  let P := (B.prod B).toScheme
  let : P.Over (Spec (.of R)) := ⟨(B.prod B).toOver.hom⟩
  let p₁ : P ⟶ B.toScheme := pullback.fst B.toOver.hom B.toOver.hom
  let p₂ : P ⟶ B.toScheme := pullback.snd B.toOver.hom B.toOver.hom
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : (μ[B.toOver]).left.IsOver (Spec (.of R)) := ⟨Over.w μ[B.toOver]⟩
  have hp₁ := zeroSection_prod_comp_fst B
  have hp₂ := zeroSection_prod_comp_snd B
  have hμ := zeroSection_comp_mul B
  let ι₁ := sectionCotangentPull R p₁ (B.prod B).zeroSection B.zeroSection hp₁
  let ι₂ := sectionCotangentPull R p₂ (B.prod B).zeroSection B.zeroSection hp₂
  let m := sectionCotangentPull R (μ[B.toOver]).left (B.prod B).zeroSection B.zeroSection hμ
  let j₁ : B.toOver ⟶ (B.prod B).toOver :=
    CartesianMonoidalCategory.lift (𝟙 B.toOver) (1 : B.toOver ⟶ B.toOver)
  let j₂ : B.toOver ⟶ (B.prod B).toOver :=
    CartesianMonoidalCategory.lift (1 : B.toOver ⟶ B.toOver) (𝟙 B.toOver)
  have : j₁.left.IsOver (Spec (.of R)) := ⟨Over.w j₁⟩
  have : j₂.left.IsOver (Spec (.of R)) := ⟨Over.w j₂⟩
  have hone : B.zeroSection ≫ (1 : B.toOver ⟶ B.toOver).left = B.zeroSection := by
    have : η[B.toOver] ≫ (1 : B.toOver ⟶ B.toOver) = η[B.toOver] := by
      rw [Hom.one_def, ← Category.assoc]
      have : η[B.toOver] ≫ toUnit B.toOver = 𝟙 _ := Subsingleton.elim _ _
      rw [this, Category.id_comp]
    exact congrArg Over.Hom.left this
  have hj₁ := over_zeroSection_lift (𝟙 B.toOver) 1 (Category.comp_id _) hone
  have hj₂ := over_zeroSection_lift 1 (𝟙 B.toOver) hone (Category.comp_id _)
  let π₁ := sectionCotangentPull R j₁.left B.zeroSection (B.prod B).zeroSection hj₁
  let π₂ := sectionCotangentPull R j₂.left B.zeroSection (B.prod B).zeroSection hj₂
  have hj₁p₁ : j₁.left ≫ p₁ = 𝟙 B.toScheme :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (𝟙 B.toOver) 1)
  have hj₂p₂ : j₂.left ≫ p₂ = 𝟙 B.toScheme :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd 1 (𝟙 B.toOver))
  have hj₁p₂ : j₁.left ≫ p₂ = (B.toScheme ↘ Spec (.of R)) ≫ B.zeroSection :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (𝟙 B.toOver) 1)
  have hj₂p₁ : j₂.left ≫ p₁ = (B.toScheme ↘ Spec (.of R)) ≫ B.zeroSection :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst 1 (𝟙 B.toOver))
  have hj₁μ : j₁.left ≫ (μ[B.toOver]).left = 𝟙 B.toScheme := by
    have : j₁ ≫ μ[B.toOver] = 𝟙 B.toOver := by
      rw [← Hom.mul_def]; exact mul_one (𝟙 B.toOver)
    exact congrArg Over.Hom.left this
  have hj₂μ : j₂.left ≫ (μ[B.toOver]).left = 𝟙 B.toScheme := by
    have : j₂ ≫ μ[B.toOver] = 𝟙 B.toOver := by
      rw [← Hom.mul_def]; exact one_mul (𝟙 B.toOver)
    exact congrArg Over.Hom.left this
  have h11 : ι₁ ≫ π₁ = 𝟙 _ := by
    rw [← sectionCotangentPull_comp R j₁.left p₁ _ _ _ hj₁ hp₁,
      sectionCotangentPull_congr R hj₁p₁ _ _ _ (Category.comp_id _), sectionCotangentPull_id]
  have h22 : ι₂ ≫ π₂ = 𝟙 _ := by
    rw [← sectionCotangentPull_comp R j₂.left p₂ _ _ _ hj₂ hp₂,
      sectionCotangentPull_congr R hj₂p₂ _ _ _ (Category.comp_id _), sectionCotangentPull_id]
  have h12 : ι₁ ≫ π₂ = 0 := by
    rw [← sectionCotangentPull_comp R j₂.left p₁ _ _ _ hj₂ hp₁]
    exact sectionCotangentPull_factor_spec R (j₂.left ≫ p₁) B.zeroSection B.zeroSection
      _ (AbelianScheme.zeroSection_comp_toOver_hom B) hj₂p₁
  have h21 : ι₂ ≫ π₁ = 0 := by
    rw [← sectionCotangentPull_comp R j₁.left p₂ _ _ _ hj₁ hp₂]
    exact sectionCotangentPull_factor_spec R (j₁.left ≫ p₂) B.zeroSection B.zeroSection
      _ (AbelianScheme.zeroSection_comp_toOver_hom B) hj₁p₂
  have hm1 : m ≫ π₁ = 𝟙 _ := by
    rw [← sectionCotangentPull_comp R j₁.left (μ[B.toOver]).left _ _ _ hj₁ hμ,
      sectionCotangentPull_congr R hj₁μ _ _ _ (Category.comp_id _), sectionCotangentPull_id]
  have hm2 : m ≫ π₂ = 𝟙 _ := by
    rw [← sectionCotangentPull_comp R j₂.left (μ[B.toOver]).left _ _ _ hj₂ hμ,
      sectionCotangentPull_congr R hj₂μ _ _ _ (Category.comp_id _), sectionCotangentPull_id]
  have hid : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 _ := by
    have := isIso_biprodDesc_cotangentMap_prod R B
    let Φ := biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)
    rw [← cancel_epi ((Scheme.Modules.pullback (B.prod B).zeroSection).map Φ)]
    have hL : (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₁) ≫
          (π₁ ≫ ι₁ + π₂ ≫ ι₂) =
        (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₁) := by
      let u₁ := (Scheme.Modules.pullbackCongr hp₁.symm).hom.app (B.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackComp (B.prod B).zeroSection p₁).inv.app (B.toScheme.relativeDifferentials R)
      have hu₁ : u₁ ≫ (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₁) = ι₁ := rfl
      rw [← cancel_epi u₁, ← Category.assoc, hu₁, Preadditive.comp_add,
        ← Category.assoc, h11, Category.id_comp, ← Category.assoc, h12, Limits.zero_comp, add_zero]
    have hR : (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₂) ≫
          (π₁ ≫ ι₁ + π₂ ≫ ι₂) =
        (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₂) := by
      let u₂ := (Scheme.Modules.pullbackCongr hp₂.symm).hom.app (B.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackComp (B.prod B).zeroSection p₂).inv.app (B.toScheme.relativeDifferentials R)
      have hu₂ : u₂ ≫ (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₂) = ι₂ := rfl
      rw [← cancel_epi u₂, ← Category.assoc, hu₂, Preadditive.comp_add,
        ← Category.assoc, h21, Limits.zero_comp, zero_add, ← Category.assoc, h22, Category.id_comp]
    have htot : (Scheme.Modules.pullback (B.prod B).zeroSection).map Φ =
        (Scheme.Modules.pullback (B.prod B).zeroSection).map biprod.fst ≫
          (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₁) +
        (Scheme.Modules.pullback (B.prod B).zeroSection).map biprod.snd ≫
          (Scheme.Modules.pullback (B.prod B).zeroSection).map (cotangentMap R p₂) := by
      calc (Scheme.Modules.pullback (B.prod B).zeroSection).map Φ
          = (Scheme.Modules.pullback (B.prod B).zeroSection).map (𝟙 _ ≫ Φ) := by rw [Category.id_comp]
        _ = (Scheme.Modules.pullback (B.prod B).zeroSection).map
              ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ Φ) := by rw [biprod.total]
        _ = (Scheme.Modules.pullback (B.prod B).zeroSection).map
              (biprod.fst ≫ cotangentMap R p₁) +
            (Scheme.Modules.pullback (B.prod B).zeroSection).map
              (biprod.snd ≫ cotangentMap R p₂) := by
              rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.inl_desc,
                biprod.inr_desc, Functor.map_add]
        _ = _ := by rw [Functor.map_comp, Functor.map_comp]
    rw [htot, Preadditive.add_comp, Category.assoc, hL, Category.assoc, hR, Category.comp_id]
  have hm : m = ι₁ + ι₂ := by
    calc m = m ≫ 𝟙 _ := (Category.comp_id m).symm
      _ = m ≫ (π₁ ≫ ι₁ + π₂ ≫ ι₂) := by rw [hid]
      _ = (m ≫ π₁) ≫ ι₁ + (m ≫ π₂) ≫ ι₂ := by simp only [Preadditive.comp_add, Category.assoc]
      _ = ι₁ + ι₂ := by rw [hm1, hm2, Category.id_comp, Category.id_comp]
  let s := CartesianMonoidalCategory.lift f₁ f₂
  have : s.left.IsOver (Spec (.of R)) := ⟨Over.w s⟩
  have hs := over_zeroSection_lift f₁ f₂ hf₁ hf₂
  have hs₁ : s.left ≫ p₁ = f₁.left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst f₁ f₂)
  have hs₂ : s.left ≫ p₂ = f₂.left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd f₁ f₂)
  calc sectionCotangentPull R (f₁ * f₂).left A.zeroSection B.zeroSection hmul
      = sectionCotangentPull R (s.left ≫ (μ[B.toOver]).left) A.zeroSection B.zeroSection _ :=
        sectionCotangentPull_congr R rfl _ _ _ _
    _ = m ≫ sectionCotangentPull R s.left A.zeroSection (B.prod B).zeroSection hs :=
        sectionCotangentPull_comp R s.left (μ[B.toOver]).left _ _ _ hs hμ
    _ = (ι₁ + ι₂) ≫ sectionCotangentPull R s.left A.zeroSection (B.prod B).zeroSection hs := by
        rw [hm]
    _ = ι₁ ≫ sectionCotangentPull R s.left _ _ hs + ι₂ ≫ sectionCotangentPull R s.left _ _ hs :=
        Preadditive.add_comp _ _ _ _ _ _
    _ = sectionCotangentPull R (s.left ≫ p₁) A.zeroSection B.zeroSection _ +
          sectionCotangentPull R (s.left ≫ p₂) A.zeroSection B.zeroSection _ := by
        rw [← sectionCotangentPull_comp R s.left p₁ _ _ _ hs hp₁,
          ← sectionCotangentPull_comp R s.left p₂ _ _ _ hs hp₂]
    _ = sectionCotangentPull R f₁.left A.zeroSection B.zeroSection hf₁ +
          sectionCotangentPull R f₂.left A.zeroSection B.zeroSection hf₂ := by
        rw [sectionCotangentPull_congr R hs₁ _ _ _ hf₁,
          sectionCotangentPull_congr R hs₂ _ _ _ hf₂]

end MultByNatAux

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
