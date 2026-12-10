module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoMultAux
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Lib.HilbertModularForms.Geometry.Crystalline.CechDeRham

/-!
# `[m]_A` Scaling on the Hodge Line Bundle

Proves `hodgeLineEtaleIso_mulByNat`: for an étale multiplication-by-`m` endomorphism
`[m]_A : A ⟶ A` on an abelian scheme over `Spec R`, `hodgeLineEtaleIso R g [m]_A` acts on
`hodgeLine R A g` as `globalSectionsSmul ((m : Γ(Spec R, ⊤)) ^ g)` in arbitrary characteristic.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section MultByNat

lemma zeroCotangentPull_mulByNat_aux (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    [IsCommMonObj A.toOver] (m : ℕ)
    (hOver : (mulByNatOver A m).left.IsOver (Spec (.of R)) := ⟨Over.w (mulByNatOver A m)⟩)
    (hz : A.zeroSection ≫ (mulByNatOver A m).left = A.zeroSection :=
      congrArg Over.Hom.left (IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom)) :
    letI := hOver
    sectionCotangentPull R (mulByNatOver A m).left A.zeroSection A.zeroSection hz =
      (m : ℕ) • 𝟙 _ := by
  revert hOver hz
  induction m with
  | zero =>
    intro hOver hz
    have h0 : mulByNatOver A 0 = (1 : A.toOver ⟶ A.toOver) := by
      rw [mulByNatHom_eq_zpow]; simp
    have h0' : (mulByNatOver A 0).left = (1 : A.toOver ⟶ A.toOver).left :=
      congrArg Over.Hom.left h0
    rw [sectionCotangentPull_congr R h0' _ _ hz (zeroSection_comp_one_over A A),
      zeroCotangentPull_one_over R A A, zero_smul]
  | succ m ih =>
    intro hOver hz
    have hmul_over : mulByNatOver A (m + 1) = (mulByNatHom A m).hom.hom.hom * 𝟙 A.toOver := by
      rw [mulByNatHom_eq_zpow, Nat.cast_add, Nat.cast_one, zpow_add, zpow_one]
      exact congrArg (· * 𝟙 A.toOver) (mulByNatHom_eq_zpow A m).symm
    have hmul' : (mulByNatOver A (m + 1)).left =
        ((mulByNatHom A m).hom.hom.hom * 𝟙 A.toOver).left :=
      congrArg Over.Hom.left hmul_over
    have hz_m : A.zeroSection ≫ (mulByNatOver A m).left = A.zeroSection :=
      congrArg Over.Hom.left (IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom)
    have hz_id : A.zeroSection ≫ (𝟙 A.toOver : A.toOver ⟶ A.toOver).left = A.zeroSection :=
      Category.comp_id _
    have hz_prod : A.zeroSection ≫ ((mulByNatHom A m).hom.hom.hom * 𝟙 A.toOver).left =
        A.zeroSection := by
      rw [← hmul']; exact hz
    rw [sectionCotangentPull_congr R hmul' _ _ hz hz_prod,
      zeroCotangentPull_mul_over R (mulByNatHom A m).hom.hom.hom (𝟙 A.toOver) hz_m hz_id]
    change sectionCotangentPull R (mulByNatOver A m).left A.zeroSection A.zeroSection hz_m +
      sectionCotangentPull R (𝟙 A.toOver : A.toOver ⟶ A.toOver).left A.zeroSection A.zeroSection
        hz_id = (m + 1) • 𝟙 _
    have hsid := sectionCotangentPull_congr R (Over.id_left A.toOver)
      A.zeroSection A.zeroSection hz_id (Category.comp_id A.zeroSection)
    rw [ih ⟨Over.w (mulByNatOver A m)⟩ hz_m, hsid, sectionCotangentPull_id, succ_nsmul]

lemma zeroCotangentPull_mulByNat (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    [IsCommMonObj A.toOver] (m : ℕ)
    (hOver : (mulByNatOver A m).left.IsOver (Spec (.of R)) := ⟨Over.w (mulByNatOver A m)⟩)
    (hz : A.zeroSection ≫ (mulByNatOver A m).left = A.zeroSection :=
      congrArg Over.Hom.left (IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom)) :
    letI := hOver
    sectionCotangentPull R (mulByNatOver A m).left A.zeroSection A.zeroSection hz =
      (m : ℕ) • 𝟙 _ :=
  zeroCotangentPull_mulByNat_aux R A m hOver hz

lemma nsmul_id_eq_globalSectionsSmul {X : Scheme.{u}} (M : X.Modules) (m : ℕ) :
    m • (𝟙 M) = M.globalSectionsSmul (m : Γ(X, ⊤)) := by
  induction m with
  | zero => simp [Scheme.Modules.globalSectionsSmul_zero]
  | succ m ih =>
    rw [succ_nsmul, ih, Nat.cast_add, Nat.cast_one,
      Scheme.Modules.globalSectionsSmul_add, Scheme.Modules.globalSectionsSmul_one]

/-- Fixed-rank endomorphism on `e_A^* Ω¹_{A/R}` induced by an étale endomorphism `φ : A ⟶ A`. -/
def zeroPullFixedRank (R : Type u) [CommRing R] {A : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (φ : A ⟶ A) [Etale (AbelianScheme.toOverHom φ).left] :
    (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
        (abelianFixedRankRelDiff R A g) ⟶
      (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
        (abelianFixedRankRelDiff R A g) :=
  let f := (AbelianScheme.toOverHom φ).left
  have hz : A.zeroSection ≫ f = A.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
  eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj
      (abelianFixedRankRelDiff R A g)) hz.symm) ≫
    (FiniteLocallyFreeSheaf.FixedRank.pullbackComp A.zeroSection f).inv.app
      (abelianFixedRankRelDiff R A g) ≫
    (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).map
      (fixedRankCotangentIso R g φ).hom

lemma hodgeLineEtaleIso_conj_det (R : Type u) [CommRing R] {A : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (φ : A ⟶ A) [Etale (AbelianScheme.toOverHom φ).left] :
    (hodgeLineEtaleIso R g φ).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
        (abelianFixedRankRelDiff R A g) =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
          (abelianFixedRankRelDiff R A g) ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          (zeroPullFixedRank R g φ) := by
  let f := (AbelianScheme.toOverHom φ).left
  have hz : A.zeroSection ≫ f = A.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
  let E := abelianFixedRankRelDiff R A g
  have hsub : ∀ {P : (Spec (.of R)).Modules → Prop}
      {X Y : ObjectProperty.FullSubcategory P} (h : X = Y),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    intro P X Y h; subst h; rfl
  have hEtaleInv : (hodgeLineEtaleIso R g φ).hom =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (abelianTopDiff R A g)) hz.symm) ≫
        (InvertibleSheaf.pullbackComp A.zeroSection f).inv.app (abelianTopDiff R A g) ≫
        (InvertibleSheaf.pullback A.zeroSection).map (abelianTopDiffEtaleIso R g φ).hom := by
    apply ObjectProperty.hom_ext
    rw [hodgeLineEtaleIso_hom_hom]
    dsimp only [f]
    simp only [ObjectProperty.FullSubcategory.comp_hom, hsub,
      InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
      Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, Functor.map_comp,
      eqToHom_map, eqToHom_trans_assoc, Category.assoc]
    rfl
  have htop : (abelianTopDiffEtaleIso R g φ).hom =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E ≫
        (FiniteLocallyFreeSheaf.determinant A.toScheme g).map
          (fixedRankCotangentIso R g φ).hom :=
    rfl
  have hnat := (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.naturality
    (fixedRankCotangentIso R g φ).hom
  dsimp only [Functor.comp_map] at hnat
  have hcomp := FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp A.zeroSection f E
  dsimp only [AbelianScheme.toScheme] at hcomp
  have hcomp' : (InvertibleSheaf.pullbackComp A.zeroSection f).inv.app
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E) ≫
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E) =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso (A.zeroSection ≫ f) g).hom.app E ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          ((FiniteLocallyFreeSheaf.FixedRank.pullbackComp A.zeroSection f).inv.app E) := by
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp A.zeroSection f).hom.app
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E)),
      Iso.hom_inv_id_app_assoc, hcomp, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hcongr : ∀ {u₁ u₂ : Spec (.of R) ⟶ A.toScheme} (w : u₁ = u₂),
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj
          ((FiniteLocallyFreeSheaf.determinant A.toScheme g).obj E)) w) ≫
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso u₂ g).hom.app E =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso u₁ g).hom.app E ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          (eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E) w)) := by
    intro u₁ u₂ w; subst w; simp
  have hcongr' := hcongr hz.symm
  have hmap_htop : (InvertibleSheaf.pullback A.zeroSection).map (abelianTopDiffEtaleIso R g φ).hom =
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E) ≫
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).map
          (fixedRankCotangentIso R g φ).hom) := by
    rw [htop]
    exact Functor.map_comp (InvertibleSheaf.pullback A.zeroSection)
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E)
      ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).map (fixedRankCotangentIso R g φ).hom)
  rw [hEtaleInv, hmap_htop]
  change (eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj
      ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E)) hz.symm) ≫
      (InvertibleSheaf.pullbackComp A.zeroSection f).inv.app
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E) ≫
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E) ≫
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).map
          (fixedRankCotangentIso R g φ).hom)) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app E = _
  have hcomp'' : (InvertibleSheaf.pullbackComp A.zeroSection f).inv.app
        ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E) ≫
      (InvertibleSheaf.pullback A.zeroSection).map
        ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E) ≫
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E) ≫
      (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
        ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).map
          (fixedRankCotangentIso R g φ).hom) =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso (A.zeroSection ≫ f) g).hom.app E ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          ((FiniteLocallyFreeSheaf.FixedRank.pullbackComp A.zeroSection f).inv.app E) ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).map
            (fixedRankCotangentIso R g φ).hom) := by
    calc _ = ((InvertibleSheaf.pullbackComp A.zeroSection f).inv.app
          ((FiniteLocallyFreeSheaf.determinant A.toOver.left g).obj E) ≫
        (InvertibleSheaf.pullback A.zeroSection).map
          ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f g).hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
          ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E)) ≫
        (FiniteLocallyFreeSheaf.determinant (Spec (.of R)) g).map
          ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).map
            (fixedRankCotangentIso R g φ).hom) := by
          simp only [Category.assoc]
      _ = _ := by rw [hcomp', Category.assoc]
  rw [Category.assoc, Category.assoc, Category.assoc, hnat, hcomp'',
    ← Category.assoc _ ((FiniteLocallyFreeSheaf.pullbackDeterminantIso (A.zeroSection ≫ f) g).hom.app E),
    ← Category.assoc, hcongr']
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  have hzpf : eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E) hz.symm) ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullbackComp A.zeroSection f).inv.app E ≫
      (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).map
        (fixedRankCotangentIso R g φ).hom =
      zeroPullFixedRank R g φ :=
    rfl
  rw [hzpf]

/-- For an étale multiplication map `[m]_A : A ⟶ A`, `hodgeLineEtaleIso R g [m]_A` acts on
`hodgeLine R A g` by `(m ^ g : Γ(Spec R, ⊤))`. -/
theorem hodgeLineEtaleIso_mulByNat (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    [IsCommMonObj A.toOver] (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (m : ℕ)
    [Etale (AbelianScheme.toOverHom (mulByNatAbelian A m)).left] :
    (hodgeLineEtaleIso R g (mulByNatAbelian A m)).hom.hom =
      (hodgeLine R A g).obj.globalSectionsSmul (((m : Γ(Spec (.of R), ⊤)) ^ g)) := by
  let φ := mulByNatAbelian A m
  have hconj := congrArg (·.hom) (hodgeLineEtaleIso_conj_det R g φ)
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.determinant_map_hom] at hconj
  let ψ := ((FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
    (abelianFixedRankRelDiff R A g)).hom
  have : IsIso ψ := inferInstance
  have hsub : ∀ {P : A.toScheme.Modules → Prop}
      {X Y : ObjectProperty.FullSubcategory P} (h : X = Y),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    intro P X Y h; subst h; rfl
  have hsub' : ∀ {P : (Spec (.of R)).Modules → Prop}
      {X Y : ObjectProperty.FullSubcategory P} (h : X = Y),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    intro P X Y h; subst h; rfl
  have hsub2 : ∀ {P : (Spec (.of R)).Modules → Prop}
      {Q : ObjectProperty.FullSubcategory P → Prop}
      {X Y : ObjectProperty.FullSubcategory Q} (h : X = Y),
      (eqToHom h).hom.hom =
        eqToHom (congrArg (fun Z ↦ Z.obj.obj) h) := by
    intro P Q X Y h; subst h; rfl
  have hglob_conj : ∀ {A₁ A₂ : (Spec (.of R)).Modules} (h : A₁ = A₂) (r : Γ(Spec (.of R), ⊤)),
      eqToHom h.symm ≫ A₁.globalSectionsSmul r ≫ eqToHom h = A₂.globalSectionsSmul r := by
    intro A₁ A₂ h r; subst h; simp
  have hfr : ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
        (abelianFixedRankRelDiff R A g)).obj.obj =
      (Scheme.Modules.pullback A.zeroSection).obj
        (Scheme.relativeDifferentials R A.toOver.left) :=
    (fixedRankPullback_obj_obj A.zeroSection g (abelianFixedRankRelDiff R A g)).trans
      (congrArg (Scheme.Modules.pullback A.zeroSection).obj (abelianFixedRankRelDiff_obj_obj R A g))
  have hpull : (zeroPullFixedRank R g φ).hom.hom =
      ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
        (abelianFixedRankRelDiff R A g)).obj.obj.globalSectionsSmul (m : Γ(Spec (.of R), ⊤)) := by
    have hsec := zeroCotangentPull_mulByNat R A m
    rw [nsmul_id_eq_globalSectionsSmul] at hsec
    let hz_φ : A.zeroSection ≫ (AbelianScheme.toOverHom φ).left = A.zeroSection :=
      congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
    have hzero_eq : (zeroPullFixedRank R g φ).hom.hom =
        eqToHom hfr ≫
          sectionCotangentPull R (AbelianScheme.toOverHom φ).left A.zeroSection A.zeroSection hz_φ ≫
          eqToHom hfr.symm := by
      have hnat_inv := (Scheme.Modules.pullbackComp A.zeroSection
        (AbelianScheme.toOverHom φ).left).inv.naturality
        (eqToHom (abelianFixedRankRelDiff_obj_obj R A g))
      dsimp only [Functor.comp_map] at hnat_inv
      simp only [eqToHom_map] at hnat_inv
      dsimp only [zeroPullFixedRank, sectionCotangentPull, fixedRankCotangentIso,
        ObjectProperty.isoMk, ObjectProperty.homMk]
      simp only [ObjectProperty.FullSubcategory.comp_hom, hsub', hsub2,
        FiniteLocallyFreeSheaf.FixedRank.pullbackComp_inv_app_hom,
        FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
        FiniteLocallyFreeSheaf.FixedRank.pullback_map_hom,
        FiniteLocallyFreeSheaf.pullback_map_hom,
        Iso.trans_hom, eqToIso.hom, asIso_hom, Functor.map_comp,
        eqToHom_map, eqToHom_trans_assoc, Category.assoc]
      have h_inner : (Scheme.Modules.pullbackComp A.zeroSection (AbelianScheme.toOverHom φ).left).inv.app
            (abelianFixedRankRelDiff R A g).obj.obj ≫
          eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback A.zeroSection).obj
              ((Scheme.Modules.pullback (AbelianScheme.toOverHom φ).left).obj h))
            (abelianFixedRankRelDiff_obj_obj R A g)) ≫
          (Scheme.Modules.pullback A.zeroSection).map
            (cotangentMap R (AbelianScheme.toOverHom φ).left) =
          eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback (A.zeroSection ≫
              (AbelianScheme.toOverHom φ).left)).obj h)
            (abelianFixedRankRelDiff_obj_obj R A g)) ≫
          (Scheme.Modules.pullbackComp A.zeroSection (AbelianScheme.toOverHom φ).left).inv.app
            (Scheme.relativeDifferentials R A.toScheme) ≫
          (Scheme.Modules.pullback A.zeroSection).map
            (cotangentMap R (AbelianScheme.toOverHom φ).left) := by
        rw [← Category.assoc, ← hnat_inv, Category.assoc]
      slice_lhs 2 4 => rw [h_inner]
      simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app,
        eqToHom_trans_assoc, eqToHom_trans, Category.assoc]
    have hcongr_m : sectionCotangentPull R (AbelianScheme.toOverHom φ).left
          A.zeroSection A.zeroSection hz_φ =
        sectionCotangentPull R (mulByNatOver A m).left A.zeroSection A.zeroSection
          (congrArg Over.Hom.left (IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom)) :=
      sectionCotangentPull_congr R (congrArg Over.Hom.left (toOverHom_mulByNatAbelian A m))
        A.zeroSection A.zeroSection hz_φ _
    rw [hzero_eq, hcongr_m, hsec]
    exact hglob_conj hfr.symm (m : Γ(Spec (.of R), ⊤))
  rw [hpull, exteriorPower_map_globalSectionsSmul] at hconj
  apply (cancel_mono ψ).mp
  change ((hodgeLineEtaleIso R g φ).hom ≫
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso A.zeroSection g).hom.app
      (abelianFixedRankRelDiff R A g)).hom =
    (hodgeLine R A g).obj.globalSectionsSmul (((m : Γ(Spec (.of R), ⊤)) ^ g)) ≫ ψ
  rw [hconj]
  have hgc := hglob_conj (FiniteLocallyFreeSheaf.determinant_obj_obj
    ((FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
      (abelianFixedRankRelDiff R A g))).symm ((m : Γ(Spec (.of R), ⊤)) ^ g)
  have hψ_nat := (Scheme.Modules.globalSectionsSmul_naturality ψ ((m : Γ(Spec (.of R), ⊤)) ^ g)).symm
  dsimp only [hodgeLine, abelianTopDiff, abelianFixedRankRelDiff, Functor.comp_obj]
  exact (congrArg (ψ ≫ ·) hgc).trans hψ_nat

end MultByNat

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
