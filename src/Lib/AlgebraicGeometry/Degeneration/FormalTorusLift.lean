module

public import Lib.AlgebraicGeometry.Degeneration.FormalTorusLiftOpen
public import Lib.AlgebraicGeometry.Degeneration.FormalTorusLiftSchemeBridge
import Mathlib.Tactic.Lemma

/-!
# Unique Formal Lifting of a Special-Fiber Split Torus

For a universe-`0` DVR `V` with uniformizer `ϖ`, a smooth group scheme `𝒜` over `Spec V`, and an
open immersion of group schemes `j : T_k ⟶ 𝒜_k` on the special fiber `k = ResidueField V`:
* `torusOpenLiftIso`: inductively lifts `j` to `T_{R_n} ≅ torusOpenLift 𝒜 ϖ hϖ j n`.
* `FormalTorusLiftData` & `formalTorusLift`: compatible open immersions `T_{R_n} ⟶ 𝒜_n` and
  coordinate-ring isomorphisms `Γ(U_n.left, ⊤) ≃ₐ[R_n] R_n[Multiplicative (Fin g →₀ ℤ)]`.
* `existsUnique_formalTorusLift`: uniqueness of the compatible lift tower.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section BaseChangeIsos

variable {V : Type} [CommRing V]

/-- Base change isomorphism `T_{R_{n+1}} ×_{Spec R_{n+1}} Spec R_n ≅ T_{R_n}`. -/
noncomputable def splitTorusTruncStepIso (ϖ : V) (n g : ℕ) :
    (Over.pullback (specTruncFactor ϖ n)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (TruncRing ϖ (n + 1)) (Fin g)) ≅
      TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g) :=
  letI : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
  splitTorusBaseChangeIso (TruncRing ϖ (n + 1)) (TruncRing ϖ n) g

variable [IsDomain V] [IsDiscreteValuationRing V]

/-- Base change isomorphism `T_{R_0} ×_{Spec R_0} Spec k ≅ T_k`. -/
noncomputable def splitTorusTruncZeroIso (ϖ : V) (hϖ : Irreducible ϖ) (g : ℕ) :
    (Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (TruncRing ϖ 0) (Fin g)) ≅
      TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g) :=
  letI : Algebra (TruncRing ϖ 0) (IsLocalRing.ResidueField V) :=
    (truncToResidue ϖ hϖ 0).toAlgebra
  splitTorusBaseChangeIso (TruncRing ϖ 0) (IsLocalRing.ResidueField V) g

lemma truncToResidue_zero_ker_sq_eq_bot (ϖ : V) (hϖ : Irreducible ϖ) :
    (RingHom.ker (truncToResidue ϖ hϖ 0)) ^ 2 = ⊥ := by
  have h1 : RingHom.ker (truncToResidue ϖ hϖ 0) = ⊥ := by
    simpa [pow_one] using truncToResidue_ker_pow_eq_bot ϖ hϖ 0
  simp [h1]

/-- Bundled square-zero lift isomorphism together with its base-change compatibility proof. -/
noncomputable def sqZeroLiftIso {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (hπ : Function.Surjective (algebraMap R S)) (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] [Flat G.hom] (g : ℕ)
    (eS : TauCeti.SplitTorus.groupScheme S (Fin g) ≅
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (Grp.mk G)) :
    { e : TauCeti.SplitTorus.groupScheme R (Fin g) ≅ Grp.mk G //
      (splitTorusBaseChangeIso R S g).inv ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map e.hom = eS.hom } :=
  let h := existsUnique_affineGrpHom_lift_of_sqZero hπ hker g eS
  letI : IsIso (Classical.choose h.exists) :=
    isIso_of_sqZero_affineGrpHom_lift hπ hker g eS _ (Classical.choose_spec h.exists)
  ⟨asIso (Classical.choose h.exists), Classical.choose_spec h.exists⟩

private lemma grpMap_comp_over_eq {X Y : Scheme} (f : X ⟶ Y) {A B : Grp (Over Y)}
    {C D : Over X} {E : Over Y} (u : C ⟶ ((Over.pullback f).mapGrp.obj A).X)
    (a : A ⟶ B) (b : B.X ⟶ E) (v : (Over.pullback f).obj E ⟶ D)
    {w : ((Over.pullback f).mapGrp.obj B).X ⟶ D}
    (hw : (Over.pullback f).map b ≫ v = w) :
    u ≫ (Over.pullback f).map (a.hom.hom ≫ b) ≫ v =
      (u ≫ ((Over.pullback f).mapGrp.map a).hom.hom) ≫ w := by
  let u' : C ⟶ (Over.pullback f).obj A.X := u
  have hw' : (Over.pullback f).map b ≫ v = (w : (Over.pullback f).obj B.X ⟶ D) := hw
  change u' ≫ (Over.pullback f).map (a.hom.hom ≫ b) ≫ v =
    (u' ≫ (Over.pullback f).map a.hom.hom) ≫ (w : (Over.pullback f).obj B.X ⟶ D)
  rw [← hw', Functor.map_comp, Category.assoc, Category.assoc]

end BaseChangeIsos

section FormalTorusLift

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] [Smooth 𝒜.hom]
variable (ϖ : V) (hϖ : Irreducible ϖ) {g : ℕ}
variable (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
variable [IsOpenImmersion j.left] [IsMonHom j]

/-- Canonical `TruncRing ϖ n`-algebra structure on `Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤)`. -/
noncomputable instance instAlgebraTruncRingTorusOpenLiftGamma (n : ℕ) :
    Algebra (TruncRing ϖ n) Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) :=
  overGrpAlgebra (torusOpenLift 𝒜 ϖ hϖ j n)

/-- Transition morphism `U_n ⟶ U_{n+1}` on underlying schemes induced by `torusOpenLiftStepIso`. -/
noncomputable def torusOpenLiftStepMap (n : ℕ) :
    (torusOpenLift 𝒜 ϖ hϖ j n).left ⟶ (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left :=
  (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).inv.hom.hom.left ≫
    Limits.pullback.fst (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).hom (specTruncFactor ϖ n)

omit [Smooth 𝒜.hom] in
lemma torusOpenLiftStepMap_comp_incl (n : ℕ) :
    torusOpenLiftStepMap 𝒜 ϖ hϖ j n ≫ (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)).left =
      (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left ≫ (truncFiberStepIso 𝒜 ϖ n).inv.left ≫
        Limits.pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncFactor ϖ n) := by
  let s : (torusOpenLift 𝒜 ϖ hϖ j n).left ⟶
      Limits.pullback (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).hom (specTruncFactor ϖ n) :=
    (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).inv.hom.hom.left
  let sInv : Limits.pullback (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).hom (specTruncFactor ϖ n) ⟶
      (torusOpenLift 𝒜 ϖ hϖ j n).left := (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom.hom.hom.left
  have h : sInv ≫ (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left =
      ((Over.pullback (specTruncFactor ϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left ≫
        (truncFiberStepIso 𝒜 ϖ n).hom.left :=
    congrArg Over.Hom.left (torusOpenLiftStepIso_hom_comp_incl 𝒜 ϖ hϖ j n)
  have hstep : s ≫ sInv = 𝟙 _ := congrArg (fun f ↦ f.hom.hom.left) (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).inv_hom_id
  have hfib : (truncFiberStepIso 𝒜 ϖ n).hom.left ≫ (truncFiberStepIso 𝒜 ϖ n).inv.left = 𝟙 _ :=
    congrArg Over.Hom.left (truncFiberStepIso 𝒜 ϖ n).hom_inv_id
  have h1 : (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left ≫ (truncFiberStepIso 𝒜 ϖ n).inv.left =
      s ≫ ((Over.pullback (specTruncFactor ϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left := by
    rw [← Category.id_comp ((torusOpenLiftIncl 𝒜 ϖ hϖ j n).left ≫ _), ← hstep, Category.assoc,
      ← Category.assoc sInv, h, Category.assoc, hfib, Category.comp_id]
  have hfst : ((Over.pullback (specTruncFactor ϖ n)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))).left ≫
      Limits.pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncFactor ϖ n) =
      Limits.pullback.fst (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).hom (specTruncFactor ϖ n) ≫
        (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)).left := pullback.lift_fst _ _ _
  change (s ≫ Limits.pullback.fst _ _) ≫ _ = _
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, hfst]

/-- Inductively lifted group-scheme isomorphisms `T_{R_n} ≅ U_n` over `Spec R_n`. -/
noncomputable def torusOpenLiftIso :
    ∀ n : ℕ, TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g) ≅ Grp.mk (torusOpenLift 𝒜 ϖ hϖ j n)
  | 0 => letI : Algebra (TruncRing ϖ 0) (IsLocalRing.ResidueField V) := (truncToResidue ϖ hϖ 0).toAlgebra
    (sqZeroLiftIso (truncToResidue_surjective ϖ hϖ 0) (truncToResidue_zero_ker_sq_eq_bot ϖ hϖ) g
      (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0)).1
  | n + 1 => letI : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
    (sqZeroLiftIso (truncFactor_surjective ϖ n) (truncFactor_ker_sq_eq_bot ϖ n) g
      (torusOpenLiftIso n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm)).1

lemma torusOpenLiftIso_zero_compat :
    (splitTorusTruncZeroIso ϖ hϖ g).inv ≫
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.map (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom =
      (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom :=
  letI : Algebra (TruncRing ϖ 0) (IsLocalRing.ResidueField V) := (truncToResidue ϖ hϖ 0).toAlgebra
  (sqZeroLiftIso (truncToResidue_surjective ϖ hϖ 0) (truncToResidue_zero_ker_sq_eq_bot ϖ hϖ) g
    (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0)).2

lemma torusOpenLiftIso_step_compat (n : ℕ) :
    (splitTorusTruncStepIso ϖ n g).inv ≫
      (Over.pullback (specTruncFactor ϖ n)).mapGrp.map (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom ≫
      (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom = (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom := by
  let _ : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
  have h : (splitTorusTruncStepIso ϖ n g).inv ≫
      (Over.pullback (specTruncFactor ϖ n)).mapGrp.map (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom =
      (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm).hom :=
    (sqZeroLiftIso (truncFactor_surjective ϖ n) (truncFactor_ker_sq_eq_bot ϖ n) g
      (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm)).2
  rw [← Category.assoc, h]; simp

/-- Bundled tower of unique compatible split-torus lifts `T_{R_n} ⟶ 𝒜_n` together with
their compatible coordinate-ring isomorphisms `Γ(U_n.left, ⊤) ≃ₐ[R_n] R_n[Multiplicative (Fin g →₀ ℤ)]`. -/
structure FormalTorusLiftData where
  /-- Lifted open immersion of group schemes `T_{R_n} ⟶ 𝒜_n` over `Spec R_n`. -/
  liftHom (n : ℕ) :
    (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X ⟶ truncFiber 𝒜 ϖ n
  /-- Each `liftHom n` is an open immersion of schemes. -/
  isOpenImmersion_liftHom (n : ℕ) : IsOpenImmersion (liftHom n).left
  /-- Each `liftHom n` is a homomorphism of group schemes. -/
  isMonHom_liftHom (n : ℕ) : IsMonHom (liftHom n)
  /-- At level `0`, `liftHom 0` agrees with `j` under `R_0 ≃+* ResidueField V`. -/
  liftHom_zero :
    (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (liftHom 0) ≫
      (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom = j
  /-- Transition compatibility relating `liftHom (n + 1)` and `liftHom n`. -/
  liftHom_compat (n : ℕ) :
    (splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫
      (Over.pullback (specTruncFactor ϖ n)).map (liftHom (n + 1)) ≫
      (truncFiberStepIso 𝒜 ϖ n).hom = liftHom n
  /-- Coordinate-ring `R_n`-algebra isomorphism on the open subgroup lift `U_n`. -/
  coordRingEquiv (n : ℕ) :
    Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) ≃ₐ[TruncRing ϖ n]
      MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))
  /-- Compatibility of `coordRingEquiv` with the transition map `R_{n+1} →+* R_n`. -/
  coordRingEquiv_compat (n : ℕ) (b : Γ((torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left, ⊤)) :
    coordRingEquiv n ((torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop b) =
      MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n)
        (coordRingEquiv (n + 1) b)

/-- The canonical formal torus lift tower constructed by square-zero rigidity. -/
noncomputable def formalTorusLift : FormalTorusLiftData 𝒜 ϖ hϖ j where
  liftHom n := (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n
  isOpenImmersion_liftHom n := by
    rw [Over.comp_left]
    have : IsIso (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map
        ((Grp.forget _).map (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom)))
    infer_instance
  isMonHom_liftHom n := by
    have : IsMonHom (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom :=
      (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.isMonHom_hom
    infer_instance
  liftHom_zero := by
    let w : ((Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.obj
        (Grp.mk (torusOpenLift 𝒜 ϖ hϖ j 0))).X ⟶ _ :=
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) ≫
        (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom
    have h1 := grpMap_comp_over_eq (specTruncToResidue ϖ hϖ 0)
      (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom
      (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom (w := w) rfl
    have h2 : (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
        ((Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.map
          (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom).hom.hom =
        (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom.hom.hom :=
      congrArg (fun f ↦ f.hom.hom) (torusOpenLiftIso_zero_compat 𝒜 ϖ hϖ j)
    exact h1.trans (by rw [h2]; exact torusOpenLiftResidueIso_hom_comp 𝒜 ϖ hϖ j 0)
  liftHom_compat n := by
    have h1 := grpMap_comp_over_eq (specTruncFactor ϖ n) (splitTorusTruncStepIso ϖ n g).inv.hom.hom
      (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))
      (truncFiberStepIso 𝒜 ϖ n).hom (torusOpenLiftStepIso_hom_comp_incl 𝒜 ϖ hϖ j n).symm
    have h2 := congrArg (fun f ↦ f.hom.hom) (torusOpenLiftIso_step_compat 𝒜 ϖ hϖ j n)
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc] at h2
    exact h1.trans (by rw [← Category.assoc, h2])
  coordRingEquiv n := overGrpAlgEquivOfIso (torusOpenLiftIso 𝒜 ϖ hϖ j n)
  coordRingEquiv_compat n b :=
    letI : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
    overGrpAlgEquivOfIso_compat (R := TruncRing ϖ (n + 1)) (S := TruncRing ϖ n)
      (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)) (torusOpenLiftIso 𝒜 ϖ hϖ j n)
      (torusOpenLiftStepIso 𝒜 ϖ hϖ j n) (torusOpenLiftIso_step_compat 𝒜 ϖ hϖ j n) b

private noncomputable def liftGrpThroughOpen {R : Type} [CommRing R]
    {T U A : Over (Spec (CommRingCat.of R))} [GrpObj T] [GrpObj U] [GrpObj A]
    (i : U ⟶ A) [IsOpenImmersion i.left] [IsMonHom i]
    (f : T ⟶ A) [IsMonHom f] (hrange : Set.range f.left ⊆ Set.range i.left) :
    Grp.mk T ⟶ Grp.mk U := by
  let fLift : T ⟶ U := Over.homMk (IsOpenImmersion.lift i.left f.left hrange) (by
    rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w f])
  have hfac : fLift ≫ i = f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have : Mono i := (Over.forget _).mono_of_mono_map (show Mono i.left from inferInstance)
  have hfLift_mon : IsMonHom fLift :=
    { one_hom := by
        rw [← cancel_mono i, Category.assoc, hfac, IsMonHom.one_hom f, IsMonHom.one_hom i]
      mul_hom := by
        rw [← cancel_mono i, Category.assoc, hfac, IsMonHom.mul_hom f, ← hfac,
          ← tensorHom_comp_tensorHom, Category.assoc, ← IsMonHom.mul_hom i, Category.assoc] }
  exact Grp.homMk fLift

private lemma liftGrpThroughOpen_comp {R : Type} [CommRing R]
    {T U A : Over (Spec (CommRingCat.of R))} [GrpObj T] [GrpObj U] [GrpObj A]
    (i : U ⟶ A) [IsOpenImmersion i.left] [IsMonHom i]
    (f : T ⟶ A) [IsMonHom f] (hrange : Set.range f.left ⊆ Set.range i.left) :
    (liftGrpThroughOpen i f hrange).hom.hom ≫ i = f :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Any compatible family of group-scheme morphisms `T_{R_n} ⟶ 𝒜_n` reducing to `j` on the
special fiber coincides with `(formalTorusLift 𝒜 ϖ hϖ j).liftHom`. -/
theorem formalTorusLift_liftHom_eq_of_compat
    (f : ∀ n : ℕ, (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X ⟶ truncFiber 𝒜 ϖ n)
    (hf_mon : ∀ n, IsMonHom (f n))
    (hf_zero : (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (f 0) ≫
      (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom = j)
    (hf_compat : ∀ n, (splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫
      (Over.pullback (specTruncFactor ϖ n)).map (f (n + 1)) ≫
      (truncFiberStepIso 𝒜 ϖ n).hom = f n) :
    f = (formalTorusLift 𝒜 ϖ hϖ j).liftHom := by
  funext n; induction n with
  | zero =>
    have _ := hf_mon 0
    have hrange : Set.range (f 0).left ⊆ Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j 0).left := by
      rintro _ ⟨x, rfl⟩
      let q₀ := Limits.pullback.fst (TauCeti.SplitTorus.groupScheme (TruncRing ϖ 0) (Fin g)).X.hom
        (specTruncToResidue ϖ hϖ 0)
      obtain ⟨y, rfl⟩ := (IsUniversalHomeomorphism.isHomeomorph q₀).surjective x
      have hfst : ((Over.pullback (specTruncToResidue ϖ hϖ 0)).map (f 0)).left ≫
          Limits.pullback.fst (truncFiber 𝒜 ϖ 0).hom (specTruncToResidue ϖ hϖ 0) =
          q₀ ≫ (f 0).left := pullback.lift_fst _ _ _
      rw [← Scheme.Hom.comp_apply, ← hfst, Scheme.Hom.comp_apply, mem_torusOpenSet_iff]
      let t := (splitTorusTruncZeroIso ϖ hϖ g).hom.hom.hom.left y
      have hy : (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom.left t = y :=
        congrArg (fun φ ↦ φ.hom.hom.left y) (splitTorusTruncZeroIso ϖ hϖ g).hom_inv_id
      have hz := congrArg (fun m ↦ m.left t) hf_zero
      rw [Over.comp_left, Scheme.Hom.comp_apply, hy] at hz
      change (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom.left
          (((Over.pullback (specTruncToResidue ϖ hϖ 0)).map (f 0)).left y) = j.left t at hz
      rw [hz]; exact Set.mem_range_self t
    set fLift := liftGrpThroughOpen (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) (f 0) hrange
    have hfLift_fac : fLift.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j 0 = f 0 :=
      liftGrpThroughOpen_comp _ _ hrange
    have hcompat0 : (splitTorusTruncZeroIso ϖ hϖ g).inv ≫
        (Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.map fLift =
        (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom := by
      apply Grp.hom_ext
      have : IsOpenImmersion ((Over.pullback (specTruncToResidue ϖ hϖ 0)).map
          (torusOpenLiftIncl 𝒜 ϖ hϖ j 0)).left := isOpenImmersion_overPullback_map _ _
      have : Mono ((Over.pullback (specTruncToResidue ϖ hϖ 0)).map
          (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom) :=
        (Over.forget _).mono_of_mono_map (by rw [Functor.map_comp]; infer_instance)
      let w : ((Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.obj
          (Grp.mk (torusOpenLift 𝒜 ϖ hϖ j 0))).X ⟶ _ :=
        (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) ≫
          (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom
      have : Mono w := ‹_›
      refine (cancel_mono w).mp ?_
      have h1 := grpMap_comp_over_eq (specTruncToResidue ϖ hϖ 0)
        (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom fLift (torusOpenLiftIncl 𝒜 ϖ hϖ j 0)
        (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom (w := w) rfl
      have hR : (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom.hom.hom ≫ w = j :=
        torusOpenLiftResidueIso_hom_comp 𝒜 ϖ hϖ j 0
      rw [hR, Grp.comp_hom_hom, ← h1, hfLift_fac, hf_zero]
    let _ : Algebra (TruncRing ϖ 0) (IsLocalRing.ResidueField V) := (truncToResidue ϖ hϖ 0).toAlgebra
    have hfLift_eq : fLift = (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom :=
      (existsUnique_affineGrpHom_lift_of_sqZero (truncToResidue_surjective ϖ hϖ 0)
        (truncToResidue_zero_ker_sq_eq_bot ϖ hϖ) g (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0)).unique
        hcompat0 (torusOpenLiftIso_zero_compat 𝒜 ϖ hϖ j)
    rw [← hfLift_fac, hfLift_eq]; rfl
  | succ n ih =>
    have _ := hf_mon (n + 1)
    have hrange : Set.range (f (n + 1)).left ⊆ Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)).left := by
      rintro _ ⟨x, rfl⟩
      let qn := Limits.pullback.fst (TauCeti.SplitTorus.groupScheme (TruncRing ϖ (n + 1)) (Fin g)).X.hom
        (specTruncFactor ϖ n)
      obtain ⟨y, rfl⟩ := (IsUniversalHomeomorphism.isHomeomorph qn).surjective x
      let t := (splitTorusTruncStepIso ϖ n g).hom.hom.hom.left y
      have hy : (splitTorusTruncStepIso ϖ n g).inv.hom.hom.left t = y :=
        congrArg (fun φ ↦ φ.hom.hom.left y) (splitTorusTruncStepIso ϖ n g).hom_inv_id
      have hfn_mem : (f n).left t ∈ Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left := by
        rw [ih]; exact Set.mem_range_self ((torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom.left t)
      rw [← torusOpenLiftStepIso_range 𝒜 ϖ hϖ j n] at hfn_mem
      have hmap_mem := (mem_range_comp_iso_iff _ ((Over.forget _).mapIso
        (truncFiberStepIso 𝒜 ϖ n)) ((f n).left t)).mp hfn_mem
      rw [range_overPullback_map_of_isOpenImmersion] at hmap_mem
      have hz := congrArg (fun m ↦ m.left t) (hf_compat n)
      rw [Over.comp_left, Scheme.Hom.comp_apply, hy] at hz
      change (truncFiberStepIso 𝒜 ϖ n).hom.left
          (((Over.pullback (specTruncFactor ϖ n)).map (f (n + 1))).left y) = (f n).left t at hz
      have hinv : (truncFiberStepIso 𝒜 ϖ n).inv.left ((f n).left t) =
          ((Over.pullback (specTruncFactor ϖ n)).map (f (n + 1))).left y := by
        rw [← hz, ← Scheme.Hom.comp_apply,
          show (truncFiberStepIso 𝒜 ϖ n).hom.left ≫ (truncFiberStepIso 𝒜 ϖ n).inv.left = 𝟙 _ from
            congrArg Over.Hom.left (truncFiberStepIso 𝒜 ϖ n).hom_inv_id]; rfl
      have hfst : ((Over.pullback (specTruncFactor ϖ n)).map (f (n + 1))).left ≫
          Limits.pullback.fst (truncFiber 𝒜 ϖ (n + 1)).hom (specTruncFactor ϖ n) =
          qn ≫ (f (n + 1)).left := pullback.lift_fst _ _ _
      rw [Functor.mapIso_inv, Over.forget_map, hinv, ← Scheme.Hom.comp_apply, hfst,
        Scheme.Hom.comp_apply] at hmap_mem; exact hmap_mem
    set fLift := liftGrpThroughOpen (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) (f (n + 1)) hrange
    have hfLift_fac : fLift.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1) = f (n + 1) :=
      liftGrpThroughOpen_comp _ _ hrange
    have hcompatS : (splitTorusTruncStepIso ϖ n g).inv ≫
        (Over.pullback (specTruncFactor ϖ n)).mapGrp.map fLift =
        (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm).hom := by
      rw [← cancel_mono (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply Grp.hom_ext
      have : Mono (torusOpenLiftIncl 𝒜 ϖ hϖ j n) :=
        (Over.forget _).mono_of_mono_map (show Mono (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left from inferInstance)
      refine (cancel_mono (torusOpenLiftIncl 𝒜 ϖ hϖ j n)).mp ?_
      have h1 := grpMap_comp_over_eq (specTruncFactor ϖ n) (splitTorusTruncStepIso ϖ n g).inv.hom.hom
        fLift (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) (truncFiberStepIso 𝒜 ϖ n).hom
        (torusOpenLiftStepIso_hom_comp_incl 𝒜 ϖ hϖ j n).symm
      rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc,
        Category.assoc _ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom.hom.hom,
        ← h1, hfLift_fac, hf_compat n, ih]; rfl
    let _ : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
    have hstep0 : (splitTorusTruncStepIso ϖ n g).inv ≫
        (Over.pullback (specTruncFactor ϖ n)).mapGrp.map (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom =
        (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm).hom := by
      rw [← cancel_mono (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        torusOpenLiftIso_step_compat]
    have hfLift_eq : fLift = (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom :=
      (existsUnique_affineGrpHom_lift_of_sqZero (truncFactor_surjective ϖ n)
        (truncFactor_ker_sq_eq_bot ϖ n) g
        (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm)).unique
        hcompatS hstep0
    rw [← hfLift_fac, hfLift_eq]; rfl

/-- Main theorem: there is a unique compatible family of group-scheme morphisms
`T_{R_n} ⟶ 𝒜_n` over `Spec (V ⧸ (ϖ^{n+1}))` reducing to `j : T_k ⟶ 𝒜_k` on the special fiber. -/
theorem existsUnique_formalTorusLift :
    ∃! f : ∀ n : ℕ, (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X ⟶ truncFiber 𝒜 ϖ n,
      (∀ n, IsMonHom (f n)) ∧
      ((splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
        (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (f 0) ≫ (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom = j) ∧
      (∀ n, (splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫
        (Over.pullback (specTruncFactor ϖ n)).map (f (n + 1)) ≫ (truncFiberStepIso 𝒜 ϖ n).hom = f n) :=
  ⟨(formalTorusLift 𝒜 ϖ hϖ j).liftHom, ⟨(formalTorusLift 𝒜 ϖ hϖ j).isMonHom_liftHom,
      (formalTorusLift 𝒜 ϖ hϖ j).liftHom_zero, (formalTorusLift 𝒜 ϖ hϖ j).liftHom_compat⟩,
    fun f ⟨h1, h2, h3⟩ ↦ formalTorusLift_liftHom_eq_of_compat 𝒜 ϖ hϖ j f h1 h2 h3⟩

end FormalTorusLift

end Lib.AlgebraicGeometry.Degeneration
