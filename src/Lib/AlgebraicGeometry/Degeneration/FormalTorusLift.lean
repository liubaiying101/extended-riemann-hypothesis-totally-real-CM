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

/-! ### Generic base-change identities

The compatibility statements of this file compare composites of concrete scheme morphisms such as
`(splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫ (Over.pullback _).map f ≫ v`. The kernel can only
identify two such composites that are not syntactically equal by unfolding them completely, which
does not terminate in practice. So every identity between them is proved below with all objects
and maps as variables, in exactly the shape in which it is used, and the concrete statements are
obtained by instantiation. -/

/-- In any category: `u ≫ F(a ≫ i) ≫ v = (u ≫ F(a)) ≫ F(i) ≫ v`. -/
private lemma comp_map_comp_assoc {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {P Q : C} {A B E : D} (u : P ⟶ F.obj A) (a : A ⟶ B) (i : B ⟶ E) (v : F.obj E ⟶ Q) :
    u ≫ F.map (a ≫ i) ≫ v = (u ≫ F.map a) ≫ F.map i ≫ v := by
  rw [Functor.map_comp, Category.assoc, Category.assoc]

/-- In any category: `u ≫ F(a ≫ i') ≫ v = (u ≫ F(a) ≫ t) ≫ i` whenever `t ≫ i = F(i') ≫ v`. -/
private lemma comp_map_comp_eq_of_comp_eq {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {P Q W : C} {A B E : D} (u : P ⟶ F.obj A) (a : A ⟶ B) (i' : B ⟶ E) (v : F.obj E ⟶ Q)
    (t : F.obj B ⟶ W) (i : W ⟶ Q) (hi : t ≫ i = F.map i' ≫ v) :
    u ≫ F.map (a ≫ i') ≫ v = (u ≫ F.map a ≫ t) ≫ i := by
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, hi]

/-- In any category: `s ≫ m = (a ≪≫ t.symm).hom` whenever `s ≫ m ≫ t.hom = a.hom`. -/
private lemma comp_eq_trans_symm_hom {C : Type*} [Category C] {P Q' Q R : C} (s : P ⟶ Q')
    (m : Q' ⟶ Q) (t : Q ≅ R) (a : P ≅ R) (h : s ≫ m ≫ t.hom = a.hom) :
    s ≫ m = (a ≪≫ t.symm).hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_comp_inv, Category.assoc, h]

/-- Points in the image of `k = a ≫ i` lie in the image of `i`. -/
private lemma mem_range_left_of_eq_comp {S : Scheme} {P Q R : Over S} {k : P ⟶ R} {a : P ⟶ Q}
    {i : Q ⟶ R} (h : k = a ≫ i) {x : R.left} (hx : x ∈ Set.range k.left) :
    x ∈ Set.range i.left := by
  subst h
  obtain ⟨y, rfl⟩ := hx
  exact ⟨a.left y, rfl⟩

/-- Factoring a lift through an intermediate group-scheme map: if `s ≫ F(a) = r` as maps of group
schemes and `r ≫ F(i) ≫ v = k` on underlying schemes, where `F` is base change along `f`, then
`s ≫ F(a ≫ i) ≫ v = k`. -/
private lemma comp_map_comp_eq_of_mapGrp_fac {X Y : Scheme} (f : X ⟶ Y) {T : Grp (Over X)}
    {A : Grp (Over Y)} {U E : Over Y} [GrpObj U] {D : Over X}
    (s : T ⟶ (Over.pullback f).mapGrp.obj A) (a : A ⟶ Grp.mk U)
    (r : T ⟶ (Over.pullback f).mapGrp.obj (Grp.mk U))
    (hr : s ≫ (Over.pullback f).mapGrp.map a = r)
    (i : U ⟶ E) (v : (Over.pullback f).obj E ⟶ D) (k : T.X ⟶ D)
    (hk : r.hom.hom ≫ (Over.pullback f).map i ≫ v = k) :
    s.hom.hom ≫ (Over.pullback f).map (a.hom.hom ≫ i) ≫ v = k := by
  subst hr hk
  exact comp_map_comp_assoc (Over.pullback f) s.hom.hom a.hom.hom i v

/-- Converse of `comp_map_comp_eq_of_mapGrp_fac` when `F(i) ≫ v` is a monomorphism: a map of
group schemes `φ` with `s ≫ F(φ ≫ i) ≫ v = k = r ≫ F(i) ≫ v` satisfies `s ≫ F(φ) = r`. -/
private lemma mapGrp_fac_of_comp_map_comp_eq {X Y : Scheme} (f : X ⟶ Y) {T : Grp (Over X)}
    {A : Grp (Over Y)} {U E : Over Y} [GrpObj U] {D : Over X}
    (s : T ⟶ (Over.pullback f).mapGrp.obj A) (φ : A ⟶ Grp.mk U)
    (r : T ⟶ (Over.pullback f).mapGrp.obj (Grp.mk U))
    (i : U ⟶ E) (v : (Over.pullback f).obj E ⟶ D) [Mono ((Over.pullback f).map i ≫ v)]
    (k : T.X ⟶ D) (hk : r.hom.hom ≫ (Over.pullback f).map i ≫ v = k)
    (l : A.X ⟶ E) (hl : φ.hom.hom ≫ i = l)
    (h : s.hom.hom ≫ (Over.pullback f).map l ≫ v = k) :
    s ≫ (Over.pullback f).mapGrp.map φ = r := by
  subst hl hk
  apply Grp.hom_ext
  refine (cancel_mono ((Over.pullback f).map i ≫ v)).mp ?_
  exact (comp_map_comp_assoc (Over.pullback f) s.hom.hom φ.hom.hom i v).symm.trans h

/-- Step version of `comp_map_comp_eq_of_mapGrp_fac`: if `s ≫ F(a') ≫ t = a` as maps of group
schemes and `t ≫ i = F(i') ≫ v` on underlying schemes, then `s ≫ F(a' ≫ i') ≫ v = a ≫ i`. -/
private lemma comp_map_comp_eq_of_mapGrp_step_fac {X Y : Scheme} (f : X ⟶ Y) {T : Grp (Over X)}
    {A : Grp (Over Y)} {U E : Over Y} [GrpObj U] {W D : Over X} [GrpObj W]
    (s : T ⟶ (Over.pullback f).mapGrp.obj A) (a' : A ⟶ Grp.mk U)
    (t : (Over.pullback f).mapGrp.obj (Grp.mk U) ⟶ Grp.mk W) (a : T ⟶ Grp.mk W)
    (ha : s ≫ (Over.pullback f).mapGrp.map a' ≫ t = a)
    (i' : U ⟶ E) (v : (Over.pullback f).obj E ⟶ D) (i : W ⟶ D)
    (hi : t.hom.hom ≫ i = (Over.pullback f).map i' ≫ v) :
    s.hom.hom ≫ (Over.pullback f).map (a'.hom.hom ≫ i') ≫ v = a.hom.hom ≫ i := by
  subst ha
  exact comp_map_comp_eq_of_comp_eq (Over.pullback f) s.hom.hom a'.hom.hom i' v t.hom.hom i hi

/-- Converse of `comp_map_comp_eq_of_mapGrp_step_fac` when `i` is a monomorphism: a map of group
schemes `φ` with `s ≫ F(φ ≫ i') ≫ v = a ≫ i` satisfies `s ≫ F(φ) ≫ t = a`. -/
private lemma mapGrp_step_fac_of_comp_map_comp_eq {X Y : Scheme} (f : X ⟶ Y) {T : Grp (Over X)}
    {A : Grp (Over Y)} {U E : Over Y} [GrpObj U] {W D : Over X} [GrpObj W]
    (s : T ⟶ (Over.pullback f).mapGrp.obj A) (φ : A ⟶ Grp.mk U)
    (t : (Over.pullback f).mapGrp.obj (Grp.mk U) ⟶ Grp.mk W) (a : T ⟶ Grp.mk W)
    (i' : U ⟶ E) (v : (Over.pullback f).obj E ⟶ D) (i : W ⟶ D) [Mono i]
    (hi : t.hom.hom ≫ i = (Over.pullback f).map i' ≫ v)
    (l : A.X ⟶ E) (hl : φ.hom.hom ≫ i' = l) (k : T.X ⟶ D) (hk : k = a.hom.hom ≫ i)
    (h : s.hom.hom ≫ (Over.pullback f).map l ≫ v = k) :
    s ≫ (Over.pullback f).mapGrp.map φ ≫ t = a := by
  subst hl hk
  apply Grp.hom_ext
  refine (cancel_mono i).mp ?_
  exact (comp_map_comp_eq_of_comp_eq (Over.pullback f) s.hom.hom φ.hom.hom i' v t.hom.hom i
    hi).symm.trans h

/-- If the base change of `l` along `f` becomes `k` after the identifications `s` and `v`, and
points over the image of `k` project into `S`, then the image of `l` lies in `S`. Here base change
along `f` is assumed surjective on points, as for a thickening. -/
private lemma range_left_subset_of_comp_map_comp_eq {X Y : Scheme} (f : X ⟶ Y)
    {T : Grp (Over X)} {A : Grp (Over Y)} {E : Over Y} {D : Over X}
    (s : (Over.pullback f).mapGrp.obj A ≅ T) (l : A.X ⟶ E) (v : (Over.pullback f).obj E ⟶ D)
    (k : T.X ⟶ D) (h : s.inv.hom.hom ≫ (Over.pullback f).map l ≫ v = k)
    (hq : Function.Surjective (pullback.fst A.X.hom f)) (S : Set E.left)
    (hS : ∀ z : ((Over.pullback f).obj E).left,
      v.left z ∈ Set.range k.left → pullback.fst E.hom f z ∈ S) :
    Set.range l.left ⊆ S := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hq x
  let t := s.hom.hom.hom.left y
  have hy : s.inv.hom.hom.left t = y := congrArg (fun φ ↦ φ.hom.hom.left y) s.hom_inv_id
  have hfst : ((Over.pullback f).map l).left ≫ pullback.fst E.hom f =
      pullback.fst A.X.hom f ≫ l.left := pullback.lift_fst _ _ _
  have hz : v.left (((Over.pullback f).map l).left y) = k.left t := by
    have ht := congrArg (fun m ↦ m.left t) h
    rw [Over.comp_left, Scheme.Hom.comp_apply, hy] at ht
    exact ht
  rw [← Scheme.Hom.comp_apply, ← hfst, Scheme.Hom.comp_apply]
  exact hS _ ⟨t, hz.symm⟩

/-- If `F(i') ≫ v` and `i` have the same image, with `v` an isomorphism and `i'` an open
immersion, then a point `z` with `v z` in the image of `i` projects into the image of `i'`. -/
private lemma fst_mem_range_of_mem_range {X Y : Scheme.{0}} (f : X ⟶ Y) {U E : Over Y}
    {W D : Over X} (i' : U ⟶ E) [IsOpenImmersion i'.left] (v : (Over.pullback f).obj E ≅ D)
    (i : W ⟶ D)
    (hrange : Set.range ((Over.pullback f).map i' ≫ v.hom).left = Set.range i.left)
    (z : ((Over.pullback f).obj E).left) (hz : v.hom.left z ∈ Set.range i.left) :
    pullback.fst E.hom f z ∈ Set.range i'.left := by
  rw [← hrange] at hz
  have h2 := (mem_range_comp_iso_iff _ ((Over.forget _).mapIso v) _).mp hz
  have h3 : ((Over.forget _).mapIso v).inv (v.hom.left z) = z := by
    change (v.hom.left ≫ v.inv.left) z = z
    rw [show v.hom.left ≫ v.inv.left = 𝟙 _ from congrArg Over.Hom.left v.hom_inv_id]
    rfl
  rw [h3] at h2
  exact (range_overPullback_map_of_isOpenImmersion f i' z).mp h2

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

/-- The level-`0` lift `f₀ : T_{R_0} ⟶ 𝒜_0` agrees with `j` on the special fiber, under
`R_0 ≃+* ResidueField V`.

`FormalTorusLiftData` states its compatibility fields through this predicate and
`TorusLiftStepCompat`, so that the lift enters as a plain argument. With the equation written
inline in the structure, checking the field projections would force the kernel to unfold the whole
composite of scheme morphisms around the lift. -/
structure TorusLiftZeroCompat
    (f₀ : (TauCeti.SplitTorus.groupScheme (TruncRing ϖ 0) (Fin g)).X ⟶ truncFiber 𝒜 ϖ 0) :
    Prop where
  /-- Base change of `f₀` to the residue field is `j`. -/
  comp_eq : (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
    (Over.pullback (specTruncToResidue ϖ hϖ 0)).map f₀ ≫
    (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom = j

/-- The lift `f' : T_{R_{n+1}} ⟶ 𝒜_{n+1}` restricts to `f : T_{R_n} ⟶ 𝒜_n` along the closed
immersion `Spec R_n ⟶ Spec R_{n+1}`. -/
structure TorusLiftStepCompat (n : ℕ)
    (f' : (TauCeti.SplitTorus.groupScheme (TruncRing ϖ (n + 1)) (Fin g)).X ⟶
      truncFiber 𝒜 ϖ (n + 1))
    (f : (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X ⟶ truncFiber 𝒜 ϖ n) :
    Prop where
  /-- Base change of `f'` to `R_n` is `f`. -/
  comp_eq : (splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫
    (Over.pullback (specTruncFactor ϖ n)).map f' ≫
    (truncFiberStepIso 𝒜 ϖ n).hom = f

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
  liftHom_zero : TorusLiftZeroCompat 𝒜 ϖ hϖ j (liftHom 0)
  /-- Transition compatibility relating `liftHom (n + 1)` and `liftHom n`. -/
  liftHom_compat (n : ℕ) : TorusLiftStepCompat 𝒜 ϖ n (liftHom (n + 1)) (liftHom n)
  /-- Coordinate-ring `R_n`-algebra isomorphism on the open subgroup lift `U_n`. -/
  coordRingEquiv (n : ℕ) :
    Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) ≃ₐ[TruncRing ϖ n]
      MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))
  /-- Compatibility of `coordRingEquiv` with the transition map `R_{n+1} →+* R_n`. -/
  coordRingEquiv_compat (n : ℕ) (b : Γ((torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left, ⊤)) :
    coordRingEquiv n ((torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop b) =
      MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n)
        (coordRingEquiv (n + 1) b)

/-- The composite `T_{R_n} ≅ U_n ↪ 𝒜_n` is an isomorphism onto an open subscheme. -/
lemma isOpenImmersion_torusOpenLiftIso_comp_incl_left (n : ℕ) :
    IsOpenImmersion ((torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫
      torusOpenLiftIncl 𝒜 ϖ hϖ j n).left := by
  have : IsIso (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      ((Grp.forget _).map (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom)))
  rw [Over.comp_left]
  infer_instance

/-- The composite `T_{R_n} ≅ U_n ↪ 𝒜_n` is a homomorphism of group schemes. -/
lemma isMonHom_torusOpenLiftIso_comp_incl (n : ℕ) :
    IsMonHom ((torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n) := by
  have : IsMonHom (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom :=
    (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.isMonHom_hom
  infer_instance

/-- At level `0`, the composite `T_{R_0} ≅ U_0 ↪ 𝒜_0` reduces to `j` on the special fiber. -/
lemma torusLiftZeroCompat_torusOpenLiftIso_comp_incl :
    TorusLiftZeroCompat 𝒜 ϖ hϖ j
      ((torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j 0) :=
  ⟨comp_map_comp_eq_of_mapGrp_fac (specTruncToResidue ϖ hϖ 0)
    (splitTorusTruncZeroIso ϖ hϖ g).inv (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom
    (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom (torusOpenLiftIso_zero_compat 𝒜 ϖ hϖ j)
    (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom j
    (torusOpenLiftResidueIso_hom_comp 𝒜 ϖ hϖ j 0)⟩

/-- The composite `T_{R_{n+1}} ≅ U_{n+1} ↪ 𝒜_{n+1}` restricts to `T_{R_n} ≅ U_n ↪ 𝒜_n`. -/
lemma torusLiftStepCompat_torusOpenLiftIso_comp_incl (n : ℕ) :
    TorusLiftStepCompat 𝒜 ϖ n
      ((torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))
      ((torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n) :=
  ⟨comp_map_comp_eq_of_mapGrp_step_fac (specTruncFactor ϖ n)
    (splitTorusTruncStepIso ϖ n g).inv (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom
    (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom
    (torusOpenLiftIso_step_compat 𝒜 ϖ hϖ j n)
    (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) (truncFiberStepIso 𝒜 ϖ n).hom
    (torusOpenLiftIncl 𝒜 ϖ hϖ j n) (torusOpenLiftStepIso_hom_comp_incl 𝒜 ϖ hϖ j n)⟩

/-- The coordinate-ring isomorphisms induced by `torusOpenLiftIso` commute with the transition
maps `R_{n+1} →+* R_n`. -/
lemma overGrpAlgEquivOfIso_torusOpenLiftIso_compat (n : ℕ)
    (b : Γ((torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left, ⊤)) :
    overGrpAlgEquivOfIso (torusOpenLiftIso 𝒜 ϖ hϖ j n)
        ((torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop b) =
      MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n)
        (overGrpAlgEquivOfIso (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)) b) :=
  letI : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
  overGrpAlgEquivOfIso_compat (R := TruncRing ϖ (n + 1)) (S := TruncRing ϖ n)
    (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)) (torusOpenLiftIso 𝒜 ϖ hϖ j n)
    (torusOpenLiftStepIso 𝒜 ϖ hϖ j n) (torusOpenLiftIso_step_compat 𝒜 ϖ hϖ j n) b

/-- The canonical formal torus lift tower constructed by square-zero rigidity. -/
noncomputable def formalTorusLift : FormalTorusLiftData 𝒜 ϖ hϖ j where
  liftHom n := (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n
  isOpenImmersion_liftHom := isOpenImmersion_torusOpenLiftIso_comp_incl_left 𝒜 ϖ hϖ j
  isMonHom_liftHom := isMonHom_torusOpenLiftIso_comp_incl 𝒜 ϖ hϖ j
  liftHom_zero := torusLiftZeroCompat_torusOpenLiftIso_comp_incl 𝒜 ϖ hϖ j
  liftHom_compat := torusLiftStepCompat_torusOpenLiftIso_comp_incl 𝒜 ϖ hϖ j
  coordRingEquiv n := overGrpAlgEquivOfIso (torusOpenLiftIso 𝒜 ϖ hϖ j n)
  coordRingEquiv_compat := overGrpAlgEquivOfIso_torusOpenLiftIso_compat 𝒜 ϖ hϖ j

/-- A group-scheme map `l : T ⟶ A` whose image lies in the open subgroup `i : U ↪ A` factors
through `U` as a map of group schemes. -/
private noncomputable def liftGrpThroughOpen {S : Scheme} {T : Grp (Over S)} {U A : Over S}
    [GrpObj U] [GrpObj A] (i : U ⟶ A) [IsOpenImmersion i.left] [IsMonHom i]
    (l : T.X ⟶ A) [IsMonHom l] (hrange : Set.range l.left ⊆ Set.range i.left) :
    T ⟶ Grp.mk U := by
  let lLift : T.X ⟶ U := Over.homMk (IsOpenImmersion.lift i.left l.left hrange) (by
    rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w l])
  have hfac : lLift ≫ i = l := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have : Mono i := (Over.forget _).mono_of_mono_map (show Mono i.left from inferInstance)
  have hlLift_mon : IsMonHom lLift :=
    { one_hom := by
        rw [← cancel_mono i, Category.assoc, hfac, IsMonHom.one_hom l, IsMonHom.one_hom i]
      mul_hom := by
        rw [← cancel_mono i, Category.assoc, hfac, IsMonHom.mul_hom l, ← hfac,
          ← tensorHom_comp_tensorHom, Category.assoc, ← IsMonHom.mul_hom i, Category.assoc] }
  exact Grp.homMk lLift

private lemma liftGrpThroughOpen_comp {S : Scheme} {T : Grp (Over S)} {U A : Over S}
    [GrpObj U] [GrpObj A] (i : U ⟶ A) [IsOpenImmersion i.left] [IsMonHom i]
    (l : T.X ⟶ A) [IsMonHom l] (hrange : Set.range l.left ⊆ Set.range i.left) :
    (liftGrpThroughOpen i l hrange).hom.hom ≫ i = l :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Square-zero rigidity at level `0`: a map of group schemes `T_{R_0} ⟶ U_0` whose base change
to the residue field is the special-fiber identification is `torusOpenLiftIso 0`. -/
lemma eq_torusOpenLiftIso_zero_hom
    (φ : TauCeti.SplitTorus.groupScheme (TruncRing ϖ 0) (Fin g) ⟶
      Grp.mk (torusOpenLift 𝒜 ϖ hϖ j 0))
    (hφ : (splitTorusTruncZeroIso ϖ hϖ g).inv ≫
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).mapGrp.map φ =
      (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom) :
    φ = (torusOpenLiftIso 𝒜 ϖ hϖ j 0).hom :=
  letI : Algebra (TruncRing ϖ 0) (IsLocalRing.ResidueField V) := (truncToResidue ϖ hϖ 0).toAlgebra
  (existsUnique_affineGrpHom_lift_of_sqZero (truncToResidue_surjective ϖ hϖ 0)
    (truncToResidue_zero_ker_sq_eq_bot ϖ hϖ) g (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0)).unique
    hφ (torusOpenLiftIso_zero_compat 𝒜 ϖ hϖ j)

/-- Square-zero rigidity at level `n + 1`: a map of group schemes `T_{R_{n+1}} ⟶ U_{n+1}` whose
base change to `R_n` is `torusOpenLiftIso n` is `torusOpenLiftIso (n + 1)`. -/
lemma eq_torusOpenLiftIso_succ_hom (n : ℕ)
    (φ : TauCeti.SplitTorus.groupScheme (TruncRing ϖ (n + 1)) (Fin g) ⟶
      Grp.mk (torusOpenLift 𝒜 ϖ hϖ j (n + 1)))
    (hφ : (splitTorusTruncStepIso ϖ n g).inv ≫
      (Over.pullback (specTruncFactor ϖ n)).mapGrp.map φ ≫
      (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom = (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom) :
    φ = (torusOpenLiftIso 𝒜 ϖ hϖ j (n + 1)).hom :=
  letI : Algebra (TruncRing ϖ (n + 1)) (TruncRing ϖ n) := (truncFactor ϖ n).toAlgebra
  (existsUnique_affineGrpHom_lift_of_sqZero (truncFactor_surjective ϖ n)
    (truncFactor_ker_sq_eq_bot ϖ n) g
    (torusOpenLiftIso 𝒜 ϖ hϖ j n ≪≫ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).symm)).unique
    (comp_eq_trans_symm_hom _ _ _ _ hφ)
    (comp_eq_trans_symm_hom _ _ _ _ (torusOpenLiftIso_step_compat 𝒜 ϖ hϖ j n))

/-- Any compatible family of group-scheme morphisms `T_{R_n} ⟶ 𝒜_n` reducing to `j` on the
special fiber is the family of composites `T_{R_n} ≅ U_n ↪ 𝒜_n`. By induction on `n`: the image
of `f n` lies in `U_n`, so `f n` factors through a map of group schemes `T_{R_n} ⟶ U_n`, which
square-zero rigidity identifies with `torusOpenLiftIso n`. -/
private theorem eq_torusOpenLiftIso_comp_incl_of_compat
    (f : ∀ n : ℕ, (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X ⟶ truncFiber 𝒜 ϖ n)
    (hf_mon : ∀ n, IsMonHom (f n))
    (hf_zero : (splitTorusTruncZeroIso ϖ hϖ g).inv.hom.hom ≫
      (Over.pullback (specTruncToResidue ϖ hϖ 0)).map (f 0) ≫
      (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom = j)
    (hf_compat : ∀ n, (splitTorusTruncStepIso ϖ n g).inv.hom.hom ≫
      (Over.pullback (specTruncFactor ϖ n)).map (f (n + 1)) ≫
      (truncFiberStepIso 𝒜 ϖ n).hom = f n) (n : ℕ) :
    f n = (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom ≫ torusOpenLiftIncl 𝒜 ϖ hϖ j n := by
  induction n with
  | zero =>
    have := hf_mon 0
    have hrange : Set.range (f 0).left ⊆ Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j 0).left :=
      range_left_subset_of_comp_map_comp_eq (specTruncToResidue ϖ hϖ 0)
        (splitTorusTruncZeroIso ϖ hϖ g) (f 0) (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom j hf_zero
        (IsUniversalHomeomorphism.isHomeomorph _).surjective _
        fun z hz ↦ (mem_torusOpenSet_iff 𝒜 ϖ hϖ j 0 z).mpr hz
    have : IsOpenImmersion ((Over.pullback (specTruncToResidue ϖ hϖ 0)).map
        (torusOpenLiftIncl 𝒜 ϖ hϖ j 0)).left := isOpenImmersion_overPullback_map _ _
    have : Mono ((Over.pullback (specTruncToResidue ϖ hϖ 0)).map (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) ≫
        (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom) :=
      (Over.forget _).mono_of_mono_map (by rw [Functor.map_comp]; infer_instance)
    have hfac := liftGrpThroughOpen_comp (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) (f 0) hrange
    have hφ := eq_torusOpenLiftIso_zero_hom 𝒜 ϖ hϖ j _
      (mapGrp_fac_of_comp_map_comp_eq (specTruncToResidue ϖ hϖ 0)
        (splitTorusTruncZeroIso ϖ hϖ g).inv _ (torusOpenLiftResidueIso 𝒜 ϖ hϖ j 0).hom
        (torusOpenLiftIncl 𝒜 ϖ hϖ j 0) (truncFiberToResidueIso 𝒜 ϖ hϖ 0).hom j
        (torusOpenLiftResidueIso_hom_comp 𝒜 ϖ hϖ j 0) (f 0) hfac hf_zero)
    exact (hφ ▸ hfac).symm
  | succ n ih =>
    have := hf_mon (n + 1)
    have hrange : Set.range (f (n + 1)).left ⊆
        Set.range (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)).left :=
      range_left_subset_of_comp_map_comp_eq (specTruncFactor ϖ n)
        (splitTorusTruncStepIso ϖ n g) (f (n + 1)) (truncFiberStepIso 𝒜 ϖ n).hom (f n)
        (hf_compat n) (IsUniversalHomeomorphism.isHomeomorph _).surjective _
        fun z hz ↦ fst_mem_range_of_mem_range (specTruncFactor ϖ n)
          (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) (truncFiberStepIso 𝒜 ϖ n)
          (torusOpenLiftIncl 𝒜 ϖ hϖ j n) (torusOpenLiftStepIso_range 𝒜 ϖ hϖ j n) z
          (mem_range_left_of_eq_comp ih hz)
    have : Mono (torusOpenLiftIncl 𝒜 ϖ hϖ j n) :=
      (Over.forget _).mono_of_mono_map
        (show Mono (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left from inferInstance)
    have hfac := liftGrpThroughOpen_comp (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1)) (f (n + 1)) hrange
    have hφ := eq_torusOpenLiftIso_succ_hom 𝒜 ϖ hϖ j n _
      (mapGrp_step_fac_of_comp_map_comp_eq (specTruncFactor ϖ n)
        (splitTorusTruncStepIso ϖ n g).inv _ (torusOpenLiftStepIso 𝒜 ϖ hϖ j n).hom
        (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom (torusOpenLiftIncl 𝒜 ϖ hϖ j (n + 1))
        (truncFiberStepIso 𝒜 ϖ n).hom (torusOpenLiftIncl 𝒜 ϖ hϖ j n)
        (torusOpenLiftStepIso_hom_comp_incl 𝒜 ϖ hϖ j n) (f (n + 1)) hfac (f n) ih (hf_compat n))
    exact (hφ ▸ hfac).symm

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
    f = (formalTorusLift 𝒜 ϖ hϖ j).liftHom :=
  funext (eq_torusOpenLiftIso_comp_incl_of_compat 𝒜 ϖ hϖ j f hf_mon hf_zero hf_compat)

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
      (formalTorusLift 𝒜 ϖ hϖ j).liftHom_zero.comp_eq,
      fun n ↦ ((formalTorusLift 𝒜 ϖ hϖ j).liftHom_compat n).comp_eq⟩,
    fun f ⟨h1, h2, h3⟩ ↦ formalTorusLift_liftHom_eq_of_compat 𝒜 ϖ hϖ j f h1 h2 h3⟩

end FormalTorusLift

end Lib.AlgebraicGeometry.Degeneration
