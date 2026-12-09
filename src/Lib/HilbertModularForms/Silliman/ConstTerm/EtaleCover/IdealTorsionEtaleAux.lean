module

public import Lib.HilbertModularForms.Geometry.RMModuli.OpenAbelianLocus
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import Lib.NumberTheory.SemistableReduction.NeronHensel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Auxiliary Lemmas for Prime-to-`p` `𝔞`-Torsion `A[𝔞]`

Helper constructions for `EtaleCover/IdealTorsionEtale.lean`:
- Étale and finiteness properties of `[m]_A` and `A[m]` when `IsUnit (m : Γ(S, ⊤))`.
- Compatibility between `RMAction F A` and `CommGrp` / `torsion` morphisms.
- Inductive kernel intersection `buildListKernel` inside `A[N]` along a list of ideal generators.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.HilbertModularForms.Geometry.RMModuli Lib.NumberTheory.SemistableReduction
open scoped NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section MultiplicationByNat

/-- Multiplication by `m : ℕ` on a commutative abelian scheme `A` over `S`. -/
def mulByNatHom {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (m : ℕ) :
    CommGrp.mk A.toOver ⟶ CommGrp.mk A.toOver :=
  ((m : ℤ) : End (CommGrp.mk A.toOver)).asHom

/-- Multiplication by `m : ℕ` as a morphism `A.toOver ⟶ A.toOver`. -/
def mulByNatOver {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (m : ℕ) :
    A.toOver ⟶ A.toOver :=
  (mulByNatHom A m).hom.hom.hom

/-- The underlying `Over S` morphism of `mulByNatHom A m` is `(𝟙 A.toOver) ^ (m : ℤ)`. -/
lemma mulByNatHom_eq_zpow {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (m : ℕ) :
    mulByNatOver A m = (𝟙 A.toOver) ^ (m : ℤ) :=
  CommGrp.intCast_hom_hom_hom (CommGrp.mk A.toOver) (m : ℤ)

private lemma mulByNatOver_baseChange_eq {S T : Scheme.{u}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (m : ℕ) (f : T ⟶ S) :
    (mulByNatOver (A.baseChange f) m).left =
      ((Over.pullback f).map (mulByNatOver A m)).left := by
  have h1 := A.endBaseChange_apply_asHom_hom_hom_hom f
    ((m : ℤ) : End (CommGrp.mk A.toOver))
  dsimp only [mulByNatOver, mulByNatHom]
  rw [← map_intCast (A.endBaseChange f) (m : ℤ)]
  exact congrArg CommaMorphism.left h1

lemma isPullback_mulByNatOver_baseChange {S T : Scheme.{u}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (m : ℕ) (f : T ⟶ S) :
    IsPullback
      (mulByNatOver (A.baseChange f) m).left
      (pullback.fst A.toOver.hom f)
      (pullback.fst A.toOver.hom f)
      (mulByNatOver A m).left := by
  have h1 := mulByNatOver_baseChange_eq A m f
  let g : A.toOver.left ⟶ A.toOver.left := (mulByNatOver A m).left
  have hw : g ≫ A.toOver.hom = A.toOver.hom := Over.w (mulByNatOver A m)
  have hlft :
      ((Over.pullback f).map (mulByNatOver A m)).left ≫
        pullback.fst A.toOver.hom f =
      pullback.fst A.toOver.hom f ≫ g := pullback.lift_fst _ _ _
  have hsnd :
      ((Over.pullback f).map (mulByNatOver A m)).left ≫
        pullback.snd A.toOver.hom f =
      pullback.snd A.toOver.hom f := pullback.lift_snd _ _ _
  have hpb : IsPullback
      ((Over.pullback f).map (mulByNatOver A m)).left
      (pullback.fst A.toOver.hom f)
      (pullback.fst A.toOver.hom f) g := by
    refine IsPullback.of_isLimit' ⟨hlft⟩ (PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.snd (c.fst ≫ pullback.snd A.toOver.hom f) (by
        have hc : (c.fst ≫ pullback.fst A.toOver.hom f) ≫ A.toOver.hom =
            (c.snd ≫ g) ≫ A.toOver.hom :=
          congrArg (· ≫ A.toOver.hom) c.condition
        rw [Category.assoc c.snd, hw] at hc
        rw [← hc, Category.assoc c.fst, pullback.condition, ← Category.assoc]))
      (fun c ↦ pullback.hom_ext
        (by rw [Category.assoc _ _ (pullback.fst _ _), hlft, pullback.lift_fst_assoc, ← c.condition])
        (by rw [Category.assoc _ _ (pullback.snd _ _), hsnd, pullback.lift_snd]))
      (fun c ↦ pullback.lift_fst _ _ _)
      (fun c m hm1 hm2 ↦ pullback.hom_ext (hm2.trans (pullback.lift_fst _ _ _).symm) (by
        have h := congrArg (· ≫ pullback.snd A.toOver.hom f) hm1
        rw [Category.assoc _ _ (pullback.snd _ _), hsnd] at h
        exact h.trans (pullback.lift_snd _ _ _).symm)))
  exact h1 ▸ hpb

private lemma etale_mulByNatOver_of_isAffine {U : Scheme.{u}} [IsAffine U]
    (A : AbelianScheme U) [IsCommMonObj A.toOver] {m : ℕ} (hm : IsUnit (m : Γ(U, ⊤))) :
    Etale (mulByNatOver A m).left := by
  let s : Spec (.of Γ(U, ⊤)) ⟶ U := U.isoSpec.inv
  have hEt_spec : Etale (mulByNatOver (A.baseChange s) m).left := by
    let G := CommGrp.mk (A.baseChange s).toOver
    have : Smooth G.X.hom := by
      change Smooth (pullback.snd A.toOver.hom s)
      have := A.smooth
      infer_instance
    have h0 : Etale ((CommGrp.forget₂Grp (Over (Spec (.of Γ(U, ⊤))))).map
        (m : End G).asHom).hom.hom.left :=
      etale_zpow_of_smooth_of_isUnit G hm
    have heq : ((CommGrp.forget₂Grp (Over (Spec (.of Γ(U, ⊤))))).map
        (m : End G).asHom).hom.hom.left = (mulByNatOver (A.baseChange s) m).left := by
      change ((m : End G).asHom).hom.hom.hom.left = (((m : ℤ) : End G).asHom).hom.hom.hom.left
      simp [Int.cast_natCast]
    exact heq ▸ h0
  have hpb := isPullback_mulByNatOver_baseChange A m s
  have : IsIso (pullback.fst A.toOver.hom s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback A.toOver.hom s).flip
      (inferInstance : IsIso s)
  have het_fst : Etale (pullback.fst A.toOver.hom s) := by
    have : IsOpenImmersion (pullback.fst A.toOver.hom s) := inferInstance
    infer_instance
  have htop : inv (pullback.fst A.toOver.hom s) ≫
      (mulByNatOver (A.baseChange s) m).left ≫ pullback.fst A.toOver.hom s =
      (mulByNatOver A m).left := by
    rw [IsIso.inv_comp_eq]
    exact hpb.w
  rw [← htop]
  exact MorphismProperty.comp_mem @Etale _ _ (by have : IsOpenImmersion (inv (pullback.fst A.toOver.hom s)) := inferInstance; infer_instance)
    (MorphismProperty.comp_mem @Etale _ _ hEt_spec het_fst)

/-- If `(m : Γ(S, ⊤))` is a unit, then multiplication by `m` on `A` is étale over `S`. -/
theorem etale_mulByNatHom_of_isUnit {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    Etale (mulByNatOver A m).left := by
  have hloc : IsZariskiLocalAtTarget @Etale.{u} :=
    TauCeti.AlgebraicGeometry.isZariskiLocalAtTarget_etale
  let f : A.toOver.left ⟶ A.toOver.left := (mulByNatOver A m).left
  let 𝒰 := S.affineCover.pullback₁ A.toOver.hom
  refine hloc.of_openCover 𝒰 fun i ↦ ?_
  let s := S.affineCover.f i
  have : IsAffine (S.affineCover.X i) := inferInstanceAs (IsAffine (Spec _))
  have hmU : IsUnit (m : Γ(S.affineCover.X i, ⊤)) := by
    simpa only [map_natCast] using hm.map s.appTop.hom
  have hEt_U := etale_mulByNatOver_of_isAffine (A.baseChange s) hmU
  let e := (IsPullback.of_hasPullback f (𝒰.f i)).isoIsPullback _ _
    (isPullback_mulByNatOver_baseChange A m s).flip
  have heq : Scheme.Cover.pullbackHom 𝒰 f i =
      e.hom ≫ (mulByNatOver (A.baseChange s) m).left := by
    change pullback.snd f (𝒰.f i) = _
    exact (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm
  rw [heq]
  have : IsOpenImmersion e.hom := inferInstance
  have het_e : Etale e.hom := inferInstance
  exact MorphismProperty.comp_mem @Etale _ _ het_e hEt_U

/-- If `(m : Γ(S, ⊤))` is a unit, multiplication by `m` on `A` is finite over `S`. -/
theorem isFinite_mulByNatHom_of_isUnit {S : Scheme.{u}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    IsFinite (mulByNatOver A m).left := by
  have het := etale_mulByNatHom_of_isUnit A hm
  have hcomp_prop : IsProper ((mulByNatOver A m).left ≫ A.toOver.hom) := by
    rw [Over.w]
    exact A.isProper
  have : IsProper A.toOver.hom := A.isProper
  have : IsProper (mulByNatOver A m).left := IsProper.of_comp _ A.toOver.hom
  have : LocallyQuasiFinite (mulByNatOver A m).left :=
    LocallyQuasiFinite.of_formallyUnramified _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

lemma etale_torsion_of_isUnit {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    Etale (torsion (CommGrp.mk A.toOver) (m : ℤ)).X.hom := by
  rw [TauCeti.GroupScheme.torsion_eq_kernel]
  exact Grp.etale_kernel_hom _ (etale_mulByNatHom_of_isUnit A hm)

lemma isFinite_torsion_of_isUnit {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    IsFinite (torsion (CommGrp.mk A.toOver) (m : ℤ)).X.hom := by
  have hpb := (TauCeti.GroupScheme.isPullback_torsionι (CommGrp.mk A.toOver) (m : ℤ)).map
    (Over.forget S)
  simp only [Over.forget_map, Over.toUnit_left] at hpb
  have hfin : IsFinite ((𝟙 A.toOver ^ (m : ℤ)).left) := by
    rw [← mulByNatHom_eq_zpow A m]
    exact isFinite_mulByNatHom_of_isUnit A hm
  exact MorphismProperty.of_isPullback hpb hfin

lemma isClosedImmersion_torsionι {S : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (n : ℤ) :
    IsClosedImmersion (TauCeti.GroupScheme.torsionι (CommGrp.mk A.toOver) n).left := by
  have : IsProper A.toOver.hom := A.isProper
  have hη : IsClosedImmersion η[A.toOver].left :=
    η[A.toOver].left.isClosedImmersion_of_comp_eq_id (Over.w _)
  have hpb := (TauCeti.GroupScheme.isPullback_torsionι (CommGrp.mk A.toOver) n).map
    (Over.forget S)
  simp only [Over.forget_map, Over.toUnit_left] at hpb
  exact MorphismProperty.of_isPullback hpb.flip hη

end MultiplicationByNat

section RMActionCompat

variable {F : Type*} [Field F] [NumberField F]

/-- Real multiplication action of `a : 𝓞 F` as a `CommGrp (Over S)` endomorphism of `A`. -/
def rmCommGrpEnd {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (a : 𝓞 F) :
    CommGrp.mk A.toOver ⟶ CommGrp.mk A.toOver :=
  CommGrp.homMk (AbelianScheme.toOverHom (rm.act a))

@[simp]
lemma rmCommGrpEnd_hom_hom_hom {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (a : 𝓞 F) :
    (rmCommGrpEnd A rm a).hom.hom.hom = AbelianScheme.toOverHom (rm.act a) := by
  simp [rmCommGrpEnd]

/-- `rm.act (n : 𝓞 F)` equals `(𝟙 A.toOver) ^ (n : ℤ)` for every `n : ℕ`. -/
lemma toOverHom_rmAct_natCast {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (n : ℕ) :
    AbelianScheme.toOverHom (rm.act (n : 𝓞 F)) = (𝟙 A.toOver) ^ (n : ℤ) := by
  induction n with
  | zero =>
    have h0 : AbelianScheme.toOverHom (rm.act 0) =
        AbelianScheme.toOverHom (rm.act (0 + 0)) := by rw [add_zero]
    rw [rm.act_add, ← Hom.mul_def] at h0
    have h01 : AbelianScheme.toOverHom (rm.act 0) = 1 :=
      mul_left_cancel (a := AbelianScheme.toOverHom (rm.act 0))
        (by simpa [_root_.mul_one] using h0.symm)
    simpa [Nat.cast_zero, zpow_zero] using h01
  | succ k ih =>
    rw [Nat.cast_succ, rm.act_add, ← Hom.mul_def, ih, rm.act_one, AbelianScheme.toOverHom_id]
    push_cast
    rw [zpow_add, zpow_one, mul_comm]

/-- `rm.act a` commutes with every `rm.act b` because `𝓞 F` is commutative. -/
lemma toOverHom_rmAct_comm {S : Scheme.{0}} (A : AbelianScheme S) (rm : RMAction F A)
    (a b : 𝓞 F) :
    AbelianScheme.toOverHom (rm.act a) ≫ AbelianScheme.toOverHom (rm.act b) =
      AbelianScheme.toOverHom (rm.act b) ≫ AbelianScheme.toOverHom (rm.act a) := by
  rw [← AbelianScheme.toOverHom_comp, ← rm.act_mul, mul_comm b a, rm.act_mul,
    AbelianScheme.toOverHom_comp]

end RMActionCompat

section ListKernel

variable {F : Type*} [Field F] [NumberField F]

/-- Auxiliary structure for intersecting kernels of `rm.act a` inside `A[N]` along a list of
generators of an ideal `𝔞`. -/
structure ListKernelData {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (N : ℕ) (L : List (𝓞 F)) where
  grp : Grp (Over S)
  incl : grp ⟶ torsion (CommGrp.mk A.toOver) (N : ℤ)
  closed : IsClosedImmersion incl.hom.hom.left
  open_ : IsOpenImmersion incl.hom.hom.left
  point_iff :
    ∀ {Z : Over S} (x : Z ⟶ (torsion (CommGrp.mk A.toOver) (N : ℤ)).X),
      (∃ y : Z ⟶ grp.X, y ≫ incl.hom.hom = x) ↔
        ∀ a ∈ L, x ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) ≫
          AbelianScheme.toOverHom (rm.act a) = 1

def buildListKernel {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) {N : ℕ} (hN : IsUnit (N : Γ(S, ⊤))) :
    (L : List (𝓞 F)) → ListKernelData A rm N L
  | [] =>
    { grp := torsion (CommGrp.mk A.toOver) (N : ℤ)
      incl := 𝟙 _
      closed := inferInstance
      open_ := inferInstance
      point_iff := fun x ↦ ⟨fun _ a ha ↦ by simp at ha, fun _ ↦ ⟨x, Category.comp_id x⟩⟩ }
  | a :: as =>
    let D := buildListKernel A rm hN as
    let mapN : torsion (CommGrp.mk A.toOver) (N : ℤ) ⟶ torsion (CommGrp.mk A.toOver) (N : ℤ) :=
      Grp.homMk (torsionMap (rmCommGrpEnd A rm a) (N : ℤ))
    let f : D.grp ⟶ torsion (CommGrp.mk A.toOver) (N : ℤ) := D.incl ≫ mapN
    have : Etale (torsion (CommGrp.mk A.toOver) (N : ℤ)).X.hom := etale_torsion_of_isUnit A hN
    have : IsFinite (torsion (CommGrp.mk A.toOver) (N : ℤ)).X.hom := isFinite_torsion_of_isUnit A hN
    have hη_cl : IsClosedImmersion
        η[(torsion (CommGrp.mk A.toOver) (N : ℤ)).X].left :=
      η[(torsion (CommGrp.mk A.toOver) (N : ℤ)).X].left.isClosedImmersion_of_comp_eq_id
        (Over.w _)
    have hη_op : IsOpenImmersion
        η[(torsion (CommGrp.mk A.toOver) (N : ℤ)).X].left :=
      η[(torsion (CommGrp.mk A.toOver) (N : ℤ)).X].left.isOpenImmersion_of_comp_eq_id
        (Over.w _)
    have hpb := (TauCeti.GroupScheme.isPullback_kernel_hom f).map (Over.forget S)
    have hk_cl : IsClosedImmersion (kernel.ι f).hom.hom.left := by
      simp only [Over.forget_map, Over.toUnit_left] at hpb
      exact MorphismProperty.of_isPullback hpb.flip hη_cl
    have hk_op : IsOpenImmersion (kernel.ι f).hom.hom.left := by
      simp only [Over.forget_map, Over.toUnit_left] at hpb
      exact MorphismProperty.of_isPullback hpb.flip hη_op
    have hst_cl : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hst_op : MorphismProperty.IsStableUnderComposition @IsOpenImmersion :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    { grp := kernel f
      incl := kernel.ι f ≫ D.incl
      closed := MorphismProperty.comp_mem @IsClosedImmersion _ _ hk_cl D.closed
      open_ := MorphismProperty.comp_mem @IsOpenImmersion _ _ hk_op D.open_
      point_iff := fun {Z} x ↦ by
        constructor
        · rintro ⟨y, hy⟩ b hb
          rcases List.mem_cons.mp hb with rfl | hb_as
          · have hcond : (kernel.ι f ≫ f).hom.hom = 1 := by
              have hc := kernel.condition f
              change (kernel.ι f ≫ f).hom.hom = (0 : kernel f ⟶ _).hom.hom
              rw [hc]
            have hyf : (y ≫ (kernel.ι f).hom.hom) ≫ f.hom.hom = 1 := by
              rw [Category.assoc, ← Grp.comp_hom_hom, hcond, MonObj.comp_one]
            have hf_eq : f.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) =
                D.incl.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) ≫
                  AbelianScheme.toOverHom (rm.act b) := by
              change D.incl.hom.hom ≫ torsionMap (rmCommGrpEnd A rm b) (N : ℤ) ≫
                  torsionι (CommGrp.mk A.toOver) (N : ℤ) = _
              rw [torsionMap_ι, rmCommGrpEnd_hom_hom_hom]
            calc x ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) ≫
                    AbelianScheme.toOverHom (rm.act b)
                = (y ≫ (kernel.ι f).hom.hom) ≫ D.incl.hom.hom ≫
                    torsionι (CommGrp.mk A.toOver) (N : ℤ) ≫
                    AbelianScheme.toOverHom (rm.act b) := by rw [← hy]; rfl
              _ = (y ≫ (kernel.ι f).hom.hom) ≫ f.hom.hom ≫
                    torsionι (CommGrp.mk A.toOver) (N : ℤ) := by rw [hf_eq]
              _ = ((y ≫ (kernel.ι f).hom.hom) ≫ f.hom.hom) ≫
                    torsionι (CommGrp.mk A.toOver) (N : ℤ) := by simp only [Category.assoc]
              _ = 1 ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) := by rw [hyf]
              _ = 1 := MonObj.one_comp _
          · exact (D.point_iff x).mp ⟨y ≫ (kernel.ι f).hom.hom, by simpa [Category.assoc] using hy⟩
              b hb_as
        · intro hx
          obtain ⟨y, hy⟩ := (D.point_iff x).mpr fun b hb ↦ hx b (List.mem_cons_of_mem a hb)
          have hyf : y ≫ f.hom.hom = toUnit Z ≫
              η[(torsion (CommGrp.mk A.toOver) (N : ℤ)).X] := by
            rw [← Hom.one_def]
            apply torsion_hom_ext (CommGrp.mk A.toOver)
            rw [Category.assoc]
            have hf_eq : f.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) =
                D.incl.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (N : ℤ) ≫
                  AbelianScheme.toOverHom (rm.act a) := by
              change D.incl.hom.hom ≫ torsionMap (rmCommGrpEnd A rm a) (N : ℤ) ≫
                  torsionι (CommGrp.mk A.toOver) (N : ℤ) = _
              rw [torsionMap_ι, rmCommGrpEnd_hom_hom_hom]
            rw [hf_eq, ← Category.assoc y, hy, MonObj.one_comp]
            exact hx a List.mem_cons_self
          have hpb_f := TauCeti.GroupScheme.isPullback_kernel_hom f
          refine ⟨hpb_f.lift y (toUnit Z) hyf, ?_⟩
          change hpb_f.lift y (toUnit Z) hyf ≫ ((kernel.ι f).hom.hom ≫ D.incl.hom.hom) = x
          rw [← Category.assoc, hpb_f.lift_fst, hy] }

def idealGenList (𝔞 : Ideal (𝓞 F)) : List (𝓞 F) :=
  ((IsNoetherian.noetherian 𝔞).choose : Finset (𝓞 F)).toList

lemma span_idealGenList (𝔞 : Ideal (𝓞 F)) :
    Ideal.span {a : 𝓞 F | a ∈ idealGenList 𝔞} = 𝔞 := by
  have hs := (IsNoetherian.noetherian 𝔞).choose_spec
  have hset : {a : 𝓞 F | a ∈ idealGenList 𝔞} = ((IsNoetherian.noetherian 𝔞).choose : Set (𝓞 F)) := by
    ext a
    simp [idealGenList]
  rwa [hset]

lemma kill_ideal_iff_kill_genList {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) {Z : Over S}
    (x : Z ⟶ A.toOver) :
    (∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1) ↔
      (∀ a ∈ idealGenList 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1) := by
  constructor
  · intro h a ha
    apply h a
    rw [← span_idealGenList 𝔞]
    exact Ideal.subset_span ha
  · intro h a ha
    rw [← span_idealGenList 𝔞] at ha
    induction ha using Submodule.span_induction with
    | mem b hb => exact h b hb
    | zero =>
      have h0 : AbelianScheme.toOverHom (rm.act (0 : 𝓞 F)) = 1 := by
        simpa [Nat.cast_zero, zpow_zero] using toOverHom_rmAct_natCast A rm 0
      rw [h0, MonObj.comp_one]
    | add b c _ _ hb hc =>
      rw [rm.act_add, ← Hom.mul_def, MonObj.comp_mul, hb, hc, _root_.mul_one]
    | smul r b _ hb =>
      change x ≫ AbelianScheme.toOverHom (rm.act (r * b)) = 1
      rw [rm.act_mul, AbelianScheme.toOverHom_comp, ← Category.assoc, hb, MonObj.one_comp]

end ListKernel

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
