module

public import Lib.General.Geometry.ProjectiveSpace
public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.CategoryTheory.Monoidal.Mod.Algebra
import Lib.HilbertModularForms.Geometry.Engine.EquivRelOrbitCover
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Mathlib.Tactic.Lemma

/-!
# Stable Affine Covers for Subgroup Actions on Locally Projective Abelian Schemes

For a finite locally free commutative group scheme `G` embedding as a monomorphism into an
abelian scheme `A → S` that embeds closed into `ProjSpace ι ⨯ S` (e.g. via a projective
embedding line bundle, or base-changed from one), every `G`-orbit lies in a fiber over `S`, hence
in an affine open of `S` where `A` is closed in `ℙ^ι_R`, yielding `HasRelStableAffineCover`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open scoped MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section SubgroupAction

/-- Regular subgroup translation action of `G` on `B` along a group-scheme homomorphism
`i : G ⟶ B`, given by `(i ▷ B) ≫ μ[B]`. -/
@[instance_reducible]
def subgroupModObj {S : Scheme.{0}} {G B : Over S} [GrpObj G] [GrpObj B] (i : G ⟶ B)
    [IsMonHom i] : ModObj G B :=
  (Mod.comapRegular i).mod

lemma subgroupModObj_smul {S : Scheme.{0}} {G B : Over S} [GrpObj G] [GrpObj B] (i : G ⟶ B)
    [IsMonHom i] :
    let _ := subgroupModObj i
    ModObj.smul (M := G) (X := B) = (i ⊗ₘ 𝟙 B) ≫ μ[B] := by
  let _ := subgroupModObj i
  change γ[G, (Mod.comapRegular i).X] = _
  rw [Mod.comapRegular_smul, tensorHom_id]

lemma mono_leftSMul_subgroupModObj {S : Scheme.{0}} {G B : Over S} [GrpObj G] [GrpObj B]
    (i : G ⟶ B) [IsMonHom i] [Mono i] :
    let _ := subgroupModObj i
    Mono (ModObj.leftSMul G B) := by
  let _ := subgroupModObj i
  refine ⟨fun {T} f g hfg ↦ ?_⟩
  have h1 := congrArg (· ≫ fst B B) hfg
  have h2 := congrArg (· ≫ snd B B) hfg
  simp only [Category.assoc, ModObj.leftSMul_fst, ModObj.leftSMul_snd] at h1 h2
  have hsmul (k : T ⟶ G ⊗ B) :
      k ≫ ModObj.smul (M := G) (X := B) = ((k ≫ fst G B) ≫ i) * (k ≫ snd G B) := by
    rw [subgroupModObj_smul, Hom.mul_def]
    calc k ≫ (i ⊗ₘ 𝟙 B) ≫ μ[B]
        = k ≫ (((i ⊗ₘ 𝟙 B) ≫ lift (fst B B) (snd B B)) ≫ μ[B]) := by
          rw [lift_fst_snd, Category.comp_id]
      _ = k ≫ (lift (fst G B ≫ i) (snd G B) ≫ μ[B]) := by
          congr 2; apply CartesianMonoidalCategory.hom_ext <;> simp
      _ = lift ((k ≫ fst G B) ≫ i) (k ≫ snd G B) ≫ μ[B] := by
          rw [← Category.assoc, comp_lift, Category.assoc]
  rw [hsmul, hsmul, h2] at h1
  exact CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono i).mp (mul_right_cancel h1)) h2

end SubgroupAction

section OrbitCover

/-- A closed immersion `j : X ⟶ ProjSpace idx ⨯ S` over `S`, certifying that `X` is globally
projective over `S` (and hence also over every base change of `S`). -/
structure ClosedInProjSpace {S : Scheme.{0}} (X : Scheme.{0}) (s : X ⟶ S) where
  idx : Type
  [fin : Finite idx]
  hom : X ⟶ New.ProjSpace idx ⨯ S
  [closed : IsClosedImmersion hom]
  comp_snd : hom ≫ prod.snd = s

attribute [instance] ClosedInProjSpace.fin ClosedInProjSpace.closed

/-- Build `ClosedInProjSpace` from any projective embedding `New.LineBundle.IsProjEmbedding`. -/
def ClosedInProjSpace.ofProjEmbedding {S X : Scheme.{0}} {s : X ⟶ S} {idx : Type} [Finite idx]
    {L : New.LineBundle X idx} (hL : L.IsProjEmbedding s) : ClosedInProjSpace X s :=
  let h := hL.exists_isClosedImmersion
  have : IsClosedImmersion h.choose := h.choose_spec.1
  ⟨idx, h.choose, h.choose_spec.2.1⟩

/-- Base change preserves `ClosedInProjSpace`. -/
def ClosedInProjSpace.baseChange {S T X : Scheme.{0}} {s : X ⟶ S} (C : ClosedInProjSpace X s)
    (f : T ⟶ S) : ClosedInProjSpace (pullback s f) (pullback.snd s f) := by
  let j' : pullback s f ⟶ New.ProjSpace C.idx ⨯ T :=
    prod.lift (pullback.fst s f ≫ C.hom ≫ prod.fst) (pullback.snd s f)
  have hj'_map : j' ≫ prod.map (𝟙 (New.ProjSpace C.idx)) f = pullback.fst s f ≫ C.hom := by
    apply prod.hom_ext
    · simp [j']
    · simp [j', C.comp_snd, pullback.condition]
  have hpb : IsPullback j' (pullback.fst s f) (prod.map (𝟙 (New.ProjSpace C.idx)) f) C.hom := by
    refine IsPullback.of_isLimit' ⟨hj'_map⟩ (PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.snd (c.fst ≫ prod.snd) (by
        have hc := congrArg (· ≫ prod.snd) c.condition
        simpa [C.comp_snd] using hc.symm))
      (fun c ↦ by
        apply prod.hom_ext
        · have hc := congrArg (· ≫ prod.fst) c.condition
          simpa [j'] using hc.symm
        · simp [j'])
      (fun c ↦ pullback.lift_fst _ _ _)
      (fun c m hm1 hm2 ↦ pullback.hom_ext (hm2.trans (pullback.lift_fst _ _ _).symm) (by
        have h := congrArg (· ≫ prod.snd) hm1
        simpa [j'] using h)))
  have : IsClosedImmersion j' := MorphismProperty.of_isPullback hpb.flip C.closed
  exact ⟨C.idx, j', prod.lift_snd _ _⟩

/-- Every subgroup action `(G, A, i)` on an abelian scheme `A → S` admitting a `ClosedInProjSpace`
structure has an equivalence-relation-stable affine open cover over `S`. -/
theorem hasRelStableAffineCover_of_closedInProjSpace {S : Scheme.{0}}
    (A : AbelianScheme S) (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (G : FiniteFlatCommGroupScheme S) (i : G.toOver ⟶ A.toOver) [IsMonHom i] [Mono i] :
    let _ := subgroupModObj i
    HasRelStableAffineCover (snd G.toOver A.toOver).left
      (ModObj.smul (M := G.toOver) (X := A.toOver)).left := by
  let _ := subgroupModObj i
  have : Mono (ModObj.leftSMul G.toOver A.toOver) := mono_leftSMul_subgroupModObj i
  have := isEquivalenceRelation_groupAction G A.toOver
  have := isFinite_groupAction_snd G A.toOver
  have := flat_groupAction_snd G A.toOver
  have := locallyOfFinitePresentation_groupAction_snd G A.toOver
  refine hasRelStableAffineCover_of_forall_orbit_in_affineOpen fun x ↦ ?_
  have hfin : ((ModObj.smul (M := G.toOver) (X := A.toOver)).left ''
      ((snd G.toOver A.toOver).left ⁻¹' {x})).Finite := finite_orbit_of_isFinite x
  have hs_cov : A.toOver.hom x ∈ (⨆ U : S.affineOpens, U.1 : S.Opens) := by
    rw [iSup_affineOpens_eq_top S]
    trivial
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp hs_cov
  let hU : IsAffineOpen U.1 := U.2
  let X_U := A.toOver.hom ⁻¹ᵁ U.1
  let R := Γ(S, U.1)
  let Y := New.ProjSpace C.idx ⨯ Spec (.of R)
  let _ : Y.Over (Spec (.of R)) := ⟨prod.snd⟩
  have hY_proj : Y.IsProjectiveOver R :=
    isProjectiveOver_of_closed_in_projSpace_prod R C.idx (𝟙 Y) (Category.id_comp _)
  let j_U : X_U.toScheme ⟶ Y :=
    prod.lift (X_U.ι ≫ C.hom ≫ prod.fst) ((A.toOver.hom ∣_ U.1) ≫ hU.isoSpec.hom)
  have hj_U_map : j_U ≫ prod.map (𝟙 (New.ProjSpace C.idx)) hU.fromSpec = X_U.ι ≫ C.hom := by
    apply prod.hom_ext
    · simp [j_U]
    · simp [j_U, C.comp_snd, X_U]
  have hpb_XU : IsPullback (A.toOver.hom ∣_ U.1) X_U.ι U.1.ι A.toOver.hom :=
    IsOpenImmersion.isPullback (A.toOver.hom ∣_ U.1) X_U.ι U.1.ι A.toOver.hom
      (by simp [X_U]) (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι])
  have hpb_jU : IsPullback j_U X_U.ι (prod.map (𝟙 (New.ProjSpace C.idx)) hU.fromSpec) C.hom := by
    refine IsPullback.of_isLimit' ⟨hj_U_map⟩ (PullbackCone.IsLimit.mk _
      (fun c ↦ hpb_XU.lift (c.fst ≫ prod.snd ≫ hU.isoSpec.inv) c.snd (by
        have hc := congrArg (· ≫ prod.snd) c.condition
        simp only [Category.assoc, prod.map_snd] at hc
        rw [Category.assoc, Category.assoc, hU.isoSpec_inv_ι]
        simpa only [Category.assoc, C.comp_snd] using hc))
      (fun c ↦ by
        apply prod.hom_ext
        · have hc := congrArg (· ≫ prod.fst) c.condition
          simpa [j_U, hpb_XU.lift_snd_assoc] using hc.symm
        · simp only [j_U, Category.assoc, prod.lift_snd]
          rw [hpb_XU.lift_fst_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun c ↦ hpb_XU.lift_snd _ _ _)
      (fun c m hm1 hm2 ↦ hpb_XU.hom_ext (by
        have h := congrArg (· ≫ prod.snd) hm1
        simp only [Category.assoc, j_U, prod.lift_snd] at h
        have h' := congrArg (· ≫ hU.isoSpec.inv) h
        simpa [Category.assoc, hpb_XU.lift_fst_assoc] using h')
        (hm2.trans (hpb_XU.lift_snd _ _ _).symm)))
  have : IsClosedImmersion j_U := MorphismProperty.of_isPullback hpb_jU.flip C.closed
  let S_orb := (ModObj.smul (M := G.toOver) (X := A.toOver)).left ''
    ((snd G.toOver A.toOver).left ⁻¹' {x})
  have h_in_XU : ∀ y ∈ S_orb, y ∈ (X_U : Set A.toScheme) := by
    rintro y ⟨z, hz, rfl⟩
    have hz' : (snd G.toOver A.toOver).left z = x := hz
    have hw : (ModObj.smul (M := G.toOver) (X := A.toOver)).left ≫ A.toOver.hom =
        (snd G.toOver A.toOver).left ≫ A.toOver.hom := by
      rw [Over.w, Over.w]; rfl
    change A.toOver.hom ((ModObj.smul (M := G.toOver) (X := A.toOver)).left z) ∈ U.1
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply, hz']
    exact hxU
  have hfin_U : (X_U.ι ⁻¹' S_orb).Finite :=
    hfin.preimage X_U.ι.isOpenEmbedding.injective.injOn
  obtain ⟨W₀, hW₀, hS_sub, _⟩ :=
    j_U.exists_isAffineOpen_superset_of_isImmersion_isProjectiveOver R
      (W := ⊤) hfin_U (Set.subset_univ _)
  have : IsAffine W₀.toScheme := hW₀
  refine ⟨(W₀.ι ≫ X_U.ι).opensRange, isAffineOpen_opensRange (W₀.ι ≫ X_U.ι), ?_⟩
  intro y hy
  have hy_XU : y ∈ X_U := h_in_XU y hy
  let y₀ : X_U.toScheme := ⟨y, hy_XU⟩
  have hy₀_mem : y₀ ∈ (W₀ : Set X_U.toScheme) := hS_sub (show X_U.ι y₀ ∈ S_orb from hy)
  exact ⟨⟨y₀, hy₀_mem⟩, rfl⟩

end OrbitCover

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
