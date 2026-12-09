module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientGlue
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.MaximalAffineSubgroup
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Global Quotient Group `Q = G / H` and Maximality Quotient Property (`GroupQuotient`)

Combines the glued quotient scheme `exists_quotientGlue_scheme` with fpqc descent of group
structure and separatedness (`quotient_properties`), fppf torsor packaging, kernel identification
`Limits.kernel (Grp.ofHom π) ≅ Grp.mk H`, and the maximality quotient property
`no_nontrivial_affine_closedSubgroup_quotient` for `H = L_max`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma quotient_kernel_iso {K : Type} [Field K]
    {G H Q : Over (Spec (.of K))} [GrpObj G] [GrpObj H] [GrpObj Q] (i : H ⟶ G) [IsMonHom i]
    (π : G ⟶ Q) [IsMonHom π] (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π)
    (hiso : IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv))) :
    ∃ e : Limits.kernel (Grp.ofHom π) ≅ Grp.mk H,
      e.inv.hom.hom ≫ (Limits.kernel.ι (Grp.ofHom π)).hom.hom = i := by
  let φ := pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv)
  have hφ1 : inv φ ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left = pullback.fst π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have hφ2 : inv φ ≫ (snd H G).left = pullback.snd π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  have hi_act : lift (𝟙 H) (toUnit H ≫ η[G]) ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] = i := by
    rw [← Category.assoc, show lift (𝟙 H) (toUnit H ≫ η[G]) ≫ (i ⊗ₘ 𝟙 G) = lift i (toUnit H ≫ η[G]) by
      apply CartesianMonoidalCategory.hom_ext <;> simp, ← Hom.mul_def]; exact mul_one i
  have hiπ : i ≫ π = toUnit H ≫ η[Q] := by rw [← hi_act, Category.assoc, hinv, ← Category.assoc, lift_snd, Category.assoc, IsMonHom.one_hom]
  let mkM (c : PullbackCone π η[Q]) := pullback.lift c.fst.left (c.snd ≫ η[G]).left (by
    have hc : c.fst.left ≫ π.left = (c.snd ≫ η[Q]).left := by rw [← Over.comp_left, c.condition]
    rw [hc, ← Over.comp_left, Category.assoc, IsMonHom.one_hom]) ≫ inv φ
  have hm1 (c : PullbackCone π η[Q]) : mkM c ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left = c.fst.left := by rw [Category.assoc, hφ1, pullback.lift_fst]
  have hm2 (c : PullbackCone π η[Q]) : mkM c ≫ (snd H G).left = (c.snd ≫ η[G]).left := by rw [Category.assoc, hφ2, pullback.lift_snd]
  have hpb : IsPullback i (toUnit H) π η[Q] := IsPullback.of_isLimit' ⟨hiπ⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ Over.homMk (mkM c ≫ (fst H G).left) (by rw [Category.assoc, Over.w (fst H G), ← Over.w (snd H G), ← Category.assoc, hm2 c, Over.w]))
    (fun c ↦ Over.OverMorphism.ext <| by
      let h_o : c.pt ⟶ H := Over.homMk (mkM c ≫ (fst H G).left) (by rw [Category.assoc, Over.w (fst H G), ← Over.w (snd H G), ← Category.assoc, hm2 c, Over.w])
      let m_o : c.pt ⟶ H ⊗ G := Over.homMk (mkM c) (by rw [← Over.w (snd H G), ← Category.assoc, hm2 c, Over.w])
      have hm_eq : lift h_o (c.snd ≫ η[G]) = m_o := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]; ext1; rfl
        · rw [lift_snd]; ext1; exact (hm2 c).symm
      have h1 : (h_o ≫ i) * (c.snd ≫ η[G]) = m_o ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] := by
        rw [← hm_eq, ← Category.assoc, show lift h_o (c.snd ≫ η[G]) ≫ (i ⊗ₘ 𝟙 G) = lift (h_o ≫ i) (c.snd ≫ η[G]) by
          apply CartesianMonoidalCategory.hom_ext <;> simp, ← Hom.mul_def]
      have h2 : h_o ≫ i = (h_o ≫ i) * (c.snd ≫ η[G]) := by
        rw [show c.snd ≫ η[G] = toUnit c.pt ≫ η[G] from congrArg (· ≫ _) (toUnit_unique _ _), ← Hom.one_def]; exact (mul_one _).symm
      exact (congrArg CommaMorphism.left (h2.trans h1)).trans (hm1 c))
    (fun _ ↦ toUnit_unique _ _)
    (fun c k hk _ ↦ Over.OverMorphism.ext <| by
      have hk1 : (lift k (c.snd ≫ η[G])).left ≫ φ = pullback.lift c.fst.left (c.snd ≫ η[G]).left (by
          have hc : c.fst.left ≫ π.left = (c.snd ≫ η[Q]).left := by rw [← Over.comp_left, c.condition]
          rw [hc, ← Over.comp_left, Category.assoc, IsMonHom.one_hom]) := by
        apply pullback.hom_ext
        · simp only [Category.assoc, φ, pullback.lift_fst, ← Over.comp_left, ← hk]
          congr 1; rw [tensorHom_mul, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc,
            Category.comp_id, show c.snd ≫ η[G] = toUnit c.pt ≫ η[G] from congrArg (· ≫ _) (toUnit_unique _ _), ← Hom.one_def, mul_one]
        · simp [φ]
      have hk2 : (lift k (c.snd ≫ η[G])).left = mkM c := (IsIso.eq_comp_inv φ).mpr hk1
      rw [show k.left = (lift k (c.snd ≫ η[G])).left ≫ (fst H G).left by rw [← Over.comp_left, lift_fst], hk2]; rfl)
  let e₀ := (IsPullback.isoIsPullback _ _ hpb (TauCeti.GroupScheme.isPullback_kernel_hom (Grp.ofHom π))).symm
  have he_inv : e₀.inv ≫ (Limits.kernel.ι (Grp.ofHom π)).hom.hom = i :=
    IsPullback.isoIsPullback_hom_fst _ _ hpb (TauCeti.GroupScheme.isPullback_kernel_hom (Grp.ofHom π))
  have : IsMonHom e₀.inv :=
    { one_hom := (cancel_mono (Limits.kernel.ι (Grp.ofHom π)).hom.hom).1 (by rw [Category.assoc, he_inv, IsMonHom.one_hom, IsMonHom.one_hom])
      mul_hom := (cancel_mono (Limits.kernel.ι (Grp.ofHom π)).hom.hom).1 (by
        rw [Category.assoc, he_inv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, he_inv]) }
  have : IsMonHom e₀.hom := by
    rw [show e₀.hom = inv e₀.inv from (IsIso.inv_eq_of_hom_inv_id e₀.inv_hom_id).symm]; exact inferInstanceAs (IsMonHom (asIso e₀.inv).inv)
  exact ⟨{ hom := Grp.ofHom e₀.hom, inv := Grp.ofHom e₀.inv, hom_inv_id := by ext1; exact e₀.hom_inv_id
           inv_hom_id := by ext1; exact e₀.inv_hom_id }, he_inv⟩

private lemma connectedSpace_of_open_surjective_connectedFibers {X Y : Scheme} (f : X ⟶ Y)
    (hf_open : IsOpenMap f) (hf_surj : Surjective f) [ConnectedSpace Y]
    (hf_fib : ∀ y : Y, ConnectedSpace (f.fiber y)) : ConnectedSpace X := by
  have : Nonempty Y := inferInstance; have : Nonempty X := by obtain ⟨y⟩ := ‹Nonempty Y›; exact ⟨(hf_surj.surj y).choose⟩
  refine connectedSpace_iff_clopen.mpr ⟨‹_›, fun U hU ↦ ?_⟩
  let OU := f '' U; let OV := f '' Uᶜ
  have hcov : OU ∪ OV = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := hf_surj.surj y; by_cases hx : x ∈ U <;> [exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, rfl⟩]
  have hdisj : Disjoint OU OV := Set.disjoint_left.mpr fun y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ ↦ by
    have hconn : _root_.IsConnected (f ⁻¹' {y}) := by
      rw [← f.range_fiberι, ← Set.image_univ]; exact isConnected_univ.image _ (f.fiberι y).continuous.continuousOn
    obtain hsub | hsub := hconn.isPreconnected.subset_or_subset hU.isOpen hU.isClosed.isOpen_compl disjoint_compl_right (by simp)
    exacts [hx₂ (hsub hy₂), hsub hy₁ hx₁]
  have hOU_clopen : IsClopen OU := ⟨by
    rw [show OU = OVᶜ by ext y; exact ⟨fun hy hyc ↦ Set.disjoint_left.mp hdisj hy hyc,
      fun hy ↦ (Set.eq_univ_iff_forall.mp hcov y).resolve_right hy⟩]
    exact IsOpen.isClosed_compl (hf_open _ hU.isClosed.isOpen_compl), hf_open _ hU.isOpen⟩
  rcases isClopen_iff.mp hOU_clopen with h0 | h1
  · left; ext x; exact ⟨fun hx ↦ (h0.subset ⟨x, hx, rfl⟩).elim, False.elim⟩
  · right; ext x; simp only [Set.mem_univ, iff_true]; by_contra hx; exact Set.disjoint_left.mp hdisj (h1 ▸ Set.mem_univ (f x)) ⟨x, hx, rfl⟩

private lemma torsor_fiber_connected_and_smooth {K : Type} [Field K]
    (H : Over (Spec (.of K))) [GrpObj H] [Smooth H.hom] [GeometricallyConnected H.hom] [LocallyOfFiniteType H.hom]
    {A_left : Scheme} (qA : A_left ⟶ Spec (.of K))
    (H_A : Grp (Over A_left)) {fH : H_A.X.left ⟶ H.left} (hH_pb : IsPullback fH H_A.X.hom H.hom qA)
    (X_A : Over A_left) [ModObj H_A.X X_A] [LocallyOfFiniteType X_A.hom]
    (h_torsor : (Scheme.fppfTopology.over A_left).IsTorsor H_A X_A) :
    (∀ a : A_left, ConnectedSpace (X_A.hom.fiber a)) ∧ Smooth X_A.hom := by
  have : Smooth H_A.X.hom := MorphismProperty.of_isPullback hH_pb ‹_›
  have : Flat H_A.X.hom := inferInstance; have : LocallyOfFinitePresentation H_A.X.hom := inferInstance
  have : Flat X_A.hom := TauCeti.GroupScheme.flat_of_isTorsor h_torsor
  have : LocallyOfFinitePresentation X_A.hom := TauCeti.GroupScheme.locallyOfFinitePresentation_of_isTorsor h_torsor
  have hfib : ∀ a : A_left, ConnectedSpace (X_A.hom.fiber a) ∧ Smooth (X_A.hom.fiberToSpecResidueField a) := fun a ↦ by
    let k_a := A_left.residueField a; let M := AlgebraicClosure k_a
    let f_M : Spec (.of M) ⟶ Spec k_a := Spec.map (CommRingCat.ofHom (algebraMap k_a M))
    let p_M : Spec (.of M) ⟶ A_left := f_M ≫ A_left.fromSpecResidueField a
    let F_M := (Over.pullback p_M).obj X_A; let H_M := (Over.pullback p_M).mapGrp.obj H_A
    let _ : ModObj H_M.X F_M := (Over.pullback p_M).modObjObj H_A.X X_A
    have ht_M := TauCeti.GroupScheme.isTorsor_pullback_obj p_M h_torsor
    have : Surjective F_M.hom := TauCeti.GroupScheme.surjective_of_isTorsor ht_M
    have : LocallyOfFiniteType F_M.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback X_A.hom p_M) ‹_›
    obtain ⟨pt⟩ := (‹Surjective F_M.hom›.surj (IsLocalRing.closedPoint M))
    obtain ⟨s, hs, _⟩ := IsLocallyClosed.exists_rationalPoint_mem isOpen_univ.isLocallyClosed F_M.hom ⟨pt, trivial⟩
    let s₀ : 𝟙_ (Over (Spec (.of M))) ⟶ F_M := Over.homMk s (by simpa [Over.tensorUnit_hom] using hs)
    have := ht_M.isIso_leftSMul; have := TauCeti.isIso_lift_smul_snd_of_isIso_leftSMul (G := H_M.X) (X := F_M) s₀
    let e_iso : H_M.X ≅ F_M := (ρ_ H_M.X).symm ≪≫ asIso (lift (fst H_M.X (𝟙_ _) • (snd H_M.X (𝟙_ _) ≫ s₀)) (snd H_M.X (𝟙_ _))) ≪≫ (ρ_ F_M)
    have hHM_pb : IsPullback (pullback.fst H_A.X.hom p_M ≫ fH) H_M.X.hom H.hom (p_M ≫ qA) := (IsPullback.of_hasPullback H_A.X.hom p_M).paste_horiz hH_pb
    have : ConnectedSpace H_M.X.left := GeometricallyConnected.geometrically_connectedSpace _ _ _ hHM_pb
    have : IsIso e_iso.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e_iso).hom)
    have : ConnectedSpace F_M.left := e_iso.hom.left.homeomorph.connectedSpace_iff.mp ‹_›
    let isoF := pullbackLeftPullbackSndIso X_A.hom (A_left.fromSpecResidueField a) f_M
    let eF : F_M.left ≅ pullback (X_A.hom.fiberToSpecResidueField a) f_M := isoF.symm
    have : Surjective f_M := ⟨fun y ↦ ⟨default, Subsingleton.elim _ y⟩⟩
    have : Surjective (eF.hom ≫ pullback.fst (X_A.hom.fiberToSpecResidueField a) f_M) := inferInstance
    have hconn : ConnectedSpace (X_A.hom.fiber a) := (eF.hom ≫ pullback.fst _ _).surjective.connectedSpace (eF.hom ≫ pullback.fst _ _).continuous
    have : Smooth H_M.X.hom := MorphismProperty.of_isPullback hHM_pb ‹_›
    have : IsIso e_iso.symm.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e_iso.symm).hom)
    have : Smooth F_M.hom := by rw [← Over.w e_iso.symm.hom]; infer_instance
    have : Smooth (eF.hom ≫ pullback.snd (X_A.hom.fiberToSpecResidueField a) f_M) := by
      rw [show eF.hom ≫ pullback.snd _ _ = F_M.hom from (Iso.inv_comp_eq isoF).mpr (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm]; exact ‹_›
    have hsm_pb : Smooth (pullback.snd (X_A.hom.fiberToSpecResidueField a) f_M) := by
      rw [← Category.id_comp (pullback.snd _ _), ← eF.inv_hom_id, Category.assoc]; infer_instance
    exact ⟨hconn, MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm_pb⟩
  exact ⟨fun a ↦ (hfib a).1, Smooth.of_smooth_fiberToSpecResidueField X_A.hom fun a ↦ (hfib a).2⟩

/-- **Global `H`-Torsor Quotient Group Existence (`Q = G / H`).** -/
theorem exists_quotientGroup {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (Q : Over (Spec (.of K))) (_ : GrpObj Q) (_ : IsCommMonObj Q)
      (_ : Smooth Q.hom) (_ : GeometricallyConnected Q.hom) (_ : LocallyOfFiniteType Q.hom)
      (_ : QuasiCompact Q.hom) (_ : IsSeparated Q.hom) (π : G ⟶ Q) (_ : IsMonHom π),
      Flat π.left ∧ Surjective π.left ∧ QuasiCompact π.left ∧
      (∃ e : Limits.kernel (Grp.ofHom π) ≅ Grp.mk H,
        e.inv.hom.hom ≫ (Limits.kernel.ι (Grp.ofHom π)).hom.hom = i) ∧
      ∃ (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π),
        IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left
          (congrArg CommaMorphism.left hinv)) ∧
        ∃ (_ : ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)).X (Over.mk π.left)),
          (Scheme.fppfTopology.over Q.left).IsTorsor
            ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)) (Over.mk π.left) := by
  obtain ⟨Q, hQ_sm, hQ_lft, π, hπ_flat, hπ_surj, hπ_qc, hπ_lfp, hinv, hiso⟩ :=
    exists_quotientGlue_scheme G H i
  obtain ⟨hQ_qc, hQ_gc, hQ_sep, ⟨grpQ, hcommQ, hmonπ⟩⟩ := quotient_properties i π hinv hiso
  obtain ⟨e, he⟩ := quotient_kernel_iso i π hinv hiso
  obtain ⟨modQ, htorsorQ⟩ := isTorsor_quotient_of_isIso_pullbackLift i π hinv hiso
  exact ⟨Q, grpQ, hcommQ, hQ_sm, hQ_gc, hQ_lft, hQ_qc, hQ_sep, π, hmonπ, hπ_flat, hπ_surj, hπ_qc,
    ⟨e, he⟩, hinv, hiso, modQ, htorsorQ⟩

/-- **Maximality Quotient Property.** If `H` is the maximal smooth connected affine closed
subgroup of `G`, then the quotient `Q = G / H` has no nontrivial smooth connected affine closed
subgroups. -/
theorem no_nontrivial_affine_closedSubgroup_quotient {K : Type} [Field K] [IsAlgClosed K]
    (G H Q : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [IsAffine H.left] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left]
    (hmax : ∀ (H' : Over (Spec (.of K))) [GrpObj H'] [IsAffine H'.left] [Smooth H'.hom]
      [GeometricallyConnected H'.hom] [LocallyOfFiniteType H'.hom]
      (j' : H' ⟶ G) [IsMonHom j'] [IsClosedImmersion j'.left],
      ∃! h : H' ⟶ H, IsMonHom h ∧ h ≫ i = j')
    [GrpObj Q] [Smooth Q.hom] [LocallyOfFiniteType Q.hom] [IsSeparated Q.hom]
    (π : G ⟶ Q) [IsMonHom π] [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π)
    (hiso : IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left
      (congrArg CommaMorphism.left hinv)))
    (A : Over (Spec (.of K))) [GrpObj A] [IsAffine A.left] [Smooth A.hom]
    [GeometricallyConnected A.hom] [LocallyOfFiniteType A.hom]
    (j : A ⟶ Q) [IsMonHom j] [IsClosedImmersion j.left] :
    topologicalKrullDim A.left = 0 := by
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have : LocallyOfFiniteType (π.left ≫ Q.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType π.left := locallyOfFiniteType_of_comp π.left Q.hom
  have : LocallyOfFinitePresentation π.left := inferInstance
  let P_grp := Limits.pullback (Grp.ofHom j) (Grp.ofHom π); let P := P_grp.X
  let p₁ : P ⟶ A := (Limits.pullback.fst (Grp.ofHom j) (Grp.ofHom π)).hom.hom
  let p₂ : P ⟶ G := (Limits.pullback.snd (Grp.ofHom j) (Grp.ofHom π)).hom.hom
  have hpb_over : IsPullback p₁ p₂ j π := (IsPullback.of_hasPullback (Grp.ofHom j) (Grp.ofHom π)).map (Grp.forget _)
  have hpb_left : IsPullback p₁.left p₂.left j.left π.left := hpb_over.map (Over.forget _)
  have : IsClosedImmersion p₂.left := MorphismProperty.of_isPullback hpb_left inferInstance
  have : Flat p₁.left := MorphismProperty.of_isPullback hpb_left.flip inferInstance
  have : Surjective p₁.left := MorphismProperty.of_isPullback hpb_left.flip inferInstance
  have : LocallyOfFinitePresentation p₁.left := MorphismProperty.of_isPullback hpb_left.flip inferInstance
  have : LocallyOfFiniteType P.hom := by rw [← Over.w p₁]; exact locallyOfFiniteType_comp p₁.left A.hom
  obtain ⟨modQ, htQ⟩ := isTorsor_quotient_of_isIso_pullbackLift i π hinv hiso
  let X_A := (Over.pullback j.left).obj (Over.mk π.left)
  let H_QA := (Over.pullback j.left).mapGrp.obj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H))
  let _ : ModObj H_QA.X X_A := (Over.pullback j.left).modObjObj _ _
  have ht_A := TauCeti.GroupScheme.isTorsor_pullback_obj j.left htQ
  have hH_pb_Q : IsPullback (pullback.fst H.hom Q.hom) ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)).X.hom
    H.hom Q.hom := IsPullback.of_hasPullback H.hom Q.hom
  have hH_pb_A : IsPullback (pullback.fst _ j.left ≫ pullback.fst H.hom Q.hom) H_QA.X.hom H.hom A.hom := by
    rw [← Over.w j]; exact (IsPullback.of_hasPullback _ j.left).paste_horiz hH_pb_Q
  have : IsAffine (Spec (.of K)) := isAffine_Spec _
  have : IsAffineHom H.hom := inferInstance
  have : IsAffineHom H_QA.X.hom := MorphismProperty.of_isPullback hH_pb_A inferInstance
  have : IsAffineHom X_A.hom := TauCeti.GroupScheme.isAffineHom_of_isTorsor ht_A
  have : LocallyOfFiniteType X_A.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π.left j.left) inferInstance
  obtain ⟨hfib_conn, hXA_sm⟩ := torsor_fiber_connected_and_smooth H A.hom H_QA hH_pb_A X_A ht_A
  have hpb_XA := IsPullback.of_hasPullback π.left j.left
  let eP := hpb_left.flip.isoIsPullback _ _ hpb_XA
  have heP : eP.hom ≫ X_A.hom = p₁.left := hpb_left.flip.isoIsPullback_hom_snd _ _ hpb_XA
  have : IsAffineHom p₁.left := by rw [← heP]; exact inferInstance
  have : IsAffine P.left := isAffine_of_isAffineHom p₁.left
  have : Smooth p₁.left := by rw [← heP]; exact inferInstance
  have : Smooth P.hom := by rw [← Over.w p₁]; infer_instance
  have hP_fib : ∀ a : A.left, ConnectedSpace (p₁.left.fiber a) := fun a ↦ by
    let e_fib : pullback p₁.left (A.left.fromSpecResidueField a) ≅
        pullback X_A.hom (A.left.fromSpecResidueField a) :=
      { hom := pullback.map _ _ _ _ eP.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, heP]) (by simp)
        inv := pullback.map _ _ _ _ eP.inv (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← heP, Iso.inv_hom_id_assoc]) (by simp)
        hom_inv_id := pullback.hom_ext (by simp) (by simp)
        inv_hom_id := pullback.hom_ext (by simp) (by simp) }
    exact e_fib.symm.hom.homeomorph.connectedSpace_iff.mp (hfib_conn a)
  have : ConnectedSpace A.left := GeometricallyConnected.connectedSpace_of_subsingleton (f := A.hom)
  have : ConnectedSpace P.left := connectedSpace_of_open_surjective_connectedFibers p₁.left p₁.left.isOpenMap inferInstance hP_fib
  have : GeometricallyConnected P.hom := TauCeti.geometricallyConnected_of_section (s := η[P].left) (by rw [Over.w, Over.tensorUnit_hom])
  obtain ⟨h, ⟨_, hh⟩, _⟩ := hmax P p₂
  have hiπ : i ≫ π = toUnit H ≫ η[Q] := by
    have h1 : lift (𝟙 H) (toUnit H ≫ η[G]) ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] = i := by
      rw [← Category.assoc, show lift (𝟙 H) (toUnit H ≫ η[G]) ≫ (i ⊗ₘ 𝟙 G) = lift i (toUnit H ≫ η[G]) by
        apply CartesianMonoidalCategory.hom_ext <;> simp, ← Hom.mul_def]; exact mul_one i
    rw [← h1, Category.assoc, hinv, ← Category.assoc, lift_snd, Category.assoc, IsMonHom.one_hom]
  have : Mono j := Over.mono_of_mono_left j
  have hp1_eq : p₁ = toUnit P ≫ η[A] := (cancel_mono j).1 (by
    rw [hpb_over.w, ← hh, Category.assoc, hiπ, ← Category.assoc, toUnit_unique (h ≫ toUnit H) (toUnit P),
      ← IsMonHom.one_hom j, Category.assoc])
  have hη_surj : Surjective η[A].left := by
    have : Surjective (toUnit P ≫ η[A]).left := by rw [← hp1_eq]; infer_instance
    exact Surjective.of_comp (toUnit P).left η[A].left
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left := by rw [Over.tensorUnit_left]; infer_instance
  have : Subsingleton A.left := ⟨fun x y ↦ by obtain ⟨x', rfl⟩ := hη_surj.surj x; obtain ⟨y', rfl⟩ := hη_surj.surj y; rw [Subsingleton.elim x' y']⟩
  have : PreirreducibleSpace A.left :=
    ⟨fun _ _ _ _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦ ⟨x, trivial, hx, Subsingleton.elim x y ▸ hy⟩⟩
  have : IrreducibleSpace A.left := ⟨inferInstance⟩
  exact TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr ‹_›

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
