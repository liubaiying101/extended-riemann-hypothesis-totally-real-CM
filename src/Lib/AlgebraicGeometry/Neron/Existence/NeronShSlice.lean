module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLaw
import Lib.AlgebraicGeometry.Neron.Existence.NeronShSliceAux
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Special-Fibre Product Generic Point for the Néron Mapping Property

Constructs a generic point `ξ` of `(Y ⊗ S.X)_s` lying over generic points `(η, η₀)` of `Y_s`
and `S.X_s` together with an open `V_Y ∋ η` such that `ξ` specializes to `(y₀(closedPoint R), η₀)`
for every `R`-section `y₀` in `V_Y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section Slice

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-- Given generic points `η` of `Y_s` and `η₀` of `S.X_s`, constructs a generic point `ξ` of
`(Y ⊗ S.X)_s` lying over `(η, η₀)` together with an open neighbourhood `V_Y` of `η` in `Y` such
that `ξ` specializes to `(y₀(closedPoint R), η₀)` for every `R`-section `y₀` in `V_Y`. -/
theorem exists_specialFiber_product_genericPoint (S : StrictLawModelData R K A)
    {Y : Over (Spec (.of R))} [Smooth Y.hom] {η : Y.left}
    (hη : IsGenericPointOfSpecialFiber Y.hom η)
    {η₀ : S.M.W} (hη₀ : IsGenericPointOfSpecialFiber S.X.hom η₀) :
    ∃ (V_Y : Y.left.Opens) (_ : η ∈ V_Y) (ξ : (Y ⊗ S.X).left),
      IsGenericPointOfSpecialFiber (Y ⊗ S.X).hom ξ ∧
      (fst Y S.X).left ξ = η ∧ (snd Y S.X).left ξ = η₀ ∧
      ∀ (y₀ : 𝟙_ (Over (Spec (.of R))) ⟶ Y),
        y₀.left (closedPoint R) ∈ V_Y →
        ξ ⤳ pullback.lift (S.X.hom ≫ y₀.left) (𝟙 S.X.left)
          (by rw [Category.assoc, show y₀.left ≫ Y.hom = 𝟙 (Spec (.of R)) from by
            simp, Category.comp_id, Category.id_comp]) η₀ := by
  let Ys := (TauCeti.specialFiber R Y.hom).left
  let Xs := (TauCeti.specialFiber R S.X.hom).left
  let sfY := TauCeti.specialFiberι R Y.hom
  let sfX := TauCeti.specialFiberι R S.X.hom
  obtain ⟨ηs, hηs⟩ : η ∈ Set.range sfY := by rw [TauCeti.range_specialFiberι]; exact hη.1
  obtain ⟨η₀s, hη₀s⟩ : η₀ ∈ Set.range sfX := by rw [TauCeti.range_specialFiberι]; exact hη₀.1
  have hηs_gen : ∀ y : Ys, y ⤳ ηs → y = ηs := fun y hy ↦
    (TauCeti.isClosedImmersion_specialFiberι R Y.hom).isClosedEmbedding.injective
      ((hη.2 _ (hηs ▸ hy.map sfY.continuous)
        ((TauCeti.range_specialFiberι R Y.hom).subset ⟨y, rfl⟩)).trans hηs.symm)
  have : Smooth (TauCeti.specialFiber R Y.hom).hom := by
    rw [TauCeti.specialFiber_hom]; infer_instance
  obtain ⟨Os, hηsOs, hOs_aff, hOs_int⟩ :=
    exists_affine_isIntegral_mem_of_smooth (TauCeti.specialFiber R Y.hom).hom hηs_gen
  have hcl : IsClosed (sfY '' (Os : Set Ys)ᶜ) :=
    (TauCeti.isClosedImmersion_specialFiberι R Y.hom).isClosedEmbedding.isClosedMap _
      Os.isOpen.isClosed_compl
  let V_Y : Y.left.Opens := ⟨(sfY '' (Os : Set Ys)ᶜ)ᶜ, hcl.isOpen_compl⟩
  have hsfY_mem : ∀ x : Ys, sfY x ∈ V_Y ↔ x ∈ Os := fun x ↦ by
    simp only [V_Y, Opens.mem_mk, Set.mem_compl_iff, Set.mem_image]
    exact ⟨fun h ↦ by by_contra hx; exact h ⟨x, hx, rfl⟩,
      fun h ⟨x', hx', heq⟩ ↦ hx' ((TauCeti.isClosedImmersion_specialFiberι R Y.hom).isClosedEmbedding.injective heq ▸ h)⟩
  have hηVY : η ∈ V_Y := hηs ▸ (hsfY_mem ηs).mpr hηsOs
  let P := Y ⊗ S.X
  let fYs := Os.ι ≫ (TauCeti.specialFiber R Y.hom).hom
  let fXs := (TauCeti.specialFiber R S.X.hom).hom
  let P_Os : Scheme.{u} := pullback fYs fXs
  have hP_Os_ne : Nonempty P_Os := by
    obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := fYs) (g := fXs)
      ⟨ηs, hηsOs⟩ η₀s (Subsingleton.elim _ _)
    exact ⟨w⟩
  have : IrreducibleSpace P_Os :=
    irreducibleSpace_pullback_specialFiber S Y.hom hOs_aff hOs_int hP_Os_ne
  let ePs := specialFiberProdIso Y.hom S.X.hom
  let jOs : P_Os ⟶ pullback (TauCeti.specialFiber R Y.hom).hom fXs :=
    pullback.map fYs fXs (TauCeti.specialFiber R Y.hom).hom fXs Os.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) (by rw [Category.comp_id, Category.id_comp])
  have hjOs_fst : jOs ≫ pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs =
      pullback.fst fYs fXs ≫ Os.ι := by
    dsimp only [jOs]; exact pullback.lift_fst _ _ _
  have hjOs_snd : jOs ≫ pullback.snd (TauCeti.specialFiber R Y.hom).hom fXs =
      pullback.snd fYs fXs := by
    dsimp only [jOs]; rw [pullback.lift_snd, Category.comp_id]
  have hjOs_pb : IsPullback jOs (pullback.fst fYs fXs)
      (pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs) Os.ι := by
    refine ⟨⟨hjOs_fst⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
    have hcond : (s.snd ≫ fYs) = (s.fst ≫ pullback.snd _ _) ≫ fXs := by
      dsimp only [fYs]
      rw [← Category.assoc, ← s.condition, Category.assoc, Category.assoc, pullback.condition]
    refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd _ _) hcond, ?_, ?_, ?_⟩
    · change pullback.lift _ _ _ ≫ jOs = s.fst
      apply pullback.hom_ext
      · rw [Category.assoc, hjOs_fst, ← Category.assoc, pullback.lift_fst, s.condition]
      · rw [Category.assoc, hjOs_snd, pullback.lift_snd]
    · exact pullback.lift_fst _ _ _
    · intro m hm1 hm2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app] at m hm1 hm2 ⊢
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact hm2
      · rw [pullback.lift_snd, ← hjOs_snd, ← Category.assoc, hm1]
  have : IsOpenImmersion jOs :=
    MorphismProperty.of_isPullback hjOs_pb.flip (inferInstance : IsOpenImmersion Os.ι)
  let sfP : (TauCeti.specialFiber R P.hom).left ⟶ P.left := TauCeti.specialFiberι R P.hom
  let ι_POs : P_Os ⟶ P.left := jOs ≫ ePs.inv ≫ sfP
  have hι_emb : Topology.IsEmbedding ι_POs := by
    have h1 : Topology.IsEmbedding jOs.base := (jOs.isOpenEmbedding).isEmbedding
    have h2 : Topology.IsEmbedding ePs.inv.base := (Scheme.homeoOfIso ePs.symm).isEmbedding
    have h3 : Topology.IsEmbedding sfP.base :=
      (TauCeti.isClosedImmersion_specialFiberι R P.hom).isClosedEmbedding.isEmbedding
    exact (h3.comp h2).comp h1
  let ξ₀ : P_Os := genericPoint P_Os
  let ξ : P.left := ι_POs ξ₀
  have hξ₀_gen : ∀ q : P_Os, ξ₀ ⤳ q := fun q ↦ genericPoint_specializes q
  have hePs_fst : ePs.inv ≫ sfP ≫ (fst Y S.X).left =
      pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs ≫ sfY := by
    dsimp only [ePs, sfP, specialFiberProdIso]
    change (pullback.lift _ _ _) ≫ pullback.fst _ _ ≫ pullback.fst Y.hom S.X.hom = _
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hePs_snd : ePs.inv ≫ sfP ≫ (snd Y S.X).left =
      pullback.snd (TauCeti.specialFiber R Y.hom).hom fXs ≫ sfX := by
    dsimp only [ePs, sfP, specialFiberProdIso]
    change (pullback.lift _ _ _) ≫ pullback.fst _ _ ≫ pullback.snd Y.hom S.X.hom = _
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hι_fst : ι_POs ≫ (fst Y S.X).left = pullback.fst fYs fXs ≫ Os.ι ≫ sfY := by
    dsimp only [ι_POs]
    rw [Category.assoc, Category.assoc, hePs_fst, ← Category.assoc, hjOs_fst, Category.assoc]
  have hι_snd : ι_POs ≫ (snd Y S.X).left = pullback.snd fYs fXs ≫ sfX := by
    dsimp only [ι_POs]
    rw [Category.assoc, Category.assoc, hePs_snd, ← Category.assoc, hjOs_snd]
  obtain ⟨w₀, hw₀_fst, hw₀_snd⟩ := Scheme.Pullback.exists_preimage_pullback (f := fYs) (g := fXs)
    ⟨ηs, hηsOs⟩ η₀s (Subsingleton.elim _ _)
  have hfstξ : (fst Y S.X).left ξ = η := by
    have hsp : (fst Y S.X).left ξ ⤳ (fst Y S.X).left (ι_POs w₀) :=
      (hξ₀_gen w₀).map (ι_POs ≫ (fst Y S.X).left).continuous
    have hw₀ : (fst Y S.X).left (ι_POs w₀) = η := by
      have h := congrArg (fun (g : P_Os ⟶ Y.left) ↦ g w₀) hι_fst
      simp only [Scheme.Hom.comp_apply] at h
      rw [h, hw₀_fst]
      exact hηs
    rw [hw₀] at hsp
    have hmem : (fst Y S.X).left ξ ∈ Set.range sfY := by
      have h := congrArg (fun (g : P_Os ⟶ Y.left) ↦ g ξ₀) hι_fst
      simp only [Scheme.Hom.comp_apply] at h
      exact ⟨Os.ι (pullback.fst fYs fXs ξ₀), h.symm⟩
    have hhom : Y.hom ((fst Y S.X).left ξ) = closedPoint R := by
      change (fst Y S.X).left ξ ∈ Y.hom ⁻¹' {closedPoint R}
      rw [← TauCeti.range_specialFiberι]; exact hmem
    exact hη.2 _ hsp hhom
  have hsndξ : (snd Y S.X).left ξ = η₀ := by
    have hsp : (snd Y S.X).left ξ ⤳ (snd Y S.X).left (ι_POs w₀) :=
      (hξ₀_gen w₀).map (ι_POs ≫ (snd Y S.X).left).continuous
    have hw₀ : (snd Y S.X).left (ι_POs w₀) = η₀ := by
      have h := congrArg (fun (g : P_Os ⟶ S.X.left) ↦ g w₀) hι_snd
      simp only [Scheme.Hom.comp_apply] at h
      rw [h, hw₀_snd, hη₀s]
    rw [hw₀] at hsp
    have hmem : (snd Y S.X).left ξ ∈ Set.range sfX := by
      have h := congrArg (fun (g : P_Os ⟶ S.X.left) ↦ g ξ₀) hι_snd
      simp only [Scheme.Hom.comp_apply] at h
      exact ⟨pullback.snd fYs fXs ξ₀, h.symm⟩
    have hhom : S.X.hom ((snd Y S.X).left ξ) = closedPoint R := by
      change (snd Y S.X).left ξ ∈ S.X.hom ⁻¹' {closedPoint R}
      rw [← TauCeti.range_specialFiberι]; exact hmem
    exact hη₀.2 _ hsp hhom
  have hlift_POs : ∀ q : (pullback (TauCeti.specialFiber R Y.hom).hom fXs : Scheme.{u}),
      pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs q ∈ Os →
      ∃ q_Os : P_Os, jOs q_Os = q := by
    intro q hq
    let Q : Scheme.{u} := pullback (TauCeti.specialFiber R Y.hom).hom fXs
    let pt := Q.fromSpecResidueField q
    have hrange : Set.range (pt ≫ pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs) ⊆
        Set.range Os.ι := by
      rintro _ ⟨a, rfl⟩
      rw [Scheme.Hom.comp_apply]
      dsimp only [pt]
      rw [Scheme.fromSpecResidueField_apply]
      exact ⟨⟨_, hq⟩, rfl⟩
    let lOs := IsOpenImmersion.lift Os.ι
      (pt ≫ pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs) hrange
    let lPOs : Spec (Q.residueField q) ⟶ P_Os :=
      hjOs_pb.lift pt lOs (IsOpenImmersion.lift_fac _ _ _).symm
    refine ⟨lPOs default, ?_⟩
    have hfac := congrArg (fun (g : Spec (Q.residueField q) ⟶ Q) ↦ g default)
      (hjOs_pb.lift_fst pt lOs (IsOpenImmersion.lift_fac _ _ _).symm)
    simp only [Scheme.Hom.comp_apply] at hfac
    dsimp only [pt] at hfac
    rwa [Scheme.fromSpecResidueField_apply] at hfac
  have hq_fst_eq : ∀ q : (pullback (TauCeti.specialFiber R Y.hom).hom fXs : Scheme.{u}),
      sfY (pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs q) =
        (fst Y S.X).left (sfP (ePs.inv q)) := by
    intro q
    have hqP := congrArg (fun (g : (pullback (TauCeti.specialFiber R Y.hom).hom fXs : Scheme.{u}) ⟶ Y.left) ↦ g q)
      hePs_fst
    simp only [Scheme.Hom.comp_apply] at hqP
    exact hqP.symm
  have hePs_inv_hom : ∀ zs, ePs.inv (ePs.hom zs) = zs := fun zs ↦
    congrArg (fun (g : (TauCeti.specialFiber R (pullback.fst Y.hom S.X.hom ≫ Y.hom)).left ⟶
        (TauCeti.specialFiber R (pullback.fst Y.hom S.X.hom ≫ Y.hom)).left) ↦ g zs) ePs.hom_inv_id
  have hξ_gen : IsGenericPointOfSpecialFiber P.hom ξ := by
    refine ⟨?_, ?_⟩
    · change ξ ∈ P.hom ⁻¹' {closedPoint R}
      rw [← TauCeti.range_specialFiberι]
      exact ⟨(jOs ≫ ePs.inv) ξ₀, rfl⟩
    · intro z hzx hz
      obtain ⟨zs, hzs⟩ : z ∈ Set.range sfP := by rw [TauCeti.range_specialFiberι]; exact hz
      let q := ePs.hom zs
      have hsfY_eq : sfY (pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs q) =
          (fst Y S.X).left z := by
        rw [hq_fst_eq q]; dsimp only [q]; rw [hePs_inv_hom, hzs]
      have hfst_z : (fst Y S.X).left z = η := by
        refine hη.2 _ (hfstξ ▸ hzx.map (fst Y S.X).left.continuous) ?_
        exact (congrArg (fun g : P.left ⟶ Spec (.of R) ↦ g z) (Over.w (fst Y S.X))).trans hz
      have hq_Os_mem : pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs q ∈ Os := by
        rw [← hsfY_mem, hsfY_eq, hfst_z]; exact hηVY
      obtain ⟨q_Os, hq_Os⟩ := hlift_POs q hq_Os_mem
      have hz_eq : ι_POs q_Os = z := by
        dsimp only [ι_POs, q]
        rw [Scheme.Hom.comp_apply, hq_Os, Scheme.Hom.comp_apply, hePs_inv_hom, hzs]
      have hsp_Os : q_Os ⤳ ξ₀ := hι_emb.specializes_iff.mp (hz_eq ▸ hzx)
      have h_eq : q_Os = ξ₀ := (hsp_Os.antisymm (hξ₀_gen q_Os)).eq
      rw [← hz_eq, h_eq]
  refine ⟨V_Y, hηVY, ξ, hξ_gen, hfstξ, hsndξ, ?_⟩
  intro y₀ hy₀
  let w_z₀ : (S.X.hom ≫ y₀.left) ≫ Y.hom = 𝟙 S.X.left ≫ S.X.hom := by
    rw [Category.assoc, show y₀.left ≫ Y.hom = 𝟙 (Spec (.of R)) from by simp,
      Category.comp_id, Category.id_comp]
  let z₀ := pullback.lift (S.X.hom ≫ y₀.left) (𝟙 S.X.left) w_z₀ η₀
  have h1 : (fst Y S.X).left z₀ = y₀.left (closedPoint R) := by
    have hl : pullback.lift (S.X.hom ≫ y₀.left) (𝟙 S.X.left) w_z₀ ≫ (fst Y S.X).left =
        S.X.hom ≫ y₀.left := pullback.lift_fst _ _ w_z₀
    have h := congrArg (fun (g : S.X.left ⟶ Y.left) ↦ g η₀) hl
    simp only [Scheme.Hom.comp_apply] at h
    change (fst Y S.X).left z₀ = y₀.left (S.X.hom η₀) at h
    rw [h, hη₀.1]
  have hz₀_hom : P.hom z₀ = closedPoint R := by
    have hP : P.hom z₀ = ((fst Y S.X).left ≫ Y.hom) z₀ :=
      congrArg (fun g : P.left ⟶ Spec (.of R) ↦ g z₀) (Over.w (fst Y S.X)).symm
    rw [hP, Scheme.Hom.comp_apply, h1]
    have hw : y₀.left ≫ Y.hom = 𝟙 (Spec (.of R)) := by simp
    have h := congrArg (fun (g : Spec (.of R) ⟶ Spec (.of R)) ↦ g (closedPoint R)) hw
    exact (Scheme.Hom.comp_apply y₀.left Y.hom (closedPoint R)).symm.trans h
  obtain ⟨zs₀, hzs₀⟩ : z₀ ∈ Set.range sfP := by rw [TauCeti.range_specialFiberι]; exact hz₀_hom
  let q₀ := ePs.hom zs₀
  have hq₀_mem : pullback.fst (TauCeti.specialFiber R Y.hom).hom fXs q₀ ∈ Os := by
    rw [← hsfY_mem, hq_fst_eq q₀]
    have hq' : sfP (ePs.inv q₀) = z₀ := by dsimp only [q₀]; rw [hePs_inv_hom, hzs₀]
    rw [hq', h1]; exact hy₀
  obtain ⟨q₀_Os, hq₀_Os⟩ := hlift_POs q₀ hq₀_mem
  have hz₀_eq : ι_POs q₀_Os = z₀ := by
    dsimp only [ι_POs, q₀]
    rw [Scheme.Hom.comp_apply, hq₀_Os, Scheme.Hom.comp_apply, hePs_inv_hom, hzs₀]
  change ξ ⤳ z₀
  rw [← hz₀_eq]
  exact (hξ₀_gen q₀_Os).map ι_POs.continuous

end Slice

end Lib.AlgebraicGeometry.Neron.Existence
