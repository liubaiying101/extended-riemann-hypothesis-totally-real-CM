module

public import Lib.Shimura.ThetaModuli.FlatClosure
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Stalk Base-Change Closure and Smooth-Locus Transfer

For a reduced locally Noetherian scheme `S` with a single dense complex point `η₀` and a projective
reduced closure `z : A ⟶ S` of points over `η₀`:
1. At any `p : S`, the stalk `Spec 𝒪_{S, p}` is reduced and locally Noetherian with a unique lift
   `η_p` of `η₀` forming a single-point dense family.
2. At any field-valued point `t : Spec k ⟶ S` over `p` where ideals are cut out (`IsCutOutAt`),
   the base change `pullback z (S.fromSpecStalk p)` is reduced, flat over `Spec 𝒪_{S, p}`, has
   reduced fibre over `t`, and its lifts of the points over `η₀` are globally and fibrewise
   separating.
3. Smoothness of `pullback.snd z (S.fromSpecStalk p)` implies every point of `z ⁻¹' {p}` lies in
   `z.smoothLocus`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Over
open New New.LineBundle New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

theorem exists_unique_stalk_lift_of_single_dense {S : Scheme.{0}} [IsReduced S]
    [IsLocallyNoetherian S] {η₀ : Spec (CommRingCat.of ℂ) ⟶ S}
    (hη : IsDenseFamily fun _ : Unit ↦ η₀) (p : S) :
    ∃ ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ,
      Spec.map ψ ≫ S.fromSpecStalk p = η₀ ∧
      (∀ ψ' : S.presheaf.stalk p ⟶ CommRingCat.of ℂ,
        Spec.map ψ' ≫ S.fromSpecStalk p = η₀ → ψ' = ψ) ∧
      IsReduced (Spec (S.presheaf.stalk p)) ∧
      IsLocallyNoetherian (Spec (S.presheaf.stalk p)) ∧
      IsDenseFamily (fun _ : Unit ↦ Spec.map ψ) := by
  have h_spec : η₀ (IsLocalRing.closedPoint ℂ) ⤳ p := by
    simpa [← Set.iUnion_singleton_eq_range, ← specializes_iff_mem_closure] using hη p
  let ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ :=
    S.presheaf.stalkSpecializes h_spec ≫ Scheme.stalkClosedPointTo η₀
  have hψ : Spec.map ψ ≫ S.fromSpecStalk p = η₀ :=
    New.comp_fromSpecStalk_of_specializes η₀ h_spec
  have hψ_uniq (ψ' : S.presheaf.stalk p ⟶ CommRingCat.of ℂ)
      (hψ' : Spec.map ψ' ≫ S.fromSpecStalk p = η₀) : ψ' = ψ :=
    Spec.map_injective (by rw [← cancel_mono (S.fromSpecStalk p), hψ', hψ])
  have hψ_inj : Function.Injective ψ.hom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    refine stalk_eq_zero_of_dense hη a fun ⟨(), ψ', hψ'⟩ ↦ ?_
    simpa [hψ_uniq ψ' hψ'] using ha
  have h_red : IsReduced (Spec (S.presheaf.stalk p)) := (affine_isReduced_iff _).mpr inferInstance
  have h_noeth : IsLocallyNoetherian (Spec (S.presheaf.stalk p)) := inferInstance
  have h_dense : IsDenseFamily (fun _ : Unit ↦ Spec.map ψ) := by
    intro x
    let pt : PrimeSpectrum (S.presheaf.stalk p) := Spec.map ψ (IsLocalRing.closedPoint ℂ)
    have h_bot : pt.asIdeal = ⊥ := by
      change Ideal.comap ψ.hom (IsLocalRing.closedPoint ℂ).asIdeal = ⊥
      rw [Subsingleton.elim (IsLocalRing.closedPoint ℂ) (⊥ : PrimeSpectrum ℂ),
        PrimeSpectrum.asIdeal_bot, Ideal.comap_bot_of_injective ψ.hom hψ_inj]
    have h_cl : (x : PrimeSpectrum (S.presheaf.stalk p)) ∈
        closure ({pt} : Set (PrimeSpectrum (S.presheaf.stalk p))) := by
      rw [PrimeSpectrum.closure_singleton, h_bot, PrimeSpectrum.zeroLocus_bot]
      trivial
    rw [Set.range_const]
    exact h_cl
  exact ⟨ψ, hψ, hψ_uniq, h_red, h_noeth, h_dense⟩

theorem isFlatClosure_pullback_stalk_of_isCutOutAt {J W I : Type} [Finite J]
    {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    {r i : ℕ} {σ : ℕ → ℕ} {η₀ : Spec (CommRingCat.of ℂ) ⟶ S}
    (hη : IsDenseFamily fun _ : Unit ↦ η₀)
    {P : I → LineBundle S J} (hP : ∀ a : I, (P a).IsLinearSystem) (hr : 1 < r)
    (h_deg : IsCutDegree J i r σ) {θ : W → J → ℂ}
    (h_fib : IsCutOutAt r i σ P η₀ (Set.range θ))
    {A : Scheme.{0}} [IsReduced A] {z : A ⟶ S} {N : LineBundle A J}
    (h_emb : N.IsProjEmbedding z) {x₀ : W → (Spec (CommRingCat.of ℂ) ⟶ A)}
    (hx₀_dense : IsDenseFamily x₀) (h_over : ∀ v : W, x₀ v ≫ z = η₀)
    (h_coords : ∀ v : W, N.IsHomogeneousCoords (x₀ v) (θ v))
    {k : Type} [Field k] [IsAlgClosed k] {t : Spec (CommRingCat.of k) ⟶ S}
    {Z : Set (J → k)} (hZ : IsCutOutAt r i σ P t Z)
    {ψ : S.presheaf.stalk (t (IsLocalRing.closedPoint k)) ⟶ CommRingCat.of ℂ}
    (hψ : Spec.map ψ ≫ S.fromSpecStalk (t (IsLocalRing.closedPoint k)) = η₀) :
    let p : S := t (IsLocalRing.closedPoint k)
    let s : Spec (S.presheaf.stalk p) ⟶ S := S.fromSpecStalk p
    let A_p : Over (Spec (S.presheaf.stalk p)) := Over.mk (pullback.snd z s)
    let N_p : LineBundle A_p.left J := N.pull (pullback.fst z s)
    let e_p : Unit → W → (Over.mk (Spec.map ψ) ⟶ A_p) :=
      fun _ v ↦ Over.homMk (pullback.lift (x₀ v) (Spec.map ψ) ((h_over v).trans hψ.symm))
        (pullback.lift_snd _ _ _)
    IsFlatClosure (fun _ : Unit ↦ θ) N_p e_p := by
  dsimp only
  let p : S := t (IsLocalRing.closedPoint k)
  let s : Spec (S.presheaf.stalk p) ⟶ S := S.fromSpecStalk p
  let A_p : Over (Spec (S.presheaf.stalk p)) := Over.mk (pullback.snd z s)
  let N_p : LineBundle A_p.left J := N.pull (pullback.fst z s)
  let e_p : Unit → W → (Over.mk (Spec.map ψ) ⟶ A_p) :=
    fun _ v ↦ Over.homMk (pullback.lift (x₀ v) (Spec.map ψ) ((h_over v).trans hψ.symm))
      (pullback.lift_snd _ _ _)
  have h_chart {R : CommRingCat} (b : Spec R ⟶ S) (c : J) :
      ∃ u, IsChartPresentation (N.pull (pullback.fst z b)) (pullback.snd z b) c u := by
    obtain ⟨h_aff, u, h_surj, h_snd, h_ev⟩ :=
      (h_emb.of_isPullback (.of_hasPullback z b)).exists_affine_chart c
    exact ⟨u, h_aff, h_surj, h_snd, h_ev⟩
  choose u hu using @h_chart
  have hx₀' : IsDenseFamily fun w : Unit × W ↦ x₀ w.2 :=
    hx₀_dense.mono (by rintro _ ⟨v, rfl⟩; exact ⟨((), v), rfl⟩)
  have h_fibre {k' : Type} [Field k'] {t' : Spec (.of k') ⟶ S} {Z' : Set (J → k')}
      (hZ' : IsCutOutAt r i σ P t' Z') :
      Flat (pullback.snd z (S.fromSpecStalk (t' (IsLocalRing.closedPoint k')))) ∧
        ∀ c : J, ⨅ v ∈ {v ∈ Z' | v c ≠ 0}, RingHom.ker (MvPolynomial.eval (v · / v c)) =
          RingHom.ker (u t' c) :=
    flat_snd_and_iInf_ker_eq_of_isCutOutAt (j := id) (η := fun _ : Unit ↦ η₀)
      hη hP hr h_deg (fun _ ↦ h_fib) hx₀' (fun w ↦ h_over w.2) (fun w ↦ h_coords w.2) hu hZ'
  have h_reduced {k' : Type} [Field k'] {t' : Spec (.of k') ⟶ S} {Z' : Set (J → k')}
      (hZ' : IsCutOutAt r i σ P t' Z') : IsReduced (pullback z t') := by
    obtain ⟨-, h_ker⟩ := h_fibre hZ'
    refine isReduced_of_isChartPresentation (hu t') fun c ↦ ?_
    rw [← h_ker c]
    exact Ideal.isRadical_iInf _ fun v ↦ Ideal.isRadical_iInf _ fun _ ↦
      (RingHom.ker_isPrime _).isRadical
  refine {
    isProjEmbedding := h_emb.of_isPullback (.of_hasPullback z s)
    flat := (h_fibre hZ).1
    isHomogeneousCoords := fun _ v ↦ by
      rw [IsHomogeneousCoords.pull_iff]
      simpa [e_p] using h_coords v
    isSeparatingFamily_fibre := fun _ ↦ ?_
    allSpecializeTo_isReduced := fun q' ↦ ?_
    isSeparatingFamily := ?_
  }
  · let e_iso : pullback A_p.hom (Spec.map ψ) ≅ pullback z η₀ := by
      dsimp only [A_p]
      exact pullbackLeftPullbackSndIso z s (Spec.map ψ) ≪≫ pullback.congrHom rfl hψ
    have h_red_fib : IsReduced (pullback z η₀) := h_reduced h_fib
    have h_dense_fib : IsDenseFamily fun v : W ↦
        pullback.lift (x₀ v) (𝟙 (Spec (CommRingCat.of ℂ)))
          ((h_over v).trans (Category.id_comp η₀).symm) := by
      refine isDenseFamily_of_isChartPresentation (hu η₀)
        (fun v ↦ pullback.lift_snd _ _ _) (fun v ↦ ?_) fun c ↦ ((h_fibre h_fib).2 c).le
      rw [IsHomogeneousCoords.pull_iff, pullback.lift_fst]
      exact h_coords v
    refine ⟨isReduced_of_isOpenImmersion e_iso.hom, ?_⟩
    have h_comp (v : W) : pullback.lift (e_p () v).left (𝟙 (Spec (CommRingCat.of ℂ))) (e_p () v).w ≫
        e_iso.hom = pullback.lift (x₀ v) (𝟙 (Spec (CommRingCat.of ℂ)))
          ((h_over v).trans (Category.id_comp η₀).symm) := by
      refine pullback.hom_ext ?_ ?_ <;> simp [e_iso, e_p, A_p, s, p]
    have h_eq_inv (v : W) : pullback.lift (e_p () v).left (𝟙 (Spec (CommRingCat.of ℂ)))
        (e_p () v).w (IsLocalRing.closedPoint ℂ) =
        e_iso.hom.homeomorph.symm (pullback.lift (x₀ v) (𝟙 (Spec (CommRingCat.of ℂ)))
          ((h_over v).trans (Category.id_comp η₀).symm) (IsLocalRing.closedPoint ℂ)) := by
      have h_pt := congrArg (fun f ↦ f (IsLocalRing.closedPoint ℂ)) (h_comp v)
      change e_iso.hom ((pullback.lift (e_p () v).left (𝟙 (Spec (CommRingCat.of ℂ))) (e_p () v).w)
        (IsLocalRing.closedPoint ℂ)) = _ at h_pt
      rw [← h_pt]
      exact (e_iso.hom.homeomorph.symm_apply_apply _).symm
    change DenseRange _
    convert e_iso.hom.homeomorph.symm.surjective.denseRange.comp h_dense_fib
      e_iso.hom.homeomorph.symm.continuous using 1
    funext v
    exact h_eq_inv v
  · refine ⟨k, inferInstance, inferInstance, Spec.map (Scheme.stalkClosedPointTo t), ?_, ?_⟩
    · rw [Spec_closedPoint]
      exact IsLocalRing.specializes_closedPoint q'
    · let e_t : pullback A_p.hom (Spec.map (Scheme.stalkClosedPointTo t)) ≅ pullback z t :=
        pullbackLeftPullbackSndIso z s (Spec.map (Scheme.stalkClosedPointTo t)) ≪≫
          pullback.congrHom rfl (Scheme.Spec_stalkClosedPointTo_fromSpecStalk t)
      have : IsReduced (pullback z t) := h_reduced hZ
      exact isReduced_of_isOpenImmersion e_t.hom
  · have h_fin : (Set.range fun v : W ↦ x₀ v ≫ z).Finite :=
      (Set.finite_singleton η₀).subset (Set.range_subset_iff.2 fun v ↦ h_over v)
    have h_sep := isSeparatingFamily_stalk hx₀_dense h_fin p
    refine ⟨h_sep.1, h_sep.2.mono (Set.range_subset_iff.2 fun ⟨v, ψ', hψ'⟩ ↦ ?_)⟩
    have hψ_eq : ψ' = ψ := Spec.map_injective
      (by rw [← cancel_mono (S.fromSpecStalk p), hψ', h_over v, hψ])
    subst hψ_eq
    exact ⟨((), v), rfl⟩

theorem mem_smoothLocus_of_smooth_pullback_stalk {A S : Scheme.{0}} (z : A ⟶ S)
    [LocallyOfFinitePresentation z] (p : S)
    (hsm : Smooth (pullback.snd z (S.fromSpecStalk p))) :
    ∀ a : A, z a = p → a ∈ z.smoothLocus := by
  intro a ha
  let s : Spec (S.presheaf.stalk p) ⟶ S := S.fromSpecStalk p
  obtain ⟨y, hy⟩ : a ∈ Set.range (pullback.fst z s) :=
    (Scheme.Pullback.range_fst z s).ge (Scheme.range_fromSpecStalk.ge (ha ▸ specializes_refl p))
  have h_snd : ((pullback.snd z s).stalkMap y).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  have h_s : ((s.stalkMap (pullback.snd z s y)).hom).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (stalkMap_bijective_of_flat s _)
  have h_comp_snd : ((pullback.snd z s ≫ s).stalkMap y).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp]
    exact h_s.comp h_snd
  have h_comp_fst : ((pullback.fst z s ≫ z).stalkMap y).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ pullback.condition, CommRingCat.hom_comp]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mpr h_comp_snd
  rw [Scheme.Hom.stalkMap_comp] at h_comp_fst
  let e_fst := RingEquiv.ofBijective ((pullback.fst z s).stalkMap y).hom
    (stalkMap_bijective_of_flat (pullback.fst z s) y)
  have h_z : (z.stalkMap (pullback.fst z s y)).hom.FormallySmooth := by
    have h_comp' : (e_fst.toRingHom.comp (z.stalkMap (pullback.fst z s y)).hom).FormallySmooth :=
      h_comp_fst
    convert RingHom.FormallySmooth.respectsIso.1 _ e_fst.symm h_comp'
    ext x
    simp
  rw [hy] at h_z
  exact Scheme.Hom.mem_smoothLocus.mpr h_z

end Lib.HilbertModularForms.Geometry.Engine
