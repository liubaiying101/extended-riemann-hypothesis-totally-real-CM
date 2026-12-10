module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import TauCeti.RingTheory.Affinoid.Basic
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeDiscrete
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.Affinoid.MaximalSpectrum
import TauCeti.RingTheory.Affinoid.NoetherNormalization
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Projective Morphism Gluing and Kernel Discreteness over Polyannuli

1. `exists_lift_of_projEmbedding_of_injective_family`: glues `φ : Spec R ⟶ A.left` over `Spec K`
   from global homogeneous coordinates `F : κ → R` (`Ideal.span (Set.range F) = ⊤`) and a finite
   jointly injective family `π α : R →ₐ[K] S α` with compatible `u α : Spec (S α) ⟶ A.left`.
2. `exists_delta_ker_trivial_of_spec_hom`: discreteness of the identity fiber of a thickened
   polyannulus morphism `Spec (Polyannulus K₁ g r) ⟶ A.left` over `K₁ / DVRFrac V E`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section ProjectiveMorphGlue

private lemma eq_zero_of_forall_atPrime_pmg {R : Type*} [CommRing R] {u : R}
    (hu : ∀ P : PrimeSpectrum R, algebraMap R (Localization.AtPrime P.asIdeal) u = 0) : u = 0 := by
  by_contra hu0
  let I : Ideal R :=
    { carrier := {r | r * u = 0}, zero_mem' := zero_mul u
      add_mem' := fun ha hb ↦ by change _ * u = 0; rw [add_mul, show _ * u = 0 from ha, show _ * u = 0 from hb, add_zero]
      smul_mem' := fun c _ ha ↦ by change c * _ * u = 0; rw [mul_assoc, show _ * u = 0 from ha, mul_zero] }
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I fun h ↦ hu0 (by simpa [I] using (Ideal.eq_top_iff_one I).mp h)
  obtain ⟨⟨s, hs⟩, hsu⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl (Localization.AtPrime M) u).mp (hu ⟨M, hM.isPrime⟩)
  exact hs (hIM hsu)

private lemma specMap_atPrime_closedPoint_pmg {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)) = P := by
  refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
  change algebraMap R (Localization.AtPrime P.asIdeal) x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) ↔ x ∈ P.asIdeal
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; constructor
  · intro hnu; by_contra hxP; exact hnu (IsLocalization.map_units _ (⟨x, hxP⟩ : P.asIdeal.primeCompl))
  · rintro hxP ⟨u, hu⟩
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj P.asIdeal.primeCompl ((u⁻¹ : _) : Localization.AtPrime P.asIdeal)
    have hmul : algebraMap R (Localization.AtPrime P.asIdeal) (x * b) = algebraMap R _ s.1 := by
      rw [map_mul, ← hbs, ← mul_assoc, show algebraMap R _ x * ((u⁻¹ : _) : Localization.AtPrime P.asIdeal) = 1 by rw [← hu]; exact u.mul_inv, one_mul]
    obtain ⟨⟨t, htP⟩, ht_eq⟩ := (IsLocalization.eq_iff_exists P.asIdeal.primeCompl _).mp hmul
    exact (P.isPrime.mul_mem_iff_mem_or_mem.mp (by rw [← mul_comm t s.1, ← ht_eq]; exact P.asIdeal.mul_mem_left t (P.asIdeal.mul_mem_right b hxP))).elim s.2 htP

private lemma landsIn_spec_basicOpen_iff {R : Type} [CommRing R] {A : CommRingCat} {t : Spec A ⟶ Spec (CommRingCat.of R)} {r : R} :
    New.LandsIn t (PrimeSpectrum.basicOpen r) ↔ IsUnit ((Spec.preimage t).hom r) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hpre : (Spec.preimage (Spec.map φ)).hom = φ.hom := congrArg CommRingCat.Hom.hom (Spec.map_injective (by simp))
  rw [hpre]; constructor
  · intro ht; by_contra hnu; obtain ⟨M, hM, hrM⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hnu)
    exact (ht (TopologicalSpace.Opens.mem_top (⟨M, hM.isPrime⟩ : PrimeSpectrum A))) (hrM (Ideal.subset_span (Set.mem_singleton _)))
  · intro hu P _ hmem; exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

private lemma isHomogeneousCoords_of_atPrime_span {A : Scheme.{0}} {R κ : Type} [CommRing R]
    (L : New.LineBundle A κ) (hL : L.IsLinearSystem) (p : Spec (CommRingCat.of R) ⟶ A) (G : κ → R)
    (hAtPrime : ∀ P : PrimeSpectrum R, L.IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) ≫ p)
      (fun j ↦ algebraMap R (Localization.AtPrime P.asIdeal) (G j))) : L.IsHomogeneousCoords p G := by
  have hcp_lands {j : κ} (P : PrimeSpectrum R) (hu : IsUnit (G j)) : p P ∈ L.opens j := by
    have hcp := (((hAtPrime P).landsIn_iff_isUnit j).2 (hu.map (algebraMap R _)))
      (TopologicalSpace.Opens.mem_top (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)))
    change p (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) (IsLocalRing.closedPoint _)) ∈ L.opens j at hcp
    rwa [specMap_atPrime_closedPoint_pmg] at hcp
  refine New.LineBundle.IsHomogeneousCoords.intro (fun j ↦ ⟨fun hj ↦ ?_, fun hu P _ ↦ hcp_lands P hu⟩)
    fun j k hu ↦ (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).mpr (sub_eq_zero.mp (eq_zero_of_forall_atPrime_pmg fun P ↦ ?_))
  · by_contra hnu; obtain ⟨M, hM, hjM⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hnu); let P : PrimeSpectrum R := ⟨M, hM.isPrime⟩
    have hm : algebraMap R (Localization.AtPrime P.asIdeal) (G j) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
      change G j ∈ (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) (IsLocalRing.closedPoint _)).asIdeal
      rw [specMap_atPrime_closedPoint_pmg]; exact hjM (Ideal.subset_span (Set.mem_singleton _))
    exact ((IsLocalRing.mem_maximalIdeal _).mp hm) (((hAtPrime P).landsIn_iff_isUnit j).1 (hj.comp _))
  · have hp_j : New.LandsIn p (L.opens j) := fun Q _ ↦ hcp_lands (Q : PrimeSpectrum R) hu
    have hreg := hL.isRegularOn_transition j k (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) p hp_j
    have hmul := (hAtPrime P).transition_mul_eq (hu.map (algebraMap R (Localization.AtPrime P.asIdeal))) k
    change algebraMap R _ (L.transition j k (.of R) p * G j - G k) = 0
    rw [map_sub, map_mul, ← show _ = (algebraMap R (Localization.AtPrime P.asIdeal)) (L.transition j k (.of R) p) from hreg]
    exact sub_eq_zero.mpr hmul

/-- Glues a global scheme morphism `φ : Spec R ⟶ A.left` over `Spec K` from global homogeneous
coordinates `F : κ → R` (`Ideal.span (Set.range F) = ⊤`) and a finite jointly injective family of
ring maps `π α : R →ₐ[K] S α` with compatible `u α : Spec (S α) ⟶ A.left`. -/
theorem exists_lift_of_projEmbedding_of_injective_family {K κ : Type} [Field K] [Fintype κ]
    (A : Over (Spec (CommRingCat.of K))) (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (R : Type) [CommRing R] [Algebra K R] (F : κ → R) (hF_span : Ideal.span (Set.range F) = ⊤)
    {I : Type*} [Fintype I] (S : I → Type) [∀ α, CommRing (S α)] [∀ α, Algebra K (S α)]
    (π : ∀ α, R →ₐ[K] S α) (hπ_inj : ∀ r : R, (∀ α, π α r = 0) → r = 0)
    (u : ∀ α, Spec (CommRingCat.of (S α)) ⟶ A.left)
    (hu_over : ∀ α, u α ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K (S α))))
    (hu_coords : ∀ α (j : κ), L.IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom (algebraMap (S α) (Localization.Away (π α (F j))))) ≫ u α)
      (fun k ↦ algebraMap (S α) (Localization.Away (π α (F j))) (π α (F k)))) :
    ∃! φ : Spec (CommRingCat.of R) ⟶ A.left, φ ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
      (∀ (B : Type) [CommRing B] (ψ : R →+* B), L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ φ) (fun j ↦ ψ (F j))) ∧
      (∀ α, Spec.map (CommRingCat.ofHom (π α).toRingHom) ≫ φ = u α) := by
  classical
  obtain ⟨emb, hemb_closed, hemb_snd, hemb_pull⟩ := hL.exists_isClosedImmersion
  let N := (New.ProjSpace.hyperplaneBundle κ).pull (Limits.prod.fst : New.ProjSpace κ ⨯ Spec (CommRingCat.of K) ⟶ _)
  have hN : N.IsProjEmbedding Limits.prod.snd := New.isProjEmbedding_projSpace
  let V : κ → (Spec (CommRingCat.of R)).Opens := fun j ↦ PrimeSpectrum.basicOpen (F j)
  have hV : TopologicalSpace.IsOpenCover V := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hF_span
  have hloc (j : κ) (A₀ : CommRingCat) (t : Spec A₀ ⟶ Spec (CommRingCat.of R)) (ht : New.LandsIn t (V j)) :
      ∃ x : Spec A₀ ⟶ New.ProjSpace κ ⨯ Spec (CommRingCat.of K),
        x ≫ Limits.prod.snd = t ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
        N.IsHomogeneousCoords x (fun k ↦ (Spec.preimage t).hom (F k)) :=
    New.ProjSpace.exists_isHomogeneousCoords _ (landsIn_spec_basicOpen_iff.mp ht)
  choose xloc hxloc_snd hxloc_coords using hloc
  have hx_compat (i j : κ) (A₀ B₀ : CommRingCat) (ψ : A₀ ⟶ B₀) (t : Spec A₀ ⟶ Spec (CommRingCat.of R))
      (hi : New.LandsIn t (V i)) (hj : New.LandsIn (Spec.map ψ ≫ t) (V j)) :
      xloc j B₀ (Spec.map ψ ≫ t) hj = Spec.map ψ ≫ xloc i A₀ t hi := by
    have hpre : Spec.preimage (Spec.map ψ ≫ t) = Spec.preimage t ≫ ψ := by apply Spec.map_injective; simp
    have hcoords_lhs : N.IsHomogeneousCoords (xloc j B₀ (Spec.map ψ ≫ t) hj) (fun k ↦ ψ ((Spec.preimage t).hom (F k))) := by
      convert hxloc_coords j B₀ (Spec.map ψ ≫ t) hj using 1; funext k; rw [hpre]; rfl
    have hcoords_rhs : N.IsHomogeneousCoords (Spec.map ψ ≫ xloc i A₀ t hi) (fun k ↦ ψ ((Spec.preimage t).hom (F k))) :=
      (hxloc_coords i A₀ t hi).map hN.isLinearSystem (landsIn_spec_basicOpen_iff.mp hi) ψ
    exact hN.eq_of_isHomogeneousCoords (by rw [Category.assoc, hxloc_snd, hxloc_snd, Category.assoc]) hcoords_lhs hcoords_rhs
      ⟨j, (hcoords_lhs.landsIn_iff_isUnit j).2 (by
        have hu : IsUnit ((Spec.preimage (Spec.map ψ ≫ t)).hom (F j)) := landsIn_spec_basicOpen_iff.mp hj; rwa [hpre] at hu)⟩
  obtain ⟨fP, hfP⟩ := New.exists_hom_of_cover hV xloc hx_compat
  have hfP_snd : fP ≫ Limits.prod.snd = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    New.hom_ext_of_isOpenCover hV fun j A₀ t ht ↦ by rw [← Category.assoc, hfP j A₀ t ht, hxloc_snd]
  have hfP_coords (B : Type) [CommRing B] (ψ : R →+* B) : N.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ fP) (fun j ↦ ψ (F j)) := by
    refine isHomogeneousCoords_of_atPrime_span N hN.isLinearSystem _ _ fun P ↦ ?_
    have hψ_span : Ideal.span (Set.range (ψ ∘ F)) = ⊤ := by
      have h := Ideal.map_span ψ (Set.range F); rw [hF_span, Ideal.map_top, ← Set.range_comp] at h; exact h.symm
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : κ, ψ (F j₀) ∉ P.asIdeal := by
      by_contra! hall; exact P.isPrime.ne_top (eq_top_iff.mpr (hψ_span.symm.le.trans (Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hall j)))
    let π_P : B →+* Localization.AtPrime P.asIdeal := algebraMap B _; let tP := Spec.map (CommRingCat.ofHom (π_P.comp ψ))
    have hp : (Spec.preimage tP).hom = π_P.comp ψ := congrArg CommRingCat.Hom.hom (Spec.map_injective (Spec.map_preimage tP))
    have htP : New.LandsIn tP (V j₀) := landsIn_spec_basicOpen_iff.mpr <| by
      rw [hp]; exact IsLocalization.map_units (Localization.AtPrime P.asIdeal) (⟨ψ (F j₀), hj₀⟩ : P.asIdeal.primeCompl)
    have hq : Spec.map (CommRingCat.ofHom π_P) ≫ (Spec.map (CommRingCat.ofHom ψ) ≫ fP) = tP ≫ fP := by
      rw [← Category.assoc, show Spec.map (CommRingCat.ofHom π_P) ≫ Spec.map (CommRingCat.ofHom ψ) = tP from
        (Spec.map_comp (CommRingCat.ofHom ψ) (CommRingCat.ofHom π_P)).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)))]
    rw [hq, hfP j₀ _ tP htP]; convert hxloc_coords j₀ _ tP htP using 1; funext k; simp [hp, π_P]
  have hfP_alpha (α : I) : Spec.map (CommRingCat.ofHom (π α).toRingHom) ≫ fP = u α ≫ emb := by
    have hπα_span : Ideal.span (Set.range fun j ↦ π α (F j)) = ⊤ := by
      have h := Ideal.map_span (π α).toRingHom (Set.range F); rw [hF_span, Ideal.map_top, ← Set.range_comp] at h; exact h.symm
    let Vα : κ → (Spec (CommRingCat.of (S α))).Opens := fun j ↦ PrimeSpectrum.basicOpen (π α (F j))
    refine New.hom_ext_of_isOpenCover (V := Vα) (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hπα_span) fun j B₀ t ht ↦ ?_
    let ψt := (Spec.preimage t).hom; have hunit : IsUnit (ψt (π α (F j))) := landsIn_spec_basicOpen_iff.mp ht
    let lift_t : Localization.Away (π α (F j)) →+* B₀ := IsLocalization.Away.lift (π α (F j)) hunit
    have hcomp_t : lift_t.comp (algebraMap (S α) (Localization.Away (π α (F j)))) = ψt := RingHom.ext fun s ↦ IsLocalization.Away.lift_eq (π α (F j)) hunit s
    have h_lhs : N.IsHomogeneousCoords (t ≫ Spec.map (CommRingCat.ofHom (π α).toRingHom) ≫ fP) (fun k ↦ ψt (π α (F k))) := by
      rw [show t ≫ Spec.map (CommRingCat.ofHom (π α).toRingHom) ≫ fP = Spec.map (CommRingCat.ofHom (ψt.comp (π α).toRingHom)) ≫ fP by
        rw [← Category.assoc, ← Spec.map_preimage t, ← Spec.map_comp]; rfl]; exact hfP_coords B₀ (ψt.comp (π α).toRingHom)
    have h_rhs : N.IsHomogeneousCoords (t ≫ u α ≫ emb) (fun k ↦ ψt (π α (F k))) := by
      have hu_away : N.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom (algebraMap (S α) (Localization.Away (π α (F j))))) ≫ u α ≫ emb)
          (fun k ↦ algebraMap (S α) (Localization.Away (π α (F j))) (π α (F k))) := by
        rw [← Category.assoc, ← New.LineBundle.IsHomogeneousCoords.pull_iff, hemb_pull]; exact hu_coords α j
      have hmap := hu_away.map hN.isLinearSystem (IsLocalization.Away.algebraMap_isUnit (π α (F j))) (CommRingCat.ofHom lift_t)
      rw [show t = Spec.map (CommRingCat.ofHom lift_t) ≫ Spec.map (CommRingCat.ofHom (algebraMap (S α) (Localization.Away (π α (F j))))) by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_t]; exact (Spec.map_preimage t).symm, Category.assoc]
      convert hmap using 1; funext k; exact (RingHom.congr_fun hcomp_t (π α (F k))).symm
    have hbase : (t ≫ Spec.map (CommRingCat.ofHom (π α).toRingHom) ≫ fP) ≫ Limits.prod.snd = (t ≫ u α ≫ emb) ≫ Limits.prod.snd := by
      simp only [Category.assoc, hfP_snd, hemb_snd, hu_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext c; simp
    exact hN.eq_of_isHomogeneousCoords hbase h_lhs h_rhs ⟨j, (h_lhs.landsIn_iff_isUnit j).2 hunit⟩
  have : IsProper (Limits.prod.snd : New.ProjSpace κ ⨯ Spec (CommRingCat.of K) ⟶ _) := hN.isProper
  have : QuasiCompact (fP ≫ Limits.prod.snd) := by rw [hfP_snd]; infer_instance
  have _ : QuasiCompact fP := QuasiCompact.of_comp fP Limits.prod.snd
  have hker_le : emb.ker ≤ fP.ker := by
    have _ : IsAffineHom (Limits.prod.fst : New.ProjSpace κ ⨯ Spec (CommRingCat.of K) ⟶ _) :=
      MorphismProperty.of_isPullback (.flip (.of_hasBinaryProduct' (New.ProjSpace κ) (Spec (CommRingCat.of K)))) inferInstance
    let U : κ → (New.ProjSpace κ ⨯ Spec (CommRingCat.of K)).affineOpens := fun j ↦ ⟨N.opens j, (New.ProjSpace.isAffineOpen_chart j).preimage Limits.prod.fst⟩
    refine Scheme.IdealSheafData.le_of_iSup_eq_top U N.cover fun j s hs ↦ ?_; rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hs_emb : (emb.app (U j).val).hom s = 0 := by simpa [Scheme.Hom.ker_apply, RingHom.mem_ker] using hs
    let a : Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv (F j)
    have hpre_eq : (Spec (CommRingCat.of R)).basicOpen a = fP ⁻¹ᵁ (U j).val := by
      rw [basicOpen_eq_of_affine']; simp only [a, Iso.inv_hom_id_apply]
      ext P; change P ∈ PrimeSpectrum.basicOpen (F j) ↔ fP P ∈ N.opens j
      have hcp := (hfP_coords (Localization.AtPrime P.asIdeal) (algebraMap R _)).landsIn_iff_isUnit j
      conv_rhs => rw [← specMap_atPrime_closedPoint_pmg P]
      change F j ∉ P.asIdeal ↔ (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) ≫ fP)
        (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)) ∈ N.opens j
      rw [← New.landsIn_iff_mem, hcp]
      exact ⟨fun h ↦ IsLocalization.map_units _ (⟨F j, h⟩ : P.asIdeal.primeCompl), fun hu hmem ↦ (IsLocalRing.mem_maximalIdeal _).mp (by
        change F j ∈ (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal)))
          (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal))).asIdeal; rw [specMap_atPrime_closedPoint_pmg]; exact hmem) hu⟩
    have _ := (isAffineOpen_top (Spec (CommRingCat.of R))).isLocalization_basicOpen a
    let iso_res := (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre_eq).op
    obtain ⟨⟨g, s_pow⟩, hg⟩ := IsLocalization.surj (.powers a) (iso_res ((fP.app (U j).val).hom s))
    obtain ⟨n, hn⟩ := s_pow.2; dsimp only at hg; rw [← hn] at hg
    let r : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom g; have hg_inv : (Scheme.ΓSpecIso (CommRingCat.of R)).inv r = g := Iso.hom_inv_id_apply _ _
    have hr_vanish (α : I) : algebraMap (S α) (Localization.Away (π α (F j))) (π α r) = 0 := by
      let q1 := Spec.map (CommRingCat.ofHom (algebraMap (S α) (Localization.Away (π α (F j)))))
      let q2 := Spec.map (CommRingCat.ofHom (π α).toRingHom)
      have hq_lands : New.LandsIn ((q1 ≫ q2) ≫ fP) (U j).val := by
        have hL_pull : N.pull emb = L := hemb_pull
        rw [Category.assoc, hfP_alpha α, ← Category.assoc, ← New.landsIn_preimage]
        show New.LandsIn (q1 ≫ u α) ((N.pull emb).opens j)
        rw [hL_pull]; exact ((hu_coords α j).landsIn_iff_isUnit j).mpr (IsLocalization.Away.algebraMap_isUnit _)
      have hq_lands' : ⊤ ≤ (q1 ≫ q2) ⁻¹ᵁ (fP ⁻¹ᵁ (U j).val) := by rw [← Scheme.Hom.comp_preimage]; exact hq_lands
      have hq_zero : (q1 ≫ q2).appLE ((Spec (CommRingCat.of R)).basicOpen a) ⊤ (hpre_eq ▸ hq_lands') (iso_res ((fP.app (U j).val).hom s)) = 0 := by
        have hcomp_iso := Scheme.Hom.map_appLE' (q1 ≫ q2) hq_lands' hpre_eq
        change (iso_res ≫ (q1 ≫ q2).appLE _ ⊤ _) ((fP.app (U j).val).hom s) = 0; rw [hcomp_iso]
        have hfac : (q1 ≫ q2) ≫ fP = (q1 ≫ u α) ≫ emb := by rw [Category.assoc, hfP_alpha α, Category.assoc]
        have happ_cong : ∀ {φ₁ φ₂ : Spec (CommRingCat.of (Localization.Away (π α (F j)))) ⟶ New.ProjSpace κ ⨯ Spec (CommRingCat.of K)}
            (h : φ₁ = φ₂) (hL : ⊤ ≤ φ₁ ⁻¹ᵁ (U j).val), φ₁.appLE (U j).val ⊤ hL s = φ₂.appLE (U j).val ⊤ (h ▸ hL) s := fun h _ ↦ by subst h; rfl
        change (fP.app (U j).val ≫ (q1 ≫ q2).appLE (fP ⁻¹ᵁ (U j).val) ⊤ hq_lands') s = 0
        have happ_eq := (Scheme.Hom.comp_appLE (q1 ≫ q2) fP (U j).val ⊤ hq_lands).symm
        rw [happ_eq, happ_cong hfac hq_lands, Scheme.Hom.comp_appLE (q1 ≫ u α) emb (U j).val ⊤]
        change ((q1 ≫ u α).appLE _ ⊤ _) ((emb.app (U j).val).hom s) = 0; rw [hs_emb, map_zero]
      have h_app := congrArg ((Scheme.ΓSpecIso _).hom ∘ ((q1 ≫ q2).appLE ((Spec (CommRingCat.of R)).basicOpen a) ⊤ (hpre_eq ▸ hq_lands'))) hg
      dsimp only [Function.comp_def] at h_app; rw [map_mul, hq_zero, zero_mul, map_zero] at h_app
      have h_nat : (q1 ≫ q2).appLE ((Spec (CommRingCat.of R)).basicOpen a) ⊤ (hpre_eq ▸ hq_lands')
          (algebraMap Γ(Spec (CommRingCat.of R), ⊤) _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
          (q1 ≫ q2).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
        change ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op ≫ (q1 ≫ q2).appLE _ ⊤ _) _ = _
        rw [Scheme.Hom.map_appLE]; rfl
      rw [← hg_inv, h_nat] at h_app
      have hspec : (Scheme.ΓSpecIso (.of R)).inv ≫ (q1 ≫ q2).appTop ≫ (Scheme.ΓSpecIso _).hom =
          CommRingCat.ofHom ((algebraMap (S α) (Localization.Away (π α (F j)))).comp (π α).toRingHom) := by
        rw [show q1 ≫ q2 = Spec.map (CommRingCat.ofHom ((algebraMap (S α) (Localization.Away (π α (F j)))).comp (π α).toRingHom)) by
          rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)),
          Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      exact (congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f r) hspec).symm.trans h_app.symm
    have hk_ex (α : I) : ∃ k : ℕ, (π α (F j)) ^ k * π α r = 0 := by
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (.powers (π α (F j))) (Localization.Away (π α (F j))) (π α r)).mp (hr_vanish α)
      exact ⟨k, hk⟩
    choose k hk using hk_ex
    let M_exp := Finset.univ.sup k
    have haM : a ^ M_exp * g = 0 := by
      have hM_zero : (F j) ^ M_exp * r = 0 := hπ_inj _ fun α ↦ by rw [map_mul, map_pow]; exact pow_mul_eq_zero_of_le (Finset.le_sup (Finset.mem_univ α)) (hk α)
      rw [← hg_inv]; change ((Scheme.ΓSpecIso (.of R)).inv (F j)) ^ M_exp * _ = 0; rw [← map_pow, ← map_mul, hM_zero, map_zero]
    have ha_pow_eq : (algebraMap Γ(Spec (CommRingCat.of R), ⊤) Γ(Spec (CommRingCat.of R), (Spec (CommRingCat.of R)).basicOpen a) a) ^ (n + M_exp) =
        algebraMap _ _ (a ^ n) * algebraMap _ _ (a ^ M_exp) := by rw [pow_add, map_pow, map_pow]
    have hzero_iso : iso_res ((fP.app (U j).val).hom s) = 0 :=
      ((IsLocalization.map_units Γ(Spec (CommRingCat.of R), (Spec (CommRingCat.of R)).basicOpen a)
        (⟨a, 1, pow_one a⟩ : Submonoid.powers a)).pow (n + M_exp)).mul_left_eq_zero.mp <| by
        change _ * (algebraMap _ _ a) ^ (n + M_exp) = 0
        rw [ha_pow_eq, ← mul_assoc, hg, ← map_mul, mul_comm g, haM, map_zero]
    have hinv_iso : ((Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre_eq.symm).op) (iso_res ((fP.app (U j).val).hom s)) = (fP.app (U j).val).hom s := by
      change (iso_res ≫ (Spec (CommRingCat.of R)).presheaf.map (eqToHom hpre_eq.symm).op) _ = _
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [← hinv_iso, hzero_iso, map_zero]
  let φ := IsClosedImmersion.lift emb fP hker_le; have hφ_emb : φ ≫ emb = fP := IsClosedImmersion.lift_fac emb fP hker_le; have hL_pull : N.pull emb = L := hemb_pull
  refine ⟨φ, ⟨by rw [← hemb_snd, reassoc_of% hφ_emb, hfP_snd], fun B _ ψ ↦ ?_, fun α ↦ (cancel_mono emb).mp (by rw [Category.assoc, hφ_emb, hfP_alpha α])⟩,
    fun φ' ⟨hφ'_over, hφ'_coords, _⟩ ↦ (cancel_mono emb).mp (New.hom_ext_of_isOpenCover hV fun j A₀ t ht ↦ ?_)⟩
  · rw [← hL_pull, New.LineBundle.IsHomogeneousCoords.pull_iff, Category.assoc, hφ_emb]; exact hfP_coords B ψ
  · have h_lhs : N.IsHomogeneousCoords (t ≫ φ' ≫ emb) (fun k ↦ (Spec.preimage t).hom (F k)) := by
      rw [← Category.assoc, ← New.LineBundle.IsHomogeneousCoords.pull_iff, hL_pull]; conv_lhs => rw [← Spec.map_preimage t]
      exact hφ'_coords A₀ (Spec.preimage t).hom
    have h_rhs : N.IsHomogeneousCoords (t ≫ φ ≫ emb) (fun k ↦ (Spec.preimage t).hom (F k)) := by rw [hφ_emb, hfP j A₀ t ht]; exact hxloc_coords j A₀ t ht
    exact hN.eq_of_isHomogeneousCoords (by simp [hemb_snd, hφ'_over, hφ_emb, hfP_snd]) h_lhs h_rhs ⟨j, (h_lhs.landsIn_iff_isUnit j).2 (landsIn_spec_basicOpen_iff.mp ht)⟩

end ProjectiveMorphGlue

section KernelDiscreteness

private theorem exists_norm_pow_eq_half_zpow_of_finExt {V E K₁ F : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E] [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁]
    [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁] [Field F] [Algebra K₁ F] [Module.Finite K₁ F]
    {D : ℕ} (hFD : Module.finrank K₁ F ≤ D) {x : F} (hx : x ≠ 0) :
    let : NormedField F := spectralNorm.normedField K₁ F
    ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ n ≤ Module.finrank (DVRFrac V E) K₁ * D ∧ ‖x‖ ^ n = (1 / 2 : ℝ) ^ k := by
  let K := DVRFrac V E; let : NormedField F := spectralNorm.normedField K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
  have hx1 := (Algebra.IsAlgebraic.of_finite K₁ F).isAlgebraic x; let c₀ : K₁ := (minpoly K₁ x).coeff 0
  have hc₀K := (Algebra.IsAlgebraic.of_finite K K₁).isAlgebraic c₀
  obtain ⟨k, hk⟩ := exists_norm_eq_half_zpow_dvrFrac (Units.mk0 _ (minpoly.coeff_zero_ne_zero hc₀K.isIntegral (minpoly.coeff_zero_ne_zero hx1.isIntegral hx)))
  refine ⟨(minpoly K₁ x).natDegree * (minpoly K c₀).natDegree, k, Nat.mul_pos (minpoly.natDegree_pos hx1.isIntegral) (minpoly.natDegree_pos hc₀K.isIntegral),
    mul_comm (Module.finrank K K₁) D ▸ Nat.mul_le_mul ((minpoly.natDegree_le x).trans hFD) (minpoly.natDegree_le c₀), ?_⟩
  rw [pow_mul, NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero K₁ hx1, NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero K hc₀K]; exact hk

private theorem moduleFinite_of_norm_coord_injective_finExt {V E K₁ : Type}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E] [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁]
    [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁]
    {g : ℕ} {r : PolyannulusRadii g} (hAr : TauCeti.IsAffinoidAlgebra K₁ (Polyannulus K₁ g r))
    (B : Type) [CommRing B] [Algebra K₁ B] (hB : TauCeti.IsAffinoidAlgebra K₁ B) (φ : Polyannulus K₁ g r →ₐ[K₁] B)
    (h_inj : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], let : NormedField F := spectralNorm.normedField K₁ F
      ∀ (p₁ p₂ : B →ₐ[K₁] F), (∀ i : Fin g, ‖p₁ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ =
        ‖p₂ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖) → p₁ = p₂) : Finite (MaximalSpectrum B) := by
  classical
  suffices hfin : Module.Finite K₁ B from finite_maximalSpectrum_of_moduleFinite K₁ B
  cases subsingleton_or_nontrivial B with
  | inl _ => exact ⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by simp [Subsingleton.elim x 0]⟩
  | inr _ =>
    obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := hB.exists_finite_injective
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · let : Algebra (MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin 0 ↦ 1)) B := ψ.toRingHom.toAlgebra
      have : IsScalarTower K₁ (MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin 0 ↦ 1)) B := IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
      have : Module.Finite K₁ (MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin 0 ↦ 1)) := Module.Finite.of_surjective (Algebra.linearMap K₁ _) fun f ↦
        ⟨MvPowerSeries.constantCoeff f.1, Subtype.ext <| MvPowerSeries.ext fun t ↦ by rw [Subsingleton.elim t 0]; simp [MvPowerSeries.coe_algebraMap_isRestrictedSubring, MvPowerSeries.coeff_C]⟩
      have : Module.Finite (MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin 0 ↦ 1)) B := hψ_fin
      exact Module.Finite.trans (MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin 0 ↦ 1)) B
    · exfalso
      let T := MvPowerSeries.IsRestricted.subring (R := K₁) (fun _ : Fin d ↦ 1); let : Algebra T B := ψ.toRingHom.toAlgebra; have : Module.Finite T B := hψ_fin
      obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := T) (M := B); let D : ℕ := S.card + 1; obtain ⟨π₁, hπ₁0, hπ₁1⟩ := NormedField.exists_norm_lt_one K₁
      let ev : ℕ → T →ₐ[K₁] K₁ := fun n ↦
        { toRingHom := MvPowerSeries.restrictedEval₂ (RingHom.id K₁) (fun j : Fin d ↦ if j = ⟨0, hd⟩ then π₁ ^ n else 0) (fun _ ↦ le_rfl)
            fun j ↦ by split_ifs; exacts [norm_pow π₁ n ▸ pow_le_one₀ (norm_nonneg _) hπ₁1.le, by simp]
          commutes' c := MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c }
      choose M hM using fun n ↦ hB.maximalSpectrumComap_surjective ψ (Algebra.IsIntegral.of_finite T B).isIntegral hψ_inj
        ⟨RingHom.ker (ev n).toRingHom, RingHom.ker_isMaximal_of_surjective (ev n).toRingHom fun c ↦ ⟨algebraMap K₁ T c, (ev n).commutes c⟩⟩
      have hM_comap (n) : (M n).asIdeal.comap ψ = RingHom.ker (ev n).toRingHom := by simpa [TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_asIdeal] using congrArg MaximalSpectrum.asIdeal (hM n)
      have hmk_comp (n : ℕ) (c : T) : Ideal.Quotient.mkₐ K₁ (M n).asIdeal (ψ c) = algebraMap K₁ (B ⧸ (M n).asIdeal) (ev n c) := by
        rw [← sub_eq_zero]; change Ideal.Quotient.mk _ (ψ c) - Ideal.Quotient.mk _ (algebraMap K₁ B (ev n c)) = 0
        rw [← map_sub, ← ψ.commutes, ← map_sub]; refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
        change c - algebraMap K₁ T (ev n c) ∈ (M n).asIdeal.comap ψ; rw [hM_comap n]; simp [RingHom.mem_ker]
      have hdeg (n) : let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _; Module.finrank K₁ (B ⧸ (M n).asIdeal) ≤ D := by
        let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _; let q := Ideal.Quotient.mkₐ K₁ (M n).asIdeal
        have hspan : Submodule.span K₁ (S.image q : Set (B ⧸ (M n).asIdeal)) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K₁ _ y
          refine Submodule.span_induction (p := fun z _ ↦ q z ∈ Submodule.span K₁ (S.image q : Set _))
            (fun s hs ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hs))) (by simp)
            (fun x y _ _ hx hy ↦ by simpa [map_add] using Submodule.add_mem _ hx hy) (fun c x _ hx ↦ ?_) (hS ▸ Submodule.mem_top : b ∈ Submodule.span T (S : Set B))
          change q (ψ c * x) ∈ _; rw [map_mul, hmk_comp n c, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
        have h1 : Module.finrank K₁ (B ⧸ (M n).asIdeal) ≤ (S.image q : Set (B ⧸ (M n).asIdeal)).toFinset.card := by rw [← finrank_top K₁, ← hspan]; exact finrank_span_le_card _
        exact (h1.trans (by simpa using Finset.card_image_le)).trans (Nat.le_succ _)
      let D' := Module.finrank (DVRFrac V E) K₁ * D
      let Tvals (i : Fin g) := {t : ℝ | r.ρ i ≤ t ∧ t ≤ r.R i ∧ ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ n ≤ D' ∧ t ^ n = (1 / 2 : ℝ) ^ k}
      have : Finite (∀ i : Fin g, Tvals i) := let _ (i : Fin g) := (finite_spectralNorm_range_of_finrank_le D' (r.pos i) (r.le i)).to_subtype; Pi.finite
      let coordNorms (n : ℕ) (i : Fin g) : ℝ :=
        let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _; have : Module.Finite K₁ (B ⧸ (M n).asIdeal) := hB.finite_quotient_of_isMaximal (M n).asIdeal
        let : NormedField (B ⧸ (M n).asIdeal) := spectralNorm.normedField K₁ _; ‖Ideal.Quotient.mkₐ K₁ (M n).asIdeal (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖
      have hmem (n : ℕ) (i : Fin g) : coordNorms n i ∈ Tvals i := by
        let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _; have : Module.Finite K₁ (B ⧸ (M n).asIdeal) := hB.finite_quotient_of_isMaximal (M n).asIdeal
        let : NormedField (B ⧸ (M n).asIdeal) := spectralNorm.normedField K₁ _; have hIcc := norm_polyannulus_coord_mem_Icc hAr ((Ideal.Quotient.mkₐ K₁ (M n).asIdeal).comp φ) i
        exact ⟨hIcc.1, hIcc.2, exists_norm_pow_eq_half_zpow_of_finExt (V := V) (E := E) (hdeg n) (norm_pos_iff.mp ((r.pos i).trans_le hIcc.1))⟩
      obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n i ↦ (⟨coordNorms n i, hmem n i⟩ : Tvals i)
      let F₁ := B ⧸ (M n₁).asIdeal; let F₂ := B ⧸ (M n₂).asIdeal; let : Field F₁ := Ideal.Quotient.field _; let : Field F₂ := Ideal.Quotient.field _
      have : Module.Finite K₁ F₁ := hB.finite_quotient_of_isMaximal _; have : Module.Finite K₁ F₂ := hB.finite_quotient_of_isMaximal _
      obtain ⟨F, _, _, _, ⟨ι₁, ι₂⟩⟩ := exists_common_finite_ext K₁ F₁ F₂
      let : NormedField F₁ := spectralNorm.normedField K₁ F₁; let : NormedField F₂ := spectralNorm.normedField K₁ F₂; let : NormedField F := spectralNorm.normedField K₁ F
      let : NormedAlgebra K₁ F₁ := spectralNorm.normedAlgebra K₁ F₁; let : NormedAlgebra K₁ F₂ := spectralNorm.normedAlgebra K₁ F₂; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
      let p₁ : B →ₐ[K₁] F := ι₁.comp (Ideal.Quotient.mkₐ K₁ (M n₁).asIdeal); let p₂ : B →ₐ[K₁] F := ι₂.comp (Ideal.Quotient.mkₐ K₁ (M n₂).asIdeal)
      have hp_eq : p₁ = p₂ := h_inj F p₁ p₂ fun i ↦ by rw [show ‖p₁ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ = coordNorms n₁ i from ι₁.isometry.norm_map_of_map_zero (map_zero _) _, show ‖p₂ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ = coordNorms n₂ i from ι₂.isometry.norm_map_of_map_zero (map_zero _) _]; exact congrArg Subtype.val (congrFun heq i)
      let X₀ : T := ⟨MvPowerSeries.X ⟨0, hd⟩, MvPowerSeries.isRestricted_X _ _⟩
      have hevX (n : ℕ) : ev n X₀ = π₁ ^ n := by change MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X ⟨0, hd⟩, MvPowerSeries.isRestricted_X _ _⟩ = _; rw [MvPowerSeries.restrictedEval₂_X]; simp
      have ha_eq := congrArg (fun p : B →ₐ[K₁] F ↦ p (ψ X₀)) hp_eq
      dsimp [p₁, p₂] at ha_eq; rw [hmk_comp n₁ X₀, hmk_comp n₂ X₀, hevX n₁, hevX n₂, AlgHom.commutes, AlgHom.commutes] at ha_eq
      exact hne ((pow_right_strictAnti₀ hπ₁0 hπ₁1).injective <| by simpa [norm_pow] using congrArg norm ((algebraMap K₁ F).injective ha_eq))
/-- Discreteness of the kernel of a thickened polyannulus morphism `u_thick : Spec (Polyannulus K₁ g r) ⟶ A.left`
into a separated group scheme `A` over a finite extension `K₁ / DVRFrac V E`. -/
theorem exists_delta_ker_trivial_of_spec_hom {V E K₁ : Type}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E] [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁]
    [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁]
    {g : ℕ} (r : PolyannulusRadii g) (_hr_unit : PolyannulusRadii.unit g ≤ r) (hr_aff : TauCeti.IsAffinoidAlgebra K₁ (Polyannulus K₁ g r))
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsSeparated A.hom] (u_thick : Spec (CommRingCat.of (Polyannulus K₁ g r)) ⟶ A.left)
    (hu_over : u_thick ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K₁ (Polyannulus K₁ g r))))
    (h_fiber_inj : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], let : NormedField F := spectralNorm.normedField K₁ F
      ∀ (p₁ p₂ : Polyannulus K₁ g r →ₐ[K₁] F),
        Spec.map (CommRingCat.ofHom p₁.toRingHom) ≫ u_thick = Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) ≫ (MonObj.one (X := A)).left →
        Spec.map (CommRingCat.ofHom p₂.toRingHom) ≫ u_thick = Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) ≫ (MonObj.one (X := A)).left →
        (∀ i : Fin g, ‖p₁ (Polyannulus.monomial r (Pi.single i 1) 1)‖ = ‖p₂ (Polyannulus.monomial r (Pi.single i 1) 1)‖) → p₁ = p₂) :
    ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], let : NormedField F := spectralNorm.normedField K₁ F
      ∀ (p : Polyannulus K₁ g r →ₐ[K₁] F),
        Spec.map (CommRingCat.ofHom p.toRingHom) ≫ u_thick = Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) ≫ (MonObj.one (X := A)).left →
        (∀ i : Fin g, δ' ≤ ‖p (Polyannulus.monomial r (Pi.single i 1) 1)‖ ∧ ‖p (Polyannulus.monomial r (Pi.single i 1) 1)‖ ≤ δ'⁻¹) →
        ∀ i : Fin g, ‖p (Polyannulus.monomial r (Pi.single i 1) 1)‖ = 1 := by
  let P := Polyannulus K₁ g r; have h_one_comp : (MonObj.one (X := A)).left ≫ A.hom = 𝟙 (Spec (CommRingCat.of K₁)) := by simp
  have : Subsingleton (Spec (CommRingCat.of K₁)) := inferInstance
  have : IsClosedImmersion (MonObj.one (X := A)).left := isClosedImmersion_of_comp_eq_id A.hom (MonObj.one (X := A)).left h_one_comp
  let fst := Limits.pullback.fst u_thick (MonObj.one (X := A)).left
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion fst)
  let B := P ⧸ J; let φ : P →ₐ[K₁] B := Ideal.Quotient.mkₐ K₁ J
  have h_lift_fib {F : Type} [Field F] [Algebra K₁ F] (q : B →ₐ[K₁] F) :
      Spec.map (CommRingCat.ofHom (q.comp φ).toRingHom) ≫ u_thick = Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) ≫ (MonObj.one (X := A)).left := by
    have hq_spec : Spec.map (CommRingCat.ofHom (q.comp φ).toRingHom) = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv ≫ fst := by
      rw [he, ← Category.assoc (e.inv), e.inv_hom_id, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    have hcomp : Spec.map (CommRingCat.ofHom (q.comp φ).toRingHom) ≫ u_thick =
        (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv ≫ Limits.pullback.snd u_thick (MonObj.one (X := A)).left) ≫ (MonObj.one (X := A)).left := by
      rw [hq_spec, Category.assoc, Category.assoc, Limits.pullback.condition]; simp only [Category.assoc]
    have hbase : Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv ≫ Limits.pullback.snd u_thick (MonObj.one (X := A)).left =
        Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) := by
      calc Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv ≫ Limits.pullback.snd u_thick (MonObj.one (X := A)).left
          = (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv ≫ Limits.pullback.snd u_thick (MonObj.one (X := A)).left) ≫ ((MonObj.one (X := A)).left ≫ A.hom) := by rw [h_one_comp]; simp
        _ = Spec.map (CommRingCat.ofHom (q.comp φ).toRingHom) ≫ u_thick ≫ A.hom := by rw [reassoc_of% hcomp]; simp only [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap K₁ F)) := by rw [hu_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun c ↦ (q.comp φ).commutes c
    rwa [hbase] at hcomp
  have _ : Finite (MaximalSpectrum B) := moduleFinite_of_norm_coord_injective_finExt (V := V) (E := E) hr_aff B (hr_aff.quotient J) φ
    fun F _ _ _ q₁ q₂ hnorm ↦ AlgHom.ext fun b ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K₁ J b; exact congrArg (fun f : P →ₐ[K₁] F ↦ f x) (h_fiber_inj F (q₁.comp φ) (q₂.comp φ) (h_lift_fib q₁) (h_lift_fib q₂) hnorm)
  obtain ⟨δ', hδ', h_iso⟩ := exists_delta_of_finite_norm_coords (fun _ : Fin 1 ↦ B) (fun _ ↦ φ)
  refine ⟨δ', hδ', fun F _ _ _ p hp_fib hp_Icc i ↦ ?_⟩
  let z := Limits.pullback.lift (Spec.map (CommRingCat.ofHom p.toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap K₁ F))) hp_fib
  let q_ring : B →+* F := (Spec.preimage (z ≫ e.hom)).hom
  have hq_comp : q_ring.comp φ.toRingHom = p.toRingHom := by
    have hmap : Spec.map (CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom q_ring) = Spec.map (CommRingCat.ofHom p.toRingHom) := by
      rw [Spec.map_comp]; change Spec.map (Spec.preimage (z ≫ e.hom)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = _
      rw [Spec.map_preimage, Category.assoc, ← he, Limits.pullback.lift_fst]
    simpa [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
  let q : B →ₐ[K₁] F := { toRingHom := q_ring, commutes' c := by change q_ring (φ.toRingHom (algebraMap K₁ P c)) = _; rw [← RingHom.comp_apply, hq_comp]; exact p.commutes c }
  have hqp (x : P) : q (φ x) = p x := RingHom.congr_fun hq_comp x
  simpa only [hqp] using h_iso (0 : Fin 1) F q (by simpa only [hqp] using hp_Icc) i

end KernelDiscreteness

end Lib.AlgebraicGeometry.Degeneration
