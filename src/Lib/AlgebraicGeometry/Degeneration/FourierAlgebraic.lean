module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverOverlapGlue
public import Lib.AlgebraicGeometry.Degeneration.StandardCoverRefine
public import Lib.Shimura.ThetaGroup
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Lib.AlgebraicGeometry.Degeneration.UnitTorusPicZero
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Algebraic Fourier Expansion on Smooth Group Schemes

Provides two main theorems on the generic fiber `A_E := (Over.pullback (Spec.algebraMap V E)).obj 𝒜`
of a smooth group scheme `𝒜` over `V` with a special-fiber split torus `j : T_k ⟶ 𝒜_k`:
* `exists_refined_cover_into_opens`: refines any Zariski open cover of `A_E` into a standard
  rational cover `{V s}_{s ∈ S}` of the unit poly-torus `Polyannulus (DVRFrac V E) g (unit g)`
  with compatible chart morphisms `chartS s` landing in the given opens.
* `exists_unitTorus_fourier_of_linearSystem`: given a linear system `L` on `A_E`, lifts its
  coordinate sections to unit-ideal-generating sections `F_unit : κ → P₁` and constructs an
  `E`-linear Fourier expansion map `fourier : L.H0 E →ₗ[E] P₁` sending `coordSection hL j` to
  `F_unit j`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section FourierAlgebraic

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom]
  {ϖ : V} (hϖ : Irreducible ϖ)
  {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜}
  [IsOpenImmersion j.left] [IsMonHom j]

private lemma exists_basicOpen_cover_on_U (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) {κ : Type}
    (W : κ → ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left.Opens)
    (hW_cov : ⨆ i : κ, W i = ⊤) (t : T_cover hϖ C) :
    ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → (U_cover hϖ C t).sections) (idx : Fin k → κ),
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ m : Fin k, PrimeSpectrum.basicOpen (f m) ≤ (stdCoverChartMorph hϖ C t) ⁻¹ᵁ W (idx m) := by
  classical
  have hι : Nonempty κ := by
    let pE : Spec (.of E) ⟶ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
      Limits.pullback.lift (Spec.algebraMap V E ≫ η[𝒜].left) (𝟙 _) (by
        rw [Category.assoc, Over.w η[𝒜], Over.tensorUnit_hom, Category.comp_id, Category.id_comp])
    obtain ⟨i, _⟩ := (show TopologicalSpace.IsOpenCover W from hW_cov).exists_mem
      (pE (IsLocalRing.closedPoint E))
    exact ⟨i⟩
  obtain ⟨i₀⟩ := hι
  let φ := stdCoverChartMorph hϖ C t
  let S_gen : Set (U_cover hϖ C t).sections :=
    {a | ∃ i : κ, PrimeSpectrum.basicOpen a ≤ φ ⁻¹ᵁ W i}
  have hcov : Ideal.span S_gen = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let x : Spec (.of (U_cover hϖ C t).sections) := ⟨m, hm.isPrime⟩
    obtain ⟨i, hi⟩ := (show TopologicalSpace.IsOpenCover (fun i ↦ φ ⁻¹ᵁ W i) from
      φ.iSup_preimage_eq_top hW_cov).exists_mem x
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hxa, haW⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hi (φ ⁻¹ᵁ W i).isOpen
    exact hxa (hle (Ideal.subset_span ⟨i, haW⟩))
  have h1 : (1 : (U_cover hϖ C t).sections) ∈ Ideal.span S_gen := hcov.symm ▸ Submodule.mem_top
  obtain ⟨n, c, fsub, hsum⟩ := Submodule.mem_span_set'.mp h1
  rcases n.eq_zero_or_pos with rfl | hn
  · have hzero : (1 : (U_cover hϖ C t).sections) = 0 := by simp at hsum; exact hsum.symm
    refine ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ i₀, by simp, fun _ p _ ↦ ?_⟩
    exact absurd (p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hzero ▸ p.asIdeal.zero_mem))) (fun h ↦ h)
  · refine ⟨n, hn, fun m ↦ (fsub m).1, fun m ↦ (fsub m).2.choose, ?_, fun m ↦ (fsub m).2.choose_spec⟩
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun m _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)

/-- Refines any Zariski open cover `W` of `A_E.left` into a standard rational cover
`{V_ref s}_{s ∈ S}` of the unit poly-torus `Polyannulus (DVRFrac V E) g (unit g)` with
compatible chart morphisms `chartS s` landing in `W (idx s)`. -/
theorem exists_refined_cover_into_opens
    (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) {κ : Type}
    (W : κ → ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left.Opens)
    (hW_cov : ⨆ i : κ, W i = ⊤) :
    let K := DVRFrac V E
    let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
    let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
    let : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
    ∃ (S : Finset P₁) (_ : S.Nonempty) (hS_span : Ideal.span (S : Set P₁) = ⊤)
      (t_of : S → T_cover hϖ C)
      (hV_le : ∀ s : S, standardRational hA₁ hS_span s ≤ U_cover hϖ C (t_of s))
      (idx : S → κ),
      let V_ref := standardRational hA₁ hS_span
      let chartS : ∀ s : S, Spec (.of (V_ref s).sections) ⟶
          ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
        fun s ↦ Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict (hV_le s)).toRingHom) ≫
          stdCoverChartMorph hϖ C (t_of s)
      (∀ s : S, New.LandsIn (chartS s) (W (idx s))) ∧
      (∀ s₁ s₂ : S,
        Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict
          (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁)).toRingHom) ≫ chartS s₁ =
        Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict
          (inf_le_right : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₂)).toRingHom) ≫ chartS s₂) := by
  classical
  let K := DVRFrac V E
  let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
  let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  let : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
  choose k hk f idx_t hf_span hf_le using fun t : T_cover hϖ C ↦
    exists_basicOpen_cover_on_U hϖ C W hW_cov t
  have hnorm_le : ∀ t ∈ T_cover hϖ C, ‖t‖ ≤ 1 := fun t ht ↦ by
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp ht
    exact (C.h α).2
  have hmax_one : ∀ x : MaximalSpectrum P₁, ∃ t ∈ T_cover hϖ C, pointNorm K x t = 1 := fun x ↦ by
    obtain ⟨α, hα⟩ := C.exists_pointNorm_eq_one x
    exact ⟨(C.h α).1, Finset.mem_image_of_mem _ (Finset.mem_univ α), hα⟩
  obtain ⟨S, hS, hS_span, t_of, m_of, hV_le, hunit⟩ :=
    exists_standardCover_refinement_unitPoly (V := V) (E := E) (T := T_cover hϖ C)
      (T_cover_nonempty hϖ C) (T_cover_span hϖ C) hnorm_le hmax_one
      (U_cover hϖ C) (U_cover_mem_iff hϖ C) hk f hf_span
  refine ⟨S, hS, hS_span, t_of, hV_le, fun s ↦ idx_t (t_of s) (m_of s), ?_, ?_⟩
  · intro s p _
    apply hf_le (t_of s) (m_of s)
    intro hm
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hunit s))
  · intro s₁ s₂
    let h₁₂ : standardRational hA₁ hS_span s₁ ⊓ standardRational hA₁ hS_span s₂ ≤
        U_cover hϖ C (t_of s₁) ⊓ U_cover hϖ C (t_of s₂) :=
      le_inf (inf_le_left.trans (hV_le s₁)) (inf_le_right.trans (hV_le s₂))
    have hL : RingHom.comp (AffinoidSubdomain.restrict
          (inf_le_left : standardRational hA₁ hS_span s₁ ⊓ standardRational hA₁ hS_span s₂ ≤
            standardRational hA₁ hS_span s₁)).toRingHom
          (AffinoidSubdomain.restrict (hV_le s₁)).toRingHom =
        RingHom.comp (AffinoidSubdomain.restrict h₁₂).toRingHom
          (AffinoidSubdomain.restrict (inf_le_left :
            U_cover hϖ C (t_of s₁) ⊓ U_cover hϖ C (t_of s₂) ≤ U_cover hϖ C (t_of s₁))).toRingHom :=
      (congrArg AlgHom.toRingHom (AffinoidSubdomain.restrict_comp _ _)).trans
        (congrArg AlgHom.toRingHom (AffinoidSubdomain.restrict_comp _ _)).symm
    have hR : RingHom.comp (AffinoidSubdomain.restrict
          (inf_le_right : standardRational hA₁ hS_span s₁ ⊓ standardRational hA₁ hS_span s₂ ≤
            standardRational hA₁ hS_span s₂)).toRingHom
          (AffinoidSubdomain.restrict (hV_le s₂)).toRingHom =
        RingHom.comp (AffinoidSubdomain.restrict h₁₂).toRingHom
          (AffinoidSubdomain.restrict (inf_le_right :
            U_cover hϖ C (t_of s₁) ⊓ U_cover hϖ C (t_of s₂) ≤ U_cover hϖ C (t_of s₂))).toRingHom :=
      (congrArg AlgHom.toRingHom (AffinoidSubdomain.restrict_comp _ _)).trans
        (congrArg AlgHom.toRingHom (AffinoidSubdomain.restrict_comp _ _)).symm
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hL,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    conv_rhs =>
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hR,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rw [stdCoverChartMorph_overlap hϖ C (t_of s₁) (t_of s₂)]

private lemma chartS_over (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    {U_sub : AffinoidSubdomain (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))}
    {t : T_cover hϖ C} (hle : U_sub ≤ U_cover hϖ C t) :
    (Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict hle).toRingHom) ≫
        stdCoverChartMorph hϖ C t) ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom =
      Spec.map (CommRingCat.ofHom ((algebraMap (DVRFrac V E) U_sub.sections).comp
        (WithVal.equiv (dvrValuation V E)).symm.toRingHom)) := by
  dsimp only [stdCoverChartMorph]
  rw [Category.assoc, Category.assoc, C.chartMorph_over,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext e
  change AffinoidSubdomain.restrict hle (toStdCover hϖ C t
    (algebraMap (DVRFrac V E) _ ((WithVal.equiv (dvrValuation V E)).symm e))) = _
  rw [AlgHom.commutes, AlgHom.commutes]; rfl

/-- Given a linear system `L` on `A_E`, lifts its coordinate sections to unit-ideal-generating
sections `F_unit : κ → P₁` on the unit poly-torus and builds an `E`-linear Fourier expansion map
`fourier : L.H0 E →ₗ[E] P₁` sending `coordSection hL j` to `F_unit j`. -/
theorem exists_unitTorus_fourier_of_linearSystem
    (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) {κ : Type}
    (L : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (hL : L.IsLinearSystem) :
    let K := DVRFrac V E
    let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
    let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
    let : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
    let : Module E P₁ := Module.compHom P₁
      ((algebraMap K P₁).comp (WithVal.equiv (dvrValuation V E)).symm.toRingHom)
    ∃ (S : Finset P₁) (_ : S.Nonempty) (hS_span : Ideal.span (S : Set P₁) = ⊤)
      (t_of : S → T_cover hϖ C)
      (hV_le : ∀ s : S, standardRational hA₁ hS_span s ≤ U_cover hϖ C (t_of s))
      (idx : S → κ) (F_unit : κ → P₁)
      (u_s : ∀ s : S, ((standardRational hA₁ hS_span s).sections)ˣ)
      (fourier : L.H0 E →ₗ[E] P₁),
      let V_ref := standardRational hA₁ hS_span
      let chartS : ∀ s : S, Spec (.of (V_ref s).sections) ⟶
          ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
        fun s ↦ Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict (hV_le s)).toRingHom) ≫
          stdCoverChartMorph hϖ C (t_of s)
      Ideal.span (Set.range F_unit) = ⊤ ∧
      (∀ (s : S) (j : κ), (V_ref s).toSections (F_unit j) =
        (u_s s : (V_ref s).sections) * L.transition (idx s) j (.of (V_ref s).sections) (chartS s)) ∧
      (∀ s : S, L.IsHomogeneousCoords (chartS s) fun j : κ ↦ (V_ref s).toSections (F_unit j)) ∧
      (∀ (σ : L.H0 E) (s : S), (V_ref s).toSections (fourier σ) =
        (u_s s : (V_ref s).sections) * σ.1 (idx s) (.of (V_ref s).sections) (chartS s)) ∧
      (∀ j : κ, fourier (New.Variety.coordSection hL j) = F_unit j) := by
  classical
  let K := DVRFrac V E
  let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
  let hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  let : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
  let : Module E P₁ := Module.compHom P₁
    ((algebraMap K P₁).comp (WithVal.equiv (dvrValuation V E)).symm.toRingHom)
  obtain ⟨S, hS, hS_span, t_of, hV_le, idx, hLands, hGlue⟩ :=
    exists_refined_cover_into_opens hϖ C L.opens L.cover
  let V_ref := standardRational hA₁ hS_span
  let chartS : ∀ s : S, Spec (.of (V_ref s).sections) ⟶
      ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
    fun s ↦ Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict (hV_le s)).toRingHom) ≫
      stdCoverChartMorph hϖ C (t_of s)
  let r (s : S) (j : κ) : (V_ref s).sections :=
    L.transition (idx s) j (.of (V_ref s).sections) (chartS s)
  have hr_idx (s : S) : r s (idx s) = 1 :=
    L.transition_self (idx s) (.of (V_ref s).sections) (chartS s) (hLands s)
  have hr_cocycle (s₁ s₂ : S) (j : κ) :
      AffinoidSubdomain.restrict (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁) (r s₁ j) =
        AffinoidSubdomain.restrict (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁) (r s₁ (idx s₂)) *
          AffinoidSubdomain.restrict (inf_le_right : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₂) (r s₂ j) := by
    let φ₁ := CommRingCat.ofHom (AffinoidSubdomain.restrict (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁)).toRingHom
    let φ₂ := CommRingCat.ofHom (AffinoidSubdomain.restrict (inf_le_right : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₂)).toRingHom
    let p₁₂ := Spec.map φ₁ ≫ chartS s₁
    have hp₁₂_eq : p₁₂ = Spec.map φ₂ ≫ chartS s₂ := hGlue s₁ s₂
    have hp₁ : New.LandsIn p₁₂ (L.opens (idx s₁)) := (hLands s₁).comp _
    have hp₂ : New.LandsIn p₁₂ (L.opens (idx s₂)) := hp₁₂_eq ▸ (hLands s₂).comp _
    have h1 := hL.isRegularOn_transition (idx s₁) j φ₁ (chartS s₁) (hLands s₁)
    have h2 := hL.isRegularOn_transition (idx s₁) (idx s₂) φ₁ (chartS s₁) (hLands s₁)
    have h3 := hL.isRegularOn_transition (idx s₂) j φ₂ (chartS s₂) (hLands s₂)
    change φ₁ (r s₁ j) = φ₁ (r s₁ (idx s₂)) * φ₂ (r s₂ j)
    rw [← h1, ← h2, ← h3, ← hp₁₂_eq]
    exact (hL.isSection j).2 (idx s₁) (idx s₂) _ p₁₂ hp₁ hp₂
  obtain ⟨F_unit, u_s, hF_eq, hF_span⟩ :=
    exists_global_sections_of_projective_ratios_unitTorus g hS hS_span V_ref
      (mem_standardRational hA₁ hS_span) idx r hr_idx hr_cocycle
  have hHomog (s : S) : L.IsHomogeneousCoords (chartS s) fun j : κ ↦ (V_ref s).toSections (F_unit j) := by
    have hvec : (fun j : κ ↦ (V_ref s).toSections (F_unit j)) = (u_s s : (V_ref s).sections) • r s :=
      funext fun j ↦ hF_eq s j
    rw [hvec]
    exact (hL.isHomogeneousCoords_transition (hLands s)).smul (u_s s).isUnit
  have hgluing (σ : L.H0 E) : ∃! f : P₁, ∀ s : S,
      (V_ref s).toSections f = (u_s s : (V_ref s).sections) * σ.1 (idx s) (.of (V_ref s).sections) (chartS s) := by
    refine existsUnique_gluing_of_standardCover hS hS_span V_ref (mem_standardRational hA₁ hS_span)
      (fun s ↦ (u_s s : (V_ref s).sections) * σ.1 (idx s) (.of (V_ref s).sections) (chartS s))
      fun s₁ s₂ ↦ ?_
    let φ₁ := CommRingCat.ofHom (AffinoidSubdomain.restrict (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁)).toRingHom
    let φ₂ := CommRingCat.ofHom (AffinoidSubdomain.restrict (inf_le_right : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₂)).toRingHom
    let p₁₂ := Spec.map φ₁ ≫ chartS s₁
    have hp₁₂_eq : p₁₂ = Spec.map φ₂ ≫ chartS s₂ := hGlue s₁ s₂
    have hp₁ : New.LandsIn p₁₂ (L.opens (idx s₁)) := (hLands s₁).comp _
    have hp₂ : New.LandsIn p₁₂ (L.opens (idx s₂)) := hp₁₂_eq ▸ (hLands s₂).comp _
    have hu_eq : φ₂ (u_s s₂ : (V_ref s₂).sections) =
        φ₁ (u_s s₁ : (V_ref s₁).sections) * φ₁ (r s₁ (idx s₂)) := by
      have hs₁ := congrArg (AffinoidSubdomain.restrict (inf_le_left : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₁))
        (hF_eq s₁ (idx s₂))
      have hs₂ := congrArg (AffinoidSubdomain.restrict (inf_le_right : V_ref s₁ ⊓ V_ref s₂ ≤ V_ref s₂))
        (hF_eq s₂ (idx s₂))
      rw [AffinoidSubdomain.restrict_toSections] at hs₁ hs₂
      rw [hr_idx s₂, mul_one] at hs₂
      exact hs₂.symm.trans (hs₁.trans (map_mul _ _ _))
    have hs₁_reg := σ.2.1.1 (idx s₁) φ₁ (chartS s₁) (hLands s₁)
    have hs₂_reg := σ.2.1.1 (idx s₂) φ₂ (chartS s₂) (hLands s₂)
    have htr_reg := hL.isRegularOn_transition (idx s₁) (idx s₂) φ₁ (chartS s₁) (hLands s₁)
    have hsec := σ.2.1.2 (idx s₁) (idx s₂) (.of (V_ref s₁ ⊓ V_ref s₂).sections) p₁₂ hp₁ hp₂
    change φ₁ ((u_s s₁ : (V_ref s₁).sections) * σ.1 (idx s₁) (.of (V_ref s₁).sections) (chartS s₁)) =
      φ₂ ((u_s s₂ : (V_ref s₂).sections) * σ.1 (idx s₂) (.of (V_ref s₂).sections) (chartS s₂))
    rw [map_mul, map_mul, ← hs₁_reg, ← hs₂_reg, ← hp₁₂_eq, hsec]
    change φ₁ (u_s s₁ : (V_ref s₁).sections) *
        (L.transition (idx s₁) (idx s₂) (.of (V_ref s₁ ⊓ V_ref s₂).sections) (Spec.map φ₁ ≫ chartS s₁) *
          σ.1 (idx s₂) (.of (V_ref s₁ ⊓ V_ref s₂).sections) p₁₂) = _
    rw [htr_reg, ← mul_assoc, ← hu_eq]
  let fourierFun (σ : L.H0 E) : P₁ := (hgluing σ).exists.choose
  have hfourier_spec (σ : L.H0 E) (s : S) :
      (V_ref s).toSections (fourierFun σ) =
        (u_s s : (V_ref s).sections) * σ.1 (idx s) (.of (V_ref s).sections) (chartS s) :=
    (hgluing σ).exists.choose_spec s
  let fourier : L.H0 E →ₗ[E] P₁ :=
    { toFun := fourierFun
      map_add' := fun σ₁ σ₂ ↦ (hgluing (σ₁ + σ₂)).unique (fun s ↦ by
        rw [hfourier_spec (σ₁ + σ₂) s]) (fun s ↦ by
        rw [map_add, hfourier_spec σ₁ s, hfourier_spec σ₂ s, ← mul_add]; rfl)
      map_smul' := fun e σ ↦ (hgluing (e • σ)).unique (fun s ↦ by
        rw [hfourier_spec (e • σ) s]) (fun s ↦ by
        change (V_ref s).toSections (algebraMap K P₁ ((WithVal.equiv (dvrValuation V E)).symm e) *
          fourierFun σ) = _
        rw [map_mul, AlgHom.commutes, hfourier_spec σ s]
        have hover := chartS_over hϖ C (hV_le s)
        have hpre : (Spec.preimage (chartS s ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom)).hom e =
            algebraMap K (V_ref s).sections ((WithVal.equiv (dvrValuation V E)).symm e) := by
          have hmap : Spec.preimage (chartS s ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom) =
              CommRingCat.ofHom ((algebraMap K (V_ref s).sections).comp
                (WithVal.equiv (dvrValuation V E)).symm.toRingHom) := by
            change Spec.preimage ((Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict (hV_le s)).toRingHom) ≫
              stdCoverChartMorph hϖ C (t_of s)) ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom) = _
            apply Spec.map_injective; rw [Spec.map_preimage]; exact hover
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmap) e
        change _ = (u_s s : (V_ref s).sections) *
          ((Spec.preimage (chartS s ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom)).hom e *
            σ.1 (idx s) (.of (V_ref s).sections) (chartS s))
        rw [hpre, mul_left_comm] ) }
  refine ⟨S, hS, hS_span, t_of, hV_le, idx, F_unit, u_s, fourier,
    hF_span, hF_eq, hHomog, hfourier_spec, fun j ↦ ?_⟩
  exact (hgluing (New.Variety.coordSection hL j)).unique
    (fun s ↦ hfourier_spec _ s) (fun s ↦ hF_eq s j)

end FourierAlgebraic

end Lib.AlgebraicGeometry.Degeneration
