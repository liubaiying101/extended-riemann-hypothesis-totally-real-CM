module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend
public import Lib.AlgebraicGeometry.Degeneration.BoxProjectiveTrivialize
public import Lib.AlgebraicGeometry.Degeneration.FactorOfAutomorphy
public import Lib.AlgebraicGeometry.Degeneration.ParallelogramBoxTrivialize
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreAux
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreHelpers
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCorePeriod
public import Lib.AlgebraicGeometry.Degeneration.UnitTorusSpecHom
import Lib.AlgebraicGeometry.Degeneration.BLExtendUnitHom
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Core Uniformization Data Over a Finite Extension (`UniformizationCore`)

Constructs `UniformizationCoreWitness` over a finite Galois extension `F₁ / K₁ / DVRFrac V E`:
the Tate period lattice `(F₁, π_box, u_F₁, b)`, the thick torus hom `u_gF₁`, the `δ_thin`
trivialization of `L_{F₁}` on `symmBox q 2`, the box morphism `u_box` on `unitBox q 0`,
and the `{0, 1}^g`-box triviality `h01`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section Construction

/-- Constructs core uniformization data over some finite Galois extension `F₁ / E` of `DVRFrac V E`. -/
theorem exists_uniformization_core_data
    (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)]
    [Field E] [Algebra V E] [IsFractionRing V E] [CharZero E]
    {g : ℕ} (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] [IsSeparated 𝒜.hom] [Smooth 𝒜.hom]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)]
    [SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom]
    (ϖ : V) (hϖ : Irreducible ϖ)
    (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
      (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
    [IsOpenImmersion j.left] [IsMonHom j] {κ : Type} [Fintype κ]
    (L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (hL_E : L_E.IsProjEmbedding ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom)
    {M_tor : ℕ} (hM_tor : 0 < M_tor) :
    ∃ (F₁ : Type) (_ : NontriviallyNormedField F₁) (_ : IsUltrametricDist F₁) (_ : CompleteSpace F₁)
      (_ : CharZero F₁) (_ : NormedAlgebra (DVRFrac V E) F₁) (_ : Module.Finite (DVRFrac V E) F₁)
      (_ : Algebra E F₁), Nonempty (UniformizationCoreWitness (g := g) V E 𝒜 L_E M_tor F₁) := by
  classical
  let K := DVRFrac V E; let A_K := genericFiberDVRFrac V E 𝒜; let isoKE := genericFiberDVRFracIsoE V E 𝒜; let L_K := L_E.pull isoKE.hom
  have : IsCommMonObj A_K := isCommMonObj_genericFiberDVRFrac 𝒜; have : SmoothOfRelativeDimension g A_K.hom := smoothOfRelativeDimension_genericFiberDVRFrac 𝒜
  have hL_K : L_K.IsProjEmbedding A_K.hom := hL_E.of_isPullback (isPullback_genericFiberDVRFracIsoE_hom V E 𝒜)
  obtain ⟨C⟩ := exists_torusAffineCover (V := V) (E := E) (𝒜 := 𝒜) (ϖ := ϖ) hϖ j
  obtain ⟨F_unit, u_spec, hF_span, hu_spec_over, hF_coords, hu_spec_eval⟩ := exists_unitTorus_specHom hϖ C L_E hL_E
  let u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A_K := Over.homMk u_spec hu_spec_over
  have hu_mul : ∀ x y : unitTorusSubgroup K g,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (x * y).1 (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) y.1 (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit) := fun x y ↦ by
    have hev (z : unitTorusSubgroup K g) : specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) z.1 (fun i ↦ ⟨(z.2 i).ge, (z.2 i).le⟩)) ≫ u_unit =
        unitTorusPtK hϖ C K z := Over.OverMorphism.ext (by change Spec.map (CommRingCat.ofHom (polyUnitEval V E K z).toRingHom) ≫ u_spec = _; exact hu_spec_eval K z)
    rw [hev (x * y), (unitTorusPtK hϖ C K).map_mul, hev x, hev y]
  let ϖ_K : K := algebraMap V K ϖ
  have hϖK0 : 0 < ‖ϖ_K‖ := by dsimp [ϖ_K]; rw [norm_uniformizer_eq hϖ]; norm_num
  have hϖK1 : ‖ϖ_K‖ < 1 := by dsimp [ϖ_K]; rw [norm_uniformizer_eq hϖ]; norm_num
  obtain ⟨K₁, hK₁F, hK₁A, hK₁M, r_g, r_h, hr_gu, hmul, hle, hr_g_strict, hr_h_strict, u_g, hu_g_hom, hu_g_res⟩ :=
    exists_thick_torus_hom_over_ext ϖ_K hϖK0 hϖK1 A_K L_K hL_K u_unit F_unit hF_span hF_coords hu_mul
  let : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁; have : IsUltrametricDist K₁ := isUltrametricDist_spectralNorm K K₁
  have : CompleteSpace K₁ := completeSpace_spectralNorm K K₁; let : NormedAlgebra K K₁ := spectralNorm.normedAlgebra K K₁
  have : CharZero K₁ := ⟨fun a b h ↦ Nat.cast_injective (R := K) ((algebraMap K K₁).injective (by simpa using h))⟩
  let A_K₁ := (Over.pullback (Spec.algebraMap K K₁)).obj A_K
  have : IsCommMonObj A_K₁ := ((Over.pullback (Spec.algebraMap K K₁)).mapCommMon.obj ⟨A_K⟩).comm
  have : SmoothOfRelativeDimension g A_K₁.hom :=
    (AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback A_K.hom (Spec.algebraMap K K₁)) inferInstance
  let L_K₁ := L_K.pull (Limits.pullback.fst A_K.hom (Spec.algebraMap K K₁))
  have hL_K₁ : L_K₁.IsProjEmbedding A_K₁.hom := hL_K.of_isPullback (IsPullback.of_hasPullback A_K.hom (Spec.algebraMap K K₁))
  let u_h : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_h)) ⟶ A_K₁ := specOver (Polyannulus.restrict hle) ≫ u_g
  have hr_hu : PolyannulusRadii.unit g ≤ r_h := fun i ↦ ⟨(hr_h_strict i).1.le, (hr_h_strict i).2.le⟩
  obtain ⟨δ_thin, hδ_thin, hthin_triv⟩ := exists_thin_projective_sections_of_spec_hom hr_hu u_h.left L_K₁ hL_K₁.isLinearSystem
  let T : Finset ℝ := insert ((3 / 4 : ℝ) ^ 2) (insert δ_thin (Finset.univ.image (fun i : Fin g ↦ r_h.ρ i) ∪ Finset.univ.image (fun i : Fin g ↦ (r_h.R i)⁻¹)))
  have hc_lt : T.max' (Finset.insert_nonempty _ _) < 1 := (Finset.max'_lt_iff _ _).mpr fun y hy ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> [norm_num; exact hδ_thin.2; exact (hr_h_strict i).1; exact inv_lt_one_of_one_lt₀ (hr_h_strict i).2]
  let ϖ₁ : K₁ := algebraMap K K₁ ϖ_K; have hϖ₁0 : 0 < ‖ϖ₁‖ := (norm_algebraMap' K₁ ϖ_K).symm ▸ hϖK0; have hϖ₁1 : ‖ϖ₁‖ < 1 := (norm_algebraMap' K₁ ϖ_K).symm ▸ hϖK1
  obtain ⟨m_rat, hm_rat, hc_lt_q2⟩ := exists_mrat_pow_gt hϖ₁0 hc_lt
  let q := ‖ϖ₁‖ ^ (1 / (m_rat : ℝ)); have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ₁0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ₁0.le hϖ₁1 (by positivity)
  have hc_lt_q2' (y : ℝ) (hy : y ∈ T) : y < q ^ 2 := (T.le_max' y hy).trans_lt hc_lt_q2
  have hq34 : (3 / 4 : ℝ) < q := by have hsq := hc_lt_q2' ((3 / 4 : ℝ) ^ 2) (Finset.mem_insert_self _ _); nlinarith [sq_nonneg (q - 3 / 4)]
  have hδ_thin_le_q2 : δ_thin ≤ q ^ 2 := (hc_lt_q2' δ_thin (by simp [T])).le; have hrh_ρ (i : Fin g) : r_h.ρ i < q ^ 2 := hc_lt_q2' (r_h.ρ i) (by simp [T])
  have hrh_R (i : Fin g) : (q ^ 2)⁻¹ < r_h.R i := (inv_lt_iff_one_lt_mul₀ (pow_pos hq0 2)).mpr (by
    have := (inv_lt_iff_one_lt_mul₀ ((r_h.pos i).trans_le (r_h.le i))).mp (hc_lt_q2' (r_h.R i)⁻¹ (by simp [T])); nlinarith)
  let δ := (3 / 2 : ℝ) * (1 - q)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  have hq2_le : q ^ 2 ≤ 1 - δ := by dsimp only [δ]; nlinarith
  have hq2_inv : 1 + δ ≤ (q ^ 2)⁻¹ := by dsimp only [δ]; rw [inv_eq_one_div, le_div_iff₀ (pow_pos hq0 2)]; nlinarith
  have hq_lo : 1 - δ ≤ q := by dsimp only [δ]; linarith
  have hq_hi : q ≤ 1 + δ := by dsimp only [δ]; linarith
  let r_s2 := symmBox q hq0 hq1 g 2
  have hr_symm2_h : r_s2 ≤ r_h := fun i ↦ by simp only [r_s2, boxRadii, zpow_neg, zpow_natCast]; exact ⟨(hrh_ρ i).le, (hrh_R i).le⟩
  have hr_s2_u : PolyannulusRadii.unit g ≤ r_s2 := fun _ ↦ by
    simp only [PolyannulusRadii.unit, r_s2, boxRadii, zpow_neg, zpow_natCast]; exact ⟨(sq_le_one_iff₀ hq0.le).mpr hq1.le, (one_le_inv₀ (pow_pos hq0 2)).mpr ((sq_le_one_iff₀ hq0.le).mpr hq1.le)⟩
  have hr_s2_aff : TauCeti.IsAffinoidAlgebra K₁ (Polyannulus K₁ g r_s2) := isAffinoidAlgebra_polyannulus_of_ratPower ⟨ϖ₁, hϖ₁0, hϖ₁1, m_rat, hm_rat, fun _ ↦ 2, fun _ ↦ -2, fun _ ↦ by
    simp only [r_s2, boxRadii, q, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hϖ₁0.le, ← Real.rpow_neg hϖ₁0.le]
    exact ⟨congrArg (‖ϖ₁‖ ^ ·) (by push_cast; ring), congrArg (‖ϖ₁‖ ^ ·) (by push_cast; ring)⟩⟩
  let u_s2 : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_s2)) ⟶ A_K₁ := specOver (K := K₁) (Polyannulus.restrict hr_symm2_h) ≫ u_h
  have hδ_lo' (i : Fin g) : r_s2.ρ i ≤ 1 - δ := by simpa [r_s2, symmBox, boxRadii] using hq2_le
  have hδ_hi' (i : Fin g) : 1 + δ ≤ r_s2.R i := by simpa [r_s2, symmBox, boxRadii] using hq2_inv
  let idOver (F : Type) [CommRing F] : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Over.mk (Spec.algebraMap F F) := Over.homMk (𝟙 _) (by dsimp [Spec.algebraMap]; simp)
  have hidL (F : Type) [CommRing F] : (idOver F).left = 𝟙 _ := rfl
  have h_pt (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F]
      (z : Fin g → Fˣ) (hz : ∀ i, r_s2.ρ i ≤ ‖(z i : F)‖ ∧ ‖(z i : F)‖ ≤ r_s2.R i) :
      thickEvalPt A_K₁ u_s2 F z hz = idOver F ≫ specOver (K := F) (Polyannulus.eval (L := F) r_g z (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hz)) ≫ baseChangePolyPt K₁ F A_K₁ u_g := by
    refine Over.OverMorphism.ext (Limits.pullback.hom_ext ?_ ((Over.w (thickEvalPt A_K₁ u_s2 F z hz)).trans (Over.w _).symm))
    have hrhs : (idOver F ≫ specOver (K := F) (Polyannulus.eval (L := F) r_g z (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hz)) ≫ baseChangePolyPt K₁ F A_K₁ u_g).left ≫
        Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F) = Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F) r_g z (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hz)).toRingHom) ≫ u_g.left := by
      rw [Over.comp_left, hidL, Category.id_comp, specOver_eval_baseChangePolyPt_left_fst]; rfl
    rw [thickEvalPt_fst, hrhs]; simp only [u_s2, u_h, Over.comp_left, specOver, Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  have h_mul (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F] :
      let : NormedField F := spectralNorm.normedField K₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
      let : CompleteSpace F := completeSpace_spectralNorm K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
      ∀ x y (hx : x ∈ torusPolyannulus F g δ) (hy : y ∈ torusPolyannulus F g δ) (hxy : x * y ∈ torusPolyannulus F g δ),
        thickEvalPt A_K₁ u_s2 F (x * y) (fun i ↦ ⟨(hδ_lo' i).trans (hxy i).1, (hxy i).2.trans (hδ_hi' i)⟩) =
        thickEvalPt A_K₁ u_s2 F x (fun i ↦ ⟨(hδ_lo' i).trans (hx i).1, (hx i).2.trans (hδ_hi' i)⟩) *
        thickEvalPt A_K₁ u_s2 F y (fun i ↦ ⟨(hδ_lo' i).trans (hy i).1, (hy i).2.trans (hδ_hi' i)⟩) := by
    intro _ i2 i3 i4 x y hx hy hxy; let _ : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField K₁ F; let _ := i2; let _ := i3; let _ := i4
    rw [h_pt F (x * y) _, h_pt F x _, h_pt F y _, (hu_g_hom.baseChange F).eval_mul F x y
      (PolyannulusRadii.mem_of_le hr_symm2_h fun i ↦ ⟨(hδ_lo' i).trans (hx i).1, (hx i).2.trans (hδ_hi' i)⟩)
      (PolyannulusRadii.mem_of_le hr_symm2_h fun i ↦ ⟨(hδ_lo' i).trans (hy i).1, (hy i).2.trans (hδ_hi' i)⟩), MonObj.comp_mul]
  have h_unit_inj (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F] :
      let : NormedField F := spectralNorm.normedField K₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
      let : CompleteSpace F := completeSpace_spectralNorm K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
      ∀ x (hx : x ∈ unitTorusSubgroup F g) y (hy : y ∈ unitTorusSubgroup F g),
        thickEvalPt A_K₁ u_s2 F x (fun i ↦ ⟨(hδ_lo' i).trans ((sub_le_self 1 hδ0.le).trans_eq (hx i).symm), (hx i).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi' i))⟩) =
        thickEvalPt A_K₁ u_s2 F y (fun i ↦ ⟨(hδ_lo' i).trans ((sub_le_self 1 hδ0.le).trans_eq (hy i).symm), (hy i).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi' i))⟩) → x = y := by
    intro _ i2 i3 i4; let _ : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField K₁ F; let _ := i2; let _ := i3; let _ := i4
    let : Algebra K F := (RingHom.comp (algebraMap K₁ F) (algebraMap K K₁)).toAlgebra; let : IsScalarTower K K₁ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : NormedAlgebra K F := { norm_smul_le := fun _ _ ↦ by rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply K K₁ F, norm_algebraMap', norm_algebraMap'] }
    have hev (z : unitTorusSubgroup F g) (hz : ∀ i, r_s2.ρ i ≤ ‖(z.1 i : F)‖ ∧ ‖(z.1 i : F)‖ ≤ r_s2.R i) :
        (thickEvalPt A_K₁ u_s2 F z.1 hz).left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F) ≫ Limits.pullback.fst A_K.hom (Spec.algebraMap K K₁) = (unitTorusPtK hϖ C F z).left := by
      have hz_u : ∀ i, (PolyannulusRadii.unit g).ρ i ≤ ‖(z.1 i : F)‖ ∧ ‖(z.1 i : F)‖ ≤ (PolyannulusRadii.unit g).R i := fun i ↦ ⟨(z.2 i).ge, (z.2 i).le⟩
      rw [h_pt F z.1 hz, Over.comp_left, hidL, Category.id_comp, ← Category.assoc _ (Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F)), specOver_eval_baseChangePolyPt_left_fst]
      simp only [Over.comp_left, specOver, Over.homMk_left]
      have hres : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F) r_g z.1 (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hz)).toRingHom) ≫ u_g.left =
          Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) z.1 hz_u).toRingHom) ≫ (specOver (K := K₁) (Polyannulus.restrict hr_gu) ≫ u_g).left := by
        simp only [Over.comp_left, specOver, Over.homMk_left]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
      rw [hres, Category.assoc, hu_g_res, baseChangePolyPt_left_fst, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show ((Polyannulus.eval (L := F) (PolyannulusRadii.unit g) z.1 hz_u).toRingHom.comp (polyannulusMap (L := K₁) (PolyannulusRadii.unit g))) =
          (polyUnitEval V E F z).toRingHom from RingHom.ext fun f ↦ eval_polyannulusMap _ z.1 hz_u f]
      exact hu_spec_eval F z
    intro x hx y hy hxy; have hpt := congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A_K₁ ↦ p.left ≫ Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _) hxy
    rw [hev ⟨x, hx⟩ _, hev ⟨y, hy⟩ _] at hpt; exact congrArg Subtype.val (unitTorusPtK_injective hϖ C F (Over.OverMorphism.ext hpt))
  have h1s (i : Fin g) : r_s2.ρ i ≤ ‖((1 : Fin g → K₁ˣ) i : K₁)‖ ∧ ‖((1 : Fin g → K₁ˣ) i : K₁)‖ ≤ r_s2.R i :=
    ⟨(hδ_lo' i).trans (by simp [hδ0.le]), (by simp [hδ0.le] : ‖((1 : Fin g → K₁ˣ) i : K₁)‖ ≤ 1 + δ).trans (hδ_hi' i)⟩
  have h_one : thickEvalPt A_K₁ u_s2 K₁ 1 h1s = 1 := by
    have h1e : thickEvalPt A_K₁ u_s2 K₁ 1 h1s = thickEvalPt A_K₁ u_s2 K₁ 1 h1s * thickEvalPt A_K₁ u_s2 K₁ 1 h1s := by
      rw [h_pt K₁ 1 h1s]; simpa [MonObj.comp_mul, mul_one] using congrArg (idOver K₁ ≫ ·) ((hu_g_hom.baseChange K₁).eval_mul K₁ 1 1 (PolyannulusRadii.mem_of_le hr_symm2_h h1s) (PolyannulusRadii.mem_of_le hr_symm2_h h1s))
    exact (mul_left_cancel ((mul_one _).trans h1e)).symm
  obtain ⟨F₁, hF₁F, hF₁A, hF₁M, π_box, u_F₁c, hπ_norm, hu_F₁c, b_c, hb_lin, hb_span, hb_roots, hζ, hcard⟩ :=
    exists_galois_period_lattice_of_thick_hom (V := V) (E := E) ϖ₁ hϖ₁0 hϖ₁1 hm_rat A_K₁ L_K₁ hL_K₁ hr_s2_u hr_s2_aff hδ0 hδ1 hδ_lo' hδ_hi' u_s2 h_mul h_unit_inj h_one hM_tor
  let : NontriviallyNormedField F₁ := spectralNorm.nontriviallyNormedField K₁ F₁; have : IsUltrametricDist F₁ := isUltrametricDist_spectralNorm K₁ F₁
  have : CompleteSpace F₁ := completeSpace_spectralNorm K₁ F₁; let : NormedAlgebra K₁ F₁ := spectralNorm.normedAlgebra K₁ F₁
  let : Algebra K F₁ := (RingHom.comp (algebraMap K₁ F₁) (algebraMap K K₁)).toAlgebra; have : IsScalarTower K K₁ F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have hFin_K : Module.Finite K F₁ := Module.Finite.trans K₁ F₁
  let instNA_K : NormedAlgebra K F₁ := { norm_smul_le := fun _ _ ↦ by rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply K K₁ F₁, norm_algebraMap', norm_algebraMap'] }
  have : CharZero F₁ := ⟨fun a b h ↦ Nat.cast_injective (R := K₁) ((algebraMap K₁ F₁).injective (by simpa using h))⟩
  let : Algebra E F₁ := (RingHom.comp (algebraMap K F₁) (WithVal.equiv (dvrValuation V E)).symm.toRingHom).toAlgebra
  have hAlgCompat : ∀ c : E, algebraMap E F₁ c = @algebraMap K F₁ _ _ instNA_K.toAlgebra ((WithVal.equiv (dvrValuation V E)).symm c) := fun _ ↦ rfl
  let hid : Spec.algebraMap K₁ F₁ ≫ Spec.algebraMap K₁ K₁ = Spec.algebraMap K₁ F₁ := by dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let g_step := ((Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hid)).app (Grp.mk A_K₁)).symm
  have hg_step : g_step.hom.hom.hom = ((Over.pullbackCompIsoOfEq hid).inv.app A_K₁) := by
    simp only [g_step, Iso.symm_hom, Iso.app_inv, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Grp.comp', Mon.comp_hom', Functor.mapGrpCompIso_hom_app_hom_hom, Functor.mapGrpNatIso_inv_app_hom_hom]; exact Category.comp_id _
  let e_step := ((Over.pullbackCompIsoOfEq hid).app A_K₁).symm
  let e_tower := isoTowerToE (V := V) (E := E) (K₁ := K₁) (E₁ := K₁) (F₁ := F₁) 𝒜 (fun c ↦ by simpa [IsScalarTower.algebraMap_apply K K₁ F₁] using hAlgCompat c)
  let e_F₁ := e_step ≪≫ e_tower
  have he_F₁_mon : IsMonHom e_F₁.hom := by
    let m1 : Mon.mk _ ⟶ Mon.mk _ := g_step.hom.hom; let m2 : Mon.mk _ ⟶ Mon.mk _ := { hom := e_tower.hom, isMonHom_hom := isMonHom_isoTowerToE_hom 𝒜 _ }
    have he_eq : e_step.hom = m1.hom := by dsimp only [m1]; rw [hg_step]; rfl
    change IsMonHom (e_step.hom ≫ e_tower.hom); rw [he_eq]; exact (m1 ≫ m2).isMonHom_hom
  have he_F₁_fst : e_F₁.hom.left ≫ Limits.pullback.fst _ (Spec.algebraMap E F₁) =
      Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) ≫ Limits.pullback.fst A_K.hom (Spec.algebraMap K K₁) ≫ isoKE.hom := by
    have hf := congrArg (· ≫ Limits.pullback.fst A_K.hom (Spec.algebraMap K K₁) ≫ isoKE.hom)
      (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst (a := Spec.algebraMap K₁ F₁) (b := Spec.algebraMap K₁ K₁) (d := Spec.algebraMap K₁ F₁) hid A_K₁)
    simp only [Category.assoc] at hf
    rw [Iso.trans_hom, Over.comp_left, Category.assoc, isoTowerToE_hom_left_fst, show e_step.hom.left = ((Over.pullbackCompIsoOfEq hid).inv.app A_K₁).left from rfl]
    exact hf
  let A_F₁ := (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)
  have : IsMonHom e_F₁.hom := he_F₁_mon
  have he_F₁_one : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁) ≫ e_F₁.hom = 1 := by
    change (CartesianMonoidalCategory.toUnit _ ≫ η[_]) ≫ e_F₁.hom = CartesianMonoidalCategory.toUnit _ ≫ η[_]; rw [Category.assoc, IsMonHom.one_hom]
  have he_F₁_mul {T : Over (Spec (CommRingCat.of F₁))} (x y : T ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁) :
      (x * y) ≫ e_F₁.hom = (x ≫ e_F₁.hom) * (y ≫ e_F₁.hom) := by
    change (CartesianMonoidalCategory.lift x y ≫ μ[_]) ≫ e_F₁.hom = CartesianMonoidalCategory.lift (x ≫ e_F₁.hom) (y ≫ e_F₁.hom) ≫ μ[_]
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  let postHom : (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) :=
    { toFun := (· ≫ e_F₁.hom), map_one' := he_F₁_one, map_mul' := he_F₁_mul }
  let u_F₁ := postHom.comp u_F₁c
  have hker_eq (x : Fin g → F₁ˣ) : x ∈ u_F₁.ker ↔ x ∈ u_F₁c.ker := by
    simp only [u_F₁, MonoidHom.mem_ker, MonoidHom.comp_apply, postHom, MonoidHom.coe_mk, OneHom.coe_mk]
    exact ⟨fun h ↦ by apply_fun (· ≫ e_F₁.inv) at h; simpa using h, fun h ↦ by rw [h]; exact he_F₁_one⟩
  let u_gF₁ : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_g)) ⟶ A_F₁ := baseChangePolyPt K₁ F₁ A_K₁ u_g ≫ e_F₁.hom
  have hu_gF₁_hom : IsPolyannulusGroupHom hmul hle u_gF₁ := by
    dsimp only [u_gF₁]; unfold IsPolyannulusGroupHom; rw [← Category.assoc, (hu_g_hom.baseChange F₁), he_F₁_mul, Category.assoc, Category.assoc]
  have hu_F₁_eval (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i) (hxδ : ∀ i, 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ) :
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r_g x hx).toRingHom) ≫ u_gF₁.left = (u_F₁ x).left := by
    dsimp only [u_F₁, postHom, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hu_F₁c x hxδ, h_pt F₁ x (fun i ↦ ⟨(hδ_lo' i).trans (hxδ i).1, (hxδ i).2.trans (hδ_hi' i)⟩)]
    simp only [u_gF₁, Over.comp_left, specOver, Over.homMk_left, hidL, Category.id_comp, Category.assoc]
  let ϖ_F₁ : F₁ := algebraMap K₁ F₁ ϖ₁; have hϖ0 : 0 < ‖ϖ_F₁‖ := (norm_algebraMap' F₁ ϖ₁).symm ▸ hϖ₁0
  have hϖ1 : ‖ϖ_F₁‖ < 1 := (norm_algebraMap' F₁ ϖ₁).symm ▸ hϖ₁1; have hq_eq : ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)) = q := by rw [norm_algebraMap']
  let qF := ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)); have hqF0 : 0 < qF := Real.rpow_pos_of_pos hϖ0 _; have hqF1 : qF < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
  let r_u0 := unitBox qF hqF0 hqF1 (0 : Fin g → ℤ); have h_u0_2 : r_u0 ≤ symmBox qF hqF0 hqF1 g 2 := unitBox_zero_le_symmBox hqF0 hqF1 g 2 (by omega)
  have hr_th : symmBox qF hqF0 hqF1 g 2 ≤ r_h := by simpa [qF, hq_eq] using hr_symm2_h
  have hr_s2_w : symmBox qF hqF0 hqF1 g 2 ≤ r_s2 := fun _ ↦ by simp only [symmBox, boxRadii, r_s2, qF, hq_eq]; exact ⟨le_rfl, le_rfl⟩
  let u_box : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_u0)) ⟶ A_F₁ := specOver (K := F₁) (Polyannulus.restrict (h_u0_2.trans (hr_th.trans hle))) ≫ u_gF₁
  have hu_box_eval (x : Fin g → F₁ˣ) (hx : ∀ i, r_u0.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_u0.R i) :
      Spec.map (CommRingCat.ofHom (Polyannulus.eval _ x hx).toRingHom) ≫ u_box.left = (u_F₁ x).left := by
    have h_del (i : Fin g) : 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ := by
      have hxi := hx i; simp only [r_u0, boxRadii, Pi.zero_apply, zero_add, zpow_one, zpow_zero, qF, hq_eq] at hxi; exact ⟨hq_lo.trans hxi.1, hxi.2.trans (by linarith)⟩
    rw [← hu_F₁_eval x (PolyannulusRadii.mem_of_le (h_u0_2.trans (hr_th.trans hle)) hx) h_del]
    simp only [u_box, Over.comp_left, specOver, Over.homMk_left]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3
  have hL_symm2_triv : ∃ G : κ → Polyannulus F₁ g r_s2, Ideal.span (Set.range G) = ⊤ ∧ ∀ (B : Type) [CommRing B] (ψ : Polyannulus F₁ g r_s2 →+* B),
      (L_E.pull (Limits.pullback.fst _ (Spec.algebraMap E F₁))).IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_symm2_h.trans hle)).toRingHom) ≫ u_gF₁.left) (fun j ↦ ψ (G j)) := by
    obtain ⟨G₁, hG₁_span, hG₁_coords⟩ := hthin_triv r_s2 hr_s2_u hr_symm2_h (fun _ ↦ by simp only [r_s2, boxRadii, zpow_neg, zpow_natCast]; exact ⟨hδ_thin_le_q2, inv_anti₀ hδ_thin.1 hδ_thin_le_q2⟩)
    let G : κ → Polyannulus F₁ g r_s2 := fun j ↦ polyannulusMap r_s2 (G₁ j)
    refine ⟨G, ?_, fun B _ ψ ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hG₁_span ⊢; obtain ⟨c, hc⟩ := hG₁_span
      exact ⟨fun j ↦ polyannulusMap _ (c j), by simpa [G, map_sum, map_mul, map_one] using congrArg (polyannulusMap (K := K₁) (L := F₁) r_s2) hc⟩
    · rw [New.LineBundle.IsHomogeneousCoords.pull_iff]
      have hcomp : (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_symm2_h.trans hle)).toRingHom) ≫ u_gF₁.left) ≫ Limits.pullback.fst _ (Spec.algebraMap E F₁) =
          (Spec.map (CommRingCat.ofHom (ψ.comp (polyannulusMap (K := K₁) (L := F₁) r_s2))) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict hr_symm2_h).toRingHom) ≫ u_h.left) ≫ Limits.pullback.fst A_K.hom (Spec.algebraMap K K₁) ≫ isoKE.hom := by
        simp only [u_gF₁, Over.comp_left, Category.assoc, he_F₁_fst]; rw [← Category.assoc (baseChangePolyPt K₁ F₁ A_K₁ u_g).left, baseChangePolyPt_left_fst, Category.assoc,
          ← Category.assoc (Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_symm2_h.trans hle)).toRingHom)), ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          polyannulusMap_restrict, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc (Spec.map (CommRingCat.ofHom ψ)), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        simp only [u_h, Over.comp_left, specOver, Over.homMk_left, Category.assoc]
        rw [← Category.assoc (Spec.map (CommRingCat.ofHom (ψ.comp (polyannulusMap (K := K₁) (L := F₁) r_s2)))), ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Category.assoc (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [show ψ.comp ((polyannulusMap (K := K₁) (L := F₁) r_s2).comp (Polyannulus.restrict (hr_symm2_h.trans hle)).toRingHom) = ((ψ.comp (polyannulusMap (K := K₁) (L := F₁) r_s2)).comp (Polyannulus.restrict hr_symm2_h).toRingHom).comp (Polyannulus.restrict hle).toRingHom from RingHom.ext fun f ↦ congrArg ψ (Polyannulus.ext fun _ ↦ rfl), CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      rw [hcomp]; have hc := hG₁_coords B (ψ.comp (polyannulusMap (K := K₁) (L := F₁) r_s2)); rwa [New.LineBundle.IsHomogeneousCoords.pull_iff, New.LineBundle.IsHomogeneousCoords.pull_iff] at hc
  obtain ⟨G, hG_span, hG_coords⟩ := hL_symm2_triv
  let resW := (Polyannulus.restrict (K := F₁) hr_s2_w).toRingHom; let G_w : κ → Polyannulus F₁ g (symmBox qF hqF0 hqF1 g 2) := fun j ↦ resW (G j)
  have hG_w_span : Ideal.span (Set.range G_w) = ⊤ := by rw [show Set.range G_w = resW '' Set.range G from Set.range_comp resW G, ← Ideal.map_span, hG_span, Ideal.map_top]
  have hG_w_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus F₁ g (symmBox qF hqF0 hqF1 g 2) →+* B), (L_E.pull (Limits.pullback.fst _ (Spec.algebraMap E F₁))).IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_th.trans hle)).toRingHom) ≫ u_gF₁.left) (fun j ↦ ψ (G_w j)) := fun B _ ψ ↦ by
    rw [show Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_th.trans hle)).toRingHom) ≫ u_gF₁.left = Spec.map (CommRingCat.ofHom (ψ.comp resW)) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_symm2_h.trans hle)).toRingHom) ≫ u_gF₁.left from by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3]; exact hG_coords B (ψ.comp resW)
  have h_pic_w := picClass_eq_zero_of_forall_isHomogeneousCoords (Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_th.trans hle)).toRingHom) ≫ u_gF₁.left) G_w hG_w_coords
  rw [← New.Pic.pull_picClass] at h_pic_w
  refine ⟨F₁, inferInstance, inferInstance, inferInstance, inferInstance, instNA_K, hFin_K, inferInstance, ⟨{
    hAlgCompat := hAlgCompat, ϖ_F₁ := ϖ_F₁, hϖ0 := hϖ0, hϖ1 := hϖ1, m_rat := m_rat, hm_rat := hm_rat, π_box := π_box, hπ_box := by rw [hπ_norm]; exact hq_eq.symm
    u_F₁ := u_F₁, b := fun j ↦ ⟨(b_c j).1, (hker_eq _).mpr (b_c j).2⟩, hb_lin := hb_lin
    hb_span := by ext x; rw [hker_eq]; change x ∈ Subgroup.closure (Set.range fun j ↦ (b_c j).1) ↔ _; rw [hb_span]
    hb_roots := hb_roots, hζ_prim := hζ, hcard_roots := hcard, r_g := r_g, r_h := r_h, hr_gu := hr_gu, hr_hmul := hmul, hr_hle := hle
    hr_g_strict := hr_g_strict, hr_h_strict := hr_h_strict, hr_thick_h := hr_th, u_gF₁ := u_gF₁, hu_gF₁_hom := hu_gF₁_hom, δ := δ, hδ0 := hδ0, hδ1 := hδ1
    hδ_lo := fun _ ↦ by simp only [symmBox, boxRadii, zpow_neg, zpow_natCast, hq_eq]; exact hq2_le
    hδ_hi := fun _ ↦ by simp only [symmBox, boxRadii, zpow_neg, zpow_natCast, hq_eq]; exact hq2_inv
    hq_mem_δ := ⟨by rw [hq_eq]; exact hq_lo, by rw [hq_eq]; exact hq_hi⟩
    hq_inv_δ := by
      rw [hq_eq]; exact (inv_le_iff_one_le_mul₀ (by dsimp only [δ]; linarith)).mpr (by dsimp only [δ]; nlinarith)
    hu_inj_unit_fin := fun F₂ _ _ _ ↦
      let : NormedField F₂ := spectralNorm.normedField F₁ F₂
      let : IsUltrametricDist F₂ := isUltrametricDist_spectralNorm F₁ F₂
      let : CompleteSpace F₂ := completeSpace_spectralNorm F₁ F₂
      let : NormedAlgebra F₁ F₂ := spectralNorm.normedAlgebra F₁ F₂
      fun x hx hx_unit h1 ↦ by
      let ev₁ := Polyannulus.eval (K := F₁) (L := F₂) r_g x hx
      let : Algebra K₁ F₂ := (RingHom.comp (algebraMap F₁ F₂) (algebraMap K₁ F₁)).toAlgebra
      have : IsScalarTower K₁ F₁ F₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : Module.Finite K₁ F₂ := Module.Finite.trans F₁ F₂
      have : Algebra.IsAlgebraic K₁ F₂ := Algebra.IsAlgebraic.of_finite K₁ F₂
      have : Algebra.IsAlgebraic K₁ F₁ := Algebra.IsAlgebraic.of_finite K₁ F₁
      have : Algebra.IsAlgebraic F₁ F₂ := Algebra.IsAlgebraic.of_finite F₁ F₂
      have htow (z : F₂) : @norm F₂ (spectralNorm.normedField K₁ F₂).toNorm z = @norm F₂ (spectralNorm.normedField F₁ F₂).toNorm z :=
        norm_spectralNorm_tower (K₀ := K₁) (K₁ := F₁) (L := F₂) z
      have hev₁_tendsto (f : Polyannulus K₁ g r_g) (ε : ℝ) (hε : 0 < ε) :
          ∃ s₀ : Finset (Fin g → ℤ), ∀ s, s₀ ⊆ s →
            ‖(∑ m ∈ s, algebraMap K₁ F₂ (f.coeff m) * (evalChar m x).val) - ev₁ (polyannulusMap (K := K₁) (L := F₁) r_g f)‖ < ε := by
        have h := Metric.tendsto_nhds.mp (Polyannulus.summable_evalTerm r_g x hx (polyannulusMap (K := K₁) (L := F₁) r_g f)).hasSum ε hε
        obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp h
        refine ⟨s₀, fun s hs ↦ ?_⟩
        dsimp only [ev₁]
        rw [Polyannulus.eval_apply]
        simpa only [dist_eq_norm, polyannulusMap_coeff, ← IsScalarTower.algebraMap_apply K₁ F₁ F₂] using hs₀ s hs
      let : NormedField F₂ := spectralNorm.normedField K₁ F₂
      let : IsUltrametricDist F₂ := isUltrametricDist_spectralNorm K₁ F₂
      let : CompleteSpace F₂ := completeSpace_spectralNorm K₁ F₂
      let : NormedAlgebra K₁ F₂ := spectralNorm.normedAlgebra K₁ F₂
      have hx' : ∀ i, r_s2.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ r_s2.R i := fun i ↦ by
        rw [htow, hx_unit i]
        exact ⟨(hδ_lo' i).trans (sub_le_self 1 hδ0.le), (le_add_of_nonneg_right hδ0.le).trans (hδ_hi' i)⟩
      have hx_unit' : ∀ i, ‖(x i : F₂)‖ = 1 := fun i ↦ (htow _).trans (hx_unit i)
      refine h_unit_inj F₂ x hx_unit' 1 (fun _ ↦ norm_one) (Eq.trans ?_ (thickEvalPt_one A_K₁ u_s2 hδ0 hδ_lo' hδ_hi' h_one).symm)
      rw [thickEvalPt_eq_one_iff]
      let evK_g := Polyannulus.eval (K := K₁) (L := F₂) r_g x (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hx')
      have hev_left : Spec.map (CommRingCat.ofHom (Polyannulus.eval (K := K₁) (L := F₂) r_s2 x hx').toRingHom) ≫ u_s2.left =
          Spec.map (CommRingCat.ofHom evK_g.toRingHom) ≫ u_g.left := by
        simp only [u_s2, u_h, Over.comp_left, specOver, Over.homMk_left]
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
      have h_fst := congrArg (· ≫ e_F₁.inv.left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁)) h1
      have hlhs_f : (Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ u_gF₁.left) ≫
            e_F₁.inv.left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) =
          Spec.map (CommRingCat.ofHom evK_g.toRingHom) ≫ u_g.left := by
        have hu : u_gF₁.left ≫ e_F₁.inv.left = (baseChangePolyPt K₁ F₁ A_K₁ u_g).left := by
          dsimp only [u_gF₁]
          rw [Over.comp_left, Category.assoc, ← Over.comp_left, e_F₁.hom_inv_id, Over.id_left, Category.comp_id]
        have hev_map : ev₁.toRingHom.comp (polyannulusMap (K := K₁) (L := F₁) r_g) = evK_g.toRingHom := RingHom.ext fun f ↦ by
          have h1 : HasSum (fun m ↦ algebraMap K₁ F₂ (f.coeff m) * (evalChar m x).val) (ev₁ (polyannulusMap (K := K₁) (L := F₁) r_g f)) :=
            Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_atTop.mpr <|
              let ⟨s₀, hs₀⟩ := hev₁_tendsto f ε hε; ⟨s₀, fun s hs ↦ by rw [dist_eq_norm, htow]; exact hs₀ s hs⟩
          exact h1.unique (Polyannulus.summable_evalTerm r_g x (PolyannulusRadii.mem_of_le (hr_symm2_h.trans hle) hx') f).hasSum
        calc (Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ u_gF₁.left) ≫
              e_F₁.inv.left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁)
            = Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ (u_gF₁.left ≫ e_F₁.inv.left) ≫
                Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) := by
              rw [Category.assoc, ← Category.assoc u_gF₁.left]
          _ = Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ (baseChangePolyPt K₁ F₁ A_K₁ u_g).left ≫
                Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) :=
              congrArg (fun z ↦ Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ z ≫
                Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁)) hu
          _ = Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (polyannulusMap (K := K₁) (L := F₁) r_g)) ≫ u_g.left :=
              congrArg (fun z ↦ Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ z)
                (baseChangePolyPt_left_fst u_g)
          _ = (Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (polyannulusMap (K := K₁) (L := F₁) r_g))) ≫ u_g.left :=
              (Category.assoc _ _ _).symm
          _ = Spec.map (CommRingCat.ofHom (ev₁.toRingHom.comp (polyannulusMap (K := K₁) (L := F₁) r_g))) ≫ u_g.left := by
              rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          _ = Spec.map (CommRingCat.ofHom evK_g.toRingHom) ≫ u_g.left :=
              congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ) ≫ u_g.left) hev_map
      have hrhs_f : (Spec.algebraMap F₁ F₂ ≫ (η[A_F₁]).left) ≫ e_F₁.inv.left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) =
          Spec.algebraMap K₁ F₂ ≫ (η[A_K₁]).left := by
        have h1' : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁) =
            (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) ≫ e_F₁.inv := by
          have h := congrArg (· ≫ e_F₁.inv) he_F₁_one
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
        have h_one_inv : (η[A_F₁]).left ≫ e_F₁.inv.left =
            (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁).left := by
          simpa only [Over.comp_left, one_left_eq_eta] using congrArg Over.Hom.left h1'.symm
        have h1_fst : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁).left ≫
            Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) = Spec.algebraMap K₁ F₁ ≫ (η[A_K₁]).left :=
          (TauCeti.GroupScheme.pullback_mapGrp_one_left_fst (Spec.algebraMap K₁ F₁) (Grp.mk A_K₁)
            (Over.mk (𝟙 (Spec (CommRingCat.of F₁))))).trans (Category.id_comp _)
        have h_comp : Spec.algebraMap F₁ F₂ ≫ Spec.algebraMap K₁ F₁ = Spec.algebraMap K₁ F₂ := by
          dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        calc (Spec.algebraMap F₁ F₂ ≫ (η[A_F₁]).left) ≫ e_F₁.inv.left ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁)
            = Spec.algebraMap F₁ F₂ ≫ ((η[A_F₁]).left ≫ e_F₁.inv.left) ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) := by
              rw [Category.assoc, ← Category.assoc (η[A_F₁]).left]
          _ = Spec.algebraMap F₁ F₂ ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A_K₁).left ≫
                Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁) :=
              congrArg (fun z ↦ Spec.algebraMap F₁ F₂ ≫ z ≫ Limits.pullback.fst A_K₁.hom (Spec.algebraMap K₁ F₁)) h_one_inv
          _ = Spec.algebraMap F₁ F₂ ≫ Spec.algebraMap K₁ F₁ ≫ (η[A_K₁]).left :=
              congrArg (fun z ↦ Spec.algebraMap F₁ F₂ ≫ z) h1_fst
          _ = (Spec.algebraMap F₁ F₂ ≫ Spec.algebraMap K₁ F₁) ≫ (η[A_K₁]).left := (Category.assoc _ _ _).symm
          _ = Spec.algebraMap K₁ F₂ ≫ (η[A_K₁]).left :=
              congrArg (fun z ↦ z ≫ (η[A_K₁]).left) h_comp
      rw [hev_left, ← hlhs_f, h_fst, hrhs_f]
    hu_F₁_eval := hu_F₁_eval, u_box := u_box, hu_box_eq := rfl, hu_box_eval := hu_box_eval
    h01 := core_h01 A_F₁ (L_E.pull (Limits.pullback.fst _ (Spec.algebraMap E F₁))) u_gF₁ hu_gF₁_hom hqF0 hqF1 hδ0 ⟨by simpa only [qF, hq_eq] using hq_lo, by simpa only [qF, hq_eq] using hq_hi⟩
      hr_th (fun _ ↦ by simp only [symmBox, boxRadii, zpow_neg, zpow_natCast, qF, hq_eq]; exact hq2_le)
      (fun _ ↦ by simp only [symmBox, boxRadii, zpow_neg, zpow_natCast, qF, hq_eq]; exact hq2_inv) π_box (by rw [hπ_norm]; exact hq_eq.symm) u_F₁ hu_F₁_eval h_pic_w
    hu_inj_unit := fun x hx hu1 ↦ h_unit_inj F₁ x hx 1 (fun _ ↦ norm_one) (by
      rw [← hu_F₁c x (fun i ↦ ⟨(sub_le_self 1 hδ0.le).trans_eq (hx i).symm, (hx i).trans_le (le_add_of_nonneg_right hδ0.le)⟩), ← hu_F₁c 1 (fun i ↦ ⟨(sub_le_self 1 hδ0.le).trans_eq (norm_one (α := F₁)).symm, (norm_one (α := F₁)).trans_le (le_add_of_nonneg_right hδ0.le)⟩)]
      apply_fun (· ≫ e_F₁.hom)
      · exact Over.OverMorphism.ext (by change (u_F₁ x).left = (u_F₁ 1).left; rw [hu1])
      · intro _ _ hab; apply_fun (· ≫ e_F₁.inv) at hab; simpa using hab)
    δ_thin := δ_thin, hδ_thin := hδ_thin, hδ_thin_le_q2 := by rw [hq_eq]; exact hδ_thin_le_q2, hL_symm2_triv := ⟨G_w, hG_w_span, hG_w_coords⟩ }⟩⟩
end Construction
end Lib.AlgebraicGeometry.Degeneration
