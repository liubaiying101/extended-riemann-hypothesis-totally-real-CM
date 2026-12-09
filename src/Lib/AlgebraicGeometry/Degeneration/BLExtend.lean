module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DApprox
public import Lib.AlgebraicGeometry.Degeneration.BLExtendBaseChange
public import Lib.AlgebraicGeometry.Degeneration.BLExtendUnitHom
import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundary
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeDiscrete
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# g-Dimensional Bosch–Lütkebohmert Thick Extension (`BLExtend`)

Proves `exists_thick_torus_hom_over_ext`: given a projective smooth commutative group scheme `A / K`
of relative dimension `g` and a morphism `u_unit : T_unit^g → A` that is pointwise multiplicative on
`unitTorusSubgroup K g`, there exists a finite extension `K₁ / K`, thickened radii `r_g`, `r_h`
with `unit g ≤ r_g`, `r_h.mul r_h ≤ r_g`, `r_h ≤ r_g`, and a thick polyannulus group homomorphism
`u_g : T_{r_g}^g → A_{K₁}` restricting to `baseChangePolyPt K K₁ A u_unit` on `unit g`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

private lemma exists_common_finite_ext_family (K : Type) [Field K] :
    ∀ (n : ℕ) (F : Fin n → Type) [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
      [∀ i, Module.Finite K (F i)],
      ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁) (_ : Module.Finite K K₁),
        Nonempty (∀ i : Fin n, F i →ₐ[K] K₁)
  | 0, _, _, _, _ =>
    ⟨K, inferInstance, Algebra.id K, Module.Finite.self K, ⟨fun i ↦ i.elim0⟩⟩
  | n + 1, F, _, _, _ => by
    obtain ⟨K₀, _, _, _, ⟨e₀⟩⟩ :=
      exists_common_finite_ext_family K n (fun i : Fin n ↦ F i.castSucc)
    obtain ⟨K₁, _, _, _, ⟨ι₀, ι_last⟩⟩ :=
      exists_common_finite_ext K K₀ (F (Fin.last n))
    refine ⟨K₁, inferInstance, inferInstance, inferInstance,
      ⟨Fin.lastCases ι_last fun i ↦ ι₀.comp (e₀ i)⟩⟩

private lemma exists_exact_1D_slice_over_ext {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ}
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    [SmoothOfRelativeDimension g A.hom] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (F_unit : κ → Polyannulus K g (PolyannulusRadii.unit g))
    (hF_span : Ideal.span (Set.range F_unit) = ⊤)
    (hF_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K g (PolyannulusRadii.unit g) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u_unit.left) (fun k ↦ ψ (F_unit k)))
    (hu_mul : ∀ x y : unitTorusSubgroup K g,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (x * y).1
        (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) x.1
          (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) y.1
          (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit))
    (i : Fin g) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K'),
      letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      letI : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
      ∃ (r_i r_half : PolyannulusRadii 1) (hr_iu : PolyannulusRadii.unit 1 ≤ r_i)
        (hr_hmul : r_half.mul r_half ≤ r_i) (hr_hle : r_half ≤ r_i),
        (r_i.ρ 0 < 1 ∧ 1 < r_i.R 0) ∧ (r_half.ρ 0 < 1 ∧ 1 < r_half.R 0) ∧
        ∃ u_i : Over.mk (Spec.algebraMap K' (Polyannulus K' 1 r_i)) ⟶
            (Over.pullback (Spec.algebraMap K K')).obj A,
          IsPolyannulusGroupHom hr_hmul hr_hle u_i ∧
          specOver (Polyannulus.restrict hr_iu) ≫ u_i =
            baseChangePolyPt K K' A (specOver (Polyannulus.coordSlice i) ≫ u_unit) := by
  let u₁ := specOver (Polyannulus.coordSlice i) ≫ u_unit
  let F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1) :=
    fun k ↦ Polyannulus.coordSlice i (F_unit k)
  have hF₁_span : Ideal.span (Set.range F₁) = ⊤ := by
    change Ideal.span (Set.range (⇑(Polyannulus.coordSlice (K := K) i).toRingHom ∘ F_unit)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, hF_span, Ideal.map_top]
  have hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)) := by
    intro B _ ψ
    have hspec : Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left =
        Spec.map (CommRingCat.ofHom (ψ.comp (Polyannulus.coordSlice (K := K) i).toRingHom)) ≫
          u_unit.left := by
      dsimp only [u₁]
      rw [Over.comp_left, ← Category.assoc]
      change (Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (Polyannulus.coordSlice (K := K) i).toRingHom)) ≫ u_unit.left = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hspec]
    exact hF_coords B (ψ.comp (Polyannulus.coordSlice (K := K) i).toRingHom)
  have hu₁_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁.left =
      (MonObj.one (X := A)).left := coordSlice_eval_one u_unit hu_mul i
  obtain ⟨K', hFK', hAlgK', hFinK', hczK', _, r_cob, hr_cob, hr_cob_lt, r₀, hr₀_u, hr₀_strict,
      u_til, β, hβ_le, happrox⟩ :=
    exists_approx_1D_extension_over_ext (g := g) ϖ hϖ0 hϖ1 A L hL u₁ F₁ hF₁_span hF₁_coords hu₁_one
  let : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
  let : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
  let : CompleteSpace K' := completeSpace_spectralNorm K K'
  let : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
  let A' := (Over.pullback (Spec.algebraMap K K')).obj A
  have : IsCommMonObj A' := ((Over.pullback (Spec.algebraMap K K')).mapCommMon.obj ⟨A⟩).comm
  have : SmoothOfRelativeDimension g A'.hom :=
    (inferInstance : SmoothOfRelativeDimension g (Limits.pullback.snd A.hom (Spec.algebraMap K K')))
  let G' := (exists_groupChart_at_one (g := g) A' ⊤ (TopologicalSpace.Opens.mem_top _)).some
  let D' := (nonempty_analyticGroupLogData G').some
  have hu₁_hom : IsPolyannulusGroupHom (r := PolyannulusRadii.unit 1) (r_h := PolyannulusRadii.unit 1)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl u₁ :=
    isPolyannulusGroupHom_coordSlice ϖ hϖ0 hϖ1 L hL u_unit hu_mul i
  have hu₁'_hom : IsPolyannulusGroupHom (r := PolyannulusRadii.unit 1) (r_h := PolyannulusRadii.unit 1)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl
      (baseChangeUnitTorusPt K K' A u₁) := by
    rw [baseChangeUnitTorusPt_eq_baseChangePolyPt]
    exact hu₁_hom.baseChange K'
  obtain ⟨r₁, r_half, hr₁_u, hr_hmul, hr_hle, hr₁_strict, hrh_strict, u_thick, hu_thick_unit, hu_thick_hom⟩ :=
    exists_exact_1D_extension_of_approx G' D' hr_cob hr_cob_lt hr₀_u hr₀_strict
      (baseChangeUnitTorusPt K K' A u₁) hu₁'_hom u_til β hβ_le happrox
  rw [baseChangeUnitTorusPt_eq_baseChangePolyPt] at hu_thick_unit
  exact ⟨K', hFK', hAlgK', hFinK', r₁, r_half, hr₁_u, hr_hmul, hr_hle, hr₁_strict, hrh_strict,
    u_thick, hu_thick_hom, hu_thick_unit⟩

private lemma transport_1D_slice_to_common {K K' K₁ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    [Field K'] [Algebra K K'] [Module.Finite K K']
    [Field K₁] [Algebra K K₁] [Module.Finite K K₁]
    (e : K' →ₐ[K] K₁) {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (i : Fin g) {r_i r_half : PolyannulusRadii 1} (hr_iu : PolyannulusRadii.unit 1 ≤ r_i)
    (hr_hmul : r_half.mul r_half ≤ r_i) (hr_hle : r_half ≤ r_i)
    (u_i : letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      Over.mk (Spec.algebraMap K' (Polyannulus K' 1 r_i)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A)
    (hu_i_hom : letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      IsPolyannulusGroupHom hr_hmul hr_hle u_i)
    (hu_i_slice : letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      letI : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
      specOver (Polyannulus.restrict hr_iu) ≫ u_i =
        baseChangePolyPt K K' A (specOver (Polyannulus.coordSlice i) ≫ u_unit)) :
    letI : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
    letI : IsUltrametricDist K₁ := isUltrametricDist_spectralNorm K K₁
    letI : CompleteSpace K₁ := completeSpace_spectralNorm K K₁
    letI : NormedAlgebra K K₁ := spectralNorm.normedAlgebra K K₁
    ∃ u₁_i : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ 1 r_i)) ⟶
        (Over.pullback (Spec.algebraMap K K₁)).obj A,
      IsPolyannulusGroupHom hr_hmul hr_hle u₁_i ∧
      specOver (Polyannulus.restrict hr_iu) ≫ u₁_i =
        specOver (Polyannulus.coordSlice (K := K₁) i) ≫ baseChangePolyPt K K₁ A u_unit := by
  let : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
  let : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
  let : CompleteSpace K' := completeSpace_spectralNorm K K'
  let : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
  let : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
  let : IsUltrametricDist K₁ := isUltrametricDist_spectralNorm K K₁
  let : CompleteSpace K₁ := completeSpace_spectralNorm K K₁
  let : NormedAlgebra K K₁ := spectralNorm.normedAlgebra K K₁
  let : Algebra K' K₁ := algHomAlgebra e
  let : NormedAlgebra K' K₁ := normedAlgebra_of_algHom e
  have : IsScalarTower K K' K₁ := isScalarTower_of_algHom e
  refine ⟨towerPolyPt K K' K₁ A u_i, hu_i_hom.tower K₁, ?_⟩
  rw [specOver_restrict_comp_towerPolyPt, hu_i_slice, towerPolyPt_baseChangePolyPt,
    ← specOver_coordSlice_comp_baseChangePolyPt]

/-- **g-Dimensional Bosch–Lütkebohmert Thick Extension**: extends a pointwise-multiplicative
unit-torus morphism `u_unit : T_unit^g → A` to a thick polyannulus group homomorphism
`u_g : T_{r_g}^g → A_{K₁}` over one finite extension `K₁ / K`. -/
theorem exists_thick_torus_hom_over_ext {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ}
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    [SmoothOfRelativeDimension g A.hom] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (F_unit : κ → Polyannulus K g (PolyannulusRadii.unit g))
    (hF_span : Ideal.span (Set.range F_unit) = ⊤)
    (hF_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K g (PolyannulusRadii.unit g) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u_unit.left) (fun k ↦ ψ (F_unit k)))
    (hu_mul : ∀ x y : unitTorusSubgroup K g,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (x * y).1
        (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) x.1
          (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) y.1
          (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit)) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁) (_ : Module.Finite K K₁),
      letI : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
      letI : IsUltrametricDist K₁ := isUltrametricDist_spectralNorm K K₁
      letI : CompleteSpace K₁ := completeSpace_spectralNorm K K₁
      letI : NormedAlgebra K K₁ := spectralNorm.normedAlgebra K K₁
      ∃ (r_g r_h : PolyannulusRadii g) (hr_gu : PolyannulusRadii.unit g ≤ r_g)
        (hmul : r_h.mul r_h ≤ r_g) (hle : r_h ≤ r_g),
        (∀ i, r_g.ρ i < 1 ∧ 1 < r_g.R i) ∧ (∀ i, r_h.ρ i < 1 ∧ 1 < r_h.R i) ∧
        ∃ u_g : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_g)) ⟶
            (Over.pullback (Spec.algebraMap K K₁)).obj A,
          IsPolyannulusGroupHom hmul hle u_g ∧
          specOver (Polyannulus.restrict hr_gu) ≫ u_g = baseChangePolyPt K K₁ A u_unit := by
  choose K' hFK' hAlgK' hFinK' r_i r_half hr_iu hr_hmul hr_hle _ hrh_strict u_i hu_i_hom hu_i_slice
    using fun i : Fin g ↦ exists_exact_1D_slice_over_ext ϖ hϖ0 hϖ1 A L hL u_unit F_unit hF_span hF_coords hu_mul i
  obtain ⟨K₁, hFK₁, hAlgK₁, hFinK₁, ⟨e⟩⟩ := exists_common_finite_ext_family K g K'
  let : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
  let : IsUltrametricDist K₁ := isUltrametricDist_spectralNorm K K₁
  let : CompleteSpace K₁ := completeSpace_spectralNorm K K₁
  let : NormedAlgebra K K₁ := spectralNorm.normedAlgebra K K₁
  let A₁ := (Over.pullback (Spec.algebraMap K K₁)).obj A
  have : IsCommMonObj A₁ := ((Over.pullback (Spec.algebraMap K K₁)).mapCommMon.obj ⟨A⟩).comm
  let u_unit₁ := baseChangePolyPt K K₁ A u_unit
  choose u₁_i hu₁_hom hu₁_slice using fun i : Fin g ↦
    transport_1D_slice_to_common (e i) A u_unit i (hr_iu i) (hr_hmul i) (hr_hle i)
      (u_i i) (hu_i_hom i) (hu_i_slice i)
  obtain ⟨r_g, r_h, hr_gu, hr_gmul, hr_gle, hr_g_strict, hr_gh_strict, _, u_g, hu_g_hom, _, hu_g_unit⟩ :=
    prod_1D_extensions_to_gD r_i r_half hr_hmul hr_hle hrh_strict u₁_i hu₁_hom u_unit₁ hu₁_slice
  have hu_unit_hom : IsPolyannulusGroupHom (r := PolyannulusRadii.unit g) (r_h := PolyannulusRadii.unit g)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl u_unit :=
    isPolyannulusGroupHom_unit_of_pointwise ϖ hϖ0 hϖ1 L hL u_unit hu_mul
  have hu_unit₁_mul : ∀ x y : unitTorusSubgroup K₁ g,
      specOver (Polyannulus.eval (L := K₁) (PolyannulusRadii.unit g) (x * y).1
        (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit₁ =
        (specOver (Polyannulus.eval (L := K₁) (PolyannulusRadii.unit g) x.1
          (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit₁) *
        (specOver (Polyannulus.eval (L := K₁) (PolyannulusRadii.unit g) y.1
          (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit₁) := fun x y ↦
    (hu_unit_hom.baseChange K₁).eval_mul K₁ x.1 y.1
      (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩) (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)
  have hu_g_eq_unit : ∀ x : unitTorusSubgroup K₁ g,
      specOver (Polyannulus.eval (L := K₁) r_g x.1
        (fun i ↦ ⟨(hr_gu i).1.trans (x.2 i).ge, (x.2 i).le.trans (hr_gu i).2⟩)) ≫ u_g =
      specOver (Polyannulus.eval (L := K₁) (PolyannulusRadii.unit g) x.1
        (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit₁ :=
    hu_g_unit K₁ (eval_unitTorus_prod_update u_unit₁ hu_unit₁_mul)
  let ϖ₁ : K₁ := algebraMap K K₁ ϖ
  have hϖ₁0 : 0 < ‖ϖ₁‖ := by simpa [ϖ₁, norm_algebraMap'] using hϖ0
  have hϖ₁1 : ‖ϖ₁‖ < 1 := by simpa [ϖ₁, norm_algebraMap'] using hϖ1
  have hL₁ : (L.pull (Limits.pullback.fst A.hom (Spec.algebraMap K K₁))).IsProjEmbedding A₁.hom :=
    hL.of_isPullback (IsPullback.of_hasPullback _ _)
  have hu_g_res : specOver (Polyannulus.restrict hr_gu) ≫ u_g = u_unit₁ := by
    refine overPt_eq_of_eval_unit_seq_eq ϖ₁ hϖ₁0 hϖ₁1
      (L.pull (Limits.pullback.fst A.hom (Spec.algebraMap K K₁))) hL₁
      (specOver (Polyannulus.restrict hr_gu) ≫ u_g) u_unit₁ fun n ↦ ?_
    let x : unitTorusSubgroup K₁ g :=
      ⟨fun i ↦ unitSeq ϖ₁ hϖ₁0 hϖ₁1 (n i), fun i ↦ norm_unitSeq ϖ₁ hϖ₁0 hϖ₁1 (n i)⟩
    have hev_res : (Polyannulus.eval (L := K₁) (PolyannulusRadii.unit g) x.1
          (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)).comp (Polyannulus.restrict hr_gu) =
        Polyannulus.eval (L := K₁) r_g x.1
          (fun i ↦ ⟨(hr_gu i).1.trans (x.2 i).ge, (x.2 i).le.trans (hr_gu i).2⟩) :=
      AlgHom.ext fun f ↦ Polyannulus.eval_restrict (K := K₁) (L := K₁) hr_gu x.1
        (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩) f
    rw [← Category.assoc, specOver_comp, hev_res]
    exact hu_g_eq_unit x
  exact ⟨K₁, hFK₁, hAlgK₁, hFinK₁, r_g, r_h, hr_gu, hr_gmul, hr_gle, hr_g_strict, hr_gh_strict,
    u_g, hu_g_hom, hu_g_res⟩

end Lib.AlgebraicGeometry.Degeneration
