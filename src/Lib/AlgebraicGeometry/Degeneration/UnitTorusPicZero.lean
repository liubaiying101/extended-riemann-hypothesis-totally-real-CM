module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Lib.AlgebraicGeometry.Degeneration.KiehlStandardCover
import Lib.AlgebraicGeometry.Degeneration.RankOneProjectiveFree
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Lib.AlgebraicGeometry.Degeneration.UnitTorusUFD
import Mathlib.Tactic.TypeStar

/-!
# Triviality of Picard Group and Global Projective Sections on the Unit Poly-Torus

Specializes `KiehlStandardCover.exists_rankOne_projective_of_standardCover_cocycle` via
`UnitTorusUFD` and `RankOneProjectiveFree` to prove:
* `exists_trivialization_of_standardCover_cocycle_ufd` / `exists_trivialization_unitTorus_standardCover`:
  every multiplicative 1-cocycle on a standard rational cover of an affinoid UFD (in particular, the
  unit poly-torus `Polyannulus K g (PolyannulusRadii.unit g)`) splits as a coboundary.
* `exists_global_sections_of_projective_ratios_ufd` /
  `exists_global_sections_of_projective_ratios_unitTorus`:
  local projective coordinate ratios glue to global sections generating the unit ideal.
* `exists_trivialization_sphere_standardCover` / `exists_global_sections_of_projective_ratios_sphere`:
  transport to translated spheres `PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) _` via
  `Polyannulus.translate`.
-/

@[expose] public section
noncomputable section

open TauCeti TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

universe u

section GenericUFD

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [hA : Fact (IsAffinoidAlgebra K A)] [IsDomain A] [UniqueFactorizationMonoid A]

local instance instAlgebraSectionsPicZero (R : Type u) [CommRing R] [Algebra K R]
    (V : AffinoidSubdomain K R) : Algebra R V.sections := V.toSections.toRingHom.toAlgebra

/-- Every multiplicative 1-cocycle on a standard rational cover of an affinoid UFD splits as a
coboundary `g t₁ t₂ = restrict(h t₁) * (restrict(h t₂))⁻¹`. -/
theorem exists_trivialization_of_standardCover_cocycle_ufd
    {T : Finset A} (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤)
    (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (g : ∀ t₁ t₂ : T, ((U t₁ ⊓ U t₂).sections)ˣ)
    (hg_cocycle : ∀ t₁ t₂ t₃ : T,
      Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (g t₁ t₂) *
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (g t₂ t₃) =
      Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (g t₁ t₃)) :
    ∃ h : ∀ t : T, ((U t).sections)ˣ, ∀ t₁ t₂ : T,
      g t₁ t₂ =
        Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁)).toMonoidHom (h t₁) *
          (Units.map (AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)).toMonoidHom (h t₂))⁻¹ := by
  obtain ⟨M, _, _, _, _, hM_rank, α, hα⟩ :=
    exists_rankOne_projective_of_standardCover_cocycle hT hspan U hU g hg_cocycle
  obtain ⟨eM⟩ := exists_linearEquiv_self_of_rankAtStalk_eq_one_ufd hM_rank
  let m₀ : M := eM.symm 1
  let φt (t : T) : (U t).sections ≃ₗ[(U t).sections] (U t).sections :=
    (AlgebraTensorModule.rid A (U t).sections (U t).sections).symm.trans
      ((eM.symm.baseChange A (U t).sections A M).trans (α t))
  have hφt_one (t : T) : φt t 1 = α t (1 ⊗ₜ[A] m₀) := by
    change α t ((eM.symm.baseChange A (U t).sections A M)
      ((AlgebraTensorModule.rid A (U t).sections (U t).sections).symm 1)) = _
    have hrid : (AlgebraTensorModule.rid A (U t).sections (U t).sections).symm 1 = (1 : (U t).sections) ⊗ₜ[A] (1 : A) :=
      (AlgebraTensorModule.rid A (U t).sections (U t).sections).symm_apply_eq.mpr
        (by simp [AlgebraTensorModule.rid_tmul])
    rw [hrid, LinearEquiv.baseChange_tmul]
  have hmul (t : T) : φt t 1 * (φt t).symm 1 = 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  let h (t : T) : ((U t).sections)ˣ :=
    ⟨φt t 1, (φt t).symm 1, hmul t, (mul_comm _ _).trans (hmul t)⟩
  refine ⟨h, fun t₁ t₂ ↦ eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
  change (g t₁ t₂ : (U t₁ ⊓ U t₂).sections) *
      AffinoidSubdomain.restrict inf_le_right (φt t₂ 1) =
    AffinoidSubdomain.restrict inf_le_left (φt t₁ 1)
  rw [hφt_one t₁, hφt_one t₂, hα t₁ t₂ m₀]

/-- Compatible local projective coordinate ratios on a standard rational cover of an affinoid UFD
lift to global sections `F` generating the unit ideal. -/
theorem exists_global_sections_of_projective_ratios_ufd
    {T : Finset A} (hT : T.Nonempty) (hspan : Ideal.span (T : Set A) = ⊤)
    (U : T → AffinoidSubdomain K A)
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    {ι : Type*} (idx : T → ι) (r : ∀ t : T, ι → (U t).sections)
    (hidx : ∀ t : T, r t (idx t) = 1)
    (hr : ∀ (t₁ t₂ : T) (j : ι),
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ j) =
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ (idx t₂)) *
          AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (r t₂ j)) :
    ∃ (F : ι → A) (h : ∀ t : T, ((U t).sections)ˣ),
      (∀ (t : T) (j : ι), (U t).toSections (F j) = (h t : (U t).sections) * r t j) ∧
      Ideal.span (Set.range F) = ⊤ := by
  have hinv (t₁ t₂ : T) :
      AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (r t₂ (idx t₁)) *
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ (idx t₂)) = 1 := by
    rw [mul_comm, ← hr t₁ t₂ (idx t₁), hidx t₁, map_one]
  let g (t₁ t₂ : T) : ((U t₁ ⊓ U t₂).sections)ˣ :=
    ⟨AffinoidSubdomain.restrict inf_le_right (r t₂ (idx t₁)),
     AffinoidSubdomain.restrict inf_le_left (r t₁ (idx t₂)),
     hinv t₁ t₂, (mul_comm _ _).trans (hinv t₁ t₂)⟩
  have hg_cocycle : ∀ t₁ t₂ t₃ : T,
      Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (g t₁ t₂) *
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (g t₂ t₃) =
      Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (g t₁ t₃) := by
    intro t₁ t₂ t₃
    apply Units.ext
    change AffinoidSubdomain.restrict inf_le_left (AffinoidSubdomain.restrict inf_le_right (r t₂ (idx t₁))) *
        AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (AffinoidSubdomain.restrict inf_le_right (r t₃ (idx t₂))) =
      AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (AffinoidSubdomain.restrict inf_le_right (r t₃ (idx t₁)))
    simp only [← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp]
    have h32 := congrArg (AffinoidSubdomain.restrict (le_inf inf_le_right (inf_le_left.trans inf_le_right) : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₃ ⊓ U t₂)) (hr t₃ t₂ (idx t₁))
    simp only [map_mul, ← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp] at h32
    rw [h32, mul_comm]
  obtain ⟨h, hh⟩ := exists_trivialization_of_standardCover_cocycle_ufd hT hspan U hU g hg_cocycle
  have hh_rel (t₁ t₂ : T) :
      AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (h t₁ : (U t₁).sections) *
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ (idx t₂)) =
      AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (h t₂ : (U t₂).sections) := by
    have hg_eq : (g t₁ t₂ : (U t₁ ⊓ U t₂).sections) * AffinoidSubdomain.restrict inf_le_right (h t₂ : (U t₂).sections) =
        AffinoidSubdomain.restrict inf_le_left (h t₁ : (U t₁).sections) := by
      have hu := congrArg (fun u : ((U t₁ ⊓ U t₂).sections)ˣ ↦
        ((u * Units.map (AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)).toMonoidHom (h t₂) : ((U t₁ ⊓ U t₂).sections)ˣ) :
          (U t₁ ⊓ U t₂).sections)) (hh t₁ t₂)
      simpa [mul_assoc] using hu
    calc AffinoidSubdomain.restrict inf_le_left (h t₁ : (U t₁).sections) * AffinoidSubdomain.restrict inf_le_left (r t₁ (idx t₂))
        = AffinoidSubdomain.restrict inf_le_right (h t₂ : (U t₂).sections) *
            (AffinoidSubdomain.restrict inf_le_right (r t₂ (idx t₁)) * AffinoidSubdomain.restrict inf_le_left (r t₁ (idx t₂))) := by
          rw [← hg_eq]; dsimp only [g]; ring
      _ = AffinoidSubdomain.restrict inf_le_right (h t₂ : (U t₂).sections) := by rw [hinv t₁ t₂, mul_one]
  choose F hF _ using fun j : ι ↦ existsUnique_gluing_of_standardCover hT hspan U hU
    (fun t ↦ (h t : (U t).sections) * r t j) fun t₁ t₂ ↦ by
      simp only [map_mul, hr t₁ t₂ j, ← mul_assoc, hh_rel t₁ t₂]
  refine ⟨F, h, fun t j ↦ hF j t, ?_⟩
  by_contra hne
  obtain ⟨M, hM, hspanF⟩ := Ideal.exists_le_maximal _ hne
  let x : MaximalSpectrum A := ⟨M, hM⟩
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image T (fun t ↦ pointNorm K x t) hT
  have ht₀_ne : pointNorm K x t₀ ≠ 0 := fun h0 ↦
    hM.ne_top (eq_top_iff.mpr (hspan.symm.le.trans (Ideal.span_le.mpr fun t ht ↦
      hA.out.pointNorm_eq_zero_iff.mp (le_antisymm ((hmax t ht).trans_eq h0) (pointNorm_nonneg t)))))
  have hxU : x ∈ (U ⟨t₀, ht₀⟩ : Set (MaximalSpectrum A)) := (hU ⟨t₀, ht₀⟩ x).mpr ⟨ht₀_ne, fun t' ht' ↦ hmax t' ht'⟩
  rw [← (U ⟨t₀, ht₀⟩).isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out] at hxU
  obtain ⟨y, hy⟩ := hxU
  have hF_in : F (idx ⟨t₀, ht₀⟩) ∈ x.asIdeal := hspanF (Ideal.subset_span ⟨idx ⟨t₀, ht₀⟩, rfl⟩)
  rw [← hy, IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap] at hF_in
  have hunit : IsUnit ((U ⟨t₀, ht₀⟩).toSections (F (idx ⟨t₀, ht₀⟩))) := by
    rw [hF (idx ⟨t₀, ht₀⟩) ⟨t₀, ht₀⟩, hidx ⟨t₀, ht₀⟩, mul_one]; exact (h ⟨t₀, ht₀⟩).isUnit
  exact y.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hF_in hunit)

end GenericUFD

section UnitTorusAndSphere

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Every multiplicative 1-cocycle on a standard rational cover of the unit poly-torus splits as a
coboundary. -/
theorem exists_trivialization_unitTorus_standardCover (g : ℕ)
    {T : Finset (Polyannulus K g (PolyannulusRadii.unit g))}
    (hT : T.Nonempty) (hspan : Ideal.span (T : Set (Polyannulus K g (PolyannulusRadii.unit g))) = ⊤)
    (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g)))
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (c : ∀ t₁ t₂ : T,
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
        ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
      ((U t₁ ⊓ U t₂).sections)ˣ)
    (hc_cocycle :
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
        ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
      ∀ t₁ t₂ t₃ : T,
        Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (c t₁ t₂) *
          Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (c t₂ t₃) =
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (c t₁ t₃)) :
    letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
      ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
    ∃ h : ∀ t : T, ((U t).sections)ˣ, ∀ t₁ t₂ : T,
      c t₁ t₂ =
        Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁)).toMonoidHom (h t₁) *
          (Units.map (AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)).toMonoidHom (h t₂))⁻¹ := by
  let : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
    ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
  exact exists_trivialization_of_standardCover_cocycle_ufd hT hspan U hU c hc_cocycle

/-- Compatible local projective coordinate ratios on a standard rational cover of the unit
poly-torus lift to global sections generating the unit ideal. -/
theorem exists_global_sections_of_projective_ratios_unitTorus (g : ℕ)
    {T : Finset (Polyannulus K g (PolyannulusRadii.unit g))}
    (hT : T.Nonempty) (hspan : Ideal.span (T : Set (Polyannulus K g (PolyannulusRadii.unit g))) = ⊤)
    (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g)))
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    {ι : Type*} (idx : T → ι) (r : ∀ t : T, ι → (U t).sections)
    (hidx : ∀ t : T, r t (idx t) = 1)
    (hr :
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
        ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
      ∀ (t₁ t₂ : T) (j : ι),
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ j) =
          AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ (idx t₂)) *
            AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (r t₂ j)) :
    ∃ (F : ι → Polyannulus K g (PolyannulusRadii.unit g)) (h : ∀ t : T, ((U t).sections)ˣ),
      (∀ (t : T) (j : ι), (U t).toSections (F j) = (h t : (U t).sections) * r t j) ∧
      Ideal.span (Set.range F) = ⊤ := by
  let : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) :=
    ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
  exact exists_global_sections_of_projective_ratios_ufd hT hspan U hU idx r hidx hr

private def polyannulusEquivOfEq {g : ℕ} {r₁ r₂ : PolyannulusRadii g} (h : r₁ = r₂) :
    Polyannulus K g r₁ ≃ₐ[K] Polyannulus K g r₂ :=
  h ▸ AlgEquiv.refl

private def sphereTranslateEquiv {g : ℕ} (a : Fin g → Kˣ) :
    Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)) ≃ₐ[K]
      Polyannulus K g (PolyannulusRadii.unit g) :=
  (polyannulusEquivOfEq (PolyannulusRadii.ext
    (funext fun i ↦ by simp [PolyannulusRadii.sphere, PolyannulusRadii.unit, PolyannulusRadii.scale])
    (funext fun i ↦ by simp [PolyannulusRadii.sphere, PolyannulusRadii.unit, PolyannulusRadii.scale]))).trans
    (Polyannulus.translate a (PolyannulusRadii.unit g))

/-- The translated sphere poly-torus `Polyannulus K g (sphere (fun i ↦ ‖(a i : K)‖) _)` is a
unique factorization domain. -/
theorem uniqueFactorizationMonoid_spherePolyannulus {g : ℕ} (a : Fin g → Kˣ) :
    UniqueFactorizationMonoid
      (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero))) :=
  (sphereTranslateEquiv a).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- Every multiplicative 1-cocycle on a standard rational cover of a translated sphere poly-torus
splits as a coboundary. -/
theorem exists_trivialization_sphere_standardCover {g : ℕ} (a : Fin g → Kˣ)
    {T : Finset (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))}
    (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) = ⊤)
    (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero))))
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    (c : ∀ t₁ t₂ : T,
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
        ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) _) fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
      ((U t₁ ⊓ U t₂).sections)ˣ)
    (hc_cocycle :
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
        ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) _) fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
      ∀ t₁ t₂ t₃ : T,
        Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₂)).toMonoidHom (c t₁ t₂) *
          Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_right) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₂ ⊓ U t₃)).toMonoidHom (c t₂ t₃) =
        Units.map (AffinoidSubdomain.restrict (le_inf (inf_le_left.trans inf_le_left) inf_le_right : U t₁ ⊓ U t₂ ⊓ U t₃ ≤ U t₁ ⊓ U t₃)).toMonoidHom (c t₁ t₃)) :
    letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
      ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) _) fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
    ∃ h : ∀ t : T, ((U t).sections)ˣ, ∀ t₁ t₂ : T,
      c t₁ t₂ =
        Units.map (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁)).toMonoidHom (h t₁) *
          (Units.map (AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)).toMonoidHom (h t₂))⁻¹ := by
  let : IsDomain _ := Function.Injective.isDomain (sphereTranslateEquiv a).toRingHom (sphereTranslateEquiv a).injective
  let : UniqueFactorizationMonoid _ := uniqueFactorizationMonoid_spherePolyannulus a
  let : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
    ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero))
      fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
  exact exists_trivialization_of_standardCover_cocycle_ufd hT hspan U hU c hc_cocycle

/-- Compatible local projective coordinate ratios on a standard rational cover of a translated
sphere poly-torus lift to global sections generating the unit ideal. -/
theorem exists_global_sections_of_projective_ratios_sphere {g : ℕ} (a : Fin g → Kˣ)
    {T : Finset (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))}
    (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) = ⊤)
    (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero))))
    (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t)
    {ι : Type*} (idx : T → ι) (r : ∀ t : T, ι → (U t).sections)
    (hidx : ∀ t : T, r t (idx t) = 1)
    (hr :
      letI : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
        ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) _) fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
      ∀ (t₁ t₂ : T) (j : ι),
        AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ j) =
          AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁) (r t₁ (idx t₂)) *
            AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂) (r t₂ j)) :
    ∃ (F : ι → Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))
      (h : ∀ t : T, ((U t).sections)ˣ),
      (∀ (t : T) (j : ι), (U t).toSections (F j) = (h t : (U t).sections) * r t j) ∧
      Ideal.span (Set.range F) = ⊤ := by
  let : IsDomain _ := Function.Injective.isDomain (sphereTranslateEquiv a).toRingHom (sphereTranslateEquiv a).injective
  let : UniqueFactorizationMonoid _ := uniqueFactorizationMonoid_spherePolyannulus a
  let : Fact (TauCeti.IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero)))) :=
    ⟨isAffinoidAlgebra_polyannulus (K := K) (r := PolyannulusRadii.sphere (fun i ↦ ‖(a i : K)‖) (fun i ↦ norm_pos_iff.mpr (a i).ne_zero))
      fun i ↦ ⟨⟨a i, rfl⟩, ⟨a i, rfl⟩⟩⟩
  exact exists_global_sections_of_projective_ratios_ufd hT hspan U hU idx r hidx hr

end UnitTorusAndSphere

end Lib.AlgebraicGeometry.Degeneration
