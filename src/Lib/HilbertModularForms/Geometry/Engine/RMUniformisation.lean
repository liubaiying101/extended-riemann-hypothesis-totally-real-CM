module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
public import Lib.Shimura.ThetaModuli.FamilyFromPoints
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift
import Lib.Shimura.ArcExtension
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.LieExponential
import Mathlib.RingTheory.TotallySplit

/-!
# Complex Uniformisation of RM Abelian Fibres with Theta Coordinates

CM-free counterpart of `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily` and
`New.Variety.exists_uniformisation_pullback_of_isSeparatingFamily`: any complex abelian scheme
fibre `A_τ` carrying separating RM theta points `e : RMComplexSpace F →+ A_τ(ℂ)` with homogeneous
coordinates `rmLevelThetaCoord P e n r τ` has a canonical uniformisation `u` with period lattice
`rmLattice P τ`, theta coordinates `rmLevelThetaCoord`, and relative dimension `Module.finrank ℚ F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelThetaCoord_map_eq_zero_of_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {S : Scheme.{0}} {t : Spec (CommRingCat.of ℂ) ⟶ S}
    {A : Over S} [AddObj A] {N : LineBundle A.left (RMLevelIndex P e (r * r * n))}
    (hN : N.IsProjEmbedding A.hom) {eA : RMComplexSpace F →+ (Over.mk t ⟶ A)}
    (he_coords : ∀ z : RMComplexSpace F,
      N.IsHomogeneousCoords (eA z).left (fun s ↦ rmLevelThetaCoord P e n r τ s z))
    {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ) :
    eA l = 0 := by
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  have h_zero : N.IsHomogeneousCoords (eA 0).left fun k : RMLevelIndex P e (r * r * n) ↦
      rmLevelThetaCoord P e n r τ k (0 + l) := by
    rw [funext fun k ↦ (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ k).2 l hl 0]
    exact (he_coords 0).smul (by simp [hAH.ne_zero hl])
  have h_left : (eA (0 + l)).left = (eA 0).left :=
    hN.eq_of_isHomogeneousCoords (by simp) (he_coords (0 + l)) h_zero (N.exists_landsIn _)
  simpa using OverMorphism.ext h_left

theorem rmMultiplier_eq_of_pullback (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {A : Over (Spec (CommRingCat.of ℂ))} {W : Type}
    {N M : LineBundle A.left (RMLevelIndex P e (r * r * n))} {χ χ' : W → ℂ}
    {θ θ' : W → RMLevelIndex P e (r * r * n) → ℂ} [New.IsAbelianScheme A] [FinComplexSpace W]
    (hN : N.IsProjEmbedding A.hom) {eA : RMComplexSpace F →+ ComplexPoint A}
    (h_sep : IsSeparatingFamily (atGeneric eA))
    (hY : HasThetaCoords (rmLattice P τ) (atGeneric eA) N (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) (flip (rmLevelThetaCoord P e n r τ)))
    (h_kill : ∀ l ∈ rmLattice P τ, eA l = 0)
    {u : Uniformisation A W} {B' : LatticeForm u.lattice}
    (hu : HasThetaCoords u.lattice (atGeneric u.expMap) N B' χ' θ')
    {φ : RMComplexSpace F →L[ℂ] W} (hφ : ∀ z : RMComplexSpace F, u.expMap (φ z) = eA z)
    (h_riem : RealComplexForm.riemannForm (B'.pullForm φ) =
      (rmAutomorphyForm e (r * r * n) τ).riemannForm)
    (hM : HasThetaCoords u.lattice (atGeneric u.expMap) M B' χ θ)
    (hχ : ∀ l ∈ rmLattice P τ, χ (φ l) = rmMultiplier e (r * r * n) τ l)
    (l : W) (hl : l ∈ u.lattice) :
    χ l = χ' l := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  have hpos := rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
  have h_lifts (z : RMComplexSpace F) :
      N.IsHomogeneousCoords (eA z).left fun i : RMLevelIndex P e (r * r * n) ↦
        rmLevelThetaCoord P e n r τ i z :=
    hY.hasFieldCoords z
  have h_pull {M' : LineBundle A.left (RMLevelIndex P e (r * r * n))} {χ₀ : W → ℂ}
      {θ₀ : W → RMLevelIndex P e (r * r * n) → ℂ}
      (hM' : HasThetaCoords u.lattice (atGeneric u.expMap) M' B' χ₀ θ₀) :
      HasThetaCoords (rmLattice P τ) (fun z : RMComplexSpace F ↦ (eA z).left) M'
        (B'.pullForm φ) (χ₀ ∘ φ) (θ₀ ∘ φ) := by
    have h := hM'.pull φ (f := 𝟙 _) (e' := fun z ↦ (eA z).left) (fun z ↦ by
      rw [Category.comp_id, atGeneric_eq]; exact congrArg Over.Hom.left (hφ z))
      fun l' hl' ↦ by rw [u.eq_zero_iff, hφ, h_kill l' hl']
    rwa [LineBundle.pull_id] at h
  obtain ⟨ev, h_ev, h_ev_coord, -⟩ := exists_theta_evaluation hY
  have h_range : rmThetaSpace P e (r * r * n) τ ≤ ev.range := by
    refine hAH.thetaSpace_le_of_thetaShift_mem (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ 0)
      (rmLevelThetaCoord_ne_zero P he hn hr τ 0) ev.range fun w hw ↦ ?_
    obtain ⟨s, hs⟩ := exists_rmLevelLift_sub_mem P he hN0 τ hw
    obtain ⟨c, -, hshift⟩ := rmLevelThetaCoord_thetaShift_eq_smul P he hn hr τ hw
      (by simpa using neg_mem hs) 0
    rw [hshift]
    exact ev.range.smul_mem c ⟨_, h_ev_coord (s + 0)⟩
  let q (z : RMComplexSpace F) : ℂ :=
    exp ((rmAutomorphyForm e (r * r * n) τ z z - B'.pullForm φ z z) / 2)
  have h_mem_range (a : RMLevelIndex P e (r * r * n)) :
      (fun z : RMComplexSpace F ↦ q z * (θ ∘ φ) z a) ∈ ev.range :=
    h_range <| (h_pull hM).isAppellHumbert.exp_mul_mem_thetaSpace hAH h_riem hχ
      ((h_pull hM).mem_thetaSpace a)
  choose σ hσ using h_mem_range
  have hσ_val (a i : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F)
      (hz : rmLevelThetaCoord P e n r τ i z ≠ 0) :
      (σ a).val i (CommRingCat.of ℂ) (eA z).left =
        q z * θ (φ z) a / rmLevelThetaCoord P e n r τ i z :=
    (h_ev (σ a) _).mp (hσ a) i z hz
  have h_reg (p : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r * r * n)) :
      PointFn.IsRegularOn ((σ p.2).val p.1) ((N.mul M.inv).opens p) :=
    ((σ p.2).prop.left.left p.1).mono inf_le_left
  have h_sec :
      (N.mul M.inv).IsSection fun p : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r * r * n) ↦
        (σ p.2).val p.1 := by
    refine ⟨h_reg, fun p p' R x hp hp' ↦ h_sep.pointFn_ext ((h_reg p).mono (by order))
      (.mul (regular ..) (h_reg p')) ?_ R x (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hp, hp'⟩, hp'⟩)⟩
    simp +contextual [h_lifts .., hσ_val, (h_pull hM).hasFieldCoords .., field]
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  obtain ⟨G, hG, hG_val⟩ := hu.exists_theta_of_isSection hM h_sec (hu.holomorphicAt hN)
    fun l' hl' z p ↦ by rw [u.atGeneric_add_of_mem l' hl' z]
  have hG_ne (z : RMComplexSpace F) : G (φ z) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, rmLevelThetaCoord P e n r τ i z ≠ 0 := (h_lifts z).exists_ne_zero
    obtain ⟨a, ha⟩ : ∃ a, (θ ∘ φ) z a ≠ 0 := ((h_pull hM).hasFieldCoords z).exists_ne_zero
    have hi' : θ' (φ z) i ≠ 0 := by
      obtain ⟨h_lands_iff, -⟩ := h_lifts z i
      obtain ⟨h_lands_iff', -⟩ := (h_pull hu).hasFieldCoords z i
      exact (h_lands_iff'.mp (h_lands_iff.mpr hi.isUnit)).ne_zero
    intro h_zero
    apply ha
    simpa [h_zero, hσ_val, hφ, hi, q] using hG_val i a (φ z) hi'
  have hG_const : G l = G 0 := by
    simpa using
      (hu.isAppellHumbert.add hM.isAppellHumbert.neg).apply_smul_of_nonpos hG l (by simp) 1
  have hG_zero : G 0 ≠ 0 := by simpa using hG_ne 0
  obtain ⟨-, hG_shift⟩ : Differentiable ℂ G ∧ ∀ l' ∈ u.lattice, ∀ z : W,
      G (z + l') = (χ' * χ⁻¹) l' * Complex.exp ((B' + -B') l' z + (B' + -B') l' l' / 2) * G z :=
    hG
  simpa [hG_const, hG_zero, hM.isAppellHumbert.ne_zero hl, field, eq_comm] using hG_shift l hl 0

theorem exists_rmUniformisation_of_isSeparatingFamily (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {A : Over (Spec (CommRingCat.of ℂ))}
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} [New.IsAbelianScheme A] (d : ℕ)
    (h_smooth : SmoothOfRelativeDimension d A.hom) (hN : N.IsProjEmbedding A.hom)
    (h_par : N.picClass.ParallelogramLaw) (eA : RMComplexSpace F →+ ComplexPoint A)
    (h_sep : IsSeparatingFamily (atGeneric eA))
    (h_lifts : ∀ z : RMComplexSpace F,
      N.IsHomogeneousCoords (eA z).left (fun s ↦ rmLevelThetaCoord P e n r τ s z))
    (h_kill : ∀ l ∈ rmLattice P τ, eA l = 0) :
    ∃ u : Uniformisation A (RMComplexSpace F),
      HasThetaCoords u.lattice (atGeneric u.expMap) N (rmAutomorphyForm e (r * r * n) τ)
        (rmMultiplier e (r * r * n) τ) (flip (rmLevelThetaCoord P e n r τ)) ∧
      u.expMap = eA ∧ u.lattice = rmLattice P τ ∧ d = Module.finrank ℚ F := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  have hpos := rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  obtain ⟨u⟩ : Nonempty (Uniformisation A (Fin d → ℂ)) := hN.nonempty_uniformisation h_smooth
  have hY : HasThetaCoords (rmLattice P τ) (atGeneric eA) N (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) (flip (rmLevelThetaCoord P e n r τ)) :=
    .mk hN.isLinearSystem hAH (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ) h_lifts
  obtain ⟨B', χ', θ', hu, h_pos⟩ := u.appell_humbert hN h_par
  obtain ⟨φ, hφ⟩ := u.universal eA (hY.holomorphicAt hN 0)
  have hφ_mem : ∀ l ∈ rmLattice P τ, φ l ∈ u.lattice := fun l hl ↦ by
    rw [u.eq_zero_iff, hφ, h_kill l hl]
  have h_pull : HasThetaCoords (rmLattice P τ) (atGeneric eA) N (B'.pullForm φ) (χ' ∘ φ)
      (θ' ∘ φ) := by
    have h := hu.pull φ (f := 𝟙 _) (e' := atGeneric eA) (fun z ↦ by
      rw [Category.comp_id, atGeneric_eq, atGeneric_eq]; exact congrArg Over.Hom.left (hφ z))
      hφ_mem
    rwa [LineBundle.pull_id] at h
  obtain ⟨w, h_frame⟩ := picClass_eq_iff.mp (rfl : N.picClass = N.picClass)
  obtain ⟨h_riem, hχ', -⟩ := h_pull.riemannForm_eq_of_isFrame hY h_frame (hY.holomorphicAt hN)
    fun l hl ↦ atGeneric_add_of_map_eq_zero eA (h_kill l hl)
  have h_dual (b : Fin d → ℂ) (hb : ∀ l ∈ rmLattice P τ, B'.riemannPhase (φ l) b = 1)
      (l : Fin d → ℂ) (hl : l ∈ u.lattice) : B'.riemannPhase l b = 1 := by
    have h := rmMultiplier_eq_of_pullback P he hn hr τ hN h_sep hY h_kill hu hφ h_riem
      (hu.pull_translate (u.atGeneric_add b))
      (fun l' hl' ↦ by rw [hb l' hl', mul_one]; exact hχ' l' hl') l hl
    exact mul_left_cancel₀ (hu.isAppellHumbert.ne_zero hl) (h.trans (mul_one _).symm)
  let T : (Fin d → ℂ) →ₗ[ℝ] RMComplexSpace F →ₗ[ℝ] ℝ :=
    (B'.riemannForm ∘ₗ φ.toLinearMap.restrictScalars ℝ).flip
  have h_nondeg : (RealComplexForm.riemannForm (B'.pullForm φ)).Nondegenerate := by
    simpa only [h_riem] using hpos.nondegenerate (L := rmLattice P τ)
  have hTF : Function.Bijective (T ∘ φ) := (LinearMap.BilinForm.toDual _ h_nondeg.flip).bijective
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← h_pos.nondegenerate.flip.ker_eq_bot]
    refine LinearMap.le_ker_iff_comp_subtype_eq_zero.mpr
      (LinearMap.flip_inj (LinearMap.ext_on (IsZLattice.span_top (L := u.lattice)) fun l hl ↦ ?_))
    refine eq_zero_of_forall_fourierChar_eq_one _ fun ⟨b, hb⟩ ↦ ?_
    have hb_dual : ∀ l ∈ rmLattice P τ, B'.riemannPhase (φ l) b = 1 := fun l _ ↦ by
      have h0 : B'.riemannForm (φ l) b = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp hb) l
      simp [RealComplexForm.riemannPhase, h0]
    exact h_dual b hb_dual l hl
  let φ_equiv : RMComplexSpace F ≃ₗ[ℂ] (Fin d → ℂ) :=
    .ofBijective φ.toLinearMap (.of_comp_left hTF hT)
  have he' : ⇑eA = u.expMap ∘ φ_equiv := (funext hφ).symm
  have h_ker (z : RMComplexSpace F) (hz : eA z = 0) : z ∈ rmLattice P τ := by
    have hφz_mem : φ z ∈ u.lattice := by rw [u.eq_zero_iff, hφ, hz]
    refine (hpos.isDualFamily (L := rmLattice P τ)).mem_of_forall_eq_one z fun y ↦ ?_
    have h_dual_y : ∀ l ∈ rmLattice P τ, B'.riemannPhase (φ l) (φ y) = 1 := fun l hl ↦ by
      simpa [← h_riem, riemannForm_pullForm] using
        ((hpos.isDualFamily (L := rmLattice P τ)).periodic y).2 l hl 0
    rw [← h_riem]
    exact h_dual (φ y) h_dual_y (φ z) hφz_mem
  have h_imm (z v : RMComplexSpace F) (hv : IsFirstOrderConst (atGeneric eA) z v) : v = 0 := by
    obtain ⟨h_hol, h_only_zero⟩ := u.immersive (φ z)
    rw [he'] at hv
    have h_φv : IsFirstOrderConst (atGeneric u.expMap) (φ z) (φ v) :=
      (isJet_comp_iff φ.hasFDerivAt h_hol).mp hv
    exact φ_equiv.ker.le (h_only_zero (φ v) h_φv)
  have h_dim : d = Module.finrank ℚ F := by
    have h1 := φ_equiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Module.finrank_self, mul_one,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank] at h1
    exact h1.symm
  refine ⟨{ expMap := eA
            lattice := rmLattice P τ
            surjective := by simpa only [he'] using u.surjective.comp φ_equiv.surjective
            eq_zero_iff := fun z ↦ ⟨h_kill z, h_ker z⟩
            immersive := fun z ↦ ⟨hY.holomorphicAt hN z, h_imm z⟩
            universal := fun γ hγ ↦ ?_ }, hY, rfl, rfl, h_dim⟩
  obtain ⟨φ', hφ'⟩ := u.universal γ hγ
  refine ⟨φ_equiv.symm.toContinuousLinearEquiv ∘L φ', fun w ↦ ?_⟩
  simp [he', hφ']

theorem exists_rmUniformisation_pullback (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {S : Scheme.{0}} {η : Spec (CommRingCat.of ℂ) ⟶ S}
    {A : Over S} [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} (hN : N.IsProjEmbedding A.hom)
    (h_par : N.picClass.ParallelogramLaw) {eA : RMComplexSpace F →+ (Over.mk η ⟶ A)}
    (he_coords : ∀ z : RMComplexSpace F,
      N.IsHomogeneousCoords (eA z).left (fun s ↦ rmLevelThetaCoord P e n r τ s z))
    (he_fibre : IsSeparatingFamily fun z : RMComplexSpace F ↦
      (CartesianMonoidalCategory.lift (eA z) (𝟙 (Over.mk η))).left)
    (he_lattice : ∀ l ∈ rmLattice P τ, eA l = 0)
    (d : ℕ) (h_smooth : SmoothOfRelativeDimension d ((Over.pullback η).obj A).hom) :
    ∃ u : Uniformisation ((Over.pullback η).obj A) (RMComplexSpace F),
      HasThetaCoords u.lattice (atGeneric u.expMap)
        (N.pull ((Over.mapPullbackAdj η).counit.app A).left)
        (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ)
        (flip (rmLevelThetaCoord P e n r τ)) ∧
      u.expMap = .comp (Variety.fibrePointMap (E := F) A η) eA ∧
      u.lattice = rmLattice P τ ∧ d = Module.finrank ℚ F := by
  have h_fibre := isGroupBaseChange_counit (O := 𝓞 F) (A := A) η
  refine exists_rmUniformisation_of_isSeparatingFamily P he hn hr τ d h_smooth
    (hN.of_isPullback h_fibre.isPullback) ?_ (.comp (Variety.fibrePointMap (E := F) A η) eA) ?_
    ?_ ?_
  · simp [Pic.ParallelogramLaw, ↓h_fibre.atPoint_picClass_pull, h_par _]
  · simpa [Variety.fibrePointMap_left] using he_fibre
  · simp [Variety.fibrePointMap_left, he_coords, IsHomogeneousCoords.pull_iff]
  · simp +contextual [he_lattice]

end Lib.HilbertModularForms.Geometry.Engine
