module

public import Lib.General.Geometry.DenseComplexPoints
public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.Shimura.AbelianScheme.Basic
import Lib.Shimura.ArcExtension
import Lib.Shimura.ThetaModuli.FamilyFromPoints
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.LieExponential
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-! Complex fibre dimension `4g` and exact kernel `carayolBetaPeriodLattice` of `ε n`. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_multiplier_eq_of_pullback' {H : Type} [Finite H]
    {V W : Type} [New.FinComplexSpace V] [New.FinComplexSpace W]
    {L : Submodule ℤ V} [New.IsFullRankLattice L] {B : New.ThetaTori.LatticeForm L}
    {χ : V → ℂ} {θ : V → H → ℂ}
    {A : Over (Spec (CommRingCat.of ℂ))} {N M : New.LineBundle A.left H}
    [New.IsAbelianScheme A] (hN : N.IsProjEmbedding A.hom)
    {e : V →+ New.ComplexPoint A} (h_sep : New.IsSeparatingFamily (New.atGeneric e))
    (hY : New.HasThetaCoords L (New.atGeneric e) N B χ θ)
    (h_span : Submodule.span ℂ (Set.range fun t : H ↦ (θ · t)) = B.thetaSpace χ)
    (h_kill : ∀ l ∈ L, e l = 0)
    {u : New.Uniformisation A W} {B' : New.ThetaTori.LatticeForm u.lattice}
    {χ' : W → ℂ} {θ' : W → H → ℂ}
    (hu : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) N B' χ' θ')
    {F : V →L[ℂ] W} (hF : ∀ z : V, u.expMap (F z) = e z)
    (h_riem : New.RealComplexForm.riemannForm (B'.pullForm F) = B.riemannForm)
    {χM : W → ℂ} {θM : W → H → ℂ}
    (hM : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) M B' χM θM)
    (hχ : ∀ l ∈ L, χM (F l) = χ l) (l : W) (hl : l ∈ u.lattice) :
    χM l = χ' l := by
  have h_lifts (z : V) : N.IsHomogeneousCoords (e z).left (θ z) := hY.hasFieldCoords z
  have h_pull {M : New.LineBundle A.left H} {χM : W → ℂ} {θM : W → H → ℂ}
      (hM : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) M B' χM θM) :
      New.HasThetaCoords L (fun z : V ↦ (e z).left) M (B'.pullForm F) (χM ∘ F) (θM ∘ F) := by
    have h := hM.pull F (f := 𝟙 _) (e' := fun z ↦ (e z).left) (fun z ↦ by
      rw [Category.comp_id, New.atGeneric_eq]; exact congrArg Over.Hom.left (hF z))
      fun l hl ↦ by rw [u.eq_zero_iff, hF, h_kill l hl]
    rwa [New.LineBundle.pull_id] at h
  obtain ⟨ev, h_ev, h_ev_coord, -⟩ := New.Variety.exists_theta_evaluation hY
  have h_range : B.thetaSpace χ ≤ ev.range := by
    rw [← h_span, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨New.Variety.coordSection hY.isLinearSystem t, h_ev_coord t⟩
  let q (z : V) : ℂ := Complex.exp ((B z z - B'.pullForm F z z) / 2)
  have h_mem_range (a : H) : (fun z : V ↦ q z * (θM ∘ F) z a) ∈ ev.range :=
    h_range <| (h_pull hM).isAppellHumbert.exp_mul_mem_thetaSpace hY.isAppellHumbert h_riem hχ
      ((h_pull hM).mem_thetaSpace a)
  choose σ hσ using h_mem_range
  have hσ_val (a i : H) (z : V) (hz : θ z i ≠ 0) :
      (σ a).val i (CommRingCat.of ℂ) (e z).left = q z * θM (F z) a / θ z i :=
    (h_ev (σ a) _).mp (hσ a) i z hz
  have h_reg (p : H × H) :
      New.PointFn.IsRegularOn ((σ p.2).val p.1) ((N.mul M.inv).opens p) :=
    ((σ p.2).prop.left.left p.1).mono inf_le_left
  have h_sec : (N.mul M.inv).IsSection fun p : H × H ↦ (σ p.2).val p.1 := by
    refine ⟨h_reg, fun p p' R x hp hp' ↦ h_sep.pointFn_ext ((h_reg p).mono (by order))
      ((N.mul M.inv).regular .. |>.mul (h_reg p')) ?_ R x
      (New.landsIn_inf.mpr ⟨New.landsIn_inf.mpr ⟨hp, hp'⟩, hp'⟩)⟩
    simp +contextual [h_lifts .., hσ_val, (h_pull hM).hasFieldCoords .., field]
  obtain ⟨G, hG, hG_val⟩ := hu.exists_theta_of_isSection hM h_sec (hu.holomorphicAt hN)
    fun l hl z _ ↦ by rw [u.atGeneric_add_of_mem l hl z]
  have hG_ne (z : V) : G (F z) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : H, θ z i ≠ 0 := (h_lifts z).exists_ne_zero
    obtain ⟨a, ha⟩ : ∃ a : H, (θM ∘ F) z a ≠ 0 := ((h_pull hM).hasFieldCoords z).exists_ne_zero
    have hi' : θ' (F z) i ≠ 0 := by
      obtain ⟨h_lands_iff, -⟩ := h_lifts z i
      obtain ⟨h_lands_iff', -⟩ := (h_pull hu).hasFieldCoords z i
      exact (h_lands_iff'.mp (h_lands_iff.mpr hi.isUnit)).ne_zero
    intro h_zero
    apply ha
    simpa [h_zero, hσ_val, hF, hi, q] using hG_val i a (F z) hi'
  have hG_const : G l = G 0 := by
    simpa using
      (hu.isAppellHumbert.add hM.isAppellHumbert.neg).apply_smul_of_nonpos hG l (by simp) 1
  have hG_zero : G 0 ≠ 0 := by simpa using hG_ne 0
  obtain ⟨-, hG_shift⟩ : Differentiable ℂ G ∧ ∀ l ∈ u.lattice, ∀ z : W,
      G (z + l) = (χ' * χM⁻¹) l * Complex.exp ((B' + -B') l z + (B' + -B') l l / 2) * G z := hG
  simpa [hG_const, hG_zero, hM.isAppellHumbert.ne_zero hl, field, eq_comm] using hG_shift l hl 0

lemma carayol_fibre_dim_and_ker {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {J : Type} [AddCommGroup J] [Fintype J]
    {S : Scheme} {η : Spec (CommRingCat.of ℂ) ⟶ S}
    {A : Over S} [New.IsAbelianScheme A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {N : New.LineBundle A.left J} (hN : N.IsProjEmbedding A.hom) (h_par : N.picClass.ParallelogramLaw)
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    (eT : CarayolDualTorsion B ≃+ J)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
        (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    {e : carayolTangentSpace F →+ (Over.mk η ⟶ A)}
    (he_coords : ∀ u, N.IsHomogeneousCoords (e u).left fun t : J ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) u)
    (he_fib : New.IsSeparatingFamily fun u : carayolTangentSpace F ↦
      (lift (e u) (𝟙 (Over.mk η))).left)
    (d_s : ℕ) (h_smooth : SmoothOfRelativeDimension d_s (Limits.pullback.snd A.hom η)) :
    d_s = carayolAbelianDim F ∧ ∀ u, e u = 0 ↔ u ∈ L := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv J eT.symm.toEquiv
  let h₁ := carayolRescaledAction hact hodd
  have h_ah : New.IsAppellHumbert B h₁.multiplier := h₁.isAppellHumbert
  have h_posB : New.IsPosRiemann B := New.isPosRiemann_of_re_pos h₁.pos
  have hbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 (cmCompositum F d)) (A := A) η
  let A_η := (Over.pullback η).obj A
  let fst_η : A_η.left ⟶ A.left := ((Over.mapPullbackAdj η).counit.app A).left
  have hN_η : (N.pull fst_η).IsProjEmbedding A_η.hom := hN.of_isPullback hbc.isPullback
  have h_par_η : (N.pull fst_η).picClass.ParallelogramLaw := fun U u v ↦ by
    have h := h_par (hbc.pointEquiv u) (hbc.pointEquiv v)
    simp only [fst_η, hbc.atPoint_picClass_pull, LinearEquiv.map_add,
      map_sub hbc.pointEquiv, LinearEquiv.map_zero]
    exact h
  let e_η : carayolTangentSpace F →+ New.ComplexPoint A_η :=
    (New.Variety.fibrePointMap (E := cmCompositum F d) A η).toAddMonoidHom.comp e
  have he_left (u : carayolTangentSpace F) :
      (e_η u).left = (lift (e u) (𝟙 (Over.mk η))).left :=
    New.Variety.fibrePointMap_left A (e u)
  have he_sep : New.IsSeparatingFamily (New.atGeneric e_η) := by
    rw [New.atGeneric_eq]; simp_rw [he_left]; exact he_fib
  have h_kill (l : carayolTangentSpace F) (hl : l ∈ L) : e_η l = 0 := by
    suffices e l = 0 by simp [e_η, this]
    have hθ_mem := (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).1
    let c : ℂ := h₁.multiplier l * Complex.exp (B l 0 + B l l / 2)
    have hc_ne : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have h_eq : (fun t : J ↦ carayolThetaCoord h₁ θ₀ (eT.symm t) (0 + l)) =
        c • fun t : J ↦ carayolThetaCoord h₁ θ₀ (eT.symm t) 0 := by
      ext t; simpa [c, add_comm (0 : carayolTangentSpace F) l] using (hθ_mem (eT.symm t)).2 l hl 0
    have h_zero : N.IsHomogeneousCoords (e 0).left fun t : J ↦
        carayolThetaCoord h₁ θ₀ (eT.symm t) (0 + l) := by
      rw [h_eq]; exact (he_coords 0).smul hc_ne.isUnit
    have h_left : (e (0 + l)).left = (e 0).left :=
      hN.eq_of_isHomogeneousCoords (by simp) (he_coords (0 + l)) h_zero (N.exists_landsIn _)
    simpa using Over.OverMorphism.ext h_left
  let θ : carayolTangentSpace F → J → ℂ := fun u t ↦ carayolThetaCoord h₁ θ₀ (eT.symm t) u
  have h_span_theta : Submodule.span ℂ (Set.range fun t : J ↦ (θ · t)) =
      B.thetaSpace (L := L) h₁.multiplier := by
    have h_range : (Set.range fun t : J ↦ (θ · t)) = Set.range (carayolThetaCoord h₁ θ₀) := by
      ext f; simp [θ, eT.symm.surjective.exists]
    rw [h_range]; exact (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).2
  have hY : New.HasThetaCoords L (New.atGeneric e_η) (N.pull fst_η) B h₁.multiplier θ :=
    { isLinearSystem := hN_η.isLinearSystem
      isAppellHumbert := h_ah
      mem_thetaSpace := fun t ↦ (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).1 (eT.symm t)
      hasFieldCoords := fun u ↦ by
        rw [New.atGeneric_eq, New.LineBundle.IsHomogeneousCoords.pull_iff]
        have h_eq : (e_η u).left ≫ fst_η = (e u).left := hbc.isPullback.lift_fst _ _ _
        rw [h_eq]; exact he_coords u }
  obtain ⟨u⟩ : Nonempty (New.Uniformisation A_η (Fin d_s → ℂ)) :=
    hN_η.nonempty_uniformisation h_smooth
  obtain ⟨B', χ', θ', hu, h_pos⟩ := u.appell_humbert hN_η h_par_η
  obtain ⟨F_lin, hF⟩ := u.universal e_η (hY.holomorphicAt hN_η 0)
  have hF_mem : ∀ l ∈ L, F_lin l ∈ u.lattice := fun l hl ↦ by
    rw [u.eq_zero_iff, hF, h_kill l hl]
  have h_pull : New.HasThetaCoords L (New.atGeneric e_η) (N.pull fst_η)
      (B'.pullForm F_lin) (χ' ∘ F_lin) (θ' ∘ F_lin) := by
    have h := hu.pull F_lin (f := 𝟙 _) (e' := New.atGeneric e_η) (fun z ↦ by
      rw [Category.comp_id, New.atGeneric_eq, New.atGeneric_eq]; exact congrArg Over.Hom.left (hF z))
      hF_mem
    rwa [New.LineBundle.pull_id] at h
  obtain ⟨w, h_frame⟩ := New.LineBundle.picClass_eq_iff.mp
    (rfl : (N.pull fst_η).picClass = (N.pull fst_η).picClass)
  obtain ⟨h_riem, hχ', -⟩ := h_pull.riemannForm_eq_of_isFrame hY h_frame (hY.holomorphicAt hN_η)
    fun l hl ↦ New.atGeneric_add_of_map_eq_zero e_η (h_kill l hl)
  have h_dual (b : Fin d_s → ℂ) (hb : ∀ l ∈ L, B'.riemannPhase (F_lin l) b = 1)
      (l : Fin d_s → ℂ) (hl : l ∈ u.lattice) : B'.riemannPhase l b = 1 := by
    have h := carayol_multiplier_eq_of_pullback' hN_η he_sep hY h_span_theta h_kill hu hF h_riem
      (hu.pull_translate (u.atGeneric_add b))
      (fun l' hl' ↦ by rw [hb l' hl', mul_one]; exact hχ' l' hl') l hl
    exact mul_left_cancel₀ (hu.isAppellHumbert.ne_zero hl) (h.trans (mul_one _).symm)
  let T : (Fin d_s → ℂ) →ₗ[ℝ] carayolTangentSpace F →ₗ[ℝ] ℝ :=
    (B'.riemannForm ∘ₗ F_lin.toLinearMap.restrictScalars ℝ).flip
  have h_nondeg : (New.RealComplexForm.riemannForm (B'.pullForm F_lin)).Nondegenerate := by
    simpa only [h_riem] using h_posB.nondegenerate (L := L)
  have hTF : Function.Bijective (T ∘ F_lin) := (LinearMap.BilinForm.toDual _ h_nondeg.flip).bijective
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← h_pos.nondegenerate.flip.ker_eq_bot]
    refine LinearMap.le_ker_iff_comp_subtype_eq_zero.mpr
      (LinearMap.flip_inj (LinearMap.ext_on (IsZLattice.span_top (L := u.lattice)) fun l hl ↦ ?_))
    refine New.eq_zero_of_forall_fourierChar_eq_one _ fun ⟨b, hb⟩ ↦ ?_
    have hb_dual : ∀ l ∈ L, B'.riemannPhase (F_lin l) b = 1 := fun l _ ↦ by
      have h0 : B'.riemannForm (F_lin l) b = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hb) l
      rw [New.RealComplexForm.riemannPhase, h0, AddChar.map_zero_eq_one]; rfl
    exact h_dual b hb_dual l hl
  let F_equiv : carayolTangentSpace F ≃ₗ[ℂ] (Fin d_s → ℂ) :=
    .ofBijective F_lin.toLinearMap (.of_comp_left hTF hT)
  have h_dim_eq : d_s = carayolAbelianDim F := by
    have h1 := F_equiv.finrank_eq
    rw [Module.finrank_fin_fun] at h1
    have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [NumberField.IsTotallyReal.finrank,
        NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    have h2 : Module.finrank ℂ (carayolTangentSpace F) = carayolAbelianDim F := by
      simp [carayolTangentSpace, carayolAbelianDim, Module.finrank_pi_fintype, hcard]
      ring
    omega
  refine ⟨h_dim_eq, fun z ↦ ⟨fun hz ↦ ?_, fun hl ↦ ?_⟩⟩
  · have h_ez : e_η z = 0 := by simp [e_η, hz]
    have hFz_mem : F_lin z ∈ u.lattice := by rw [u.eq_zero_iff, hF, h_ez]
    refine h_posB.isDualFamily.mem_of_forall_eq_one z fun y ↦ ?_
    have h_dual_y : ∀ l ∈ L, B'.riemannPhase (F_lin l) (F_lin y) = 1 := fun l hl ↦ by
      simpa [← h_riem, New.riemannForm_pullForm] using
        (h_posB.isDualFamily.periodic y).2 l hl 0
    rw [← h_riem]
    exact h_dual (F_lin y) h_dual_y (F_lin z) hFz_mem
  · exact (hbc.pointEquiv (T := 𝟙_ _)).symm.injective
      ((h_kill z hl).trans (map_zero _).symm)


end Lib.HilbertGalois.Carayol
