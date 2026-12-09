module

public import Lib.General.Geometry.DenseComplexPoints
public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.ArcExtension
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.LieExponential
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Concrete `P5b-1`: `CarayolTorusModel` & Transport Along a Valuative Arc

PEL-free Carayol analogue of `New.ThetaObject.TorusModel`,
`New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`, and
`New.ThetaObject.TorusModel.exists_torusModel_of_isPullbackAlong`:
* `CarayolTorusModel`: bundles a `New.Uniformisation` of `x.groupScheme` by `carayolTangentSpace F`
  over a `New.ValuativeArc O`, a positive Riemann form `B`, Appell–Humbert multiplier `χ`, and
  spanning theta coordinates `θ` for `x.lineBundle`,
* `exists_carayolTorusModel_of_isSeparatingFamily`: constructs `CarayolTorusModel` over `ℂ` at `ηn`
  from `(e_η, he_ker, he_fib, he_coords)`,
* `exists_carayolTorusModel_of_isPullbackAlong`: transports a `CarayolTorusModel` from the generic
  point `Spec ℂ` back to a valuative arc `Spec O` via Néron extension (`Lib.Shimura.ArcExtension`).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- PEL-free complex-torus model for a `CarayolThetaObject` over a `New.ValuativeArc O`. -/
structure CarayolTorusModel {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    (x : CarayolThetaObject X (Spec (CommRingCat.of O))) where
  uniformisation : New.Uniformisation x.groupScheme (carayolTangentSpace F)
  B : New.ThetaTori.LatticeForm uniformisation.lattice
  χ : carayolTangentSpace F → ℂ
  θ : carayolTangentSpace F → H → ℂ
  hasThetaCoords : New.HasThetaCoords uniformisation.lattice
    (New.atGeneric uniformisation.expMap) x.lineBundle B χ θ
  isPosRiemann : New.IsPosRiemann B
  span_theta : Submodule.span ℂ (Set.range fun t : H ↦ (θ · t)) =
    B.thetaSpace (L := uniformisation.lattice) χ

private lemma carayol_multiplier_eq_of_pullback {H : Type} [Finite H]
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

/-- Constructs a `CarayolTorusModel` at a complex point `ηn : Spec ℂ ⟶ M.left` from a separating
additive map `e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total)` with lattice kernel `L` and
theta coordinates `carayolThetaCoord`. -/
theorem exists_carayolTorusModel_of_isSeparatingFamily {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
    {ηn : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) (eT : CarayolDualTorsion B ≃+ H)
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT.toAddMonoidHom ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT.toAddMonoidHom → B.riemannPhase x y = 1)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B (Lg.comap eT.toAddMonoidHom))
      (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (he_fib : New.IsSeparatingFamily fun u : carayolTangentSpace F ↦
      (lift (e_η u) (𝟙 (Over.mk ηn))).left)
    (he_coords : ∀ u, X.lineBundle.IsHomogeneousCoords (e_η u).left fun t : H ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) u) :
    Nonempty (CarayolTorusModel (X := X) ηn) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv H eT.symm.toEquiv
  let h₁ := carayolRescaledAction hact hodd
  have h_ah : New.IsAppellHumbert B h₁.multiplier := h₁.isAppellHumbert
  have h_posB : New.IsPosRiemann B := New.isPosRiemann_of_re_pos h₁.pos
  let θ : carayolTangentSpace F → H → ℂ := fun u t ↦ carayolThetaCoord h₁ θ₀ (eT.symm t) u
  have h_span_theta : Submodule.span ℂ (Set.range fun t : H ↦ (θ · t)) =
      B.thetaSpace (L := L) h₁.multiplier := by
    have h_range : (Set.range fun t : H ↦ (θ · t)) = Set.range (carayolThetaCoord h₁ θ₀) := by
      ext f
      simp [θ, eT.symm.surjective.exists]
    rw [h_range]
    exact (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).2
  let e : carayolTangentSpace F →+ New.ComplexPoint ηn.groupScheme :=
    (ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm.toAddEquiv.toAddMonoidHom.comp e_η
  have he_left (u : carayolTangentSpace F) :
      (e u).left = (lift (e_η u) (𝟙 (Over.mk ηn))).left := by
    refine Limits.pullback.hom_ext ?_ ?_
    · simpa [Limits.pullback.lift_fst] using! ηn.isGroupBaseChange.isPullback.lift_fst ..
    · trans 𝟙 (Spec (CommRingCat.of ℂ))
      · exact (e u).w
      · symm; simp
  have he_ker_e (u : carayolTangentSpace F) : u ∈ L ↔ e u = 0 := by
    rw [← he_ker u]
    exact ((ηn.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm.toAddEquiv.map_eq_zero_iff).symm
  have he_kill : ∀ l ∈ L, e l = 0 := fun l hl ↦ (he_ker_e l).mp hl
  have he_sep : New.IsSeparatingFamily (New.atGeneric e) := by
    rw [New.atGeneric_eq]
    simp_rw [he_left]
    exact he_fib
  have hN : ηn.lineBundle.IsProjEmbedding ηn.groupScheme.hom :=
    X.embeds.of_isPullback ηn.isGroupBaseChange.isPullback
  have h_par : ηn.lineBundle.picClass.ParallelogramLaw := fun U u v ↦ by
    have h := X.class_laws.1 (ηn.isGroupBaseChange.pointEquiv u) (ηn.isGroupBaseChange.pointEquiv v)
    simp only [CarayolThetaObject.lineBundle, ηn.isGroupBaseChange.atPoint_picClass_pull,
      LinearEquiv.map_add, map_sub ηn.isGroupBaseChange.pointEquiv, LinearEquiv.map_zero]
    exact h
  have h_smooth : SmoothOfRelativeDimension (carayolAbelianDim F) ηn.groupScheme.hom := by
    simp only [CarayolThetaObject.groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]
    infer_instance
  have hY : New.HasThetaCoords L (New.atGeneric e) ηn.lineBundle B h₁.multiplier θ :=
    { isLinearSystem := hN.isLinearSystem
      isAppellHumbert := h_ah
      mem_thetaSpace := fun t ↦ (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀.1 hθ₀.2).1 (eT.symm t)
      hasFieldCoords := fun u ↦ by
        rw [New.atGeneric_eq, CarayolThetaObject.lineBundle, New.LineBundle.IsHomogeneousCoords.pull_iff]
        have h_eq : (e u).left ≫ ηn.toFamily.left = (e_η u).left :=
          ηn.isGroupBaseChange.isPullback.lift_fst _ _ _
        rw [h_eq]
        exact he_coords u }
  obtain ⟨u⟩ : Nonempty (New.Uniformisation ηn.groupScheme (Fin (carayolAbelianDim F) → ℂ)) :=
    hN.nonempty_uniformisation h_smooth
  obtain ⟨B', χ', θ', hu, h_pos⟩ := u.appell_humbert hN h_par
  obtain ⟨F_lin, hF⟩ := u.universal e (hY.holomorphicAt hN 0)
  have hF_mem : ∀ l ∈ L, F_lin l ∈ u.lattice := fun l hl ↦ by
    rw [u.eq_zero_iff, hF, he_kill l hl]
  have h_pull : New.HasThetaCoords L (New.atGeneric e) ηn.lineBundle (B'.pullForm F_lin)
      (χ' ∘ F_lin) (θ' ∘ F_lin) := by
    have h := hu.pull F_lin (f := 𝟙 _) (e' := New.atGeneric e) (fun z ↦ by
      rw [Category.comp_id, New.atGeneric_eq, New.atGeneric_eq]
      exact congrArg Over.Hom.left (hF z)) hF_mem
    rwa [New.LineBundle.pull_id] at h
  obtain ⟨w, h_frame⟩ := New.LineBundle.picClass_eq_iff.mp
    (rfl : ηn.lineBundle.picClass = ηn.lineBundle.picClass)
  obtain ⟨h_riem, hχ', -⟩ := h_pull.riemannForm_eq_of_isFrame hY h_frame (hY.holomorphicAt hN)
    fun l hl ↦ New.atGeneric_add_of_map_eq_zero e (he_kill l hl)
  have h_dual (b : Fin (carayolAbelianDim F) → ℂ) (hb : ∀ l ∈ L, B'.riemannPhase (F_lin l) b = 1)
      (l : Fin (carayolAbelianDim F) → ℂ) (hl : l ∈ u.lattice) : B'.riemannPhase l b = 1 := by
    have h := carayol_multiplier_eq_of_pullback hN he_sep hY h_span_theta he_kill hu hF h_riem
      (hu.pull_translate (u.atGeneric_add b))
      (fun l' hl' ↦ by rw [hb l' hl', mul_one]; exact hχ' l' hl') l hl
    exact mul_left_cancel₀ (hu.isAppellHumbert.ne_zero hl) (h.trans (mul_one _).symm)
  let T : (Fin (carayolAbelianDim F) → ℂ) →ₗ[ℝ] carayolTangentSpace F →ₗ[ℝ] ℝ :=
    (B'.riemannForm ∘ₗ F_lin.toLinearMap.restrictScalars ℝ).flip
  have h_nondeg : (New.RealComplexForm.riemannForm (B'.pullForm F_lin)).Nondegenerate := by
    simpa only [h_riem] using h_posB.nondegenerate (L := L)
  have hTF : Function.Bijective (T ∘ F_lin) :=
    (LinearMap.BilinForm.toDual _ h_nondeg.flip).bijective
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← h_pos.nondegenerate.flip.ker_eq_bot]
    refine LinearMap.le_ker_iff_comp_subtype_eq_zero.mpr
      (LinearMap.flip_inj (LinearMap.ext_on (IsZLattice.span_top (L := u.lattice)) fun l hl ↦ ?_))
    refine New.eq_zero_of_forall_fourierChar_eq_one _ fun ⟨b, hb⟩ ↦ ?_
    have hb_dual : ∀ l ∈ L, B'.riemannPhase (F_lin l) b = 1 := fun l _ ↦ by
      have h0 : B'.riemannForm (F_lin l) b = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hb) l
      rw [New.RealComplexForm.riemannPhase, h0, AddChar.map_zero_eq_one]
      rfl
    exact h_dual b hb_dual l hl
  let F_equiv : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ) :=
    .ofBijective F_lin.toLinearMap (.of_comp_left hTF hT)
  have he : ⇑e = u.expMap ∘ F_equiv := (funext hF).symm
  have h_imm (z v : carayolTangentSpace F)
      (hv : New.IsFirstOrderConst (New.atGeneric e) z v) : v = 0 := by
    obtain ⟨h_hol, h_only_zero⟩ := u.immersive (F_lin z)
    rw [he] at hv
    have h_Fv : New.IsFirstOrderConst (New.atGeneric u.expMap) (F_lin z) (F_lin v) :=
      (New.isJet_comp_iff F_lin.hasFDerivAt h_hol).mp hv
    exact F_equiv.ker.le (h_only_zero (F_lin v) h_Fv)
  let u_car : New.Uniformisation ηn.groupScheme (carayolTangentSpace F) :=
    { expMap := e
      lattice := L
      surjective := by simpa only [he] using u.surjective.comp F_equiv.surjective
      eq_zero_iff := he_ker_e
      immersive := fun z ↦ ⟨hY.holomorphicAt hN z, h_imm z⟩
      universal := fun γ hγ ↦ by
        obtain ⟨F', hF'⟩ := u.universal γ hγ
        exact ⟨F_equiv.symm.toContinuousLinearEquiv ∘L F', fun w ↦ by simp [he, hF']⟩ }
  exact ⟨{ uniformisation := u_car
           B := B
           χ := h₁.multiplier
           θ := θ
           hasThetaCoords := hY
           isPosRiemann := h_posB
           span_theta := h_span_theta }⟩

/-- Transports a `CarayolTorusModel` from the generic fibre `Spec ℂ` back to a valuative arc `Spec O`
(`New.ValuativeArc O`) via Néron extension of sections along `New.ValuativeArc.genericPt`. -/
theorem exists_carayolTorusModel_of_isPullbackAlong {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    {y : CarayolThetaObject X (Spec (CommRingCat.of O))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hxy : New.ValuativeArc.genericPt (O := O) ≫ y = x)
    (m : CarayolTorusModel (X := X) x) :
    Nonempty (CarayolTorusModel (X := X) y) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let pmap := y.pullbackMap hxy
  have h_comp : pmap.left ≫ y.toFamily.left = x.toFamily.left :=
    y.isGroupBaseChange.isPullback.lift_fst _ _ _
  have hbc : New.IsGroupBaseChange (New.ValuativeArc.genericPt (O := O)) pmap := by
    have h_square : IsPullback (pmap.left ≫ y.toFamily.left) x.groupScheme.hom X.total.hom x := by
      simpa only [h_comp] using x.isGroupBaseChange.isPullback
    have hx_bc := x.isGroupBaseChange
    subst hxy
    refine ⟨.of_right h_square (y.pullbackMap rfl).w y.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
    let e := hx_bc.pointEquiv ≪≫ₗ
      (y.isGroupBaseChange.pointEquiv (T := (Over.map (New.ValuativeArc.genericPt (O := O))).obj U)).symm
    have he u : (Over.map (New.ValuativeArc.genericPt (O := O))).map u ≫ y.pullbackMap rfl = e u :=
      y.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
    exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩
  have h_lb : x.lineBundle = y.lineBundle.pull pmap.left :=
    (congrArg X.lineBundle.pull h_comp.symm).trans (New.LineBundle.pull_comp _ _ _)
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) ≃ₗ[𝓞 (cmCompositum F d)]
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
    LinearEquiv.ofBijective hbc.pullSection
      (hbc.pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt)
  have hj_comp (s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :
      (j s).left ≫ pmap.left = New.ValuativeArc.genericPt ≫ s.left :=
    hbc.pullSection_comp s
  let e' : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme) :=
    j.symm.toAddEquiv.toAddMonoidHom.comp m.uniformisation.expMap
  have h_atGen : New.atGeneric e' =
      fun w ↦ New.atGeneric m.uniformisation.expMap w ≫ pmap.left := by
    funext w
    have h_eq : (m.uniformisation.expMap w).left ≫ pmap.left =
        New.ValuativeArc.genericPt ≫ (j.symm (m.uniformisation.expMap w)).left := by
      simp [← hj_comp]
    exact h_eq.symm
  have hy_proj : y.lineBundle.IsProjEmbedding y.groupScheme.hom :=
    X.embeds.of_isPullback y.isGroupBaseChange.isPullback
  have hx_proj : x.lineBundle.IsProjEmbedding x.groupScheme.hom :=
    X.embeds.of_isPullback x.isGroupBaseChange.isPullback
  have h_univ {W : Type} [New.FinComplexSpace W]
      (γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
      (hγ : New.HolomorphicAt (New.atGeneric γ) 0) :
      ∃ F' : W →L[ℂ] carayolTangentSpace F, ∀ z : W, e' (F' z) = γ z := by
    obtain ⟨q, hq_an, hq_coords⟩ := hγ.exists_isHomogeneousCoords hy_proj.isLinearSystem
    have hq_coords_x : ∀ᶠ w : W in nhds 0,
        x.lineBundle.IsHomogeneousCoords (New.atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
      filter_upwards [hq_coords] with w hw
      rw [h_lb, New.LineBundle.IsHomogeneousCoords.pull_iff]
      change y.lineBundle.IsHomogeneousCoords ((j (γ w)).left ≫ pmap.left) (q w)
      rwa [hj_comp]
    obtain ⟨F', hF'⟩ : ∃ F' : W →L[ℂ] carayolTangentSpace F,
        ∀ z : W, m.uniformisation.expMap (F' z) = j (γ z) :=
      m.uniformisation.universal (j.toAddMonoidHom.comp γ)
        (.of_isHomogeneousCoords hx_proj hq_an hq_coords_x fun _ ↦ Over.w _)
    exact ⟨F', fun z ↦ by simp [e', hF']⟩
  let u' : New.Uniformisation y.groupScheme (carayolTangentSpace F) :=
    { m.uniformisation with
      expMap := e'
      surjective := j.symm.surjective.comp m.uniformisation.surjective
      eq_zero_iff := by simp [e', New.Uniformisation.eq_zero_iff]
      immersive := fun z ↦ by
        rw [h_atGen]
        exact m.uniformisation.isHolomorphicImmersionAt_of_isPullback hbc.isPullback z
      universal := h_univ }
  have h_theta' : New.HasThetaCoords u'.lattice (New.atGeneric u'.expMap) y.lineBundle m.B m.χ m.θ :=
    { m.hasThetaCoords with
      isLinearSystem := hy_proj.isLinearSystem
      hasFieldCoords := fun z ↦ by
        dsimp only [u']
        rw [h_atGen, ← New.LineBundle.IsHomogeneousCoords.pull_iff, ← h_lb]
        exact m.hasThetaCoords.hasFieldCoords z }
  exact ⟨{ uniformisation := u'
           B := m.B
           χ := m.χ
           θ := m.θ
           hasThetaCoords := h_theta'
           isPosRiemann := m.isPosRiemann
           span_theta := m.span_theta }⟩

end Lib.HilbertGalois.Carayol
