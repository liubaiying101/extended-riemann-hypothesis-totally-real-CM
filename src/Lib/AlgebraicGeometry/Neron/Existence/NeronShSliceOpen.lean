module

public import Lib.AlgebraicGeometry.Neron.Existence.WeilExtensionCodim1
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Section Slicing in Special-Fibre Product Opens

Proves `exists_section_slice_mem_open`: given generic points `η` of `Y_s` and `η₀` of `S.X_s`,
a point `ξ` of `(Y ⊗ S.X)_s` lying over `(η, η₀)`, and an open `U ∋ ξ`, there exists an
`R`-section `g₁ : 𝟙_ (Over (Spec R)) ⟶ S.X` whose slice `y ↦ (y, g₁)` maps `η` into `U`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace TensorProduct

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section SliceOpen

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma mem_basicOpen_Spec_of_field {B F : Type u} [CommRing B] [Field F]
    (θ : B →+* F) (h : B) :
    Spec.map (CommRingCat.ofHom θ) default ∈ PrimeSpectrum.basicOpen h ↔ θ h ≠ 0 := by
  have hdef : (default : Spec (.of F)) = closedPoint F := Subsingleton.elim _ _
  rw [hdef]
  show h ∉ ((Spec.map (CommRingCat.ofHom θ)) (closedPoint F)).asIdeal ↔ θ h ≠ 0
  rw [show ((Spec.map (CommRingCat.ofHom θ)) (closedPoint F)).asIdeal =
      Ideal.comap θ (closedPoint F).asIdeal from rfl,
    show (closedPoint F).asIdeal = maximalIdeal F from rfl, maximalIdeal_eq_bot]
  simp [Ideal.mem_comap]

/-- Given `ξ ∈ U ⊆ (Y ⊗ X)` lying over `(η, η₀)` (generic points of `Y_s` and `X_s` with `X`
smooth), finds an `R`-section `g₁ : 𝟙_ (Over (Spec R)) ⟶ X` whose slice `y ↦ (y, g₁)` sends `η`
into `U`. -/
theorem exists_section_slice_mem_open [TauCeti.IsStrictlyHenselianLocalRing R]
    {Y X : Over (Spec (.of R))} [Smooth X.hom]
    {η : Y.left} (hη : IsGenericPointOfSpecialFiber Y.hom η)
    {η₀ : X.left} (_ : IsGenericPointOfSpecialFiber X.hom η₀)
    {ξ : (Y ⊗ X).left} (hfst : (fst Y X).left ξ = η) (hsnd : (snd Y X).left ξ = η₀)
    {U : (Y ⊗ X).left.Opens} (hξU : ξ ∈ U) :
    ∃ g₁ : 𝟙_ (Over (Spec (.of R))) ⟶ X,
      pullback.lift (𝟙 Y.left) (Y.hom ≫ g₁.left)
        (by rw [Category.id_comp, Category.assoc,
          show g₁.left ≫ X.hom = 𝟙 (Spec (.of R)) from by simp,
          Category.comp_id]) η ∈ U := by
  let P := Y ⊗ X
  obtain ⟨A_Y, fY_aff, hfY_aff, y_aff, hy_aff⟩ := Scheme.exists_Spec_apply_eq η
  have hη_range : η ∈ Set.range fY_aff := ⟨y_aff, hy_aff⟩
  obtain ⟨A_X, fX_aff, hfX_aff, x_aff, hx_aff⟩ := Scheme.exists_Spec_apply_eq η₀
  have hη₀_range : η₀ ∈ Set.range fX_aff := ⟨x_aff, hx_aff⟩
  let φY : CommRingCat.of R ⟶ A_Y := Spec.preimage (fY_aff ≫ Y.hom)
  let φX : CommRingCat.of R ⟶ A_X := Spec.preimage (fX_aff ≫ X.hom)
  have hφY : Spec.map φY = fY_aff ≫ Y.hom := Spec.map_preimage _
  have hφX : Spec.map φX = fX_aff ≫ X.hom := Spec.map_preimage _
  let _ : Algebra R A_Y := φY.hom.toAlgebra
  let _ : Algebra R A_X := φX.hom.toAlgebra
  let j_YX : Spec (.of (A_Y ⊗[R] A_X)) ⟶ P.left :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ fY_aff)
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ fX_aff)
      (by
        rw [Category.assoc, Category.assoc, ← hφY, ← hφX, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        ext r
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
          CommRingCat.hom_ofHom, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        change (algebraMap R A_Y r) ⊗ₜ[R] (1 : A_X) = (1 : A_Y) ⊗ₜ[R] (algebraMap R A_X r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul])
  let κ_ξ := P.left.residueField ξ
  let pt_ξ : Spec κ_ξ ⟶ P.left := P.left.fromSpecResidueField ξ
  have hpt_ξ_Y : Set.range (pt_ξ ≫ (fst Y X).left) ⊆ Set.range fY_aff := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hfst]
    exact hη_range
  have hpt_ξ_X : Set.range (pt_ξ ≫ (snd Y X).left) ⊆ Set.range fX_aff := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hsnd]
    exact hη₀_range
  let lY_ξ := IsOpenImmersion.lift fY_aff (pt_ξ ≫ (fst Y X).left) hpt_ξ_Y
  let lX_ξ := IsOpenImmersion.lift fX_aff (pt_ξ ≫ (snd Y X).left) hpt_ξ_X
  have hlY_ξ : lY_ξ ≫ fY_aff = pt_ξ ≫ (fst Y X).left := IsOpenImmersion.lift_fac ..
  have hlX_ξ : lX_ξ ≫ fX_aff = pt_ξ ≫ (snd Y X).left := IsOpenImmersion.lift_fac ..
  let αY : A_Y ⟶ κ_ξ := Spec.preimage lY_ξ
  let αX : A_X ⟶ κ_ξ := Spec.preimage lX_ξ
  have hαY : Spec.map αY = lY_ξ := Spec.map_preimage _
  have hαX : Spec.map αX = lX_ξ := Spec.map_preimage _
  have hα_compat : φY ≫ αY = φX ≫ αX := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_comp, hαY, hαX, hφY, hφX,
      ← Category.assoc, ← Category.assoc, hlY_ξ, hlX_ξ, Category.assoc, Category.assoc]
    exact congrArg (pt_ξ ≫ ·) (pullback.condition (f := Y.hom) (g := X.hom))
  let _ : Algebra R κ_ξ := (φY ≫ αY).hom.toAlgebra
  let αY_alg : A_Y →ₐ[R] κ_ξ := { αY.hom with commutes' := fun _ ↦ rfl }
  have hαX_comm : ∀ r : R, αX.hom (φX.hom r) = (φY ≫ αY).hom r :=
    fun r ↦ congrArg (fun g : CommRingCat.of R ⟶ κ_ξ ↦ g r) hα_compat.symm
  let αX_alg : A_X →ₐ[R] κ_ξ := { αX.hom with commutes' := hαX_comm }
  let α : A_Y ⊗[R] A_X →ₐ[R] κ_ξ :=
    Algebra.TensorProduct.lift αY_alg αX_alg (fun _ _ ↦ mul_comm _ _)
  let α_hom : CommRingCat.of (A_Y ⊗[R] A_X) ⟶ κ_ξ := CommRingCat.ofHom α.toRingHom
  let α_spec : Spec κ_ξ ⟶ Spec (.of (A_Y ⊗[R] A_X)) := Spec.map α_hom
  have hα_fac : α_spec ≫ j_YX = pt_ξ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc _ _ fY_aff]
      have hring : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ α_hom = αY :=
        CommRingCat.hom_ext (RingHom.ext fun a ↦
          (Algebra.TensorProduct.lift_tmul αY_alg αX_alg (fun _ _ ↦ mul_comm _ _) a 1).trans
            (by rw [map_one, mul_one]; rfl))
      have hcomp : α_spec ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
          Spec.map αY := by dsimp only [α_spec]; rw [← Spec.map_comp, hring]
      rw [hcomp, hαY, hlY_ξ]; rfl
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc _ _ fX_aff]
      have hring : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ α_hom = αX :=
        CommRingCat.hom_ext (RingHom.ext fun b ↦
          (Algebra.TensorProduct.lift_tmul αY_alg αX_alg (fun _ _ ↦ mul_comm _ _) 1 b).trans
            (by rw [map_one, one_mul]; rfl))
      have hcomp : α_spec ≫ Spec.map (CommRingCat.ofHom
          Algebra.TensorProduct.includeRight.toRingHom) = Spec.map αX := by
        dsimp only [α_spec]; rw [← Spec.map_comp, hring]
      rw [hcomp, hαX, hlX_ξ]; rfl
  let ξ_spec : Spec (.of (A_Y ⊗[R] A_X)) := α_spec default
  have hξ_spec : j_YX ξ_spec = ξ := by
    dsimp only [ξ_spec]; rw [← Scheme.Hom.comp_apply, hα_fac, Scheme.fromSpecResidueField_apply]
  obtain ⟨_, ⟨h, rfl⟩, hξ_h, hhU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show ξ_spec ∈ (j_YX ⁻¹ᵁ U : Set _) from by change j_YX ξ_spec ∈ U; rw [hξ_spec]; exact hξU)
      (j_YX ⁻¹ᵁ U).isOpen
  have hα_ne : α.toRingHom h ≠ 0 := (mem_basicOpen_Spec_of_field α.toRingHom h).mp hξ_h
  let k := ResidueField R; let κ_η := Y.left.residueField η
  let pt_η : Spec κ_η ⟶ Y.left := Y.left.fromSpecResidueField η
  have hpt_η_Y : Set.range pt_η ⊆ Set.range fY_aff := by
    rintro _ ⟨a, rfl⟩; rw [Scheme.fromSpecResidueField_apply]; exact hη_range
  let lY_η := IsOpenImmersion.lift fY_aff pt_η hpt_η_Y
  have hlY_η : lY_η ≫ fY_aff = pt_η := IsOpenImmersion.lift_fac ..
  let rY_hom : A_Y ⟶ κ_η := Spec.preimage lY_η
  let rR_hom : CommRingCat.of R ⟶ κ_η := Spec.preimage (pt_η ≫ Y.hom)
  have hrY_hom : Spec.map rY_hom = lY_η := Spec.map_preimage _
  have hrR_hom : Spec.map rR_hom = pt_η ≫ Y.hom := Spec.map_preimage _
  have hr_compat : φY ≫ rY_hom = rR_hom := by
    apply Spec.map_inj.mp; rw [Spec.map_comp, hrY_hom, hrR_hom, hφY, ← Category.assoc, hlY_η]
  have hker_rR : maximalIdeal R ≤ RingHom.ker rR_hom.hom := by
    intro r hr
    have hcp : Spec.map rR_hom (closedPoint κ_η) = closedPoint R := by
      rw [show (closedPoint κ_η) = (default : Spec κ_η) from Subsingleton.elim _ _, hrR_hom,
        Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]; exact hη.1
    have hid : Ideal.comap rR_hom.hom (⊥ : Ideal κ_η) = maximalIdeal R := by
      rw [← maximalIdeal_eq_bot (R := κ_η)]; exact congrArg PrimeSpectrum.asIdeal hcp
    rw [← RingHom.ker_eq_comap_bot] at hid; exact hid.symm.le hr
  let r_k : k →+* κ_η := Ideal.Quotient.lift (maximalIdeal R) rR_hom.hom hker_rR
  have hr_k_comp : r_k.comp (algebraMap R k) = rR_hom.hom := by ext r; rfl
  let _ : Algebra k κ_η := r_k.toAlgebra
  let _ : Algebra R κ_η := rR_hom.hom.toAlgebra
  have : IsScalarTower R k κ_η := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change rR_hom.hom r = r_k (algebraMap R k r); rw [← RingHom.comp_apply, hr_k_comp]
  let f_fst_κ : κ_η ⟶ κ_ξ :=
    (Y.left.residueFieldCongr hfst).inv ≫ (fst Y X).left.residueFieldMap ξ
  have hf_fst_Spec : Spec.map f_fst_κ ≫ pt_η = pt_ξ ≫ (fst Y X).left := by
    dsimp only [f_fst_κ, pt_η, pt_ξ]; rw [Spec.map_comp, Category.assoc]
    change Spec.map ((fst Y X).left.residueFieldMap ξ) ≫
      Spec.map (Y.left.residueFieldCongr hfst.symm).hom ≫ Y.left.fromSpecResidueField η = _
    rw [Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hr_ξ_compat : rR_hom ≫ f_fst_κ = φY ≫ αY := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp rR_hom f_fst_κ, Spec.map_comp φY αY, hrR_hom, hαY, hφY,
      ← Category.assoc, hf_fst_Spec, ← hlY_ξ, Category.assoc]
  let _ : Algebra k κ_ξ := (f_fst_κ.hom.comp r_k).toAlgebra
  have : IsScalarTower R k κ_ξ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    have h1 : (φY ≫ αY).hom r = f_fst_κ.hom (rR_hom.hom r) :=
      congrArg (fun g : CommRingCat.of R ⟶ κ_ξ ↦ g r) hr_ξ_compat.symm
    change (φY ≫ αY).hom r = f_fst_κ.hom (r_k (algebraMap R k r)); rw [h1, ← hr_k_comp]; rfl
  let A_Xs := k ⊗[R] A_X
  have hrY_comm : ∀ r : R, rY_hom.hom (φY.hom r) = rR_hom.hom r := fun r ↦ by
    change (φY ≫ rY_hom).hom r = rR_hom.hom r; rw [hr_compat]
  let rY_alg : A_Y →ₐ[R] κ_η := { rY_hom.hom with commutes' := hrY_comm }
  let Ψ_left : A_Y →ₐ[R] κ_η ⊗[k] A_Xs :=
    (Algebra.TensorProduct.includeLeft : κ_η →ₐ[k] κ_η ⊗[k] A_Xs).restrictScalars R |>.comp rY_alg
  let Ψ_right : A_X →ₐ[R] κ_η ⊗[k] A_Xs :=
    ((Algebra.TensorProduct.includeRight : A_Xs →ₐ[k] κ_η ⊗[k] A_Xs).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : A_X →ₐ[R] A_Xs)
  let Ψ : A_Y ⊗[R] A_X →ₐ[R] κ_η ⊗[k] A_Xs :=
    Algebra.TensorProduct.lift Ψ_left Ψ_right (fun _ _ ↦ mul_comm _ _)
  let Φ_left : κ_η →ₐ[k] κ_ξ := { f_fst_κ.hom with commutes' := fun _ ↦ rfl }
  let Φ_right : A_Xs →ₐ[k] κ_ξ :=
    Algebra.TensorProduct.lift (Algebra.ofId k κ_ξ) αX_alg (fun _ _ ↦ mul_comm _ _)
  let Φ : κ_η ⊗[k] A_Xs →ₐ[k] κ_ξ :=
    Algebra.TensorProduct.lift Φ_left Φ_right (fun _ _ ↦ mul_comm _ _)
  have hΦΨ : ∀ x, Φ (Ψ x) = α x := by
    intro x
    have hY_hom : rY_hom ≫ f_fst_κ = αY := by
      apply Spec.map_inj.mp
      rw [← cancel_mono fY_aff, Spec.map_comp, Category.assoc, hrY_hom, hαY, hlY_η, hlY_ξ,
        hf_fst_Spec]
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hY : f_fst_κ (rY_hom a) = αY a := congrArg (fun g : A_Y ⟶ κ_ξ ↦ g a) hY_hom
      change Φ (Ψ_left a * Ψ_right b) = αY.hom a * αX.hom b; rw [map_mul]
      have hL : Φ (Ψ_left a) = αY.hom a := by
        dsimp only [Φ, Ψ_left, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeLeft_apply]
        exact (Algebra.TensorProduct.lift_tmul Φ_left Φ_right (fun _ _ ↦ mul_comm _ _)
          (rY_alg a) 1).trans (by rw [map_one, mul_one]; exact hY)
      have hR : Φ (Ψ_right b) = αX.hom b := by
        dsimp only [Φ, Ψ_right, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply]
        refine (Algebra.TensorProduct.lift_tmul Φ_left Φ_right (fun _ _ ↦ mul_comm _ _)
          1 (1 ⊗ₜ[R] b)).trans ?_
        rw [map_one, one_mul]
        exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId k κ_ξ) αX_alg
          (fun _ _ ↦ mul_comm _ _) 1 b).trans (by rw [map_one, one_mul]; rfl)
      rw [hL, hR]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hΨ_ne : Ψ h ≠ 0 := fun h0 ↦ hα_ne (by change α h = 0; rw [← hΦΨ h, h0, map_zero])
  let B := Module.Basis.ofVectorSpace k κ_η
  let x' : A_Xs ⊗[k] κ_η := (Algebra.TensorProduct.comm k κ_η A_Xs) (Ψ h)
  have hx'_ne : x' ≠ 0 :=
    fun h0 ↦ hΨ_ne ((Algebra.TensorProduct.comm k κ_η A_Xs).injective (by simpa [x'] using h0))
  let B_Xs := B.baseChange A_Xs
  have hrepr_ne : B_Xs.repr x' ≠ 0 := fun h0 ↦ hx'_ne (B_Xs.repr.injective (by simpa using h0))
  obtain ⟨i₀, hi₀_ne⟩ := Finsupp.ne_iff.mp hrepr_ne
  let c : A_Xs := B_Xs.repr x' i₀
  let e_Xs : pullback (Spec.algebraMap R k) (Spec.map φX) ≅ Spec (.of A_Xs) := pullbackSpecIso R k A_X
  let j_Xs : Spec (.of A_Xs) ⟶ (TauCeti.specialFiber R X.hom).left :=
    e_Xs.inv ≫ (pullbackSymmetry (Spec.algebraMap R k) (Spec.map φX)).hom ≫
      pullback.map (Spec.map φX) (Spec.algebraMap R k) X.hom (Spec.algebraMap R k)
        fX_aff (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hφX]) (by rw [Category.comp_id, Category.id_comp])
  have : IsOpenImmersion j_Xs := inferInstance; have : Smooth (Spec.map φX) := by rw [hφX]; infer_instance
  have : Smooth (pullback.fst (Spec.algebraMap R k) (Spec.map φX)) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Spec.algebraMap R k) (Spec.map φX)).flip inferInstance
  have : IsReduced (Spec (.of A_Xs)) :=
    Scheme.Hom.isReduced_of_smooth (e_Xs.inv ≫ pullback.fst (Spec.algebraMap R k) (Spec.map φX))
  have : _root_.IsReduced A_Xs := by
    have : _root_.IsReduced Γ(Spec (.of A_Xs), ⊤) := inferInstance
    let eΓ := (Scheme.ΓSpecIso (.of A_Xs)).commRingCatIsoToRingEquiv
    exact (_root_.isReduced_iff A_Xs).mpr fun a ⟨n, hn⟩ ↦ eΓ.symm.injective (by
      rw [map_zero]; exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩)
  have hc_not_nil : c ∉ nilradical A_Xs := by rw [nilradical_eq_zero]; exact hi₀_ne
  rw [nilradical_eq_sInf] at hc_not_nil
  have hex_J : ∃ J : Ideal A_Xs, J.IsPrime ∧ c ∉ J := by
    by_contra h_all; push Not at h_all; exact hc_not_nil (Ideal.mem_sInf.mpr h_all)
  obtain ⟨J, hJ_prime, hcJ⟩ := hex_J
  let p₀ : PrimeSpectrum A_Xs := ⟨J, hJ_prime⟩
  have hp₀ : p₀ ∈ PrimeSpectrum.basicOpen c := hcJ
  let W_c : Set (TauCeti.specialFiber R X.hom).left :=
    j_Xs '' (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum A_Xs))
  obtain ⟨x_s, hx_s_W, s, hs, hxs_eq⟩ := (dense_specialFiber_sections_of_smooth X.hom).inter_open_nonempty
    W_c (j_Xs.isOpenEmbedding.isOpenMap _ PrimeSpectrum.isOpen_basicOpen) ⟨j_Xs p₀, p₀, hp₀, rfl⟩
  obtain ⟨p₁, hp₁, hp₁_eq⟩ := hx_s_W
  let g₁ : 𝟙_ (Over (Spec (.of R))) ⟶ X := Over.homMk s hs
  let s_s : Spec (.of k) ⟶ (TauCeti.specialFiber R X.hom).left :=
    pullback.lift (Spec.algebraMap R k ≫ s) (𝟙 (Spec (.of k)))
      ((Category.assoc _ _ _).trans <| (congrArg (Spec.algebraMap R k ≫ ·) hs).trans <|
        (Category.comp_id _).trans (Category.id_comp _).symm)
  have hs_s_sf : s_s ≫ TauCeti.specialFiberι R X.hom = Spec.algebraMap R k ≫ s :=
    pullback.lift_fst _ _ _
  have hs_s_apply : s_s default = x_s := by
    apply (TauCeti.isClosedImmersion_specialFiberι R X.hom).isClosedEmbedding.injective
    have h2 := congrArg (fun g : Spec (.of k) ⟶ X.left ↦ g default) hs_s_sf
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
    have hcp : Spec.algebraMap R k default = closedPoint R := by
      rw [show (default : Spec (.of k)) = closedPoint k from Subsingleton.elim _ _]
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap R k) (closedPoint k).asIdeal = (closedPoint R).asIdeal
      rw [show (closedPoint k).asIdeal = maximalIdeal k from rfl,
        show (closedPoint R).asIdeal = maximalIdeal R from rfl, maximalIdeal_eq_bot,
        ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]
    rw [hcp] at h2; exact h2.trans hxs_eq.symm
  have hss_range : Set.range s_s ⊆ Set.range j_Xs := by
    rintro _ ⟨a, rfl⟩; rw [show a = default from Subsingleton.elim _ _, hs_s_apply]; exact ⟨p₁, hp₁_eq⟩
  let p₁_hom : Spec (.of k) ⟶ Spec (.of A_Xs) := IsOpenImmersion.lift j_Xs s_s hss_range
  have hp₁_fac : p₁_hom ≫ j_Xs = s_s := IsOpenImmersion.lift_fac ..
  let ev_p₁ : CommRingCat.of A_Xs ⟶ CommRingCat.of k := Spec.preimage p₁_hom
  have hev_p₁ : Spec.map ev_p₁ = p₁_hom := Spec.map_preimage _
  have hev_k : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ ev_p₁ = 𝟙 _ := by
    apply Spec.map_inj.mp; rw [Spec.map_comp, hev_p₁, Spec.map_id]
    have hfst_Xs : j_Xs ≫ (TauCeti.specialFiber R X.hom).hom =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
      dsimp only [j_Xs, e_Xs]; rw [Category.assoc, Category.assoc]
      have h1 : pullback.map (Spec.map φX) (Spec.algebraMap R k) X.hom (Spec.algebraMap R k)
          fX_aff (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hφX]) (by rw [Category.comp_id, Category.id_comp]) ≫
          (TauCeti.specialFiber R X.hom).hom =
          pullback.snd (Spec.map φX) (Spec.algebraMap R k) ≫ 𝟙 (Spec (.of k)) := pullback.lift_snd _ _ _
      rw [h1, Category.comp_id, pullbackSymmetry_hom_comp_snd]; exact pullbackSpecIso_inv_fst R k A_X
    rw [← hfst_Xs, ← Category.assoc, hp₁_fac]; exact pullback.lift_snd _ _ _
  have hev_alg_comm : ∀ a : k, ev_p₁.hom (algebraMap k A_Xs a) = a := fun a ↦
    congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k ↦ g a) hev_k
  let ev_alg : A_Xs →ₐ[k] k := { ev_p₁.hom with commutes' := hev_alg_comm }
  have hev_c_ne : ev_alg c ≠ 0 := by
    change ev_alg.toRingHom c ≠ 0; rw [← mem_basicOpen_Spec_of_field ev_alg.toRingHom c]
    have hp₁_pt : Spec.map ev_p₁ default = p₁ := by
      rw [hev_p₁]; apply j_Xs.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hp₁_fac, hs_s_apply, hp₁_eq]
    change Spec.map ev_p₁ default ∈ PrimeSpectrum.basicOpen c; rw [hp₁_pt]; exact hp₁
  let evX_alg : A_X →ₐ[R] κ_η :=
    ((Algebra.ofId k κ_η).restrictScalars R).comp
      ((ev_alg.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  let σ : A_Y ⊗[R] A_X →ₐ[R] κ_η :=
    Algebra.TensorProduct.lift rY_alg evX_alg (fun _ _ ↦ mul_comm _ _)
  let ev_lin : κ_η ⊗[k] A_Xs →ₗ[k] κ_η :=
    (TensorProduct.rid k κ_η).toLinearMap.comp (LinearMap.lTensor κ_η ev_alg.toLinearMap)
  have hev_lin_Ψ : ∀ x, ev_lin (Ψ x) = σ x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change (TensorProduct.rid k κ_η) ((LinearMap.lTensor κ_η ev_alg.toLinearMap)
        (rY_alg a ⊗ₜ[k] (1 : A_Xs) * (1 : κ_η) ⊗ₜ[k] Algebra.TensorProduct.includeRight b)) =
        rY_alg a * algebraMap k κ_η (ev_alg (Algebra.TensorProduct.includeRight b))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hσ_ne : σ h ≠ 0 := by
    rw [← hev_lin_Ψ h]
    have hsum : x' = ∑ i ∈ (B_Xs.repr x').support, B_Xs.repr x' i ⊗ₜ[k] B i := by
      have hr := (B_Xs.linearCombination_repr x').symm
      rw [Finsupp.linearCombination_apply] at hr
      refine hr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only; rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hΨ_eq : Ψ h = ∑ i ∈ (B_Xs.repr x').support, B i ⊗ₜ[k] B_Xs.repr x' i := by
      have hcomm := congrArg (Algebra.TensorProduct.comm k κ_η A_Xs).symm hsum
      simpa [x'] using hcomm
    rw [hΨ_eq, map_sum]
    have hlin : ∑ i ∈ (B_Xs.repr x').support, ev_lin (B i ⊗ₜ[k] B_Xs.repr x' i) =
        ∑ i ∈ (B_Xs.repr x').support, ev_alg (B_Xs.repr x' i) • B i :=
      Finset.sum_congr rfl fun i _ ↦ by
        change (TensorProduct.rid k κ_η) (B i ⊗ₜ[k] ev_alg (B_Xs.repr x' i)) = _
        exact TensorProduct.rid_tmul ..
    rw [hlin]; intro hzero
    have h0 := congrArg (B.coord i₀) hzero
    rw [map_sum, map_zero] at h0
    classical
    have hterm : ∀ i, (B.coord i₀) (ev_alg (B_Xs.repr x' i) • B i) =
        if i = i₀ then ev_alg (B_Xs.repr x' i) else 0 := fun i ↦ by
      rw [map_smul, B.coord_apply, B.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
    simp_rw [hterm] at h0
    rw [Finset.sum_ite_eq' (B_Xs.repr x').support i₀ (fun i ↦ ev_alg (B_Xs.repr x' i))] at h0
    split_ifs at h0 with hsupp
    · exact hev_c_ne h0
    · exact hsupp (Finsupp.mem_support_iff.mpr hi₀_ne)
  let σ_hom : CommRingCat.of (A_Y ⊗[R] A_X) ⟶ κ_η := CommRingCat.ofHom σ.toRingHom
  let r_k_hom : CommRingCat.of k ⟶ κ_η := CommRingCat.ofHom r_k
  let σ_spec : Spec κ_η ⟶ Spec (.of (A_Y ⊗[R] A_X)) := Spec.map σ_hom
  have hσ_U : j_YX (σ_spec default) ∈ U := hhU ((mem_basicOpen_Spec_of_field σ.toRingHom h).mpr hσ_ne)
  have hσ_fac : σ_spec ≫ j_YX = pt_η ≫ pullback.lift (𝟙 Y.left) (Y.hom ≫ g₁.left)
      (by rw [Category.id_comp, Category.assoc,
        show g₁.left ≫ X.hom = 𝟙 (Spec (.of R)) from by simp,
        Category.comp_id]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id, ← Category.assoc]
      have hring : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ σ_hom = rY_hom :=
        CommRingCat.hom_ext (RingHom.ext fun a ↦
          (Algebra.TensorProduct.lift_tmul rY_alg evX_alg (fun _ _ ↦ mul_comm _ _) a 1).trans
            (by rw [map_one, mul_one]; rfl))
      have hcomp : σ_spec ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = Spec.map rY_hom := by
        dsimp only [σ_spec]; rw [← Spec.map_comp, hring]
      rw [hcomp, hrY_hom, hlY_η]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      have hring : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ σ_hom =
          CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ ev_p₁ ≫ r_k_hom :=
        CommRingCat.hom_ext (RingHom.ext fun b ↦
          (Algebra.TensorProduct.lift_tmul rY_alg evX_alg (fun _ _ ↦ mul_comm _ _) 1 b).trans
            (by rw [map_one, one_mul]; rfl))
      have hcomp : σ_spec ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
          Spec.map r_k_hom ≫ Spec.map ev_p₁ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
        dsimp only [σ_spec]; rw [← Spec.map_comp, hring, Spec.map_comp, Spec.map_comp, Category.assoc]
      rw [hcomp, Category.assoc, Category.assoc, hev_p₁]
      have hrk_Spec : Spec.map r_k_hom ≫ Spec.algebraMap R k = pt_η ≫ Y.hom := by
        have hcomp2 : CommRingCat.ofHom (algebraMap R k) ≫ r_k_hom = rR_hom :=
          CommRingCat.hom_ext (RingHom.ext fun r ↦ congrArg (fun f : R →+* κ_η ↦ f r) hr_k_comp)
        rw [← Spec.map_comp, hcomp2, hrR_hom]
      have hsnd_Xs : Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫ fX_aff =
          j_Xs ≫ TauCeti.specialFiberι R X.hom := by
        dsimp only [j_Xs, e_Xs]
        rw [Category.assoc, Category.assoc, pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc]
        exact (congrArg (· ≫ fX_aff) (pullbackSpecIso_inv_snd R k A_X)).symm
      rw [hsnd_Xs, ← Category.assoc p₁_hom, hp₁_fac, hs_s_sf, ← Category.assoc, hrk_Spec,
        Category.assoc]; rfl
  have hpt_eq := congrArg (fun g : Spec κ_η ⟶ P.left ↦ g default) hσ_fac
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hpt_eq
  exact ⟨g₁, hpt_eq ▸ hσ_U⟩
end SliceOpen
end Lib.AlgebraicGeometry.Neron.Existence
