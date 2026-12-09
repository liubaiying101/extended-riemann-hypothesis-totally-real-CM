module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleCocycle
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Multiplicative Norm along Finite Locally Free Morphisms and Invertible Sheaves

Constructs `finiteFlatNorm f hd U : Γ(Y, f ⁻¹ᵁ U) →* Γ(S, U)` for a finite flat morphism
`f : Y ⟶ S` of constant rank `d`, proves naturality, `r ^ d` on base sections, unit preservation,
base-change compatibility (including split fibers), and norms of `New.LineBundle` cocycles/sections.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine
section NormBaseChange

/-- Base-change compatibility of `Algebra.norm` for a finite free `R`-algebra `B` along an `R`-algebra `A`. -/
theorem algebraNorm_baseChange_alg {R B A : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] [CommRing A] [Algebra R A] (b : B) :
    Algebra.norm A ((1 : A) ⊗ₜ[R] b) = algebraMap R A (Algebra.norm R b) := by
  have hbc : Algebra.lmul A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b) = (Algebra.lmul R B b).baseChange A := by ext x; simp [LinearMap.baseChange_tmul]
  rw [Algebra.norm_apply, hbc, LinearMap.det_baseChange]; rfl

/-- Base-change compatibility of `Algebra.norm` along any ring homomorphism `ψ : R →+* A`. -/
theorem algebraNorm_baseChange {R B A : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] [CommRing A] (ψ : R →+* A) (b : B) :
    letI : Algebra R A := ψ.toAlgebra; Algebra.norm A ((1 : A) ⊗ₜ[R] b) = ψ (Algebra.norm R b) :=
  let : Algebra R A := ψ.toAlgebra; algebraNorm_baseChange_alg (A := A) b

/-- Localization compatibility of `Algebra.norm` on basic opens `D(a)` (`a : R`). -/
theorem algebraNorm_eq_of_isLocalizedModule {R R' B B' : Type*} [CommRing R] [CommRing R']
    [CommRing B] [CommRing B'] [Algebra R R'] [Algebra R B] [Algebra B B'] [Algebra R' B']
    [Algebra R B'] [IsScalarTower R R' B'] [IsScalarTower R B B'] [Module.Free R B] [Module.Finite R B]
    (a : R) [IsLocalization.Away a R'] [IsLocalizedModule (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap] (b : B) :
    Algebra.norm R' (algebraMap B B' b) = algebraMap R R' (Algebra.norm R b) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) B' := by rw [← isLocalizedModule_iff_isLocalization]; infer_instance
  have : Algebra.IsPushout R B R' B' := Algebra.isPushout_of_isLocalization (Submonoid.powers a) R' B B'
  have : Algebra.IsPushout R R' B B' := Algebra.IsPushout.symm inferInstance
  let e : (R' ⊗[R] B) ≃ₐ[R'] B' := Algebra.IsPushout.equiv R R' B B'
  rw [← show e ((1 : R') ⊗ₜ[R] b) = algebraMap B B' b by simp [e, Algebra.IsPushout.equiv_tmul], Algebra.norm_eq_of_algEquiv e, algebraNorm_baseChange_alg]

/-- An element of a finite free `R`-algebra `B` is a unit iff its norm in `R` is a unit. -/
theorem algebraNorm_isUnit_iff {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Module.Free R B] [Module.Finite R B] {b : B} :
    IsUnit (Algebra.norm R b) ↔ IsUnit b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (Algebra.norm R)⟩
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (Algebra.lmul R B b)).mpr h
  refine isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (B →ₗ[R] B)ˣ).val 1, ?_⟩
  have h1 : (u.val ∘ₗ u⁻¹.val) 1 = 1 := LinearMap.congr_fun u.mul_inv 1; rw [LinearMap.comp_apply, hu] at h1; exact h1

/-- Scaling an element of a free `R`-algebra `B` by `r : R` scales its norm by `r ^ finrank R B`. -/
theorem algebraNorm_smul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Module.Free R B] (r : R) (b : B) :
    Algebra.norm R (r • b) = r ^ Module.finrank R B * Algebra.norm R b := by
  rw [Algebra.norm_apply, show Algebra.lmul R B (r • b) = r • Algebra.lmul R B b by ext x; simp, LinearMap.det_smul, Algebra.norm_apply]

/-- The norm of a vector in a finite product algebra `ι → R` is the product of its entries. -/
theorem algebraNorm_pi {R ι : Type*} [CommRing R] [Fintype ι] (v : ι → R) : Algebra.norm R v = ∏ i : ι, v i := by
  classical
  rw [Algebra.norm_eq_matrix_det (Pi.basisFun R ι), show Algebra.leftMulMatrix (Pi.basisFun R ι) v =
    Matrix.diagonal v by ext i j; simp [Algebra.leftMulMatrix_apply, Pi.single_apply, Matrix.diagonal_apply], Matrix.det_diagonal]

/-- Over a split algebra `e : B ≃ₐ[R] (ι → R)`, `Algebra.norm R b = ∏ i, e b i`. -/
theorem algebraNorm_eq_prod_of_algEquiv_pi {R B ι : Type*} [CommRing R] [CommRing B] [Algebra R B] [Fintype ι] (e : B ≃ₐ[R] (ι → R)) (b : B) :
    Algebra.norm R b = ∏ i : ι, e b i := by rw [← Algebra.norm_eq_of_algEquiv e, algebraNorm_pi]

end NormBaseChange

section SchemeNorm

private lemma free_of_semilinear_equiv {R₁ R₂ M₁ M₂ : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] [Module.Free R₁ M₁]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (hsmul : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) : Module.Free R₂ M₂ := by
  let b := Module.Free.chooseBasis R₁ M₁
  have hsymm (r : R₂) (m : M₂) : eM.symm (r • m) = eR.symm r • eM.symm m :=
    eM.injective (by rw [eM.apply_symm_apply, hsmul, eR.apply_symm_apply, eM.apply_symm_apply])
  exact Module.Free.of_basis <| Module.Basis.ofRepr
    { toFun x := (b.repr (eM.symm x)).mapRange eR (map_zero eR)
      invFun v := eM (b.repr.symm (v.mapRange eR.symm (map_zero eR.symm)))
      left_inv x := by dsimp only; rw [show ((b.repr (eM.symm x)).mapRange eR (map_zero eR)).mapRange eR.symm (map_zero eR.symm) = b.repr (eM.symm x) by ext i; simp, LinearEquiv.symm_apply_apply, eM.apply_symm_apply]
      right_inv v := by dsimp only; rw [eM.symm_apply_apply, LinearEquiv.apply_symm_apply]; ext i; simp
      map_add' x y := by ext i; simp
      map_smul' r x := by ext i; simp [hsymm] }

private lemma exists_free_affineOpen {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {d : ℕ} (hd : ∀ s : S, f.finrank s = d) {U₀ : S.Opens} {x : S} (hx : x ∈ U₀) :
    ∃ (W : S.Opens) (_ : IsAffineOpen W), x ∈ W ∧ W ≤ U₀ ∧ letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := by
  obtain ⟨U, hU, _, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hx
  let R := Γ(S, U); let B := Γ(Y, f ⁻¹ᵁ U); let : Algebra R B := (f.app U).hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app U hU)
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp (by rw [RingHom.algebraMap_toAlgebra, f.app_eq_appLE]; exact f.flat_appLE hU (hU.preimage f) le_rfl)
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  let p' : PrimeSpectrum R := p
  have hrank (q : PrimeSpectrum R) : Module.rankAtStalk (R := R) B q = d := by
    rw [← Scheme.Hom.finrank_SpecMap_algebraMap R B q, show CommRingCat.ofHom (algebraMap R B) = f.appLE U (f ⁻¹ᵁ U) le_rfl by rw [← f.app_eq_appLE]; rfl, ← f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU q, hd]
  obtain ⟨a, _, _⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant B p'.asIdeal (fun m _ ↦ (hrank ⟨m, inferInstance⟩).trans (hrank p').symm)
  let W := S.basicOpen a; let R' := Γ(S, W); let B' := Γ(Y, f ⁻¹ᵁ W)
  have hpW : hU.fromSpec p ∈ W := by change p ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a; rwa [hU.fromSpec_preimage_basicOpen]
  let : Algebra R R' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom.toAlgebra; let : Algebra B B' := (Y.presheaf.map (homOfLE (f.preimage_mono (S.basicOpen_le a))).op).hom.toAlgebra
  let : Algebra R' B' := (f.app W).hom.toAlgebra; let : Algebra R B' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op ≫ f.app W).hom.toAlgebra
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r ↦ ConcreteCategory.congr_hom (f.naturality (homOfLE (S.basicOpen_le a)).op) r
  have : IsLocalization.Away a R' := hU.isLocalization_basicOpen a
  have : IsLocalization.Away (f.app U a) B' := (hU.preimage f).isLocalization_of_eq_basicOpen (f.app U a) (homOfLE (f.preimage_mono (S.basicOpen_le a))) (f.preimage_basicOpen a)
  have : IsLocalizedModule (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization, show Algebra.algebraMapSubmonoid B (Submonoid.powers a) = Submonoid.powers (f.app U a) from Submonoid.map_powers _ a]; infer_instance
  let eR : Localization.Away a ≃ₐ[R] R' := IsLocalization.algEquiv (Submonoid.powers a) _ R'
  let eM : LocalizedModule.Away a B ≃ₗ[R] B' := IsLocalizedModule.iso (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap
  refine ⟨W, hU.basicOpen a, hpW, (S.basicOpen_le a).trans hUU₀, free_of_semilinear_equiv eR.toRingEquiv eM.toAddEquiv fun r m ↦ ?_⟩
  induction r using Localization.induction_on with | H xs =>
  rcases xs with ⟨x, s⟩
  change eM (Localization.mk x s • m) = eR (Localization.mk x s) • eM m
  rw [← IsLocalizedModule.smul_inj (IsScalarTower.toAlgHom R B B').toLinearMap s, Submonoid.smul_def, Submonoid.smul_def, ← map_smul,
    show (s : R) • (Localization.mk x s • m) = x • m by rw [← algebraMap_smul (Localization.Away a), smul_smul, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, algebraMap_smul],
    map_smul, show (s : R) • (eR (Localization.mk x s) • eM m) = x • eM m by rw [← algebraMap_smul R', smul_smul, ← eR.commutes (s : R), ← map_mul, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, eR.commutes, algebraMap_smul]]

private lemma pullback_norm_eq {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f] {W : S.Opens} (hW : IsAffineOpen W)
    (hfree : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W))
    (φ : Γ(Y, f ⁻¹ᵁ W)) {A : CommRingCat.{0}} (t : Spec A ⟶ S) (htW : New.LandsIn t W) :
    letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
    ∃ (_ : Module.Free A Γ(pullback f t, ⊤)) (_ : Module.Finite A Γ(pullback f t, ⊤)),
      Algebra.norm A ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = New.PointFn.evalSection t htW (Algebra.norm Γ(S, W) φ) := by
  let R := Γ(S, W); let B := Γ(Y, f ⁻¹ᵁ W); let : Algebra R B := (f.app W).hom.toAlgebra; let : Algebra R A := (New.PointFn.evalSection t htW).hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app W hW)
  let : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
  have hV : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hpb1 : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R B))) hV.fromSpec hW.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (by rw [show CommRingCat.ofHom (algebraMap R B) = f.appLE W (f ⁻¹ᵁ W) le_rfl by rw [← f.app_eq_appLE]; rfl]; exact (hW.SpecMap_appLE_fromSpec f hV le_rfl).symm) (by rw [hW.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hpb : IsPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ hV.fromSpec) (pullback.fst _ _) f t := by
    have hpaste := (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom (algebraMap R B)))).flip.paste_horiz hpb1.flip
    rwa [show Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ hW.fromSpec = t from New.PointFn.map_evalSection_fromSpec hW htW] at hpaste
  let e_sch : Spec (.of (A ⊗[R] B)) ≅ pullback f t := (pullbackSpecIso R A B).symm ≪≫ hpb.isoPullback
  have he_snd : e_sch.hom ≫ pullback.snd f t = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) := by simp [e_sch]
  have he_fst : e_sch.hom ≫ pullback.fst f t = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) ≫ hV.fromSpec := by simp [e_sch, pullbackSpecIso_inv_snd_assoc]
  let e_alg : Γ(pullback f t, ⊤) ≃ₐ[A] (A ⊗[R] B) :=
    AlgEquiv.ofRingEquiv (f := (Scheme.Γ.mapIso e_sch.op ≪≫ Scheme.ΓSpecIso (.of (A ⊗[R] B))).commRingCatIsoToRingEquiv) fun a ↦ by
      change ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop ≫ e_sch.hom.appTop ≫ (Scheme.ΓSpecIso (.of (A ⊗[R] B))).hom) a = _
      rw [← Scheme.Hom.comp_appTop_assoc, he_snd, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
  have he_φ : e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = (1 : A) ⊗ₜ[R] φ := by
    rw [show e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = New.PointFn.ofSection ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) (.of (A ⊗[R] B)) e_sch.hom by rw [New.PointFn.ofSection_eq New.landsIn_top]; rfl,
      New.PointFn.ofSection_appLE (pullback.fst f t) hle φ New.landsIn_top, he_fst, New.PointFn.ofSection_map_fromSpec hV φ]; rfl
  have : Module.Free A Γ(pullback f t, ⊤) := Module.Free.of_equiv e_alg.symm.toLinearEquiv; have : Module.Finite A Γ(pullback f t, ⊤) := Module.Finite.equiv e_alg.symm.toLinearEquiv
  exact ⟨‹_›, ‹_›, by rw [← Algebra.norm_eq_of_algEquiv e_alg, he_φ, algebraNorm_baseChange_alg]; rfl⟩

private lemma presheaf_map_fromSpec_eq_evalSection {S : Scheme.{0}} {V W : S.Opens} (hV : IsAffineOpen V)
    (hVW : V ≤ W) (htW : New.LandsIn hV.fromSpec W) (r : Γ(S, W)) : S.presheaf.map (homOfLE hVW).op r = New.PointFn.evalSection hV.fromSpec htW r := by
  have htV : New.LandsIn hV.fromSpec V := by simpa only [Spec.map_id, Category.id_comp] using New.landsIn_fromSpec hV (𝟙 _)
  rw [← New.PointFn.ofSection_eq htW, ← New.PointFn.ofSection_map r (homOfLE hVW).op htV]
  change _ = New.PointFn.ofSection (S.presheaf.map (homOfLE hVW).op r) _ hV.fromSpec; rw [← Category.id_comp hV.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec hV]; rfl

private lemma appLE_preimage_top_comp {W X Y Z : Scheme.{0}} (g₀ : Y ⟶ W) (p : X ⟶ Y) (q : Y ⟶ Z) {U : Z.Opens}
    (h1 : ⊤ ≤ q ⁻¹ᵁ U) (h2 : ⊤ ≤ p ⁻¹ᵁ (g₀ ⁻¹ᵁ ⊤)) (b : Γ(Z, U)) :
    (p.appLE (g₀ ⁻¹ᵁ ⊤) ⊤ h2) ((q.appLE U ⊤ h1) b) = (p ≫ q).appLE U ⊤ (h2.trans (p.preimage_mono h1)) b := by
  have h1' : g₀ ⁻¹ᵁ ⊤ ≤ q ⁻¹ᵁ U := h1; change (q.appLE U (g₀ ⁻¹ᵁ ⊤) h1' ≫ p.appLE (g₀ ⁻¹ᵁ ⊤) ⊤ h2) b = _; rw [Scheme.Hom.appLE_comp_appLE]

section
variable {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ s : S, f.finrank s = d)
include f hd

/-- Existence of the glued norm section over `U₀ : S.Opens`. -/
theorem exists_glued_norm (U₀ : S.Opens) (b : Γ(Y, f ⁻¹ᵁ U₀)) :
    ∃ E : Γ(S, U₀), ∀ (W : S.Opens) (_ : IsAffineOpen W) (hWU₀ : W ≤ U₀)
      (_ : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)),
      letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
      S.presheaf.map (homOfLE hWU₀).op E = Algebra.norm Γ(S, W) (Y.presheaf.map (homOfLE (f.preimage_mono hWU₀)).op b) := by
  let loc (W : S.Opens) (_ : IsAffineOpen W) (hWU₀ : W ≤ U₀) (_ : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)) : Γ(S, W) :=
    let : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Algebra.norm Γ(S, W) (Y.presheaf.map (homOfLE (f.preimage_mono hWU₀)).op b)
  have hagree (W₁ W₂ : S.Opens) (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (h1 : W₁ ≤ U₀) (h2 : W₂ ≤ U₀) (hf1 hf2) :
      S.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op (loc W₁ hW₁ h1 hf1) = S.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op (loc W₂ hW₂ h2 hf2) := by
    let cov := fun z : (W₁ ⊓ W₂ : S.Opens) ↦ Classical.choose (exists_isAffineOpen_mem_and_subset z.2); have hcov (z : (W₁ ⊓ W₂ : S.Opens)) := Classical.choose_spec (exists_isAffineOpen_mem_and_subset z.2)
    refine S.sheaf.eq_of_locally_eq' (U := cov) (W₁ ⊓ W₂) (fun z ↦ homOfLE (hcov z).2.2) (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hcov ⟨x, hx⟩).2.1⟩) _ _ fun z ↦ ?_
    obtain ⟨hVz, -, hVle'⟩ := hcov z; let V := cov z; let t := hVz.fromSpec; have hVle : V ≤ W₁ ⊓ W₂ := hVle'
    have htV : New.LandsIn t V := by simpa only [Spec.map_id, Category.id_comp] using New.landsIn_fromSpec hVz (𝟙 _)
    have ht1 : New.LandsIn t W₁ := htV.mono (hVle.trans inf_le_left); have ht2 : New.LandsIn t W₂ := htV.mono (hVle.trans inf_le_right)
    obtain ⟨_, _, hn1⟩ := pullback_norm_eq f hW₁ hf1 (Y.presheaf.map (homOfLE (f.preimage_mono h1)).op b) t ht1
    obtain ⟨_, _, hn2⟩ := pullback_norm_eq f hW₂ hf2 (Y.presheaf.map (homOfLE (f.preimage_mono h2)).op b) t ht2
    change S.presheaf.map (homOfLE hVle).op _ = S.presheaf.map (homOfLE hVle).op _
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← S.presheaf.map_comp]
    erw [presheaf_map_fromSpec_eq_evalSection hVz (hVle.trans inf_le_left) ht1, presheaf_map_fromSpec_eq_evalSection hVz (hVle.trans inf_le_right) ht2, ← hn1, ← hn2]
    let : Algebra Γ(S, V) Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso Γ(S, V)).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    exact congrArg (Algebra.norm Γ(S, V)) (by rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE])
  let W_of (z : (U₀ : S.Opens)) := Classical.choose (exists_free_affineOpen f hd z.2); have hW_of (z : (U₀ : S.Opens)) := Classical.choose_spec (exists_free_affineOpen f hd z.2)
  obtain ⟨E, hE, -⟩ := S.sheaf.existsUnique_gluing' (U := W_of) U₀ (fun z ↦ homOfLE (hW_of z).2.2.1)
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW_of ⟨x, hx⟩).2.1⟩) (fun z ↦ loc (W_of z) (hW_of z).1 (hW_of z).2.2.1 (hW_of z).2.2.2)
    (fun z₁ z₂ ↦ hagree _ _ (hW_of z₁).1 (hW_of z₂).1 (hW_of z₁).2.2.1 (hW_of z₂).2.2.1 (hW_of z₁).2.2.2 (hW_of z₂).2.2.2)
  refine ⟨E, fun W hW hWU₀ hfree ↦ S.sheaf.eq_of_locally_eq' (U := fun z : (U₀ : S.Opens) ↦ W ⊓ W_of z) W (fun _ ↦ homOfLE inf_le_left)
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hWU₀ hx⟩, hx, (hW_of ⟨x, hWU₀ hx⟩).2.1⟩) _ _ fun z ↦ ?_⟩
  change S.presheaf.map (homOfLE inf_le_left).op (S.presheaf.map (homOfLE hWU₀).op E) = S.presheaf.map (homOfLE inf_le_left).op (loc W hW hWU₀ hfree)
  rw [show S.presheaf.map (homOfLE inf_le_left).op (S.presheaf.map (homOfLE hWU₀).op E) = S.presheaf.map (homOfLE (inf_le_right : W ⊓ W_of z ≤ W_of z)).op (S.presheaf.map (homOfLE (hW_of z).2.2.1).op E) by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← S.presheaf.map_comp]; rfl,
    show S.presheaf.map (homOfLE (hW_of z).2.2.1).op E = loc (W_of z) (hW_of z).1 (hW_of z).2.2.1 (hW_of z).2.2.2 from hE z, ← hagree W (W_of z) hW (hW_of z).1 hWU₀ (hW_of z).2.2.1 hfree (hW_of z).2.2.2]

/-- Local extensionality on a cover of free affine opens. -/
theorem finiteFlatNorm_ext_of_local {U : S.Opens} {r₁ r₂ : Γ(S, U)}
    (h : ∀ (W : S.Opens) (_ : IsAffineOpen W) (hWU : W ≤ U) (_ : (W : Set S).Nonempty)
      (_ : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)),
      S.presheaf.map (homOfLE hWU).op r₁ = S.presheaf.map (homOfLE hWU).op r₂) : r₁ = r₂ := by
  let W_of (z : (U : S.Opens)) := Classical.choose (exists_free_affineOpen f hd z.2); have hW_of (z : (U : S.Opens)) := Classical.choose_spec (exists_free_affineOpen f hd z.2)
  exact S.sheaf.eq_of_locally_eq' (U := W_of) U (fun z ↦ homOfLE (hW_of z).2.2.1) (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW_of ⟨x, hx⟩).2.1⟩) r₁ r₂ fun z ↦ h (W_of z) (hW_of z).1 (hW_of z).2.2.1 ⟨z.1, (hW_of z).2.1⟩ (hW_of z).2.2.2

/-- The multiplicative norm map `Γ(Y, f ⁻¹ᵁ U) →* Γ(S, U)` on a finite locally free morphism of constant rank `d`. -/
def finiteFlatNorm (U : S.Opens) : Γ(Y, f ⁻¹ᵁ U) →* Γ(S, U) where
  toFun b := Classical.choose (exists_glued_norm f hd U b)
  map_one' := finiteFlatNorm_ext_of_local f hd fun W hW hWU _ hfree ↦ by rw [Classical.choose_spec (exists_glued_norm f hd U 1) W hW hWU hfree, map_one, map_one, map_one]
  map_mul' b₁ b₂ := finiteFlatNorm_ext_of_local f hd fun W hW hWU _ hfree ↦ by
    rw [Classical.choose_spec (exists_glued_norm f hd U (b₁ * b₂)) W hW hWU hfree, map_mul, map_mul, map_mul,
      Classical.choose_spec (exists_glued_norm f hd U b₁) W hW hWU hfree, Classical.choose_spec (exists_glued_norm f hd U b₂) W hW hWU hfree]

/-- On every affine open `W ≤ U` where `Γ(Y, f ⁻¹ᵁ W)` is free over `Γ(S, W)`, `finiteFlatNorm` restricts to `Algebra.norm`. -/
theorem finiteFlatNorm_spec {U : S.Opens} (b : Γ(Y, f ⁻¹ᵁ U)) {W : S.Opens} (hW : IsAffineOpen W) (hWU : W ≤ U)
    (hfree : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)) :
    letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    S.presheaf.map (homOfLE hWU).op (finiteFlatNorm f hd U b) = Algebra.norm Γ(S, W) (Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op b) :=
  Classical.choose_spec (exists_glued_norm f hd U b) W hW hWU hfree

/-- `finiteFlatNorm` commutes with restriction maps on `S.Opens`. -/
theorem finiteFlatNorm_res {V U : S.Opens} (hVU : V ≤ U) (b : Γ(Y, f ⁻¹ᵁ U)) :
    S.presheaf.map (homOfLE hVU).op (finiteFlatNorm f hd U b) = finiteFlatNorm f hd V (Y.presheaf.map (homOfLE (f.preimage_mono hVU)).op b) := by
  refine finiteFlatNorm_ext_of_local f hd fun W hW hWV _ hfree ↦ ?_
  rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← op_comp, homOfLE_comp, finiteFlatNorm_spec f hd b hW (hWV.trans hVU) hfree, finiteFlatNorm_spec f hd _ hW hWV hfree, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl

/-- The norm of a section pulled back from the base `S` is its `d`-th power. -/
theorem finiteFlatNorm_app (U : S.Opens) (r : Γ(S, U)) : finiteFlatNorm f hd U (f.app U r) = r ^ d := by
  refine finiteFlatNorm_ext_of_local f hd fun W hW hWU ⟨x, _⟩ hfree ↦ ?_
  let : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; have : Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := hfree
  have : Module.Finite Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := RingHom.finite_algebraMap.mp (f.finite_app W hW)
  obtain ⟨p, rfl⟩ : x ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
  have hrank : Module.rankAtStalk (R := Γ(S, W)) Γ(Y, f ⁻¹ᵁ W) p = d := by
    rw [← Scheme.Hom.finrank_SpecMap_algebraMap Γ(S, W) Γ(Y, f ⁻¹ᵁ W) p, show CommRingCat.ofHom (algebraMap Γ(S, W) Γ(Y, f ⁻¹ᵁ W)) = f.appLE W (f ⁻¹ᵁ W) le_rfl by rw [← f.app_eq_appLE]; rfl, ← f.finrank_fromSpec_eq_finrank_SpecMap_appLE hW p, hd]
  rw [Module.rankAtStalk_eq_finrank_of_free] at hrank; have hfin : Module.finrank Γ(S, W) Γ(Y, f ⁻¹ᵁ W) = d := hrank
  have hnat : Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op (f.app U r) = algebraMap Γ(S, W) Γ(Y, f ⁻¹ᵁ W) (S.presheaf.map (homOfLE hWU).op r) := (ConcreteCategory.congr_hom (f.naturality (homOfLE hWU).op) r).symm
  rw [finiteFlatNorm_spec f hd (f.app U r) hW hWU hfree, map_pow, hnat, Algebra.norm_algebraMap, hfin]

/-- A section `b : Γ(Y, f ⁻¹ᵁ U)` is a unit iff `finiteFlatNorm f hd U b` is a unit. -/
theorem finiteFlatNorm_isUnit_iff {U : S.Opens} {b : Γ(Y, f ⁻¹ᵁ U)} : IsUnit (finiteFlatNorm f hd U b) ↔ IsUnit b := by
  refine ⟨fun hb ↦ ?_, fun hb ↦ hb.map (finiteFlatNorm f hd U)⟩
  let W_of (z : (U : S.Opens)) := Classical.choose (exists_free_affineOpen f hd z.2); have hW_of (z : (U : S.Opens)) := Classical.choose_spec (exists_free_affineOpen f hd z.2)
  have hloc (z : (U : S.Opens)) : IsUnit (Y.presheaf.map (homOfLE (f.preimage_mono (hW_of z).2.2.1)).op b) := by
    let : Algebra Γ(S, W_of z) Γ(Y, f ⁻¹ᵁ W_of z) := (f.app (W_of z)).hom.toAlgebra
    have : Module.Free Γ(S, W_of z) Γ(Y, f ⁻¹ᵁ W_of z) := (hW_of z).2.2.2; have : Module.Finite Γ(S, W_of z) Γ(Y, f ⁻¹ᵁ W_of z) := RingHom.finite_algebraMap.mp (f.finite_app (W_of z) (hW_of z).1)
    rw [← algebraNorm_isUnit_iff (R := Γ(S, W_of z)), ← finiteFlatNorm_spec f hd b (hW_of z).1 (hW_of z).2.2.1 (hW_of z).2.2.2]; exact hb.map (S.presheaf.map (homOfLE (hW_of z).2.2.1).op).hom
  let inv_loc (z : (U : S.Opens)) : Γ(Y, f ⁻¹ᵁ W_of z) := ↑(hloc z).unit⁻¹
  have hcov_pre : ⨆ z : (U : S.Opens), f ⁻¹ᵁ W_of z = f ⁻¹ᵁ U := by rw [← f.preimage_iSup, le_antisymm (iSup_le fun z ↦ (hW_of z).2.2.1) fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW_of ⟨x, hx⟩).2.1⟩]
  have hcompat (z₁ z₂ : (U : S.Opens)) : Y.presheaf.map (homOfLE (inf_le_left : f ⁻¹ᵁ W_of z₁ ⊓ f ⁻¹ᵁ W_of z₂ ≤ f ⁻¹ᵁ W_of z₁)).op (inv_loc z₁) = Y.presheaf.map (homOfLE (inf_le_right : f ⁻¹ᵁ W_of z₁ ⊓ f ⁻¹ᵁ W_of z₂ ≤ f ⁻¹ᵁ W_of z₂)).op (inv_loc z₂) := by
    have hmul (z : (U : S.Opens)) (h : f ⁻¹ᵁ W_of z₁ ⊓ f ⁻¹ᵁ W_of z₂ ≤ f ⁻¹ᵁ W_of z) (hz : f ⁻¹ᵁ W_of z ≤ f ⁻¹ᵁ U) : Y.presheaf.map (homOfLE (h.trans hz)).op b * Y.presheaf.map (homOfLE h).op (inv_loc z) = 1 := by
      rw [show Y.presheaf.map (homOfLE (h.trans hz)).op b = Y.presheaf.map (homOfLE h).op (Y.presheaf.map (homOfLE hz).op b) by rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl, ← map_mul, show Y.presheaf.map (homOfLE hz).op b * inv_loc z = 1 from (hloc z).unit.mul_inv, map_one]
    have h1 := hmul z₁ inf_le_left (f.preimage_mono (hW_of z₁).2.2.1)
    have h2 : Y.presheaf.map (homOfLE (inf_le_right : f ⁻¹ᵁ W_of z₁ ⊓ f ⁻¹ᵁ W_of z₂ ≤ f ⁻¹ᵁ W_of z₂)).op (inv_loc z₂) * Y.presheaf.map (homOfLE (inf_le_right.trans (f.preimage_mono (hW_of z₂).2.2.1))).op b = 1 := by rw [mul_comm]; exact hmul z₂ inf_le_right (f.preimage_mono (hW_of z₂).2.2.1)
    rw [← one_mul (Y.presheaf.map (homOfLE inf_le_left).op (inv_loc z₁)), ← h2, mul_assoc, h1, mul_one]
  obtain ⟨c, hc, -⟩ := Y.sheaf.existsUnique_gluing' (fun z ↦ f ⁻¹ᵁ W_of z) (f ⁻¹ᵁ U) (fun z ↦ homOfLE (f.preimage_mono (hW_of z).2.2.1)) hcov_pre.ge inv_loc hcompat
  let c' : Γ(Y, f ⁻¹ᵁ U) := c
  refine isUnit_iff_exists_inv.mpr ⟨c', Y.sheaf.eq_of_locally_eq' (fun z ↦ f ⁻¹ᵁ W_of z) (f ⁻¹ᵁ U) (fun z ↦ homOfLE (f.preimage_mono (hW_of z).2.2.1)) hcov_pre.ge (b * c') 1 fun z ↦ ?_⟩
  change Y.presheaf.map (homOfLE _).op (b * c') = Y.presheaf.map (homOfLE _).op 1; rw [map_mul, map_one, show Y.presheaf.map (homOfLE _).op c' = inv_loc z from hc z]; exact (hloc z).unit.mul_inv

/-- Base-change compatibility of `finiteFlatNorm` along `t : Spec A ⟶ S` when `Γ(pullback f t, ⊤)` is free over `A`. -/
theorem finiteFlatNorm_eval_pullback {U : S.Opens} (b : Γ(Y, f ⁻¹ᵁ U)) {A : CommRingCat.{0}} (t : Spec A ⟶ S) (htU : New.LandsIn t U)
    (hfreeA : letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra; Module.Free A Γ(pullback f t, ⊤)) :
    letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htU
    Algebra.norm A ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b) = New.PointFn.evalSection t htU (finiteFlatNorm f hd U b) := by
  let g := pullback.snd f t; have : IsFinite g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f t) inferInstance
  have : Flat g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f t) inferInstance
  let : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ g.appTop).hom.toAlgebra; have : Module.Free A Γ(pullback f t, ⊤) := hfreeA
  let eR : A ≃+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm; apply eR.injective
  have h_cov (z : Spec A) := exists_free_affineOpen f hd (htU (Set.mem_univ z))
  let cov (z : Spec A) := Classical.choose (h_cov z); have hcov (z : Spec A) := Classical.choose_spec (h_cov z)
  have h_aff (z : Spec A) : ∃ V, IsAffineOpen V ∧ z ∈ V ∧ V ≤ t ⁻¹ᵁ cov z := exists_isAffineOpen_mem_and_subset (U := t ⁻¹ᵁ cov z) (hcov z).2.1
  let aff (z : Spec A) := Classical.choose (h_aff z); have haff (z : Spec A) := Classical.choose_spec (h_aff z)
  refine (Spec A).sheaf.eq_of_locally_eq' (U := aff) ⊤ (fun _ ↦ homOfLE le_top) (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (haff x).2.1⟩) _ _ fun z ↦ ?_
  obtain ⟨hVz, -, hVle⟩ := haff z; obtain ⟨hWz, -, hWU, hfreeW⟩ := hcov z; let V := aff z; let W := cov z; let sV := hVz.fromSpec
  have hsVW : New.LandsIn (sV ≫ t) W := by rw [← New.landsIn_preimage]; exact (New.landsIn_fromSpec hVz (𝟙 _)).mono hVle
  have hsVtop : New.LandsIn sV ⊤ := New.landsIn_top
  let : Algebra Γ(Spec A, V) Γ(pullback g sV, ⊤) := ((Scheme.ΓSpecIso Γ(Spec A, V)).inv ≫ (pullback.snd g sV).appTop).hom.toAlgebra
  let : Algebra Γ(Spec A, V) Γ(pullback f (sV ≫ t), ⊤) := ((Scheme.ΓSpecIso Γ(Spec A, V)).inv ≫ (pullback.snd f (sV ≫ t)).appTop).hom.toAlgebra
  let : Algebra Γ(Spec A, ⊤) Γ(pullback f t, g ⁻¹ᵁ ⊤) := (g.app ⊤).hom.toAlgebra; let : Algebra Γ(Spec A, ⊤) Γ(pullback f t, ⊤) := g.appTop.hom.toAlgebra
  have hfreeTop : Module.Free Γ(Spec A, ⊤) Γ(pullback f t, g ⁻¹ᵁ ⊤) := free_of_semilinear_equiv (M₁ := Γ(pullback f t, ⊤)) (M₂ := Γ(pullback f t, g ⁻¹ᵁ ⊤)) eR (AddEquiv.refl _) fun _ _ ↦ rfl
  have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact g.preimage_mono htU
  have hle' : ⊤ ≤ (pullback.fst g sV) ⁻¹ᵁ (g ⁻¹ᵁ ⊤) := fun _ _ ↦ trivial
  have hleW : ⊤ ≤ (pullback.fst f (sV ≫ t)) ⁻¹ᵁ (f ⁻¹ᵁ W) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f (sV ≫ t)).preimage_mono hsVW
  obtain ⟨_, _, hn1⟩ := pullback_norm_eq g (isAffineOpen_top (Spec A)) hfreeTop ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b) sV hsVtop
  obtain ⟨_, _, hn2⟩ := pullback_norm_eq f hWz hfreeW (Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op b) (sV ≫ t) hsVW
  have hnorm_top : Algebra.norm Γ(Spec A, ⊤) ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b) = eR (Algebra.norm A ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b)) :=
    (Algebra.norm_eq_of_ringEquiv (C := Γ(pullback f t, ⊤)) eR (by ext; rfl) _).symm
  have hL : (Spec A).presheaf.map (homOfLE le_top).op (eR (Algebra.norm A ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b))) =
      Algebra.norm Γ(Spec A, V) ((pullback.fst g sV).appLE (g ⁻¹ᵁ ⊤) ⊤ hle' ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b)) := by erw [presheaf_map_fromSpec_eq_evalSection hVz le_top hsVtop, ← hnorm_top, ← hn1]
  have hR : (Spec A).presheaf.map (homOfLE le_top).op (eR (New.PointFn.evalSection t htU (finiteFlatNorm f hd U b))) =
      Algebra.norm Γ(Spec A, V) ((pullback.fst f (sV ≫ t)).appLE (f ⁻¹ᵁ W) ⊤ hleW (Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op b)) := by
    rw [presheaf_map_fromSpec_eq_evalSection hVz le_top hsVtop]
    have hcomp : New.PointFn.evalSection sV hsVtop (eR (New.PointFn.evalSection t htU (finiteFlatNorm f hd U b))) = New.PointFn.evalSection (sV ≫ t) (hsVW.mono hWU) (finiteFlatNorm f hd U b) := by
      change (New.PointFn.evalSection sV hsVtop) ((Scheme.ΓSpecIso A).inv (New.PointFn.evalSection t htU (finiteFlatNorm f hd U b))) = _
      dsimp only [New.PointFn.evalSection]; rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]; congr 1; erw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.appLE_comp_appLE_assoc]
    rw [hcomp, ← New.PointFn.ofSection_eq (hsVW.mono hWU), ← New.PointFn.ofSection_map _ (homOfLE hWU).op hsVW, New.PointFn.ofSection_eq hsVW, finiteFlatNorm_spec f hd _ hWz hWU hfreeW, ← hn2]
  change (Spec A).presheaf.map (homOfLE le_top).op _ = (Spec A).presheaf.map (homOfLE le_top).op _; rw [hL, hR]
  let iso_pb : pullback g sV ≅ pullback f (sV ≫ t) := pullbackLeftPullbackSndIso f t sV
  let e_pb : Γ(pullback f (sV ≫ t), ⊤) ≃ₐ[Γ(Spec A, V)] Γ(pullback g sV, ⊤) := AlgEquiv.ofRingEquiv (f := (Scheme.Γ.mapIso iso_pb.op).commRingCatIsoToRingEquiv) fun a ↦ by
    change ((Scheme.ΓSpecIso Γ(Spec A, V)).inv ≫ (pullback.snd f (sV ≫ t)).appTop ≫ iso_pb.hom.appTop) a = _; rw [← Scheme.Hom.comp_appTop, pullbackLeftPullbackSndIso_hom_snd]; rfl
  rw [← Algebra.norm_eq_of_algEquiv e_pb]; congr 1
  exact (appLE_preimage_top_comp g (pullback.fst g sV) (pullback.fst f t) hle hle' b).trans (by
    have h_eq : Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op ≫ (pullback.fst f (sV ≫ t)).appLE (f ⁻¹ᵁ W) ⊤ hleW ≫ iso_pb.hom.appTop = (pullback.fst g sV ≫ pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ (hle'.trans ((pullback.fst g sV).preimage_mono hle)) := by
      have hle_pb : ⊤ ≤ iso_pb.hom ⁻¹ᵁ ⊤ := by simp
      have happ : iso_pb.hom.appTop = iso_pb.hom.appLE ⊤ ⊤ hle_pb := by simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rw [← Category.assoc, Scheme.Hom.map_appLE, happ, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.Hom.congr_app (pullbackLeftPullbackSndIso_hom_fst f t sV), Category.assoc, ← Functor.map_comp]; rfl
    change _ = (Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op ≫ (pullback.fst f (sV ≫ t)).appLE (f ⁻¹ᵁ W) ⊤ hleW ≫ iso_pb.hom.appTop) b; rw [h_eq])
/-- Base-change compatibility of `finiteFlatNorm` at a point valued in a local ring `A`. -/
theorem finiteFlatNorm_eval_pullback_of_isLocalRing {U : S.Opens} (b : Γ(Y, f ⁻¹ᵁ U)) {A : CommRingCat.{0}} [IsLocalRing A] (t : Spec A ⟶ S) (htU : New.LandsIn t U) :
    letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htU
    ∃ (_ : Module.Free A Γ(pullback f t, ⊤)) (_ : Module.Finite A Γ(pullback f t, ⊤)),
      Algebra.norm A ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b) = New.PointFn.evalSection t htU (finiteFlatNorm f hd U b) := by
  obtain ⟨W, hW, hxW, hWU, hfree⟩ := exists_free_affineOpen f hd (New.landsIn_iff_mem.mp htU)
  obtain ⟨hfr, hfi, hpb⟩ := pullback_norm_eq f hW hfree (Y.presheaf.map (homOfLE (f.preimage_mono hWU)).op b) t (New.landsIn_iff_mem.mpr hxW)
  refine ⟨hfr, hfi, ?_⟩; rw [← New.PointFn.ofSection_eq htU, ← New.PointFn.ofSection_map _ (homOfLE hWU).op (New.landsIn_iff_mem.mpr hxW), New.PointFn.ofSection_eq (New.landsIn_iff_mem.mpr hxW), finiteFlatNorm_spec f hd b hW hWU hfree, ← hpb]
  congr 1; rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
/-- Over a field `k` where the fiber `pullback f t` splits as `ι → k`, `finiteFlatNorm` evaluates to the product of fiber values. -/
theorem finiteFlatNorm_eval_split_fiber {U : S.Opens} (b : Γ(Y, f ⁻¹ᵁ U)) {k : Type} [Field k] (t : Spec (.of k) ⟶ S) (htU : New.LandsIn t U)
    {ι : Type*} [Fintype ι] (e : letI : Algebra k Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra; Γ(pullback f t, ⊤) ≃ₐ[k] (ι → k)) :
    letI : Algebra k Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htU
    New.PointFn.evalSection t htU (finiteFlatNorm f hd U b) = ∏ i : ι, e ((pullback.fst f t).appLE (f ⁻¹ᵁ U) ⊤ hle b) i := by
  let : Algebra k Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
  obtain ⟨_, _, hpb⟩ := finiteFlatNorm_eval_pullback_of_isLocalRing f hd b t htU; rw [← hpb]; exact algebraNorm_eq_prod_of_algEquiv_pi e _
end
end SchemeNorm

section LineBundleNorm
section
variable {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ s : S, f.finrank s = d) {ι : Type*} (U : ι → S.Opens)
include f hd U
/-- The norm of a section family `s : ∀ i, Γ(Y, f ⁻¹ᵁ U i)`. -/
def normSection (s : ∀ i : ι, Γ(Y, f ⁻¹ᵁ U i)) (i : ι) : Γ(S, U i) := finiteFlatNorm f hd (U i) (s i)
/-- `normSection i` is a unit iff `s i` is a unit. -/
theorem normSection_isUnit_iff (s : ∀ i : ι, Γ(Y, f ⁻¹ᵁ U i)) (i : ι) : IsUnit (normSection f hd U s i) ↔ IsUnit (s i) := finiteFlatNorm_isUnit_iff f hd
section
variable (g : ∀ i j : ι, Γ(Y, f ⁻¹ᵁ (U i ⊓ U j))ˣ)
include g
/-- The normed transition cocycle `g_ij ↦ N(g_ij) ∈ Γ(S, U i ⊓ U j)ˣ`. -/
def normCocycle (i j : ι) : Γ(S, U i ⊓ U j)ˣ := Units.map (finiteFlatNorm f hd (U i ⊓ U j)) (g i j)
theorem normCocycle_self (hg_self : ∀ i, g i i = 1) (i : ι) : normCocycle f hd U g i i = 1 := by simp [normCocycle, hg_self i]
theorem normSection_comp (s : ∀ i : ι, Γ(Y, f ⁻¹ᵁ U i))
    (hs : ∀ i j : ι, Y.presheaf.map (homOfLE (f.preimage_mono inf_le_left)).op (s i) = (g i j : Γ(Y, f ⁻¹ᵁ (U i ⊓ U j))) * Y.presheaf.map (homOfLE (f.preimage_mono inf_le_right)).op (s j)) (i j : ι) :
    S.presheaf.map (homOfLE inf_le_left).op (normSection f hd U s i) = (normCocycle f hd U g i j : Γ(S, U i ⊓ U j)) * S.presheaf.map (homOfLE inf_le_right).op (normSection f hd U s j) := by
  simp only [normSection, normCocycle, Units.coe_map, finiteFlatNorm_res, hs i j, map_mul]
section
variable (hg_comp : ∀ (i j k : ι) {W : S.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
  Y.presheaf.map (homOfLE (f.preimage_mono (le_inf hi hj))).op (g i j : Γ(Y, f ⁻¹ᵁ (U i ⊓ U j))) * Y.presheaf.map (homOfLE (f.preimage_mono (le_inf hj hk))).op (g j k : Γ(Y, f ⁻¹ᵁ (U j ⊓ U k))) =
  Y.presheaf.map (homOfLE (f.preimage_mono (le_inf hi hk))).op (g i k : Γ(Y, f ⁻¹ᵁ (U i ⊓ U k))))
include hg_comp
theorem normCocycle_comp (i j k : ι) {W : S.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    S.presheaf.map (homOfLE (le_inf hi hj)).op (normCocycle f hd U g i j : Γ(S, U i ⊓ U j)) * S.presheaf.map (homOfLE (le_inf hj hk)).op (normCocycle f hd U g j k : Γ(S, U j ⊓ U k)) =
    S.presheaf.map (homOfLE (le_inf hi hk)).op (normCocycle f hd U g i k : Γ(S, U i ⊓ U k)) := by
  simp only [normCocycle, Units.coe_map, finiteFlatNorm_res, ← map_mul, hg_comp i j k hi hj hk]
theorem normCocycle_inv (hg_self : ∀ i, g i i = 1) (i j : ι) :
    Units.map (S.presheaf.map (homOfLE (le_of_eq (inf_comm (U i) (U j)))).op).hom (normCocycle f hd U g j i) = (normCocycle f hd U g i j)⁻¹ := by
  apply mul_right_cancel (b := normCocycle f hd U g i j); rw [inv_mul_cancel]; ext
  have h := normCocycle_comp f hd U g hg_comp i j i inf_le_left inf_le_right inf_le_left
  rw [show S.presheaf.map (homOfLE (le_inf inf_le_left inf_le_left)).op (normCocycle f hd U g i i : Γ(S, U i ⊓ U i)) = 1 by rw [normCocycle_self f hd U g hg_self i, Units.val_one, map_one],
    show homOfLE (le_inf inf_le_left inf_le_right : U i ⊓ U j ≤ U i ⊓ U j) = 𝟙 _ from rfl, op_id, S.presheaf.map_id, ConcreteCategory.id_apply] at h
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]; rw [mul_comm]; exact h
end
end
/-- The norm of a cocycle pulled back from the base `S` is its `d`-th power. -/
theorem norm_pullback_eq_pow (g_S : ∀ i j : ι, Γ(S, U i ⊓ U j)ˣ) (i j : ι) :
    normCocycle f hd U (fun i j ↦ Units.map (f.app (U i ⊓ U j)).hom (g_S i j)) i j = g_S i j ^ d := by ext; simp [normCocycle, finiteFlatNorm_app]
end
/-- Transition unit `Γ(X, L.opens i ⊓ L.opens j)ˣ` associated to a `New.LineBundle`. -/
def lineBundleTransUnit {X : Scheme.{0}} {ι : Type} (L : New.LineBundle X ι) (i j : ι) : Γ(X, L.opens i ⊓ L.opens j)ˣ :=
  (isUnit_iff_exists_inv (a := lineBundleTransSection L i j) |>.mpr ⟨X.presheaf.map (homOfLE (le_of_eq (inf_comm (L.opens i) (L.opens j)))).op (lineBundleTransSection L j i), by
    have h := lineBundleTransSection_trans L i j i (U := L.opens i ⊓ L.opens j) inf_le_left inf_le_right inf_le_left
    rw [lineBundleTransSection_self, map_one, show homOfLE (le_inf inf_le_left inf_le_right) = 𝟙 _ from rfl, op_id, X.presheaf.map_id, ConcreteCategory.id_apply] at h; exact h⟩).unit
/-- For `L = L_S.pull f` with `U = L_S.opens`, the normed transition cocycle of `L` equals the `d`-th power of `L_S`'s cocycle. -/
theorem normCocycle_pull_lineBundle_eq_pow {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ s : S, f.finrank s = d) {ι : Type} (L_S : New.LineBundle S ι) (i j : ι) :
    let g : ∀ a b : ι, Γ(Y, f ⁻¹ᵁ (L_S.opens a ⊓ L_S.opens b))ˣ := fun a b ↦
      Units.map (Y.presheaf.map (eqToHom (by rw [Scheme.Hom.preimage_inf]; rfl : f ⁻¹ᵁ (L_S.opens a ⊓ L_S.opens b) = (L_S.pull f).opens a ⊓ (L_S.pull f).opens b)).op).hom (lineBundleTransUnit (L_S.pull f) a b)
    normCocycle f hd L_S.opens g i j = (lineBundleTransUnit L_S i j) ^ d := by
  ext
  have hpull : Y.presheaf.map (eqToHom (by rw [Scheme.Hom.preimage_inf]; rfl : f ⁻¹ᵁ (L_S.opens i ⊓ L_S.opens j) = (L_S.pull f).opens i ⊓ (L_S.pull f).opens j)).op (lineBundleTransSection (L_S.pull f) i j) =
      f.app (L_S.opens i ⊓ L_S.opens j) (lineBundleTransSection L_S i j) := by rw [lineBundleTransSection_pull L_S f i j, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, f.app_eq_appLE]
  simp only [normCocycle, Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val]
  change finiteFlatNorm f hd (L_S.opens i ⊓ L_S.opens j) (Y.presheaf.map (eqToHom _).op (lineBundleTransSection (L_S.pull f) i j)) = (lineBundleTransSection L_S i j) ^ d
  rw [hpull, finiteFlatNorm_app]
end LineBundleNorm
end Lib.HilbertModularForms.Geometry.Engine
