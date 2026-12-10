module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionTriv
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Global Section `E₀` of `L₀^{⊗ 4·2^g}` via Characteristic Polynomial on `A_U[2]`

Glues the `(2^(2g) - 2^g)`-th characteristic-polynomial coefficient of `rmTwoTorsionTheta4Section`
over a free affine open cover of `L₀.opens k` to obtain `rmE0Section X k`, proves its complex
evaluation equals `rmAugE0 / θ_k(0)^(4·2^g)`, and shows `rmE0PointFn X` is a section of `L₀^{⊗ 4·2^g}`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Opposite Over TauCeti.AlgebraicGeometry Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

section LocallyFreeCharpoly

private lemma free_of_semilinear_equiv {R₁ R₂ M₁ M₂ : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] [Module.Free R₁ M₁]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (hsmul : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    Module.Free R₂ M₂ := by
  let b := Module.Free.chooseBasis R₁ M₁
  have hsymm (r : R₂) (m : M₂) : eM.symm (r • m) = eR.symm r • eM.symm m :=
    eM.injective (by rw [eM.apply_symm_apply, hsmul, eR.apply_symm_apply, eM.apply_symm_apply])
  exact Module.Free.of_basis <| Module.Basis.ofRepr
    { toFun x := (b.repr (eM.symm x)).mapRange eR (map_zero eR)
      invFun v := eM (b.repr.symm (v.mapRange eR.symm (map_zero eR.symm)))
      left_inv x := by dsimp only; rw [show ((b.repr (eM.symm x)).mapRange eR (map_zero eR)).mapRange eR.symm
        (map_zero eR.symm) = b.repr (eM.symm x) by ext i; simp, LinearEquiv.symm_apply_apply, eM.apply_symm_apply]
      right_inv v := by dsimp only; rw [eM.symm_apply_apply, LinearEquiv.apply_symm_apply]; ext i; simp
      map_add' x y := by ext i; simp
      map_smul' r x := by ext i; simp [hsymm] }

private lemma exists_free_affineOpen {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {d : ℕ} (hd : ∀ s, f.finrank s = d) {U₀ : S.Opens} {x : S} (hx : x ∈ U₀) :
    ∃ (W : S.Opens) (_ : IsAffineOpen W), x ∈ W ∧ W ≤ U₀ ∧
      letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := by
  obtain ⟨U, hU, hxU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hx
  let R := Γ(S, U); let B := Γ(Y, f ⁻¹ᵁ U); let : Algebra R B := (f.app U).hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app U hU)
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp (by
    rw [RingHom.algebraMap_toAlgebra, f.app_eq_appLE]; exact f.flat_appLE hU (hU.preimage f) le_rfl)
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  let p' : PrimeSpectrum R := p
  have hrank (q : PrimeSpectrum R) : Module.rankAtStalk (R := R) B q = d := by
    rw [← Scheme.Hom.finrank_SpecMap_algebraMap R B q,
      show CommRingCat.ofHom (algebraMap R B) = f.appLE U (f ⁻¹ᵁ U) le_rfl by rw [← f.app_eq_appLE]; rfl,
      ← f.finrank_fromSpec_eq_finrank_SpecMap_appLE hU q, hd]
  obtain ⟨a, ha, hfree_loc⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant B p'.asIdeal
    (fun m _ ↦ (hrank ⟨m, inferInstance⟩).trans (hrank p').symm)
  let W := S.basicOpen a; let R' := Γ(S, W); let B' := Γ(Y, f ⁻¹ᵁ W)
  have hpW : hU.fromSpec p ∈ W := by change p ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a; rwa [hU.fromSpec_preimage_basicOpen]
  let : Algebra R R' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom.toAlgebra
  let : Algebra B B' := (Y.presheaf.map (homOfLE (f.preimage_mono (S.basicOpen_le a))).op).hom.toAlgebra
  let : Algebra R' B' := (f.app W).hom.toAlgebra
  let : Algebra R B' := (S.presheaf.map (homOfLE (S.basicOpen_le a)).op ≫ f.app W).hom.toAlgebra
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r ↦
    ConcreteCategory.congr_hom (f.naturality (homOfLE (S.basicOpen_le a)).op) r
  have : IsLocalization.Away a R' := hU.isLocalization_basicOpen a
  have : IsLocalization.Away (f.app U a) B' := (hU.preimage f).isLocalization_of_eq_basicOpen (f.app U a)
    (homOfLE (f.preimage_mono (S.basicOpen_le a))) (f.preimage_basicOpen a)
  have : IsLocalizedModule (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization, show Algebra.algebraMapSubmonoid B (Submonoid.powers a) =
      Submonoid.powers (f.app U a) from Submonoid.map_powers _ a]; infer_instance
  let eR : Localization.Away a ≃ₐ[R] R' := IsLocalization.algEquiv (Submonoid.powers a) _ R'
  let eM : LocalizedModule.Away a B ≃ₗ[R] B' :=
    IsLocalizedModule.iso (Submonoid.powers a) (IsScalarTower.toAlgHom R B B').toLinearMap
  have hsmul (r : Localization.Away a) (m : LocalizedModule.Away a B) : eM (r • m) = eR r • eM m := by
    induction r using Localization.induction_on with | H xs =>
    rcases xs with ⟨x, s⟩
    rw [← IsLocalizedModule.smul_inj (IsScalarTower.toAlgHom R B B').toLinearMap s, Submonoid.smul_def, Submonoid.smul_def, ← map_smul,
      show (s : R) • (Localization.mk x s • m) = x • m by rw [← algebraMap_smul (Localization.Away a), smul_smul,
        Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, algebraMap_smul],
      map_smul, show (s : R) • (eR (Localization.mk x s) • eM m) = x • eM m by rw [← algebraMap_smul R', smul_smul, ← eR.commutes (s : R),
        ← map_mul, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right, eR.commutes, algebraMap_smul]]
  exact ⟨W, hU.basicOpen a, hpW, (S.basicOpen_le a).trans hUU₀, free_of_semilinear_equiv eR.toRingEquiv eM.toAddEquiv hsmul⟩

private lemma pullback_charpoly_eq {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {W : S.Opens} (hW : IsAffineOpen W)
    (hfree : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W))
    (φ : Γ(Y, f ⁻¹ᵁ W)) {A : CommRingCat.{0}} (t : Spec A ⟶ S) (htW : New.LandsIn t W) :
    letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    letI : Module.Finite Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := RingHom.finite_algebraMap.mp (f.finite_app W hW)
    letI : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
    ∃ (_ : Module.Free A Γ(pullback f t, ⊤)) (_ : Module.Finite A Γ(pullback f t, ⊤)),
      (Algebra.lmul A Γ(pullback f t, ⊤) ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ)).charpoly =
        (Algebra.lmul Γ(S, W) Γ(Y, f ⁻¹ᵁ W) φ).charpoly.map (New.PointFn.evalSection t htW).hom := by
  let R := Γ(S, W); let B := Γ(Y, f ⁻¹ᵁ W); let ψ := New.PointFn.evalSection t htW
  let : Algebra R B := (f.app W).hom.toAlgebra; let : Algebra R A := ψ.hom.toAlgebra
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (f.finite_app W hW)
  let : Algebra A Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
  have hV : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hpb1 : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R B))) hV.fromSpec hW.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (by
      rw [show CommRingCat.ofHom (algebraMap R B) = f.appLE W (f ⁻¹ᵁ W) le_rfl by rw [← f.app_eq_appLE]; rfl]
      exact (hW.SpecMap_appLE_fromSpec f hV le_rfl).symm) (by rw [hW.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hpb : IsPullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ hV.fromSpec) (pullback.fst _ _) f t := by
    have hpaste := (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).flip.paste_horiz hpb1.flip
    rwa [show Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ hW.fromSpec = t from New.PointFn.map_evalSection_fromSpec hW htW] at hpaste
  let e_sch : Spec (.of (A ⊗[R] B)) ≅ pullback f t := (pullbackSpecIso R A B).symm ≪≫ hpb.isoPullback
  have he_snd : e_sch.hom ≫ pullback.snd f t = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) := by simp [e_sch]
  have he_fst : e_sch.hom ≫ pullback.fst f t =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) ≫ hV.fromSpec := by
    simp [e_sch, pullbackSpecIso_inv_snd_assoc]
  let e_alg : Γ(pullback f t, ⊤) ≃ₐ[A] (A ⊗[R] B) :=
    AlgEquiv.ofRingEquiv (f := (Scheme.Γ.mapIso e_sch.op ≪≫ Scheme.ΓSpecIso (.of (A ⊗[R] B))).commRingCatIsoToRingEquiv) fun a ↦ by
      change ((Scheme.ΓSpecIso A).inv ≫ (pullback.snd f t).appTop ≫ e_sch.hom.appTop ≫ (Scheme.ΓSpecIso (.of (A ⊗[R] B))).hom) a = _
      rw [← Scheme.Hom.comp_appTop_assoc, he_snd, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hle : ⊤ ≤ (pullback.fst f t) ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd f t).preimage_mono htW
  have he_φ : e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = (1 : A) ⊗ₜ[R] φ := by
    rw [show e_alg ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ) = New.PointFn.ofSection ((pullback.fst f t).appLE (f ⁻¹ᵁ W) ⊤ hle φ)
        (.of (A ⊗[R] B)) e_sch.hom by rw [New.PointFn.ofSection_eq New.landsIn_top]; rfl,
      New.PointFn.ofSection_appLE (pullback.fst f t) hle φ New.landsIn_top, he_fst, New.PointFn.ofSection_map_fromSpec hV φ]; rfl
  have : Module.Free A Γ(pullback f t, ⊤) := Module.Free.of_equiv e_alg.symm.toLinearEquiv; have : Module.Finite A Γ(pullback f t, ⊤) := Module.Finite.equiv e_alg.symm.toLinearEquiv
  exact ⟨‹_›, ‹_›, by rw [← algEquiv_lmul_charpoly e_alg, he_φ, lmul_baseChange_charpoly φ]; rfl⟩

private lemma exists_glued_charpoly_coeff {Y S : Scheme.{0}} (f : Y ⟶ S) [IsFinite f] [Flat f]
    {d : ℕ} (hd : ∀ s, f.finrank s = d) {U₀ : S.Opens} (s : Γ(Y, f ⁻¹ᵁ U₀)) (m : ℕ) :
    ∃ E : Γ(S, U₀), ∀ (W : S.Opens) (hW : IsAffineOpen W) (hWU₀ : W ≤ U₀)
      (_ : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)),
      letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
      letI : Module.Finite Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := RingHom.finite_algebraMap.mp (f.finite_app W hW)
      S.presheaf.map (homOfLE hWU₀).op E =
        (Algebra.lmul Γ(S, W) Γ(Y, f ⁻¹ᵁ W) (Y.presheaf.map (homOfLE (f.preimage_mono hWU₀)).op s)).charpoly.coeff m := by
  let loc (W : S.Opens) (hW : IsAffineOpen W) (hWU₀ : W ≤ U₀)
      (hfree : letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra; Module.Free Γ(S, W) Γ(Y, f ⁻¹ᵁ W)) : Γ(S, W) :=
    letI : Algebra Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
    letI : Module.Finite Γ(S, W) Γ(Y, f ⁻¹ᵁ W) := RingHom.finite_algebraMap.mp (f.finite_app W hW)
    (Algebra.lmul Γ(S, W) Γ(Y, f ⁻¹ᵁ W) (Y.presheaf.map (homOfLE (f.preimage_mono hWU₀)).op s)).charpoly.coeff m
  have hagree (W₁ W₂ : S.Opens) (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (h1 : W₁ ≤ U₀) (h2 : W₂ ≤ U₀) (hf1 hf2) :
      S.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op (loc W₁ hW₁ h1 hf1) =
        S.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op (loc W₂ hW₂ h2 hf2) := by
    let cov := fun z : (W₁ ⊓ W₂ : S.Opens) ↦ Classical.choose (exists_isAffineOpen_mem_and_subset z.2)
    have hcov (z : (W₁ ⊓ W₂ : S.Opens)) := Classical.choose_spec (exists_isAffineOpen_mem_and_subset z.2)
    refine S.sheaf.eq_of_locally_eq' (U := cov) (W₁ ⊓ W₂) (fun z ↦ homOfLE (hcov z).2.2)
      (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hcov ⟨x, hx⟩).2.1⟩) _ _ fun z ↦ ?_
    obtain ⟨hVz, -, hVle'⟩ := hcov z; let V := cov z; let t := hVz.fromSpec; have hVle : V ≤ W₁ ⊓ W₂ := hVle'
    have htV : New.LandsIn t V := by simpa only [Spec.map_id, Category.id_comp] using New.landsIn_fromSpec hVz (𝟙 _)
    have ht1 : New.LandsIn t W₁ := htV.mono (hVle.trans inf_le_left); have ht2 : New.LandsIn t W₂ := htV.mono (hVle.trans inf_le_right)
    have hstep (W : S.Opens) (hWle : W₁ ⊓ W₂ ≤ W) (ht : New.LandsIn t W) (r : Γ(S, W)) :
        S.presheaf.map (homOfLE hVle).op (S.presheaf.map (homOfLE hWle).op r) = New.PointFn.evalSection t ht r := by
      rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← New.PointFn.ofSection_eq ht,
        ← New.PointFn.ofSection_map r (homOfLE (hVle.trans hWle)).op htV]
      change _ = New.PointFn.ofSection (S.presheaf.map (homOfLE (hVle.trans hWle)).op r) _ hVz.fromSpec
      rw [← Category.id_comp hVz.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec hVz]; rfl
    obtain ⟨hfr, hfi, hcp1⟩ := pullback_charpoly_eq f hW₁ hf1 (Y.presheaf.map (homOfLE (f.preimage_mono h1)).op s) t ht1
    obtain ⟨_, _, hcp2⟩ := pullback_charpoly_eq f hW₂ hf2 (Y.presheaf.map (homOfLE (f.preimage_mono h2)).op s) t ht2
    change S.presheaf.map (homOfLE hVle).op _ = S.presheaf.map (homOfLE hVle).op _
    rw [hstep W₁ inf_le_left ht1, hstep W₂ inf_le_right ht2]
    have hc1 := congrArg (fun p ↦ p.coeff m) hcp1; have hc2 := congrArg (fun p ↦ p.coeff m) hcp2
    rw [Polynomial.coeff_map] at hc1 hc2; rw [← hc1, ← hc2]
    let : Algebra Γ(S, V) Γ(pullback f t, ⊤) := ((Scheme.ΓSpecIso Γ(S, V)).inv ≫ (pullback.snd f t).appTop).hom.toAlgebra
    have : Module.Free Γ(S, V) Γ(pullback f t, ⊤) := hfr; have : Module.Finite Γ(S, V) Γ(pullback f t, ⊤) := hfi
    exact congrArg (fun x ↦ (Algebra.lmul Γ(S, V) Γ(pullback f t, ⊤) x).charpoly.coeff m) (by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE])
  let W_of (z : (U₀ : S.Opens)) := Classical.choose (exists_free_affineOpen f hd z.2)
  have hW_of (z : (U₀ : S.Opens)) := Classical.choose_spec (exists_free_affineOpen f hd z.2)
  obtain ⟨E, hE, -⟩ := S.sheaf.existsUnique_gluing' (U := W_of) U₀ (fun z ↦ homOfLE (hW_of z).2.2.1)
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hW_of ⟨x, hx⟩).2.1⟩)
    (fun z ↦ loc (W_of z) (hW_of z).1 (hW_of z).2.2.1 (hW_of z).2.2.2)
    (fun z₁ z₂ ↦ hagree _ _ (hW_of z₁).1 (hW_of z₂).1 (hW_of z₁).2.2.1 (hW_of z₂).2.2.1 (hW_of z₁).2.2.2 (hW_of z₂).2.2.2)
  refine ⟨E, fun W hW hWU₀ hfree ↦ S.sheaf.eq_of_locally_eq' (U := fun z : (U₀ : S.Opens) ↦ W ⊓ W_of z) W
    (fun _ ↦ homOfLE inf_le_left)
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hWU₀ hx⟩, hx, (hW_of ⟨x, hWU₀ hx⟩).2.1⟩) _ _ fun z ↦ ?_⟩
  change S.presheaf.map (homOfLE inf_le_left).op (S.presheaf.map (homOfLE hWU₀).op E) =
    S.presheaf.map (homOfLE inf_le_left).op (loc W hW hWU₀ hfree)
  rw [show S.presheaf.map (homOfLE inf_le_left).op (S.presheaf.map (homOfLE hWU₀).op E) =
      S.presheaf.map (homOfLE (inf_le_right : W ⊓ W_of z ≤ W_of z)).op (S.presheaf.map (homOfLE (hW_of z).2.2.1).op E) by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← S.presheaf.map_comp]; rfl,
    show S.presheaf.map (homOfLE (hW_of z).2.2.1).op E = loc (W_of z) (hW_of z).1 (hW_of z).2.2.1 (hW_of z).2.2.2 from hE z,
    ← hagree W (W_of z) hW (hW_of z).1 hWU₀ (hW_of z).2.2.1 hfree (hW_of z).2.2.2]

private lemma complex_fiber_equiv_pi {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsFinite f] [Flat f]
    {ι : Type*} [Fintype ι] (pts : ι → (Spec (.of ℂ) ⟶ Y)) (hpts : ∀ i, pts i ≫ f = 𝟙 _)
    (hinj : Function.Injective pts) (hcard : ∀ s, f.finrank s = Fintype.card ι) :
    letI : Algebra ℂ Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra
    ∃ e : Γ(Y, ⊤) ≃ₐ[ℂ] (ι → ℂ), ∀ i s, e s i = New.PointFn.evalSection (pts i) New.landsIn_top s := by
  let : Algebra ℂ Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra
  have : IsAffine Y := isAffine_of_isAffineHom f
  let ev (i : ι) : Γ(Y, ⊤) →ₐ[ℂ] ℂ :=
    { (New.PointFn.evalSection (pts i) New.landsIn_top).hom with
      commutes' c := by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ (pts i).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) c = c
        rw [← Scheme.Hom.comp_appTop_assoc, hpts i, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]; rfl }
  have hev_inj : Function.Injective ev := fun i j h ↦ hinj <|
    New.PointFn.point_eq_of_ofSection_eq (isAffineOpen_top Y) New.landsIn_top New.landsIn_top fun s ↦ by
      rw [New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_eq New.landsIn_top]; exact congrArg (fun g ↦ g s) h
  let evPi : Γ(Y, ⊤) →ₐ[ℂ] (ι → ℂ) := AlgHom.pi ev
  have hsurj : Function.Surjective evPi := fun v ↦ by
    classical
    have hmax (i : ι) : (RingHom.ker (ev i : Γ(Y, ⊤) →+* ℂ)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ _ c, (ev i).commutes c⟩
    have hcop : Pairwise (Function.onFun IsCoprime fun i ↦ RingHom.ker (ev i : Γ(Y, ⊤) →+* ℂ)) :=
      fun i j hne ↦ Ideal.isCoprime_of_isMaximal fun hker ↦ hne <| hev_inj <| AlgHom.ext fun x ↦ by
        dsimp only at hker
        have hmem : x - algebraMap ℂ Γ(Y, ⊤) (ev i x) ∈ RingHom.ker (ev j : Γ(Y, ⊤) →+* ℂ) := by
          rw [← hker, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem.symm
    let q := Ideal.quotientInfRingEquivPiQuotient (fun i ↦ RingHom.ker (ev i : Γ(Y, ⊤) →+* ℂ)) hcop
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.symm fun i ↦ Ideal.Quotient.mk _ (algebraMap ℂ _ (v i)))
    refine ⟨x, funext fun i ↦ ?_⟩
    have hq : Ideal.Quotient.mk (RingHom.ker (ev i : Γ(Y, ⊤) →+* ℂ)) x = Ideal.Quotient.mk _ (algebraMap ℂ _ (v i)) := by
      have h1 := congrFun (q.apply_symm_apply fun i ↦ Ideal.Quotient.mk _ (algebraMap ℂ _ (v i))) i; rwa [← hx] at h1
    have hmem := Ideal.Quotient.eq.mp hq
    rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem
  let φ : CommRingCat.of ℂ ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
  have hf_spec : f = Y.isoSpec.hom ≫ Spec.map φ := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hspec : Spec.map φ = Y.isoSpec.inv ≫ f := by rw [hf_spec, Iso.inv_hom_id_assoc]
  have : IsFinite (Spec.map φ) := (by rw [hspec]; infer_instance); have : Flat (Spec.map φ) := by rw [hspec]; infer_instance
  have : Module.Finite ℂ Γ(Y, ⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp inferInstance)
  have hfin_eq : Module.finrank ℂ Γ(Y, ⊤) = Module.finrank ℂ (ι → ℂ) := by
    have h1 : f.finrank (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = Module.finrank ℂ Γ(Y, ⊤) := by
      rw [hf_spec, Scheme.Hom.finrank_comp_left_of_isIso, show φ = CommRingCat.ofHom (algebraMap ℂ Γ(Y, ⊤)) from rfl,
        Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]; rfl
    exact h1.symm.trans ((hcard (IsLocalRing.closedPoint (CommRingCat.of ℂ))).trans (Module.finrank_pi ℂ).symm)
  exact ⟨AlgEquiv.ofBijective evPi
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := evPi.toLinearMap) hfin_eq).mpr hsurj, hsurj⟩, fun _ _ ↦ rfl⟩

end LocallyFreeCharpoly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  (X : RMConcreteFamily P he hn hr hr1 i ιO C)

/-- Existence of the glued characteristic-polynomial section `rmE0Section X k` over `L₀.opens k`. -/
theorem exists_rmE0Section (k : RMLevelIndex P e (r * r * n)) :
    ∃ E : Γ(X.U_ab.toScheme, ((levelCoordBundle C 0).pull X.U_ab.ι).opens k),
      ∀ (W : X.U_ab.toScheme.Opens) (hW : IsAffineOpen W) (hWle : W ≤ ((levelCoordBundle C 0).pull X.U_ab.ι).opens k)
        (_ : letI : Algebra Γ(X.U_ab.toScheme, W) Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ W) :=
            ((rmTwoTorsion X).structureMap.app W).hom.toAlgebra
          Module.Free Γ(X.U_ab.toScheme, W) Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ W)),
        letI : Algebra Γ(X.U_ab.toScheme, W) Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ W) :=
          ((rmTwoTorsion X).structureMap.app W).hom.toAlgebra
        letI : Module.Finite Γ(X.U_ab.toScheme, W) Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ W) :=
          RingHom.finite_algebraMap.mp ((rmTwoTorsion X).structureMap.finite_app W hW)
        X.U_ab.toScheme.presheaf.map (homOfLE hWle).op E =
          (Algebra.lmul Γ(X.U_ab.toScheme, W) Γ((rmTwoTorsion X).carrier, (rmTwoTorsion X).structureMap ⁻¹ᵁ W)
            ((rmTwoTorsion X).carrier.presheaf.map (homOfLE ((rmTwoTorsion X).structureMap.preimage_mono hWle)).op
              (rmTwoTorsionTheta4Section X k))).charpoly.coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F) :=
  exists_glued_charpoly_coeff (rmTwoTorsion X).structureMap (rmTwoTorsion_finrank X)
    (rmTwoTorsionTheta4Section X k) (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)

/-- Global section `E₀` of `L₀^{⊗ 4·2^g}` over the chart `L₀.opens k`. -/
def rmE0Section (k : RMLevelIndex P e (r * r * n)) :
    Γ(X.U_ab.toScheme, ((levelCoordBundle C 0).pull X.U_ab.ι).opens k) := Classical.choose (exists_rmE0Section X k)

/-- Point-function view of `rmE0Section X k` on `X.U_ab.toScheme`. -/
def rmE0PointFn (k : RMLevelIndex P e (r * r * n)) : New.PointFn X.U_ab.toScheme := New.PointFn.ofSection (rmE0Section X k)

private lemma rmTwoTorsion_lift_pt {Y : Over X.U_ab.toScheme} (w : Y ⟶ X.A_U) (hw : (2 : ℕ) • w = 0) :
    ∃ u : Y ⟶ (rmTwoTorsion X).toOver, u ≫ rmTwoTorsionι X = w := by
  let : IsCommMonObj (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := rmAbelianScheme_isCommMonObj X
  let := isFinite_rmNSMulHom X two_ne_zero; let := flat_rmNSMulHom X two_ne_zero
  let := locallyOfFinitePresentation_rmNSMulHom X two_ne_zero
  let f := AbelianScheme.toGrpFunctor.map (rmNSMulHom X 2)
  let e_ker := (FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso (limit.isLimit (parallelPair f 0))
  have he_ker : e_ker.inv.hom.hom ≫ rmTwoTorsionι X = (Limits.kernel.ι f).hom.hom :=
    congrArg (fun g ↦ g.hom.hom) ((FiniteFlatCommGroupScheme.isLimitOfKernelι f).conePointUniqueUpToIso_inv_comp
      (limit.isLimit (parallelPair f 0)) .zero)
  have h2 : (AbelianScheme.toOverHom (rmNSMulHom X 2) : X.A_U ⟶ X.A_U) = (2 : ℕ) • 𝟙 X.A_U :=
    (AbelianScheme.toOverHom_homMk (A := rmAbelianScheme X) (B := rmAbelianScheme X) ((2 : 𝓞 F) • 𝟙 X.A_U)
      (IsAddMonHom.zero_hom ((2 : 𝓞 F) • 𝟙 X.A_U)) (IsAddMonHom.add_hom ((2 : 𝓞 F) • 𝟙 X.A_U))).trans
      (Nat.cast_smul_eq_nsmul (𝓞 F) 2 (𝟙 X.A_U))
  let w' : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X := Over.homMk w.left w.w
  have hw' : w' ≫ f.hom.hom = toUnit Y ≫ MonObj.one := Over.OverMorphism.ext <|
    (show (w' ≫ f.hom.hom).left = (w ≫ ((2 : ℕ) • 𝟙 X.A_U)).left by
      rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom, congrArg Over.Hom.left h2]; rfl).trans <|
    congrArg Over.Hom.left (show w ≫ ((2 : ℕ) • 𝟙 X.A_U) = toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ X.A_U) by
      rw [AddMonObj.comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm)
  let u := TauCeti.GroupScheme.kernelLift (f := f) w' hw'
  exact ⟨u ≫ e_ker.inv.hom.hom, (Category.assoc u e_ker.inv.hom.hom (rmTwoTorsionι X)).trans <|
    (congrArg (fun k : (Limits.kernel f).X ⟶ (AbelianScheme.toGrpFunctor.obj (rmAbelianScheme X)).X ↦ u ≫ k) he_ker).trans <|
      (TauCeti.GroupScheme.kernelLift_ι w' hw').trans (Over.OverMorphism.ext rfl)⟩

private lemma etaU_hasCoords_L0' (τ : HilbertHalfSpace F) :
    ((levelCoordBundle C 0).pull X.U_ab.ι).IsHomogeneousCoords (X.ηU τ) (fun k ↦ rmLevelThetaCoord P e n r τ k 0) := by
  rw [← X.σ_pull 0, IsHomogeneousCoords.pull_iff, show X.ηU τ ≫ (X.σ 0).left = rmExpPt X τ 0 by
      have h := congrArg Over.Hom.left (X.σ_at 0 τ); rw [rmLevelLift_zero] at h; exact h,
    rmExpPt, (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv_apply]
  exact (X.u_theta τ).hasFieldCoords 0

/-- Complex evaluation of `rmE0PointFn X k` at every point `τ : HilbertHalfSpace F`. -/
theorem rmE0PointFn_eval_complex (τ : HilbertHalfSpace F) (k : RMLevelIndex P e (r * r * n))
    (htk : New.LandsIn (X.ηU τ) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k)) :
    rmE0PointFn X k (CommRingCat.of ℂ) (X.ηU τ) =
      rmAugE0 P e n r τ / rmLevelThetaCoord P e n r τ k 0 ^ (4 * 2 ^ Module.finrank ℚ F) := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι; let p₂ := (rmTwoTorsion X).structureMap
  let G_τ := pullback p₂ (X.ηU τ); let g := Module.finrank ℚ F
  obtain ⟨W, hW, hxW, hWk, hfree⟩ := exists_free_affineOpen p₂ (rmTwoTorsion_finrank X) (New.landsIn_iff_mem.mp htk)
  have htW : New.LandsIn (X.ηU τ) W := New.landsIn_iff_mem.mpr hxW
  have hle_k : ⊤ ≤ (pullback.fst p₂ (X.ηU τ)) ⁻¹ᵁ (p₂ ⁻¹ᵁ L₀.opens k) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]; exact (pullback.snd p₂ (X.ηU τ)).preimage_mono htk
  let φ_τ : Γ(G_τ, ⊤) := (pullback.fst p₂ (X.ηU τ)).appLE (p₂ ⁻¹ᵁ L₀.opens k) ⊤ hle_k (rmTwoTorsionTheta4Section X k)
  let : Algebra ℂ Γ(G_τ, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (pullback.snd p₂ (X.ηU τ)).appTop).hom.toAlgebra
  have hresW := Classical.choose_spec (exists_rmE0Section X k) W hW hWk hfree
  change X.U_ab.toScheme.presheaf.map (homOfLE hWk).op (rmE0Section X k) = _ at hresW
  obtain ⟨hfree_τ, hfin_τ, hcp_τ⟩ := pullback_charpoly_eq p₂ hW hfree
    ((rmTwoTorsion X).carrier.presheaf.map (homOfLE (p₂.preimage_mono hWk)).op (rmTwoTorsionTheta4Section X k)) (X.ηU τ) htW
  have : Module.Free ℂ Γ(G_τ, ⊤) := hfree_τ; have : Module.Finite ℂ Γ(G_τ, ⊤) := hfin_τ
  have hlhs : rmE0PointFn X k (CommRingCat.of ℂ) (X.ηU τ) =
      (Algebra.lmul ℂ Γ(G_τ, ⊤) φ_τ).charpoly.coeff (2 ^ (2 * g) - 2 ^ g) := by
    rw [rmE0PointFn, ← New.PointFn.ofSection_map (rmE0Section X k) (homOfLE hWk).op htW, New.PointFn.ofSection_eq htW,
      hresW, ← Polynomial.coeff_map, ← hcp_τ]
    exact congrArg (fun x ↦ (Algebra.lmul ℂ Γ(G_τ, ⊤) x).charpoly.coeff (2 ^ (2 * g) - 2 ^ g)) (by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE])
  rw [hlhs]
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  have hlift (δ : RMTwoTorsionIndex P) : ∃ y : Spec (.of ℂ) ⟶ (rmTwoTorsion X).carrier,
      y ≫ p₂ = X.ηU τ ∧ y ≫ (rmTwoTorsionι X).left = rmExpPt X τ (rmTwoTorsionLift P τ δ) := by
    let w := gbc.pointEquiv ((X.u τ).expMap (rmTwoTorsionLift P τ δ))
    obtain ⟨u, hu⟩ := rmTwoTorsion_lift_pt X w (by
      rw [← map_nsmul, ← map_nsmul, ((X.u τ).eq_zero_iff _).mp ((X.u_lattice τ).symm ▸ two_smul_rmTwoTorsionLift_mem P τ δ), map_zero])
    exact ⟨u.left, by simpa using u.w, congrArg Over.Hom.left hu⟩
  choose y hy_p hy_ι using hlift
  let pt (δ : RMTwoTorsionIndex P) : Spec (.of ℂ) ⟶ G_τ := pullback.lift (y δ) (𝟙 _) (by rw [Category.id_comp]; exact hy_p δ)
  have hpt_inj : Function.Injective pt := fun δ₁ δ₂ hpt ↦ by
    have hy_eq : y δ₁ = y δ₂ := by simpa only [pt, pullback.lift_fst] using congrArg (· ≫ pullback.fst p₂ (X.ηU τ)) hpt
    exact (rmTwoTorsionLift_sub_mem_iff P τ δ₁ δ₂).mp <| (X.u_lattice τ) ▸ ((X.u τ).eq_zero_iff _).mpr <| by
      rw [map_sub, sub_eq_zero]
      exact gbc.pointEquiv.injective (Over.OverMorphism.ext (by change rmExpPt X τ _ = rmExpPt X τ _; rw [← hy_ι δ₁, ← hy_ι δ₂, hy_eq]))
  have : IsFinite (pullback.snd p₂ (X.ηU τ)) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₂ (X.ηU τ)) inferInstance; have : Flat (pullback.snd p₂ (X.ηU τ)) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₂ (X.ηU τ)) inferInstance
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); classical
  have hcard : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * g) := by rw [← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P]
  obtain ⟨e_τ, he_τ⟩ := complex_fiber_equiv_pi (pullback.snd p₂ (X.ηU τ)) pt (fun _ ↦ pullback.lift_snd _ _ _) hpt_inj
    (fun s ↦ by rw [Scheme.Hom.finrank_pullback_snd p₂ (X.ηU τ) s, rmTwoTorsion_finrank X, hcard])
  have he_φ : e_τ φ_τ = fun δ ↦ rmTwoTorsionTheta4 P e n r τ δ / rmLevelThetaCoord P e n r τ k 0 ^ 4 := by
    ext δ; rw [he_τ, ← New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_appLE _ hle_k _ New.landsIn_top, pullback.lift_fst]
    exact rmTwoTorsionTheta4Section_eval_complex X τ δ (y δ) (hy_p δ) (hy_ι δ) k htk
  have hθk : rmLevelThetaCoord P e n r τ k 0 ≠ 0 := isUnit_iff_ne_zero.mp (((etaU_hasCoords_L0' X τ).landsIn_iff_isUnit k).mp htk)
  have hpow_le : 2 ^ g ≤ Fintype.card (RMTwoTorsionIndex P) := by rw [hcard]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← algEquiv_lmul_charpoly e_τ φ_τ, he_φ, charpoly_lmul_pi, ← hcard,
    prod_X_sub_C_div_const_coeff _ (pow_ne_zero 4 hθk) hpow_le, hcard, ← rmAugE0_eq_coeff_prod, ← pow_mul]

/-- `rmE0PointFn X` is a global section of `lineBundlePow L₀ (4 * 2 ^ g)` on `X.U_ab.toScheme`. -/
theorem rmE0PointFn_isSection :
    (lineBundlePow ((levelCoordBundle C 0).pull X.U_ab.ι) (4 * 2 ^ Module.finrank ℚ F)).IsSection (rmE0PointFn X) := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι; let m := 4 * 2 ^ Module.finrank ℚ F
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1; isReduced_of_isOpenImmersion X.U_ab.ι
  have hsep : New.IsSeparatingFamily (fun _ : Unit ↦ X.ηU X.τ₀) := ⟨inferInstance, X.τ₀_dense⟩
  refine ⟨fun k ↦ New.PointFn.isRegularOn_ofSection (rmE0Section X k), fun k₁ k₂ A t h₁ h₂ ↦ ?_⟩
  refine hsep.pointFn_ext ((New.PointFn.isRegularOn_ofSection _).mono inf_le_left)
    ((((lineBundlePow L₀ m).regular k₁ k₂).mul (New.PointFn.isRegularOn_ofSection _)).mono (le_inf le_rfl inf_le_right))
    (fun _ hlands ↦ ?_) A t (New.landsIn_inf.mpr ⟨h₁, h₂⟩)
  obtain ⟨hk₁, hk₂⟩ := New.landsIn_inf.mp hlands
  have hθ₁ : rmLevelThetaCoord P e n r X.τ₀ k₁ 0 ≠ 0 := isUnit_iff_ne_zero.mp (((etaU_hasCoords_L0' X X.τ₀).landsIn_iff_isUnit k₁).mp hk₁)
  have hθ₂ : rmLevelThetaCoord P e n r X.τ₀ k₂ 0 ≠ 0 := isUnit_iff_ne_zero.mp (((etaU_hasCoords_L0' X X.τ₀).landsIn_iff_isUnit k₂).mp hk₂)
  change rmE0PointFn X k₁ (CommRingCat.of ℂ) (X.ηU X.τ₀) =
    L₀.transition k₁ k₂ (CommRingCat.of ℂ) (X.ηU X.τ₀) ^ m * rmE0PointFn X k₂ (CommRingCat.of ℂ) (X.ηU X.τ₀)
  rw [rmE0PointFn_eval_complex X X.τ₀ k₁ hk₁, rmE0PointFn_eval_complex X X.τ₀ k₂ hk₂,
    (etaU_hasCoords_L0' X X.τ₀).transition_eq_mul_inverse hθ₁.isUnit k₂, Ring.inverse_eq_inv', mul_pow, inv_pow]
  dsimp only [m]; field_simp [hθ₁, hθ₂]

end Lib.HilbertModularForms.Geometry.Engine
