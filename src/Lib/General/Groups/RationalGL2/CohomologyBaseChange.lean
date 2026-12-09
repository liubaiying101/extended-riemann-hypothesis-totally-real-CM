module

public import Lib.General.Groups.RationalGL2.CochainsBaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Flat base change, Universal Coefficient Theorem, and direct sums for rational cohomology

This module proves the cohomology base-change and direct-sum theorems built on top of the
cochain-level maps in `CochainsBaseChange`:

* Naturality of `gl2CohomologyBaseChangeMap` and `borelCohomologyBaseChangeMap`.
* Flat base change (`gl2Cohomology_flatBaseChange`, `borelCohomology_flatBaseChange`).
* Universal Coefficient Theorem for `ℤ → ZMod p` (`gl2CohomologyBaseChangeMap_zmod_injective`,
  `gl2CohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton`,
  `borelCohomology_uct_injective`, `borelCohomology_uct_equiv_of_succ_subsingleton`).
* Commutation of Hochschild cohomology with arbitrary internal direct sums
  (`cohomology_directSum_equiv`, `gl2Cohomology_subsingleton_of_isInternal`,
  `borelCohomology_subsingleton_of_isInternal`).
* Vanishing of a finitely generated `ℤ`-module whose mod-`p` reductions vanish for all primes `p`
  (`subsingleton_of_forall_zmod_tensor_subsingleton`).
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace RationalGL2

universe u

section NaturalityAndFlatBaseChange
open TauCeti.Comodule.Cohomology
open HomologicalComplex (homologyMap homologyπ_naturality cyclesMap cyclesMap_i)
variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
private lemma d_iCycles_zero {C : CochainComplex (ModuleCat.{u} R) ℕ} (i : ℕ) (z : C.cycles i) : (C.d i (i + 1)).hom ((C.iCycles i).hom z) = 0 := congr(ModuleCat.Hom.hom $(C.iCycles_d i (i + 1)) z)
private lemma iCycles_toCycles {C : CochainComplex (ModuleCat.{u} R) ℕ} (p i : ℕ) (x : C.X p) : (C.iCycles i).hom ((C.toCycles p i).hom x) = (C.d p i).hom x := congr(ModuleCat.Hom.hom $(C.toCycles_i p i) x)
private lemma homologyπ_toCycles {C : CochainComplex (ModuleCat.{u} R) ℕ} (p i : ℕ) (x : C.X p) : (C.homologyπ i).hom ((C.toCycles p i).hom x) = 0 := congr(ModuleCat.Hom.hom $(C.toCycles_comp_homologyπ p i) x)
private lemma d_eqToHom {C : CochainComplex (ModuleCat.{u} R) ℕ} {k m n : ℕ} (h : k = m) (x : C.X k) : (C.d k n).hom x = (C.d m n).hom ((eqToHom (congrArg C.X h)).hom x) := by subst h; rfl
private lemma homologyπ_eq_zero_iff {K : CochainComplex (ModuleCat.{u} R) ℕ} {i : ℕ} (z : K.cycles i) :
    (K.homologyπ i).hom z = 0 ↔ ∃ w : K.X ((ComplexShape.up ℕ).prev i), (K.d ((ComplexShape.up ℕ).prev i) i).hom w = (K.iCycles i).hom z := by
  have h1 : (K.sc i).moduleCatHomologyIso.hom.hom ((K.homologyπ i).hom z) = (K.sc i).moduleCatLeftHomologyData.π.hom ((K.sc i).moduleCatCyclesIso.hom.hom z) := congr(ModuleCat.Hom.hom $((K.sc i).π_moduleCatCyclesIso_hom) z)
  have hi : ((K.sc i).moduleCatCyclesIso.hom.hom z).1 = (K.iCycles i).hom z := congr(ModuleCat.Hom.hom $((K.sc i).moduleCatCyclesIso_hom_i) z)
  rw [← ((ModuleCat.mono_iff_injective (K.sc i).moduleCatHomologyIso.hom).mp inferInstance).eq_iff, map_zero, h1]; change (LinearMap.range (K.sc i).moduleCatToCycles).mkQ _ = 0 ↔ _; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (congrArg Subtype.val hw).trans hi⟩, fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext (hw.trans hi.symm)⟩⟩
private lemma hφ_prev {C : CochainComplex (ModuleCat.{u} R) ℕ} {D : CochainComplex (ModuleCat.{u} S) ℕ} (φ : ∀ n, (S ⊗[R] C.X n) →ₗ[S] D.X n)
    (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange S) (i : ℕ) :
    (D.d ((ComplexShape.up ℕ).prev i) i).hom ∘ₗ φ ((ComplexShape.up ℕ).prev i) = φ i ∘ₗ (C.d ((ComplexShape.up ℕ).prev i) i).hom.baseChange S := by
  cases i with | zero => rw [D.shape _ 0 (by simp), C.shape _ 0 (by simp)]; ext; simp | succ k => rw [show (ComplexShape.up ℕ).prev (k + 1) = k by simp]; exact hφ k
private lemma baseChange_lhom_ext' {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B] {f g : (S ⊗[R] A) →ₗ[S] B} (h : ∀ s a, f (s ⊗ₜ[R] a) = g (s ⊗ₜ[R] a)) : f = g := by
  let _ : Module R B := Module.compHom B (algebraMap R S); let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl; exact TensorProduct.AlgebraTensorModule.ext h
private lemma homologyBaseChange_tmul {C : CochainComplex (ModuleCat.{u} R) ℕ} {D : CochainComplex (ModuleCat.{u} S) ℕ}
    (φ : ∀ n, (S ⊗[R] C.X n) →ₗ[S] D.X n) (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange S) (i : ℕ) (s : S) (z : C.cycles i) :
    homologyBaseChangeOfCochains S φ hφ i (s ⊗ₜ[R] (C.homologyπ i).hom z) =
      s • (D.homologyπ i).hom (D.cyclesMk (φ i (1 ⊗ₜ[R] (C.iCycles i).hom z)) (i + 1) (by simp) (by simpa [d_iCycles_zero i z] using LinearMap.congr_fun (hφ i) (1 ⊗ₜ[R] (C.iCycles i).hom z))) := by
  let _ : Module R (D.homology i) := Module.compHom (D.homology i) (algebraMap R S); let _ : IsScalarTower R S (D.homology i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [homologyBaseChangeOfCochains]; rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]; change s • (_ : D.homology i) = _; congr 1; erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.π_descHomology]; rfl
private lemma homologyBaseChange_nat {C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℕ} {D₁ D₂ : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : C₁ ⟶ C₂) (g : D₁ ⟶ D₂) (φ₁ φ₂ hφ₁ hφ₂) (hcomm : ∀ n, (g.f n).hom ∘ₗ φ₁ n = φ₂ n ∘ₗ (f.f n).hom.baseChange S) (i : ℕ) :
    homologyBaseChangeOfCochains S φ₂ hφ₂ i ∘ₗ (homologyMap f i).hom.baseChange S = (homologyMap g i).hom ∘ₗ homologyBaseChangeOfCochains S φ₁ hφ₁ i := by
  refine baseChange_lhom_ext' S fun s x ↦ ?_; obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C₁.homologyπ i)).mp inferInstance x
  have hfπ : (homologyMap f i).hom ((C₁.homologyπ i).hom z) = (C₂.homologyπ i).hom ((cyclesMap f i).hom z) := congr(ModuleCat.Hom.hom $(homologyπ_naturality f i) z)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]; rw [hfπ, homologyBaseChange_tmul, homologyBaseChange_tmul, map_smul]
  let c₁ := D₁.cyclesMk (φ₁ i (1 ⊗ₜ[R] (C₁.iCycles i).hom z)) (i + 1) (by simp) (by simpa [d_iCycles_zero i z] using LinearMap.congr_fun (hφ₁ i) (1 ⊗ₜ[R] (C₁.iCycles i).hom z))
  have hgπ : (homologyMap g i).hom ((D₁.homologyπ i).hom c₁) = (D₂.homologyπ i).hom ((cyclesMap g i).hom c₁) := congr(ModuleCat.Hom.hom $(homologyπ_naturality g i) c₁)
  change s • (D₂.homologyπ i).hom _ = s • (homologyMap g i).hom ((D₁.homologyπ i).hom c₁); rw [hgπ]; congr 2; apply (ModuleCat.mono_iff_injective (D₂.iCycles i)).mp inferInstance
  have hfi : (C₂.iCycles i).hom ((cyclesMap f i).hom z) = (f.f i).hom ((C₁.iCycles i).hom z) := congr(ModuleCat.Hom.hom $(cyclesMap_i f i) z)
  have hgi : (D₂.iCycles i).hom ((cyclesMap g i).hom c₁) = (g.f i).hom ((D₁.iCycles i).hom c₁) := congr(ModuleCat.Hom.hom $(cyclesMap_i g i) c₁)
  erw [D₂.i_cyclesMk, hgi, D₁.i_cyclesMk, hfi]; simpa [LinearMap.comp_apply, LinearMap.baseChange_tmul] using (LinearMap.congr_fun (hcomm i) (1 ⊗ₜ[R] (C₁.iCycles i).hom z)).symm
private lemma cochainsCorestrict_comm {H : Type u} [Ring H] [Bialgebra R H] {H' : Type u} [Ring H'] [Bialgebra S H'] (iso : (S ⊗[R] H) →ₐc[S] H') {M N : TauCeti.ComoduleCat.{u, u, u} R H} (f : M ⟶ N)
    {M' N' : TauCeti.ComoduleCat.{u, u, u} S H'} (ψM : (S ⊗[R] M) →ₗ[S] M') (ψN : (S ⊗[R] N) →ₗ[S] N') (f' : M' ⟶ N') (hf' : f'.toLinearMap ∘ₗ ψM = ψN ∘ₗ f.toLinearMap.baseChange S) (n : ℕ) :
    letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) := TauCeti.Comodule.baseChange S; letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] N) := TauCeti.Comodule.baseChange S
    cochainsMap f' n ∘ₗ (cochainsCorestrictMap S iso ψM n ∘ₗ (cochainsBaseChangeEquiv S H M n).toLinearMap) = (cochainsCorestrictMap S iso ψN n ∘ₗ (cochainsBaseChangeEquiv S H N n).toLinearMap) ∘ₗ (cochainsMap f n).baseChange S := by
  let _ : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) := TauCeti.Comodule.baseChange S; let _ : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] N) := TauCeti.Comodule.baseChange S
  induction n with | zero => rw [cochainsMap_zero, cochainsMap_zero]; exact hf' | succ n ih =>
    refine baseChange_lhom_ext' S fun s z ↦ ?_; induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at ha hb ⊢; rw [ha, hb]
    | tmul x h => have hih := LinearMap.congr_fun ih (s ⊗ₜ[R] x); simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, cochainsMap_succ, LinearMap.rTensor_tmul, cochainsBaseChangeEquiv, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, cochainsCorestrictMap, TensorProduct.map_tmul] at hih ⊢; rw [hih]
private lemma homologyBaseChange_bijective_of_flat [Module.Flat R S] {C : CochainComplex (ModuleCat.{u} R) ℕ} {D : CochainComplex (ModuleCat.{u} S) ℕ}
    (φ : ∀ n, (S ⊗[R] C.X n) →ₗ[S] D.X n) (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange S) (hbij : ∀ n, Function.Bijective (φ n)) (i : ℕ) : Function.Bijective (homologyBaseChangeOfCochains S φ hφ i) := by
  have hlπ : ∀ (w : S ⊗[R] C.cycles i) (hw : (D.d i (i + 1)).hom (φ i ((C.iCycles i).hom.lTensor S w)) = 0),
      homologyBaseChangeOfCochains S φ hφ i ((C.homologyπ i).hom.lTensor S w) = (D.homologyπ i).hom (D.cyclesMk (φ i ((C.iCycles i).hom.lTensor S w)) (i + 1) (by simp) hw) := by
    have hda : ∀ u : S ⊗[R] C.cycles i, (D.d i (i + 1)).hom (φ i ((C.iCycles i).hom.lTensor S u)) = 0 := fun u ↦ by
      have hu : (C.d i (i + 1)).hom.baseChange S ((C.iCycles i).hom.lTensor S u) = 0 := by induction u using TensorProduct.inductionOn with | tmul s z => simp [d_iCycles_zero i z] | add _ _ hx hy => simp [hx, hy]
      simpa [hu] using LinearMap.congr_fun (hφ i) ((C.iCycles i).hom.lTensor S u)
    intro w hw; induction w using TensorProduct.inductionOn with
    | tmul s z => simp only [LinearMap.lTensor_tmul]; rw [homologyBaseChange_tmul, ← map_smul]; congr 1; apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance; erw [map_smul, D.i_cyclesMk, D.i_cyclesMk, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, map_add, ha (hda a), hb (hda b), ← map_add]; congr 1; apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance; erw [map_add, D.i_cyclesMk, D.i_cyclesMk, D.i_cyclesMk, map_add, map_add]
  have hinj_i : Function.Injective ((C.iCycles i).hom.lTensor S) := Module.Flat.lTensor_preserves_injective_linearMap _ ((ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance)
  constructor
  · rw [injective_iff_map_eq_zero]; intro v hv; obtain ⟨w, rfl⟩ := (LinearMap.lTensor_surjective S ((ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance)) v
    have hw_d : (D.d i (i + 1)).hom (φ i ((C.iCycles i).hom.lTensor S w)) = 0 := by
      have h0 : ((C.d i (i + 1)).hom.lTensor S) ((C.iCycles i).hom.lTensor S w) = 0 := by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, show (C.d i (i + 1)).hom ∘ₗ (C.iCycles i).hom = 0 from LinearMap.ext (d_iCycles_zero i), LinearMap.lTensor_zero, LinearMap.zero_apply]
      have h := LinearMap.congr_fun (hφ i) ((C.iCycles i).hom.lTensor S w); change _ = φ (i + 1) (((C.d i (i + 1)).hom.lTensor S) _) at h; rw [h0, map_zero] at h; exact h
    rw [hlπ w hw_d, homologyπ_eq_zero_iff] at hv; erw [D.i_cyclesMk] at hv; obtain ⟨yD, hyD⟩ := hv; obtain ⟨u, hu⟩ := (hbij ((ComplexShape.up ℕ).prev i)).2 yD
    have hcu : (C.iCycles i).hom.lTensor S ((C.toCycles _ i).hom.lTensor S u) = (C.iCycles i).hom.lTensor S w := (hbij i).1 (by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, show (C.iCycles i).hom ∘ₗ (C.toCycles _ i).hom = (C.d _ i).hom from LinearMap.ext (iCycles_toCycles _ i)]; change φ i ((C.d _ i).hom.baseChange S u) = _; rw [← LinearMap.comp_apply, ← hφ_prev S φ hφ i, LinearMap.comp_apply, hu, hyD])
    rw [← hinj_i hcu, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, show (C.homologyπ i).hom ∘ₗ (C.toCycles _ i).hom = 0 from LinearMap.ext (homologyπ_toCycles _ i), LinearMap.lTensor_zero, LinearMap.zero_apply]
  · intro y; obtain ⟨zD, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance y; obtain ⟨u, hu⟩ := (hbij i).2 ((D.iCycles i).hom zD)
    have hu_ker : ((C.d i (i + 1)).hom.lTensor S) u = 0 := (hbij (i + 1)).1 (by rw [map_zero]; change (φ (i + 1) ∘ₗ (C.d i (i + 1)).hom.baseChange S) u = _; rw [← hφ i, LinearMap.comp_apply, hu, d_iCycles_zero i zD])
    have hex : Function.Exact (C.iCycles i).hom (C.d i (i + 1)).hom := fun x ↦ ⟨fun hx ↦ ⟨C.cyclesMk x (i + 1) (by simp) hx, C.i_cyclesMk x (i + 1) (by simp) hx⟩, fun ⟨z, hz⟩ ↦ hz ▸ d_iCycles_zero i z⟩
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact S hex u).mp hu_ker; refine ⟨(C.homologyπ i).hom.lTensor S w, ?_⟩; rw [hlπ w (by rw [hw, hu]; exact d_iCycles_zero i zD)]; congr 1
    apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance; exact (D.i_cyclesMk (i := i) _ (i + 1) (by simp) _).trans ((congrArg (φ i) hw).trans hu)
private lemma cochainsCorestrict_bij {H : Type u} [Ring H] [Bialgebra R H] {H' : Type u} [Ring H'] [Bialgebra S H'] (iso : (S ⊗[R] H) →ₐc[S] H') (hiso : Function.Bijective iso.toLinearMap) (M : TauCeti.ComoduleCat.{u, u, u} R H) (M' : TauCeti.ComoduleCat.{u, u, u} S H') (n : ℕ) :
    letI : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
    ∀ (ψ : (S ⊗[R] M) →ₗ[S] M'), Function.Bijective ψ → Function.Bijective (cochainsCorestrictMap S iso ψ n ∘ₗ (cochainsBaseChangeEquiv S H M n).toLinearMap) := by
  let _ : TauCeti.Comodule S (S ⊗[R] H) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
  intro ψ hψ; rw [LinearMap.coe_comp, LinearEquiv.coe_coe]; refine Function.Bijective.comp ?_ (cochainsBaseChangeEquiv S H M n).bijective
  induction n with | zero => exact hψ | succ _ ih => exact (TensorProduct.congr (LinearEquiv.ofBijective _ ih) (LinearEquiv.ofBijective _ hiso)).bijective
private lemma commHopfIso_bij {A B : _root_.CommHopfAlgCat S} (e : A ≅ B) : Function.Bijective e.hom.hom.toLinearMap :=
  ⟨fun a b h ↦ (congrArg (fun f : A ⟶ A ↦ f.hom a) e.hom_inv_id).symm.trans ((congrArg e.inv.hom h).trans (congrArg (fun f : A ⟶ A ↦ f.hom b) e.hom_inv_id)), fun b ↦ ⟨e.inv.hom b, congrArg (fun f : B ⟶ B ↦ f.hom b) e.inv_hom_id⟩⟩

/-- Naturality of `gl2CohomologyBaseChangeMap` with respect to `GL₂`-module morphisms. -/
theorem gl2CohomologyBaseChangeMap_naturality {V W : GL2Mod R} (f : V ⟶ W) (i : ℕ) :
    gl2CohomologyBaseChangeMap S W i ∘ₗ ((gl2CohomologyFunctor R i).map f).hom.baseChange S =
      ((gl2CohomologyFunctor S i).map (gl2BaseChangeMap S f)).hom ∘ₗ
        gl2CohomologyBaseChangeMap S V i := by
  dsimp only [gl2CohomologyBaseChangeMap]; refine homologyBaseChange_nat S _ _ _ _ _ _ (fun n ↦ ?_) i
  have hc := cochainsCorestrict_comm S (ogl2BaseChangeIso S).hom.hom f { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (gl2BaseChangeMap S f) (baseChange_lhom_ext' S fun _ _ ↦ by simp [gl2BaseChangeMap, LinearMap.baseChange_tmul]; rfl) n
  erw [cochainComplexMap_f, cochainComplexMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]; exact hc

/-- Naturality of `borelCohomologyBaseChangeMap` with respect to `B`-module morphisms. -/
theorem borelCohomologyBaseChangeMap_naturality {M N : BMod R} (f : M ⟶ N) (i : ℕ) :
    borelCohomologyBaseChangeMap S N i ∘ₗ ((borelCohomologyFunctor R i).map f).hom.baseChange S =
      ((borelCohomologyFunctor S i).map (borelBaseChangeMap S f)).hom ∘ₗ
        borelCohomologyBaseChangeMap S M i := by
  dsimp only [borelCohomologyBaseChangeMap]; refine homologyBaseChange_nat S _ _ _ _ _ _ (fun n ↦ ?_) i
  have hc := cochainsCorestrict_comm S (obBaseChangeIso S).hom.hom f { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (borelBaseChangeMap S f) (baseChange_lhom_ext' S fun _ _ ↦ by simp [borelBaseChangeMap, LinearMap.baseChange_tmul]; rfl) n
  erw [cochainComplexMap_f, cochainComplexMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]; exact hc

/-- Flat base change for `GL₂`-cohomology: `gl2CohomologyBaseChangeMap` is bijective when `S` is
flat over `R`. -/
theorem gl2CohomologyBaseChangeMap_bijective_of_flat [Module.Flat R S] (V : GL2Mod R) (i : ℕ) :
    Function.Bijective (gl2CohomologyBaseChangeMap S V i) := by
  dsimp only [gl2CohomologyBaseChangeMap]; refine homologyBaseChange_bijective_of_flat S _ _ (fun n ↦ ?_) i
  exact cochainsCorestrict_bij S (ogl2BaseChangeIso S).hom.hom (commHopfIso_bij S (ogl2BaseChangeIso S)) V (gl2BaseChange S V) n _ Function.bijective_id

/-- Flat base change for `GL₂`-cohomology: `S ⊗[R] Hⁱ(GL₂, V) ≃ₗ[S] Hⁱ(GL₂_S, V_S)`. -/
theorem gl2Cohomology_flatBaseChange [Module.Flat R S] (V : GL2Mod R) (i : ℕ) :
    Nonempty ((S ⊗[R] gl2Cohomology R V i) ≃ₗ[S] gl2Cohomology S (gl2BaseChange S V) i) :=
  ⟨LinearEquiv.ofBijective (gl2CohomologyBaseChangeMap S V i) (gl2CohomologyBaseChangeMap_bijective_of_flat S V i)⟩

/-- Flat base change for `B`-cohomology: `borelCohomologyBaseChangeMap` is bijective when `S` is
flat over `R`. -/
theorem borelCohomologyBaseChangeMap_bijective_of_flat [Module.Flat R S] (M : BMod R) (i : ℕ) :
    Function.Bijective (borelCohomologyBaseChangeMap S M i) := by
  dsimp only [borelCohomologyBaseChangeMap]; refine homologyBaseChange_bijective_of_flat S _ _ (fun n ↦ ?_) i
  exact cochainsCorestrict_bij S (obBaseChangeIso S).hom.hom (commHopfIso_bij S (obBaseChangeIso S)) M (borelBaseChange S M) n _ Function.bijective_id

/-- Flat base change for `B`-cohomology: `S ⊗[R] Hⁱ(B, M) ≃ₗ[S] Hⁱ(B_S, M_S)`. -/
theorem borelCohomology_flatBaseChange [Module.Flat R S] (M : BMod R) (i : ℕ) :
    Nonempty ((S ⊗[R] borelCohomology R M i) ≃ₗ[S] borelCohomology S (borelBaseChange S M) i) :=
  ⟨LinearEquiv.ofBijective (borelCohomologyBaseChangeMap S M i) (borelCohomologyBaseChangeMap_bijective_of_flat S M i)⟩

end NaturalityAndFlatBaseChange

section UCTAndDirectSums
open TauCeti.Comodule.Cohomology
open HomologicalComplex (homologyπ_naturality cyclesMap cyclesMap_i)
private lemma zmod_tensor_eq_one_tmul {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [instA : Module ℤ A] {m : Module ℤ (ZMod p)} (x : ZMod p ⊗[ℤ] A) : ∃ a : A, x = 1 ⊗ₜ[ℤ] a := by
  have hm : m = AddCommGroup.toIntModule (ZMod p) := Subsingleton.elim _ _; have hA : instA = AddCommGroup.toIntModule A := Subsingleton.elim _ _; subst hm hA
  induction x using TensorProduct.inductionOn with
  | tmul c a => refine ⟨(c.val : ℤ) • a, ?_⟩; rw [← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
  | add _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩
private lemma zmod_one_tmul_eq_zero_iff {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [instA : Module ℤ A] {m : Module ℤ (ZMod p)} (a : A) : (1 : ZMod p) ⊗ₜ[ℤ] a = 0 ↔ ∃ b : A, (p : ℤ) • b = a := by
  have hm : m = AddCommGroup.toIntModule (ZMod p) := Subsingleton.elim _ _; have hA : instA = AddCommGroup.toIntModule A := Subsingleton.elim _ _; subst hm hA; constructor
  · intro h; let S : Submodule ℤ A := LinearMap.range ((p : ℤ) • (LinearMap.id : A →ₗ[ℤ] A))
    let g : ℤ →+ (A →ₗ[ℤ] A ⧸ S) := ⟨⟨fun n ↦ S.mkQ.comp (n • LinearMap.id), by ext x; simp⟩, fun m n ↦ by ext x; simp⟩
    have hg : g p = 0 := by ext x; simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
    let ψ : (ZMod p ⊗[ℤ] A) →ₗ[ℤ] (A ⧸ S) := TensorProduct.lift (ZMod.lift p ⟨g, hg⟩).toIntLinearMap
    have hq : ψ (1 ⊗ₜ[ℤ] a) = S.mkQ a := by dsimp only [ψ]; erw [TensorProduct.lift.tmul]; change (ZMod.lift p ⟨g, hg⟩ (1 : ZMod p)) a = S.mkQ a; rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by norm_num, ZMod.lift_coe]; simp [g]
    rw [h, map_zero, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.mk_eq_zero] at hq; exact hq
  · rintro ⟨b, rfl⟩; rw [← TensorProduct.smul_tmul (R := ℤ), show (p : ℤ) • (1 : ZMod p) = 0 by simp, TensorProduct.zero_tmul]
private lemma flat_int_smul_prime_inj {A : Type*} [AddCommGroup A] [Module.Flat ℤ A] (p : ℕ) [Fact p.Prime] : Function.Injective fun a : A ↦ (p : ℤ) • a := by
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := A) _ (fun x y hxy ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hxy : Function.Injective ((p : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
  intro a b hab; dsimp only at hab; exact by simpa using congrArg (TensorProduct.lid ℤ A) (h2 (show ((p : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).rTensor A (1 ⊗ₜ[ℤ] a) = ((p : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).rTensor A (1 ⊗ₜ[ℤ] b) by simp only [LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]; rw [← show (p : ℤ) • (1 : ℤ) = (p : ℤ) from by simp, TensorProduct.smul_tmul, hab, ← TensorProduct.smul_tmul]))
private lemma cochains_smul_prime_inj {R : Type} [CommRing R] {H : Type} [Ring H] [Bialgebra R H] (M : TauCeti.ComoduleCat.{0, 0, 0} R H) (hH : Module.Flat R H) (p : ℕ) (hM : Function.Injective fun x : M ↦ (p : ℤ) • x) (n : ℕ) : Function.Injective fun x : cochains R H M n ↦ (p : ℤ) • x := by
  induction n with | zero => exact hM | succ n ih =>
    let f : cochains R H M (n + 1) →ₗ[R] _ := LinearMap.rTensor H ((p : ℤ) • (LinearMap.id : cochains R H M n →ₗ[R] _))
    have hmap : ∀ u, f u = (p : ℤ) • u := fun u ↦ by induction u using TensorProduct.inductionOn with | tmul x y => simp [f, TensorProduct.smul_tmul'] | add x y hx hy => rw [map_add, smul_add, hx, hy]
    intro a b hab; exact Module.Flat.rTensor_preserves_injective_linearMap _ ih (by dsimp only at hab; rw [hmap, hmap, hab])
private lemma homologyBaseChange_zmod_inj {p : ℕ} [Fact p.Prime] {C : CochainComplex (ModuleCat.{0} ℤ) ℕ} {D : CochainComplex (ModuleCat.{0} (ZMod p)) ℕ}
    (φ : ∀ n, (ZMod p ⊗[ℤ] C.X n) →ₗ[ZMod p] D.X n) (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange (ZMod p))
    (hbij : ∀ n, Function.Bijective (φ n)) (htf : ∀ n, Function.Injective fun x : C.X n ↦ (p : ℤ) • x) (i : ℕ) : Function.Injective (homologyBaseChangeOfCochains (ZMod p) φ hφ i) := by
  rw [injective_iff_map_eq_zero]; intro v hv; obtain ⟨h, rfl⟩ := zmod_tensor_eq_one_tmul v; obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance h
  rw [homologyBaseChange_tmul, one_smul, homologyπ_eq_zero_iff] at hv; erw [D.i_cyclesMk] at hv; obtain ⟨yD, hyD⟩ := hv; let q := (ComplexShape.up ℕ).prev i
  obtain ⟨u, hu⟩ := (hbij q).2 yD; obtain ⟨w, rfl⟩ := zmod_tensor_eq_one_tmul u
  have hxw : (1 : ZMod p) ⊗ₜ[ℤ] ((C.iCycles i).hom z - (C.d q i).hom w) = 0 := (hbij i).1 (by rw [map_zero, TensorProduct.tmul_sub, map_sub, sub_eq_zero, ← hyD, ← hu]; have hp := LinearMap.congr_fun (hφ_prev (ZMod p) φ hφ i) (1 ⊗ₜ[ℤ] w); simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at hp; exact hp)
  obtain ⟨y, hy⟩ := (zmod_one_tmul_eq_zero_iff _).mp hxw; let z' : C.cycles i := C.cyclesMk y (i + 1) (by simp) (htf (i + 1) (by change (p : ℤ) • (C.d i (i + 1)).hom y = (p : ℤ) • 0; rw [← map_zsmul, hy, map_sub, d_iCycles_zero i z, ← iCycles_toCycles q i, d_iCycles_zero i _, sub_zero]; exact (zsmul_zero (p : ℤ)).symm))
  have hz : (p : ℤ) • z' = z - (C.toCycles q i).hom w := (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance (by change (C.iCycles i).hom ((p : ℤ) • z') = (C.iCycles i).hom _; rw [map_zsmul, map_sub]; erw [C.i_cyclesMk]; rw [iCycles_toCycles q i]; exact hy)
  rw [show (C.homologyπ i).hom z = (p : ℤ) • (C.homologyπ i).hom z' by rw [← map_zsmul, hz, map_sub, homologyπ_toCycles q i, sub_zero]]; exact (zmod_one_tmul_eq_zero_iff _).mpr ⟨_, rfl⟩
private lemma homologyBaseChange_zmod_surj {p : ℕ} [Fact p.Prime] {C : CochainComplex (ModuleCat.{0} ℤ) ℕ} {D : CochainComplex (ModuleCat.{0} (ZMod p)) ℕ}
    (φ : ∀ n, (ZMod p ⊗[ℤ] C.X n) →ₗ[ZMod p] D.X n) (hφ : ∀ n, (D.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ (C.d n (n + 1)).hom.baseChange (ZMod p))
    (hbij : ∀ n, Function.Bijective (φ n)) (htf : ∀ n, Function.Injective fun x : C.X n ↦ (p : ℤ) • x) {i : ℕ} (hsucc : Subsingleton (C.homology (i + 1))) : Function.Surjective (homologyBaseChangeOfCochains (ZMod p) φ hφ i) := by
  intro yD; obtain ⟨zD, rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ i)).mp inferInstance yD; obtain ⟨u, hu⟩ := (hbij i).2 ((D.iCycles i).hom zD); obtain ⟨c, rfl⟩ := zmod_tensor_eq_one_tmul u
  have hcd : (1 : ZMod p) ⊗ₜ[ℤ] (C.d i (i + 1)).hom c = 0 := (hbij (i + 1)).1 (by rw [map_zero]; simpa [LinearMap.comp_apply, LinearMap.baseChange_tmul, hu, d_iCycles_zero i zD] using (LinearMap.congr_fun (hφ i) (1 ⊗ₜ[ℤ] c)).symm)
  obtain ⟨v, hv⟩ := (zmod_one_tmul_eq_zero_iff _).mp hcd
  have hvd : (C.d (i + 1) (i + 2)).hom v = 0 := htf (i + 2) (by have hdd : (C.d (i + 1) (i + 2)).hom ((C.d i (i + 1)).hom c) = 0 := congr(ModuleCat.Hom.hom $(C.d_comp_d i (i + 1) (i + 2)) c); change (p : ℤ) • (C.d (i + 1) (i + 2)).hom v = (p : ℤ) • 0; rw [← map_zsmul, hv, hdd]; exact (zsmul_zero (p : ℤ)).symm)
  have hzv : (C.homologyπ (i + 1)).hom (C.cyclesMk v (i + 2) (by simp) hvd) = 0 := Subsingleton.elim _ _; have hmkv : (C.iCycles (i + 1)).hom (C.cyclesMk v (i + 2) (by simp) hvd) = v := C.i_cyclesMk _ _ _ _
  rw [homologyπ_eq_zero_iff, hmkv] at hzv; obtain ⟨b0, hb0⟩ := hzv; have hp0 : (ComplexShape.up ℕ).prev (i + 1) = i := by simp;
  let b : C.X i := (eqToHom (congrArg C.X hp0)).hom b0; have hc' : (C.d i (i + 1)).hom (c - (p : ℤ) • b) = 0 := by rw [map_sub, map_zsmul, ← d_eqToHom hp0 b0, hb0, hv, sub_self]
  refine ⟨1 ⊗ₜ[ℤ] (C.homologyπ i).hom (C.cyclesMk (c - (p : ℤ) • b) (i + 1) (by simp) hc'), ?_⟩; rw [homologyBaseChange_tmul, one_smul]; congr 1; apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
  refine (D.i_cyclesMk (i := i) _ (i + 1) (by simp) _).trans ?_; have hi : (C.iCycles i).hom (C.cyclesMk (c - (p : ℤ) • b) (i + 1) (by simp) hc') = c - (p : ℤ) • b := C.i_cyclesMk _ _ _ _
  rw [hi, TensorProduct.tmul_sub, (zmod_one_tmul_eq_zero_iff _).mpr ⟨b, rfl⟩, sub_zero, hu]

/-- **Universal Coefficient injection for `GL₂`-cohomology** (`ℤ → 𝔽_p`): for any `ℤ`-flat
`GL₂`-module `V`, `gl2CohomologyBaseChangeMap (ZMod p) V i` is injective. -/
theorem gl2CohomologyBaseChangeMap_zmod_injective (V : GL2Mod ℤ) [Module.Flat ℤ V]
    (p : ℕ) [Fact p.Prime] (i : ℕ) :
    Function.Injective (gl2CohomologyBaseChangeMap (ZMod p) V i) := by
  dsimp only [gl2CohomologyBaseChangeMap]; refine homologyBaseChange_zmod_inj _ _ (fun n ↦ ?_) (fun n ↦ ?_) i
  · exact cochainsCorestrict_bij (ZMod p) (ogl2BaseChangeIso (ZMod p)).hom.hom (commHopfIso_bij (ZMod p) (ogl2BaseChangeIso (ZMod p))) V (gl2BaseChange (ZMod p) V) n _ Function.bijective_id
  · exact cochains_smul_prime_inj V (instFlat_OGL2 ℤ) p (flat_int_smul_prime_inj p) n

/-- **Universal Coefficient isomorphism for `GL₂`-cohomology** when `H^{i+1}(GL₂, V) = 0`. -/
theorem gl2CohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton (V : GL2Mod ℤ)
    [Module.Flat ℤ V] (p : ℕ) [Fact p.Prime] (i : ℕ)
    (hsucc : Subsingleton (gl2Cohomology ℤ V (i + 1))) :
    Function.Bijective (gl2CohomologyBaseChangeMap (ZMod p) V i) :=
  ⟨gl2CohomologyBaseChangeMap_zmod_injective V p i, by dsimp only [gl2CohomologyBaseChangeMap]; refine homologyBaseChange_zmod_surj _ _ (fun n ↦ cochainsCorestrict_bij (ZMod p) (ogl2BaseChangeIso (ZMod p)).hom.hom (commHopfIso_bij (ZMod p) (ogl2BaseChangeIso (ZMod p))) V (gl2BaseChange (ZMod p) V) n _ Function.bijective_id) (fun n ↦ cochains_smul_prime_inj V (instFlat_OGL2 ℤ) p (flat_int_smul_prime_inj p) n) hsucc⟩

/-- **Universal Coefficient injection for `B`-cohomology** (`BS2` L670, Jantzen I.4.17):
`borelCohomologyBaseChangeMap (ZMod p) M i` is injective for any `ℤ`-flat `B`-module `M`. -/
theorem borelCohomologyBaseChangeMap_zmod_injective (M : BMod ℤ) [Module.Flat ℤ M]
    (p : ℕ) [Fact p.Prime] (i : ℕ) :
    Function.Injective (borelCohomologyBaseChangeMap (ZMod p) M i) := by
  dsimp only [borelCohomologyBaseChangeMap]; refine homologyBaseChange_zmod_inj _ _ (fun n ↦ ?_) (fun n ↦ ?_) i
  · exact cochainsCorestrict_bij (ZMod p) (obBaseChangeIso (ZMod p)).hom.hom (commHopfIso_bij (ZMod p) (obBaseChangeIso (ZMod p))) M (borelBaseChange (ZMod p) M) n _ Function.bijective_id
  · exact cochains_smul_prime_inj M (by convert instFlat_OB ℤ) p (flat_int_smul_prime_inj p) n

/-- Existential wrapper for the UCT injection (`borelCohomologyBaseChangeMap_zmod_injective`). -/
theorem borelCohomology_uct_injective (M : BMod ℤ) [Module.Flat ℤ M] (p : ℕ) [Fact p.Prime]
    (i : ℕ) :
    ∃ f : ZMod p ⊗[ℤ] borelCohomology ℤ M i →ₗ[ZMod p]
        borelCohomology (ZMod p) (borelBaseChange (ZMod p) M) i,
      Function.Injective f :=
  ⟨borelCohomologyBaseChangeMap (ZMod p) M i, borelCohomologyBaseChangeMap_zmod_injective M p i⟩

/-- **Universal Coefficient isomorphism for `B`-cohomology** when `H^{i+1}(B, M) = 0`. -/
theorem borelCohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton (M : BMod ℤ)
    [Module.Flat ℤ M] (p : ℕ) [Fact p.Prime] (i : ℕ)
    (hsucc : Subsingleton (borelCohomology ℤ M (i + 1))) :
    Function.Bijective (borelCohomologyBaseChangeMap (ZMod p) M i) :=
  ⟨borelCohomologyBaseChangeMap_zmod_injective M p i, by dsimp only [borelCohomologyBaseChangeMap]; refine homologyBaseChange_zmod_surj _ _ (fun n ↦ cochainsCorestrict_bij (ZMod p) (obBaseChangeIso (ZMod p)).hom.hom (commHopfIso_bij (ZMod p) (obBaseChangeIso (ZMod p))) M (borelBaseChange (ZMod p) M) n _ Function.bijective_id) (fun n ↦ cochains_smul_prime_inj M (by convert instFlat_OB ℤ) p (flat_int_smul_prime_inj p) n) hsucc⟩

/-- `Nonempty` wrapper for the UCT isomorphism when `H^{i+1}(B, M) = 0` (`BS2` L671). -/
theorem borelCohomology_uct_equiv_of_succ_subsingleton (M : BMod ℤ) [Module.Flat ℤ M]
    (p : ℕ) [Fact p.Prime] (i : ℕ) (hsucc : Subsingleton (borelCohomology ℤ M (i + 1))) :
    Nonempty ((ZMod p ⊗[ℤ] borelCohomology ℤ M i) ≃ₗ[ZMod p]
      borelCohomology (ZMod p) (borelBaseChange (ZMod p) M) i) :=
  ⟨LinearEquiv.ofBijective (borelCohomologyBaseChangeMap (ZMod p) M i) (borelCohomologyBaseChangeMap_zmod_bijective_of_succ_subsingleton M p i hsucc)⟩

section DS
variable {R : Type u} [CommRing R] {H : Type u} [Ring H] [Bialgebra R H] {ι : Type u} [DecidableEq ι]
  (M : TauCeti.ComoduleCat.{u, u, u} R H) (W : ι → TauCeti.ComoduleCat.{u, u, u} R H) (incl : ∀ α, W α ⟶ M)
  (hinj : ∀ α, Function.Injective (incl α).toLinearMap) (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (incl α).toLinearMap))
private noncomputable def cochainsDirectSumEquiv : ∀ n : ℕ, (⨁ α, cochains R H (W α) n) ≃ₗ[R] cochains R H M n
  | 0 => LinearEquiv.ofBijective (DirectSum.toModule R ι M fun α ↦ (incl α).toLinearMap) (by
      let g : (⨁ α, (W α : Type u)) →ₗ[R] ⨁ α, LinearMap.range (incl α).toLinearMap := DirectSum.lmap fun α ↦ (LinearEquiv.ofInjective (incl α).toLinearMap (hinj α)).toLinearMap
      let ginv : (⨁ α, LinearMap.range (incl α).toLinearMap) →ₗ[R] ⨁ α, (W α : Type u) := DirectSum.lmap fun α ↦ (LinearEquiv.ofInjective (incl α).toLinearMap (hinj α)).symm.toLinearMap
      have hg : Function.Bijective g := Function.bijective_iff_has_inverse.mpr ⟨ginv, fun u ↦ DirectSum.ext fun α ↦ by simp [g, ginv, DirectSum.lmap_apply], fun u ↦ DirectSum.ext fun α ↦ by simp [g, ginv, DirectSum.lmap_apply]⟩
      have hcomp : DirectSum.toModule R ι M (fun α ↦ (incl α).toLinearMap) = (DirectSum.coeLinearMap _).comp g := by ext α x; simp only [LinearMap.comp_apply, DirectSum.coeLinearMap]; erw [DirectSum.toModule_lof]
      have hcoe : Function.Bijective (DirectSum.coeLinearMap fun α ↦ LinearMap.range (incl α).toLinearMap) := ⟨hsum.1, hsum.2⟩
      rw [hcomp]; exact hcoe.comp hg)
  | n + 1 => (TensorProduct.directSumLeft R R (fun α ↦ (cochains R H (W α) n : Type u)) H).symm.trans (LinearEquiv.rTensor H (cochainsDirectSumEquiv n))
private lemma cochainsDirectSumEquiv_lof (n : ℕ) (α : ι) (x : cochains R H (W α) n) : cochainsDirectSumEquiv M W incl hinj hsum n (DirectSum.of _ α x) = cochainsMap (incl α) n x := by
  induction n generalizing α with
  | zero => rw [cochainsMap_zero]; change DirectSum.toModule R ι M (fun β ↦ (incl β).toLinearMap) (DirectSum.lof R ι _ α x) = _; rw [DirectSum.toModule_lof]
  | succ n ih => induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul y h => simp only [cochainsDirectSumEquiv, LinearEquiv.trans_apply]; change (cochainsDirectSumEquiv M W incl hinj hsum n).rTensor H ((TensorProduct.directSumLeft R R _ H).symm (DirectSum.lof R ι _ α (y ⊗ₜ[R] h))) = cochainsMap (incl α) (n + 1) (y ⊗ₜ[R] h); rw [TensorProduct.directSumLeft_symm_lof_tmul, LinearEquiv.rTensor_tmul, cochainsMap_succ_tmul, ← ih α y]; rfl
private lemma d_comp_cochainsDirectSumEquiv (n : ℕ) (u : ⨁ α, cochains R H (W α) n) :
    d R H M n (cochainsDirectSumEquiv M W incl hinj hsum n u) = cochainsDirectSumEquiv M W incl hinj hsum (n + 1) (DirectSum.lmap (fun α ↦ d R H (W α) n) u) := by
  induction u using DirectSum.induction_on with | zero => simp | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy] | of α x =>
    erw [cochainsDirectSumEquiv_lof, DirectSum.lmap_lof, cochainsDirectSumEquiv_lof]; have hcomm := congr(ModuleCat.Hom.hom $((cochainComplexMap (incl α)).comm n (n + 1)) x)
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, cochainComplexMap_f, cochainComplexMap_f, cochainComplex_d_succ, cochainComplex_d_succ, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom] at hcomm; exact hcomm
end DS
private lemma directSum_finset_sum_apply {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (s : Finset ι) (g : ∀ i, M i) {α : ι} (hα : α ∈ s) : (∑ β ∈ s, DirectSum.of M β (g β)) α = g α := by
  change (DirectSum.component R ι M α) (∑ β ∈ s, DirectSum.lof R ι M β (g β)) = g α
  rw [map_sum, Finset.sum_eq_single α (fun β _ hβα ↦ by rw [DirectSum.component.of]; simp [hβα]) (fun h ↦ absurd hα h), DirectSum.component.of]; simp

/-- Hochschild cohomology commutes with arbitrary internal direct sums of comodules over any
bialgebra `H`. -/
theorem cohomology_directSum_equiv {R : Type u} [CommRing R] {H : Type u} [Ring H] [Bialgebra R H]
    {ι : Type u} [DecidableEq ι] (M : TauCeti.ComoduleCat.{u, u, u} R H)
    (W : ι → TauCeti.ComoduleCat.{u, u, u} R H) (incl : ∀ α, W α ⟶ M)
    (hinj : ∀ α, Function.Injective (incl α).toLinearMap)
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (incl α).toLinearMap)) (i : ℕ) :
    ∃ e : (⨁ α, TauCeti.Comodule.Cohomology.cohomology R H (W α) i) ≃ₗ[R]
        TauCeti.Comodule.Cohomology.cohomology R H M i,
      ∀ (α : ι) (x : TauCeti.Comodule.Cohomology.cohomology R H (W α) i),
        e (DirectSum.of (fun β ↦ TauCeti.Comodule.Cohomology.cohomology R H (W β) i) α x) =
          ((TauCeti.Comodule.Cohomology.cohomologyFunctor R H i).map (incl α)).hom x := by
  classical
  let ψ := cochainsDirectSumEquiv M W incl hinj hsum; let CM := cochainComplex R H M; let CW := fun α ↦ cochainComplex R H (W α)
  let f : (⨁ α, cohomology R H (W α) i) →ₗ[R] cohomology R H M i := DirectSum.toModule R ι _ fun α ↦ ((cohomologyFunctor R H i).map (incl α)).hom
  have hof : ∀ α x, f (DirectSum.of _ α x) = ((cohomologyFunctor R H i).map (incl α)).hom x := fun α x ↦ by change DirectSum.toModule R ι _ _ (DirectSum.lof R ι (fun β ↦ cohomology R H (W β) i) α x) = _; erw [DirectSum.toModule_lof]; rfl
  have hf_sum : ∀ (s : Finset ι) (z : ∀ α, (CW α).cycles i),
      f (∑ α ∈ s, DirectSum.of _ α (((CW α).homologyπ i).hom (z α))) = (CM.homologyπ i).hom (CM.cyclesMk (ψ i (∑ α ∈ s, DirectSum.of _ α (((CW α).iCycles i).hom (z α)))) (i + 1) (by simp) (by
        have h0 : DirectSum.lmap (fun α ↦ d R H (W α) i) (∑ α ∈ s, DirectSum.of _ α (((CW α).iCycles i).hom (z α))) = 0 := by rw [map_sum]; refine Finset.sum_eq_zero fun α _ ↦ ?_; erw [DirectSum.lmap_lof, ← ModuleCat.hom_ofHom (d R H (W α) i), ← cochainComplex_d_succ, d_iCycles_zero (C := CW α) i (z α), map_zero]
        erw [cochainComplex_d_succ]; change d R H M i (ψ i _) = 0; rw [d_comp_cochainsDirectSumEquiv, h0, map_zero])) := fun s z ↦ by
    have hcomm : ∀ α, ((cohomologyFunctor R H i).map (incl α)).hom (((CW α).homologyπ i).hom (z α)) = (CM.homologyπ i).hom ((cyclesMap (cochainComplexMap (incl α)) i).hom (z α)) := fun α ↦ LinearMap.congr_fun congr(ModuleCat.Hom.hom $(homologyπ_naturality (cochainComplexMap (incl α)) i)) (z α)
    rw [map_sum]; simp_rw [hof, hcomm, ← map_sum]; congr 1; apply (ModuleCat.mono_iff_injective (CM.iCycles i)).mp inferInstance
    rw [map_sum]; erw [CM.i_cyclesMk]; rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_; dsimp only [ψ]; erw [cochainsDirectSumEquiv_lof]
    have hi := LinearMap.congr_fun congr(ModuleCat.Hom.hom $(cyclesMap_i (cochainComplexMap (incl α)) i)) (z α); erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, cochainComplexMap_f, ModuleCat.hom_ofHom] at hi; exact hi
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, hof⟩
  · rw [injective_iff_map_eq_zero]; intro u hu; choose z hz using fun α ↦ (ModuleCat.epi_iff_surjective ((CW α).homologyπ i)).mp inferInstance (u α)
    have hu' : u = ∑ α ∈ u.support, DirectSum.of _ α (((CW α).homologyπ i).hom (z α)) := by conv_lhs => rw [← DirectSum.sum_support_of u]; exact Finset.sum_congr rfl fun α _ ↦ congrArg _ (hz α).symm
    rw [hu', hf_sum, homologyπ_eq_zero_iff] at hu; erw [CM.i_cyclesMk] at hu; obtain ⟨bM, hbM⟩ := hu; let c : ⨁ α, cochains R H (W α) i := ∑ α ∈ u.support, DirectSum.of _ α (((CW α).iCycles i).hom (z α))
    refine DirectSum.ext fun α ↦ ?_; by_cases hα : α ∈ u.support
    · have hz0 : ∀ b0 : (CW α).X ((ComplexShape.up ℕ).prev i), ((CW α).d _ i).hom b0 = ((CW α).iCycles i).hom (z α) → u α = 0 := fun b0 hb0 ↦ by
        rw [← hz α]; have hzb : z α = ((CW α).toCycles _ i).hom b0 := (ModuleCat.mono_iff_injective ((CW α).iCycles i)).mp inferInstance (by change ((CW α).iCycles i).hom (z α) = ((CW α).iCycles i).hom _; rw [iCycles_toCycles _ i, hb0]); rw [hzb, homologyπ_toCycles _ i]
      cases i with
      | zero => rw [show CM.d ((ComplexShape.up ℕ).prev 0) 0 = 0 from CM.shape _ 0 (by simp)] at hbM; have hc0 : c = 0 := (ψ 0).injective (by rw [map_zero]; exact hbM.symm); have hca := congrArg (fun t : ⨁ β, cochains R H (W β) 0 ↦ t α) hc0; dsimp only [c] at hca; rw [DFinsupp.zero_apply] at hca; erw [directSum_finset_sum_apply (R := R) _ u.support _ hα] at hca; exact hz0 0 (by rw [show (CW α).d _ 0 = 0 from (CW α).shape _ 0 (by simp), hca]; rfl)
      | succ k =>
        have hp : (ComplexShape.up ℕ).prev (k + 1) = k := by simp
        let b := (ψ k).symm ((eqToHom (congrArg CM.X hp)).hom bM)
        have hbc : DirectSum.lmap (fun β ↦ d R H (W β) k) b = c := (ψ (k + 1)).injective (by change ψ (k + 1) _ = ψ (k + 1) c; rw [← d_comp_cochainsDirectSumEquiv]; erw [← ModuleCat.hom_ofHom (d R H M k), ← cochainComplex_d_succ]; change (CM.d k (k + 1)).hom (ψ k b) = ψ (k + 1) c; dsimp only [b]; erw [LinearEquiv.apply_symm_apply]; rw [← hbM, ← d_eqToHom hp bM])
        have hca := congrArg (fun t : ⨁ β, cochains R H (W β) (k + 1) ↦ t α) hbc; dsimp only [c] at hca; rw [DirectSum.lmap_apply] at hca; erw [directSum_finset_sum_apply (R := R) _ u.support _ hα] at hca; let bα : (CW α).X k := b α
        exact hz0 ((eqToHom (congrArg (CW α).X hp.symm)).hom bα) (by erw [← d_eqToHom hp.symm bα, cochainComplex_d_succ, ModuleCat.hom_ofHom]; exact hca)
    · exact DFinsupp.notMem_support_iff.mp hα
  · intro y; obtain ⟨zM, rfl⟩ := (ModuleCat.epi_iff_surjective (CM.homologyπ i)).mp inferInstance y; let c := (ψ i).symm ((CM.iCycles i).hom zM)
    have hc0 : DirectSum.lmap (fun α ↦ d R H (W α) i) c = 0 := (ψ (i + 1)).injective (by change ψ (i + 1) _ = ψ (i + 1) 0; rw [← d_comp_cochainsDirectSumEquiv]; change d R H M i (ψ i c) = _; erw [LinearEquiv.apply_symm_apply]; rw [map_zero]; erw [← ModuleCat.hom_ofHom (d R H M i), ← cochainComplex_d_succ]; exact d_iCycles_zero (C := CM) i zM)
    have hcα : ∀ α, ((CW α).d i (i + 1)).hom (c α) = 0 := fun α ↦ by have := congrArg (fun t : ⨁ β, cochains R H (W β) (i + 1) ↦ t α) hc0; rw [DirectSum.lmap_apply, DFinsupp.zero_apply] at this; erw [cochainComplex_d_succ, ModuleCat.hom_ofHom]; exact this
    let z : ∀ α, (CW α).cycles i := fun α ↦ (CW α).cyclesMk (c α) (i + 1) (by simp) (hcα α)
    refine ⟨∑ α ∈ c.support, DirectSum.of _ α (((CW α).homologyπ i).hom (z α)), ?_⟩; rw [hf_sum]; congr 1; apply (ModuleCat.mono_iff_injective (CM.iCycles i)).mp inferInstance; erw [CM.i_cyclesMk]
    have hsup : ∑ α ∈ c.support, DirectSum.of _ α (((CW α).iCycles i).hom (z α)) = c := (Finset.sum_congr rfl fun α _ ↦ congrArg (DirectSum.of (fun β ↦ cochains R H (W β) i) α) ((CW α).i_cyclesMk (c α) (i + 1) (by simp) (hcα α))).trans (DirectSum.sum_support_of c)
    erw [hsup, LinearEquiv.apply_symm_apply]

/-- Vanishing of `GL₂`-cohomology on an internal direct sum follows from vanishing on each
summand. -/
theorem gl2Cohomology_subsingleton_of_isInternal {ι : Type} [DecidableEq ι] (V : GL2Mod ℤ)
    (W : ι → GL2Mod ℤ) (incl : ∀ α, W α ⟶ V)
    (hinj : ∀ α, Function.Injective (toGL2LinearMap ℤ (incl α)))
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α)))) (i : ℕ)
    (h : ∀ α, Subsingleton (gl2Cohomology ℤ (W α) i)) :
    Subsingleton (gl2Cohomology ℤ V i) :=
  @Equiv.subsingleton _ _ (cohomology_directSum_equiv V W incl hinj hsum i).choose.symm.toEquiv ⟨fun _ _ ↦ DirectSum.ext fun α ↦ @Subsingleton.elim _ (h α) _ _⟩

/-- Vanishing of `B`-cohomology on an internal direct sum follows from vanishing on each summand
(`BS2` L656). -/
theorem borelCohomology_subsingleton_of_isInternal {ι : Type} [DecidableEq ι] (M : BMod ℤ)
    (W : ι → BMod ℤ) (incl : ∀ α, W α ⟶ M)
    (hinj : ∀ α, Function.Injective (toBLinearMap ℤ (incl α)))
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toBLinearMap ℤ (incl α)))) (i : ℕ)
    (h : ∀ α, Subsingleton (borelCohomology ℤ (W α) i)) :
    Subsingleton (borelCohomology ℤ M i) :=
  @Equiv.subsingleton _ _ (cohomology_directSum_equiv M W incl hinj hsum i).choose.symm.toEquiv ⟨fun _ _ ↦ DirectSum.ext fun α ↦ @Subsingleton.elim _ (h α) _ _⟩

/-- A finitely generated abelian group whose mod-`p` reduction vanishes for every prime `p` is
trivial. -/
theorem subsingleton_of_forall_zmod_tensor_subsingleton (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ A] (h : ∀ p : ℕ, [Fact p.Prime] → Subsingleton (ZMod p ⊗[ℤ] A)) :
    Subsingleton A := by
  let T : Submodule ℤ A := Submodule.torsion ℤ A
  have hF_sub : Subsingleton (A ⧸ T) := by
    have h2 : Subsingleton (ZMod 2 ⊗[ℤ] (A ⧸ T)) := (subsingleton_iff_forall_eq 0).mpr fun x ↦ by obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (ZMod 2) T.mkQ_surjective x; rw [@Subsingleton.elim _ (h 2) y 0, map_zero]
    let B := Module.Free.chooseBasis ℤ (A ⧸ T); rw [subsingleton_iff_forall_eq 0]; intro x; by_contra hx
    obtain ⟨i₀, _⟩ : ∃ i₀, B.repr x i₀ ≠ 0 := by by_contra h0; push Not at h0; exact hx (B.repr.injective (Finsupp.ext fun a ↦ by simpa using h0 a))
    let q : (ZMod 2 ⊗[ℤ] (A ⧸ T)) →ₗ[ℤ] ZMod 2 := TensorProduct.lift { toFun := fun c ↦ c • ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (B.coord i₀)), map_add' := fun _ _ ↦ by ext y; simp [add_smul], map_smul' := fun _ _ ↦ by ext y; simp only [LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply, smul_eq_mul]; ring }
    have hq1 : q (1 ⊗ₜ[ℤ] B i₀) = 1 := by dsimp only [q]; erw [TensorProduct.lift.tmul]; simp
    rw [@Subsingleton.elim _ h2 (1 ⊗ₜ[ℤ] B i₀) 0, map_zero] at hq1; exact one_ne_zero hq1.symm
  have hT : ∀ a : A, IsOfFinAddOrder a := fun a ↦ by
    obtain ⟨⟨n, hn⟩, hna⟩ := (Submodule.Quotient.mk_eq_zero T).mp (Subsingleton.elim (T.mkQ a) 0); have hna' : n • a = 0 := hna
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hn), ?_⟩; rw [← natCast_zsmul]; rcases Int.natAbs_eq n with h | h <;> [rw [← h, hna']; rw [← neg_eq_zero, ← neg_smul, ← h, hna']]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A); let N : ℕ := ∏ g ∈ s, addOrderOf g
  have hN_pos : 0 < N := Finset.prod_pos fun g _ ↦ (hT g).addOrderOf_pos
  have hN_smul : ∀ a : A, (N : ℤ) • a = 0 := fun a ↦ by
    refine Submodule.span_induction (fun g hg ↦ ?_) (smul_zero _) (fun _ _ _ _ hx hy ↦ by rw [smul_add, hx, hy, zero_add]) (fun _ _ _ hx ↦ by rw [smul_comm, hx, smul_zero]) (hs ▸ Submodule.mem_top : a ∈ Submodule.span ℤ (s : Set A))
    rcases (Finset.dvd_prod_of_mem (fun x ↦ addOrderOf x) hg : addOrderOf g ∣ N) with ⟨k, hk⟩; change N = addOrderOf g * k at hk; rw [hk, mul_comm (addOrderOf g) k, Nat.cast_mul, mul_smul]; simp only [natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hA_fin : Finite A := by
    let φ : (s → Fin N) → A := fun f ↦ ∑ g : s, (f g : ℤ) • (g : A); refine Finite.of_surjective φ fun a ↦ ?_; obtain ⟨c, hcs, rfl⟩ := Submodule.mem_span_set.mp (hs ▸ Submodule.mem_top : a ∈ Submodule.span ℤ (s : Set A))
    refine ⟨fun g ↦ ⟨((c g) % (N : ℤ)).toNat, Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN_pos.ne')) |>.mpr (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hN_pos))⟩, ?_⟩
    simp only [φ]; rw [Finset.sum_coe_sort (s := s) (f := fun g ↦ (((c g % (N : ℤ)).toNat : ℤ)) • g), ← Finset.sum_subset hcs (fun g _ hgs ↦ by simp [Finsupp.notMem_support_iff.mp hgs])]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN_pos.ne'))]; conv_rhs => dsimp only; rw [← Int.mul_ediv_add_emod (c g) (N : ℤ), add_smul, mul_comm (N : ℤ), mul_smul, hN_smul g, smul_zero, zero_add]
  by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt; let F : Fintype A := Fintype.ofFinite A; let p := (@Fintype.card A F).minFac
  have hp : Fact p.Prime := ⟨Nat.minFac_prime (@Fintype.one_lt_card A F hnt).ne'⟩; obtain ⟨x, hx⟩ := @exists_prime_addOrderOf_dvd_card A _ F p hp (Nat.minFac_dvd _)
  have hnotinj : ¬ Function.Injective (fun a : A ↦ (p : ℤ) • a) := fun hinj ↦ by have hx0 : x = 0 := hinj (by dsimp only; rw [natCast_zsmul, ← hx, addOrderOf_nsmul_eq_zero, smul_zero]); exact hp.out.ne_one (by rw [← hx, hx0, addOrderOf_zero])
  have hnotsurj : ¬ Function.Surjective (fun a : A ↦ (p : ℤ) • a) := mt (Finite.injective_iff_surjective.mpr) hnotinj
  rw [Function.Surjective, not_forall] at hnotsurj; obtain ⟨a, ha⟩ := hnotsurj; exact (by rw [Ne, zmod_one_tmul_eq_zero_iff]; exact ha : (1 : ZMod p) ⊗ₜ[ℤ] a ≠ 0) (Subsingleton.elim _ _)

end UCTAndDirectSums

end RationalGL2
