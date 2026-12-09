module

public import Lib.General.Geometry.DenseComplexPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Auxiliary Reducedness and Complex Étale Fibre-Cardinality Lemmas

General algebraic-geometry helpers used by `RMTorsionTwoFlat`:
1. `isReduced_of_flat_of_isDense_fibre`: a flat morphism over a reduced base whose fibre over a
   dense complex point is reduced has reduced source.
2. `natCard_eq_finrank_of_isFinite_of_etale_complex`: for a finite étale scheme over `Spec ℂ`,
   the cardinality of its `ℂ`-points equals its fibre finrank.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  Over TauCeti.AlgebraicGeometry New
namespace Lib.HilbertModularForms.Geometry.Engine

theorem isReduced_of_flat_of_isDense_fibre {X S : Scheme.{0}}
    (f : X ⟶ S) [Flat f] [IsReduced S] {η : Spec (CommRingCat.of ℂ) ⟶ S}
    (hη_dense : IsDenseFamily (fun _ : Unit ↦ η)) (h_fib : IsReduced (pullback f η)) :
    IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, hfxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ (f x))
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxU)
    obtain ⟨_, hs₀U⟩ := hη_dense.exists_mem_open U.isOpen ⟨f x, hfxU⟩
    have hηU : LandsIn η U := landsIn_iff_mem.mpr hs₀U
    let ψ := New.PointFn.evalSection η hηU
    have hψ_comp : Spec.map ψ ≫ hU.fromSpec = η := New.PointFn.map_evalSection_fromSpec hU hηU
    have hψ_inj : Function.Injective ψ.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_sep : New.IsSeparatingFamily (fun _ : Unit ↦ η) := ⟨inferInstance, hη_dense⟩
      have h_ext := h_sep.pointFn_ext
        (New.PointFn.isRegularOn_ofSection a) (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
        (fun _ _ ↦ by rw [New.PointFn.ofSection_eq hηU, New.PointFn.ofSection_eq hηU, map_zero]; exact ha)
        Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
        New.PointFn.ofSection_map_fromSpec] at h_ext
    let A : Type := Γ(S, U); let B : Type := Γ(X, W)
    algebraize [(f.appLE U W hWU).hom, ψ.hom]
    have : Module.Flat A B := HasRingHomProperty.appLE @Flat f inferInstance ⟨U, hU⟩ ⟨W, hW⟩ hWU
    have h_inc_inj : Function.Injective
        (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := ℂ)).toRingHom := by
      have h_comp := (Module.Flat.lTensor_preserves_injective_linearMap (M := B)
        (Algebra.linearMap A ℂ) hψ_inj).comp (TensorProduct.rid A B).symm.injective
      intro b₁ b₂ hb; apply h_comp
      change LinearMap.lTensor (R := A) B (Algebra.linearMap A ℂ) (b₁ ⊗ₜ[A] (1 : A)) =
        LinearMap.lTensor (R := A) B (Algebra.linearMap A ℂ) (b₂ ⊗ₜ[A] (1 : A))
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; exact hb
    let P0 := pullback (Spec.map (f.appLE U W hWU)) (Spec.map ψ)
    let g : P0 ⟶ pullback f η := pullback.lift (pullback.fst _ _ ≫ hW.fromSpec) (pullback.snd _ _)
      (by rw [Category.assoc, ← hU.SpecMap_appLE_fromSpec f hW hWU, ← Category.assoc,
        pullback.condition, Category.assoc, hψ_comp])
    have hg_pb : IsPullback g (pullback.fst _ _) (pullback.fst f η) hW.fromSpec :=
      ⟨⟨by simp [g]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd f η)
        ((cancel_mono hU.fromSpec).1 (by
          rw [Category.assoc, Category.assoc, hψ_comp, hU.SpecMap_appLE_fromSpec f hW hWU,
            ← Category.assoc, ← s.condition, Category.assoc, pullback.condition, Category.assoc])))
        (fun s ↦ by apply pullback.hom_ext <;> simp [g, s.condition]) (fun _ ↦ by simp)
        (fun s m hm₁ hm₂ ↦ by
          apply pullback.hom_ext; · simpa [g] using hm₂
          · rw [pullback.lift_snd, ← hm₁, Category.assoc]; simp [g])⟩⟩
    have : IsOpenImmersion g := MorphismProperty.of_isPullback hg_pb.flip inferInstance
    have : IsReduced P0 := isReduced_of_isOpenImmersion g
    have : IsReduced (Spec (CommRingCat.of (TensorProduct A B ℂ))) :=
      isReduced_of_isOpenImmersion (pullbackSpecIso A B ℂ).inv
    have : _root_.IsReduced (TensorProduct A B ℂ) := isReduced_of_injective
      (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct A B ℂ))).inv.hom (ConcreteCategory.bijective_of_isIso _).1
    have : _root_.IsReduced B := isReduced_of_injective _ h_inc_inj
    have : IsReduced (Spec (CommRingCat.of B)) := inferInstance
    obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW
    exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
  exact isReduced_of_isReduced_stalk X

theorem natCard_eq_finrank_of_isFinite_of_etale_complex {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of ℂ)) [IsFinite f] [Etale f] :
    Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ Over.mk f) = f.finrank (IsLocalRing.closedPoint ℂ) := by
  have : IsAffine Y := isAffine_of_isAffineHom f; have : IsReduced Y := f.isReduced_of_smooth
  let φ : CommRingCat.of ℂ ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
  let : Algebra ℂ Γ(Y, ⊤) := φ.hom.toAlgebra
  have hφ_eq : φ = CommRingCat.ofHom (algebraMap ℂ Γ(Y, ⊤)) := rfl
  have hf_spec : f = Y.isoSpec.hom ≫ Spec.map φ := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hspec : Spec.map φ = Y.isoSpec.inv ≫ f := by rw [hf_spec, Iso.inv_hom_id_assoc]
  have : IsFinite (Spec.map φ) := by rw [hspec]; infer_instance
  have : Flat (Spec.map φ) := by rw [hspec]; infer_instance
  have : Module.Finite ℂ Γ(Y, ⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp inferInstance)
  have : Module.Flat ℂ Γ(Y, ⊤) := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp inferInstance)
  have h_finrank : f.finrank (IsLocalRing.closedPoint ℂ) = Module.finrank ℂ Γ(Y, ⊤) := by
    rw [hf_spec, Scheme.Hom.finrank_comp_left_of_isIso, hφ_eq,
      Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]; rfl
  rw [h_finrank]
  have : _root_.IsReduced Γ(Y, ⊤) := isReduced_of_injective
    (Scheme.ΓSpecIso Γ(Y, ⊤)).inv.hom (ConcreteCategory.bijective_of_isIso _).1
  have : IsArtinianRing Γ(Y, ⊤) := IsArtinianRing.of_finite ℂ Γ(Y, ⊤)
  let _ := Fintype.ofFinite (PrimeSpectrum Γ(Y, ⊤))
  have h_inf_bot : (⨅ p : PrimeSpectrum Γ(Y, ⊤), p.asIdeal) = ⊥ := eq_bot_iff.mpr fun _ hx ↦
    (nilpotent_iff_mem_prime.mpr fun I hI ↦ (Ideal.mem_iInf.mp hx) ⟨I, hI⟩).eq_zero
  have h_coprime : _root_.Pairwise (Function.onFun IsCoprime fun p : PrimeSpectrum Γ(Y, ⊤) ↦
      p.asIdeal) := fun p q hpq ↦
    have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
    have : q.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q.asIdeal
    Ideal.isCoprime_of_isMaximal (fun h ↦ hpq (PrimeSpectrum.ext h))
  let e_crt := Ideal.quotientInfRingEquivPiQuotient
    (fun p : PrimeSpectrum Γ(Y, ⊤) ↦ p.asIdeal) h_coprime
  let e_ring : Γ(Y, ⊤) ≃+* ∀ p : PrimeSpectrum Γ(Y, ⊤), Γ(Y, ⊤) ⧸ p.asIdeal :=
    (RingEquiv.quotientBot Γ(Y, ⊤)).symm.trans ((Ideal.quotEquivOfEq h_inf_bot.symm).trans e_crt)
  let e_pt (p : PrimeSpectrum Γ(Y, ⊤)) : (Γ(Y, ⊤) ⧸ p.asIdeal) ≃ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ _) (by
      have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
      let : Field (Γ(Y, ⊤) ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))).symm
  let e_lin : Γ(Y, ⊤) ≃ₗ[ℂ] (PrimeSpectrum Γ(Y, ⊤) → ℂ) :=
    { toFun x p := e_pt p (Ideal.Quotient.mk p.asIdeal x)
      invFun v := e_ring.symm fun p ↦ (e_pt p).symm (v p)
      left_inv x := by
        dsimp only
        rw [show (fun p ↦ (e_pt p).symm (e_pt p (Ideal.Quotient.mk p.asIdeal x))) = e_ring x from
          by ext p; simp [e_ring]; rfl, e_ring.symm_apply_apply]
      right_inv v := by
        ext p; change e_pt p (e_ring (e_ring.symm fun p ↦ (e_pt p).symm (v p)) p) = v p
        rw [e_ring.apply_symm_apply, AlgEquiv.apply_symm_apply]
      map_add' x y := by ext p; simp
      map_smul' c x := by ext p; simp [Algebra.smul_def] }
  rw [e_lin.finrank_eq, Module.finrank_pi]
  let χ (p : PrimeSpectrum Γ(Y, ⊤)) : Γ(Y, ⊤) →ₐ[ℂ] ℂ :=
    (e_pt p).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  let ptAlg (z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Over.mk f) : Γ(Y, ⊤) →ₐ[ℂ] ℂ :=
    { (Spec.preimage (z.left ≫ Y.isoSpec.hom)).hom with
      commutes' c := ConcreteCategory.congr_hom (by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, Category.assoc, ← hf_spec]
        simpa [Over.tensorUnit_hom] using z.w : φ ≫ Spec.preimage (z.left ≫ Y.isoSpec.hom) = 𝟙 _) c }
  let eqv_hom : (𝟙_ (Over (Spec (.of ℂ))) ⟶ Over.mk f) ≃ PrimeSpectrum Γ(Y, ⊤) :=
    { toFun z := ⟨RingHom.ker (ptAlg z).toRingHom, RingHom.ker_isPrime _⟩
      invFun p := Over.homMk (Spec.map (CommRingCat.ofHom (χ p).toRingHom) ≫ Y.isoSpec.inv) (by
        dsimp only [Over.mk_hom]
        rw [hf_spec, ← Category.assoc, Category.assoc (Spec.map _), Iso.inv_hom_id,
          Category.comp_id, ← Spec.map_comp,
          show φ ≫ CommRingCat.ofHom (χ p).toRingHom = 𝟙 _ from by rw [hφ_eq]; ext x; exact (χ p).commutes x,
          Spec.map_id]; rfl)
      left_inv z := by
        apply Over.OverMorphism.ext
        let p : PrimeSpectrum Γ(Y, ⊤) := ⟨RingHom.ker (ptAlg z).toRingHom, RingHom.ker_isPrime _⟩
        have hq : Ideal.Quotient.liftₐ p.asIdeal (ptAlg z) (fun _ ha ↦ ha) = (e_pt p).toAlgHom := by
          ext x; obtain ⟨c, rfl⟩ := (e_pt p).symm.surjective x
          rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
            show (e_pt p).symm c = algebraMap ℂ _ c from (e_pt p).symm.commutes c,
            AlgHom.commutes]; rfl
        have h_alg : (χ p).toRingHom = (Spec.preimage (z.left ≫ Y.isoSpec.hom)).hom := by
          dsimp only [χ]; rw [← hq]; rfl
        change Spec.map (CommRingCat.ofHom _) ≫ Y.isoSpec.inv = z.left
        rw [h_alg, CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      right_inv p := by
        ext1
        have h_pre : Spec.preimage ((Spec.map (CommRingCat.ofHom (χ p).toRingHom) ≫
            Y.isoSpec.inv) ≫ Y.isoSpec.hom) = CommRingCat.ofHom (χ p).toRingHom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map]
        change RingHom.ker (Spec.preimage ((Spec.map (CommRingCat.ofHom (χ p).toRingHom) ≫
            Y.isoSpec.inv) ≫ Y.isoSpec.hom)).hom = p.asIdeal
        rw [h_pre]; ext x; rw [RingHom.mem_ker]; simp [χ, Ideal.Quotient.eq_zero_iff_mem] }
  exact (Nat.card_congr eqv_hom).trans Nat.card_eq_fintype_card

end Lib.HilbertModularForms.Geometry.Engine
