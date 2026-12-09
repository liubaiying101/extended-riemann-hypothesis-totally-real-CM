module

public import Lib.General.Groups.RationalGL2.BigCellCover
public import Lib.General.Groups.RationalGL2.InductionBasic
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Cotensor Čech terms and exactness of flat-trivialized cotensors
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Cotensor product `M □_{O(B)} A` of a right `O(B)`-comodule `M` with a left `O(B)`-comodule `A`. -/
noncomputable abbrev cotensorB (M : BMod R) (A : Type u) [AddCommGroup A] [Module R A]
    (ρA : A →ₗ[R] OB R ⊗[R] A) : Submodule R (M ⊗[R] A) :=
  LinearMap.ker
    ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor A -
      (TensorProduct.assoc R M (OB R) A).symm.toLinearMap ∘ₗ ρA.lTensor M)

/-- Degree-0 Čech summand `M □_{O(B)} O(U₀)`. -/
noncomputable abbrev cech0 (M : BMod R) : Submodule R (M ⊗[R] OU0 R) :=
  cotensorB R M (OU0 R) (ou0LeftBCoact R).toLinearMap

/-- Degree-0 Čech summand `M □_{O(B)} O(U₁)`. -/
noncomputable abbrev cech1 (M : BMod R) : Submodule R (M ⊗[R] OU1 R) :=
  cotensorB R M (OU1 R) (ou1LeftBCoact R).toLinearMap

/-- Degree-1 Čech term `M □_{O(B)} O(U₀ ∩ U₁)`. -/
noncomputable abbrev cech01 (M : BMod R) : Submodule R (M ⊗[R] OU01 R) :=
  cotensorB R M (OU01 R) (ou01LeftBCoact R).toLinearMap

lemma mem_cotensorB_iff {M : BMod R} {A : Type u} [AddCommGroup A] [Module R A]
    {ρA : A →ₗ[R] OB R ⊗[R] A} {x : M ⊗[R] A} :
    x ∈ cotensorB R M A ρA ↔ (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor A x =
      (TensorProduct.assoc R M (OB R) A).symm (ρA.lTensor M x) := by
  rw [LinearMap.mem_ker]; erw [LinearMap.sub_apply, sub_eq_zero]; rfl
private lemma cotensorB_map_apply {M : BMod R} {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {ρA : A →ₗ[R] OB R ⊗[R] A} {ρB : B →ₗ[R] OB R ⊗[R] B} (ψ : A →ₗ[R] B)
    (hψ : ρB ∘ₗ ψ = TensorProduct.map LinearMap.id ψ ∘ₗ ρA) (x : M ⊗[R] A) :
    ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor B - (TensorProduct.assoc R M (OB R) B).symm.toLinearMap ∘ₗ
      ρB.lTensor M) (ψ.lTensor M x) = ψ.lTensor (M ⊗[R] OB R) (((TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := M)).rTensor A - (TensorProduct.assoc R M (OB R) A).symm.toLinearMap ∘ₗ ρA.lTensor M) x) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]; congr 1
  · rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  · rw [← LinearMap.lTensor_comp_apply, hψ, LinearMap.lTensor_comp_apply]
    simpa [LinearMap.lTensor_def] using (TensorProduct.map_map_assoc_symm
      (LinearMap.id : M →ₗ[R] M) (LinearMap.id : OB R →ₗ[R] OB R) ψ (ρA.lTensor M x)).symm
lemma mem_cotensorB_map {M : BMod R} {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {ρA : A →ₗ[R] OB R ⊗[R] A} {ρB : B →ₗ[R] OB R ⊗[R] B} (ψ : A →ₗ[R] B)
    (hψ : ρB ∘ₗ ψ = TensorProduct.map LinearMap.id ψ ∘ₗ ρA) {x : M ⊗[R] A} (hx : x ∈ cotensorB R M A ρA) :
    ψ.lTensor M x ∈ cotensorB R M B ρB := by
  rw [LinearMap.mem_ker] at hx ⊢; rw [cotensorB_map_apply R ψ hψ, hx, map_zero]
lemma ouToOU01_intertwines {x : OGL2 R} (f : Localization.Away x →ₐ[R] OB R ⊗[R] Localization.Away x)
    (g : Localization.Away x →ₐ[R] OU01 R) (hf : ∀ a, f (IsScalarTower.toAlgHom R (OGL2 R) _ a) =
      Algebra.TensorProduct.map (AlgHom.id R (OB R)) (IsScalarTower.toAlgHom R (OGL2 R) _) (gl2LeftBCoact R a))
    (hg : ∀ a, g (IsScalarTower.toAlgHom R (OGL2 R) _ a) = toOU01 R a) :
    (ou01LeftBCoact R).toLinearMap ∘ₗ g.toLinearMap = TensorProduct.map LinearMap.id g.toLinearMap ∘ₗ f.toLinearMap :=
  congrArg AlgHom.toLinearMap <| IsLocalization.algHom_ext (Submonoid.powers x) (f := (ou01LeftBCoact R).comp g)
      (g := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) g).comp f) <| AlgHom.ext fun a ↦ by
    change ou01LeftBCoact R (g (IsScalarTower.toAlgHom R (OGL2 R) _ a)) =
      Algebra.TensorProduct.map (AlgHom.id R (OB R)) g (f (IsScalarTower.toAlgHom R (OGL2 R) _ a))
    rw [hg a, hf a, show ou01LeftBCoact R (toOU01 R a) = Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU01 R)
      (gl2LeftBCoact R a) from IsLocalization.lift_eq _ a,
      ← AlgHom.comp_apply (φ₁ := Algebra.TensorProduct.map (AlgHom.id R (OB R)) g),
      ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    congr 2; ext b; exact (hg b).symm

/-- `ou0ToOU01` intertwines left `O(B)`-coactions, hence maps `cech0 R M` into `cech01 R M`. -/
theorem map_mem_cech01_of_mem_cech0 (M : BMod R) (x : cech0 R M) :
    (ou0ToOU01 R).toLinearMap.lTensor M x.1 ∈ cech01 R M :=
  mem_cotensorB_map R (ou0ToOU01 R).toLinearMap (ouToOU01_intertwines R (ou0LeftBCoact R) (ou0ToOU01 R)
    (fun a ↦ IsLocalization.lift_eq _ a) (fun a ↦ IsLocalization.lift_eq _ a)) x.2

/-- `ou1ToOU01` intertwines left `O(B)`-coactions, hence maps `cech1 R M` into `cech01 R M`. -/
theorem map_mem_cech01_of_mem_cech1 (M : BMod R) (x : cech1 R M) :
    (ou1ToOU01 R).toLinearMap.lTensor M x.1 ∈ cech01 R M :=
  mem_cotensorB_map R (ou1ToOU01 R).toLinearMap (ouToOU01_intertwines R (ou1LeftBCoact R) (ou1ToOU01 R)
    (fun a ↦ IsLocalization.lift_eq _ a) (fun a ↦ IsLocalization.lift_eq _ a)) x.2

/-- Two-open Čech differential `(M □_{O(B)} O(U₀)) × (M □_{O(B)} O(U₁)) →ₗ[R] M □_{O(B)} O(U₀ ∩ U₁)`. -/
noncomputable def cechDiff (M : BMod R) : cech0 R M × cech1 R M →ₗ[R] cech01 R M :=
  LinearMap.codRestrict (cech01 R M)
    (((ou0ToOU01 R).toLinearMap.lTensor M ∘ₗ (cech0 R M).subtype).comp (LinearMap.fst R _ _) -
      ((ou1ToOU01 R).toLinearMap.lTensor M ∘ₗ (cech1 R M).subtype).comp (LinearMap.snd R _ _))
    fun ⟨x, y⟩ ↦ Submodule.sub_mem _ (map_mem_cech01_of_mem_cech0 R M x) (map_mem_cech01_of_mem_cech1 R M y)

lemma toOU_intertwines {x : OGL2 R} (f : Localization.Away x →ₐ[R] OB R ⊗[R] Localization.Away x)
    (hf : ∀ a, f (IsScalarTower.toAlgHom R (OGL2 R) _ a) = Algebra.TensorProduct.map (AlgHom.id R (OB R))
      (IsScalarTower.toAlgHom R (OGL2 R) _) (gl2LeftBCoact R a)) :
    f.toLinearMap ∘ₗ (IsScalarTower.toAlgHom R (OGL2 R) _).toLinearMap =
      TensorProduct.map LinearMap.id (IsScalarTower.toAlgHom R (OGL2 R) _).toLinearMap ∘ₗ (gl2LeftBCoact R).toLinearMap := by
  ext a; exact hf a
private lemma mv_lTensor_exact (N : Type u) [AddCommGroup N] [Module R N] :
    let ι := LinearMap.prod ((toOU0 R).toLinearMap.lTensor N) ((toOU1 R).toLinearMap.lTensor N)
    let π := ((ou0ToOU01 R).toLinearMap.lTensor N).comp (LinearMap.fst R (N ⊗[R] OU0 R) (N ⊗[R] OU1 R)) -
      ((ou1ToOU01 R).toLinearMap.lTensor N).comp (LinearMap.snd R (N ⊗[R] OU0 R) (N ⊗[R] OU1 R))
    Function.Injective ι ∧ Function.Exact ι π := by
  intro ι π; let ι₀ := LinearMap.prod (toOU0 R).toLinearMap (toOU1 R).toLinearMap
  let π₀ := (ou0ToOU01 R).toLinearMap.comp (LinearMap.fst R _ _) - (ou1ToOU01 R).toLinearMap.comp (LinearMap.snd R _ _)
  have hmv := ou_mayerVietoris_exact R
  have hex₀ : Function.Exact ι₀ π₀ := fun ⟨p, q⟩ ↦ by
    change ou0ToOU01 R p - ou1ToOU01 R q = 0 ↔ (p, q) ∈ Set.range ι₀
    rw [sub_eq_zero]; exact (hmv.2.1 (p, q)).trans (by simp [ι₀, Prod.ext_iff])
  obtain ⟨e₀₁, _⟩ := (ou_leftB_trivializations R).2.2
  have : Module.Flat R (LaurentPolynomial R) := by change Module.Flat R (AddMonoidAlgebra R ℤ); infer_instance
  have hflat : Module.Flat R (OU01 R) := Module.Flat.of_linearEquiv e₀₁.toLinearEquiv
  let e := TensorProduct.prodRight R R N (OU0 R) (OU1 R)
  have hι_eq : ι = e.toLinearMap ∘ₗ ι₀.lTensor N := TensorProduct.ext' fun _ _ ↦ rfl
  have hπ_eq : π ∘ₗ e.toLinearMap = π₀.lTensor N := TensorProduct.ext' fun n ⟨p, q⟩ ↦ by
    change (ou0ToOU01 R).toLinearMap.lTensor N (n ⊗ₜ p) - (ou1ToOU01 R).toLinearMap.lTensor N (n ⊗ₜ q) =
      n ⊗ₜ (ou0ToOU01 R p - ou1ToOU01 R q); simp [TensorProduct.tmul_sub]
  have hinj : Function.Injective ι := by
    rw [hι_eq]; exact e.injective.comp (LinearMap.lTensor_injective_of_exact_of_flat π₀ hmv.2.2 ι₀ hmv.1 hex₀ N)
  refine ⟨hinj, fun z ↦ ?_⟩; have h1 := _root_.lTensor_exact N hex₀ hmv.2.2 (e.symm z)
  rw [← hπ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at h1
  exact h1.trans ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [hι_eq, LinearMap.comp_apply, hx]; simp [e]⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by rw [← hx, hι_eq, LinearMap.comp_apply]; simp [e]⟩⟩
noncomputable def indToCech01 (M : BMod R) : ((indBToGL2 R).obj M : Type u) →ₗ[R] cech0 R M × cech1 R M :=
  letI := TauCeti.Comodule.cofree R (OGL2 R) M
  LinearMap.prod
    (LinearMap.codRestrict (cech0 R M) ((toOU0 R).toLinearMap.lTensor M ∘ₗ
      (TauCeti.Comodule.induced (gl2ToB R).hom.toCoalgHom M).toSubmodule.subtype)
      fun t ↦ mem_cotensorB_map R (toOU0 R).toLinearMap (toOU_intertwines R (ou0LeftBCoact R)
        fun a ↦ IsLocalization.lift_eq _ a) ((mem_cotensorB_iff R).mpr ((TauCeti.Comodule.mem_induced_iff _).mp t.2)))
    (LinearMap.codRestrict (cech1 R M) ((toOU1 R).toLinearMap.lTensor M ∘ₗ
      (TauCeti.Comodule.induced (gl2ToB R).hom.toCoalgHom M).toSubmodule.subtype)
      fun t ↦ mem_cotensorB_map R (toOU1 R).toLinearMap (toOU_intertwines R (ou1LeftBCoact R)
        fun a ↦ IsLocalization.lift_eq _ a) ((mem_cotensorB_iff R).mpr ((TauCeti.Comodule.mem_induced_iff _).mp t.2)))
private lemma cechDiff_comp_indToCech01 (M : BMod R) : (cechDiff R M).comp (indToCech01 R M) = 0 := by
  ext t; change (ou0ToOU01 R).toLinearMap.lTensor M ((toOU0 R).toLinearMap.lTensor M t.1) -
      (ou1ToOU01 R).toLinearMap.lTensor M ((toOU1 R).toLinearMap.lTensor M t.1) = 0
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
    show (ou0ToOU01 R).toLinearMap ∘ₗ (toOU0 R).toLinearMap = (ou1ToOU01 R).toLinearMap ∘ₗ (toOU1 R).toLinearMap from
      LinearMap.ext fun a ↦ (show ou0ToOU01 R (toOU0 R a) = toOU01 R a from IsLocalization.lift_eq _ a).trans
        (show ou1ToOU01 R (toOU1 R a) = toOU01 R a from IsLocalization.lift_eq _ a).symm, sub_self]
lemma indToCech01_inj_exact (M : BMod R) :
    Function.Injective (indToCech01 R M) ∧ Function.Exact (indToCech01 R M) (cechDiff R M) := by
  have hM := mv_lTensor_exact R M; have hMOB := mv_lTensor_exact R (M ⊗[R] OB R)
  refine ⟨fun t₁ t₂ h ↦ Subtype.ext (hM.1 (Prod.ext (congrArg (fun z : cech0 R M × cech1 R M ↦ (z.1 : M ⊗[R] OU0 R)) h)
    (congrArg (fun z : cech0 R M × cech1 R M ↦ (z.2 : M ⊗[R] OU1 R)) h))), fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ ?_,
    fun ⟨t, ht⟩ ↦ ht ▸ LinearMap.congr_fun (cechDiff_comp_indToCech01 R M) t⟩⟩
  obtain ⟨t, ht⟩ := (hM.2 (x.1, y.1)).mp (congrArg Subtype.val hxy)
  have ht0 : (toOU0 R).toLinearMap.lTensor M t = x.1 := congrArg Prod.fst ht
  have ht1 : (toOU1 R).toLinearMap.lTensor M t = y.1 := congrArg Prod.snd ht
  refine ⟨⟨t, ?_⟩, Prod.ext (Subtype.ext ht0) (Subtype.ext ht1)⟩
  rw [TauCeti.Comodule.mem_induced_iff, ← sub_eq_zero]; apply hMOB.1; rw [map_sub, map_zero, sub_eq_zero]
  change ((toOU0 R).toLinearMap.lTensor (M ⊗[R] OB R) _, (toOU1 R).toLinearMap.lTensor (M ⊗[R] OB R) _) = (_, _)
  refine Prod.ext ?_ ?_ <;> rw [← sub_eq_zero, ← map_sub]
  · change ((toOU0 R).toLinearMap.lTensor (M ⊗[R] OB R)) (((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor
      (OGL2 R) - (TensorProduct.assoc R M (OB R) (OGL2 R)).symm.toLinearMap ∘ₗ (gl2LeftBCoact R).toLinearMap.lTensor M) t) = 0
    rw [← cotensorB_map_apply R (toOU0 R).toLinearMap
      (toOU_intertwines R (ou0LeftBCoact R) fun a ↦ IsLocalization.lift_eq _ a) t, ht0]
    exact LinearMap.mem_ker.mp x.2
  · change ((toOU1 R).toLinearMap.lTensor (M ⊗[R] OB R)) (((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor
      (OGL2 R) - (TensorProduct.assoc R M (OB R) (OGL2 R)).symm.toLinearMap ∘ₗ (gl2LeftBCoact R).toLinearMap.lTensor M) t) = 0
    rw [← cotensorB_map_apply R (toOU1 R).toLinearMap
      (toOU_intertwines R (ou1LeftBCoact R) fun a ↦ IsLocalization.lift_eq _ a) t, ht1]
    exact LinearMap.mem_ker.mp y.2

/-- `Ind_B^{GL₂}(M)` is identified as an `R`-module with `ker(cechDiff R M)`. -/
theorem indBToGL2_equiv_cechKer (M : BMod R) :
    Nonempty (((indBToGL2 R).obj M : Type u) ≃ₗ[R] LinearMap.ker (cechDiff R M)) :=
  let h := indToCech01_inj_exact R M
  ⟨LinearEquiv.ofBijective ((indToCech01 R M).codRestrict _ fun t ↦
      LinearMap.mem_ker.mpr (LinearMap.congr_fun (cechDiff_comp_indToCech01 R M) t))
    ⟨fun _ _ e ↦ h.1 (congrArg Subtype.val e), fun ⟨p, hp⟩ ↦ by
      obtain ⟨t, ht⟩ := (h.2 p).mp (LinearMap.mem_ker.mp hp); exact ⟨t, Subtype.ext ht⟩⟩⟩

noncomputable def cotensorMap {M N : BMod R} (f : M ⟶ N) {A : Type u} [AddCommGroup A] [Module R A]
    (ρA : A →ₗ[R] OB R ⊗[R] A) : cotensorB R M A ρA →ₗ[R] cotensorB R N A ρA :=
  (f.toLinearMap.rTensor A).restrict fun x hx ↦ (mem_cotensorB_iff R).mpr <| by
    calc (TauCeti.Comodule.coact (R := R) (C := OB R) (M := N)).rTensor A (f.toLinearMap.rTensor A x)
        = (f.toLinearMap.rTensor (OB R)).rTensor A ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor A x) := by
            rw [← LinearMap.rTensor_comp_apply, ← f.map_coact, ← LinearMap.rTensor_def, LinearMap.rTensor_comp_apply]
      _ = (f.toLinearMap.rTensor (OB R)).rTensor A ((TensorProduct.assoc R M (OB R) A).symm (ρA.lTensor M x)) := by
            rw [(mem_cotensorB_iff R).mp hx]
      _ = (TensorProduct.assoc R N (OB R) A).symm (ρA.lTensor N (f.toLinearMap.rTensor A x)) := by
            rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
            simpa [LinearMap.rTensor_def] using TensorProduct.map_map_assoc_symm
              f.toLinearMap (LinearMap.id : OB R →ₗ[R] OB R) (LinearMap.id : A →ₗ[R] A) (ρA.lTensor M x)
lemma indToCech01_nat {M N : BMod R} (f : M ⟶ N) (t : (indBToGL2 R).obj M) :
    indToCech01 R N ((indBToGL2 R).map f t) = ((cotensorMap R f _).prodMap (cotensorMap R f _)) (indToCech01 R M t) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
  · first | change (toOU0 R).toLinearMap.lTensor N (TauCeti.Comodule.inducedMap _ f t : N ⊗[R] OGL2 R) =
        f.toLinearMap.rTensor (OU0 R) ((toOU0 R).toLinearMap.lTensor M t.1) |
      change (toOU1 R).toLinearMap.lTensor N (TauCeti.Comodule.inducedMap _ f t : N ⊗[R] OGL2 R) =
        f.toLinearMap.rTensor (OU1 R) ((toOU1 R).toLinearMap.lTensor M t.1)
    rw [TauCeti.Comodule.coe_inducedMap_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
lemma cechDiff_nat {M N : BMod R} (f : M ⟶ N) (p : cech0 R M × cech1 R M) :
    cechDiff R N (((cotensorMap R f _).prodMap (cotensorMap R f _)) p) = cotensorMap R f _ (cechDiff R M p) := Subtype.ext <| by
  change (ou0ToOU01 R).toLinearMap.lTensor N (f.toLinearMap.rTensor (OU0 R) p.1.1) -
      (ou1ToOU01 R).toLinearMap.lTensor N (f.toLinearMap.rTensor (OU1 R) p.2.1) =
    f.toLinearMap.rTensor (OU01 R) ((ou0ToOU01 R).toLinearMap.lTensor M p.1.1 - (ou1ToOU01 R).toLinearMap.lTensor M p.2.1)
  simp only [map_sub, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
private noncomputable def cotensorOBKEquiv (M : BMod R) (K : Type u) [AddCommGroup K] [Module R K] :
    cotensorB R M (OB R ⊗[R] K) ((TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := OB R)).rTensor K) ≃ₗ[R] M ⊗[R] K :=
  let πK : OB R ⊗[R] K →ₗ[R] K := (TensorProduct.lid R K).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := OB R)).rTensor K
  have hmem : ∀ x : M ⊗[R] K, TensorProduct.assoc R M (OB R) K
      ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor K x) ∈ cotensorB R M (OB R ⊗[R] K) _ := fun x ↦
    (mem_cotensorB_iff R).mpr <| by
      let Ψ := (TensorProduct.assoc R (M ⊗[R] OB R) (OB R) K).toLinearMap ∘ₗ
        (TensorProduct.assoc R M (OB R) (OB R)).symm.toLinearMap.rTensor K
      refine x.inductionOn (fun m k ↦ ?_) fun _ _ ha hb ↦ by simp only [map_add] at ha hb ⊢; rw [ha, hb]
      have h1 : ∀ z : M ⊗[R] OB R, (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor (OB R ⊗[R] K)
          (TensorProduct.assoc R M (OB R) K (z ⊗ₜ k)) = Ψ ((TensorProduct.assoc R M (OB R) (OB R))
          ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor (OB R) z) ⊗ₜ k) := fun z ↦
        z.inductionOn (fun _ _ ↦ by simp [Ψ]) fun _ _ ha hb ↦ by simp only [TensorProduct.add_tmul, map_add, ha, hb]
      have h2 : ∀ z : M ⊗[R] OB R, (TensorProduct.assoc R M (OB R) (OB R ⊗[R] K)).symm ((((TensorProduct.assoc R
          (OB R) (OB R) K).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := OB R)).rTensor K).lTensor M)
          (TensorProduct.assoc R M (OB R) K (z ⊗ₜ k))) = Ψ (((Coalgebra.comul (R := R) (A := OB R)).lTensor M z) ⊗ₜ k) :=
        fun z ↦ z.inductionOn (fun _ b ↦ by
          simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
            LinearEquiv.coe_coe, Ψ]
          induction Coalgebra.comul (R := R) (A := OB R) b using TensorProduct.inductionOn with
          | tmul _ _ => simp | add _ _ hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy])
          fun _ _ ha hb ↦ by simp only [TensorProduct.add_tmul, map_add, ha, hb]
      simp [h1, h2]
  { toFun x := πK.lTensor M x.1, map_add' _ _ := map_add _ _ _, map_smul' _ _ := map_smul _ _ _
    invFun x := ⟨TensorProduct.assoc R M (OB R) K ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor K x), hmem x⟩
    left_inv x := Subtype.ext <| by
      have hR : πK.lTensor (M ⊗[R] OB R) ∘ₗ (TensorProduct.assoc R M (OB R) (OB R ⊗[R] K)).symm.toLinearMap ∘ₗ
          ((TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := OB R)).rTensor K).lTensor M =
          (TensorProduct.assoc R M (OB R) K).symm.toLinearMap := by
        refine TensorProduct.ext' fun m u ↦ u.inductionOn (fun b k ↦ ?_)
          fun _ _ ha hb ↦ by simp only [TensorProduct.tmul_add, map_add, ha, hb]
        simpa [Coalgebra.rTensor_counit_comul] using (fun z : OB R ⊗[R] OB R ↦ z.inductionOn
          (fun _ _ ↦ by simp [πK, TensorProduct.smul_tmul]) fun _ _ ha hb ↦ by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb] :
          ∀ z : OB R ⊗[R] OB R, (πK.lTensor (M ⊗[R] OB R)) ((TensorProduct.assoc R M (OB R) (OB R ⊗[R] K)).symm
            (m ⊗ₜ (TensorProduct.assoc R (OB R) (OB R) K) (z ⊗ₜ k))) = (m ⊗ₜ ((TensorProduct.rid R (OB R))
              ((Coalgebra.counit (R := R) (A := OB R)).lTensor (OB R) z))) ⊗ₜ k) (Coalgebra.comul b)
      have htot := congrArg (πK.lTensor (M ⊗[R] OB R)) ((mem_cotensorB_iff R).mp x.2)
      rw [show (πK.lTensor (M ⊗[R] OB R)) ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor (OB R ⊗[R] K) x.1) =
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)).rTensor K (πK.lTensor M x.1) by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply],
        show (πK.lTensor (M ⊗[R] OB R)) ((TensorProduct.assoc R M (OB R) (OB R ⊗[R] K)).symm (((TensorProduct.assoc R
          (OB R) (OB R) K).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := OB R)).rTensor K).lTensor M x.1)) =
          (TensorProduct.assoc R M (OB R) K).symm x.1 by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hR x.1] at htot
      exact (congrArg (TensorProduct.assoc R M (OB R) K) htot).trans ((TensorProduct.assoc R M (OB R) K).apply_symm_apply x.1)
    right_inv x := x.inductionOn (fun m k ↦ by
      have hk := (fun z : M ⊗[R] OB R ↦ z.inductionOn (fun _ _ ↦ by simp [πK, TensorProduct.smul_tmul])
        fun _ _ ha hb ↦ by simp only [TensorProduct.add_tmul, map_add, ha, hb] : ∀ z : M ⊗[R] OB R,
          πK.lTensor M (TensorProduct.assoc R M (OB R) K (z ⊗ₜ k)) =
            ((TensorProduct.rid R M).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := OB R)).lTensor M) z ⊗ₜ k)
        (TauCeti.Comodule.coact m)
      rw [LinearMap.comp_apply, TauCeti.Comodule.lTensor_counit_coact] at hk; simpa using hk)
      fun _ _ ha hb ↦ by simp only [map_add] at ha hb ⊢; rw [ha, hb] }
lemma cotensor_exact_of_triv {A K : Type u} [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]
    [Module.Flat R K] (ρA : A →ₗ[R] OB R ⊗[R] A) (e : A ≃ₗ[R] OB R ⊗[R] K)
    (he : TensorProduct.map LinearMap.id e.toLinearMap ∘ₗ ρA =
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := OB R)).rTensor K ∘ₗ e.toLinearMap) :
    (∀ {M₁ M₂ M₃ : BMod R} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃), Function.Exact f g →
      Function.Exact (cotensorMap R f ρA) (cotensorMap R g ρA)) ∧
    (∀ {M₁ M₂ : BMod R} (f : M₁ ⟶ M₂), Function.Injective f → Function.Injective (cotensorMap R f ρA)) := by
  let ψ (M : BMod R) : cotensorB R M A ρA ≃ₗ[R] M ⊗[R] K :=
    (LinearEquiv.ofBijective ((e.toLinearMap.lTensor M).restrict fun x hx ↦ mem_cotensorB_map R e.toLinearMap he.symm hx)
      ⟨fun _ _ h ↦ Subtype.ext ((e.lTensor M).injective (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ ⟨⟨(e.symm.toLinearMap.lTensor M) y, mem_cotensorB_map R e.symm.toLinearMap
          (LinearMap.ext fun z ↦ by
            have h1 := congrArg (TensorProduct.map LinearMap.id e.symm.toLinearMap) (LinearMap.congr_fun he (e.symm z))
            dsimp only [LinearMap.comp_apply] at h1 ⊢
            rw [← LinearMap.comp_apply (f := TensorProduct.map _ e.symm.toLinearMap), ← TensorProduct.map_comp,
              LinearMap.comp_id, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
              TensorProduct.map_id, LinearMap.id_apply] at h1; simpa [LinearMap.comp_apply] using h1) hy⟩,
          Subtype.ext (by simp [← LinearMap.lTensor_comp_apply])⟩⟩).trans (cotensorOBKEquiv R M K)
  have hnat : ∀ {M N : BMod R} (f : M ⟶ N) (x : cotensorB R M A ρA),
      ψ N (cotensorMap R f ρA x) = f.toLinearMap.rTensor K (ψ M x) := fun f x ↦ by
    change ((TensorProduct.lid R K).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := OB R)).rTensor K).lTensor _
      (e.toLinearMap.lTensor _ (f.toLinearMap.rTensor A x.1)) = f.toLinearMap.rTensor K (((TensorProduct.lid R K).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := OB R)).rTensor K).lTensor _ (e.toLinearMap.lTensor _ x.1))
    rw [← LinearMap.comp_apply (g := f.toLinearMap.rTensor A), LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, ← LinearMap.comp_apply (g := f.toLinearMap.rTensor (OB R ⊗[R] K)), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  refine ⟨fun f g hex y ↦ ?_, fun f hf x y h ↦ ?_⟩
  · have h1 := Module.Flat.rTensor_exact K hex (ψ _ y); erw [← hnat g y, (ψ _).map_eq_zero_iff] at h1
    exact h1.trans ⟨fun ⟨x, hx⟩ ↦ ⟨(ψ _).symm x, (ψ _).injective (by erw [hnat f, (ψ _).apply_symm_apply, hx])⟩,
      fun ⟨x, hx⟩ ↦ ⟨ψ _ x, by erw [← hnat f, hx]⟩⟩
  · have h1 := congrArg (ψ _) h; rw [hnat f, hnat f] at h1
    exact (ψ _).injective (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf h1)

end RationalGL2
