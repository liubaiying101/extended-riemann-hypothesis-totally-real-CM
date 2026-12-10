module

public import Lib.HilbertModularForms.Geometry.Engine.FiniteGroupQuotientHMF
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.ScalarQuotient
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat

/-! # Scheme-to-`FlatCechDatum` Engine, Graded Multiplication, and Finite-Group / Galois Descent -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section SchemeCechDatum

/-- Over a flat `O`-scheme `Y`, sections of an invertible sheaf `ℒ` on any affine open `V` are flat over `O`. -/
theorem flat_sections_of_flat_invertible (O : Type) [CommRing O] {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of O)) [Flat sY] (ℒ : InvertibleSheaf Y) {V : Y.Opens} (hV : IsAffineOpen V) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℒ.obj V; Module.Flat O Γ(ℒ.obj, V) := by
  let : Y.Over (Spec (.of O)) := ⟨sY⟩; let : Algebra O Γ(Y, V) := ((Y.baseRingToStructurePresheaf O).app (op V)).hom.toAlgebra
  have : Module.Flat O Γ(Y, V) := RingHom.flat_algebraMap_iff.mp <| by
    change ((Y.baseRingToStructurePresheaf O).app (op V)).hom.Flat
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) (Flat.flat_appLE sY (isAffineOpen_top _) hV le_top)
  refine Scheme.Modules.flat_sections_of_flat_stalk O ℒ.obj hV fun x ↦ ?_
  have := hV.isLocalization_stalk x; have := Y.isScalarTower_base_section_stalk O x
  have : Module.Flat Γ(Y, V) (Y.presheaf.stalk x.1) := IsLocalization.flat _ (hV.primeIdealOf x).asIdeal.primeCompl
  have : Module.Flat O (Y.presheaf.stalk x.1) := Module.Flat.trans O Γ(Y, V) _
  have : Module.Free (Y.presheaf.stalk x.1) (ℒ.obj.presheaf.stalk x.1) := Scheme.Modules.free_stalk_of_isInvertible ℒ.obj x.1
  exact Module.Flat.trans O (Y.presheaf.stalk x.1) (ℒ.obj.presheaf.stalk x.1)

/-- `O`-linear restriction map `Γ(ℱ, W) →ₗ[O] Γ(ℱ, V)` on sections. -/
@[reducible] def schemeRes (O : Type) [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))] (ℱ : Y.Modules) {V W : Y.Opens} (ι : V ⟶ W) :
    letI := Scheme.Modules.sectionsBaseModule O ℱ W; letI := Scheme.Modules.sectionsBaseModule O ℱ V; Γ(ℱ, W) →ₗ[O] Γ(ℱ, V) :=
  (((Scheme.Modules.sectionsBasePresheafFunctor O).obj ℱ).map ι.op).hom
/-- Čech `FlatCechDatum O` attached to `ℱ` on `Y ⟶ Spec O` and an affine open cover `U`. -/
@[reducible] def schemeCechDatum (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (_hU : ⨆ i, U i = ⊤) (ℱ : Y.Modules)
    (hflatM : ∀ i : I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); Module.Flat O Γ(ℱ, U i))
    (hflatN : ∀ p : I × I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U p.1 ⊓ U p.2); Module.Flat O Γ(ℱ, U p.1 ⊓ U p.2)) : FlatCechDatum O :=
  { I := I, J := I × I, M := fun i ↦ Γ(ℱ, U i), N := fun p ↦ Γ(ℱ, U p.1 ⊓ U p.2)
    instModM := letI : Y.Over (Spec (.of O)) := ⟨sY⟩; fun i ↦ Scheme.Modules.sectionsBaseModule O ℱ (U i), instFlatM := hflatM
    instModN := letI : Y.Over (Spec (.of O)) := ⟨sY⟩; fun p ↦ Scheme.Modules.sectionsBaseModule O ℱ (U p.1 ⊓ U p.2), instFlatN := hflatN
    δ := letI : Y.Over (Spec (.of O)) := ⟨sY⟩; Scheme.Modules.sectionsDiffPiBaseLinear O ℱ U (fun p : I × I ↦ U p.1 ⊓ U p.2) Prod.fst Prod.snd (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) }
open Classical in
lemma schemeCechDiff_apply {O : Type} [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) (ℱ : Y.Modules) {hflatM hflatN}
    {B : Type} [AddCommGroup B] [Module O B] (x : ∀ i : I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); B ⊗[O] Γ(ℱ, U i)) (i j : I) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); letI := Scheme.Modules.sectionsBaseModule O ℱ (U j); letI := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j)
    cechDiff (schemeCechDatum O sY U hU ℱ hflatM hflatN) B x (i, j) =
      LinearMap.lTensor B (schemeRes O ℱ (homOfLE (inf_le_left : U i ⊓ U j ≤ U i))) (x i) - LinearMap.lTensor B (schemeRes O ℱ (homOfLE (inf_le_right : U i ⊓ U j ≤ U j))) (x j) := by
  let : Y.Over (Spec (.of O)) := ⟨sY⟩; let := Scheme.Modules.sectionsBaseModule O ℱ (U i); let := Scheme.Modules.sectionsBaseModule O ℱ (U j); let := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j)
  let := (schemeCechDatum O sY U hU ℱ hflatM hflatN).instModM; let := (schemeCechDatum O sY U hU ℱ hflatM hflatN).instModN
  have hE : ∀ (k : I) (m : Γ(ℱ, U k)), (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry k (i, j) m =
      ℱ.presheaf.map (homOfLE inf_le_left).op (Pi.single (M := fun r ↦ Γ(ℱ, U r)) k m i) - ℱ.presheaf.map (homOfLE inf_le_right).op (Pi.single (M := fun r ↦ Γ(ℱ, U r)) k m j) := fun k m ↦ by
    change ((LinearMap.proj ((i, j) : I × I)).comp ((schemeCechDatum O sY U hU ℱ hflatM hflatN).δ.comp (LinearMap.single O (fun r ↦ Γ(ℱ, U r)) k))) m = _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply]; dsimp only [schemeCechDatum]; rw [Scheme.Modules.sectionsDiffPiBaseLinear_apply]; rfl
  have hlSub : ∀ {M : Type} [AddCommGroup M] [Module O M] (f₁ f₂ : M →ₗ[O] Γ(ℱ, U i ⊓ U j)) (u : B ⊗[O] M), LinearMap.lTensor B (f₁ - f₂) u = LinearMap.lTensor B f₁ u - LinearMap.lTensor B f₂ u :=
    fun f₁ f₂ u ↦ by induction u using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
  have hzero : ∀ k : I, k ≠ i → k ≠ j → (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry k (i, j) = 0 := fun k hki hkj ↦ LinearMap.ext fun m ↦ by
    change (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry k (i, j) m = 0; rw [hE k m, Pi.single_eq_of_ne (Ne.symm hki), Pi.single_eq_of_ne (Ne.symm hkj), map_zero, map_zero, sub_self]
  simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [hzero k hk hk, LinearMap.lTensor_zero, LinearMap.zero_apply]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [show (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry i (i, i) = schemeRes O ℱ (homOfLE inf_le_left) - schemeRes O ℱ (homOfLE inf_le_right) from LinearMap.ext fun m ↦ (hE i m).trans (by rw [Pi.single_eq_same]; rfl), hlSub]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk), LinearMap.lTensor_zero, LinearMap.zero_apply]), add_zero]
    rw [show (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry i (i, j) = schemeRes O ℱ (homOfLE inf_le_left) from LinearMap.ext fun m ↦ (hE i m).trans (by rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), map_zero, sub_zero]; rfl),
      show (schemeCechDatum O sY U hU ℱ hflatM hflatN).entry j (i, j) = -schemeRes O ℱ (homOfLE inf_le_right) from LinearMap.ext fun m ↦ (hE j m).trans (by rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, map_zero, zero_sub]; rfl),
      ← zero_sub (schemeRes O ℱ (homOfLE inf_le_right)), hlSub, LinearMap.lTensor_zero, LinearMap.zero_apply, zero_sub, sub_eq_add_neg]

def schemeCechEquiv {O : Type} [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤)
    (ℱ ℱ' : Y.Modules) {hflatM hflatN} {B : Type} [AddCommGroup B] [Module O B]
    (eM : ∀ i : I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); letI := Scheme.Modules.sectionsBaseModule O ℱ' (U i); B ⊗[O] Γ(ℱ, U i) ≃ₗ[O] Γ(ℱ', U i))
    (eN : ∀ i j : I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j); letI := Scheme.Modules.sectionsBaseModule O ℱ' (U i ⊓ U j); B ⊗[O] Γ(ℱ, U i ⊓ U j) ≃ₗ[O] Γ(ℱ', U i ⊓ U j))
    (hcomm : ∀ (x : ∀ i : I, letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); B ⊗[O] Γ(ℱ, U i)) (i j : I),
      eN i j (cechDiff (schemeCechDatum O sY U hU ℱ hflatM hflatN) B x (i, j)) = ℱ'.presheaf.map (homOfLE inf_le_left).op (eM i (x i)) - ℱ'.presheaf.map (homOfLE inf_le_right).op (eM j (x j))) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; cechSections (schemeCechDatum O sY U hU ℱ hflatM hflatN) B ≃ₗ[O] Γ(ℱ', ⊤) :=
  letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI : Algebra O Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  haveI : IsScalarTower O Γ(Y, ⊤) Γ(ℱ', ⊤) := .of_algebraMap_smul fun r s ↦ (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul O Y ℱ' r s).symm
  letI (i : I) : Module O Γ(ℱ, U i) := Scheme.Modules.sectionsBaseModule O ℱ (U i); letI (i : I) : Module O Γ(ℱ', U i) := Scheme.Modules.sectionsBaseModule O ℱ' (U i)
  let resFun (q : Γ(ℱ', ⊤)) : ∀ i : I, B ⊗[O] Γ(ℱ, U i) := fun i ↦ (eM i).symm (ℱ'.presheaf.map (homOfLE le_top).op q)
  let res : Γ(ℱ', ⊤) →ₗ[O] cechSections (schemeCechDatum O sY U hU ℱ hflatM hflatN) B :=
    { toFun := fun q ↦ ⟨resFun q, LinearMap.mem_ker.mpr <| funext fun p ↦ (by rcases show I × I from p with ⟨i, j⟩; exact (eN i j).injective <| (hcomm (resFun q) i j).trans <| by dsimp only [resFun]; rw [(eM i).apply_symm_apply, (eM j).apply_symm_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, homOfLE_comp, homOfLE_comp, sub_self, Pi.zero_apply, map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun (i : I) ↦ (by dsimp only [resFun]; rw [map_add, map_add]; rfl)
      map_smul' := fun r q ↦ Subtype.ext <| funext fun (i : I) ↦ (by have hm := congrFun ((Scheme.Modules.sectionsRestrictPiBaseLinear O ℱ' U (fun _ ↦ le_top)).map_smul r q) i; simp only [Scheme.Modules.sectionsRestrictPiBaseLinear_apply, Pi.smul_apply] at hm; dsimp only [resFun]; rw [hm, map_smul]; rfl) }
  (LinearEquiv.ofBijective res (by
    have hex := Scheme.Modules.exact_sectionsRestrictPiBaseLinear O ℱ' U (fun p : I × I ↦ U p.1 ⊓ U p.2) Prod.fst Prod.snd (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) (fun _ ↦ le_top) hU.ge (fun i j ↦ ⟨(i, j), rfl, rfl, le_rfl⟩)
    refine ⟨fun q₁ q₂ h ↦ Scheme.Modules.sectionsRestrictPiBaseLinear_injective O ℱ' U (fun _ ↦ le_top) hU.ge (funext fun i ↦ by simpa [res, resFun] using congrArg (eM i) (congrFun (congrArg (fun z : cechSections _ _ ↦ z.1) h) i)), fun x ↦ ?_⟩
    obtain ⟨q, hq⟩ := (hex (fun i ↦ eM i (x.1 i))).mp <| funext fun ⟨i, j⟩ ↦ by
      rw [Scheme.Modules.sectionsDiffPiBaseLinear_apply]; change ℱ'.presheaf.map (homOfLE inf_le_left).op (eM i (x.1 i)) - ℱ'.presheaf.map (homOfLE inf_le_right).op (eM j (x.1 j)) = 0
      rw [← hcomm x.1 i j, show cechDiff (schemeCechDatum O sY U hU ℱ hflatM hflatN) B x.1 (i, j) = 0 from congrFun (LinearMap.mem_ker.mp x.2) (i, j), map_zero]
    exact ⟨q, Subtype.ext <| funext fun (i : I) ↦ (eM i).injective <| by change (eM i) (resFun q i) = eM i (x.1 i); dsimp only [resFun]; rw [(eM i).apply_symm_apply, ← Scheme.Modules.sectionsRestrictPiBaseLinear_apply O ℱ' U (fun _ ↦ le_top) q i]; exact congrFun hq i⟩)).symm

private lemma lid_lTensor {O M N : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    (f : M →ₗ[O] N) (u : O ⊗[O] M) : TensorProduct.lid O N (LinearMap.lTensor O f u) = f (TensorProduct.lid O M u) := by
  induction u using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Canonical `O`-linear isomorphism `cechSections (schemeCechDatum ...) O ≃ₗ[O] Γ(ℱ, ⊤)`. -/
def schemeCechSectionsEquivGlobal (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O))
    {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) (ℱ : Y.Modules) (hflatM) (hflatN) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; cechSections (schemeCechDatum O sY U hU ℱ hflatM hflatN) O ≃ₗ[O] Γ(ℱ, ⊤) :=
  letI : Y.Over (Spec (.of O)) := ⟨sY⟩
  schemeCechEquiv sY U hU ℱ ℱ (fun i ↦ letI := Scheme.Modules.sectionsBaseModule O ℱ (U i); TensorProduct.lid O Γ(ℱ, U i))
    (fun i j ↦ letI := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j); TensorProduct.lid O Γ(ℱ, U i ⊓ U j)) fun x i j ↦ by
      let := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j); let := Scheme.Modules.sectionsBaseModule O ℱ (U i); let := Scheme.Modules.sectionsBaseModule O ℱ (U j)
      rw [schemeCechDiff_apply sY, map_sub, lid_lTensor, lid_lTensor]; rfl

/-- Base-change along any injective `O`-linear map `B₁ →ₗ[O] B₂` is injective on `cechSections`. -/
theorem schemeCechSections_baseChange_inj_of_flat (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O))
    {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) (ℱ : Y.Modules) {hflatM hflatN}
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] {f : B₁ →ₗ[O] B₂} (hf : Function.Injective f) :
    Function.Injective (cechMap (schemeCechDatum O sY U hU ℱ hflatM hflatN) f) := cechMap_injective_of_injective _ hf

/-- For a nonzerodivisor `ϖ : O` over a domain `O`, `ker(cechMap D (mk (ϖ))) = (ϖ) • ⊤`. -/
theorem schemeCechSections_ker_mod_unif {O : Type} [CommRing O] [IsDomain O] (D : FlatCechDatum O) {ϖ : O} (hϖ : ϖ ≠ 0) :
    LinearMap.ker (cechMap D (Ideal.span {ϖ}).mkQ) = Ideal.span {ϖ} • (⊤ : Submodule O (cechSections D O)) := by
  let mulϖ : O →ₗ[O] O := LinearMap.lsmul O O ϖ
  have hex : Function.Exact mulϖ (Ideal.span {ϖ}).mkQ := fun r ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by simpa [mulϖ, mul_comm] using ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by simpa [mulϖ, mul_comm] using ha.symm⟩⟩
  have hcech := cechMap_exact_of_shortExact D (mul_right_injective₀ hϖ) (Submodule.mkQ_surjective _) hex
  have hmul : cechMap D mulϖ = ϖ • LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| funext fun i ↦ by
    change LinearMap.rTensor (D.M i) mulϖ (x.1 i) = ϖ • x.1 i
    induction x.1 i using TensorProduct.inductionOn with | tmul _ _ => simp [mulϖ, TensorProduct.smul_tmul', smul_eq_mul] | add _ _ hu hv => simp [map_add, smul_add, hu, hv]
  ext x; rw [LinearMap.mem_ker, hcech, hmul]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top,
    fun hx ↦ Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp_all [smul_add]⟩)⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr; exact ⟨c • m, by simp only [LinearMap.smul_apply, LinearMap.id_apply, ← mul_smul]⟩

def modUnifOpenEquiv {O : Type} [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))] (ℱ : Y.Modules) [ℱ.IsQuasicoherent] (ϖ : O) {W : Y.Opens} (hW : IsAffineOpen W) :
    letI := Scheme.Modules.sectionsBaseModule O ℱ W; letI := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) W
    (O ⧸ Ideal.span {ϖ}) ⊗[O] Γ(ℱ, W) ≃ₗ[O] Γ(ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ), W) := by
  let ϖY := Scheme.Modules.baseRingToGlobalSections O Y ϖ; let 𝒬 := ℱ.scalarQuotient ϖY
  letI : Module O Γ(ℱ, W) := Scheme.Modules.sectionsBaseModule O ℱ W; letI : Module O Γ(𝒬, W) := Scheme.Modules.sectionsBaseModule O 𝒬 W
  haveI : 𝒬.IsQuasicoherent := isQuasicoherent_cokernel_globalSectionsSmul ℱ ϖY
  have hsurj := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (cokernel.π (ℱ.globalSectionsSmul ϖY)) W hW
  let πW : Γ(ℱ, W) →ₗ[O] Γ(𝒬, W) := { toFun := (cokernel.π (ℱ.globalSectionsSmul ϖY)).app W, map_add' := map_add _, map_smul' := fun _ _ ↦ (cokernel.π (ℱ.globalSectionsSmul ϖY)).app_smul _ _ }
  have hsm : ∀ t : Γ(ℱ, W), (ℱ.globalSectionsSmul ϖY).app W t = ϖ • t := fun t ↦ by change (ℱ.globalSectionsSmul ϖY).app W t = ((Y.baseRingToStructurePresheaf O).app (op W)) ϖ • t; rw [Scheme.Modules.globalSectionsSmul_app, Scheme.baseRingToStructurePresheaf_app]; rfl
  have hwd : ∀ s₁ s₂ : Γ(ℱ, W), s₁ - s₂ ∈ LinearMap.range ((Scheme.Modules.sectionsFunctor W).map (ℱ.globalSectionsSmul ϖY)).hom → (1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] s₁ = (1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] s₂ := by
    rintro s₁ s₂ ⟨t, ht⟩; let t' : Γ(ℱ, W) := t; have ht' : s₁ - s₂ = ϖ • t' := ht.symm.trans (hsm t'); rw [sub_eq_iff_eq_add] at ht'
    have h0 : ϖ • (1 : O ⧸ Ideal.span {ϖ}) = 0 := by rw [Algebra.smul_def, mul_one]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [ht', TensorProduct.tmul_add, ← TensorProduct.smul_tmul, h0, TensorProduct.zero_tmul, zero_add]
  let invF : Γ(𝒬, W) →ₗ[O] (O ⧸ Ideal.span {ϖ}) ⊗[O] Γ(ℱ, W) :=
    { toFun := fun q ↦ Quotient.liftOn' (Scheme.Modules.sectionsCokernelEquiv (ℱ.globalSectionsSmul ϖY) hW q) (fun s ↦ (1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] s) (fun s₁ s₂ h ↦ hwd s₁ s₂ ((Submodule.quotientRel_def _).mp h))
      map_add' := fun q₁ q₂ ↦ (by obtain ⟨s₁, rfl⟩ := hsurj q₁; obtain ⟨s₂, rfl⟩ := hsurj q₂; rw [← map_add]; dsimp only; erw [Scheme.Modules.sectionsCokernelEquiv_π_app, Scheme.Modules.sectionsCokernelEquiv_π_app, Scheme.Modules.sectionsCokernelEquiv_π_app]; exact TensorProduct.tmul_add _ _ _)
      map_smul' := fun r q ↦ (by obtain ⟨s, rfl⟩ := hsurj q; change Quotient.liftOn' (Scheme.Modules.sectionsCokernelEquiv (ℱ.globalSectionsSmul ϖY) hW (r • πW s)) _ _ = r • Quotient.liftOn' (Scheme.Modules.sectionsCokernelEquiv (ℱ.globalSectionsSmul ϖY) hW (πW s)) _ _; rw [← πW.map_smul r s]; dsimp only [πW, LinearMap.coe_mk, AddHom.coe_mk]; erw [Scheme.Modules.sectionsCokernelEquiv_π_app, Scheme.Modules.sectionsCokernelEquiv_π_app]; change (1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] (r • s) = r • ((1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] s); rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']) }
  let toF : (O ⧸ Ideal.span {ϖ}) ⊗[O] Γ(ℱ, W) →ₗ[O] Γ(𝒬, W) := TensorProduct.lift (Submodule.liftQ _
    { toFun := fun r ↦ r • πW, map_add' := fun _ _ ↦ by ext; simp [add_smul], map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
    fun r hr ↦ LinearMap.ext fun s ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr; change (ϖ * c) • πW s = 0; rw [mul_comm ϖ c, mul_smul, ← πW.map_smul ϖ, ← hsm s]
      have h0 : πW ((ℱ.globalSectionsSmul ϖY).app W s) = 0 := by change ((ℱ.globalSectionsSmul ϖY ≫ cokernel.π (ℱ.globalSectionsSmul ϖY)).app W) s = 0; rw [cokernel.condition]; rfl
      rw [h0, smul_zero])
  refine LinearEquiv.ofLinearMap toF invF
    (by ext q; obtain ⟨s, rfl⟩ := hsurj q; change toF (Quotient.liftOn' (Scheme.Modules.sectionsCokernelEquiv (ℱ.globalSectionsSmul ϖY) hW ((cokernel.π (ℱ.globalSectionsSmul ϖY)).app W s)) _ _) = _; erw [Scheme.Modules.sectionsCokernelEquiv_π_app]; change (1 : O) • πW s = _; rw [one_smul]; rfl)
    (TensorProduct.ext' fun q s ↦ by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; change invF (r • πW s) = _; rw [← πW.map_smul r s]; change Quotient.liftOn' (Scheme.Modules.sectionsCokernelEquiv (ℱ.globalSectionsSmul ϖY) hW ((cokernel.π (ℱ.globalSectionsSmul ϖY)).app W (r • s))) _ _ = _; erw [Scheme.Modules.sectionsCokernelEquiv_π_app]; change (1 : O ⧸ Ideal.span {ϖ}) ⊗ₜ[O] (r • s) = _; rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl)

private lemma modUnifOpenEquiv_tmul {O : Type} [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))] (ℱ : Y.Modules) [ℱ.IsQuasicoherent] (ϖ : O) {W : Y.Opens} (hW : IsAffineOpen W) (r : O) (s : Γ(ℱ, W)) :
    letI := Scheme.Modules.sectionsBaseModule O ℱ W; letI := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) W
    modUnifOpenEquiv ℱ ϖ hW ((Ideal.span {ϖ}).mkQ r ⊗ₜ[O] s) = (cokernel.π (ℱ.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections O Y ϖ))).app W (r • s) := by
  let := Scheme.Modules.sectionsBaseModule O ℱ W; let := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) W
  exact ((cokernel.π (ℱ.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections O Y ϖ))).app_smul _ s).symm
private lemma modUnifOpenEquiv_map {O : Type} [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))] (ℱ : Y.Modules) [ℱ.IsQuasicoherent] (ϖ : O) {V W : Y.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (i : V ⟶ W)
    (u : letI := Scheme.Modules.sectionsBaseModule O ℱ W; (O ⧸ Ideal.span {ϖ}) ⊗[O] Γ(ℱ, W)) :
    letI := Scheme.Modules.sectionsBaseModule O ℱ W; letI := Scheme.Modules.sectionsBaseModule O ℱ V; letI := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) V; letI := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) W
    (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)).presheaf.map i.op (modUnifOpenEquiv ℱ ϖ hW u) = modUnifOpenEquiv ℱ ϖ hV (LinearMap.lTensor (O ⧸ Ideal.span {ϖ}) (schemeRes O ℱ i) u) := by
  let := Scheme.Modules.sectionsBaseModule O ℱ W; let := Scheme.Modules.sectionsBaseModule O ℱ V; let := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) V; let := Scheme.Modules.sectionsBaseModule O (ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ)) W
  induction u using TensorProduct.inductionOn with
  | tmul q s => obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ q; rw [LinearMap.lTensor_tmul, modUnifOpenEquiv_tmul, modUnifOpenEquiv_tmul, ← Scheme.Modules.Hom.naturality_apply]; change (cokernel.π (ℱ.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections O Y ϖ))).app V (schemeRes O ℱ i (r • s)) = _; rw [(schemeRes O ℱ i).map_smul]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
/-- For `B = O ⧸ Ideal.span {ϖ}` and quasi-coherent `ℱ` on `Y ⟶ Spec O`, `cechSections D B ≃ₗ[O] Γ(ℱ / ϖ ℱ, ⊤)`. -/
def schemeCechSections_mod_unif_equiv (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) (hUa : ∀ i, IsAffineOpen (U i)) (hUai : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (ℱ : Y.Modules) [ℱ.IsQuasicoherent] (hflatM) (hflatN) (ϖ : O) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; cechSections (schemeCechDatum O sY U hU ℱ hflatM hflatN) (O ⧸ Ideal.span {ϖ}) ≃ₗ[O] Γ(ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ), ⊤) :=
  letI : Y.Over (Spec (.of O)) := ⟨sY⟩; let 𝒬 := ℱ.scalarQuotient (Scheme.Modules.baseRingToGlobalSections O Y ϖ); haveI : 𝒬.IsQuasicoherent := isQuasicoherent_cokernel_globalSectionsSmul ℱ _
  schemeCechEquiv sY U hU ℱ 𝒬 (fun i ↦ modUnifOpenEquiv ℱ ϖ (hUa i)) (fun i j ↦ modUnifOpenEquiv ℱ ϖ (hUai i j)) fun x i j ↦ by
    let := Scheme.Modules.sectionsBaseModule O ℱ (U i ⊓ U j); let := Scheme.Modules.sectionsBaseModule O ℱ (U i); let := Scheme.Modules.sectionsBaseModule O ℱ (U j); let := Scheme.Modules.sectionsBaseModule O 𝒬 (U i ⊓ U j)
    rw [schemeCechDiff_apply sY, map_sub, ← modUnifOpenEquiv_map ℱ ϖ (hUai i j) (hUa i) (homOfLE inf_le_left) (x i), ← modUnifOpenEquiv_map ℱ ϖ (hUai i j) (hUa j) (homOfLE inf_le_right) (x j)]
theorem schemeCechSections_mod_unif_compat (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) (hUa : ∀ i, IsAffineOpen (U i)) (hUai : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (ℱ : Y.Modules) [ℱ.IsQuasicoherent] {hflatM hflatN} (ϖ : O) (x : cechSections (schemeCechDatum O sY U hU ℱ hflatM hflatN) O) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩
    schemeCechSections_mod_unif_equiv O sY U hU hUa hUai ℱ hflatM hflatN ϖ (cechMap (schemeCechDatum O sY U hU ℱ hflatM hflatN) ((Ideal.span {ϖ}).mkQ) x) =
      (cokernel.π (ℱ.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections O Y ϖ))).app ⊤ (schemeCechSectionsEquivGlobal O sY U hU ℱ hflatM hflatN x) := by
  let : Y.Over (Spec (.of O)) := ⟨sY⟩; let ϖY := Scheme.Modules.baseRingToGlobalSections O Y ϖ; let 𝒬 := ℱ.scalarQuotient ϖY
  let e := schemeCechSections_mod_unif_equiv O sY U hU hUa hUai ℱ hflatM hflatN ϖ; let e0 := schemeCechSectionsEquivGlobal O sY U hU ℱ hflatM hflatN
  apply e.symm.injective; rw [e.symm_apply_apply]; obtain ⟨s, rfl⟩ := e0.symm.surjective x; rw [e0.apply_symm_apply]
  refine Subtype.ext <| funext fun i ↦ (modUnifOpenEquiv ℱ ϖ (hUa i)).injective ?_; let := Scheme.Modules.sectionsBaseModule O ℱ (U i)
  have h1 : modUnifOpenEquiv ℱ ϖ (hUa i) ((e.symm ((cokernel.π (ℱ.globalSectionsSmul ϖY)).app ⊤ s)).1 i) = 𝒬.presheaf.map (homOfLE le_top).op ((cokernel.π (ℱ.globalSectionsSmul ϖY)).app ⊤ s) := by
    dsimp only [e, schemeCechSections_mod_unif_equiv, schemeCechEquiv]; exact (modUnifOpenEquiv ℱ ϖ (hUa i)).apply_symm_apply _
  have h2 : (cechMap (schemeCechDatum O sY U hU ℱ hflatM hflatN) ((Ideal.span {ϖ}).mkQ) (e0.symm s)).1 i = LinearMap.rTensor Γ(ℱ, U i) ((Ideal.span {ϖ}).mkQ) ((1 : O) ⊗ₜ[O] ℱ.presheaf.map (homOfLE le_top).op s) := rfl
  rw [h1, ← Scheme.Modules.Hom.naturality_apply, h2, LinearMap.rTensor_tmul, modUnifOpenEquiv_tmul, one_smul]
end SchemeCechDatum

section CechMul
variable {O : Type} [CommRing O]

/-- Base-changed `O`-bilinear pairing `(A ⊗ M₁) →ₗ[O] (A ⊗ M₂) →ₗ[O] (A ⊗ M₁₂)`. -/
def tensorBilinear (O A : Type) [CommRing O] [CommRing A] [Algebra O A] {M₁ M₂ M₁₂ : Type} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂] [AddCommGroup M₁₂] [Module O M₁₂]
    (μ : M₁ →ₗ[O] M₂ →ₗ[O] M₁₂) : (A ⊗[O] M₁) →ₗ[O] (A ⊗[O] M₂) →ₗ[O] (A ⊗[O] M₁₂) :=
  let mulLeft (a₁ : A) (m₁ : M₁) : A ⊗[O] M₂ →ₗ[O] A ⊗[O] M₁₂ := TensorProduct.lift <| LinearMap.mk₂ O (fun a₂ m₂ ↦ (a₁ * a₂) ⊗ₜ[O] μ m₁ m₂)
    (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul]) (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul'])
  TensorProduct.lift <| LinearMap.mk₂ O mulLeft (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mulLeft, add_mul, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mulLeft, Algebra.smul_mul_assoc, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mulLeft, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp only [mulLeft, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul]; rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul'])

@[simp] theorem tensorBilinear_tmul (O A : Type) [CommRing O] [CommRing A] [Algebra O A] {M₁ M₂ M₁₂ : Type} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂] [AddCommGroup M₁₂] [Module O M₁₂]
    (μ : M₁ →ₗ[O] M₂ →ₗ[O] M₁₂) (a₁ a₂ : A) (m₁ : M₁) (m₂ : M₂) : tensorBilinear O A μ (a₁ ⊗ₜ[O] m₁) (a₂ ⊗ₜ[O] m₂) = (a₁ * a₂) ⊗ₜ[O] μ m₁ m₂ := by simp [tensorBilinear]
lemma rTensor_tensorBilinear {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] [Algebra O A₁] [Algebra O A₂] (φ : A₁ →ₐ[O] A₂) {M₁ M₂ M₁₂ : Type} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂] [AddCommGroup M₁₂] [Module O M₁₂]
    (μ : M₁ →ₗ[O] M₂ →ₗ[O] M₁₂) (u₁ : A₁ ⊗[O] M₁) (u₂ : A₁ ⊗[O] M₂) :
    LinearMap.rTensor M₁₂ φ.toLinearMap (tensorBilinear O A₁ μ u₁ u₂) = tensorBilinear O A₂ μ (LinearMap.rTensor M₁ φ.toLinearMap u₁) (LinearMap.rTensor M₂ φ.toLinearMap u₂) := by
  induction u₁ using TensorProduct.inductionOn with
  | tmul _ _ => induction u₂ using TensorProduct.inductionOn with | tmul _ _ => simp [map_mul] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
lemma lTensor_tensorBilinear {A : Type} [CommRing A] [Algebra O A] {M₁ M₂ M₁₂ N₁ N₂ N₁₂ : Type} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂] [AddCommGroup M₁₂] [Module O M₁₂] [AddCommGroup N₁] [Module O N₁] [AddCommGroup N₂] [Module O N₂] [AddCommGroup N₁₂] [Module O N₁₂]
    (f₁ : M₁ →ₗ[O] N₁) (f₂ : M₂ →ₗ[O] N₂) (f₁₂ : M₁₂ →ₗ[O] N₁₂) (μM : M₁ →ₗ[O] M₂ →ₗ[O] M₁₂) (μN : N₁ →ₗ[O] N₂ →ₗ[O] N₁₂) (h : ∀ m₁ m₂, f₁₂ (μM m₁ m₂) = μN (f₁ m₁) (f₂ m₂)) (u₁ : A ⊗[O] M₁) (u₂ : A ⊗[O] M₂) :
    LinearMap.lTensor A f₁₂ (tensorBilinear O A μM u₁ u₂) = tensorBilinear O A μN (LinearMap.lTensor A f₁ u₁) (LinearMap.lTensor A f₂ u₂) := by
  induction u₁ using TensorProduct.inductionOn with
  | tmul _ _ => induction u₂ using TensorProduct.inductionOn with | tmul _ _ => simp [h] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
/-- Base-changed multiplication on `cechSections` given chartwise bilinear maps preserving `ker δ`. -/
def cechMul {D₁ D₂ D₁₂ : FlatCechDatum O} (e₁ : D₁₂.I → D₁.I) (e₂ : D₁₂.I → D₂.I) (μ : ∀ i : D₁₂.I, D₁.M (e₁ i) →ₗ[O] D₂.M (e₂ i) →ₗ[O] D₁₂.M i)
    (A : Type) [CommRing A] [Algebra O A] (hker : ∀ (x₁ : cechSections D₁ A) (x₂ : cechSections D₂ A), (fun i ↦ tensorBilinear O A (μ i) (x₁.1 (e₁ i)) (x₂.1 (e₂ i))) ∈ LinearMap.ker (cechDiff D₁₂ A)) :
    cechSections D₁ A →ₗ[O] cechSections D₂ A →ₗ[O] cechSections D₁₂ A where
  toFun x₁ :=
    { toFun := fun x₂ ↦ ⟨fun i ↦ tensorBilinear O A (μ i) (x₁.1 (e₁ i)) (x₂.1 (e₂ i)), hker x₁ x₂⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add _ _ _
      map_smul' := fun r x₂ ↦ Subtype.ext <| funext fun i ↦ (by change tensorBilinear O A (μ i) (x₁.1 (e₁ i)) (r • x₂.1 (e₂ i)) = _; exact map_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| funext fun i ↦ (by change tensorBilinear O A (μ i) (_ + _) _ = _; exact LinearMap.map_add₂ _ _ _ _)
  map_smul' r x₁ := LinearMap.ext fun x₂ ↦ Subtype.ext <| funext fun i ↦ (by change tensorBilinear O A (μ i) (r • x₁.1 (e₁ i)) (x₂.1 (e₂ i)) = _; exact LinearMap.map_smul₂ _ _ _ _)
theorem cechMul_cechMap {D₁ D₂ D₁₂ : FlatCechDatum O} (e₁ : D₁₂.I → D₁.I) (e₂ : D₁₂.I → D₂.I) (μ : ∀ i : D₁₂.I, D₁.M (e₁ i) →ₗ[O] D₂.M (e₂ i) →ₗ[O] D₁₂.M i)
    {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] [Algebra O A₁] [Algebra O A₂]
    (hker₁ : ∀ (x₁ : cechSections D₁ A₁) (x₂ : cechSections D₂ A₁), (fun i ↦ tensorBilinear O A₁ (μ i) (x₁.1 (e₁ i)) (x₂.1 (e₂ i))) ∈ LinearMap.ker (cechDiff D₁₂ A₁))
    (hker₂ : ∀ (x₁ : cechSections D₁ A₂) (x₂ : cechSections D₂ A₂), (fun i ↦ tensorBilinear O A₂ (μ i) (x₁.1 (e₁ i)) (x₂.1 (e₂ i))) ∈ LinearMap.ker (cechDiff D₁₂ A₂))
    (φ : A₁ →ₐ[O] A₂) (x₁ : cechSections D₁ A₁) (x₂ : cechSections D₂ A₁) :
    cechMap D₁₂ φ.toLinearMap (cechMul e₁ e₂ μ A₁ hker₁ x₁ x₂) = cechMul e₁ e₂ μ A₂ hker₂ (cechMap D₁ φ.toLinearMap x₁) (cechMap D₂ φ.toLinearMap x₂) :=
  Subtype.ext <| funext fun i ↦ rTensor_tensorBilinear φ (μ i) (x₁.1 (e₁ i)) (x₂.1 (e₂ i))
/-- Sectionwise `O`-bilinear pairing on `W` induced by `μ : ℱ₁ ⊗ ℱ₂ ⟶ ℱ₁₂`. -/
def schemeOpenMul {Y : Scheme.{0}} [Y.Over (Spec (.of O))] {ℱ₁ ℱ₂ ℱ₁₂ : Y.Modules} (μ : ℱ₁ ⊗ ℱ₂ ⟶ ℱ₁₂) (W : Y.Opens) :
    letI := Scheme.Modules.sectionsBaseModule O ℱ₁ W; letI := Scheme.Modules.sectionsBaseModule O ℱ₂ W; letI := Scheme.Modules.sectionsBaseModule O ℱ₁₂ W; Γ(ℱ₁, W) →ₗ[O] Γ(ℱ₂, W) →ₗ[O] Γ(ℱ₁₂, W) :=
  letI : Algebra O Γ(Y, W) := ((Y.baseRingToStructurePresheaf O).app (op W)).hom.toAlgebra
  letI := Scheme.Modules.sectionsBaseModule O ℱ₁ W; letI := Scheme.Modules.sectionsBaseModule O ℱ₂ W; letI := Scheme.Modules.sectionsBaseModule O ℱ₁₂ W
  { toFun := fun s₁ ↦
      { toFun := fun s₂ ↦ μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ s₁)
        map_add' := fun _ _ ↦ (by rw [Scheme.Modules.tmulRight_add, map_add])
        map_smul' := fun r s₂ ↦ (by change μ.app W (Scheme.Modules.tmulRight ℱ₁ ((algebraMap O Γ(Y, W) r) • s₂) s₁) = (algebraMap O Γ(Y, W) r) • μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ s₁); rw [Scheme.Modules.tmulRight_smul, μ.app_smul]) }
    map_add' := fun _ _ ↦ LinearMap.ext fun s₂ ↦ (by change μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ (_ + _)) = _; rw [LinearMap.map_add, map_add]; rfl)
    map_smul' := fun r s₁ ↦ LinearMap.ext fun s₂ ↦ (by change μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ ((algebraMap O Γ(Y, W) r) • s₁)) = (algebraMap O Γ(Y, W) r) • μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ s₁); rw [(Scheme.Modules.tmulRight ℱ₁ s₂).map_smul (algebraMap O Γ(Y, W) r) s₁, μ.app_smul]) }
lemma schemeOpenMul_map (O : Type) [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))] {ℱ₁ ℱ₂ ℱ₁₂ : Y.Modules} (μ : ℱ₁ ⊗ ℱ₂ ⟶ ℱ₁₂) {V W : Y.Opens} (ι : V ⟶ W) (s₁ : Γ(ℱ₁, W)) (s₂ : Γ(ℱ₂, W)) :
    schemeRes O ℱ₁₂ ι (schemeOpenMul (O := O) μ W s₁ s₂) = schemeOpenMul (O := O) μ V (schemeRes O ℱ₁ ι s₁) (schemeRes O ℱ₂ ι s₂) := by
  change ℱ₁₂.presheaf.map ι.op (μ.app W (Scheme.Modules.tmulRight ℱ₁ s₂ s₁)) = μ.app V (Scheme.Modules.tmulRight ℱ₁ (ℱ₂.presheaf.map ι.op s₂) (ℱ₁.presheaf.map ι.op s₁)); rw [← Scheme.Modules.map_tmulRight, ← Scheme.Modules.Hom.naturality_apply]
lemma schemeCechMul_mem_ker {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤) {ℱ₁ ℱ₂ ℱ₁₂ : Y.Modules} (μ : ℱ₁ ⊗ ℱ₂ ⟶ ℱ₁₂) {hM₁ hN₁ hM₂ hN₂ hM₁₂ hN₁₂}
    (A : Type) [CommRing A] [Algebra O A] (x₁ : cechSections (schemeCechDatum O sY U hU ℱ₁ hM₁ hN₁) A) (x₂ : cechSections (schemeCechDatum O sY U hU ℱ₂ hM₂ hN₂) A) :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; letI (i : I) := Scheme.Modules.sectionsBaseModule O ℱ₁ (U i); letI (i : I) := Scheme.Modules.sectionsBaseModule O ℱ₂ (U i); letI (i : I) := Scheme.Modules.sectionsBaseModule O ℱ₁₂ (U i)
    (fun i : I ↦ tensorBilinear O A (schemeOpenMul μ (U i)) (x₁.1 i) (x₂.1 i)) ∈ LinearMap.ker (cechDiff (schemeCechDatum O sY U hU ℱ₁₂ hM₁₂ hN₁₂) A) := by
  let : Y.Over (Spec (.of O)) := ⟨sY⟩; rw [LinearMap.mem_ker]; funext ⟨i, j⟩
  let := Scheme.Modules.sectionsBaseModule O ℱ₁ (U i ⊓ U j); let := Scheme.Modules.sectionsBaseModule O ℱ₂ (U i ⊓ U j); let := Scheme.Modules.sectionsBaseModule O ℱ₁₂ (U i ⊓ U j)
  let := Scheme.Modules.sectionsBaseModule O ℱ₁ (U i); let := Scheme.Modules.sectionsBaseModule O ℱ₂ (U i); let := Scheme.Modules.sectionsBaseModule O ℱ₁₂ (U i)
  let := Scheme.Modules.sectionsBaseModule O ℱ₁ (U j); let := Scheme.Modules.sectionsBaseModule O ℱ₂ (U j); let := Scheme.Modules.sectionsBaseModule O ℱ₁₂ (U j)
  rw [schemeCechDiff_apply sY, lTensor_tensorBilinear _ _ _ _ (schemeOpenMul μ (U i ⊓ U j)) (fun a b ↦ schemeOpenMul_map O μ _ a b), lTensor_tensorBilinear _ _ _ _ (schemeOpenMul μ (U i ⊓ U j)) (fun a b ↦ schemeOpenMul_map O μ _ a b)]
  have e₁ := sub_eq_zero.mp ((schemeCechDiff_apply sY U hU ℱ₁ x₁.1 i j).symm.trans ((congrFun (LinearMap.mem_ker.mp x₁.2) (i, j)).trans (Pi.zero_apply _)))
  have e₂ := sub_eq_zero.mp ((schemeCechDiff_apply sY U hU ℱ₂ x₂.1 i j).symm.trans ((congrFun (LinearMap.mem_ker.mp x₂.2) (i, j)).trans (Pi.zero_apply _)))
  rw [e₁, e₂, sub_self]; rfl
/-- Graded multiplication on `schemeCechDatum` over every `O`-algebra `A`. -/
def schemeCechMul (O : Type) [CommRing O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of O)) {I : Type} [Fintype I] (U : I → Y.Opens) (hU : ⨆ i, U i = ⊤)
    {ℱ₁ ℱ₂ ℱ₁₂ : Y.Modules} (μ : ℱ₁ ⊗ ℱ₂ ⟶ ℱ₁₂) {hM₁ hN₁ hM₂ hN₂ hM₁₂ hN₁₂} (A : Type) [CommRing A] [Algebra O A] :
    letI : Y.Over (Spec (.of O)) := ⟨sY⟩; cechSections (schemeCechDatum O sY U hU ℱ₁ hM₁ hN₁) A →ₗ[O] cechSections (schemeCechDatum O sY U hU ℱ₂ hM₂ hN₂) A →ₗ[O] cechSections (schemeCechDatum O sY U hU ℱ₁₂ hM₁₂ hN₁₂) A :=
  letI : Y.Over (Spec (.of O)) := ⟨sY⟩
  cechMul (D₁ := schemeCechDatum O sY U hU ℱ₁ hM₁ hN₁) (D₂ := schemeCechDatum O sY U hU ℱ₂ hM₂ hN₂) (D₁₂ := schemeCechDatum O sY U hU ℱ₁₂ hM₁₂ hN₁₂) id id (fun i ↦ schemeOpenMul μ (U i)) A (schemeCechMul_mem_ker sY U hU μ A)
end CechMul

section CechGaloisDescent
variable {O : Type} [CommRing O]

def transportLM {I : Type} (M : I → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module O (M i)] {i j : I} (h : i = j) : M i →ₗ[O] M j :=
  { toFun := fun m ↦ h ▸ m, map_add' := fun _ _ ↦ (by subst h; rfl), map_smul' := fun _ _ ↦ (by subst h; rfl) }
private lemma lTensor_transportLM {A : Type} [AddCommGroup A] [Module O A] {I : Type} (M : I → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module O (M i)]
    {N : Type} [AddCommGroup N] [Module O N] {i j : I} (h : i = j) (f : M j →ₗ[O] N) (u : ∀ k, A ⊗[O] M k) :
    LinearMap.lTensor A (f.comp (transportLM M h)) (u i) = LinearMap.lTensor A f (u j) := by subst h; rfl
/-- `FlatCechGroupAction` built from cover permutation `σ : G →* Equiv.Perm D.I` and `φ g i`. -/
def permCechGroupAction (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (σ : G →* Equiv.Perm D.I) (φ : ∀ (g : G) (i : D.I), D.M (σ g⁻¹ i) →ₗ[O] D.M i)
    (hone : ∀ (x : ∀ i : D.I, D.M i) (i : D.I), φ 1 i (x (σ (1 : G)⁻¹ i)) = x i) (hcomp : ∀ (g₁ g₂ : G) (x : ∀ i : D.I, D.M i) (i : D.I), φ (g₁ * g₂) i (x (σ (g₁ * g₂)⁻¹ i)) = φ g₁ i (φ g₂ (σ g₁⁻¹ i) (x (σ g₂⁻¹ (σ g₁⁻¹ i))))) :
    FlatCechGroupAction D G where
  act :=
    { toFun := fun g ↦ { toFun := fun x i ↦ φ g i (x (σ g⁻¹ i)), map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
      map_one' := LinearMap.ext fun x ↦ funext fun i ↦ hone x i, map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ funext fun i ↦ hcomp g₁ g₂ x i }
open Classical in
theorem cechAmbientAct_perm (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (σ : G →* Equiv.Perm D.I)
    (φ : ∀ (g : G) (i : D.I), D.M (σ g⁻¹ i) →ₗ[O] D.M i) (hone hcomp) (B : Type) [AddCommGroup B] [Module O B] (g : G) (y : ∀ i : D.I, B ⊗[O] D.M i) (i₂ : D.I) :
    cechAmbientAct D (permCechGroupAction D σ φ hone hcomp) B g y i₂ = LinearMap.lTensor B (φ g i₂) (y (σ g⁻¹ i₂)) := by
  simp only [cechAmbientAct, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (σ g⁻¹ i₂)]
  · rw [show (LinearMap.proj i₂).comp (((permCechGroupAction D σ φ hone hcomp).act g).comp (LinearMap.single O D.M (σ g⁻¹ i₂))) = φ g i₂ from LinearMap.ext fun m ↦ by simp [permCechGroupAction, Pi.single_eq_same]]
  · intro i₁ _ hi₁; rw [show (LinearMap.proj i₂).comp (((permCechGroupAction D σ φ hone hcomp).act g).comp (LinearMap.single O D.M i₁)) = 0 from LinearMap.ext fun m ↦ by simp [permCechGroupAction, Pi.single_eq_of_ne (Ne.symm hi₁)], LinearMap.lTensor_zero, LinearMap.zero_apply]
  · intro h; exact (h (Finset.mem_univ _)).elim
section EquivMul
variable {D₁ D₂ D₁₂ : FlatCechDatum O} {G : Type} [Group G] [Fintype G] (e₁ : D₁₂.I → D₁.I) (e₂ : D₁₂.I → D₂.I) (μ : ∀ i : D₁₂.I, D₁.M (e₁ i) →ₗ[O] D₂.M (e₂ i) →ₗ[O] D₁₂.M i)
  (σ₁ : G →* Equiv.Perm D₁.I) (φ₁ : ∀ g i, D₁.M (σ₁ g⁻¹ i) →ₗ[O] D₁.M i) (ho₁ hc₁) (σ₂ : G →* Equiv.Perm D₂.I) (φ₂ : ∀ g i, D₂.M (σ₂ g⁻¹ i) →ₗ[O] D₂.M i) (ho₂ hc₂)
  (σ₁₂ : G →* Equiv.Perm D₁₂.I) (φ₁₂ : ∀ g i, D₁₂.M (σ₁₂ g⁻¹ i) →ₗ[O] D₁₂.M i) (ho₁₂ hc₁₂) (he₁ : ∀ g i, σ₁ g⁻¹ (e₁ i) = e₁ (σ₁₂ g⁻¹ i)) (he₂ : ∀ g i, σ₂ g⁻¹ (e₂ i) = e₂ (σ₁₂ g⁻¹ i))
  (hφ : ∀ g i m₁ m₂, φ₁₂ g i (μ (σ₁₂ g⁻¹ i) m₁ m₂) = μ i ((φ₁ g (e₁ i)).comp (transportLM D₁.M (he₁ g i).symm) m₁) ((φ₂ g (e₂ i)).comp (transportLM D₂.M (he₂ g i).symm) m₂))
include he₁ he₂ hφ
theorem cechMul_group_equivariant (A : Type) [CommRing A] [Algebra O A] (hker) (g : G) (x₁ : cechSections D₁ A) (x₂ : cechSections D₂ A) :
    cechAmbientAct D₁₂ (permCechGroupAction D₁₂ σ₁₂ φ₁₂ ho₁₂ hc₁₂) A g (cechMul e₁ e₂ μ A hker x₁ x₂).1 =
      (fun i ↦ tensorBilinear O A (μ i) (cechAmbientAct D₁ (permCechGroupAction D₁ σ₁ φ₁ ho₁ hc₁) A g x₁.1 (e₁ i)) (cechAmbientAct D₂ (permCechGroupAction D₂ σ₂ φ₂ ho₂ hc₂) A g x₂.1 (e₂ i))) := by
  funext i; rw [cechAmbientAct_perm, cechAmbientAct_perm, cechAmbientAct_perm]
  change LinearMap.lTensor A (φ₁₂ g i) (tensorBilinear O A (μ (σ₁₂ g⁻¹ i)) (x₁.1 (e₁ (σ₁₂ g⁻¹ i))) (x₂.1 (e₂ (σ₁₂ g⁻¹ i)))) =
    tensorBilinear O A (μ i) (LinearMap.lTensor A (φ₁ g (e₁ i)) (x₁.1 (σ₁ g⁻¹ (e₁ i)))) (LinearMap.lTensor A (φ₂ g (e₂ i)) (x₂.1 (σ₂ g⁻¹ (e₂ i))))
  rw [← lTensor_transportLM D₁.M (he₁ g i).symm (φ₁ g (e₁ i)) x₁.1, ← lTensor_transportLM D₂.M (he₂ g i).symm (φ₂ g (e₂ i)) x₂.1]; exact lTensor_tensorBilinear _ _ _ _ _ (hφ g i) _ _
theorem cechMul_mem_invariants (A : Type) [CommRing A] [Algebra O A] (hker) {x₁ : cechSections D₁ A} {x₂ : cechSections D₂ A}
    (hx₁ : x₁ ∈ cechInvariants D₁ (permCechGroupAction D₁ σ₁ φ₁ ho₁ hc₁) A) (hx₂ : x₂ ∈ cechInvariants D₂ (permCechGroupAction D₂ σ₂ φ₂ ho₂ hc₂) A) :
    cechMul e₁ e₂ μ A hker x₁ x₂ ∈ cechInvariants D₁₂ (permCechGroupAction D₁₂ σ₁₂ φ₁₂ ho₁₂ hc₁₂) A := fun g ↦ by
  rw [cechMul_group_equivariant e₁ e₂ μ σ₁ φ₁ ho₁ hc₁ σ₂ φ₂ ho₂ hc₂ σ₁₂ φ₁₂ ho₁₂ hc₁₂ he₁ he₂ hφ A hker g, hx₁ g, hx₂ g]; rfl
end EquivMul
/-- Restrict a `FlatCechGroupAction` along a group homomorphism `f : H₁ →* H₂`. -/
def restrictCechGroupAction (D : FlatCechDatum O) {H₁ H₂ : Type} [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] (ρ : FlatCechGroupAction D H₂) (f : H₁ →* H₂) : FlatCechGroupAction D H₁ := ⟨ρ.act.comp f⟩
lemma cechInvEquiv_symm_val (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B] (y : cechInvariants D ρ B) :
    ((Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B)).symm y).1 = y.1.1 :=
  (Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B) _).symm.trans (congrArg (fun z : cechInvariants D ρ B ↦ z.1.1) ((Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B)).apply_symm_apply y))
lemma mem_cechInvariants_of_invariantsDatum (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B] (x : cechSections (flatCechInvariantsDatum D ρ) B) :
    (x.1 : ∀ i : D.I, B ⊗[O] D.M i) ∈ LinearMap.ker (cechDiff D B) ∧ ∀ g : G, cechAmbientAct D ρ B g x.1 = x.1 := by
  let e := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B); have hval : (e x).1.1 = x.1 := Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B) x
  exact ⟨by rw [← hval]; exact (e x).1.2, fun g ↦ by rw [← hval]; exact (e x).2 g⟩
/-- Level-change pullback `cechSections (flatCechInvariantsDatum D ρ₂) B →ₗ[O] cechSections (flatCechInvariantsDatum D ρ₁) B`. -/
def cechPullback (D : FlatCechDatum O) {H₁ H₂ : Type} [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] (ρ₁ : FlatCechGroupAction D H₁) (ρ₂ : FlatCechGroupAction D H₂) (f : H₁ →* H₂) (hf : ∀ h₁, ρ₁.act h₁ = ρ₂.act (f h₁))
    (B : Type) [AddCommGroup B] [Module O B] : cechSections (flatCechInvariantsDatum D ρ₂) B →ₗ[O] cechSections (flatCechInvariantsDatum D ρ₁) B :=
  let e₁ := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ₁ B)
  { toFun := fun x ↦ have h := mem_cechInvariants_of_invariantsDatum D ρ₂ B x
      have hact : ∀ g : H₁, cechAmbientAct D ρ₁ B g x.1 = x.1 := fun g ↦ by rw [show cechAmbientAct D ρ₁ B g = cechAmbientAct D ρ₂ B (f g) by simp [cechAmbientAct, hf g]]; exact h.2 (f g)
      ⟨x.1, by rw [← cechInvEquiv_symm_val D ρ₁ B ⟨⟨x.1, h.1⟩, hact⟩]; exact (e₁.symm _).2⟩
    map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
theorem cechPullback_cechMap (D : FlatCechDatum O) {H₁ H₂ : Type} [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] (ρ₁ : FlatCechGroupAction D H₁) (ρ₂ : FlatCechGroupAction D H₂) (f : H₁ →* H₂) (hf : ∀ h₁, ρ₁.act h₁ = ρ₂.act (f h₁))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂] (φ : B₁ →ₗ[O] B₂) (x : cechSections (flatCechInvariantsDatum D ρ₂) B₁) :
    cechPullback D ρ₁ ρ₂ f hf B₂ (cechMap _ φ x) = cechMap _ φ (cechPullback D ρ₁ ρ₂ f hf B₁ x) := Subtype.ext rfl
theorem cechPullback_cechMul {D₁ D₂ D₁₂ : FlatCechDatum O} {H₁ H₂ : Type} [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] (f : H₁ →* H₂) (e₁ : D₁₂.I → D₁.I) (e₂ : D₁₂.I → D₂.I)
    (μ : ∀ i : D₁₂.I, D₁.M (e₁ i) →ₗ[O] D₂.M (e₂ i) →ₗ[O] D₁₂.M i) (B : Type) [CommRing B] [Algebra O B]
    (ρ₁₁ : FlatCechGroupAction D₁ H₁) (ρ₁₂ : FlatCechGroupAction D₁ H₂) (hf₁ : ∀ h, ρ₁₁.act h = ρ₁₂.act (f h)) (ρ₂₁ : FlatCechGroupAction D₂ H₁) (ρ₂₂ : FlatCechGroupAction D₂ H₂) (hf₂ : ∀ h, ρ₂₁.act h = ρ₂₂.act (f h))
    (ρ₃₁ : FlatCechGroupAction D₁₂ H₁) (ρ₃₂ : FlatCechGroupAction D₁₂ H₂) (hf₃ : ∀ h, ρ₃₁.act h = ρ₃₂.act (f h)) (hk₁ hk₂) (x₁ : cechSections (flatCechInvariantsDatum D₁ ρ₁₂) B) (x₂ : cechSections (flatCechInvariantsDatum D₂ ρ₂₂) B) :
    cechPullback D₁₂ ρ₃₁ ρ₃₂ f hf₃ B (cechMul (D₁ := flatCechInvariantsDatum D₁ ρ₁₂) (D₂ := flatCechInvariantsDatum D₂ ρ₂₂) (D₁₂ := flatCechInvariantsDatum D₁₂ ρ₃₂) e₁ e₂ μ B hk₂ x₁ x₂) =
      cechMul (D₁ := flatCechInvariantsDatum D₁ ρ₁₁) (D₂ := flatCechInvariantsDatum D₂ ρ₂₁) (D₁₂ := flatCechInvariantsDatum D₁₂ ρ₃₁) e₁ e₂ μ B hk₁ (cechPullback D₁ ρ₁₁ ρ₁₂ f hf₁ B x₁) (cechPullback D₂ ρ₂₁ ρ₂₂ f hf₂ B x₂) := Subtype.ext rfl
/-- Residual `G ⧸ H` action (`diamond` operator) on `cechSections (flatCechInvariantsDatum D ρH) B`. -/
def cechQuotientAct (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G) (H : Subgroup G) [H.Normal] [Fintype H] (B : Type) [AddCommGroup B] [Module O B]
    (hpres : ∀ (g : G) (x : cechSections D B), cechAmbientAct D ρ B g x.1 ∈ LinearMap.ker (cechDiff D B))
    (hact_mul : ∀ (g₁ g₂ : G) (y : ∀ i, B ⊗[O] D.M i), cechAmbientAct D ρ B (g₁ * g₂) y = cechAmbientAct D ρ B g₁ (cechAmbientAct D ρ B g₂ y)) (hact_one : ∀ y, cechAmbientAct D ρ B 1 y = y) :
    (G ⧸ H) →* Module.End O (cechSections (flatCechInvariantsDatum D (restrictCechGroupAction D ρ H.subtype)) B) :=
  let ρH := restrictCechGroupAction D ρ H.subtype; let e := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρH B)
  have he_symm : ∀ y : cechInvariants D ρH B, (e.symm y).1 = y.1.1 := cechInvEquiv_symm_val D ρH B
  let actG : G →* Module.End O (cechSections (flatCechInvariantsDatum D ρH) B) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ have hx := mem_cechInvariants_of_invariantsDatum D ρH B x
            have hinv : ∀ h : H, cechAmbientAct D ρH B h (cechAmbientAct D ρ B g x.1) = cechAmbientAct D ρ B g x.1 := fun h ↦ by
              have hconj : H.subtype h * g = g * (g⁻¹ * h.1 * g) := by simp [mul_assoc]
              let y : ∀ i : D.I, B ⊗[O] D.M i := x.1; change cechAmbientAct D ρ B (H.subtype h) (cechAmbientAct D ρ B g y) = _
              rw [← hact_mul, hconj, hact_mul]; exact congrArg (cechAmbientAct D ρ B g) (hx.2 ⟨g⁻¹ * h.1 * g, Subgroup.Normal.conj_mem' ‹_› h.1 h.2 g⟩)
            e.symm ⟨⟨cechAmbientAct D ρ B g x.1, hpres g ⟨x.1, hx.1⟩⟩, hinv⟩
          map_add' := fun _ _ ↦ Subtype.ext <| (by change (e.symm _).1 = (e.symm _).1 + (e.symm _).1; rw [he_symm, he_symm, he_symm]; exact map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext <| (by change (e.symm _).1 = _ • (e.symm _).1; rw [he_symm, he_symm]; exact map_smul _ _ _) }
      map_one' := LinearMap.ext fun x ↦ Subtype.ext <| (by change (e.symm _).1 = x.1; rw [he_symm]; exact hact_one x.1)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ Subtype.ext <| (by change (e.symm _).1 = (e.symm _).1; rw [he_symm, he_symm]; change cechAmbientAct D ρ B (g₁ * g₂) x.1 = cechAmbientAct D ρ B g₁ (e.symm _).1; rw [he_symm]; exact hact_mul g₁ g₂ x.1) }
  QuotientGroup.lift H actG fun h hh ↦ LinearMap.ext fun x ↦ Subtype.ext <| by have hx := mem_cechInvariants_of_invariantsDatum D ρH B x; change (e.symm _).1 = x.1; rw [he_symm]; exact hx.2 ⟨h, hh⟩
lemma cechQuotientAct_val (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G) (H : Subgroup G) [H.Normal] [Fintype H]
    (B : Type) [AddCommGroup B] [Module O B] (hpres hact_mul hact_one) (g : G) (x : cechSections (flatCechInvariantsDatum D (restrictCechGroupAction D ρ H.subtype)) B) :
    ((cechQuotientAct D ρ H B hpres hact_mul hact_one (QuotientGroup.mk g) x).1 : ∀ i : D.I, B ⊗[O] D.M i) = cechAmbientAct D ρ B g x.1 := by
  dsimp only [cechQuotientAct]; exact cechInvEquiv_symm_val D _ B _
theorem cechQuotientAct_pullback (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G)
    (H₁ H₂ : Subgroup G) [H₁.Normal] [H₂.Normal] [Fintype H₁] [Fintype H₂] (hH : H₁ ≤ H₂) (B : Type) [AddCommGroup B] [Module O B] (hpres hact_mul hact_one) (g : G)
    (x : cechSections (flatCechInvariantsDatum D (restrictCechGroupAction D ρ H₂.subtype)) B) :
    cechQuotientAct D ρ H₁ B hpres hact_mul hact_one (QuotientGroup.mk g) (cechPullback D (restrictCechGroupAction D ρ H₁.subtype) (restrictCechGroupAction D ρ H₂.subtype) (Subgroup.inclusion hH) (fun _ ↦ rfl) B x) =
      cechPullback D (restrictCechGroupAction D ρ H₁.subtype) (restrictCechGroupAction D ρ H₂.subtype) (Subgroup.inclusion hH) (fun _ ↦ rfl) B (cechQuotientAct D ρ H₂ B hpres hact_mul hact_one (QuotientGroup.mk g) x) :=
  Subtype.ext <| by rw [cechQuotientAct_val]; exact (cechQuotientAct_val D ρ H₂ B hpres hact_mul hact_one g x).symm
/-- Galois descent: `Γ`-semilinear action on `D' : FlatCechDatum O'` gives a `FlatCechGroupAction (flatCechRestrictScalars D') Γ`. -/
def galoisCechGroupAction {O' : Type} [CommRing O'] [Algebra O O'] [Module.Flat O O'] (D' : FlatCechDatum O') {Γ : Type} [Group Γ] [Fintype Γ] (σΓ : Γ →* (O' ≃ₐ[O] O'))
    (φ : ∀ γ : Γ, (∀ i : D'.I, D'.M i) →ₛₗ[(σΓ γ).toRingHom] (∀ i : D'.I, D'.M i)) (hone : ∀ x, φ 1 x = x) (hcomp : ∀ γ₁ γ₂ x, φ (γ₁ * γ₂) x = φ γ₁ (φ γ₂ x)) :
    FlatCechGroupAction (flatCechRestrictScalars (O := O) D') Γ where
  act :=
    { toFun := fun γ ↦ { toFun := φ γ, map_add' := (φ γ).map_add, map_smul' := fun r x ↦ (by let x' : ∀ i : D'.I, D'.M i := x; have h := (φ γ).map_smulₛₗ (algebraMap O O' r) x'; change (φ γ) ((algebraMap O O') r • x') = (σΓ γ) ((algebraMap O O') r) • (φ γ) x' at h; rw [AlgEquiv.commutes] at h; exact h) }
      map_one' := LinearMap.ext hone, map_mul' := fun γ₁ γ₂ ↦ LinearMap.ext (hcomp γ₁ γ₂) }
/-- Galois descent `FlatCechDatum O` obtained from `flatCechRestrictScalars D'` and `ρΓ`. -/
def galoisDescentCechDatum {O' : Type} [CommRing O'] [Algebra O O'] [Module.Flat O O'] (D' : FlatCechDatum O')
    {Γ : Type} [Group Γ] [Fintype Γ] (ρΓ : FlatCechGroupAction (flatCechRestrictScalars (O := O) D') Γ) : FlatCechDatum O :=
  flatCechInvariantsDatum (flatCechRestrictScalars (O := O) D') ρΓ
end CechGaloisDescent
end Lib.HilbertModularForms.Geometry.Engine
