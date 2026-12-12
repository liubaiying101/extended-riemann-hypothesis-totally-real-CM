module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieAlgebra
public import Mathlib.Algebra.DualNumber
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Dual-Number Points from `Lie(A/K)`

Over a field `K` and an abelian scheme `B : AbelianScheme (Spec (.of K))`:

1. `zeroAffineOpen B`: an affine open neighborhood `U₀ ⊆ B` of the origin `B.zeroSection`, with
   `zeroSection_preimage_zeroAffineOpen : ⊤ ≤ B.zeroSection ⁻¹ᵁ (zeroAffineOpen B).1`.
2. `dualNumberPointOfLie K B : lieAlg K B → (𝟙_ (Over (Spec (.of K[ε]))) ⟶ B_ε.toOver)`:
   lifts `v ∈ Lie(B/K)` to a `K[ε]`-valued point of `B_ε := B ×_K Spec K[ε]` reducing to
   `B.zeroSection` modulo `ε`.
3. `dualNumberPointOfLie_eq_eta_iff`: `dualNumberPointOfLie K B v = η[B_ε.toOver] ↔ v = 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory MonObj
open Opposite TopologicalSpace DualNumber TrivSqZeroExt TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped DualNumber TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section DualNumberPointOfLie

/-- The dual-number projection `Spec K[ε] ⟶ Spec K`. -/
abbrev dualNumberBaseProj (K : Type) [Field K] : Spec (.of K[ε]) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))

lemma spec_subsingleton_of_field (K : Type) [Field K] : Subsingleton (Spec (.of K)) := by
  refine ⟨fun p q ↦ PrimeSpectrum.ext ?_⟩
  have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
  have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
  rw [hp, hq]

/-- An affine open neighborhood of the origin of an abelian scheme `B` over `Spec (.of K)`. -/
def zeroAffineOpen {K : Type} [Field K] (B : AbelianScheme (Spec (.of K))) :
    B.toScheme.affineOpens :=
  let pt : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  let h := B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (B.zeroSection.base pt)) isOpen_univ
  ⟨h.choose_spec.1.choose, h.choose_spec.1.choose_spec.1⟩

lemma zeroAffineOpen_mem_zero {K : Type} [Field K] (B : AbelianScheme (Spec (.of K)))
    (q : Spec (.of K)) : B.zeroSection.base q ∈ (zeroAffineOpen B).1 := by
  have := spec_subsingleton_of_field K
  rw [Subsingleton.elim q ⟨⊥, Ideal.isPrime_bot⟩]
  let h := B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (B.zeroSection.base (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K)))) isOpen_univ
  change B.zeroSection.base _ ∈ (h.choose_spec.1.choose : Set B.toScheme)
  rw [h.choose_spec.1.choose_spec.2]
  exact h.choose_spec.2.1

lemma zeroSection_preimage_zeroAffineOpen {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) :
    (⊤ : (Spec (.of K)).Opens) ≤ B.zeroSection ⁻¹ᵁ (zeroAffineOpen B).1 :=
  fun q _ ↦ zeroAffineOpen_mem_zero B q

lemma spec_map_appTop_eq {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ φ := by
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv, ← Category.assoc, (Scheme.ΓSpecIso R).inv_hom_id_assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, (Scheme.ΓSpecIso S).inv_hom_id,
    Category.comp_id]

lemma baseRingToStructurePresheaf_spec_top (K : Type) [Field K] :
    ((Spec (.of K)).baseRingToStructurePresheaf K).app (op ⊤) =
      (Scheme.ΓSpecIso (.of K)).inv := by
  rw [Scheme.baseRingToStructurePresheaf_app_top]
  ext r
  have hid : ((Spec (.of K)) ↘ Spec (.of K)) = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
    simp
  rw [CommRingCat.ofHom_apply, baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]

lemma fromSpec_comp_toOver_hom {K : Type} [Field K] (B : AbelianScheme (Spec (.of K)))
    (U : B.toScheme.affineOpens) :
    U.2.fromSpec ≫ B.toOver.hom =
      Spec.map ((B.toScheme.baseRingToStructurePresheaf K).app (op U.1)) := by
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  rw [U.2.fromSpec_comp_eq_SpecMap B.toOver.hom, Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  rfl

lemma zeroSection_appLE_comp_baseRing {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) :
    let U := zeroAffineOpen B
    let hU := zeroSection_preimage_zeroAffineOpen B
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    (B.toScheme.baseRingToStructurePresheaf K).app (op U.1) ≫
      B.zeroSection.appLE U.1 ⊤ hU ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 (CommRingCat.of K) := by
  intro U hU _
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
  have h1 : (B.toScheme ↘ Spec (.of K)).appLE ⊤ U.1 le_top ≫ B.zeroSection.appLE U.1 ⊤ hU =
      𝟙 Γ(Spec (.of K), ⊤) := by
    erw [Scheme.Hom.appLE_comp_appLE]
    have hc : B.zeroSection ≫ (B.toScheme ↘ Spec (.of K)) = 𝟙 _ := B.zeroSection_comp_toOver_hom
    rw [Scheme.Hom.congr_appLE _ hc ⊤ ⊤ le_rfl (by simp)]
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    erw [Category.id_comp]
    exact (Spec (.of K)).presheaf.map_id (op ⊤)
  rw [← Category.assoc _ _ ((Scheme.ΓSpecIso (.of K)).hom), h1, Category.id_comp,
    (Scheme.ΓSpecIso (.of K)).inv_hom_id]

/-- The ring hom `Γ(B, U₀) →+* K` given by evaluating at `B.zeroSection`. -/
def zeroEvalRingHom (K : Type) [Field K] (B : AbelianScheme (Spec (.of K))) :
    Γ(B.toScheme, (zeroAffineOpen B).1) →+* K :=
  (B.zeroSection.appLE (zeroAffineOpen B).1 ⊤ (zeroSection_preimage_zeroAffineOpen B) ≫
    (Scheme.ΓSpecIso (.of K)).hom).hom

lemma zeroEvalRingHom_comp_baseRing (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (c : K) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    zeroEvalRingHom K B
      (((B.toScheme.baseRingToStructurePresheaf K).app (op (zeroAffineOpen B).1)).hom c) = c :=
  ConcreteCategory.congr_hom (zeroSection_appLE_comp_baseRing B) c

/-- Given `v ∈ Lie(B/K)`, evaluates `v` on the pullback of `d a` at the origin `U₀`. -/
def lieDerivAtZero (K : Type) [Field K] (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B)
    (a : Γ(B.toScheme, (zeroAffineOpen B).1)) : K :=
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  v (B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials K) (zeroAffineOpen B).1 ⊤
    (zeroSection_preimage_zeroAffineOpen B) ((B.toScheme.universalDerivation K).d (X := op _) a))

lemma smul_abelianHodgeOmega_eq (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (r : Γ(Spec (.of K), ⊤)) (w : Γ(abelianHodgeSheaf K B, ⊤)) :
    (r • w : Γ(abelianHodgeSheaf K B, ⊤)) =
      (Scheme.ΓSpecIso (.of K)).hom r • (w : abelianHodgeOmega K B) := by
  have h1 := Scheme.Modules.base_smul_globalSections K (Spec (.of K)) (abelianHodgeSheaf K B)
    ((Scheme.ΓSpecIso (.of K)).hom r) w
  have h2 : baseRingToGlobalSections K (Spec (.of K)) ((Scheme.ΓSpecIso (.of K)).hom r) = r := by
    have hinv : CommRingCat.ofHom (baseRingToGlobalSections K (Spec (.of K))) =
        (Scheme.ΓSpecIso (.of K)).inv := by
      rw [← Scheme.baseRingToStructurePresheaf_app_top, baseRingToStructurePresheaf_spec_top]
    exact (ConcreteCategory.congr_hom hinv ((Scheme.ΓSpecIso (.of K)).hom r)).trans
      ((Scheme.ΓSpecIso (.of K)).hom_inv_id_apply r)
  rw [h2] at h1
  exact h1.symm

lemma lieDerivAtZero_mul (K : Type) [Field K] (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B)
    (a b : Γ(B.toScheme, (zeroAffineOpen B).1)) :
    lieDerivAtZero K B v (a * b) =
      zeroEvalRingHom K B a * lieDerivAtZero K B v b +
        zeroEvalRingHom K B b * lieDerivAtZero K B v a := by
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  let U := zeroAffineOpen B
  let hU := zeroSection_preimage_zeroAffineOpen B
  dsimp only [lieDerivAtZero, zeroEvalRingHom]
  rw [(B.toScheme.universalDerivation K).d_mul (X := op U.1) a b]
  have hpb : B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hU
      (a • (B.toScheme.universalDerivation K).d (X := op U.1) b +
        b • (B.toScheme.universalDerivation K).d (X := op U.1) a) =
      (Scheme.ΓSpecIso (.of K)).hom ((B.zeroSection.appLE U.1 ⊤ hU).hom a) •
        (B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hU
          ((B.toScheme.universalDerivation K).d (X := op U.1) b) : abelianHodgeOmega K B) +
      (Scheme.ΓSpecIso (.of K)).hom ((B.zeroSection.appLE U.1 ⊤ hU).hom b) •
        (B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hU
          ((B.toScheme.universalDerivation K).d (X := op U.1) a) : abelianHodgeOmega K B) := by
    erw [map_add, map_smulₛₗ, map_smulₛₗ]
    exact congrArg₂ (· + ·) (smul_abelianHodgeOmega_eq K B _ _) (smul_abelianHodgeOmega_eq K B _ _)
  exact (congrArg v hpb).trans (by erw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]; rfl)

/-- The ring hom `Γ(B, U₀) →+* K[ε]` associated to `v ∈ Lie(B/K)`. -/
def dualNumberRingHomOfLie (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) : Γ(B.toScheme, (zeroAffineOpen B).1) →+* K[ε] where
  toFun a := inl (zeroEvalRingHom K B a) + inr (lieDerivAtZero K B v a)
  map_one' := by
    have h1 : lieDerivAtZero K B v 1 = 0 := by
      dsimp only [lieDerivAtZero]
      rw [(B.toScheme.universalDerivation K).d_one (X := op (zeroAffineOpen B).1)]
      exact (congrArg v (map_zero _)).trans (map_zero _)
    rw [map_one, h1, inr_zero, add_zero, inl_one]
  map_mul' a b := by rw [map_mul, lieDerivAtZero_mul]; ext <;> simp [mul_comm]
  map_zero' := by
    have h0 : lieDerivAtZero K B v 0 = 0 := by
      dsimp only [lieDerivAtZero]
      rw [map_zero]
      exact (congrArg v (map_zero _)).trans (map_zero _)
    rw [map_zero, h0, inl_zero, inr_zero, add_zero]
  map_add' a b := by
    have ha : lieDerivAtZero K B v (a + b) = lieDerivAtZero K B v a + lieDerivAtZero K B v b := by
      dsimp only [lieDerivAtZero]
      have hd := ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1)).map_add a b
      rw [hd]
      exact (congrArg v (map_add _ _ _)).trans (v.map_add _ _)
    rw [map_add, ha, inl_add, inr_add]; abel

lemma dualNumberRingHomOfLie_comp_baseRing (K : Type) [Field K]
    (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    (B.toScheme.baseRingToStructurePresheaf K).app (op (zeroAffineOpen B).1) ≫
      CommRingCat.ofHom (dualNumberRingHomOfLie K B v) =
    CommRingCat.ofHom (algebraMap K K[ε]) := by
  intro _
  apply CommRingCat.hom_ext
  refine RingHom.ext fun c ↦ ?_
  have hc : lieDerivAtZero K B v
      (((B.toScheme.baseRingToStructurePresheaf K).app (op (zeroAffineOpen B).1)).hom c) = 0 := by
    dsimp only [lieDerivAtZero]
    rw [(B.toScheme.universalDerivation K).d_app (X := op (zeroAffineOpen B).1) c]
    exact (congrArg v (map_zero _)).trans (map_zero _)
  change inl (zeroEvalRingHom K B _) + inr (lieDerivAtZero K B v _) = inl c
  erw [zeroEvalRingHom_comp_baseRing, hc]
  simp

/-- The scheme morphism `Spec K[ε] ⟶ B` associated to `v ∈ Lie(B/K)`. -/
def dualNumberPointOfLie_scheme (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) : Spec (.of K[ε]) ⟶ B.toScheme :=
  Spec.map (CommRingCat.ofHom (dualNumberRingHomOfLie K B v)) ≫ (zeroAffineOpen B).2.fromSpec

lemma dualNumberPointOfLie_scheme_over (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) :
    dualNumberPointOfLie_scheme K B v ≫ B.toOver.hom = dualNumberBaseProj K := by
  rw [dualNumberPointOfLie_scheme, Category.assoc, fromSpec_comp_toOver_hom, ← Spec.map_comp,
    dualNumberRingHomOfLie_comp_baseRing]

/-- Lifts `v ∈ Lie(B/K)` to a `K[ε]`-valued section of `B_ε := B ×_K Spec K[ε]`. -/
def dualNumberPointOfLie (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) :
    𝟙_ (Over (Spec (.of K[ε]))) ⟶ (B.baseChange (dualNumberBaseProj K)).toOver :=
  Over.homMk
    (pullback.lift (dualNumberPointOfLie_scheme K B v) (𝟙 (Spec (.of K[ε])))
      ((dualNumberPointOfLie_scheme_over K B v).trans (Category.id_comp _).symm))
    (pullback.lift_snd _ _ _)

lemma dualNumberPointOfLie_left_fst (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) :
    (dualNumberPointOfLie K B v).left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K) =
      dualNumberPointOfLie_scheme K B v :=
  pullback.lift_fst _ _ _

lemma zeroSection_eq_specMap_fromSpec (K : Type) [Field K] (B : AbelianScheme (Spec (.of K))) :
    B.zeroSection = Spec.map (CommRingCat.ofHom (zeroEvalRingHom K B)) ≫
      (zeroAffineOpen B).2.fromSpec := by
  let U := zeroAffineOpen B
  let hU := zeroSection_preimage_zeroAffineOpen B
  change B.zeroSection = Spec.map (B.zeroSection.appLE U.1 ⊤ hU ≫
    (Scheme.ΓSpecIso (.of K)).hom) ≫ U.2.fromSpec
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec B.zeroSection U.2
    (isAffineOpen_top _) hU, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

lemma dualNumberPointOfLie_scheme_zero (K : Type) [Field K] (B : AbelianScheme (Spec (.of K))) :
    dualNumberPointOfLie_scheme K B 0 = dualNumberBaseProj K ≫ B.zeroSection := by
  rw [zeroSection_eq_specMap_fromSpec, ← Category.assoc, ← Spec.map_comp,
    dualNumberPointOfLie_scheme]
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a ↦ ?_
  have h0 : lieDerivAtZero K B 0 a = 0 := rfl
  change inl (zeroEvalRingHom K B a) + inr (lieDerivAtZero K B 0 a) =
    algebraMap K K[ε] (zeroEvalRingHom K B a)
  rw [h0, algebraMap_eq_inl]
  simp

private lemma eq_zero_of_lieDerivAtZero_eq_zero (K : Type) [Field K]
    (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B)
    (hderiv_zero : ∀ a : Γ(B.toScheme, (zeroAffineOpen B).1), lieDerivAtZero K B v a = 0) :
    v = 0 := by
  let U := zeroAffineOpen B
  let hU := zeroSection_preimage_zeroAffineOpen B
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  let _ : Algebra K Γ(B.toScheme, U.1) :=
    ((B.toScheme.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let _ : Algebra K Γ(Spec (.of K), ⊤) :=
    ((Spec (.of K)).baseRingToStructurePresheaf K).app (op ⊤) |>.hom.toAlgebra
  let _ : Algebra Γ(B.toScheme, U.1) Γ(Spec (.of K), ⊤) :=
    (B.zeroSection.appLE U.1 ⊤ hU).hom.toAlgebra
  let T_top : (Spec (.of K)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let e_pb := pullbackRelativeDifferentialsSectionsEquiv K B.zeroSection U T_top hU
  have h_gen : ∀ ω₀ : Ω[Γ(B.toScheme, U.1)⁄K],
      v (e_pb ((1 : Γ(Spec (.of K), ⊤)) ⊗ₜ[Γ(B.toScheme, U.1)] ω₀)) = 0 := by
    intro ω₀
    have hmem : ω₀ ∈ Submodule.span Γ(B.toScheme, U.1)
        (Set.range (KaehlerDifferential.D K Γ(B.toScheme, U.1))) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [pullbackRelativeDifferentialsSectionsEquiv_tmul_D, one_smul]
      exact hderiv_zero a
    · rw [TensorProduct.tmul_zero, map_zero]
      exact map_zero v
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add, map_add]
      erw [LinearMap.map_add, hx, hy, add_zero]
    · intro b x _ hx
      rw [← TensorProduct.smul_tmul]
      have hb : (b • (1 : Γ(Spec (.of K), ⊤))) ⊗ₜ[Γ(B.toScheme, U.1)] x =
          (B.zeroSection.appLE U.1 ⊤ hU).hom b •
            ((1 : Γ(Spec (.of K), ⊤)) ⊗ₜ[Γ(B.toScheme, U.1)] x) := by
        rw [Algebra.smul_def, _root_.mul_one, RingHom.algebraMap_toAlgebra,
          TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
      erw [hb, LinearEquiv.map_smul, smul_abelianHodgeOmega_eq, LinearMap.map_smul, hx,
        smul_eq_mul, mul_zero]
  ext ω
  change v ω = 0
  rw [← e_pb.apply_symm_apply ω]
  generalize e_pb.symm ω = z
  induction z using TensorProduct.inductionOn with
  | tmul r ω₀ =>
    have hr : r ⊗ₜ[Γ(B.toScheme, U.1)] ω₀ =
        r • ((1 : Γ(Spec (.of K), ⊤)) ⊗ₜ[Γ(B.toScheme, U.1)] ω₀) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    erw [hr, LinearEquiv.map_smul, smul_abelianHodgeOmega_eq, LinearMap.map_smul, h_gen ω₀,
      smul_eq_mul, mul_zero]
  | add x y hx hy =>
    rw [map_add]
    erw [LinearMap.map_add, hx, hy, add_zero]

lemma dualNumberPointOfLie_eq_eta_iff (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) :
    dualNumberPointOfLie K B v = η[(B.baseChange (dualNumberBaseProj K)).toOver] ↔ v = 0 := by
  constructor
  · intro hv
    have hfst : dualNumberPointOfLie_scheme K B v = dualNumberBaseProj K ≫ B.zeroSection := by
      have h1 := congrArg (fun p : 𝟙_ (Over (Spec (.of K[ε]))) ⟶
          (B.baseChange (dualNumberBaseProj K)).toOver ↦
        p.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K)) hv
      change (dualNumberPointOfLie K B v).left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K) =
        (B.baseChange (dualNumberBaseProj K)).zeroSection ≫
          pullback.fst B.toOver.hom (dualNumberBaseProj K) at h1
      erw [dualNumberPointOfLie_left_fst, B.zeroSection_baseChange, pullback.lift_fst] at h1
      exact h1
    let U := zeroAffineOpen B
    let hU := zeroSection_preimage_zeroAffineOpen B
    have hle1 : (⊤ : (Spec (.of K[ε])).Opens) ≤ dualNumberPointOfLie_scheme K B v ⁻¹ᵁ U.1 := by
      rw [dualNumberPointOfLie_scheme, Scheme.Hom.comp_preimage]
      exact le_trans (Scheme.Hom.preimage_top _).ge
        (Scheme.Hom.preimage_mono (f := Spec.map _) U.2.fromSpec_preimage_self.ge)
    have hle2 : (⊤ : (Spec (.of K[ε])).Opens) ≤
        (dualNumberBaseProj K ≫ B.zeroSection) ⁻¹ᵁ U.1 := by
      rw [Scheme.Hom.comp_preimage]
      exact le_trans (Scheme.Hom.preimage_top (dualNumberBaseProj K)).ge
        (Scheme.Hom.preimage_mono (f := dualNumberBaseProj K) hU)
    refine eq_zero_of_lieDerivAtZero_eq_zero K B v fun a ↦ ?_
    have happ := ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ hfst U.1 ⊤ hle1 hle2) a
    let hU_aff : IsAffineOpen U.1 := U.2
    let φv : Γ(B.toScheme, U.1) ⟶ .of K[ε] := CommRingCat.ofHom (dualNumberRingHomOfLie K B v)
    have hL : (dualNumberPointOfLie_scheme K B v).appLE U.1 ⊤ hle1 =
        (Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv ≫
          (Spec.map φv).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      rw [← fromSpec_appLE_top hU_aff hU_aff.fromSpec_preimage_self.ge,
        Scheme.Hom.appLE_comp_appLE]
      rfl
    have hR : (dualNumberBaseProj K ≫ B.zeroSection).appLE U.1 ⊤ hle2 =
        B.zeroSection.appLE U.1 ⊤ hU ≫
          (dualNumberBaseProj K).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h_appLE_top : ∀ {R S : CommRingCat.{0}} (φ : R ⟶ S),
        (Spec.map φ).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge = (Spec.map φ).appTop := by
      intro R S φ
      change (Spec.map φ).appLE ⊤ ((Spec.map φ) ⁻¹ᵁ ⊤) le_rfl = _
      rw [Scheme.Hom.appLE_eq_app]
    rw [hL, hR, h_appLE_top, h_appLE_top] at happ
    have hnat1 : (Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv ≫ (Spec.map φv).appTop ≫
          (Scheme.ΓSpecIso (.of K[ε])).hom = φv := by
      rw [spec_map_appTop_eq, ← Category.assoc, (Scheme.ΓSpecIso _).inv_hom_id, Category.id_comp]
    have hnat2 : (dualNumberBaseProj K).appTop ≫ (Scheme.ΓSpecIso (.of K[ε])).hom =
        (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K K[ε]) :=
      spec_map_appTop_eq _
    have happ2 := congrArg (Scheme.ΓSpecIso (.of K[ε])).hom.hom happ
    rw [← ConcreteCategory.comp_apply, Category.assoc] at happ2
    change (((Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv ≫ (Spec.map φv).appTop ≫
        (Scheme.ΓSpecIso (.of K[ε])).hom).hom a) =
      ((B.zeroSection.appLE U.1 ⊤ hU ≫ (dualNumberBaseProj K).appTop ≫
        (Scheme.ΓSpecIso (.of K[ε])).hom).hom a) at happ2
    rw [hnat1, hnat2] at happ2
    have hsnd := congrArg TrivSqZeroExt.snd happ2
    simpa [φv, dualNumberRingHomOfLie, zeroEvalRingHom, algebraMap_eq_inl] using hsnd
  · intro hv
    subst hv
    ext1
    have h_fst : (dualNumberPointOfLie K B 0).left ≫
          pullback.fst B.toOver.hom (dualNumberBaseProj K) =
        η[(B.baseChange (dualNumberBaseProj K)).toOver].left ≫
          pullback.fst B.toOver.hom (dualNumberBaseProj K) := by
      rw [dualNumberPointOfLie_left_fst, dualNumberPointOfLie_scheme_zero]
      change _ = (B.baseChange (dualNumberBaseProj K)).zeroSection ≫
        pullback.fst B.toOver.hom (dualNumberBaseProj K)
      erw [B.zeroSection_baseChange, pullback.lift_fst]
    exact pullback.hom_ext h_fst
      (((dualNumberPointOfLie K B 0).w).trans
        (Over.w η[(B.baseChange (dualNumberBaseProj K)).toOver]).symm)

end DualNumberPointOfLie

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
