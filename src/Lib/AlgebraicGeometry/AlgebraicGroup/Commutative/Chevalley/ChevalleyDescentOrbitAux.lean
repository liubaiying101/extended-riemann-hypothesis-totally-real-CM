module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.Tactic.Lemma

/-!
# Helpers for Quotient Descent Orbit Stability (`ChevalleyDescentOrbitAux`)

Provides base-change section identifications (`sectionsBaseChangeEquiv`,
`appLE_sectionsBaseChangeEquiv`), Galois field-of-definition descent for opens
(`exists_finiteGaloisIntermediateField_open_preimage`), and Galois transitivity on tensor prime
spectra (`prime_galois_orbit_eq`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section BaseChangeSections

variable (k L : Type) [Field k] [Field L] [Algebra k L] (G : Over (Spec (.of k)))

def sectionsBaseChangeEquivAux {U : G.left.Opens} (hU : IsAffineOpen U)
    (a : Algebra k Γ(G.left, U))
    (b : Algebra L Γ(((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))).obj G).left,
      (pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k L))) :
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))).obj G).left ⟶ G.left) ⁻¹ᵁ U))
    (ha : a = letI : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
      ((G.left.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra)
    (hb : b = let pL := Spec.map (CommRingCat.ofHom (algebraMap k L))
      let G_L := (Over.pullback pL).obj G; letI : G_L.left.Over (Spec (.of L)) := ⟨G_L.hom⟩
      ((G_L.left.baseRingToStructurePresheaf L).app
        (op ((pullback.fst G.hom pL : G_L.left ⟶ G.left) ⁻¹ᵁ U))).hom.toAlgebra) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L)); let G_L := (Over.pullback pL).obj G
    let p_L : G_L.left ⟶ G.left := pullback.fst G.hom pL
    { e : @TensorProduct k _ L Γ(G.left, U) _ _ _ a.toModule ≃ₐ[L] Γ(G_L.left, p_L ⁻¹ᵁ U) //
      ∀ (l : L) (r : Γ(G.left, U)),
        e (@TensorProduct.tmul k _ L Γ(G.left, U) _ _ _ a.toModule l r) =
          @algebraMap L Γ(G_L.left, p_L ⁻¹ᵁ U) _ _ b l * p_L.appLE U (p_L ⁻¹ᵁ U) le_rfl r } := by
  subst ha; subst hb; intro pL G_L p_L
  letI : G.left.Over (Spec (.of k)) := ⟨G.hom⟩; letI : G_L.left.Over (Spec (.of L)) := ⟨G_L.hom⟩
  let H_L : IsPullback p_L (G_L.left ↘ Spec (.of L)) (G.left ↘ Spec (.of k)) pL :=
    IsPullback.of_hasPullback G.hom pL
  letI : Algebra k Γ(G.left, U) := ((G.left.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  letI : Algebra L Γ(G_L.left, p_L ⁻¹ᵁ U) :=
    ((G_L.left.baseRingToStructurePresheaf L).app (op (p_L ⁻¹ᵁ U))).hom.toAlgebra
  letI : Algebra k Γ(G_L.left, p_L ⁻¹ᵁ U) :=
    ((algebraMap L Γ(G_L.left, p_L ⁻¹ᵁ U)).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L Γ(G_L.left, p_L ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Module k Γ(G_L.left, p_L ⁻¹ᵁ U) := Module.compHom _ (algebraMap k L)
  have hbc := TauCeti.AlgebraicGeometry.isBaseChange_sectionsBaseChange
    H_L hU.isCompact hU.isQuasiSeparated (W' := p_L ⁻¹ᵁ U) rfl
  have hφ_map (r : k) : (p_L.appLE U (p_L ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(G.left, U) r) =
      algebraMap L Γ(G_L.left, p_L ⁻¹ᵁ U) (algebraMap k L r) :=
    congrArg (fun ψ ↦ ψ.hom r)
      (TauCeti.AlgebraicGeometry.baseRingToStructurePresheaf_app_comp_appLE_of_isPullback
        H_L (W := U) (W' := p_L ⁻¹ᵁ U) le_rfl)
  let gR : Γ(G.left, U) →ₐ[k] Γ(G_L.left, p_L ⁻¹ᵁ U) :=
    { toRingHom := (p_L.appLE U (p_L ⁻¹ᵁ U) le_rfl).hom, commutes' := hφ_map }
  let f : L ⊗[k] Γ(G.left, U) →ₐ[L] Γ(G_L.left, p_L ⁻¹ᵁ U) :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) gR (fun _ _ ↦ Commute.all _ _)
  have hfun : (⇑f : L ⊗[k] Γ(G.left, U) → Γ(G_L.left, p_L ⁻¹ᵁ U)) = hbc.equiv := by
    funext x; induction x using TensorProduct.inductionOn with
    | add a b ha' hb' => simp only [map_add, ha', hb']
    | tmul l r => dsimp only [f]; rw [Algebra.TensorProduct.lift_tmul, hbc.equiv_tmul, Algebra.smul_def, TauCeti.AlgebraicGeometry.sectionsBaseChange_apply]; rfl
  refine ⟨AlgEquiv.ofBijective f (by rw [hfun]; exact hbc.equiv.bijective), fun l r ↦ ?_⟩
  change f (l ⊗ₜ[k] r) = _; rw [Algebra.TensorProduct.lift_tmul]; rfl

def sectionsBaseChangePair {U : G.left.Opens} (hU : IsAffineOpen U) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L)); let G_L := (Over.pullback pL).obj G
    let p_L : G_L.left ⟶ G.left := pullback.fst G.hom pL
    letI := G.hom.sectionsAlgebra U; letI := G_L.hom.sectionsAlgebra (p_L ⁻¹ᵁ U)
    { e : L ⊗[k] Γ(G.left, U) ≃ₐ[L] Γ(G_L.left, p_L ⁻¹ᵁ U) //
      ∀ (l : L) (r : Γ(G.left, U)),
        e (l ⊗ₜ[k] r) = algebraMap L Γ(G_L.left, p_L ⁻¹ᵁ U) l * p_L.appLE U (p_L ⁻¹ᵁ U) le_rfl r } :=
  sectionsBaseChangeEquivAux k L G hU (G.hom.sectionsAlgebra U) _
    (Algebra.algebra_ext _ _ fun _ ↦ by
      let _ : G.left.Over (Spec (.of k)) := ⟨G.hom⟩; rw [Scheme.Hom.algebraMap_sections]
      change _ = ((G.left.baseRingToStructurePresheaf k).app (op U)).hom _
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl)
    (Algebra.algebra_ext _ _ fun _ ↦ by
      let pL := Spec.map (CommRingCat.ofHom (algebraMap k L)); let G_L := (Over.pullback pL).obj G
      let _ : G_L.left.Over (Spec (.of L)) := ⟨G_L.hom⟩; rw [Scheme.Hom.algebraMap_sections]
      change _ = ((G_L.left.baseRingToStructurePresheaf L).app _).hom _
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl)

def sectionsBaseChangeEquiv {U : G.left.Opens} (hU : IsAffineOpen U) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L)); let G_L := (Over.pullback pL).obj G
    let p_L : G_L.left ⟶ G.left := pullback.fst G.hom pL
    letI := G.hom.sectionsAlgebra U; letI := G_L.hom.sectionsAlgebra (p_L ⁻¹ᵁ U)
    L ⊗[k] Γ(G.left, U) ≃ₐ[L] Γ(G_L.left, p_L ⁻¹ᵁ U) :=
  (sectionsBaseChangePair k L G hU).1

lemma sectionsBaseChangeEquiv_tmul {U : G.left.Opens} (hU : IsAffineOpen U) (l : L)
    (r : Γ(G.left, U)) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L)); let G_L := (Over.pullback pL).obj G
    let p_L : G_L.left ⟶ G.left := pullback.fst G.hom pL
    letI := G.hom.sectionsAlgebra U; letI := G_L.hom.sectionsAlgebra (p_L ⁻¹ᵁ U)
    sectionsBaseChangeEquiv k L G hU (l ⊗ₜ[k] r) =
      algebraMap L Γ(G_L.left, p_L ⁻¹ᵁ U) l * p_L.appLE U (p_L ⁻¹ᵁ U) le_rfl r := by
  dsimp only [sectionsBaseChangeEquiv]; exact (sectionsBaseChangePair k L G hU).2 l r

lemma appLE_sectionsBaseChangeEquiv {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra k L₁]
    [Algebra k L₂] (α : L₁ →ₐ[k] L₂) {U : G.left.Opens} (hU : IsAffineOpen U)
    (g : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₂)))).obj G).left ⟶
         ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₁)))).obj G).left)
    (hg₁ : g ≫ pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k L₁))) =
      pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k L₂))))
    (hg₂ : g ≫ ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₁)))).obj G).hom =
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₂)))).obj G).hom ≫
        Spec.map (CommRingCat.ofHom α.toRingHom))
    (x : letI := G.hom.sectionsAlgebra U; L₁ ⊗[k] Γ(G.left, U)) :
    let p₁ := Spec.map (CommRingCat.ofHom (algebraMap k L₁))
    let p₂ := Spec.map (CommRingCat.ofHom (algebraMap k L₂))
    let G₁ := (Over.pullback p₁).obj G; let G₂ := (Over.pullback p₂).obj G
    let p_₁ : G₁.left ⟶ G.left := pullback.fst G.hom p₁
    let p_₂ : G₂.left ⟶ G.left := pullback.fst G.hom p₂
    letI := G.hom.sectionsAlgebra U
    letI := G₁.hom.sectionsAlgebra (p_₁ ⁻¹ᵁ U); letI := G₂.hom.sectionsAlgebra (p_₂ ⁻¹ᵁ U)
    g.appLE (p_₁ ⁻¹ᵁ U) (p_₂ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hg₁])
      (sectionsBaseChangeEquiv k L₁ G hU x) =
      sectionsBaseChangeEquiv k L₂ G hU (Algebra.TensorProduct.map α (AlgHom.id k _) x) := by
  intro p₁ p₂ G₁ G₂ p_₁ p_₂
  let _ := G.hom.sectionsAlgebra U
  let _ := G₁.hom.sectionsAlgebra (p_₁ ⁻¹ᵁ U); let _ := G₂.hom.sectionsAlgebra (p_₂ ⁻¹ᵁ U)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; rw [hx, hy]
  | tmul l r =>
    have appLE_eq {X Y : Scheme} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) {U' : Y.Opens} {V' : X.Opens}
        (e₁ : V' ≤ f₁ ⁻¹ᵁ U') (e₂ : V' ≤ f₂ ⁻¹ᵁ U') : f₁.appLE U' V' e₁ = f₂.appLE U' V' e₂ := by
      subst hf; rfl
    rw [sectionsBaseChangeEquiv_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      sectionsBaseChangeEquiv_tmul, map_mul]
    congr 1
    · have hm : (Scheme.ΓSpecIso (.of L₁)).inv ≫ G₁.hom.appLE ⊤ (p_₁ ⁻¹ᵁ U)
          (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫
          g.appLE (p_₁ ⁻¹ᵁ U) (p_₂ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hg₁]) =
          CommRingCat.ofHom α.toRingHom ≫ (Scheme.ΓSpecIso (.of L₂)).inv ≫
          G₂.hom.appLE ⊤ (p_₂ ⁻¹ᵁ U) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) := by
        rw [Scheme.Hom.appLE_comp_appLE,
          appLE_eq hg₂ _ (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)]
        dsimp only [G₂]
        have htop : (Spec.map (CommRingCat.ofHom α.toRingHom)).appLE ⊤ ⊤
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) =
            (Spec.map (CommRingCat.ofHom α.toRingHom)).appTop := by
          rw [Scheme.Hom.appTop]; congr 2
        rw [← Scheme.Hom.appLE_comp_appLE _ (Spec.map (CommRingCat.ofHom α.toRingHom)) ⊤ ⊤
            (p_₂ ⁻¹ᵁ U) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)
            (le_top.trans_eq (Scheme.Hom.preimage_top _).symm),
          htop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
      rw [Scheme.Hom.algebraMap_sections, Scheme.Hom.algebraMap_sections]
      convert congrArg (fun φ ↦ φ.hom l) hm
    · rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.comp_appLE]
      exact congrArg (fun φ ↦ φ.hom r) (appLE_eq hg₁ _ le_rfl)

end BaseChangeSections

section FieldOfDefinition

lemma exists_finiteGaloisIntermediateField_open_preimage
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (W : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj G).left.Opens) :
    ∃ (k' : FiniteGaloisIntermediateField k (AlgebraicClosure k))
      (W' : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj G).left.Opens),
      let K := AlgebraicClosure k
      let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
      let p' := Spec.map (CommRingCat.ofHom (algebraMap k k'))
      let q' := Spec.map (CommRingCat.ofHom (algebraMap k' K))
      let π_K : ((Over.pullback p).obj G).left ⟶ ((Over.pullback p').obj G).left :=
        pullback.lift (pullback.fst G.hom p) (((Over.pullback p).obj G).hom ≫ q')
          (by rw [pullback.condition, Category.assoc, ← Spec.map_comp]; rfl)
      W = π_K ⁻¹ᵁ W' := by
  classical
  let K := AlgebraicClosure k; let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let G_K := (Over.pullback p).obj G; let p_G : G_K.left ⟶ G.left := pullback.fst G.hom p
  have : IsGalois k K := {}; have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  obtain ⟨s_aff, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun U : G.left.affineOpens ↦ (U.1 : Set G.left)) (fun U ↦ U.1.isOpen)
    (by rw [← Opens.coe_iSup, iSup_affineOpens_eq_top G.left]; rfl)
  let 𝒜 : Finset G.left.Opens := s_aff.image Subtype.val
  have h𝒜_aff : ∀ U ∈ 𝒜, IsAffineOpen U := by
    rintro U hU; obtain ⟨U', _, rfl⟩ := Finset.mem_image.mp hU; exact U'.2
  have h𝒜_cov : (⨆ U ∈ 𝒜, U) = ⊤ := by
    apply Opens.ext; simp only [Opens.coe_iSup, Opens.coe_top, 𝒜, Finset.mem_image,
      Set.iUnion_exists, Set.biUnion_and', Set.iUnion_iUnion_eq_right]
    exact Set.univ_subset_iff.mp hs_cov
  have hS_U : ∀ U : { U // U ∈ 𝒜 }, ∃ S : Finset Γ(G_K.left, p_G ⁻¹ᵁ U.1),
      W ⊓ (p_G ⁻¹ᵁ U.1) = ⨆ f ∈ S, G_K.left.basicOpen f := by
    intro ⟨U, hUmem⟩
    have hU : IsAffineOpen U := h𝒜_aff U hUmem
    have : IsAffineHom p := inferInstanceAs (IsAffineHom (Spec.map _))
    have : IsAffineHom p_G := MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom p).flip ‹_›
    have hU_K : IsAffineOpen (p_G ⁻¹ᵁ U) := hU.preimage p_G
    have : LocallyOfFiniteType G_K.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom p) ‹_›
    have hft : (G_K.hom.appLE ⊤ (p_G ⁻¹ᵁ U) le_top).hom.FiniteType :=
      G_K.hom.finiteType_appLE (isAffineOpen_top _) hU_K le_top
    let _ := G_K.hom.sectionsAlgebra (p_G ⁻¹ᵁ U)
    have hft' : Algebra.FiniteType K Γ(G_K.left, p_G ⁻¹ᵁ U) := by
      rw [← RingHom.finiteType_algebraMap, Scheme.Hom.algebraMap_sections]
      exact RingHom.FiniteType.comp hft
        (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective)
    have : IsNoetherianRing Γ(G_K.left, p_G ⁻¹ᵁ U) := Algebra.FiniteType.isNoetherianRing K _
    have : NoetherianSpace (PrimeSpectrum Γ(G_K.left, p_G ⁻¹ᵁ U)) := inferInstance
    let O : Opens (PrimeSpectrum Γ(G_K.left, p_G ⁻¹ᵁ U)) :=
      ⟨hU_K.fromSpec ⁻¹' (W ⊓ p_G ⁻¹ᵁ U : Set G_K.left),
        (W ⊓ p_G ⁻¹ᵁ U).isOpen.preimage hU_K.fromSpec.continuous⟩
    obtain ⟨S, hS_fin, hS⟩ := (Opens.IsBasis.isCompact_open_iff_eq_finite_iUnion
      PrimeSpectrum.basicOpen PrimeSpectrum.isBasis_basic_opens
      (fun r : Γ(G_K.left, p_G ⁻¹ᵁ U) ↦ PrimeSpectrum.isCompact_basicOpen r) (O : Set _)).mp
      ⟨NoetherianSpace.isCompact _, O.isOpen⟩
    refine ⟨hS_fin.toFinset, Opens.ext (Set.ext fun x ↦ ?_)⟩
    simp only [Opens.coe_inf, Opens.coe_iSup, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iUnion,
      Set.Finite.mem_toFinset, exists_prop]
    by_cases hxU : x ∈ p_G ⁻¹ᵁ U
    · obtain ⟨y, rfl⟩ := hU_K.range_fromSpec.ge hxU
      let y' : PrimeSpectrum Γ(G_K.left, p_G ⁻¹ᵁ U) := y
      have hy : hU_K.fromSpec y ∈ W ⊓ p_G ⁻¹ᵁ U ↔ ∃ f ∈ S, y' ∈ PrimeSpectrum.basicOpen f := by
        change y' ∈ (O : Set (PrimeSpectrum _)) ↔ _
        rw [hS, Set.mem_iUnion₂]; simp only [SetLike.mem_coe, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨f, hf, hxf⟩ ↦ ⟨?_, hxU⟩⟩
      · obtain ⟨f, hf, hyf⟩ := hy.mp hx
        exact ⟨f, hf, (Opens.ext_iff.mp (hU_K.fromSpec_preimage_basicOpen f)).ge hyf⟩
      · exact (hy.mpr ⟨f, hf, (Opens.ext_iff.mp (hU_K.fromSpec_preimage_basicOpen f)).le hxf⟩).1
    · exact ⟨fun ⟨_, hx⟩ ↦ False.elim (hxU hx),
        fun ⟨f, _, hxf⟩ ↦ False.elim (hxU (G_K.left.basicOpen_le f hxf))⟩
  choose S_U hS_U using hS_U
  have hC_f : ∀ (U : { U // U ∈ 𝒜 }) (f : Γ(G_K.left, p_G ⁻¹ᵁ U.1)),
      ∃ s : Finset (K × Γ(G.left, U.1)),
        letI := G.hom.sectionsAlgebra U.1
        letI := G_K.hom.sectionsAlgebra (p_G ⁻¹ᵁ U.1)
        (sectionsBaseChangeEquiv k K G (h𝒜_aff U.1 U.2)).symm f = ∑ p ∈ s, p.1 ⊗ₜ[k] p.2 := by
    intro U f; let _ := G.hom.sectionsAlgebra U.1; let _ := G_K.hom.sectionsAlgebra (p_G ⁻¹ᵁ U.1)
    exact TensorProduct.exists_finset _
  choose C_f hC_f using hC_f
  let C : Finset K := Finset.univ.biUnion fun U : { U // U ∈ 𝒜 } ↦ (S_U U).biUnion fun f ↦ (C_f U f).image Prod.fst
  let k' := FiniteGaloisIntermediateField.adjoin k (C : Set K)
  let p' := Spec.map (CommRingCat.ofHom (algebraMap k k')); let q' := Spec.map (CommRingCat.ofHom (algebraMap k' K))
  let G' := (Over.pullback p').obj G; let π : G'.left ⟶ G.left := pullback.fst G.hom p'
  let π_K : G_K.left ⟶ G'.left := pullback.lift p_G (G_K.hom ≫ q') (by rw [pullback.condition, Category.assoc, ← Spec.map_comp]; rfl)
  have hπK_fst : π_K ≫ π = p_G := pullback.lift_fst _ _ _; have hπK_snd : π_K ≫ G'.hom = G_K.hom ≫ q' := pullback.lift_snd _ _ _
  have hT_U : ∀ (U : { U // U ∈ 𝒜 }) (f : Γ(G_K.left, p_G ⁻¹ᵁ U.1)),
      f ∈ S_U U → ∃ f₀ : Γ(G'.left, π ⁻¹ᵁ U.1),
        π_K.appLE (π ⁻¹ᵁ U.1) (p_G ⁻¹ᵁ U.1) (by rw [← Scheme.Hom.comp_preimage, hπK_fst]) f₀ = f := by
    intro U f hfS
    let _ := G.hom.sectionsAlgebra U.1; let _ := G'.hom.sectionsAlgebra (π ⁻¹ᵁ U.1)
    let _ := G_K.hom.sectionsAlgebra (p_G ⁻¹ᵁ U.1)
    have hmem : ∀ p ∈ C_f U f, p.1 ∈ k'.toIntermediateField := fun x hx ↦
      FiniteGaloisIntermediateField.subset_adjoin k (C : Set K)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨U, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨f, hfS, Finset.mem_image_of_mem _ hx⟩⟩))
    let t₀ : k' ⊗[k] Γ(G.left, U.1) :=
      ∑ x ∈ (C_f U f).attach, (⟨x.1.1, hmem x.1 x.2⟩ : k') ⊗ₜ[k] x.1.2
    refine ⟨sectionsBaseChangeEquiv k k' G (h𝒜_aff U.1 U.2) t₀, ?_⟩
    rw [appLE_sectionsBaseChangeEquiv k G k'.toIntermediateField.val (h𝒜_aff U.1 U.2) π_K hπK_fst hπK_snd]
    have ht : Algebra.TensorProduct.map k'.toIntermediateField.val (AlgHom.id k Γ(G.left, U.1)) t₀ =
        (sectionsBaseChangeEquiv k K G (h𝒜_aff U.1 U.2)).symm f := by
      rw [hC_f U f]; simp only [t₀, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IntermediateField.coe_val]
      exact Finset.sum_attach (C_f U f) fun x ↦ x.1 ⊗ₜ[k] x.2
    rw [ht, AlgEquiv.apply_symm_apply]
  choose f₀ hf₀ using hT_U
  let W' : G'.left.Opens :=
    ⨆ (U : { U // U ∈ 𝒜 }), ⨆ (f : { f // f ∈ S_U U }), G'.left.basicOpen (f₀ U f.1 f.2)
  refine ⟨k', W', ?_⟩
  have hpre_eq : ∀ (U : { U // U ∈ 𝒜 }) (f : { f // f ∈ S_U U }),
      π_K ⁻¹ᵁ G'.left.basicOpen (f₀ U f.1 f.2) = G_K.left.basicOpen f.1 := fun U f ↦ by
    have heq : π_K ⁻¹ᵁ (π ⁻¹ᵁ U.1) = p_G ⁻¹ᵁ U.1 := by rw [← Scheme.Hom.comp_preimage, hπK_fst]
    rw [Scheme.preimage_basicOpen, Scheme.Hom.app_eq_appLE,
      ← Scheme.basicOpen_res_eq G_K.left _ (eqToHom heq.symm).op,
      show (eqToHom heq.symm).op = (homOfLE heq.symm.le).op from rfl,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    exact congrArg G_K.left.basicOpen (hf₀ U f.1 f.2)
  intro K p p' q' π_K; symm; dsimp only [W']; rw [Scheme.Hom.preimage_iSup]
  have hcov_U : (⨆ U : { U // U ∈ 𝒜 }, U.1) = ⊤ := by simpa only [iSup_subtype] using h𝒜_cov
  calc ⨆ U : { U // U ∈ 𝒜 }, π_K ⁻¹ᵁ (⨆ f : { f // f ∈ S_U U }, G'.left.basicOpen (f₀ U f.1 f.2))
      = ⨆ U : { U // U ∈ 𝒜 }, ⨆ f : { f // f ∈ S_U U }, G_K.left.basicOpen f.1 :=
        iSup_congr fun U ↦ (Scheme.Hom.preimage_iSup _ _).trans (iSup_congr (hpre_eq U))
    _ = ⨆ U : { U // U ∈ 𝒜 }, W ⊓ (p_G ⁻¹ᵁ U.1) :=
        iSup_congr fun U ↦ by rw [hS_U U]; simp only [iSup_subtype]
    _ = W ⊓ (⨆ U : { U // U ∈ 𝒜 }, p_G ⁻¹ᵁ U.1) := (inf_iSup_eq W _).symm
    _ = W := by rw [← Scheme.Hom.preimage_iSup, hcov_U, Scheme.Hom.preimage_top, inf_top_eq]

end FieldOfDefinition

section GaloisTransitivity

private lemma galois_invariant_tensor_eq_range
    (k k' : Type) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
    (R : Type) [CommRing R] [Algebra k R] (x : k' ⊗[k] R)
    (hx : ∀ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k R) x = x) :
    ∃ r : R, 1 ⊗ₜ[k] r = x := by
  classical
  let b := Module.Free.chooseBasis k R
  let φ : _ → (k' ⊗[k] R →ₗ[k'] k') := fun i ↦
    (TensorProduct.AlgebraTensorModule.rid k k' k').toLinearMap ∘ₗ (b.coord i).baseChange k'
  have hφ_tmul (i : _) (c : k') (r : R) :
      φ i (c ⊗ₜ[k] r) = algebraMap k k' (b.coord i r) * c := by simp [φ, Algebra.smul_def, mul_comm]
  have hφ_map (i : _) (τ : k' ≃ₐ[k] k') (y : k' ⊗[k] R) :
      φ i (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k R) y) = τ (φ i y) := by
    induction y using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [map_add, ha, hb]
    | tmul _ _ => simp [hφ_tmul, τ.commutes]
  have hmem (i : _) : ∃ a : k, algebraMap k k' a = φ i x :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := k) (E := k') (φ i x)).mpr
      fun τ ↦ by rw [← hφ_map, hx τ]
  choose a ha using hmem
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  let I := s.biUnion fun p ↦ (b.repr p.2).support
  refine ⟨∑ i ∈ I, a i • b i, ?_⟩
  have hx_repr : x = ∑ i ∈ I, (φ i x) ⊗ₜ[k] b i := by
    conv_lhs => rw [hs]
    calc ∑ p ∈ s, p.1 ⊗ₜ[k] p.2
        = ∑ p ∈ s, p.1 ⊗ₜ[k] (∑ i ∈ I, b.coord i p.2 • b i) := by
          refine Finset.sum_congr rfl fun p hp ↦ congrArg (p.1 ⊗ₜ[k] ·) ?_
          rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hp)
            (fun i _ hi ↦ by rw [b.coord_apply, Finsupp.notMem_support_iff.mp hi, zero_smul])]
          conv_lhs => rw [← b.linearCombination_repr p.2, Finsupp.linearCombination_apply, Finsupp.sum]
          rfl
      _ = ∑ i ∈ I, (∑ p ∈ s, algebraMap k k' (b.coord i p.2) * p.1) ⊗ₜ[k] b i := by
          simp only [TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← TensorProduct.sum_tmul, Algebra.smul_def]
      _ = ∑ i ∈ I, (φ i x) ⊗ₜ[k] b i := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ[k] b i) ?_
          rw [hs]; simp only [map_sum, hφ_tmul]
  rw [hx_repr, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ha i, ← mul_one (algebraMap k k' (a i)), ← Algebra.smul_def, TensorProduct.smul_tmul]

lemma prime_galois_orbit_eq
    (k k' : Type) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
    (R : Type) [CommRing R] [Algebra k R] (𝔭 𝔮 : PrimeSpectrum (k' ⊗[k] R))
    (hcomap : 𝔭.asIdeal.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R).toRingHom =
      𝔮.asIdeal.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R).toRingHom) :
    ∃ τ : k' ≃ₐ[k] k',
      𝔭.comap (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k R)).toRingHom = 𝔮 := by
  classical
  let Φ (τ : k' ≃ₐ[k] k') : k' ⊗[k] R →ₐ[k] k' ⊗[k] R := Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k R)
  have hΦ_one : Φ 1 = AlgHom.id k (k' ⊗[k] R) :=
    Algebra.TensorProduct.ext (by ext; simp [Φ]) (by ext; simp [Φ])
  have hΦ_comp (σ τ : k' ≃ₐ[k] k') : (Φ σ).comp (Φ τ) = Φ (τ.trans σ) :=
    Algebra.TensorProduct.ext (by ext; simp [Φ]) (by ext; simp [Φ])
  have hsub : (𝔮.asIdeal : Set (k' ⊗[k] R)) ⊆
      ⋃ τ : k' ≃ₐ[k] k', (𝔭.asIdeal.comap (Φ τ).toRingHom : Set (k' ⊗[k] R)) := by
    intro a ha
    let N : k' ⊗[k] R := ∏ τ : k' ≃ₐ[k] k', Φ τ a
    have hN_inv : ∀ σ : k' ≃ₐ[k] k', Φ σ N = N := fun σ ↦ by
      have hcomp (τ : k' ≃ₐ[k] k') : Φ σ (Φ τ a) = Φ (τ.trans σ) a := congrArg (· a) (hΦ_comp σ τ)
      simp only [N, map_prod, hcomp]; exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun _ ↦ rfl)
    obtain ⟨r, hr⟩ := galois_invariant_tensor_eq_range k k' R N hN_inv
    have hN_q : N ∈ 𝔮.asIdeal := by
      dsimp only [N]
      rw [← Finset.prod_erase_mul Finset.univ (fun τ ↦ Φ τ a) (Finset.mem_univ (1 : k' ≃ₐ[k] k'))]
      refine 𝔮.asIdeal.mul_mem_left _ ?_; rw [hΦ_one, AlgHom.id_apply]; exact ha
    have hr_p : r ∈ 𝔭.asIdeal.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R).toRingHom := by
      rw [hcomap]; simpa [← hr] using hN_q
    obtain ⟨τ, _, hτ⟩ := 𝔭.isPrime.prod_mem_iff.mp (by simpa [N, ← hr] using hr_p : (∏ τ, Φ τ a) ∈ 𝔭.asIdeal)
    exact Set.mem_iUnion.mpr ⟨τ, hτ⟩
  obtain ⟨τ, -, hle⟩ := (Ideal.subset_union_prime (s := Finset.univ) 1 1
    (fun τ _ _ _ ↦ 𝔭.isPrime.comap (Φ τ).toRingHom)).mp (by simpa [Set.mem_iUnion] using hsub)
  refine ⟨τ, PrimeSpectrum.ext (eq_of_le_of_not_lt hle fun hlt ↦ ?_).symm⟩
  algebraize [(Algebra.TensorProduct.includeRight : R →ₐ[k] k' ⊗[k] R).toRingHom]
  have : Algebra.IsIntegral R (k' ⊗[k] R) := ⟨fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => exact ha.add hb
    | tmul c r =>
      rw [← _root_.mul_one c, ← _root_.one_mul r, ← Algebra.TensorProduct.tmul_mul_tmul]
      exact ((Algebra.IsIntegral.isIntegral (R := k) c).map
        (Algebra.TensorProduct.includeLeft : k' →ₐ[k] k' ⊗[k] R)).tower_top.mul
        (by rw [show (1 ⊗ₜ[k] r : k' ⊗[k] R) = algebraMap R (k' ⊗[k] R) r from rfl]; exact isIntegral_algebraMap)⟩
  have hlt' := Ideal.IsIntegral.under_lt_under (R := R) (A := k' ⊗[k] R) hlt
  have hcomp_R : (Φ τ).toRingHom.comp (algebraMap R (k' ⊗[k] R)) = algebraMap R (k' ⊗[k] R) := by
    ext r; simp [Φ, RingHom.algebraMap_toAlgebra]
  have heq : Ideal.under R (𝔭.asIdeal.comap (Φ τ).toRingHom) = Ideal.under R 𝔮.asIdeal := by
    rw [Ideal.under_def, Ideal.under_def, Ideal.comap_comap, hcomp_R]
    simpa [RingHom.algebraMap_toAlgebra] using hcomap
  exact hlt'.ne heq.symm

end GaloisTransitivity

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
