module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.RichData
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Place-Difference Lifts in `∇` (DK Appendix A.5)

For a totally real field `F`, CM abelian Galois extension `H / F`, and `RichDiagram F H S T`,
constructs explicit lifts `xLift v ∈ ∇` of the degree-zero place differences `w - c·w ∈ X_{H,S}`
and expresses their decomposition-group coboundaries `g · xLift v - xLift v ∈ Cl_S^T(H)` in terms
of the local-to-global splitting maps `rd.top.ψFin v` and a fixed archimedean element `uInf`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Explicit place-difference lift data for `(P2)` on a `RichDiagram F H S T`. -/
structure RichLiftData {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (rd : RichDiagram F H S T) where
  vInf : InfinitePlace F
  uInf :
    letI := infPlaceOver_liesOver F H (rd.top.wInf vInf)
    (infiniteLocalSplittingModule (F := F) (H := H) vInf (rd.top.wInf vInf).1).V
  xLift : S → rd.rw.nabla.V
  nablaToX_xLift : ∀ v : S,
    IsPlaceDiff F H Finset.univ S (cmConjAut F H) (wFinAbove F H S rd.top.wFin v)
      ((TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
        (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv.symm
        (rd.rw.nablaToX.hom (xLift v)))
  xLift_coboundary : ∀ (v : S),
    letI := (rd.top.wFin v.1).2
    letI := infPlaceOver_liesOver F H (rd.top.wInf vInf)
    ∀ (g : MulAction.stabilizer (GalG F H) (rd.top.wFin v.1).1.asIdeal)
      (u_g : (localSplittingModule (F := F) (H := H) v.1 (rd.top.wFin v.1).1).V),
      (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (rd.top.wFin v.1).1)
        (localFundamentalClass (F := F) (H := H) v.1 (rd.top.wFin v.1).1)).hom u_g =
        TauCeti.AugmentationIdeal.singleSub ℤ _ 1
          (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1 g) →
      ∃ c_g : (ideleClassRep F H).V,
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c_g =
          ((rd.top.ψFin v.1).hom u_g -
            (globalSplittingModule F H).ρ (cmConjAut F H) ((rd.top.ψFin v.1).hom u_g)) +
          ((globalSplittingModule F H).ρ g.1 ((rd.top.ψInf vInf).hom uInf) -
            (rd.top.ψInf vInf).hom uInf) ∧
        rd.rw.clToNabla.hom
          (Additive.ofMul (ideleClassToRayClassSHom F H S T c_g.toMul)) =
          rd.rw.nabla.ρ g.1 (xLift v) - xLift v

omit [IsAbelianGalois F H] in
private lemma cmConjAut_mem_infStabilizer (w : InfinitePlace H) :
    cmConjAut F H ∈ MulAction.stabilizer (GalG F H) w := by
  rw [MulAction.mem_stabilizer_iff]
  ext x
  have hinv : (cmConjAut F H).symm = cmConjAut F H := AlgEquiv.ext fun y ↦ by
    change (cmConjAut F H)⁻¹ y = cmConjAut F H y
    rw [inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F H)]
  rw [InfinitePlace.smul_apply, hinv, cmConjAut_apply, ← InfinitePlace.norm_embedding_eq w,
    ← InfinitePlace.norm_embedding_eq w]
  change ‖w.embedding (NumberField.IsCMField.complexConj H x)‖ = ‖w.embedding x‖
  rw [NumberField.IsCMField.complexEmbedding_complexConj, Complex.norm_conj]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [IsAbelianGalois F H] in
private lemma coindFunctor_map_coindSingle {D : Subgroup (GalG F H)} {M N : Rep ℤ D}
    (φ : M ⟶ N) (m : M.V) :
    ((Rep.coindFunctor ℤ D.subtype).map φ).hom (coindSingle F H M m) =
      coindSingle F H N (φ.hom m) := by
  classical
  refine Subtype.ext <| funext fun g ↦ ?_
  change φ.hom ((coindSingle F H M m).1 g) = (coindSingle F H N (φ.hom m)).1 g
  dsimp only [coindSingle]
  split_ifs with hg
  · exact Rep.hom_comm_apply φ ⟨g, hg⟩ m
  · exact map_zero φ.hom

private def piSingleRep {G I : Type*} [Monoid G] [DecidableEq I] (X : I → Rep ℤ G)
    (i₀ : I) (x : (X i₀).V) : (Rep.pi X).V :=
  Pi.single i₀ x

private lemma piSingleRep_eq_same {G I : Type*} [Monoid G] [DecidableEq I] (X : I → Rep ℤ G)
    (i₀ : I) (x : (X i₀).V) : piSingleRep X i₀ x i₀ = x := by
  dsimp only [piSingleRep]; simp

private lemma piSingleRep_eq_of_ne {G I : Type*} [Monoid G] [DecidableEq I] (X : I → Rep ℤ G)
    {i₀ i : I} (hi : i ≠ i₀) (x : (X i₀).V) : piSingleRep X i₀ x i = 0 := by
  dsimp only [piSingleRep]; simp [hi]

private lemma pi_sub_apply {G I : Type*} [Monoid G] (X : I → Rep ℤ G) (a b : (Rep.pi X).V)
    (i : I) : (a - b) i = a i - b i := by
  rw [← Rep.piProj_hom_apply i (a - b), ← Rep.piProj_hom_apply i a,
    ← Rep.piProj_hom_apply i b, map_sub]

private lemma piMap_hom_single {G I : Type*} [Monoid G] [DecidableEq I] {X Y : I → Rep ℤ G}
    (f : ∀ i, X i ⟶ Y i) (i₀ : I) (x : (X i₀).V) :
    (Rep.piMap f).hom (piSingleRep X i₀ x) = piSingleRep Y i₀ ((f i₀).hom x) := by
  funext i; rw [Rep.piMap_hom_apply]
  by_cases hi : i = i₀
  · subst hi; rw [piSingleRep_eq_same, piSingleRep_eq_same]
  · rw [piSingleRep_eq_of_ne X hi, piSingleRep_eq_of_ne Y hi, map_zero]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [IsAbelianGalois F H] in
private lemma sumPi_hom_single {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Rep ℤ (GalG F H)} {N : Rep ℤ (GalG F H)}
    (f : ∀ i, X i ⟶ N) (i₀ : I) (x : (X i₀).V) :
    (sumPi F H X f).hom (piSingleRep X i₀ x) = (f i₀).hom x := by
  rw [sumPi_hom_apply, Finset.sum_eq_single i₀]
  · rw [piSingleRep_eq_same]
  · intro i _ hi; rw [piSingleRep_eq_of_ne X hi, map_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma pi_rho_single {G I : Type*} [Monoid G] [DecidableEq I] (X : I → Rep ℤ G)
    (g : G) (i₀ : I) (x : (X i₀).V) :
    (Rep.pi X).ρ g (piSingleRep X i₀ x) = piSingleRep X i₀ ((X i₀).ρ g x) := by
  funext i
  have hp := Rep.hom_comm_apply (Rep.piProj X i) g (piSingleRep X i₀ x)
  rw [Rep.piProj_hom_apply, Rep.piProj_hom_apply] at hp
  rw [hp]
  by_cases hi : i = i₀
  · subst hi; rw [piSingleRep_eq_same, piSingleRep_eq_same]
  · rw [piSingleRep_eq_of_ne X hi, piSingleRep_eq_of_ne X hi, map_zero]

private lemma leftRegular_rho_single_one {G : Type*} [Group G] (g h : G) :
    (Rep.leftRegular ℤ G).ρ g (MonoidAlgebra.single h (1 : ℤ)) =
      MonoidAlgebra.single (g * h) (1 : ℤ) := by
  change (Representation.ofMulAction ℤ G G g) (MonoidAlgebra.single h (1 : ℤ)) = _
  rw [Representation.ofMulAction_single, smul_eq_mul]

private lemma rep_ker_mem {G : Type*} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) {a : A.V}
    (ha : f.hom a = 0) : ∃ k : (kernel f).V, (kernel.ι f).hom k = a :=
  ((Rep.exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (kernelIsKernel f)) a).1 ha

private def repCocycleDiff {G : Type*} [Group G] (W : Rep ℤ G) (c g : G) (w1 w2 : W.V) : W.V :=
  (w1 - W.ρ c w1) + (W.ρ g w2 - w2)

private lemma repCocycleDiff_map {G : Type*} [Group G] {W B : Rep ℤ G} (φ : W ⟶ B)
    (c g : G) (w1 w2 : W.V) :
    φ.hom (repCocycleDiff W c g w1 w2) =
      (φ.hom w1 - B.ρ c (φ.hom w1)) + (B.ρ g (φ.hom w2) - φ.hom w2) := by
  dsimp only [repCocycleDiff]
  rw [map_add, map_sub, map_sub, Rep.hom_comm_apply φ c w1, Rep.hom_comm_apply φ g w2]

private lemma splittingModule_shortExact {G : Type} [Group G] (A : Rep ℤ G)
    (u : groupCohomology A 2) :
    (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
  simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u

private lemma rep_iso_hom_inv {G : Type*} [Group G] {A B : Rep ℤ G} (e : A ≅ B) (b : B.V) :
    e.hom.hom (e.inv.hom b) = b :=
  ConcreteCategory.congr_hom e.inv_hom_id b

private lemma rep_iso_inv_hom {G : Type*} [Group G] {A B : Rep ℤ G} (e : A ≅ B) (a : A.V) :
    e.inv.hom (e.hom.hom a) = a :=
  ConcreteCategory.congr_hom e.hom_inv_id a

/-- Every `RichDiagram` for a CM abelian extension `H / F` of a totally real field admits explicit
place-difference lifts `RichLiftData` (DK Appendix A.5). -/
theorem exists_richLiftData {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (rd : RichDiagram F H S T) :
    Nonempty (RichLiftData F H rd) := by
  classical
  let vInf : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  let wInf := (rd.top.wInf vInf).1
  have := infPlaceOver_liesOver F H (rd.top.wInf vInf)
  let c : GalG F H := cmConjAut F H
  let cInf : MulAction.stabilizer (GalG F H) wInf := ⟨c, cmConjAut_mem_infStabilizer F H wInf⟩
  let projInf := Rep.splittingModuleProj (infiniteLocalUnitsRep (F := F) (H := H) vInf wInf)
    (infiniteLocalFundamentalClass (F := F) (H := H) vInf wInf)
  have hSplInf := splittingModule_shortExact
    (infiniteLocalUnitsRep (F := F) (H := H) vInf wInf)
    (infiniteLocalFundamentalClass (F := F) (H := H) vInf wInf)
  obtain ⟨uInf, huInf⟩ := (Rep.epi_iff_surjective projInf).1 hSplInf.epi_g
    (TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (InfinitePlace.decompositionHom vInf wInf cInf))
  let iInf : InfinitePlace F ⊕ rd.top.S' := .inl vInf
  let iFin (v : S) : InfinitePlace F ⊕ rd.top.S' := .inr ⟨v.1, rd.top.hSS' v.2⟩
  let e1 : MonoidAlgebra ℤ (GalG F H) := MonoidAlgebra.single 1 1
  let ec : MonoidAlgebra ℤ (GalG F H) := MonoidAlgebra.single c 1
  let B := smoothB F H rd.top.S'
  let BFam := fun _ : InfinitePlace F ⊕ rd.top.S' ↦ Rep.leftRegular ℤ (GalG F H)
  let bFin (v : S) : B.V := piSingleRep BFam (iFin v) (e1 - ec)
  let bInf : B.V := piSingleRep BFam iInf (ec - e1)
  let b_v (v : S) : B.V := bFin v + bInf
  have hθB_b (v : S) : rd.bot.θB.hom (b_v v) = 0 := by
    have h1 := rd.bot.θB_inr_single v (e1 - ec) (bFin v)
      (piSingleRep_eq_same BFam (iFin v) _) (fun i hi ↦ piSingleRep_eq_of_ne BFam hi _)
    have h2 := rd.bot.θB_inl_single vInf (ec - e1) bInf
      (piSingleRep_eq_same BFam iInf _) (fun i hi ↦ piSingleRep_eq_of_ne BFam hi _)
    change rd.bot.θB.hom (bFin v + bInf) = 0; rw [map_add, h1, h2]; abel
  have hbKer : ∀ v : S, ∃ k : (kernel rd.bot.θB).V, (kernel.ι rd.bot.θB).hom k = b_v v :=
    fun v ↦ rep_ker_mem rd.bot.θB (hθB_b v)
  choose bKer hbKer_spec using hbKer
  let xLift (v : S) : rd.rw.nabla.V := rd.rw.bToNabla.hom (rd.bθIso.inv.hom (bKer v))
  refine ⟨⟨vInf, uInf, xLift, fun v ↦ ?_, fun v g u_g hu_g ↦ ?_⟩⟩
  · have hc_inf : c • (⟨wInf, Finset.mem_univ _⟩ : infPlacesAbove F H Finset.univ) =
        ⟨wInf, Finset.mem_univ _⟩ := Subtype.ext (MulAction.mem_stabilizer_iff.mp cInf.2)
    let b1Fin : B.V := piSingleRep BFam (iFin v) e1
    let b1Inf : B.V := piSingleRep BFam iInf e1
    have hbFin_eq : bFin v = b1Fin - B.ρ c b1Fin := by
      change piSingleRep BFam (iFin v) (e1 - ec) = b1Fin - (Rep.pi BFam).ρ c b1Fin
      rw [pi_rho_single, leftRegular_rho_single_one, mul_one]
      funext i; rw [pi_sub_apply]; by_cases hi : i = iFin v
      · subst hi; simp only [b1Fin, piSingleRep_eq_same, ec]
      · simp only [b1Fin, piSingleRep_eq_of_ne BFam hi, sub_zero]
    have hbInf_eq : bInf = B.ρ c b1Inf - b1Inf := by
      change piSingleRep BFam iInf (ec - e1) = (Rep.pi BFam).ρ c b1Inf - b1Inf
      rw [pi_rho_single, leftRegular_rho_single_one, mul_one]
      funext i; rw [pi_sub_apply]; by_cases hi : i = iInf
      · subst hi; simp only [b1Inf, piSingleRep_eq_same, ec]
      · simp only [b1Inf, piSingleRep_eq_of_ne BFam hi, sub_zero]
    have hbToY_fin : rd.bot.bToY.hom b1Fin =
        MonoidAlgebra.single (.inr (wFinAbove F H S rd.top.wFin v)) (1 : ℤ) :=
      rd.bot.bToY_inr_single v b1Fin (piSingleRep_eq_same BFam (iFin v) e1)
        (fun i hi ↦ piSingleRep_eq_of_ne BFam hi e1)
    have hbToY_inf : rd.bot.bToY.hom b1Inf =
        MonoidAlgebra.single (.inl ⟨wInf, Finset.mem_univ _⟩) (1 : ℤ) :=
      rd.bot.bToY_inl_single vInf b1Inf (piSingleRep_eq_same BFam iInf e1)
        (fun i hi ↦ piSingleRep_eq_of_ne BFam hi e1)
    have hbToY : rd.bot.bToY.hom (b_v v) =
        MonoidAlgebra.single (Sum.inr (wFinAbove F H S rd.top.wFin v) :
            PlacesAbove F H Finset.univ S) (1 : ℤ) -
          MonoidAlgebra.single (c • (Sum.inr (wFinAbove F H S rd.top.wFin v) :
            PlacesAbove F H Finset.univ S)) (1 : ℤ) := by
      change rd.bot.bToY.hom (bFin v + bInf) = _
      rw [map_add, hbFin_eq, hbInf_eq, map_sub, map_sub,
        Rep.hom_comm_apply rd.bot.bToY c b1Fin, Rep.hom_comm_apply rd.bot.bToY c b1Inf,
        hbToY_fin, hbToY_inf]
      change (MonoidAlgebra.single (.inr (wFinAbove F H S rd.top.wFin v)) (1 : ℤ) -
          Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S) c
            (MonoidAlgebra.single (.inr (wFinAbove F H S rd.top.wFin v)) (1 : ℤ))) +
          (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S) c
            (MonoidAlgebra.single (.inl ⟨wInf, Finset.mem_univ _⟩) (1 : ℤ)) -
          MonoidAlgebra.single (.inl ⟨wInf, Finset.mem_univ _⟩) (1 : ℤ)) = _
      rw [Representation.ofMulAction_single, Representation.ofMulAction_single,
        show c • (Sum.inl ⟨wInf, Finset.mem_univ _⟩ :
          PlacesAbove F H Finset.univ S) = .inl ⟨wInf, Finset.mem_univ _⟩ from
          congrArg Sum.inl hc_inf, sub_self, add_zero]
    rw [IsPlaceDiff, LinearEquiv.apply_symm_apply]
    let xY := rd.bot.ker_θY_iso.inv.hom (rd.rw.nablaToX.hom (xLift v))
    have hcoe := rd.bot.ker_θY_iso_apply xY
    rw [rep_iso_hom_inv rd.bot.ker_θY_iso] at hcoe
    refine hcoe.trans ?_
    have hcomm := ConcreteCategory.congr_hom rd.bToX_comm (bKer v)
    change (kernel.ι (TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S))).hom
        xY = rd.bot.bToY.hom ((kernel.ι rd.bot.θB).hom (bKer v)) at hcomm
    exact hcomm.trans (by rw [hbKer_spec v]; exact hbToY)
  · have := (rd.top.wFin v.1).2
    let WFam := fun i : InfinitePlace F ⊕ rd.top.S' ↦
      Rep.coind (placeDecomp F H rd.top.S' rd.top.wInf rd.top.wFin i).subtype
        (smoothWLoc F H S rd.top.S' rd.top.wInf rd.top.wFin i)
    let W : Rep ℤ (GalG F H) := smoothW F H S rd.top.S' rd.top.wInf rd.top.wFin
    let wFin_g : W.V := piSingleRep WFam (iFin v) (coindSingle F H _
      ((eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1)
          (Rep.augmentationIdeal ℤ _) =
          smoothWLoc F H S rd.top.S' rd.top.wInf rd.top.wFin (iFin v) by
          simp [iFin, smoothWLoc, v.2])).hom
        (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
          (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1 g))))
    let wInf_c : W.V := piSingleRep WFam iInf (coindSingle F H _
      (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
        (InfinitePlace.decompositionHom vInf wInf cInf)))
    let w₀ : W.V := repCocycleDiff W c g.1 wFin_g wInf_c
    have hγ_fin : rd.bot.γ.hom wFin_g =
        piSingleRep BFam (iFin v) (MonoidAlgebra.single g.1 (1 : ℤ) - e1) := by
      obtain ⟨h1, h2⟩ := rd.bot.γ_inr_coindSingle v g wFin_g
        (piSingleRep_eq_same WFam (iFin v) _) (fun i hi ↦ piSingleRep_eq_of_ne WFam hi _)
      funext i; by_cases hi : i = iFin v
      · subst hi; rw [piSingleRep_eq_same]; exact h1
      · rw [piSingleRep_eq_of_ne BFam hi]; exact h2 i hi
    have hγ_inf : rd.bot.γ.hom wInf_c = bInf := by
      obtain ⟨h1, h2⟩ := rd.bot.γ_inl_coindSingle vInf cInf wInf_c
        (piSingleRep_eq_same WFam iInf _) (fun i hi ↦ piSingleRep_eq_of_ne WFam hi _)
      funext i; by_cases hi : i = iInf
      · subst hi; dsimp only [bInf]; rw [piSingleRep_eq_same]; exact h1
      · dsimp only [bInf]; rw [piSingleRep_eq_of_ne BFam hi]; exact h2 i hi
    have hgc : g.1 * c = c * g.1 := mul_comm' g.1 c
    have hγ_w0 : rd.bot.γ.hom w₀ = B.ρ g.1 (b_v v) - b_v v := by
      rw [repCocycleDiff_map rd.bot.γ c g.1 wFin_g wInf_c, hγ_fin, hγ_inf]
      have hfin_eq : piSingleRep BFam (iFin v) (MonoidAlgebra.single g.1 (1 : ℤ) - e1) -
          B.ρ c (piSingleRep BFam (iFin v) (MonoidAlgebra.single g.1 (1 : ℤ) - e1)) =
          B.ρ g.1 (bFin v) - bFin v := by
        change piSingleRep BFam (iFin v) _ - (Rep.pi BFam).ρ c (piSingleRep BFam (iFin v) _) =
          (Rep.pi BFam).ρ g.1 (bFin v) - bFin v
        rw [pi_rho_single, pi_rho_single]
        funext i; rw [pi_sub_apply, pi_sub_apply]; by_cases hi : i = iFin v
        · subst hi
          simp only [bFin, BFam, piSingleRep_eq_same, map_sub, e1, ec,
            Representation.ofMulAction_single, smul_eq_mul, mul_one, hgc]
          abel
        · simp only [bFin, piSingleRep_eq_of_ne BFam hi, sub_self]
      rw [hfin_eq]
      change B.ρ g.1 (bFin v) - bFin v + (B.ρ g.1 bInf - bInf) =
        B.ρ g.1 (bFin v + bInf) - (bFin v + bInf)
      rw [map_add]; abel
    have hθW_w0 : (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin).hom w₀ = 0 := by
      apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ (GalG F H)
      have hcomm := ConcreteCategory.congr_hom rd.bot.comm_γ w₀
      change rd.bot.θB.hom (rd.bot.γ.hom w₀) =
        (Rep.augmentationι ℤ (GalG F H)).hom
          ((smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin).hom w₀) at hcomm
      rw [← hcomm, hγ_w0, map_sub, Rep.hom_comm_apply rd.bot.θB g.1 (b_v v),
        hθB_b v, map_zero, sub_self, map_zero]
    obtain ⟨wKer0, hwKer0⟩ := rep_ker_mem (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin) hθW_w0
    let wKer : rd.Wθ.V := rd.wθIso.inv.hom wKer0
    have hwKer_ι : (kernel.ι (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin)).hom
        (rd.wθIso.hom.hom wKer) = w₀ := by
      rw [rep_iso_hom_inv rd.wθIso, hwKer0]
    have hbKer_w : rd.bθIso.hom.hom (rd.wθToBθ.hom wKer) =
        (kernel rd.bot.θB).ρ g.1 (bKer v) - bKer v := by
      apply (Rep.mono_iff_injective (kernel.ι rd.bot.θB)).1 inferInstance
      have hcomm := ConcreteCategory.congr_hom rd.wToB_comm (rd.wθIso.hom.hom wKer)
      change (kernel.ι rd.bot.θB).hom (rd.bθIso.hom.hom (rd.wθToBθ.hom
          (rd.wθIso.inv.hom (rd.wθIso.hom.hom wKer)))) =
        rd.bot.γ.hom ((kernel.ι (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin)).hom
          (rd.wθIso.hom.hom wKer)) at hcomm
      rw [rep_iso_inv_hom rd.wθIso, hwKer_ι, hγ_w0] at hcomm
      rw [hcomm, map_sub, Rep.hom_comm_apply (kernel.ι rd.bot.θB) g.1 (bKer v), hbKer_spec v]
    have hnabla_w : rd.rw.bToNabla.hom (rd.wθToBθ.hom wKer) =
        rd.rw.nabla.ρ g.1 (xLift v) - xLift v := by
      have hwB : rd.wθToBθ.hom wKer =
          rd.rw.Bθ.ρ g.1 (rd.bθIso.inv.hom (bKer v)) - rd.bθIso.inv.hom (bKer v) := by
        have h1 := congrArg rd.bθIso.inv.hom hbKer_w
        rwa [rep_iso_inv_hom rd.bθIso, map_sub, Rep.hom_comm_apply rd.bθIso.inv g.1 (bKer v)] at h1
      dsimp only [xLift]
      rw [hwB, map_sub, Rep.hom_comm_apply rd.rw.bToNabla g.1 (rd.bθIso.inv.hom (bKer v))]
    let V0 := smoothV0 F H rd.top.S' rd.top.wInf rd.top.wFin
    let V := smoothV F H T rd.top.S' rd.top.wInf rd.top.wFin
    let vFin_g : V.V := (biprod.inl : V0 ⟶ V).hom (piSingleRep _ (iFin v) (coindSingle F H _ u_g))
    let vInf_c : V.V := (biprod.inl : V0 ⟶ V).hom (piSingleRep _ iInf (coindSingle F H _ uInf))
    let v₀ : V.V := repCocycleDiff V c g.1 vFin_g vInf_c
    have hvToW_comp : (biprod.inl : V0 ⟶ V) ≫ richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin =
        richV0ToW F H S rd.top.S' rd.top.wInf rd.top.wFin := by
      dsimp only [richVToW]; rw [biprod.inl_fst_assoc]
    have hvToW_fin : (richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin).hom vFin_g = wFin_g := by
      dsimp only [vFin_g]
      rw [← rep_hom_comp_apply, hvToW_comp, richV0ToW, piMap_hom_single, coindFunctor_map_coindSingle]
      simp only [smoothVLocToWLoc, iFin, v.2, ↓reduceDIte]
      exact congrArg (piSingleRep WFam (iFin v) ∘ coindSingle F H _) (congrArg _ hu_g)
    have hvToW_inf : (richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin).hom vInf_c = wInf_c := by
      dsimp only [vInf_c]
      rw [← rep_hom_comp_apply, hvToW_comp, richV0ToW, piMap_hom_single, coindFunctor_map_coindSingle]
      change piSingleRep _ iInf (coindSingle F H _ (projInf.hom uInf)) = wInf_c
      rw [huInf]
    have hvToW_v0 : (richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin).hom v₀ =
        (kernel.ι (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin)).hom
          (rd.wθIso.hom.hom wKer) := by
      rw [hwKer_ι, repCocycleDiff_map, hvToW_fin, hvToW_inf]; rfl
    have hθ_fin : (richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin).hom
        vFin_g = (rd.top.ψFin v.1).hom u_g := by
      dsimp only [vFin_g]
      rw [← rep_hom_comp_apply, richθ, biprod.inl_desc, sumPi_hom_single]
      exact coindCounit_coindSingle F H (rd.top.ψFin v.1) u_g
    have hθ_inf : (richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin).hom
        vInf_c = (rd.top.ψInf vInf).hom uInf := by
      dsimp only [vInf_c]
      rw [← rep_hom_comp_apply, richθ, biprod.inl_desc, sumPi_hom_single]
      exact coindCounit_coindSingle F H (rd.top.ψInf vInf) uInf
    have hθ_v0 : (richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin).hom v₀ =
        ((rd.top.ψFin v.1).hom u_g -
          (globalSplittingModule F H).ρ c ((rd.top.ψFin v.1).hom u_g)) +
        ((globalSplittingModule F H).ρ g.1 ((rd.top.ψInf vInf).hom uInf) -
          (rd.top.ψInf vInf).hom uInf) := by
      rw [repCocycleDiff_map, hθ_fin, hθ_inf]
    have hproj0 : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin).hom v₀) = 0 := by
      have hcomm := ConcreteCategory.congr_hom rd.top.comm_W v₀
      change (smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin).hom
          ((richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin).hom v₀) =
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
          ((richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin).hom v₀) at hcomm
      rw [← hcomm, hvToW_v0, hwKer_ι, hθW_w0]
    have hSpl := splittingModule_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
    obtain ⟨c_g, hc_g⟩ := ((Rep.exact_iff_function_exact _).1 hSpl.exact _).1 hproj0
    refine ⟨c_g, hc_g.trans hθ_v0, ?_⟩
    exact (rd.snake_comm wKer v₀ c_g hvToW_v0 hc_g).trans hnabla_w

end Lib.BrumerStark.RitterWeiss
