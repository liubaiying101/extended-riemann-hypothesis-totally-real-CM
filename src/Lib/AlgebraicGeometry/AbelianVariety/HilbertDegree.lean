module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Lib.AlgebraicGeometry.AbelianVariety.HilbertPoly
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Degree of `[m]` via Hilbert polynomials

Proves `degree_mulBy_of_closedImmersion_proj`: for an abelian variety `B` over an algebraically
closed field `K` with a projective embedding `i : B ↪ ℙ^N_K` satisfying `[m]^* (i^* 𝒪(1)) ≅
(i^* 𝒪(1))^{\otimes m^2}`, the degree of `[m]` is `m^{2g}` where `g = dim B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory Topology
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace Lib.AlgebraicGeometry.AbelianVariety

private abbrev ProjSym (K : Type) [Field K] (N : ℕ) : Scheme.{0} :=
  Proj (homogeneousSubmodule K (Fin (N + 1) → K))

private lemma bijective_app_freeHomEquiv_symm {X : Scheme.{0}} {F L : X.Modules}
    [SheafOfModules.isInvertible X L] {ι : Type} [Fintype ι] {V : X.Opens} (s : Γ(L, ⊤))
    (j : L.nonvanishingLocus s ⟶ V) (t : ι → Γ(F, V))
    (ht : ∀ (W : X.Opens) (i : W ⟶ V),
      Function.Bijective (Fintype.linearCombination Γ(X, W) fun k ↦ F.presheaf.map i.op (t k)))
    {q : ℕ} (t' : ι → Γ(F ⊗ TauCeti.tensorPow L q, ⊤))
    (ht' : ∀ k, (F ⊗ TauCeti.tensorPow L q).presheaf.map
        (homOfLE (L.nonvanishingLocus_le s)).op (t' k) =
      F.tmulRight (Scheme.Modules.tensorPowSection
        (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) q) (F.presheaf.map j.op (t k)))
    (W : X.Opens) (hW : W ≤ L.nonvanishingLocus s) :
    Function.Bijective (Scheme.Modules.Hom.app
      ((F ⊗ TauCeti.tensorPow L q).freeHomEquiv.symm
        fun k ↦ (F ⊗ TauCeti.tensorPow L q).sectionsEquivTop.symm (t' k)) W) := by
  let i : W ⟶ L.nonvanishingLocus s := homOfLE hW; let sW := L.presheaf.map (homOfLE le_top : W ⟶ ⊤).op s
  have himg (k : ι) : ((F ⊗ TauCeti.tensorPow L q).sectionsEquivTop.symm (t' k)).val (Opposite.op W) =
      F.tmulRight (Scheme.Modules.tensorPowSection sW q) (F.presheaf.map (i ≫ j).op (t k)) := by
    rw [Scheme.Modules.sectionsEquivTop_symm_val, show W.leTop = i ≫ homOfLE (L.nonvanishingLocus_le s) from Subsingleton.elim _ _,
      op_comp, Functor.map_comp_apply, ht' k, Scheme.Modules.map_tmulRight_tensorPowSection]; simp only [← Functor.map_comp_apply, ← op_comp]; rfl
  let B₀ := TauCeti.SheafOfModules.freeBasis (R := X.sheaf) ι (Opposite.op W)
  have key (c : ι → Γ(X, W)) : Scheme.Modules.Hom.app ((F ⊗ TauCeti.tensorPow L q).freeHomEquiv.symm
      fun k ↦ (F ⊗ TauCeti.tensorPow L q).sectionsEquivTop.symm (t' k)) W (B₀.equivFun.symm c) =
      F.tmulRight (Scheme.Modules.tensorPowSection sW q) (Fintype.linearCombination Γ(X, W) (fun k ↦ F.presheaf.map (i ≫ j).op (t k)) c) := by
    rw [Module.Basis.equivFun_symm_apply]; simp only [B₀, TauCeti.SheafOfModules.freeBasis_apply, Fintype.linearCombination_apply, map_sum, map_smul]
    exact (TauCeti.SheafOfModules.freeHomEquiv_symm_val_app_sum_smul (R := X.ringCatSheaf) _ (Opposite.op W) c).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [← himg k]; rfl)
  have hcomp := (Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F sW
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hW) q).comp (ht W (i ≫ j))
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · rw [← B₀.equivFun.symm_apply_apply a, ← B₀.equivFun.symm_apply_apply b] at hab ⊢; rw [key, key] at hab; rw [hcomp.1 hab]
  · obtain ⟨c, hc⟩ := hcomp.2 y; exact ⟨B₀.equivFun.symm c, (key c).trans hc⟩

private lemma isIso_app_of_restrict {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {V : X.Opens} (hVU : V ≤ U) : IsIso (φ.app V) :=
  have hV : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hVU]
  have : IsIso ((M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).hom ≫ φ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) := by
    rw [← Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom U.ι φ (U.ι ⁻¹ᵁ V)]; infer_instance
  hV ▸ IsIso.of_isIso_comp_left (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).hom _

private lemma subsingleton_stalk_kernel_of_restrict_isIso {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ⟶ N) {U : X.Opens} [IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)] {x : X} (hx : x ∈ U) :
    Subsingleton ((kernel φ).presheaf.stalk x) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    obtain ⟨W₁, hxW₁, k₁, rfl⟩ := (kernel φ).presheaf.exists_germ_eq g; let W := W₁ ⊓ U; have hxW : x ∈ W := ⟨hxW₁, hx⟩
    let k := (kernel φ).presheaf.map (homOfLE (inf_le_left : W ≤ W₁)).op k₁
    rw [← (kernel φ).presheaf.germ_res_apply (homOfLE inf_le_left) x hxW k₁]; have : IsIso (φ.app W) := isIso_app_of_restrict φ inf_le_right
    have hk0 : (kernel.ι φ).app W k = 0 := (ConcreteCategory.bijective_of_isIso (φ.app W)).1
      (by rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition]; exact (map_zero _).symm)
    exact (congrArg ((kernel φ).presheaf.germ W x hxW) (((ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor W).map (kernel.ι φ))).mp inferInstance)
      (hk0.trans (map_zero _).symm))).trans (map_zero _)

private lemma subsingleton_stalk_pushforward_of_notMem_range {X Y : Scheme.{0}}
    (i : X ⟶ Y) [IsClosedImmersion i] (M : X.Modules) {y : Y} (hy : y ∉ Set.range i.base) :
    Subsingleton (((Scheme.Modules.pushforward i).obj M).presheaf.stalk y) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    let V' : Y.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨W₁, hyW₁, m₁, rfl⟩ := ((Scheme.Modules.pushforward i).obj M).presheaf.exists_germ_eq g
    rw [← ((Scheme.Modules.pushforward i).obj M).presheaf.germ_res_apply (homOfLE (inf_le_left : W₁ ⊓ V' ≤ W₁)) y ⟨hyW₁, hy⟩ m₁]
    have hm0 : ((Scheme.Modules.pushforward i).obj M).presheaf.map (homOfLE (inf_le_left : W₁ ⊓ V' ≤ W₁)).op m₁ = 0 :=
      Scheme.Modules.section_ext_of_isEmpty (M := M) (hU := ⟨fun ⟨w, hw⟩ ↦ hw.2 ⟨w, rfl⟩⟩) _ 0
    rw [hm0, map_zero]

private lemma subsingleton_stalk_kernel_of_subsingleton {X : Scheme.{0}} {K' M : X.Modules}
    (ι : K' ⟶ M) [Mono ι] {x : X} (hM : Subsingleton (M.presheaf.stalk x)) : Subsingleton (K'.presheaf.stalk x) :=
  subsingleton_of_forall_eq 0 fun g ↦ by
    obtain ⟨W, hxW, s, rfl⟩ := K'.presheaf.exists_germ_eq g
    obtain ⟨V, hxV, j₁, j₂, hj⟩ := M.presheaf.germ_eq x hxW hxW (ι.app W s) 0 ((Subsingleton.elim _ _).trans (map_zero _).symm)
    rw [Subsingleton.elim j₂ j₁, map_zero] at hj
    have hinj : Function.Injective (ι.app V) := (ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor V).map ι)).mp inferInstance
    rw [← K'.presheaf.germ_res_apply j₁ x hxV s, hinj (((ι.mapPresheaf.naturality_apply j₁.op s).trans hj).trans (map_zero _).symm), map_zero]

private lemma subsingleton_stalk_cokernel_of_subsingleton {X : Scheme.{0}} {N Q' : X.Modules}
    (π : N ⟶ Q') [Epi π] {x : X} (_hN : Subsingleton (N.presheaf.stalk x)) : Subsingleton (Q'.presheaf.stalk x) :=
  ⟨fun a b ↦ by obtain ⟨a', rfl⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi π x a; obtain ⟨b', rfl⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi π x b; rw [Subsingleton.elim a' b']⟩

private lemma topologicalKrullDim_range_inter_compl_le {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (i : X ⟶ Y) [IsClosedImmersion i]
    (U : Y.Opens) (hiη : i.base (genericPoint X) ∈ U) {g : ℕ} (hg : 0 < g)
    (hdim : topologicalKrullDim X = (g : WithBot ℕ∞)) :
    topologicalKrullDim ↥(Set.range i.base ∩ (U : Set Y)ᶜ) ≤ ((g - 1 : ℕ) : WithBot ℕ∞) := by
  let S : Set Y := Set.range i.base ∩ (U : Set Y)ᶜ
  have hS_cl : IsClosed S := i.isClosedEmbedding.isClosed_range.inter U.isOpen.isClosed_compl
  rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]; intro p
  let lift (Z : IrreducibleCloseds ↥S) : IrreducibleCloseds X :=
    ⟨i.base ⁻¹' (Subtype.val '' (Z : Set ↥S)),
      ⟨let ⟨w, hw⟩ := Z.isIrreducible.nonempty; let ⟨x, hx⟩ := w.2.1; ⟨x, w, hw, hx.symm⟩,
        fun U₀ V₀ hU₀ hV₀ ⟨x₁, ⟨w₁, hw₁Z, hx₁⟩, hx₁U⟩ ⟨x₂, ⟨w₂, hw₂Z, hx₂⟩, hx₂V⟩ ↦ by
          obtain ⟨A₀, hA₀, rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hU₀
          obtain ⟨B₀, hB₀, rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hV₀
          obtain ⟨w, hwZ, hwA, hwB⟩ := Z.isIrreducible.isPreirreducible (Subtype.val ⁻¹' A₀)
            (Subtype.val ⁻¹' B₀) (hA₀.preimage continuous_subtypeVal) (hB₀.preimage continuous_subtypeVal)
            ⟨w₁, hw₁Z, by rw [Set.mem_preimage, hx₁]; exact hx₁U⟩ ⟨w₂, hw₂Z, by rw [Set.mem_preimage, hx₂]; exact hx₂V⟩
          obtain ⟨x, hx⟩ := w.2.1
          exact ⟨x, ⟨w, hwZ, hx.symm⟩, show i.base x ∈ A₀ from hx ▸ hwA, show i.base x ∈ B₀ from hx ▸ hwB⟩⟩,
      (hS_cl.isClosedMap_subtypeVal _ Z.isClosed).preimage i.base.hom.continuous⟩
  have hlift_mono : StrictMono lift := fun Z₁ Z₂ hlt ↦
    lt_of_le_not_ge (fun _ ⟨w, hw, hx⟩ ↦ ⟨w, hlt.le hw, hx⟩) fun hle ↦ hlt.not_ge fun w hw ↦ by
      obtain ⟨x, hx⟩ := w.2.1; obtain ⟨w', hw', hww'⟩ := hle (show x ∈ lift Z₂ from ⟨w, hw, hx.symm⟩)
      exact Subtype.ext (hx.symm.trans hww'.symm) ▸ hw'
  let X_top : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have htop : lift p.last < X_top := lt_of_le_of_ne (fun _ _ ↦ Set.mem_univ _) fun heq ↦ by
    obtain ⟨w, _, hw⟩ := (show genericPoint X ∈ (lift p.last : Set X) from heq ▸ Set.mem_univ _)
    exact w.2.2 (hw ▸ hiη)
  have hlen : (((p.map lift hlift_mono).snoc X_top htop).length : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) :=
    (le_iSup (fun q : LTSeries (IrreducibleCloseds X) ↦ (q.length : WithBot ℕ∞)) _).trans
      (by simpa [topologicalKrullDim, Order.krullDim] using hdim.le)
  have hnat : ((p.map lift hlift_mono).snoc X_top htop).length ≤ g := by exact_mod_cast hlen
  rw [RelSeries.snoc_length (p.map lift hlift_mono) X_top htop] at hnat
  change p.length + 1 ≤ g at hnat
  exact Nat.cast_le.mpr (by omega)

private lemma eulerChar_twist_shortExact {K : Type} [Field K] {N : ℕ} (n : ℤ)
    {A B C : (ProjSym K N).Modules} {f : A ⟶ B} {g : B ⟶ C} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) [A.IsQuasicoherent] [B.IsQuasicoherent]
    [C.IsQuasicoherent] [A.IsFiniteType] [B.IsFiniteType] :
    eulerChar K (ProjSym K N) (B ⊗ Proj.twistingSheaf _ n) =
      eulerChar K (ProjSym K N) (A ⊗ Proj.twistingSheaf _ n) + eulerChar K (ProjSym K N) (C ⊗ Proj.twistingSheaf _ n) := by
  let T := Proj.twistingSheaf (homogeneousSubmodule K (Fin (N + 1) → K)) n
  have hqc (G : (ProjSym K N).Modules) [G.IsQuasicoherent] : (T ⊗ G).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj _ _ G
  have hft (G : (ProjSym K N).Modules) [G.IsFiniteType] : (T ⊗ G).IsFiniteType := Scheme.Modules.isFiniteType_tensorObj _ G
  have hfin (G : (ProjSym K N).Modules) [G.IsQuasicoherent] [G.IsFiniteType] (q : ℕ) :
      FiniteDimensional K (Scheme.Modules.Cohomology G q) := _root_.AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProjectiveOver K G q
  have : ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₁.IsQuasicoherent := hqc A; have : ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₂.IsQuasicoherent := hqc B
  have : ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₃.IsQuasicoherent := hqc C; have : ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₁.IsFiniteType := hft A
  have : ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₂.IsFiniteType := hft B
  have : ∀ q, FiniteDimensional K (Scheme.Modules.Cohomology ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₁ q) := fun q ↦ hfin _ q
  have : ∀ q, FiniteDimensional K (Scheme.Modules.Cohomology ((ShortComplex.mk f g hfg).map (tensorLeft T)).X₂ q) := fun q ↦ hfin _ q
  have hadd := eulerChar_eq_add K (ProjSym K N) (_root_.AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft T hS)
  have hbr (G : (ProjSym K N).Modules) : eulerChar K (ProjSym K N) (T ⊗ G) = eulerChar K (ProjSym K N) (G ⊗ T) := eulerChar_iso K _ (β_ _ _)
  exact (hbr B).symm.trans (hadd.trans (congrArg₂ (· + ·) (hbr A) (hbr C)))

/-- The degree of `[m]` on an abelian variety `B` over an algebraically closed field `K`,
with a projective embedding `i : B ↪ ℙ^N_K` satisfying `[m]^* (i^* 𝒪(1)) ≅ (i^* 𝒪(1))^{m^2}`,
equals `m^{2g}` where `g = dim B`. -/
theorem degree_mulBy_of_closedImmersion_proj {K : Type} [Field K] [IsAlgClosed K]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety K) (N : ℕ)
    (i : B.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (N + 1) → K)))
    [i.IsOver (Spec (CommRingCat.of K))] [IsClosedImmersion i]
    (m : ℕ) (hm : 0 < m)
    [IsFinite (B.mulBy (m : ℤ)).hom.hom.hom.hom.left]
    [Surjective (B.mulBy (m : ℤ)).hom.hom.hom.hom.left]
    (hquad : TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (B.mulBy (m : ℤ)).hom.hom.hom.hom.left
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ 1), inferInstance⟩) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ 1), inferInstance⟩) ^ (m ^ 2)) :
    ∀ s, TauCeti.GroupScheme.degree (B.mulBy (m : ℤ)).hom.hom s =
      m ^ (2 * Module.finrank K B.TangentSpace) := by
  classical
  intro s
  let g : ℕ := Module.finrank K B.TangentSpace
  have hg_dim : B.dim = (g : WithBot ℕ∞) := B.finrank_tangentSpace_eq_dim.symm
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  rcases eq_or_ne g 0 with hg0 | hg_pos
  · have hmul : B.mulBy (m : ℤ) = 𝟙 B := AbelianVariety.mulBy_eq_id_of_dim_eq_zero (hg_dim.trans (by simp [hg0])) m
    have hf_iso : IsIso f := by change IsIso ((CommGrp.forget₂Grp _).map (B.mulBy (m : ℤ)).hom); rw [hmul]; exact inferInstanceAs (IsIso (𝟙 _))
    rw [GroupScheme.degree_eq_one_of_isIso f]; change 1 = m ^ (2 * g); rw [hg0, mul_zero, pow_zero]
  have hg : 0 < g := Nat.pos_of_ne_zero hg_pos
  have : QuasiSeparatedSpace B.toScheme := quasiSeparatedSpace_of_quasiSeparated B.toOver.hom
  have : Surjective (AbelianVariety.Hom.toSchemeHom (B.mulBy (m : ℤ))) := ‹_›
  have : Flat f.hom.hom.left := AbelianVariety.flat_of_surjective (B.mulBy (m : ℤ))
  have : LocallyOfFinitePresentation f.hom.hom.left := by
    have : LocallyOfFinitePresentation (f.hom.hom.left ≫ B.toOver.hom) := by rw [Over.w f.hom.hom]; infer_instance
    exact locallyOfFinitePresentation_of_comp f.hom.hom.left B.toOver.hom
  let P_N := ProjSym K N; let 𝒜 := homogeneousSubmodule K (Fin (N + 1) → K)
  let d : ℕ := GroupScheme.degree f s; have hd_pos : 0 < d := GroupScheme.degree_pos f s
  let E_flf : FiniteLocallyFreeSheaf B.toScheme := (FiniteLocallyFreeSheaf.pushforward f.hom.hom.left).obj (𝟙_ _)
  let E : B.toScheme.Modules := (Scheme.Modules.pushforward f.hom.hom.left).obj (𝟙_ B.toScheme.Modules)
  have hE_obj : E_flf.obj = E := FiniteLocallyFreeSheaf.pushforward_obj_obj f.hom.hom.left _
  have hrank : E_flf.rank (genericPoint B.toScheme) = d := by
    rw [FiniteLocallyFreeSheaf.rank_pushforward_unit_apply, GroupScheme.finrank_hom_hom_left, Subsingleton.elim (B.toOver.hom (genericPoint B.toScheme)) s]
  obtain ⟨ι, _, hι, V, hηV, t_flf, ht_flf⟩ := E_flf.exists_bijective_linearCombination (genericPoint B.toScheme)
  let eqv_ι : Fin d ≃ ι := Fintype.equivOfCardEq (by rw [hι, hrank, Fintype.card_fin])
  let t (j : Fin d) : Γ(E, V) := (eqToIso hE_obj).hom.app V (t_flf (eqv_ι j))
  have ht (W : B.toScheme.Opens) (jW : W ⟶ V) :
      Function.Bijective (Fintype.linearCombination Γ(B.toScheme, W) fun j ↦ E.presheaf.map jW.op (t j)) := by
    let φW := (eqToIso hE_obj).hom.app W
    have hmap (c : Fin d → Γ(B.toScheme, W)) :
        Fintype.linearCombination Γ(B.toScheme, W) (fun j ↦ E.presheaf.map jW.op (t j)) c =
          φW (Fintype.linearCombination Γ(B.toScheme, W) (fun j ↦ E_flf.obj.presheaf.map jW.op (t_flf (eqv_ι j))) c) := by
      simp only [Fintype.linearCombination_apply, map_sum, t]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      erw [← ((eqToIso hE_obj).hom.mapPresheaf.naturality_apply jW.op (t_flf (eqv_ι j))), Scheme.Modules.Hom.app_smul]; rfl
    exact funext hmap ▸ (ConcreteCategory.bijective_of_isIso φW).comp ((Fintype.bijective_linearCombination_comp_equiv_iff eqv_ι).mpr (ht_flf W jW))
  let W₀ : P_N.Opens := ⟨(i.base '' (V : Set B.toScheme)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hpre_W₀ : i ⁻¹ᵁ W₀ = V := by
    ext x; change i.base x ∉ i.base '' (V : Set B.toScheme)ᶜ ↔ x ∈ V
    exact ⟨fun h ↦ by_contra fun hxV ↦ h ⟨x, hxV, rfl⟩, fun hxV ⟨y, hyV, hyx⟩ ↦ hyV (i.isClosedEmbedding.injective hyx ▸ hxV)⟩
  have hηW₀ : i.base (genericPoint B.toScheme) ∈ W₀ := by change genericPoint B.toScheme ∈ i ⁻¹ᵁ W₀; rw [hpre_W₀]; exact hηV
  obtain ⟨k₀, _, a, ha, hηa, haW₀⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (Set.finite_singleton (i.base (genericPoint B.toScheme))) (Set.singleton_subset_iff.mpr hηW₀)
  let U_proj : P_N.Opens := Proj.basicOpen 𝒜 a
  have hηU : i.base (genericPoint B.toScheme) ∈ U_proj := hηa (Set.mem_singleton _)
  have hpre_le : i ⁻¹ᵁ U_proj ≤ V := fun x (hx : i.base x ∈ U_proj) ↦ hpre_W₀ ▸ (show x ∈ i ⁻¹ᵁ W₀ from haW₀ hx)
  let s_proj : Γ(Proj.twistingSheaf 𝒜 (k₀ : ℤ), ⊤) := Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨a, ha⟩
  let L_k0 : B.toScheme.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 (k₀ : ℤ))
  let s_B : Γ(L_k0, ⊤) := i.pullbackSections (Proj.twistingSheaf 𝒜 (k₀ : ℤ)) ⊤ s_proj
  have hs_B_loc : L_k0.nonvanishingLocus s_B = i ⁻¹ᵁ U_proj :=
    (Scheme.Hom.nonvanishingLocus_pullbackSections i s_proj).trans (congrArg (i ⁻¹ᵁ ·)
      (Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι K _)
        (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) k₀ ⟨a, ha⟩))
  have : E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ _
  obtain ⟨q, hq_ext⟩ := (Filter.eventually_all.mpr fun j : Fin d ↦
    Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection E (U := ⊤)
      (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) s_B
      (E.presheaf.map (homOfLE (hs_B_loc.le.trans hpre_le)).op (t j))).exists
  choose t' ht' using hq_ext
  let L_tw (n : ℤ) : P_N.Modules := Proj.twistingSheaf 𝒜 n
  let M_tw (n : ℤ) : B.toScheme.Modules := (Scheme.Modules.pullback i).obj (L_tw n)
  let c_B := LineBundleClass.pullback i (LineBundleClass.mk ⟨L_tw 1, inferInstance⟩)
  have hM_class (n : ℤ) : LineBundleClass.mk ⟨M_tw n, inferInstance⟩ = c_B ^ n := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback i).obj ⟨L_tw n, inferInstance⟩) = c_B ^ n
    rw [← LineBundleClass.pullback_mk, Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι K _)
      (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) n, LineBundleClass.pullback_zpow]
  let k : ℤ := (k₀ : ℤ) * (q : ℤ)
  obtain ⟨e_pow⟩ : Nonempty (TauCeti.tensorPow L_k0 q ≅ M_tw k) := by
    let Lk0_lb : InvertibleSheaf B.toScheme := ⟨L_k0, inferInstance⟩
    have h1 : LineBundleClass.mk ⟨TauCeti.tensorPow L_k0 q, inferInstance⟩ = LineBundleClass.mk (TauCeti.tensorPow Lk0_lb q) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨eqToIso (InvertibleSheaf.tensorPow_obj Lk0_lb q).symm⟩
    have hcls : LineBundleClass.mk ⟨TauCeti.tensorPow L_k0 q, inferInstance⟩ = LineBundleClass.mk ⟨M_tw k, inferInstance⟩ := by
      rw [h1, LineBundleClass.mk_tensorPow, hM_class k₀, hM_class k, ← zpow_natCast, ← zpow_mul]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls; exact ⟨e⟩
  let F_free : B.toScheme.Modules := (FiniteLocallyFreeSheaf.free B.toScheme (Fin d)).obj
  have hF_free : F_free = SheafOfModules.free (R := B.toScheme.ringCatSheaf) (Fin d) := FiniteLocallyFreeSheaf.free_obj B.toScheme (Fin d)
  let φ : F_free ⟶ E ⊗ M_tw k :=
    ((eqToIso hF_free).hom ≫ (E ⊗ TauCeti.tensorPow L_k0 q).freeHomEquiv.symm
      fun j ↦ (E ⊗ TauCeti.tensorPow L_k0 q).sectionsEquivTop.symm (t' j)) ≫ (E ◁ e_pow.hom)
  let ψ : (Scheme.Modules.pushforward i).obj F_free ⟶ (Scheme.Modules.pushforward i).obj (E ⊗ M_tw k) := (Scheme.Modules.pushforward i).map φ
  have hψ_iso : IsIso ((Scheme.Modules.restrictFunctor U_proj.ι).map ψ) := by
    refine Scheme.Modules.isIso_restrictFunctor_map_of_isIso_app ψ U_proj fun W' hW' ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective, Scheme.Modules.pushforward_map_app]
    have hbi₀ := bijective_app_freeHomEquiv_symm s_B (homOfLE (hs_B_loc.le.trans hpre_le))
      t ht t' ht' (i ⁻¹ᵁ W') (hs_B_loc.symm ▸ fun x hx ↦ hW' hx)
    have hbi_iso {A' B' : B.toScheme.Modules} (e : A' ≅ B') : Function.Bijective (e.hom.app (i ⁻¹ᵁ W')) :=
      ⟨fun a b h ↦ by have h' := congrArg (e.inv.app (i ⁻¹ᵁ W')) h; change (e.hom ≫ e.inv).app (i ⁻¹ᵁ W') a = (e.hom ≫ e.inv).app (i ⁻¹ᵁ W') b at h'; rw [e.hom_inv_id] at h'; exact h',
       fun y ↦ ⟨e.inv.app (i ⁻¹ᵁ W') y, by change (e.inv ≫ e.hom).app (i ⁻¹ᵁ W') y = y; rw [e.inv_hom_id]; rfl⟩⟩
    exact (hbi_iso (E ◁ᵢ e_pow)).comp (hbi₀.comp (hbi_iso (eqToIso hF_free)))
  have : E.IsFinitePresentation := hE_obj ▸ inferInstance; have : F_free.IsFinitePresentation := inferInstance
  have : (E ⊗ M_tw k).IsFinitePresentation := Scheme.Modules.isFinitePresentation_tensorObj B.toScheme E (M_tw k)
  have : ((Scheme.Modules.pushforward i).obj F_free).IsFinitePresentation := inferInstance; have : ((Scheme.Modules.pushforward i).obj (E ⊗ M_tw k)).IsFinitePresentation := inferInstance
  have : (kernel ψ).IsFinitePresentation := Scheme.Modules.isFinitePresentation_kernel ψ; have : (cokernel ψ).IsFinitePresentation := Scheme.Modules.isFinitePresentation_cokernel ψ
  have : (kernel ψ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFinitePresentation _; have : (cokernel ψ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFinitePresentation _
  have : (kernel ψ).IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation _; have : (cokernel ψ).IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation _
  have hK_supp : {x : P_N | Nontrivial ((kernel ψ).presheaf.stalk x)} ⊆ Set.range i.base ∩ (U_proj : Set P_N)ᶜ := fun x hx ↦
    ⟨by_contra fun hnot ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_kernel_of_subsingleton (kernel.ι ψ) (subsingleton_stalk_pushforward_of_notMem_range i F_free hnot)) hx,
     fun hxU ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_kernel_of_restrict_isIso ψ hxU) hx⟩
  have hQ_supp : {x : P_N | Nontrivial ((cokernel ψ).presheaf.stalk x)} ⊆ Set.range i.base ∩ (U_proj : Set P_N)ᶜ := fun x hx ↦
    ⟨by_contra fun hnot ↦ not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_cokernel_of_subsingleton (cokernel.π ψ) (subsingleton_stalk_pushforward_of_notMem_range i (E ⊗ M_tw k) hnot)) hx,
     fun hxU ↦ not_nontrivial_iff_subsingleton.mpr (Scheme.Modules.Hom.subsingleton_stalk_cokernel_of_surjective_app ψ hxU fun W hVU ↦ have := isIso_app_of_restrict ψ hVU; (ConcreteCategory.bijective_of_isIso (ψ.app W)).2) hx⟩
  have hsub_dim := topologicalKrullDim_range_inter_compl_le i U_proj hηU hg (hg_dim ▸ rfl)
  obtain ⟨PK, hPKdeg, hPK⟩ := exists_hilbertPoly_of_dim_support_le K N (g - 1) (kernel ψ) ((IsEmbedding.inclusion hK_supp).isInducing.topologicalKrullDim_le.trans hsub_dim)
  obtain ⟨PQ, hPQdeg, hPQ⟩ := exists_hilbertPoly_of_dim_support_le K N (g - 1) (cokernel ψ) ((IsEmbedding.inclusion hQ_supp).isInducing.topologicalKrullDim_le.trans hsub_dim)
  obtain ⟨P, hPdeg, hPpos, hP⟩ := exists_hilbertPoly_integral K N g B.toScheme i (hg_dim ▸ rfl)
  have heuler_push_twist (M : B.toScheme.Modules) [M.IsQuasicoherent] (n : ℤ) :
      eulerChar K P_N ((Scheme.Modules.pushforward i).obj M ⊗ L_tw n) = eulerChar K B.toScheme (M ⊗ M_tw n) := by
    let Ln := (InvertibleSheaf.toFiniteLocallyFree P_N).obj ⟨L_tw n, inferInstance⟩
    exact (eulerChar_iso K P_N (β_ _ (L_tw n) ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i Ln).app M ≪≫
      (Scheme.Modules.pushforward i).mapIso (whiskerRightIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i Ln)) M ≪≫ β_ _ M))).trans
      (eulerChar_pushforward_of_isAffineHom K B.toScheme i (M ⊗ M_tw n))
  have hE_pull (n : ℤ) : (eulerChar K B.toScheme (E ⊗ M_tw n) : ℚ) = P.eval (((m : ℤ) ^ 2 * n : ℤ) : ℚ) := by
    let Mn := (InvertibleSheaf.toFiniteLocallyFree B.toScheme).obj ⟨M_tw n, inferInstance⟩
    let e_f := β_ _ (M_tw n) ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f.hom.hom.left Mn).app (𝟙_ B.toScheme.Modules) ≪≫
      (Scheme.Modules.pushforward f.hom.hom.left).mapIso (ρ_ _ ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.hom.hom.left Mn))
    obtain ⟨e_pb⟩ : Nonempty ((Scheme.Modules.pullback f.hom.hom.left).obj (M_tw n) ≅ M_tw ((m : ℤ) ^ 2 * n)) := by
      have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback f.hom.hom.left).obj ⟨M_tw n, inferInstance⟩) =
          LineBundleClass.mk ⟨M_tw ((m : ℤ) ^ 2 * n), inferInstance⟩ := by
        have hc_eq : c_B = LineBundleClass.mk ⟨(Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 1), inferInstance⟩ :=
          LineBundleClass.pullback_mk i ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
        have hq' : LineBundleClass.pullback f.hom.hom.left c_B = c_B ^ (m ^ 2) := by rw [hc_eq]; exact hquad
        rw [← LineBundleClass.pullback_mk, hM_class n, hM_class, LineBundleClass.pullback_zpow, hq', ← zpow_natCast, ← zpow_mul]; push_cast; rfl
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls; exact ⟨e⟩
    have h_pf : eulerChar K B.toScheme ((Scheme.Modules.pushforward f.hom.hom.left).obj ((Scheme.Modules.pullback f.hom.hom.left).obj Mn.obj)) =
        eulerChar K B.toScheme ((Scheme.Modules.pullback f.hom.hom.left).obj Mn.obj) := eulerChar_pushforward_of_isAffineHom K B.toScheme f.hom.hom.left _
    rw [eulerChar_iso K B.toScheme e_f, h_pf]; change ((eulerChar K B.toScheme ((Scheme.Modules.pullback f.hom.hom.left).obj (M_tw n)) : ℚ)) = _
    rw [eulerChar_iso K B.toScheme e_pb, hP]
  have hfree_euler (n : ℤ) : (eulerChar K P_N ((Scheme.Modules.pushforward i).obj F_free ⊗ L_tw n) : ℚ) = (d : ℚ) * P.eval (n : ℚ) := by
    have : HasBiproduct (C := B.toScheme.Modules) fun _ : Fin d ↦ M_tw n := HasBiproduct.of_hasCoproduct _
    have : HasBiproduct (C := P_N.Modules) fun _ : Fin d ↦ (Scheme.Modules.pushforward i).obj (M_tw n) := HasBiproduct.of_hasCoproduct _
    let e_push : (Scheme.Modules.pushforward i).obj (F_free ⊗ M_tw n) ≅ ⨁ fun _ : Fin d ↦ (Scheme.Modules.pushforward i).obj (M_tw n) :=
      (Scheme.Modules.pushforward i).mapIso (whiskerRightIso (eqToIso hF_free) (M_tw n) ≪≫ β_ _ (M_tw n) ≪≫
        ((M_tw n).biproductConstIsoTensorFree (R := B.toScheme.sheaf) (Fin d)).symm) ≪≫ (Scheme.Modules.pushforward i).mapBiproduct _
    have hchi_bip : eulerChar K P_N (⨁ fun _ : Fin d ↦ (Scheme.Modules.pushforward i).obj (M_tw n)) =
        d * eulerChar K P_N ((Scheme.Modules.pushforward i).obj (M_tw n)) := by
      simp only [eulerChar]; rw [Scheme.Modules.eulerCharBelow_biproduct_const, Fintype.card_fin]
    rw [heuler_push_twist F_free n, ← eulerChar_pushforward_of_isAffineHom K B.toScheme i _, eulerChar_iso K P_N e_push, hchi_bip,
      eulerChar_pushforward_of_isAffineHom K B.toScheme i _]; push_cast; rw [hP]
  have hdiff (n : ℤ) : P.eval ((m : ℚ) ^ 2 * (n : ℚ)) - (d : ℚ) * P.eval ((n : ℚ) - (k : ℚ)) = (PQ - PK).eval ((n : ℚ) - (k : ℚ)) := by
    let T := L_tw (n - k)
    have : (Limits.image ψ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_image ψ; have : (Limits.image ψ).IsFiniteType := Scheme.Modules.isFiniteType_image ψ
    have hS₁ : (ShortComplex.mk (kernel.ι ψ) (Limits.factorThruImage ψ) ((cancel_mono (Limits.image.ι ψ)).mp (by simp))).ShortExact :=
      (ShortComplex.kernelSequence_exact ψ).shortExact_factorThruImage
    have h1 := eulerChar_twist_shortExact (n - k) hS₁; have h2 := eulerChar_twist_shortExact (n - k) (ShortComplex.shortExact_image_ι_cokernel_π ψ)
    let Lk := (InvertibleSheaf.toFiniteLocallyFree P_N).obj ⟨L_tw k, inferInstance⟩
    let e_push_k : (Scheme.Modules.pushforward i).obj E ⊗ L_tw k ≅ (Scheme.Modules.pushforward i).obj (E ⊗ M_tw k) :=
      β_ _ (L_tw k) ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i Lk).app E ≪≫
        (Scheme.Modules.pushforward i).mapIso (whiskerRightIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i Lk)) E ≪≫ β_ _ E)
    let e_tw : L_tw k ⊗ T ≅ L_tw n := Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι K _)
      (ι_mem_homogeneousSubmodule K _) (iSup_basicOpen_ι_eq_top K _ id (by simp)) k (n - k) ≪≫ eqToIso (congrArg L_tw (by ring))
    have h_tgt : eulerChar K P_N ((Scheme.Modules.pushforward i).obj (E ⊗ M_tw k) ⊗ T) = eulerChar K B.toScheme (E ⊗ M_tw n) := by
      rw [eulerChar_iso K P_N (whiskerRightIso e_push_k.symm T ≪≫ α_ _ (L_tw k) T ≪≫ whiskerLeftIso _ e_tw), heuler_push_twist E n]
    have h_src : (eulerChar K P_N ((Scheme.Modules.pushforward i).obj F_free ⊗ T) : ℚ) = (d : ℚ) * P.eval ((n : ℚ) - (k : ℚ)) := by
      simpa [T] using hfree_euler (n - k)
    have h_diff_q := congrArg (Int.cast (R := ℚ)) (by linarith :
      eulerChar K P_N ((Scheme.Modules.pushforward i).obj (E ⊗ M_tw k) ⊗ T) - eulerChar K P_N ((Scheme.Modules.pushforward i).obj F_free ⊗ T) =
        eulerChar K P_N (cokernel ψ ⊗ T) - eulerChar K P_N (kernel ψ ⊗ T))
    push_cast at h_diff_q; rw [h_tgt, hE_pull n, h_src, hPQ (n - k), hPK (n - k)] at h_diff_q
    simpa [Polynomial.eval_sub] using h_diff_q
  let R₁ : Polynomial ℚ := Polynomial.C ((m : ℚ) ^ 2) * Polynomial.X; let R₂ : Polynomial ℚ := Polynomial.X - Polynomial.C (k : ℚ)
  let Q₁ : Polynomial ℚ := P.comp R₁; let Q₂ : Polynomial ℚ := Polynomial.C (d : ℚ) * P.comp R₂ + (PQ - PK).comp R₂
  have hQ_eq : Q₁ = Q₂ := Polynomial.eq_of_infinite_eval_eq Q₁ Q₂ <|
    (Set.infinite_range_of_injective Int.cast_injective).mono fun q hq ↦ by
      obtain ⟨n, rfl⟩ := hq
      calc Q₁.eval (n : ℚ) = P.eval ((m : ℚ) ^ 2 * (n : ℚ)) := by simp [Q₁, R₁]
        _ = (d : ℚ) * P.eval ((n : ℚ) - (k : ℚ)) + (PQ - PK).eval ((n : ℚ) - (k : ℚ)) := by linarith [hdiff n]
        _ = Q₂.eval (n : ℚ) := by simp [Q₂, R₂]
  have hm_ne : ((m : ℚ) ^ 2) ≠ 0 := by positivity
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have hR₁_deg : R₁.natDegree = 1 := Polynomial.natDegree_C_mul_X _ hm_ne
  have hR₁_lead : R₁.leadingCoeff = (m : ℚ) ^ 2 := by rw [Polynomial.leadingCoeff, hR₁_deg]; dsimp [R₁]; rw [Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
  have hR₂_deg : R₂.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hR₂_lead : R₂.leadingCoeff = 1 := (Polynomial.monic_X_sub_C (k : ℚ)).leadingCoeff
  have hQ₁_lead : Q₁.leadingCoeff = P.leadingCoeff * ((m : ℚ) ^ 2) ^ g := by rw [Polynomial.leadingCoeff_comp (by omega : R₁.natDegree ≠ 0), hPdeg, hR₁_lead]
  have hPs_ne : P.comp R₂ ≠ 0 := fun h0 ↦ hPpos.ne' <| by
    have hlc : (P.comp R₂).leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    rwa [Polynomial.leadingCoeff_comp (by omega : R₂.natDegree ≠ 0), hR₂_lead, one_pow, mul_one] at hlc
  have hRHS_deg : (Polynomial.C (d : ℚ) * P.comp R₂).natDegree = g := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hd_ne) hPs_ne, Polynomial.natDegree_C, zero_add, Polynomial.natDegree_comp, hR₂_deg, mul_one, hPdeg]
  have h_err_deg : ((PQ - PK).comp R₂).degree < (Polynomial.C (d : ℚ) * P.comp R₂).degree := Polynomial.degree_lt_degree <| by
    have h1 : ((PQ - PK).comp R₂).natDegree ≤ g - 1 :=
      Polynomial.natDegree_comp_le.trans (by rw [hR₂_deg, mul_one]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le hPQdeg hPKdeg))
    rw [hRHS_deg]; omega
  have hQ₂_lead : Q₂.leadingCoeff = (d : ℚ) * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt' h_err_deg, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by omega : R₂.natDegree ≠ 0), hR₂_lead, one_pow, mul_one]
  have hpow_eq : ((m : ℚ) ^ 2) ^ g = (d : ℚ) := mul_right_cancel₀ hPpos.ne' <| by
    calc ((m : ℚ) ^ 2) ^ g * P.leadingCoeff = Q₁.leadingCoeff := by rw [hQ₁_lead, mul_comm]
      _ = Q₂.leadingCoeff := congrArg Polynomial.leadingCoeff hQ_eq
      _ = (d : ℚ) * P.leadingCoeff := hQ₂_lead
  have hnat : (m ^ 2) ^ g = d := by exact_mod_cast hpow_eq
  change d = m ^ (2 * g); rw [← hnat, ← pow_mul]

end Lib.AlgebraicGeometry.AbelianVariety
