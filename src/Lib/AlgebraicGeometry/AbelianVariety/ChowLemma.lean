module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.AffineModel
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover

/-! # Chow's lemma and birational pullback injectivity on Picard groups
Proves `exists_chow_modification`, `exists_projective_birational_of_abelianVariety`, and
`pullback_lineBundleClass_injective_of_birational_normal`. -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra

namespace Lib.AlgebraicGeometry.AbelianVariety

section ChowLemma

open MvPolynomial TopologicalSpace MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Chow's lemma for integral schemes of finite type over a field.**
An integral separated scheme `X` of finite type over `Spec K` admits a surjective proper birational
morphism `π : X' ⟶ X` from an integral scheme `X'` admitting an open immersion `j : X' ⟶ P` into
a projective `K`-scheme `P`, which is an isomorphism over a nonempty open `U : X.Opens`.
If `X` is proper over `K`, then `X'` itself is projective over `K`. -/
theorem exists_chow_modification {K : Type} [Field K] (X : Scheme.{0})
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [IsSeparated (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of K))) (_ : IsIntegral X')
      (P : Scheme.{0}) (_ : P.Over (Spec (.of K))) (_ : P.IsProjectiveOver K)
      (j : X' ⟶ P) (_ : IsOpenImmersion j) (_ : j.IsOver (Spec (.of K)))
      (π : X' ⟶ X) (_ : IsProper π) (_ : Surjective π) (_ : π.IsOver (Spec (.of K)))
      (U : X.Opens),
      Nonempty U ∧ IsIso (π ∣_ U) ∧ (IsProper (X ↘ Spec (.of K)) → X'.IsProjectiveOver K) := by
  classical
  let f := X ↘ Spec (.of K)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨s, hs, hd⟩ := X.exists_finite_affine_cover_dense_iInter <| (Set.finite_singleton Set.univ).subset
    fun C hC ↦ Set.mem_singleton_iff.mpr <| Set.Subset.antisymm (Set.subset_univ C)
      (hC.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ C))
  let V : s → X.Opens := fun A ↦ A.val.val; let U : X.Opens := ⨅ A, V A
  have hV : iSup V = ⊤ := by simpa only [V, iSup_subtype] using hs
  have hU : Dense (U : Set X) := by simpa only [U, V, Opens.coe_iInf, Set.iInter_subtype] using hd
  have hUne : Nonempty U := hU.nonempty.to_subtype
  have : CompactSpace U := isCompact_iff_compactSpace.mp <| by
    simpa only [U, Set.sInter_range, Opens.coe_iInf] using QuasiSeparatedSpace.isCompact_sInter
      (α := X) (s := Set.range fun A ↦ (V A : Set X)) (Set.finite_range _)
      (by rintro _ ⟨A, rfl⟩; exact Or.inl (V A).isOpen) (by rintro _ ⟨A, rfl⟩; exact A.val.property.isCompact)
  have : QuasiCompact U.ι := (quasiCompact_iff_compactSpace _).mpr inferInstance
  choose σ hσ P₀ j₀ e₀ hj₀ he₀ using fun a : s ↦
    have : IsAffine (V a).toScheme := a.val.property; TauCeti.exists_projectiveClosedModel ((V a).ι ≫ f)
  have : ∀ a, Finite (σ a) := hσ; have : ∀ a, IsOpenImmersion (j₀ a).left := hj₀
  have : ∀ a, IsClosedImmersion (e₀ a).left := he₀
  have : ∀ a, IsSeparated (P₀ a).hom := fun a ↦ by
    rw [← Over.w (e₀ a)]; exact inferInstanceAs (IsSeparated ((e₀ a).left ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (σ a) K)))
  let T : Over (Spec (.of K)) := ∏ᶜ P₀
  obtain ⟨τ, _, E, _⟩ := Proj.exists_isClosedImmersion_finite_product K P₀ (fun a ↦ ⟨σ a, hσ a, e₀ a, he₀ a⟩)
  have : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K)) :=
    inferInstanceAs (IsProper (Proj (MvPolynomial.homogeneousSubmodule τ K) ↘ Spec (.of K)))
  have : IsProper T.hom := by rw [← Over.w E]; exact inferInstanceAs (IsProper (E.left ≫ Proj.toSpecCoeff _))
  let v : ∀ a, Over.mk (U.ι ≫ f) ⟶ P₀ a := fun a ↦ Over.homMk (X.homOfLE (iInf_le V a) ≫ (j₀ a).left)
    (by rw [Category.assoc, Over.w]; change X.homOfLE (iInf_le V a) ≫ (V a).ι ≫ f = U.ι ≫ f; rw [← Category.assoc, Scheme.homOfLE_ι])
  let g : Over.mk (U.ι ≫ f) ⟶ T := Pi.lift v
  have : IsImmersion (graphClosureSnd f T.hom U g.left (Over.w g)) := isImmersion_graphClosureSnd hV (iInf_le V)
    (fun a ↦ Over.w (Pi.π P₀ a)) (fun a ↦ Over.w (j₀ a)) (fun a ↦ congrArg (fun b : _ ⟶ P₀ a ↦ b.left) (Pi.lift_comp_π v a))
  let X' := graphClosure f T.hom U g.left (Over.w g); let π : X' ⟶ X := graphClosureFst f T.hom U g.left (Over.w g)
  let i : X' ⟶ Proj (MvPolynomial.homogeneousSubmodule τ K) := graphClosureSnd f T.hom U g.left (Over.w g) ≫ E.left
  let : X'.Over (Spec (.of K)) := ⟨π ≫ f⟩
  have : IsModification π := isModification_graphClosureFst hU; have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hi_eq : π ≫ f = i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K) := by
    have hEw : E.left ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K) = T.hom := E.w
    rw [show i = graphClosureSnd f T.hom U g.left (Over.w g) ≫ E.left from rfl, Category.assoc, hEw, graphClosureFst_comp]
  have : QuasiCompact i := inferInstance; let P := i.image
  let : P.Over (Spec (.of K)) := ⟨i.imageι ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K)⟩
  have : i.imageι.IsOver (Spec (.of K)) := ⟨rfl⟩
  refine ⟨X', inferInstance, inferInstance, P, inferInstance, Scheme.IsProjectiveOver.of_isClosedImmersion K i.imageι,
    i.toImage, inferInstance, ⟨by change i.toImage ≫ i.imageι ≫ Proj.toSpecCoeff _ = π ≫ f; rw [Scheme.Hom.toImage_imageι_assoc, ← hi_eq]⟩,
    π, inferInstance, inferInstance, ⟨rfl⟩, U, hUne, inferInstance, fun _ ↦ ?_⟩
  have : IsProper (i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K)) := by rw [← hi_eq]; infer_instance
  have : IsProper i := IsProper.of_comp _ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule τ K))
  have : IsClosedImmersion i := .of_isPreimmersion _ i.isClosedMap.isClosed_range
  have : i.IsOver (Spec (.of K)) := ⟨hi_eq.symm⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K i

/-- Over an algebraically closed field `K`, an abelian variety `A` admits a surjective proper
birational morphism `π : X' ⟶ A.toScheme` from an integral projective scheme `X'` which is an
isomorphism over an open neighbourhood `U` of `A.zeroPoint` and factors as a closed immersion
`X' ↪ A ×_K X'`. -/
theorem exists_projective_birational_of_abelianVariety {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of K))) (_ : IsIntegral X')
      (_ : X'.IsProjectiveOver K) (π : X' ⟶ A.toScheme) (hπ : π ≫ A.toOver.hom = X' ↘ Spec (.of K)),
      IsProper π ∧ Surjective π ∧
        IsClosedImmersion (Limits.pullback.lift (f := A.toOver.hom) (g := X' ↘ Spec (.of K))
          π (𝟙 X') (by rw [hπ, Category.id_comp])) ∧
        ∃ U : A.toScheme.Opens, A.zeroPoint ∈ U ∧ IsIso (π ∣_ U) := by
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  obtain ⟨X', _, _, _, _, _, _, _, _, π₀, _, _, _, U₀, hU₀, _, hX'proj⟩ := exists_chow_modification (K := K) A.toScheme
  have : X'.IsProjectiveOver K := hX'proj inferInstance
  obtain ⟨a, ha, haU₀⟩ := IsLocallyClosed.exists_rationalPoint_mem U₀.isOpen.isLocallyClosed
    A.toOver.hom ⟨hU₀.some.val, hU₀.some.property⟩
  let aOver : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk a (by simpa [Over.tensorUnit_hom] using ha)
  let tA := CartesianMonoidalCategory.toUnit A.toOver
  let τ : A.toOver ⟶ A.toOver := 𝟙 A.toOver * (tA ≫ aOver); let τInv : A.toOver ⟶ A.toOver := 𝟙 A.toOver * (tA ≫ aOver)⁻¹
  have ht (g : A.toOver ⟶ A.toOver) : g ≫ tA = tA := Subsingleton.elim _ _
  have hτ_inv : τ ≫ τInv = 𝟙 A.toOver := by
    change τ ≫ (𝟙 A.toOver * (tA ≫ aOver)⁻¹) = 𝟙 A.toOver
    rw [MonObj.comp_mul, Category.comp_id, GrpObj.comp_inv, ← Category.assoc, ht τ, show τ = 𝟙 A.toOver * (tA ≫ aOver) from rfl, _root_.mul_assoc, mul_inv_cancel, _root_.mul_one]
  have hinv_τ : τInv ≫ τ = 𝟙 A.toOver := by
    change τInv ≫ (𝟙 A.toOver * (tA ≫ aOver)) = 𝟙 A.toOver
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, ht τInv, show τInv = 𝟙 A.toOver * (tA ≫ aOver)⁻¹ from rfl, _root_.mul_assoc, inv_mul_cancel, _root_.mul_one]
  let τIso : A.toScheme ≅ A.toScheme := ⟨τ.left, τInv.left, congrArg Over.Hom.left hτ_inv, congrArg Over.Hom.left hinv_τ⟩
  have hzero : τ.left A.zeroPoint = a (IsLocalRing.closedPoint K) := by
    have hη : η[A.toOver] ≫ τ = aOver := by
      change η[A.toOver] ≫ (𝟙 A.toOver * (tA ≫ aOver)) = aOver
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, show η[A.toOver] ≫ tA = 𝟙 (𝟙_ _) from Subsingleton.elim _ _, Category.id_comp,
        show η[A.toOver] = (1 : 𝟙_ _ ⟶ A.toOver) by rw [← Category.id_comp η[A.toOver], show 𝟙 (𝟙_ _) = toUnit (𝟙_ _) from Subsingleton.elim _ _]; rfl, _root_.one_mul]
    rw [AbelianVariety.zeroPoint_def]; change (η[A.toOver].left ≫ τ.left) (IsLocalRing.closedPoint K) = _; rw [← Over.comp_left, hη]; rfl
  let π : X' ⟶ A.toScheme := π₀ ≫ τIso.inv
  have hπ_eq : π ≫ A.toOver.hom = X' ↘ Spec (.of K) := by
    change (π₀ ≫ τInv.left) ≫ A.toOver.hom = _; rw [Category.assoc, Over.w τInv]; exact (inferInstance : π₀.IsOver (Spec (.of K))).1
  let U : A.toScheme.Opens := τIso.hom ⁻¹ᵁ U₀; have : IsIso τIso.inv := Iso.isIso_inv τIso
  have hπU : IsIso (π ∣_ U) := by
    have h1 : IsIso (π₀ ∣_ (τIso.inv ⁻¹ᵁ U)) := by rw [show τIso.inv ⁻¹ᵁ U = U₀ by ext x; simp [U, τIso.inv_hom_id]]; infer_instance
    rw [show π = π₀ ≫ τIso.inv from rfl, morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (MorphismProperty.of_isPullback (isPullback_morphismRestrict τIso.inv U).flip inferInstance)
  have : IsProper τIso.inv := inferInstance; have : IsProper π := show IsProper (π₀ ≫ τIso.inv) from inferInstance
  have : Surjective π := show Surjective (π₀ ≫ τIso.inv) from inferInstance
  let gr := pullback.lift (f := A.toOver.hom) (g := X' ↘ Spec (.of K)) π (𝟙 X') (by rw [hπ_eq, Category.id_comp])
  have : IsImmersion gr := by
    have : IsImmersion (gr ≫ pullback.snd A.toOver.hom (X' ↘ Spec (.of K))) := by simp only [gr, pullback.lift_snd]; infer_instance
    exact IsImmersion.of_comp gr (pullback.snd A.toOver.hom (X' ↘ Spec (.of K)))
  have : IsProper gr := by
    have : IsProper (gr ≫ pullback.fst A.toOver.hom (X' ↘ Spec (.of K))) := by simp only [gr, pullback.lift_fst]; infer_instance
    exact IsProper.of_comp gr (pullback.fst A.toOver.hom (X' ↘ Spec (.of K)))
  exact ⟨X', inferInstance, inferInstance, inferInstance, π, hπ_eq, inferInstance, inferInstance,
    IsClosedImmersion.of_isPreimmersion gr gr.isClosedMap.isClosed_range, U, show τ.left A.zeroPoint ∈ U₀ by rw [hzero]; exact haU₀, hπU⟩

end ChowLemma

section BirationalPicard

open Opposite TopologicalSpace MonoidalCategory
open scoped TensorProduct

/-- Under a projective birational morphism `π : X' ⟶ X` between integral schemes with `X` locally
Noetherian and normal (`Γ(X, V)` integrally closed for every affine open `V`), `π_* 𝒪_{X'} = 𝒪_X`
on every affine open `V`. -/
theorem bijective_app_of_birational_normal {K : Type} [Field K] {X X' : Scheme.{0}}
    [X.Over (Spec (.of K))] [X'.Over (Spec (.of K))] (π : X' ⟶ X) [π.IsOver (Spec (.of K))]
    [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X]
    (hnorm : ∀ V : X.affineOpens, IsIntegrallyClosed Γ(X, V))
    (hproj : ∃ (P : Scheme.{0}) (_ : P.Over (Spec (.of K))) (_ : P.IsProjectiveOver K)
      (j : X' ⟶ P) (hj : π ≫ (X ↘ Spec (.of K)) = j ≫ (P ↘ Spec (.of K))),
      IsClosedImmersion (Limits.pullback.lift π j hj))
    (hbirat : ∃ U : X.Opens, Nonempty U ∧ IsIso (π ∣_ U)) :
    ∀ V : X.affineOpens, Function.Bijective (π.app V) := by
  obtain ⟨P, _, _, j, hj, hclosed⟩ := hproj
  obtain ⟨U, hUne, hπU⟩ := hbirat
  obtain ⟨M, _, _, _, eP, heP, heP_over⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := K) (X := P)
  intro V
  obtain hVe | hVne := (V.val : Set X).eq_empty_or_nonempty
  · have : Subsingleton Γ(X, V.val) := CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty (Opens.ext hVe))
    have : Subsingleton Γ(X', π ⁻¹ᵁ V.val) := CommRingCat.subsingleton_of_isTerminal
      (X'.sheaf.isTerminalOfEqEmpty (Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hVe.subset hx)))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let R : Type := Γ(X, V.val); let hV : IsAffineOpen V.val := V.property
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op V.val)).hom.toAlgebra
  let f := X ↘ Spec (.of K); let q := P ↘ Spec (.of K)
  let pR := Spec.map (CommRingCat.ofHom (algebraMap K R))
  let Y := (π ⁻¹ᵁ V.val).toScheme; let : Y.Over (Spec (.of R)) := ⟨(π ∣_ V.val) ≫ hV.isoSpec.hom⟩
  have hVf : V.val.ι ≫ f = hV.isoSpec.hom ≫ pR := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop,
      ← Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]
    change _ = (Scheme.ΓSpecIso (.of K)).hom ≫
      ((X.baseRingToStructurePresheaf K).app (op V.val)) ≫ V.val.topIso.inv
    rw [X.baseRingToStructurePresheaf_app_eq_appLE K V.val, ← Category.assoc, Iso.hom_inv_id_assoc]
    have hVtop : V.val ≤ f ⁻¹ᵁ ⊤ := by simp
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.resLE_comp_ι f hVtop, Scheme.Hom.comp_appTop]
    conv_lhs => rhs; rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top f hVtop]
    have htop1 : (⊤ : (Spec (.of K)).Opens).ι.appTop ≫ (⊤ : (Spec (.of K)).Opens).topIso.hom = 𝟙 _ := by
      rw [Scheme.Opens.topIso_hom, Scheme.Hom.appTop]; change (Spec (.of K)).presheaf.map _ ≫ _ = _
      erw [← Functor.map_comp]
      have hh : ∀ (α : op (⊤ : (Spec (.of K)).Opens) ⟶ op ⊤), (Spec (.of K)).presheaf.map α = 𝟙 _ :=
        fun α ↦ by rw [Subsingleton.elim α (𝟙 _), CategoryTheory.Functor.map_id]
      exact hh _
    rw [← Category.assoc _ (⊤ : (Spec (.of K)).Opens).topIso.hom, htop1, Category.id_comp]
  have hYproj : Y.IsProjectiveOver R := by
    let Q := pullback (V.val.ι ≫ f) q
    let φV := pullback.map (V.val.ι ≫ f) q f q V.val.ι (𝟙 P) (𝟙 _) (by simp) (by simp)
    let i := pullback.lift π j hj
    let k : Y ⟶ Q := pullback.lift (π ∣_ V.val) ((π ⁻¹ᵁ V.val).ι ≫ j) (by rw [Category.assoc, ← hj, ← morphismRestrict_ι_assoc])
    have : IsClosedImmersion k := MorphismProperty.of_isPullback (IsPullback.of_bot
      (by rw [pullback.lift_fst, pullback.lift_fst]; exact (isPullback_morphismRestrict π V.val).flip)
      (by apply pullback.hom_ext
          · rw [Category.assoc (π ⁻¹ᵁ V.val).ι i, pullback.lift_fst, Category.assoc k φV,
              show φV ≫ pullback.fst f q = pullback.fst (V.val.ι ≫ f) q ≫ V.val.ι by simp [φV, pullback.map],
              ← Category.assoc k, pullback.lift_fst, morphismRestrict_ι]
          · rw [Category.assoc (π ⁻¹ᵁ V.val).ι i, pullback.lift_snd, Category.assoc k φV,
              show φV ≫ pullback.snd f q = pullback.snd (V.val.ι ≫ f) q by simp [φV, pullback.map], pullback.lift_snd])
      (IsPullback.of_iso_pullback ⟨by simp [φV]⟩ (pullbackRightPullbackFstIso f q V.val.ι).symm
        (by simp) (by apply pullback.hom_ext <;> simp [φV])).flip) hclosed
    let q' := Proj.toSpecCoeff (homogeneousSubmodule K M)
    have hq' : eP ≫ q' = q := by change eP ≫ Proj.toSpecCoeff _ = _; rw [Proj.toSpecCoeff_homogeneousSubmodule]; exact heP_over.1
    let m₀ := pullback.map pR q pR q' (𝟙 _) eP (𝟙 _) (by simp) (by rw [Category.comp_id, hq'])
    let mₑ := pullback.map (V.val.ι ≫ f) q pR q hV.isoSpec.hom (𝟙 P) (𝟙 _) (by rw [hVf, Category.comp_id]) (by simp)
    have : IsIso mₑ := inferInstance
    have : IsClosedImmersion m₀ := MorphismProperty.of_isPullback (IsPullback.of_right (by
      rw [show m₀ ≫ pullback.fst _ q' = pullback.fst _ q by simp [m₀, pullback.map], hq']
      exact IsPullback.of_hasPullback _ _) (by simp [m₀, pullback.map]) (IsPullback.of_hasPullback _ _)).flip heP
    let m₁ := mₑ ≫ m₀; have : IsClosedImmersion m₁ := inferInstance
    let m : Y ⟶ Proj (homogeneousSubmodule R (R ⊗[K] M)) :=
      k ≫ m₁ ≫ (pullbackSymmetry _ _).hom ≫ (Proj.symmetricAlgebraBaseChangeIso K R M).inv
    have : IsClosedImmersion m := inferInstance
    have : m.IsOver (Spec (.of R)) := ⟨by
      simp only [m, m₁, Category.assoc]; change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ projToSpec R (R ⊗[K] M) = _
      rw [← Proj.toSpecCoeff_homogeneousSubmodule, Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff, pullbackSymmetry_hom_comp_snd,
        show m₀ ≫ pullback.fst _ q' = pullback.fst _ q by simp [m₀, pullback.map],
        show mₑ ≫ pullback.fst _ q = pullback.fst _ q ≫ hV.isoSpec.hom by simp [mₑ, pullback.map], pullback.lift_fst_assoc]; rfl⟩
    exact Scheme.IsProjectiveOver.of_isClosedImmersion R m
  have : Module.Finite R (Scheme.Modules.Cohomology (𝟙_ Y.Modules) 0) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver R (𝟙_ Y.Modules) 0
  let : Algebra R Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have hfinY : Module.Finite R Γ(Y, ⊤) := Module.Finite.equiv ((Scheme.Modules.cohomologyZeroBaseLinearEquiv R Y
    (𝟙_ Y.Modules)).trans (Scheme.Modules.structureSheafSectionsBaseLinearEquiv R Y))
  let : Algebra R Γ(X', π ⁻¹ᵁ V.val) := (π.app V.val).hom.toAlgebra
  have happ : ((π ∣_ V.val) ≫ hV.isoSpec.hom).appTop ≫ (π ⁻¹ᵁ V.val).topIso.hom = (Scheme.ΓSpecIso (.of R)).hom ≫ π.app V.val := by
    rw [Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop, ← Scheme.Hom.resLE_eq_morphismRestrict,
      Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, ← Scheme.Hom.app_eq_appLE]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hfin : Module.Finite R Γ(X', π ⁻¹ᵁ V.val) := Module.Finite.equiv
    { __ := (π ⁻¹ᵁ V.val).topIso.commRingCatIsoToRingEquiv
      map_smul' r x := by
        change (π ⁻¹ᵁ V.val).topIso.hom (((Y.baseRingToStructurePresheaf R).app (op ⊤)).hom r * x) = (π.app V.val).hom r * (π ⁻¹ᵁ V.val).topIso.hom x
        rw [map_mul]; congr 1; rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom]
        erw [Scheme.Modules.baseRingToGlobalSections_apply]
        change ((π ∣_ V.val ≫ hV.isoSpec.hom).appTop ≫ (π ⁻¹ᵁ V.val).topIso.hom) ((Scheme.ΓSpecIso (.of R)).inv r) = _
        rw [happ, ← ConcreteCategory.comp_apply, Iso.inv_hom_id_assoc] }
  let W : X.Opens := V.val ⊓ U; have hWV : W ≤ V.val := inf_le_left
  have : Nonempty W := ⟨⟨_, (PreirreducibleSpace.isPreirreducible_univ (X := X) V.val U V.val.isOpen U.isOpen
    (by simpa using hVne) (by simpa using ⟨hUne.some.val, hUne.some.property⟩)).some_mem.2⟩⟩
  have hπW_iso : IsIso (π ∣_ W) := IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) hπU inf_le_right
  have hπW : IsIso (π.app W) := by
    have htop : IsIso ((π.resLE W (π ⁻¹ᵁ W) le_rfl).app ⊤) := by rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
    rw [Scheme.Hom.resLE_app_top, ← Scheme.Hom.app_eq_appLE] at htop
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (π.app W) (π ⁻¹ᵁ W).topIso.inv inferInstance
      (@IsIso.of_isIso_comp_left _ _ _ _ _ W.topIso.hom _ inferInstance htop)
  have : Nonempty V.val := hVne.to_subtype
  have : Nonempty (π ⁻¹ᵁ W) := by
    by_contra h
    have : Subsingleton Γ(X', π ⁻¹ᵁ W) := CommRingCat.subsingleton_of_isTerminal (X'.sheaf.isTerminalOfEqEmpty (Opens.ext (Set.not_nonempty_iff_eq_empty'.mp h)))
    exact not_subsingleton Γ(X, W) (ConcreteCategory.bijective_of_isIso (π.app W)).1.subsingleton
  have : Nonempty (π ⁻¹ᵁ V.val) := ⟨⟨_, π.preimage_mono hWV (Classical.choice ‹Nonempty (π ⁻¹ᵁ W)›).property⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V.val V.property; have := hnorm V
  let σ := X'.presheaf.map (homOfLE (π.preimage_mono hWV)).op ≫ inv (π.app W) ≫ X.germToFunctionField W
  have hσ : Function.Injective σ := (X.germToFunctionField_injective _).comp
    ((ConcreteCategory.bijective_of_isIso (inv (π.app W))).1.comp (map_injective_of_isIntegral X' _))
  have hσφ (a : R) : σ (π.app V.val a) = algebraMap R X.functionField a := by
    have : π.app V.val ≫ σ = X.germToFunctionField V.val := by
      rw [← Category.assoc]; erw [(π.naturality (homOfLE hWV).op).symm]
      rw [Category.assoc, IsIso.hom_inv_id_assoc]; exact TopCat.Presheaf.germ_res _ _ _ _
    exact congr($this a)
  refine ⟨fun a b hab ↦ IsFractionRing.injective R X.functionField (by rw [← hσφ, ← hσφ, hab]), fun b ↦ ?_⟩
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  have halg : σ.hom.comp (π.app V.val).hom = algebraMap R X.functionField := RingHom.ext hσφ
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ⟨p, hp, by rw [← halg, ← Polynomial.hom_eval₂]; exact (congrArg σ hpb).trans (map_zero _)⟩
  exact ⟨a, hσ (by rw [hσφ, ha])⟩

section PicardInj

open _root_.AlgebraicGeometry.Scheme.Modules hiding pullback

/-- If `π : X' ⟶ X` satisfies `π_* 𝒪_{X'} = 𝒪_X` on every affine open of `X`, then pullback of
line-bundle classes along `π` is injective. -/
theorem pullback_lineBundleClass_injective_of_bijective_app {X X' : Scheme.{0}} (π : X' ⟶ X)
    (hπ : ∀ V : X.affineOpens, Function.Bijective (π.app V)) :
    Function.Injective (TauCeti.AlgebraicGeometry.LineBundleClass.pullback π) := by
  have hπ_all : ∀ W : X.Opens, Function.Bijective (π.app W) := fun W ↦ by
    let cov : {V : X.affineOpens // V.val ≤ W} → X.Opens := fun V ↦ V.1.val
    have hcov : W ≤ iSup cov := fun _ hx ↦ by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
      exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
    have hnat {U V : X.Opens} (i : V ⟶ U) (x : Γ(X, U)) : π.app V (X.presheaf.map i.op x) =
        X'.presheaf.map (homOfLE (π.preimage_mono i.le)).op (π.app U x) := by erw [(ConcreteCategory.congr_hom (π.naturality i.op) x).symm]; rfl
    refine ⟨fun a b hab ↦ X.sheaf.eq_of_locally_eq' cov W (fun V ↦ homOfLE V.2) hcov a b fun V ↦ (hπ V.1).1 <| by
      change π.app (cov V) (X.presheaf.map (homOfLE V.2).op a) = π.app (cov V) (X.presheaf.map (homOfLE V.2).op b); rw [hnat, hnat, hab], fun s ↦ ?_⟩
    choose a ha using fun V : {V : X.affineOpens // V.val ≤ W} ↦ (hπ V.1).2 (X'.presheaf.map (homOfLE (π.preimage_mono V.2)).op s)
    obtain ⟨r, hr, -⟩ := X.sheaf.existsUnique_gluing' cov W (fun V ↦ homOfLE V.2) hcov a fun V₁ V₂ ↦
      X.sheaf.eq_of_locally_eq' (fun Z : {Z : X.affineOpens // Z.val ≤ cov V₁ ⊓ cov V₂} ↦ Z.1.val)
        (cov V₁ ⊓ cov V₂) (fun Z ↦ homOfLE Z.2) (fun _ hx ↦ by
          obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx (cov V₁ ⊓ cov V₂).isOpen
          exact Opens.mem_iSup.mpr ⟨⟨⟨Z, hZ⟩, hZW⟩, hxZ⟩) _ _ fun Z ↦ (hπ Z.1).1 <| by
        change π.app Z.1.val (X.presheaf.map (homOfLE Z.2).op (X.presheaf.map (Opens.infLELeft _ _).op (a V₁))) =
          π.app Z.1.val (X.presheaf.map (homOfLE Z.2).op (X.presheaf.map (Opens.infLERight _ _).op (a V₂)))
        rw [hnat, hnat, hnat, hnat, ha V₁, ha V₂]; simp only [← ConcreteCategory.comp_apply, ← X'.presheaf.map_comp]; rfl
    refine ⟨r, X'.sheaf.eq_of_locally_eq' (fun V ↦ π ⁻¹ᵁ cov V) (π ⁻¹ᵁ W) (fun V ↦ homOfLE (π.preimage_mono V.2))
      (by rw [← Scheme.Hom.preimage_iSup]; exact π.preimage_mono hcov) _ _ fun V ↦ ?_⟩
    change X'.presheaf.map (homOfLE (π.preimage_mono V.2)).op (π.app W r) = _; rw [← hnat (homOfLE V.2) r]; exact (congrArg (π.app (cov V)) (hr V)).trans (ha V)
  let η₀ : 𝟙_ X.Modules ⟶ (pushforward π).obj (𝟙_ X'.Modules) := _root_.SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom
  have hη₀ : IsIso η₀ := let e := PresheafOfModules.isoMk (fun U : X.Opensᵒᵖ ↦ @asIso _ _ _ _ (η₀.val.app U)
    ((ConcreteCategory.isIso_iff_bijective _).mpr (hπ_all U.unop))) (fun _ _ f ↦ η₀.val.naturality f)
    ⟨(SheafOfModules.fullyFaithfulForget _).preimage e.inv, SheafOfModules.hom_ext e.hom_inv_id, SheafOfModules.hom_ext e.inv_hom_id⟩
  have hinj : Function.Injective (LineBundleClass.pullbackHom π) := by
    rw [injective_iff_map_eq_one]; intro c hc
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff] at hc
    obtain ⟨e'⟩ := hc; have he'_iso : IsIso e'.hom := inferInstance; rw [LineBundleClass.mk_eq_one_iff]
    let adj := pullbackPushforwardAdjunction π; let φ_adj := adj.homEquiv L.obj (𝟙_ X'.Modules) e'.hom
    let φ : L.obj ⟶ 𝟙_ X.Modules := φ_adj ≫ inv η₀
    have hpull_φ : (Scheme.Modules.pullback π).map φ = e'.hom ≫ (pullbackObjUnitIso π).inv := by
      have hη : (Scheme.Modules.pullback π).map η₀ ≫ adj.counit.app (𝟙_ X'.Modules) = (pullbackObjUnitIso π).hom := by
        rw [← adj.homEquiv_symm_apply _ _ η₀]; exact (Equiv.symm_apply_eq _).mpr (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom π).symm
      rw [Functor.map_comp, ← show adj.counit.app (𝟙_ X'.Modules) ≫ (pullbackObjUnitIso π).inv = (Scheme.Modules.pullback π).map (inv η₀) by
        rw [Iso.comp_inv_eq, ← hη, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp],
        ← Category.assoc, (adj.homEquiv_symm_apply _ _ φ_adj).symm.trans (Equiv.symm_apply_apply _ _)]; rfl
    have : IsIso ((Scheme.Modules.pullback π).map φ) := by rw [hpull_φ]; exact @IsIso.comp_isIso _ _ _ _ _ e'.hom _ he'_iso inferInstance
    have : IsIso φ := by
      obtain ⟨ι, V, hV, eL⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
      refine (isIso_iff_of_isOpenCover hV φ).mpr fun i ↦ ?_
      rw [← NatIso.isIso_map_iff (restrictFunctorIsoPullback (V i).ι) φ]
      let t : 𝟙_ (V i).toScheme.Modules ≅ L.obj.restrict (V i).ι := (eL i).some
      let u : (𝟙_ X.Modules).restrict (V i).ι ≅ 𝟙_ (V i).toScheme.Modules := restrictUnitIso (V i).ι
      obtain ⟨r, hr, -⟩ := existsUnique_eq_inv_comp_globalSectionsSmul_comp_hom t (Iso.refl _) ((restrictFunctor (V i).ι).map φ ≫ u.hom)
      let res := π.resLE (V i) (π ⁻¹ᵁ V i) le_rfl; let r' : Γ((π ⁻¹ᵁ V i).toScheme, ⊤) := res.appTop r
      have : IsIso ((Scheme.Modules.pullback res).map ((restrictFunctor (V i).ι).map φ)) := by
        have hnat := ((restrictPullbackIso π (V i) (π ⁻¹ᵁ V i) le_rfl).hom.naturality φ).symm
        change _ ≫ (Scheme.Modules.pullback res).map ((restrictFunctor (V i).ι).map φ) = (restrictFunctor (π ⁻¹ᵁ V i).ι).map ((Scheme.Modules.pullback π).map φ) ≫ _ at hnat
        rw [show (Scheme.Modules.pullback res).map ((restrictFunctor (V i).ι).map φ) = (restrictPullbackIso π (V i) (π ⁻¹ᵁ V i) le_rfl).inv.app L.obj ≫
          (restrictFunctor (π ⁻¹ᵁ V i).ι).map ((Scheme.Modules.pullback π).map φ) ≫ (restrictPullbackIso π (V i) (π ⁻¹ᵁ V i) le_rfl).hom.app _ by
          rw [← hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]]; infer_instance
      have hsmul_iso : IsIso ((𝟙_ (π ⁻¹ᵁ V i).toScheme.Modules).globalSectionsSmul r') := by
        have h1 : (Scheme.Modules.pullback res).map ((𝟙_ (V i).toScheme.Modules).globalSectionsSmul r) =
            (pullbackObjUnitIso res).hom ≫ (𝟙_ (π ⁻¹ᵁ V i).toScheme.Modules).globalSectionsSmul r' ≫ (pullbackObjUnitIso res).inv := by
          rw [pullback_map_globalSectionsSmul]; exact (Iso.eq_comp_inv _).mpr (globalSectionsSmul_naturality (pullbackObjUnitIso res).hom r')
        have h2 : IsIso ((Scheme.Modules.pullback res).map ((𝟙_ (V i).toScheme.Modules).globalSectionsSmul r)) := by
          rw [show (𝟙_ (V i).toScheme.Modules).globalSectionsSmul r = t.hom ≫ (restrictFunctor (V i).ι).map φ ≫ u.hom by rw [hr]; simp,
            Functor.map_comp, Functor.map_comp]; infer_instance
        rw [h1] at h2
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((𝟙_ (π ⁻¹ᵁ V i).toScheme.Modules).globalSectionsSmul r')
          (pullbackObjUnitIso res).inv inferInstance (@IsIso.of_isIso_comp_left _ _ _ _ _ (pullbackObjUnitIso res).hom _ inferInstance h2)
      let eqv := globalSectionsActionRingEquiv (𝟙_ (π ⁻¹ᵁ V i).toScheme.Modules)
      have hr'_unit : IsUnit r' := by
        simpa using ((isUnit_iff_isIso (eqv r')).mpr (by rw [globalSectionsActionRingEquiv_apply]; exact hsmul_iso)).map eqv.symm
      let e := RingEquiv.ofBijective _ (show Function.Bijective res.appTop by
        rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, ← Scheme.Hom.app_eq_appLE]
        exact (ConcreteCategory.bijective_of_isIso (π ⁻¹ᵁ V i).topIso.inv).comp ((hπ_all (V i)).comp (ConcreteCategory.bijective_of_isIso (V i).topIso.hom)))
      have hr_unit : IsUnit r := by simpa using (show IsUnit (e r) from hr'_unit).map e.symm
      have : IsIso ((𝟙_ (V i).toScheme.Modules).globalSectionsSmul r) := hr_unit.unit_spec ▸ isIso_globalSectionsSmul_units _ hr_unit.unit
      have : IsIso ((restrictFunctor (V i).ι).map φ ≫ u.hom) := by rw [hr]; infer_instance
      exact IsIso.of_isIso_comp_right _ u.hom
    exact ⟨asIso φ⟩
  exact fun a b hab ↦ hinj (by simpa only [LineBundleClass.pullbackHom_apply] using hab)
/-- **Birational pullback injectivity on `Pic`.** Along a morphism `π : X' ⟶ X` over `Spec K`
that factors as a closed immersion into `X ×_K P` with `P` projective over `K`, is an isomorphism
over a nonempty open of `X`, and has integral source and integral locally Noetherian normal target,
pullback on `LineBundleClass` is injective. -/
theorem pullback_lineBundleClass_injective_of_birational_normal {K : Type} [Field K]
    {X X' : Scheme.{0}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K))] (π : X' ⟶ X)
    [π.IsOver (Spec (.of K))] [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X]
    (hnorm : ∀ V : X.affineOpens, IsIntegrallyClosed Γ(X, V))
    (hproj : ∃ (P : Scheme.{0}) (_ : P.Over (Spec (.of K))) (_ : P.IsProjectiveOver K)
      (j : X' ⟶ P) (hj : π ≫ (X ↘ Spec (.of K)) = j ≫ (P ↘ Spec (.of K))),
      IsClosedImmersion (Limits.pullback.lift π j hj))
    (hbirat : ∃ U : X.Opens, Nonempty U ∧ IsIso (π ∣_ U)) :
    Function.Injective (TauCeti.AlgebraicGeometry.LineBundleClass.pullback π) :=
  pullback_lineBundleClass_injective_of_bijective_app π (bijective_app_of_birational_normal π hnorm hproj hbirat)

end PicardInj
end BirationalPicard
end Lib.AlgebraicGeometry.AbelianVariety
