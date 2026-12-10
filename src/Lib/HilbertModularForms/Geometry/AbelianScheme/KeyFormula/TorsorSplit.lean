module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplitAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplitIdemp
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberIso
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorChar
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplitRank
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Identification of Torsor Eigenbundles with Translation Twists `𝒬_y`

Over a connected reduced locally Noetherian base `S'` with `2` invertible, `ζ ^ (2^(s-1)) = -1`,
and split `2^s`-torsion `G = torsionSections A' (2^s)`:
1. `exists_torsorEigenbundle_iso_of_pullback_mulBy_trivial`: every invertible sheaf `Q` on `A'`
   with `[2^s]^* Q ≅ 𝒪_{A'}` is isomorphic to `torsorEigenbundle ... χ` for a character `χ : G →* zpowers ζ`.
2. `torsorDecompIso_transTwist`: under the odd-polarization geometric-fiber injectivity condition,
   `[2^s]_* 𝒪_{A'} ≅ ⨁_{y ∈ G} 𝒬_y`, where `𝒬_y := t_y^* M₀ ⊗ M₀⁻¹ ⊗ (π'^* (y^* M₀))⁻¹`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite Polynomial
open CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory MonObj TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The translation-twist invertible sheaf
`𝒬_y := t_y^* M₀ ⊗ M₀⁻¹ ⊗ (π^* (y^* M₀))⁻¹` on `A`. -/
def transTwistSheaf {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (y : 𝟙_ (Over S) ⟶ A.toOver) : InvertibleSheaf A.toScheme :=
  ((InvertibleSheaf.pullback (translateOver A y).left).obj (normalizedSheaf A M)) ⊗
    InvertibleSheaf.dual (normalizedSheaf A M) ⊗
    InvertibleSheaf.dual ((InvertibleSheaf.pullback A.toOver.hom).obj
      ((InvertibleSheaf.pullback y.left).obj (normalizedSheaf A M)))

lemma mk_transTwistSheaf {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (y : 𝟙_ (Over S) ⟶ A.toOver) :
    LineBundleClass.mk (transTwistSheaf A M y) = transTwistClass A (LineBundleClass.mk M) y := by
  have hM₀ : LineBundleClass.mk (normalizedSheaf A M) = normalizedClass A (LineBundleClass.mk M) := by
    simp only [normalizedSheaf, normalizedClass, rigidificationLine, LineBundleClass.mk_tensorObj,
      ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk]
  simp only [transTwistSheaf, transTwistClass, LineBundleClass.mk_tensorObj,
    ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk, hM₀, mul_assoc]

private lemma unit_pullbackCongr {X Y : Scheme.{0}} {a b : X ⟶ Y} (h : a = b) (M : Y.Modules) :
    (pullbackPushforwardAdjunction b).unit.app M ≫
        (Scheme.Modules.pushforward b).map ((pullbackCongr h.symm).hom.app M) =
      (pullbackPushforwardAdjunction a).unit.app M ≫
        (pushforwardCongr h).hom.app ((Scheme.Modules.pullback a).obj M) := by
  subst h; apply Scheme.Modules.hom_ext; intro U; ext x
  simp [pullbackCongr, pushforwardCongr_hom_app_app]; rfl

private lemma homEquiv_torsorAut {S' : Scheme.{0}} (A' : AbelianScheme S')
    [IsCommMonObj A'.toOver] (m : ℕ) (Q : A'.toScheme.Modules)
    (e : (Scheme.Modules.pullback (mulByOver A' m).left).obj Q ≅ 𝟙_ A'.toScheme.Modules)
    (y : torsionSections A' m) :
    let f := (mulByOver A' m).left
    let ty := (translateOver A' y.1).left
    let ht : ty ≫ f = f := translate_comp_mulByOver A' y
    let α : 𝟙_ A'.toScheme.Modules ≅ 𝟙_ A'.toScheme.Modules :=
      e.symm ≪≫ (pullbackCongr ht.symm).app Q ≪≫ (pullbackComp ty f).symm.app Q ≪≫
        (Scheme.Modules.pullback ty).mapIso e ≪≫ pullbackObjUnitIso ty
    (pullbackPushforwardAdjunction f).homEquiv Q (𝟙_ A'.toScheme.Modules) (e.hom ≫ α.hom) =
      ((pullbackPushforwardAdjunction f).homEquiv Q (𝟙_ A'.toScheme.Modules) e.hom) ≫
        torsorAction A' m y := by
  intro f ty ht α
  have hcomp : e.hom ≫ α.hom =
      (pullbackCongr ht.symm).hom.app Q ≫ (pullbackComp ty f).inv.app Q ≫
        (Scheme.Modules.pullback ty).map e.hom ≫ (pullbackObjUnitIso ty).hom := by
    simp [α]
  rw [hcomp, Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
  simp only [Functor.map_comp, ← Category.assoc]
  rw [unit_pullbackCongr ht Q]
  have hnat_congr (X₁ X₂ : A'.toScheme.Modules) (φ : X₁ ⟶ X₂) :
      (pushforwardCongr ht).hom.app X₁ ≫ (Scheme.Modules.pushforward f).map φ =
        (Scheme.Modules.pushforward (ty ≫ f)).map φ ≫ (pushforwardCongr ht).hom.app X₂ :=
    ((pushforwardCongr ht).hom.naturality φ).symm
  rw [Category.assoc ((pullbackPushforwardAdjunction (ty ≫ f)).unit.app Q),
    hnat_congr, ← Category.assoc ((pullbackPushforwardAdjunction (ty ≫ f)).unit.app Q),
    unit_comp_pushforward_map_pullbackComp_inv_app ty f Q]
  simp only [Category.assoc]
  have hnat1 : ∀ (Z : A'.toScheme.Modules) (ψ : (Scheme.Modules.pullback ty).obj (𝟙_ A'.toScheme.Modules) ⟶ Z),
      (pushforwardCongr ht).hom.app ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback ty).obj Q) ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback ty).map e.hom) ≫
        (Scheme.Modules.pushforward f).map ψ =
      (Scheme.Modules.pushforward (ty ≫ f)).map ((Scheme.Modules.pullback ty).map e.hom) ≫
        (pushforwardCongr ht).hom.app ((Scheme.Modules.pullback ty).obj (𝟙_ A'.toScheme.Modules)) ≫
        (Scheme.Modules.pushforward f).map ψ := fun Z ψ ↦ by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (Scheme.Modules.pushforward f).map ψ)
      ((pushforwardCongr ht).hom.naturality ((Scheme.Modules.pullback ty).map e.hom)).symm
  rw [hnat1 _ (pullbackObjUnitIso ty).hom, ← Category.assoc ((pushforwardComp ty f).hom.app _),
    ← (pushforwardComp ty f).hom.naturality ((Scheme.Modules.pullback ty).map e.hom),
    hnat_congr, Category.assoc, ← Category.assoc ((pushforwardComp ty f).hom.app _),
    ← (pushforwardComp ty f).hom.naturality (pullbackObjUnitIso ty).hom]
  simp only [Category.assoc]
  congr 1
  dsimp only [Functor.comp_map]
  rw [← (Scheme.Modules.pushforward f).map_comp_assoc, ← (Scheme.Modules.pushforward f).map_comp_assoc]
  let u_ty : 𝟙_ A'.toScheme.Modules ⟶ (Scheme.Modules.pushforward ty).obj (𝟙_ A'.toScheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit ty.toRingCatSheafHom
  have hu : ((pullbackPushforwardAdjunction ty).unit.app ((Scheme.Modules.pullback f).obj Q) ≫
      (Scheme.Modules.pushforward ty).map ((Scheme.Modules.pullback ty).map e.hom)) ≫
      (Scheme.Modules.pushforward ty).map (pullbackObjUnitIso ty).hom = e.hom ≫ u_ty := by
    have hnat : (pullbackPushforwardAdjunction ty).unit.app ((Scheme.Modules.pullback f).obj Q) ≫
        (Scheme.Modules.pushforward ty).map ((Scheme.Modules.pullback ty).map e.hom) =
        e.hom ≫ (pullbackPushforwardAdjunction ty).unit.app (𝟙_ A'.toScheme.Modules) :=
      ((pullbackPushforwardAdjunction ty).unit.naturality e.hom).symm
    rw [hnat, Category.assoc]; congr 1
    rw [← Adjunction.homEquiv_apply]; exact pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom ty
  rw [hu, (Scheme.Modules.pushforward f).map_comp_assoc]; rfl

private lemma isUnit_adjunct_trivializationGenerator {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (Q : InvertibleSheaf Y) (e : (Scheme.Modules.pullback f).obj Q.obj ≅ 𝟙_ X.Modules)
    {V U : Y.Opens} (hU : IsAffineOpen U) (hUV : U ≤ V)
    (tV : SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ Q.obj.over V) :
    let ηe := (pullbackPushforwardAdjunction f).homEquiv Q.obj (𝟙_ X.Modules) e.hom
    let q₀ : Γ(Q.obj, U) := Q.obj.presheaf.map (homOfLE hUV).op (trivializationGenerator Q.obj tV)
    IsUnit (show Γ(X, f ⁻¹ᵁ U) from ηe.app U q₀) := by
  intro ηe q₀
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have hspanQ : Submodule.span Γ(Y, U) {q₀} = ⊤ :=
    eq_top_iff.mpr fun s _ ↦ Submodule.mem_span_singleton.mpr
      ⟨trivializationCoordinate Q.obj tV (homOfLE hUV) s,
        (eq_trivializationCoordinate_smul_map_trivializationGenerator Q.obj tV (homOfLE hUV) s).symm⟩
  have hspanP := f.span_singleton_pullbackSections_eq_top Q.obj hU hV hspanQ
  have hη_eq : (show Γ(X, f ⁻¹ᵁ U) from ηe.app U q₀) =
      e.hom.app (f ⁻¹ᵁ U) (f.pullbackSections Q.obj U q₀) := by
    change (((pullbackPushforwardAdjunction f).unit.app Q.obj ≫
      (Scheme.Modules.pushforward f).map e.hom).app U) q₀ = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
      Scheme.Hom.pullbackSections_apply]; rfl
  let x : Γ((Scheme.Modules.pullback f).obj Q.obj, f ⁻¹ᵁ U) := e.inv.app (f ⁻¹ᵁ U) (1 : Γ(X, f ⁻¹ᵁ U))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hspanP.ge (Submodule.mem_top (x := x)))
  refine isUnit_iff_exists_inv'.mpr ⟨b, ?_⟩
  rw [hη_eq]
  change b • e.hom.app (f ⁻¹ᵁ U) (f.pullbackSections Q.obj U q₀) = (1 : Γ(X, f ⁻¹ᵁ U))
  rw [← e.hom.app_smul, hb]
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ : (𝟙_ X.Modules) ⟶ (𝟙_ X.Modules) ↦ φ.app (f ⁻¹ᵁ U)) e.inv_hom_id) (1 : Γ(X, f ⁻¹ᵁ U))

private lemma stalk_baseChange_nonzero_of_unit {X Y : Scheme.{0}} (f : X ⟶ Y) (z : X)
    {U : Y.Opens} (ha : f z ∈ U)
    (s₀ : Γ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules), U))
    (hu : IsUnit (show Γ(X, f ⁻¹ᵁ U) from s₀)) :
    let ℰ := (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)
    let R_a := Y.presheaf.stalk (f z)
    let κ := IsLocalRing.ResidueField R_a
    (1 : κ) ⊗ₜ[R_a] (ℰ.presheaf.germ U (f z) ha s₀) ≠ 0 := by
  intro ℰ R_a κ
  let R_z := X.presheaf.stalk z
  let κ_z := IsLocalRing.ResidueField R_z
  let φ_κ : κ →+* κ_z := IsLocalRing.ResidueField.map (f.stalkMap z).hom
  let _ : Algebra R_a κ_z := (φ_κ.comp (IsLocalRing.residue R_a)).toAlgebra
  let _ : Algebra κ κ_z := φ_κ.toAlgebra
  have _ : IsScalarTower R_a κ κ_z := IsScalarTower.of_algebraMap_eq' rfl
  let Fgt : CommRingCat ⥤ AddCommGrpCat := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  let F_add : TopCat.Presheaf AddCommGrpCat X := X.presheaf ⋙ Fgt
  let eP : ℰ.presheaf ≅ f.base _* F_add :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl)
  let τ_stalk : ℰ.presheaf.stalk (f z) ⟶ AddCommGrpCat.of R_z :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (f z)).map eP.hom ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat f.base F_add z ≫
      (preservesColimitIso Fgt ((TopologicalSpace.OpenNhds.inclusion z).op ⋙ X.presheaf)).inv
  have hτ_stalk_germ (V : Y.Opens) (hV : f z ∈ V) (s : Γ(ℰ, V)) :
      τ_stalk (ℰ.presheaf.germ V (f z) hV s) = X.presheaf.germ (f ⁻¹ᵁ V) z hV (show Γ(X, f ⁻¹ᵁ V) from s) := by
    change (preservesColimitIso Fgt
        ((TopologicalSpace.OpenNhds.inclusion z).op ⋙ X.presheaf)).inv
      ((F_add.stalkPushforward AddCommGrpCat f.base z)
        (((TopCat.Presheaf.stalkFunctor AddCommGrpCat (f z)).map eP.hom)
          (ℰ.presheaf.germ V (f z) hV s))) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change (preservesColimitIso Fgt
        ((TopologicalSpace.OpenNhds.inclusion z).op ⋙ X.presheaf)).inv
      ((F_add.stalkPushforward AddCommGrpCat f.base z) ((f.base _* F_add).germ V (f z) hV
        (show Γ(X, f ⁻¹ᵁ V) from s))) = _
    rw [TopCat.Presheaf.stalkPushforward_germ_apply]
    have hι := ι_preservesColimitIso_inv Fgt
      ((TopologicalSpace.OpenNhds.inclusion z).op ⋙ X.presheaf) (op ⟨f ⁻¹ᵁ V, hV⟩)
    exact ConcreteCategory.congr_hom hι (show Γ(X, f ⁻¹ᵁ V) from s)
  let τ_grp : ℰ.presheaf.stalk (f z) →+ κ_z :=
    (IsLocalRing.residue R_z).toAddMonoidHom.comp τ_stalk.hom
  have hτ_germ (V : Y.Opens) (hV : f z ∈ V) (s : Γ(ℰ, V)) :
      τ_grp (ℰ.presheaf.germ V (f z) hV s) =
        IsLocalRing.residue R_z (X.presheaf.germ (f ⁻¹ᵁ V) z hV (show Γ(X, f ⁻¹ᵁ V) from s)) :=
    congrArg (IsLocalRing.residue R_z) (hτ_stalk_germ V hV s)
  let τ : ℰ.presheaf.stalk (f z) →ₗ[R_a] κ_z :=
    { toFun := τ_grp
      map_add' := map_add τ_grp
      map_smul' := fun r x ↦ by
        obtain ⟨V₁, h₁, r₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
        obtain ⟨V₂, h₂, s₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq ℰ.presheaf x
        let W := V₁ ⊓ V₂
        have hW : f z ∈ W := ⟨h₁, h₂⟩
        let r₁' := Y.presheaf.map (homOfLE (inf_le_left : W ≤ V₁)).op r₁
        let s₂' := ℰ.presheaf.map (homOfLE (inf_le_right : W ≤ V₂)).op s₂
        have hr : Y.presheaf.germ V₁ (f z) h₁ r₁ = Y.presheaf.germ W (f z) hW r₁' :=
          (TopCat.Presheaf.germ_res_apply Y.presheaf _ (f z) hW r₁).symm
        have hs : ℰ.presheaf.germ V₂ (f z) h₂ s₂ = ℰ.presheaf.germ W (f z) hW s₂' :=
          (TopCat.Presheaf.germ_res_apply ℰ.presheaf _ (f z) hW s₂).symm
        rw [hr, hs, ← ℰ.germ_smul (f z) W hW r₁' s₂', hτ_germ W hW, hτ_germ W hW]
        change IsLocalRing.residue R_z (X.presheaf.germ (f ⁻¹ᵁ W) z hW
          (f.app W r₁' * (show Γ(X, f ⁻¹ᵁ W) from s₂'))) =
          φ_κ (IsLocalRing.residue R_a (Y.presheaf.germ W (f z) hW r₁')) *
            IsLocalRing.residue R_z (X.presheaf.germ (f ⁻¹ᵁ W) z hW (show Γ(X, f ⁻¹ᵁ W) from s₂'))
        rw [map_mul, map_mul]
        congr 1
        rw [← f.germ_stalkMap_apply W z hW r₁']
        exact (IsLocalRing.ResidueField.map_residue (f.stalkMap z).hom _).symm }
  intro h0
  have h1 := congrArg (LinearMap.liftBaseChange κ τ) h0
  rw [map_zero, LinearMap.liftBaseChange_tmul, one_smul] at h1
  change τ_grp (ℰ.presheaf.germ U (f z) ha s₀) = 0 at h1
  rw [hτ_germ U ha s₀] at h1
  have hu_κz : IsUnit (IsLocalRing.residue R_z (X.presheaf.germ (f ⁻¹ᵁ U) z ha (show Γ(X, f ⁻¹ᵁ U) from s₀))) :=
    (hu.map (X.presheaf.germ (f ⁻¹ᵁ U) z ha).hom).map (IsLocalRing.residue R_z)
  exact hu_κz.ne_zero h1

private lemma baseChange_stalkₗ_eq_zero_of_comp {X : Scheme.{0}} {M₁ M₂ M₃ : X.Modules}
    (u : M₁ ⟶ M₂) (v : M₂ ⟶ M₃) {w : M₁ ⟶ M₃} (h : u ≫ v = w) (x : X)
    (t : IsLocalRing.ResidueField (X.presheaf.stalk x) ⊗[X.presheaf.stalk x] M₁.presheaf.stalk x)
    (h0 : LinearMap.baseChange (IsLocalRing.ResidueField (X.presheaf.stalk x)) (u.stalkₗ x) t = 0) :
    LinearMap.baseChange (IsLocalRing.ResidueField (X.presheaf.stalk x)) (w.stalkₗ x) t = 0 := by
  rw [← h, Scheme.Modules.Hom.stalkₗ_comp, LinearMap.baseChange_comp, LinearMap.comp_apply, h0, map_zero]

/-- **Every `[ℓ^s]^*`-trivial line bundle `Q` on `A'` is a torsor eigenbundle `ℒ_χ`.** -/
theorem exists_torsorEigenbundle_iso_of_pullback_mulBy_trivial {S' : Scheme.{0}}
    [ConnectedSpace S'] [IsLocallyNoetherian S'] [IsReduced S']
    (A' : AbelianScheme S') [IsCommMonObj A'.toOver] {g ℓ s : ℕ}
    [SmoothOfRelativeDimension g A'.toOver.hom]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    (M : InvertibleSheaf A'.toScheme) (hproj : RelProjEmbedding A' M)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    {Ω : Type} [Field Ω] (x' : Spec (.of Ω) ⟶ S')
    (hinj : Function.Injective (fun y : torsionSections A' (ℓ ^ s) ↦ x' ≫ y.1.left))
    (Q : InvertibleSheaf A'.toScheme)
    (htriv : Nonempty ((Scheme.Modules.pullback (mulByOver A' (ℓ ^ s)).left).obj Q.obj ≅
      𝟙_ A'.toScheme.Modules)) :
    letI : Nontrivial Γ(S', ⊤) := nontrivial_globalSections_of_nonempty S'
    ∃ χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ,
      Nonempty (Q.obj ≅ (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ).obj) := by
  have : Nontrivial Γ(S', ⊤) := nontrivial_globalSections_of_nonempty S'
  let G := torsionSections A' (ℓ ^ s)
  let _ : CommGroup G := { G.toGroup with mul_comm := fun a b ↦ Subtype.ext (mul_comm a.1 b.1) }
  let f := (mulByOver A' (ℓ ^ s)).left
  have hℓs : IsUnit ((ℓ ^ s : ℕ) : Γ(S', ⊤)) := by push_cast; exact hℓu.pow s
  have : IsFinite f := isFinite_mulByOver A' hℓs
  have hsurj_f : Surjective f := surjective_mulByOver A' hℓs
  obtain ⟨e⟩ := htriv
  let ℰ : A'.toScheme.Modules := (Scheme.Modules.pushforward f).obj (𝟙_ A'.toScheme.Modules)
  let ηe : Q.obj ⟶ ℰ := (pullbackPushforwardAdjunction f).homEquiv Q.obj (𝟙_ A'.toScheme.Modules) e.hom
  have hf_top : f.appTop = 𝟙 Γ(A'.toScheme, ⊤) :=
    abelian_endo_appTop_eq_id A' M hproj f (Over.w (mulByOver A' (ℓ ^ s)))
  have hη_smul (r : Γ(A'.toScheme, ⊤)) :
      (pullbackPushforwardAdjunction f).homEquiv Q.obj (𝟙_ A'.toScheme.Modules)
        (e.hom ≫ (𝟙_ A'.toScheme.Modules).globalSectionsSmul r) =
      ηe ≫ ℰ.globalSectionsSmul r := by
    rw [Adjunction.homEquiv_apply, (Scheme.Modules.pushforward f).map_comp, ← Category.assoc]
    congr 1
    have h1 := pushforward_map_globalSectionsSmul f (𝟙_ A'.toScheme.Modules) r
    rw [hf_top] at h1
    exact h1
  have hη_smul_inj : Function.Injective (fun r : Γ(A'.toScheme, ⊤) ↦ ηe ≫ ℰ.globalSectionsSmul r) := by
    intro r₁ r₂ h
    have h1 := ((pullbackPushforwardAdjunction f).homEquiv Q.obj (𝟙_ A'.toScheme.Modules)).injective
      ((hη_smul r₁).trans (h.trans (hη_smul r₂).symm))
    exact globalSectionsSmul_injective (𝟙_ A'.toScheme.Modules) ((cancel_epi e.hom).mp h1)
  have hact_unit (y : G) :
      ∃ c : Γ(S', ⊤)ˣ, ηe ≫ torsorAction A' (ℓ ^ s) y =
        ηe ≫ ℰ.globalSectionsSmul (A'.toOver.hom.appTop (c : Γ(S', ⊤))) := by
    let ty := (translateOver A' y.1).left
    let ht : ty ≫ f = f := translate_comp_mulByOver A' y
    let α : 𝟙_ A'.toScheme.Modules ≅ 𝟙_ A'.toScheme.Modules :=
      e.symm ≪≫ (pullbackCongr ht.symm).app Q.obj ≪≫ (pullbackComp ty f).symm.app Q.obj ≪≫
        (Scheme.Modules.pullback ty).mapIso e ≪≫ pullbackObjUnitIso ty
    let u : Γ(A'.toScheme, ⊤)ˣ :=
      (unitsGlobalSectionsMulEquivAut (𝟙_ A'.toScheme.Modules)).symm (Aut.of α)
    let c : Γ(S', ⊤)ˣ := Units.map A'.zeroSection.appTop.hom.toMonoidHom u
    refine ⟨c, ?_⟩
    have hc : A'.toOver.hom.appTop (c : Γ(S', ⊤)) = (u : Γ(A'.toScheme, ⊤)) :=
      ConcreteCategory.congr_hom (abelian_appTop_zeroSection_inv A' M hproj) (u : Γ(A'.toScheme, ⊤))
    have hα : α.hom = (𝟙_ A'.toScheme.Modules).globalSectionsSmul (u : Γ(A'.toScheme, ⊤)) :=
      (globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm (𝟙_ A'.toScheme.Modules) (Aut.of α)).symm
    rw [hc, ← hη_smul, ← hα, homEquiv_torsorAut A' (ℓ ^ s) Q.obj e y]
  choose c hc using hact_unit
  have hpi_inj : Function.Injective A'.toOver.hom.appTop.hom := by
    intro a b hab
    have h0 : A'.toOver.hom.appTop ≫ A'.zeroSection.appTop = 𝟙 Γ(S', ⊤) := by
      rw [← Scheme.Hom.comp_appTop, A'.zeroSection_comp_toOver_hom, Scheme.Hom.id_appTop]
    exact (ConcreteCategory.congr_hom h0 a).symm.trans
      ((congrArg A'.zeroSection.appTop.hom hab).trans (ConcreteCategory.congr_hom h0 b))
  let cHom : G →* Γ(S', ⊤)ˣ :=
    { toFun := c
      map_one' := Units.ext <| hpi_inj <| hη_smul_inj <| by
        dsimp only
        rw [← hc 1, torsorAction_one, Category.comp_id, Units.val_one, map_one,
          globalSectionsSmul_one, Category.comp_id]
      map_mul' := fun y₁ y₂ ↦ Units.ext <| hpi_inj <| hη_smul_inj <| by
        dsimp only
        rw [← hc (y₁ * y₂), torsorAction_mul, ← Category.assoc, hc y₁, Category.assoc,
          globalSectionsSmul_naturality, ← Category.assoc, hc y₂, Category.assoc,
          ← globalSectionsSmul_mul, ← map_mul A'.toOver.hom.appTop.hom, ← Units.val_mul] }
  have hmem (y : G) : cHom y ∈ Subgroup.zpowers ζ := by
    have hpow : ((cHom y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) ^ (ℓ ^ s) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow cHom,
        show y ^ (ℓ ^ s) = 1 from Subtype.ext y.2, map_one, Units.val_one]
    obtain ⟨k, -, hk⟩ := eq_pow_of_pow_eq_one_of_connected hℓ hℓu hs hζ hpow
    exact ⟨(k : ℤ), Units.ext (by dsimp only; rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact hk.symm)⟩
  let χ : G →* Subgroup.zpowers ζ := cHom.codRestrict (Subgroup.zpowers ζ) hmem
  have hη_idem : ηe ≫ torsorIdempotent A' ℓ s hℓu hGcard χ = ηe := by
    unfold torsorIdempotent
    have hGu : IsUnit ((Fintype.card G : ℕ) : Γ(S', ⊤)) := by
      rw [hGcard]; push_cast; exact (hℓu.pow s).pow (2 * g)
    rw [← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc, Preadditive.comp_sum]
    have hterm (y : G) :
        ηe ≫ ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
          torsorAction A' (ℓ ^ s) y = ηe := by
      rw [← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc, hc y,
        ← Category.assoc, globalSectionsSmul_naturality, Category.assoc, ← globalSectionsSmul_mul,
        ← map_mul A'.toOver.hom.appTop.hom]
      have h1 : ((c y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) = 1 := by
        change ((cHom y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((cHom y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) = 1
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [h1, map_one, globalSectionsSmul_one, Category.comp_id]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_univ]
    have hnsmul (c0 : Γ(S', ⊤)) (n : ℕ) : Q.obj.globalSectionsSmul (A'.toOver.hom.appTop c0) ≫ (n • ηe) =
        Q.obj.globalSectionsSmul (A'.toOver.hom.appTop (c0 * (n : Γ(S', ⊤)))) ≫ ηe := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, Preadditive.comp_add, ih, ← Preadditive.add_comp, ← globalSectionsSmul_add,
          ← map_add A'.toOver.hom.appTop.hom]
        congr 3; push_cast; ring
    rw [hnsmul]
    have h1 : ((hGu.unit⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((Fintype.card G : ℕ) : Γ(S', ⊤)) = 1 :=
      (congrArg ((hGu.unit⁻¹ : Γ(S', ⊤)ˣ).val * ·) hGu.unit_spec.symm).trans hGu.unit.inv_val
    rw [h1, map_one, globalSectionsSmul_one, Category.id_comp]
  let Qflf := (InvertibleSheaf.toFiniteLocallyFree A'.toScheme).obj Q
  let L := torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ
  let ιL : L.obj ⟶ ℰ := image.ι (torsorIdempotent A' ℓ s hℓu hGcard χ)
  let φ : Qflf ⟶ L := ⟨ηe ≫ factorThruImage (torsorIdempotent A' ℓ s hℓu hGcard χ)⟩
  have hφ_ι : (φ.hom : Q.obj ⟶ L.obj) ≫ ιL = ηe := by
    change (ηe ≫ factorThruImage (torsorIdempotent A' ℓ s hℓu hGcard χ)) ≫
      image.ι (torsorIdempotent A' ℓ s hℓu hGcard χ) = ηe
    rw [Category.assoc, image.fac]; exact hη_idem
  have hrk : ∀ a : A'.toScheme, Qflf.rank a = L.rank a := fun a ↦ by
    rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply,
      rank_torsorEigenbundle A' hℓ hℓu hs hζ hGcard x' hinj χ a]
  have hφ_iso : IsIso φ := isIso_of_fiber_injective φ hrk fun a ↦ by
    obtain ⟨z, rfl⟩ := hsurj_f.1 a
    let R_a := A'.toScheme.presheaf.stalk (f z)
    let κ := IsLocalRing.ResidueField R_a
    obtain ⟨V, tV, haV⟩ := exists_mem_trivialization Q.obj (f z)
    obtain ⟨U, hU, haU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := f z) (U := V) haV
    let q₀ : Γ(Q.obj, U) := Q.obj.presheaf.map (homOfLE hUV).op (trivializationGenerator Q.obj tV)
    have hu : IsUnit (show Γ(A'.toScheme, f ⁻¹ᵁ U) from ηe.app U q₀) :=
      isUnit_adjunct_trivializationGenerator f Q e hU hUV tV
    have hne_ℰ : (1 : κ) ⊗ₜ[R_a] (ℰ.presheaf.germ U (f z) haU (ηe.app U q₀)) ≠ 0 :=
      stalk_baseChange_nonzero_of_unit f z haU (ηe.app U q₀) hu
    have hne_φ : LinearMap.baseChange κ (φ.hom.stalkₗ (f z))
        ((1 : κ) ⊗ₜ[R_a] (Q.obj.presheaf.germ U (f z) haU q₀)) ≠ 0 := fun h0 ↦ by
      have h1 := baseChange_stalkₗ_eq_zero_of_comp (φ.hom : Q.obj ⟶ L.obj) ιL hφ_ι (f z)
        ((1 : κ) ⊗ₜ[R_a] (Q.obj.presheaf.germ U (f z) haU q₀)) h0
      rw [LinearMap.baseChange_tmul, ηe.stalkₗ_germ] at h1; exact hne_ℰ h1
    have : Module.Free R_a (Q.obj.presheaf.stalk (f z)) := Qflf.free_stalk (f z)
    have : Module.Finite R_a (Q.obj.presheaf.stalk (f z)) := Qflf.finite_stalk (f z)
    have hdim1 : Module.finrank κ (κ ⊗[R_a] Q.obj.presheaf.stalk (f z)) = 1 := by
      let bQ : Module.Basis (Fin 1) R_a (Q.obj.presheaf.stalk (f z)) :=
        Module.finBasisOfFinrankEq R_a _
          ((Qflf.finrank_stalk (f z)).trans (InvertibleSheaf.rank_toFiniteLocallyFree_apply Q (f z)))
      exact (Module.finrank_eq_card_basis (bQ.baseChange κ)).trans (Fintype.card_fin 1)
    let v0 : κ ⊗[R_a] Q.obj.presheaf.stalk (f z) := (1 : κ) ⊗ₜ[R_a] (Q.obj.presheaf.germ U (f z) haU q₀)
    have hv0_ne : v0 ≠ 0 := fun h ↦ hne_φ (by
      change LinearMap.baseChange κ (φ.hom.stalkₗ (f z)) v0 = 0; rw [h, map_zero])
    have hspan : Submodule.span κ {v0} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv0_ne).trans hdim1.symm)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.ge (Submodule.mem_top (x := w)))
    rw [LinearMap.mem_ker, _root_.map_smul, smul_eq_zero] at hw
    exact hw.elim (fun hc ↦ hc ▸ zero_smul κ v0) (fun h0 ↦ absurd h0 hne_φ)
  exact ⟨χ, ⟨(Scheme.Modules.isFiniteLocallyFree A'.toScheme).ι.mapIso (@asIso _ _ _ _ φ hφ_iso)⟩⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
