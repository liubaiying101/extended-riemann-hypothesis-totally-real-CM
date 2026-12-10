module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.LieExponential
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma

/-!
# Uniformisation of Complex Carayol Fibres

For a complex object `x : Spec ℂ ⟶ S` of a `CarayolThetaFamily X`, the fibre `x.groupScheme` is a
`4g`-dimensional complex abelian variety embedded by `x.lineBundle`. Provides:
* `CarayolThetaObject.isProjEmbedding`, `CarayolThetaObject.smoothOfRelativeDimension`;
* `CarayolThetaObject.quatAct`: the pulled-back `𝒪_B`-action on `x.groupScheme`;
* `carayol_nonempty_uniformisation`: `x.groupScheme(ℂ) ≅ ℂ^{4g} / L` (`New.Uniformisation`);
* `carayol_exists_quatLift`, `carayol_exists_smulLift`: `ℂ`-linear lifts of the `𝒪_B`- and
  `𝓞 E`-actions through any uniformisation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Limits MonoidalCategory

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}

namespace CarayolThetaObject

variable (x : CarayolThetaObject X T)

omit [NumberField.IsTotallyReal F] in
/-- The pulled-back theta line bundle embeds the fibre `x.groupScheme` projectively over `T`. -/
lemma isProjEmbedding : x.lineBundle.IsProjEmbedding x.groupScheme.hom :=
  X.embeds.of_isPullback x.isGroupBaseChange.isPullback

omit [NumberField.IsTotallyReal F] in
/-- The fibre `x.groupScheme` is smooth of relative dimension `4g` over `T`. -/
instance smoothOfRelativeDimension :
    SmoothOfRelativeDimension (carayolAbelianDim F) x.groupScheme.hom := by
  simp only [groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]
  infer_instance

omit [NumberField.IsTotallyReal F] in
/-- Existence of the pulled-back `𝒪_B`-action (`New.IsGroupBaseChange.exists_hom_baseChange`). -/
lemma exists_quatAct (q : 𝒪.carrier) :
    ∃ ψ : x.groupScheme ⟶ x.groupScheme,
      (∀ {U : Over T} (u : U ⟶ x.groupScheme), x.isGroupBaseChange.pointEquiv (u ≫ ψ) =
        (𝟙 (Over.map x) : Over.map x ⟶ Over.map x).app U ≫
          x.isGroupBaseChange.pointEquiv u ≫ X.quatAct q) ∧
      New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ ∧
      ∀ z : 𝟙_ (Over S) ⟶ X.total,
        x.isGroupBaseChange.pullSection z ≫ ψ = x.isGroupBaseChange.pullSection (z ≫ X.quatAct q) := by
  have := X.quatAct_linear q
  exact x.isGroupBaseChange.exists_hom_baseChange x.isGroupBaseChange (𝟙 _) (X.quatAct q)

/-- The pulled-back `𝒪_B`-action on the fibre `x.groupScheme`. -/
def quatAct (q : 𝒪.carrier) : x.groupScheme ⟶ x.groupScheme := (x.exists_quatAct q).choose

omit [NumberField.IsTotallyReal F] in
/-- `x.quatAct q` lies over `X.quatAct q`. -/
lemma pointEquiv_quatAct (q : 𝒪.carrier) {U : Over T} (u : U ⟶ x.groupScheme) :
    x.isGroupBaseChange.pointEquiv (u ≫ x.quatAct q) =
      x.isGroupBaseChange.pointEquiv u ≫ X.quatAct q := by
  unfold quatAct
  simpa using (x.exists_quatAct q).choose_spec.1 u

omit [NumberField.IsTotallyReal F] in
/-- The pulled-back `𝒪_B`-action is `𝓞 E`-linear. -/
instance quatAct_isLinear (q : 𝒪.carrier) :
    New.IsLinear (R := 𝓞 (cmCompositum F d)) (x.quatAct q) :=
  (x.exists_quatAct q).choose_spec.2.1

omit [NumberField.IsTotallyReal F] in
/-- The pulled-back `𝒪_B`-action is compatible with pulled-back sections. -/
lemma pullSection_quatAct (q : 𝒪.carrier) (z : 𝟙_ (Over S) ⟶ X.total) :
    x.isGroupBaseChange.pullSection z ≫ x.quatAct q =
      x.isGroupBaseChange.pullSection (z ≫ X.quatAct q) :=
  (x.exists_quatAct q).choose_spec.2.2 z

omit [NumberField.IsTotallyReal F] in
/-- The class of the pulled-back theta line bundle obeys `CarayolClassLaws`. -/
lemma classLaws : CarayolClassLaws (F := F) (d := d) x.lineBundle.picClass :=
  ⟨fun U u v ↦ by simpa [CarayolThetaObject.lineBundle, x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.1 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v),
   fun U u v ↦ by simpa [New.Pic.pairing, CarayolThetaObject.lineBundle,
      x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.2 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)⟩

end CarayolThetaObject

omit [NumberField.IsTotallyReal F] in
/-- **Uniformisation of complex Carayol fibres**: `x.groupScheme(ℂ) ≅ ℂ^{4g} / L`. -/
theorem carayol_nonempty_uniformisation (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))) :
    Nonempty (New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ)) :=
  x.isProjEmbedding.nonempty_uniformisation inferInstance

omit [NumberField.IsTotallyReal F] in
/-- The `𝒪_B`-action lifts `ℂ`-linearly through any uniformisation of a complex fibre. -/
theorem carayol_exists_quatLift (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {V : Type} [New.FinComplexSpace V] (u : New.Uniformisation x.groupScheme V)
    (q : 𝒪.carrier) :
    ∃ Fq : V →L[ℂ] V, ∀ z : V, u.expMap (Fq z) = u.expMap z ≫ x.quatAct q := by
  simpa using
    u.universal ((IsAddMonHom.addMonoidHom (x.quatAct q) _).comp u.expMap)
      (by simpa only [New.atGeneric_eq] using! (u.immersive 0).1.comp_hom (x.quatAct q).left)

omit [NumberField.IsTotallyReal F] in
/-- The `𝓞 E`-action lifts `ℂ`-linearly through any uniformisation of a complex fibre. -/
theorem carayol_exists_smulLift (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {V : Type} [New.FinComplexSpace V] (u : New.Uniformisation x.groupScheme V)
    (c : 𝓞 (cmCompositum F d)) :
    ∃ Gc : V →L[ℂ] V, ∀ z : V, u.expMap (Gc z) = c • u.expMap z := by
  simpa using
    u.universal ((IsAddMonHom.addMonoidHom (c • 𝟙 x.groupScheme) _).comp u.expMap)
      (by simpa only [New.atGeneric_eq] using! (u.immersive 0).1.comp_hom _)

omit [NumberField.IsTotallyReal F] in
/-- A lift of `x.quatAct q` preserves the period lattice. -/
theorem carayol_quatLift_mem_lattice (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {V : Type} [New.FinComplexSpace V] (u : New.Uniformisation x.groupScheme V) (q : 𝒪.carrier)
    {Fq : V →L[ℂ] V} (hFq : ∀ z : V, u.expMap (Fq z) = u.expMap z ≫ x.quatAct q) {z : V}
    (hz : z ∈ u.lattice) : Fq z ∈ u.lattice := by
  rw [u.eq_zero_iff] at hz ⊢
  rw [hFq, hz]
  exact (IsAddMonHom.addMonoidHom (x.quatAct q) _).map_zero

omit [NumberField.IsTotallyReal F] in
/-- **Appell–Humbert theta coordinates** at a complex Carayol point: the pulled-back theta bundle
has theta coordinates of some type `(B, χ)` with positive Riemann form on `u.lattice`. -/
theorem carayol_exists_thetaCoords (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {V : Type} [New.FinComplexSpace V] (u : New.Uniformisation x.groupScheme V) :
    ∃ (B : New.ThetaTori.LatticeForm u.lattice) (χ : V → ℂ) (θ : V → H → ℂ),
      New.HasThetaCoords u.lattice (New.atGeneric u.expMap) x.lineBundle B χ θ ∧
        New.IsPosRiemann B :=
  u.appell_humbert x.isProjEmbedding x.classLaws.1

end Lib.HilbertGalois.Carayol
