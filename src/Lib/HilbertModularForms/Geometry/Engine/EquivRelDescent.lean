module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientGlue
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Lib.HilbertModularForms.Geometry.Engine.EquivRelOrbitCover
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Descent.Gluing
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.CategoryTheory.Comma.Over

/-!
# Descent of Invertible Sheaves, Quasi-Projective Schemes, and Abelian Schemes along `X ⟶ X / R`

Combines `EquivRelOrbitCover` with TauCeti's fpqc descent stack (`Descent/FiniteLocallyFreeSheaf`,
`Descent/Gluing`, `Descent/Proper`, `Smooth/PureRelativeDimension`) to prove along any finite
locally free quotient `π = relQuotientπ hcov : X ⟶ Q`:
1. `relQuotientπ_mem_fpqcTopology`: `π` generates an fpqc covering sieve on `Q`;
2. `exists_descended_invertibleSheaf_of_relQuotient`: effective descent of invertible sheaves;
3. `exists_effective_descent_of_forall_affineOpens_isAffineHom_isProjectiveOver`: effective descent
   of any `TauCeti.DescentDatum π A_X` whose preimage over each affine open `U ⊆ Q` is affine over
   a projective `Γ(Q, U)`-scheme;
4. `exists_abelianScheme_of_effective_descent`: group-preserving effective descent data on an
   `AbelianScheme X` of relative dimension `g` descend to an `AbelianScheme Q` of relative
   dimension `g`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

variable {R X : Scheme.{u}} {p₁ p₂ : R ⟶ X} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁]
  [Flat p₁] [LocallyOfFinitePresentation p₁]

/-- The quotient projection `relQuotientπ hcov` generates an fpqc covering sieve on `X / R`. -/
theorem relQuotientπ_mem_fpqcTopology (hcov : HasRelStableAffineCover p₁ p₂) :
    Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ X) (fun _ ↦ relQuotientπ hcov) ∈
      Scheme.fpqcTopology (relQuotient p₁ p₂) := by
  have := isFinite_relQuotientπ hcov; have := flat_relQuotientπ hcov; have := surjective_relQuotientπ hcov
  have hs : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ X) (fun _ ↦ relQuotientπ hcov) =
      Sieve.generate (Presieve.singleton (relQuotientπ hcov)) := le_antisymm
    (by rw [Sieve.ofArrows, Sieve.generate_le_iff]; rintro _ _ ⟨_⟩; exact Sieve.le_generate _ _ _ Presieve.singleton.mk)
    (by rw [Sieve.generate_le_iff]; rintro _ _ ⟨⟩; exact Sieve.ofArrows_mk _ _ PUnit.unit)
  rw [hs]; exact Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage _)

/-- Effective descent of invertible sheaves along `relQuotientπ hcov`. -/
theorem exists_descended_invertibleSheaf_of_relQuotient (hcov : HasRelStableAffineCover p₁ p₂)
    (D : Descent.qcohPseudofunctor.DescentData (fun _ : PUnit.{u + 1} ↦ relQuotientπ hcov))
    (hD : ∀ i, SheafOfModules.isInvertible X (D.obj i).obj) :
    ∃ L : InvertibleSheaf (relQuotient p₁ p₂),
      Nonempty ((Descent.qcohPseudofunctor.toDescentData
          (fun _ : PUnit.{u + 1} ↦ relQuotientπ hcov)).obj
        ((InvertibleSheaf.toQuasicoherent (relQuotient p₁ p₂)).obj L) ≅ D) :=
  Descent.exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _
    (relQuotientπ_mem_fpqcTopology hcov) D hD

/-- **Effective descent of quasi-projective schemes along a finite locally free quotient**: a
descent datum `D` on `A_X : Over X` relative to `π = relQuotientπ hcov` is effective whenever,
over every affine open `U ⊆ Q`, the open `(A_X.hom ≫ π) ⁻¹ᵁ U` admits an affine morphism to a
scheme projective over `Γ(Q, U)`. -/
theorem exists_effective_descent_of_forall_affineOpens_isAffineHom_isProjectiveOver
    (hcov : HasRelStableAffineCover p₁ p₂) {A_X : Over X}
    (D : TauCeti.DescentDatum (relQuotientπ hcov) A_X)
    (hproj : ∀ U : (relQuotient p₁ p₂).affineOpens,
      ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec Γ(relQuotient p₁ p₂, U.val)))
        (_ : Y.IsProjectiveOver Γ(relQuotient p₁ p₂, U.val))
        (f : ((A_X.hom ≫ relQuotientπ hcov) ⁻¹ᵁ U.val).toScheme ⟶ Y), IsAffineHom f) :
    ∃ (A_Q : Over (relQuotient p₁ p₂))
      (g : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange (relQuotientπ hcov) A_Q) D),
      IsIso g.hom := by
  let π := relQuotientπ hcov
  have := isFinite_relQuotientπ hcov; have := flat_relQuotientπ hcov
  have := surjective_relQuotientπ hcov; have := locallyOfFinitePresentation_relQuotientπ hcov
  refine TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_affineOpens fun U ↦ ?_
  let A_U : Over X := Over.mk (((A_X.hom ≫ π) ⁻¹ᵁ U.val).ι ≫ A_X.hom)
  let D_U : TauCeti.DescentDatum π A_U := D.restrict _ (D.isStable_comp_preimage U.val)
  have heq := D_U.isEquivalenceRelation; have hpb := IsPullback.of_hasPullback π (A_U.hom ≫ π)
  have := MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance; have := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
  have := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb inferInstance
  have : IsFinite D_U.act := heq.symmetry₂ ▸ MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : Flat D_U.act := heq.symmetry₂ ▸ MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : LocallyOfFinitePresentation D_U.act := heq.symmetry₂ ▸ MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  obtain ⟨Y, _, _, f, hf⟩ := hproj U
  have hcovU := hasRelStableAffineCover_of_isAffineHom_isProjectiveOver Γ(relQuotient p₁ p₂, U.val)
    (p₁ := D_U.act) (p₂ := pullback.snd π (A_U.hom ≫ π)) f
  let π_U := relQuotientπ hcovU
  have := isFinite_relQuotientπ hcovU; have := flat_relQuotientπ hcovU; have := surjective_relQuotientπ hcovU
  obtain ⟨q_U, hq_U, -⟩ := existsUnique_relQuotient_desc hcovU (A_U.hom ≫ π) D_U.act_comp_hom_comp
  let φ : A_U.left ⟶ pullback q_U π := pullback.lift π_U A_U.hom hq_U
  have hmono : Mono φ := ⟨fun {T} f₁ f₂ hf ↦ by
    have h₁ : f₁ ≫ π_U = f₂ ≫ π_U := by simpa [φ] using hf =≫ pullback.fst q_U π
    have h₂ : f₁ ≫ A_U.hom = f₂ ≫ A_U.hom := by simpa [φ] using hf =≫ pullback.snd q_U π
    have hk := isKernelPair_relQuotientπ hcovU
    have hw : hk.lift f₁ f₂ h₁ = f₂ ≫ pullback.lift A_U.hom (𝟙 A_U.left) (by simp) := by
      refine pullback.hom_ext ?_ (by simp)
      rw [← D_U.act_hom, ← Category.assoc, hk.lift_fst f₁ f₂ h₁, h₂]; simp
    calc f₁ = hk.lift f₁ f₂ h₁ ≫ D_U.act := (hk.lift_fst f₁ f₂ h₁).symm
      _ = f₂ := by rw [hw, Category.assoc]; simp⟩
  let ψ := pullback.map (π_U ≫ q_U) π q_U π π_U (𝟙 X) (𝟙 _) (by simp) (by simp)
  have hpbψ : IsPullback ψ (pullback.fst (π_U ≫ q_U) π) (pullback.fst q_U π) π_U :=
    IsPullback.of_right (by simpa [ψ] using (IsPullback.of_hasPullback (π_U ≫ q_U) π).flip)
      (by simp [ψ]) (IsPullback.of_hasPullback q_U π).flip
  have := MorphismProperty.of_isPullback (P := @Surjective) hpbψ.flip inferInstance
  have := MorphismProperty.of_isPullback (P := @Flat) hpbψ.flip inferInstance; have := MorphismProperty.of_isPullback (P := @QuasiCompact) hpbψ.flip inferInstance
  let s := pullback.lift (pullback.snd (π_U ≫ q_U) π) (pullback.fst (π_U ≫ q_U) π)
    ((pullback.condition (f := π_U ≫ q_U) (g := π)).symm.trans (by rw [hq_U])) ≫ D_U.act
  have hsφ : s ≫ φ = ψ := pullback.hom_ext
    (by simp only [s, φ, ψ, π_U, Category.assoc, pullback.lift_fst]; rw [relQuotientπ_condition hcovU]; simp)
    (by simp [s, φ, ψ])
  let φ_inv := EffectiveEpi.desc ψ s fun g₁ g₂ hg ↦ by rw [← cancel_mono φ]; simp only [Category.assoc, hsφ, hg]
  have hri : φ_inv ≫ φ = 𝟙 _ := by rw [← cancel_epi ψ, ← Category.assoc, EffectiveEpi.fac, hsφ, Category.comp_id]
  have : IsIso φ := ⟨φ_inv, by rw [← cancel_mono φ, Category.assoc, hri]; simp, hri⟩
  let φHom : TauCeti.DescentDatum.Hom D_U (TauCeti.DescentDatum.baseChange π (Over.mk q_U)) :=
    { hom := Over.homMk φ (pullback.lift_snd _ _ _)
      map_act := pullback.hom_ext
        (by rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_fst π (Over.mk q_U)]; simp [φ, π_U, relQuotientπ_condition hcovU])
        (by rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_snd π (Over.mk q_U)]; simp [φ]) }
  have : IsIso ((Over.forget X).map φHom.hom) := ‹IsIso φ›; have : IsIso φHom.hom := isIso_of_reflects_iso _ (Over.forget X)
  exact ⟨Over.mk q_U, φHom.inv, inferInstance⟩

private noncomputable def descendedGrpObj {Q X : Scheme.{u}} (π : X ⟶ Q)
    [∀ {Z : Scheme.{u}} (g : Z ⟶ Q), EffectiveEpi (pullback.fst g π)]
    (A_X : AbelianScheme X) (D : TauCeti.DescentDatum π A_X.toOver) (A_Q : Over Q)
    (e : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π A_Q) D) [IsIso e.hom]
    (h_one : pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[A_X.toOver].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) ≫ D.act =
      pullback.fst π π ≫ η[A_X.toOver].left)
    (h_mul : ∀ (T : Scheme.{u}) (s : T ⟶ X) (a b : T ⟶ A_X.toOver.left)
        (ha : s ≫ π = a ≫ A_X.toOver.hom ≫ π) (hb : a ≫ A_X.toOver.hom = b ≫ A_X.toOver.hom),
      let sa := pullback.lift s a ha ≫ D.act
      let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act
      pullback.lift s (pullback.lift a b hb ≫ μ[A_X.toOver].left)
          (by rw [Category.assoc, Over.w_assoc]; exact ha.trans (by simp [Category.assoc])) ≫
        D.act = pullback.lift sa sb (by simp [sa, sb]) ≫ μ[A_X.toOver].left) :
    { grpQ : GrpObj A_Q //
      (Functor.LaxMonoidal.ε (Over.pullback π) ≫ (Over.pullback π).map grpQ.one) ≫ e.hom = η[A_X.toOver] ∧
      (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q ≫ (Over.pullback π).map grpQ.mul) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ μ[A_X.toOver] } := by
  have hF_inj : ∀ {U V : Over Q} {f₁ f₂ : U ⟶ V}, (Over.pullback π).map f₁ = (Over.pullback π).map f₂ → f₁ = f₂ :=
    fun {U V _ _} hfg ↦ (TauCeti.DescentDatum.baseChangeHomEquiv π U V).injective
      (TauCeti.DescentDatum.Hom.ext (by simpa using hfg))
  let eIso : (Over.pullback π).obj A_Q ≅ A_X.toOver := asIso e.hom
  let grpX' : GrpObj ((Over.pullback π).obj A_Q) := GrpObj.ofIso eIso.symm
  let ηHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π (𝟙_ (Over Q))) D :=
    { hom := Functor.OplaxMonoidal.η (Over.pullback π) ≫ η[A_X.toOver]
      map_act := by
        have hk : pullback.map π (((Over.pullback π).obj (𝟙_ (Over Q))).hom ≫ π) π (A_X.toOver.hom ≫ π)
            (𝟙 X) (Functor.OplaxMonoidal.η (Over.pullback π) ≫ η[A_X.toOver]).left (𝟙 Q) (by simp) (by simp) =
          pullback.lift (pullback.fst π _) (pullback.snd π _ ≫ pullback.snd (𝟙 Q) π)
            (by rw [Category.assoc]; exact pullback.condition) ≫
          pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[A_X.toOver].left)
            (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) :=
          pullback.hom_ext (by simp) (by simp)
        rw [hk, Category.assoc, h_one]; simp only [Over.comp_left, Over.η_pullback_left, pullback.lift_fst_assoc]
        rw [← Category.assoc]
        exact (congrArg (· ≫ η[A_X.toOver].left) (TauCeti.DescentDatum.baseChange_act_snd π (𝟙_ (Over Q)))).symm }
  let η_Q : 𝟙_ (Over Q) ⟶ A_Q := (e.inv.comp ηHom).descend
  have hη_map : (Over.pullback π).map η_Q = Functor.OplaxMonoidal.η (Over.pullback π) ≫ grpX'.one := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e.inv.comp ηHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom, TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [ηHom]; rw [Category.assoc]; rfl
  let μHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)) D :=
    { hom := Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[A_X.toOver]
      map_act := by
        let T := pullback π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π); let s : T ⟶ X := pullback.fst π _
        let δ := (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q).left
        let z : T ⟶ (A_X.toOver ⊗ A_X.toOver).left := pullback.snd π _ ≫ δ ≫ (eIso.hom ⊗ₘ eIso.hom).left
        let a : T ⟶ A_X.toOver.left := z ≫ pullback.fst A_X.toOver.hom A_X.toOver.hom
        let b : T ⟶ A_X.toOver.left := z ≫ pullback.snd A_X.toOver.hom A_X.toOver.hom
        have hb : a ≫ A_X.toOver.hom = b ≫ A_X.toOver.hom := by simp [a, b, pullback.condition]
        have hz_hom : z ≫ (A_X.toOver ⊗ A_X.toOver).hom ≫ π =
            pullback.snd π _ ≫ ((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π := by
          simp only [z, δ, ← Category.assoc]; congr 1; simp only [Category.assoc, ← Over.comp_left, Over.w]
        have ha : s ≫ π = a ≫ A_X.toOver.hom ≫ π := by
          rw [← Category.assoc, show a ≫ A_X.toOver.hom = z ≫ (A_X.toOver ⊗ A_X.toOver).hom by simp [a],
            Category.assoc, hz_hom]; exact pullback.condition
        have hμδ : (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q).left ≫ δ = 𝟙 _ := by
          rw [← Over.comp_left, Functor.Monoidal.μ_δ]; rfl
        have hcoord (pQ : ((Over.pullback π).obj A_Q ⊗ (Over.pullback π).obj A_Q) ⟶ (Over.pullback π).obj A_Q)
            (pQ0 : (A_Q ⊗ A_Q).left ⟶ A_Q.left)
            (hp : (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q).left ≫
                pullback.fst (A_Q ⊗ A_Q).hom π ≫ pQ0 = pQ.left ≫ pullback.fst A_Q.hom π)
            (pX : (A_X.toOver ⊗ A_X.toOver).left ⟶ A_X.toOver.left)
            (hpe : pQ.left ≫ eIso.hom.left = (eIso.hom ⊗ₘ eIso.hom).left ≫ pX)
            (hc : T ⟶ A_X.toOver.left) (hca : hc = z ≫ pX) (hcp : s ≫ π = hc ≫ A_X.toOver.hom ≫ π) :
            (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)).act ≫ δ ≫ (eIso.hom ⊗ₘ eIso.hom).left ≫ pX =
              pullback.lift s hc hcp ≫ D.act := by
          have hδp : δ ≫ pQ.left ≫ pullback.fst A_Q.hom π = pullback.fst (A_Q ⊗ A_Q).hom π ≫ pQ0 := by
            rw [← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q).left, ← Category.assoc,
              ← Category.assoc, hμδ, Category.id_comp, ← hp]
          have hδw : (δ ≫ pQ.left) ≫ ((Over.pullback π).obj A_Q).hom = ((Over.pullback π).obj (A_Q ⊗ A_Q)).hom := by
            simpa [δ] using Over.w (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ pQ)
          have h1 : (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)).act ≫ δ ≫ pQ.left =
              pullback.lift s (pullback.snd π _ ≫ δ ≫ pQ.left)
                (by simp only [Category.assoc, reassoc_of% hδw]; exact pullback.condition) ≫
                (TauCeti.DescentDatum.baseChange π A_Q).act :=
            pullback.hom_ext
              (by simp only [Category.assoc]; rw [hδp, ← Category.assoc, TauCeti.DescentDatum.baseChange_act_fst,
                    TauCeti.DescentDatum.baseChange_act_fst, Category.assoc, pullback.lift_snd_assoc]
                  simp only [Category.assoc, hδp])
              (by have hsnd : (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)).act ≫
                    δ ≫ pQ.left ≫ pullback.snd A_Q.hom π = s := by
                    have h : δ ≫ pQ.left ≫ pullback.snd A_Q.hom π = pullback.snd (A_Q ⊗ A_Q).hom π := by
                      rw [← Category.assoc]; exact hδw
                    rw [h, TauCeti.DescentDatum.baseChange_act_snd]
                  simp only [Category.assoc]; rw [hsnd, TauCeti.DescentDatum.baseChange_act_snd]; simp [s])
          have h1' := congrArg (· ≫ eIso.hom.left) h1
          have heact : (TauCeti.DescentDatum.baseChange π A_Q).act ≫ eIso.hom.left =
              pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (A_X.toOver.hom ≫ π)
                (𝟙 X) eIso.hom.left (𝟙 Q) (by simp) (by simp) ≫ D.act := e.map_act.symm
          simp only [Category.assoc] at h1' ⊢
          rw [← hpe, h1', heact, ← Category.assoc]; congr 1
          exact pullback.hom_ext (by simp) (by simp [hca, z, hpe])
        have hsa := hcoord (Over.homMk (pullback.fst _ _) rfl) (pullback.fst A_Q.hom A_Q.hom)
          (Over.μ_pullback_left_fst_fst A_Q A_Q) (pullback.fst A_X.toOver.hom A_X.toOver.hom) (by simp) a rfl ha
        have hsb := hcoord (Over.homMk (pullback.snd _ _) pullback.condition.symm)
          (pullback.snd A_Q.hom A_Q.hom) (Over.μ_pullback_left_fst_snd A_Q A_Q)
          (pullback.snd A_X.toOver.hom A_X.toOver.hom) (by simp)
          b rfl (ha.trans (by rw [← Category.assoc, hb, Category.assoc]))
        have h_act_rhs : (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)).act ≫
            (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[A_X.toOver]).left =
            pullback.lift (pullback.lift s a ha ≫ D.act)
              (pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act)
              (by simp [D.act_hom]) ≫ μ[A_X.toOver].left := by
          simp only [Over.comp_left, ← Category.assoc]
          exact congrArg (· ≫ μ[A_X.toOver].left)
            (pullback.hom_ext (by simpa [Category.assoc] using hsa) (by simpa [Category.assoc] using hsb))
        have h_act_lhs : pullback.map π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π) π (A_X.toOver.hom ≫ π)
              (𝟙 X) (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[A_X.toOver]).left
              (𝟙 Q) (by simp) (by rw [← Category.assoc, Over.w]; simp) ≫ D.act =
            pullback.lift s (pullback.lift a b hb ≫ μ[A_X.toOver].left)
              (by rw [Category.assoc, Over.w_assoc]; exact ha.trans (by simp [Category.assoc])) ≫ D.act :=
          congrArg (· ≫ D.act) (pullback.hom_ext (by simp [s]) (by
            have hz : z = pullback.lift a b hb := pullback.hom_ext (by simp [a]) (by simp [b])
            simp [z, δ, ← hz]))
        rw [h_act_lhs, h_act_rhs]; exact h_mul T s a b ha hb }
  let μ_Q : A_Q ⊗ A_Q ⟶ A_Q := (e.inv.comp μHom).descend
  have hμ_map : (Over.pullback π).map μ_Q = Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ grpX'.mul := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e.inv.comp μHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom, TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [μHom]; rw [Category.assoc, Category.assoc]; rfl
  let ιHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π A_Q) D :=
    { hom := eIso.hom ≫ ι[A_X.toOver]
      map_act := by
        let T := pullback π (((Over.pullback π).obj A_Q).hom ≫ π); let s : T ⟶ X := pullback.fst π _
        let a : T ⟶ A_X.toOver.left := pullback.snd π _ ≫ eIso.hom.left; let b := a ≫ ι[A_X.toOver].left
        have ha : s ≫ π = a ≫ A_X.toOver.hom ≫ π := by simp [s, a, pullback.condition]
        have hb : a ≫ A_X.toOver.hom = b ≫ A_X.toOver.hom := by simp [b]
        let sa := pullback.lift s a ha ≫ D.act
        let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act
        let sa' : Over.mk s ⟶ A_X.toOver := Over.homMk sa (by simp [sa, D.act_hom])
        have hmul_eq : lift (Over.homMk sb (by simp [sb, D.act_hom])) sa' ≫ μ[A_X.toOver] =
            toUnit (Over.mk s) ≫ η[A_X.toOver] := by
          ext1; change pullback.lift sb sa (by simp [sa, sb, D.act_hom]) ≫ μ[A_X.toOver].left = _
          rw [← h_mul T s b a (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) hb.symm]
          have hba : pullback.lift b a hb.symm ≫ μ[A_X.toOver].left = a ≫ A_X.toOver.hom ≫ η[A_X.toOver].left := by
            have h := congrArg CommaMorphism.left (GrpObj.lift_comp_inv_left (Over.homMk a rfl : Over.mk (a ≫ A_X.toOver.hom) ⟶ A_X.toOver))
            dsimp [Over.homMk, Over.mk] at h; simpa only [Over.comp_left, Over.lift_left, Over.toUnit_left, Category.assoc] using h
          have h2 : pullback.lift s (pullback.lift b a hb.symm ≫ μ[A_X.toOver].left)
                (by rw [Category.assoc, Over.w_assoc]; exact ha.trans (by
                  simp only [Over.tensorObj_hom, Category.assoc, pullback.lift_fst_assoc]; rw [← Category.assoc, hb, Category.assoc])) ≫ D.act =
              (pullback.lift s (a ≫ A_X.toOver.hom) (ha.trans (Category.assoc _ _ _).symm) ≫
                pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[A_X.toOver].left)
                  (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp))) ≫ D.act :=
            congrArg (· ≫ D.act) (pullback.hom_ext
              (by simp only [Category.assoc, pullback.lift_fst])
              (by simp only [Category.assoc, pullback.lift_snd]; rw [pullback.lift_snd_assoc, hba]; simp only [a, Category.assoc]))
          rw [h2, Category.assoc, h_one]; simp [Over.toUnit_left, s]
        have hsbl : sb = sa ≫ ι[A_X.toOver].left := congrArg CommaMorphism.left
          (GrpObj.lift_left_mul_ext sa' (hmul_eq.trans (GrpObj.lift_comp_inv_left sa').symm))
        have hlhs : pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (A_X.toOver.hom ≫ π) (𝟙 X) (eIso.hom ≫ ι[A_X.toOver]).left (𝟙 Q) (by simp) (by simp) ≫ D.act = sb :=
          congrArg (· ≫ D.act) (pullback.hom_ext (by simp [s]) (by simp [a, b]))
        have hrhs : (TauCeti.DescentDatum.baseChange π A_Q).act ≫ (eIso.hom ≫ ι[A_X.toOver]).left = sa ≫ ι[A_X.toOver].left := by
          simp only [Over.comp_left, ← Category.assoc]; congr 1
          calc (TauCeti.DescentDatum.baseChange π A_Q).act ≫ eIso.hom.left
              = pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (A_X.toOver.hom ≫ π) (𝟙 X) e.hom.left (𝟙 Q) (by simp) (by simp) ≫ D.act := e.map_act.symm
            _ = sa := congrArg (· ≫ D.act) (pullback.hom_ext (by simp [s]) (by simp [s, a, eIso]))
        rw [hlhs, hrhs, hsbl] }
  let ι_Q : A_Q ⟶ A_Q := (e.inv.comp ιHom).descend
  have hι_map : (Over.pullback π).map ι_Q = grpX'.inv := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e.inv.comp ιHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom, TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [ιHom]; rw [Category.assoc]; rfl
  let grpQ : GrpObj A_Q :=
    { one := η_Q, mul := μ_Q, inv := ι_Q
      one_mul := hF_inj <| by
        rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Category.assoc, Category.assoc, hμ_map, Functor.Monoidal.μ_δ_assoc,
          hη_map, MonoidalCategory.comp_whiskerRight, Category.assoc, grpX'.one_mul, Functor.Monoidal.map_leftUnitor]
      mul_one := hF_inj <| by
        rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Category.assoc, Category.assoc, hμ_map, Functor.Monoidal.μ_δ_assoc,
          hη_map, MonoidalCategory.whiskerLeft_comp, Category.assoc, grpX'.mul_one, Functor.Monoidal.map_rightUnitor]
      mul_assoc := hF_inj <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
          hμ_map, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
        rw [grpX'.mul_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      left_inv := hF_inj <| by
        rw [Functor.map_comp, ← Functor.Monoidal.lift_μ, CategoryTheory.Functor.map_id, Category.assoc, hμ_map, Functor.Monoidal.μ_δ_assoc,
          hι_map, grpX'.left_inv, Functor.map_comp, hη_map, ← Functor.Monoidal.toUnit_ε_assoc]; simp
      right_inv := hF_inj <| by
        rw [Functor.map_comp, ← Functor.Monoidal.lift_μ, CategoryTheory.Functor.map_id, Category.assoc, hμ_map, Functor.Monoidal.μ_δ_assoc,
          hι_map, grpX'.right_inv, Functor.map_comp, hη_map, ← Functor.Monoidal.toUnit_ε_assoc]; simp }
  exact ⟨grpQ,
    by show (Functor.LaxMonoidal.ε (Over.pullback π) ≫ (Over.pullback π).map η_Q) ≫ eIso.hom = η[A_X.toOver]
       simp only [hη_map, Functor.Monoidal.ε_η_assoc]; change (η[A_X.toOver] ≫ eIso.inv) ≫ eIso.hom = _; simp,
    by show (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q ≫ (Over.pullback π).map μ_Q) ≫ eIso.hom = (eIso.hom ⊗ₘ eIso.hom) ≫ μ[A_X.toOver]
       simp only [hμ_map, Functor.Monoidal.μ_δ_assoc]; change ((eIso.hom ⊗ₘ eIso.hom) ≫ μ[A_X.toOver] ≫ eIso.inv) ≫ eIso.hom = _; simp⟩

/-- **Descent of abelian schemes**: given an `AbelianScheme X` of relative dimension `g` with an
effective descent datum `(A_Q, g)` relative to `π = relQuotientπ hcov` whose action preserves the
zero section and group law, `A_Q` carries an `AbelianScheme (relQuotient p₁ p₂)` structure of
relative dimension `g` pulling back to `A_X`. -/
theorem exists_abelianScheme_of_effective_descent (hcov : HasRelStableAffineCover p₁ p₂) {g : ℕ}
    (A_X : AbelianScheme X) [SmoothOfRelativeDimension g A_X.toOver.hom]
    (D : TauCeti.DescentDatum (relQuotientπ hcov) A_X.toOver)
    (A_Q : Over (relQuotient p₁ p₂))
    (e : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange (relQuotientπ hcov) A_Q) D)
    [IsIso e.hom]
    (h_one : pullback.lift (pullback.fst (relQuotientπ hcov) (relQuotientπ hcov))
        (pullback.snd (relQuotientπ hcov) (relQuotientπ hcov) ≫ η[A_X.toOver].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) ≫ D.act =
      pullback.fst (relQuotientπ hcov) (relQuotientπ hcov) ≫ η[A_X.toOver].left)
    (h_mul : ∀ (T : Scheme.{u}) (s : T ⟶ X) (a b : T ⟶ A_X.toOver.left)
        (ha : s ≫ relQuotientπ hcov = a ≫ A_X.toOver.hom ≫ relQuotientπ hcov)
        (hb : a ≫ A_X.toOver.hom = b ≫ A_X.toOver.hom),
      let sa := pullback.lift s a ha ≫ D.act
      let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act
      pullback.lift s (pullback.lift a b hb ≫ μ[A_X.toOver].left)
          (by
            rw [Category.assoc, Over.w_assoc]
            change s ≫ relQuotientπ hcov =
              (pullback.lift a b hb ≫ pullback.fst A_X.toOver.hom A_X.toOver.hom) ≫
                A_X.toOver.hom ≫ relQuotientπ hcov
            rw [pullback.lift_fst, ha]) ≫ D.act =
        pullback.lift sa sb (by simp [sa, sb]) ≫ μ[A_X.toOver].left) :
    ∃ (Ab_Q : AbelianScheme (relQuotient p₁ p₂)),
      Ab_Q.toOver = A_Q ∧ SmoothOfRelativeDimension g Ab_Q.toOver.hom ∧
      Nonempty (Ab_Q.baseChange (relQuotientπ hcov) ≅ A_X) := by
  have := isFinite_relQuotientπ hcov; have := flat_relQuotientπ hcov
  have := surjective_relQuotientπ hcov; have := locallyOfFinitePresentation_relQuotientπ hcov
  have hproper : IsProper A_Q.hom := e.mem_of_descendsAlong (P := @IsProper) A_X.isProper
  have hsmoothDim : SmoothOfRelativeDimension g A_Q.hom :=
    e.mem_of_descendsAlong (P := @SmoothOfRelativeDimension g) inferInstance
  have hconn : GeometricallyConnected A_Q.hom := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
    obtain ⟨t, -⟩ := (pullback.snd (relQuotientπ hcov) y).surjective (Classical.arbitrary (Spec (.of K)))
    let m := (pullback (relQuotientπ hcov) y).fromSpecResidueField t
    let u := m ≫ pullback.snd (relQuotientπ hcov) y; let v := m ≫ pullback.fst (relQuotientπ hcov) y
    have huv : u ≫ y = v ≫ relQuotientπ hcov := by simp [u, v, pullback.condition]
    have : IsIso e.hom.left := (Over.forget X).map_isIso e.hom
    have hpbX : IsPullback (pullback.fst (pullback.snd A_Q.hom (relQuotientπ hcov)) v ≫ e.hom.left)
        (pullback.snd (pullback.snd A_Q.hom (relQuotientπ hcov)) v) A_X.toOver.hom v :=
      (IsPullback.of_hasPullback (pullback.snd A_Q.hom (relQuotientπ hcov)) v).of_iso (Iso.refl _)
        (asIso e.hom.left) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (Over.w e.hom).symm (by simp)
    have : ConnectedSpace ↥(pullback (pullback.snd A_Q.hom (relQuotientπ hcov)) v) :=
      GeometricallyConnected.geometrically_connectedSpace v _ _ hpbX
    have hpbQ : IsPullback
        (pullback.fst (pullback.snd A_Q.hom (relQuotientπ hcov)) v ≫ pullback.fst A_Q.hom (relQuotientπ hcov))
        (pullback.snd (pullback.snd A_Q.hom (relQuotientπ hcov)) v) A_Q.hom (u ≫ y) :=
      huv ▸ (IsPullback.of_hasPullback (pullback.snd A_Q.hom (relQuotientπ hcov)) v).paste_horiz
        (IsPullback.of_hasPullback A_Q.hom (relQuotientπ hcov))
    have : ConnectedSpace ↥(pullback (pullback.snd A_Q.hom y) u) :=
      (hpbQ.isoIsPullback _ _ ((IsPullback.of_hasPullback (pullback.snd A_Q.hom y) u).paste_horiz
        (IsPullback.of_hasPullback A_Q.hom y))).hom.homeomorph.connectedSpace_iff.mp inferInstance
    have : Surjective u := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    exact (pullback.fst (pullback.snd A_Q.hom y) u).surjective.connectedSpace
      (pullback.fst (pullback.snd A_Q.hom y) u).continuous
  have heff : ∀ {Z : Scheme.{u}} (g : Z ⟶ relQuotient p₁ p₂), EffectiveEpi (pullback.fst g (relQuotientπ hcov)) := fun {Z} g ↦ by
    have hpb := (IsPullback.of_hasPullback g (relQuotientπ hcov)).flip
    have := MorphismProperty.of_isPullback (P := @Surjective) hpb inferInstance
    have := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
    have := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance; infer_instance
  obtain ⟨grpQ, honeQ, hmulQ⟩ := @descendedGrpObj _ _ (relQuotientπ hcov) heff A_X D A_Q e ‹_› h_one h_mul
  let Ab_Q : AbelianScheme (relQuotient p₁ p₂) :=
    { toOver := A_Q, grpObj := grpQ, isProper := hproper
      smooth := SmoothOfRelativeDimension.smooth g A_Q.hom, geometricallyConnected := hconn }
  let eIso : (Ab_Q.baseChange (relQuotientπ hcov)).toOver ≅ A_X.toOver :=
    @asIso _ _ ((Over.pullback (relQuotientπ hcov)).obj A_Q) A_X.toOver e.hom inferInstance
  have : IsMonHom eIso.hom := ⟨honeQ, hmulQ⟩
  exact ⟨Ab_Q, rfl, hsmoothDim, ⟨AbelianScheme.isoMk eIso⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
