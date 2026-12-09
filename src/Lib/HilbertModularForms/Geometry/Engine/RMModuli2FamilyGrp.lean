module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.EffectiveEpi.Descent

/-!
# Projectivity & Group-Scheme Descent Helpers for `rmModuli2`

Extracts `rmModuli2_family_hproj` and `rmModuli2_family_grpObj` from `RMForgetfulModuli`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_family_hproj (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    ∀ U : (rmModuli2 Xsh).affineOpens,
      ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec Γ(rmModuli2 Xsh, U.val)))
        (_ : Y.IsProjectiveOver Γ(rmModuli2 Xsh, U.val))
        (f : ((Xsh.A_U.hom ≫ rmModuli2π Xsh) ⁻¹ᵁ U.val).toScheme ⟶ Y), IsAffineHom f := by
  intro U
  let π := rmModuli2π Xsh
  have hprops := rmModuli2_quotient_props Xsh
  have : IsFinite π := hprops.1
  let κ := RMLevelIndex P e (r * r * n)
  obtain ⟨j, hj_cl, hj_snd, -⟩ := Xsh.embeds.exists_isClosedImmersion
  let V : Xsh.U_sh.toScheme.Opens := π ⁻¹ᵁ U.val
  let W : Xsh.A_U.left.Opens := (Xsh.A_U.hom ≫ π) ⁻¹ᵁ U.val
  have hW_eq : W = Xsh.A_U.hom ⁻¹ᵁ V := Scheme.Hom.comp_preimage Xsh.A_U.hom π U.val
  let hWV : W.toScheme ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι (W.ι ≫ Xsh.A_U.hom) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact show π.base (Xsh.A_U.hom.base (W.ι x)) ∈ U.val from by
        change (Xsh.A_U.hom ≫ π).base x.1 ∈ U.val; exact x.2)
  have hhWV_fac : hWV ≫ V.ι = W.ι ≫ Xsh.A_U.hom := IsOpenImmersion.lift_fac _ _ _
  have hhWV_pb : IsPullback hWV W.ι V.ι Xsh.A_U.hom :=
    IsOpenImmersion.isPullback hWV W.ι V.ι Xsh.A_U.hom hhWV_fac.symm
      (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hW_eq])
  have : IsProper Xsh.A_U.hom := (rmShiftedAbelianScheme Xsh).isProper
  have : IsProper hWV := MorphismProperty.of_isPullback hhWV_pb.flip inferInstance
  let f₁ : W.toScheme ⟶ New.ProjSpace κ ⨯ V.toScheme := prod.lift (W.ι ≫ j ≫ prod.fst) hWV
  have hf1_snd : f₁ ≫ prod.snd = hWV := prod.lift_snd _ _
  have hf1_map : f₁ ≫ prod.map (𝟙 (New.ProjSpace κ)) V.ι = W.ι ≫ j := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, Category.assoc]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, hhWV_fac, Category.assoc, hj_snd]
  have : IsProper (prod.snd : New.ProjSpace κ ⨯ V.toScheme ⟶ V.toScheme) :=
    New.isProjEmbedding_projSpace.isProper
  have : IsProper (f₁ ≫ prod.snd) := by rw [hf1_snd]; infer_instance
  have : Mono (f₁ ≫ prod.map (𝟙 (New.ProjSpace κ)) V.ι) := by rw [hf1_map]; infer_instance
  have : Mono f₁ := mono_of_mono_fac hf1_map
  have : IsClosedImmersion f₁ :=
    (IsClosedImmersion.iff_isProper_and_mono f₁).2 ⟨IsProper.of_comp f₁ prod.snd, inferInstance⟩
  let πU := π ∣_ U.val
  have hπU_pb : IsPullback πU (π ⁻¹ᵁ U.val).ι U.val.ι π :=
    IsOpenImmersion.isPullback πU (π ⁻¹ᵁ U.val).ι U.val.ι π (by simp [πU])
      (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι])
  have : IsFinite πU := MorphismProperty.of_isPullback hπU_pb.flip inferInstance
  let f₂ : New.ProjSpace κ ⨯ V.toScheme ⟶ New.ProjSpace κ ⨯ U.val.toScheme :=
    prod.map (𝟙 (New.ProjSpace κ)) πU
  have hf2_pb : IsPullback f₂ prod.snd prod.snd πU :=
    IsPullback.of_isLimit' ⟨by simp [f₂]⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ prod.lift (s.fst ≫ prod.fst) s.snd)
      (fun s ↦ by apply prod.hom_ext <;> simp [f₂, s.condition])
      (fun s ↦ prod.lift_snd _ _)
      (fun s m hm1 hm2 ↦ by
        apply prod.hom_ext
        · simpa [f₂] using hm1 =≫ prod.fst
        · simpa using hm2))
  have : IsAffineHom f₂ := MorphismProperty.of_isPullback hf2_pb.flip inferInstance
  let Y := New.ProjSpace κ ⨯ Spec (.of Γ(rmModuli2 Xsh, U.val))
  let _ : Y.Over (Spec (.of Γ(rmModuli2 Xsh, U.val))) := ⟨prod.snd⟩
  have hY_proj : Y.IsProjectiveOver Γ(rmModuli2 Xsh, U.val) :=
    isProjectiveOver_of_closed_in_projSpace_prod Γ(rmModuli2 Xsh, U.val) κ (𝟙 Y)
      (Category.id_comp _)
  let f₃ : New.ProjSpace κ ⨯ U.val.toScheme ⟶ Y :=
    prod.map (𝟙 (New.ProjSpace κ)) U.property.isoSpec.hom
  have : IsIso f₃ := inferInstance
  let f : W.toScheme ⟶ Y := f₁ ≫ f₂ ≫ f₃
  have : IsAffineHom f := inferInstance
  exact ⟨Y, inferInstance, hY_proj, f, inferInstance⟩

lemma rmModuli2_family_grpObj (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (D : TauCeti.DescentDatum (rmModuli2π Xsh) Xsh.A_U)
    (h_one :
      letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
      pullback.lift (pullback.fst (rmModuli2π Xsh) (rmModuli2π Xsh))
          (pullback.snd (rmModuli2π Xsh) (rmModuli2π Xsh) ≫ η[Xsh.A_U].left)
          (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) ≫ D.act =
        pullback.fst (rmModuli2π Xsh) (rmModuli2π Xsh) ≫ η[Xsh.A_U].left)
    (h_mul :
      letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
      ∀ (T : Scheme.{0}) (s : T ⟶ Xsh.U_sh.toScheme) (a b : T ⟶ Xsh.A_U.left)
        (ha : s ≫ rmModuli2π Xsh = a ≫ Xsh.A_U.hom ≫ rmModuli2π Xsh)
        (hb : a ≫ Xsh.A_U.hom = b ≫ Xsh.A_U.hom),
        pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left)
            (by rw [Category.assoc, Over.w_assoc]
                exact ha.trans (by simp only [Over.tensorObj_hom, Category.assoc, pullback.lift_fst_assoc])) ≫
            D.act =
          pullback.lift (pullback.lift s a ha ≫ D.act)
            (pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act)
            (by simp [D.act_hom]) ≫ μ[Xsh.A_U].left)
    (A_Q : Over (rmModuli2 Xsh))
    (e' : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange (rmModuli2π Xsh) A_Q) D)
    [IsIso e'.hom]
    (hF_inj : ∀ {U V : Over (rmModuli2 Xsh)} {f₁ f₂ : U ⟶ V},
      (Over.pullback (rmModuli2π Xsh)).map f₁ = (Over.pullback (rmModuli2π Xsh)).map f₂ → f₁ = f₂) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    let eIso : (Over.pullback (rmModuli2π Xsh)).obj A_Q ≅ Xsh.A_U := asIso e'.hom
    ∃ grpQ : GrpObj A_Q,
      (Functor.LaxMonoidal.ε (Over.pullback (rmModuli2π Xsh)) ≫
        (Over.pullback (rmModuli2π Xsh)).map grpQ.one) ≫ eIso.hom = η[Xsh.A_U] ∧
      (Functor.LaxMonoidal.μ (Over.pullback (rmModuli2π Xsh)) A_Q A_Q ≫
        (Over.pullback (rmModuli2π Xsh)).map grpQ.mul) ≫ eIso.hom =
        (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U] := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let π := rmModuli2π Xsh
  have hprops := rmModuli2_quotient_props Xsh
  have : IsFinite π := hprops.1
  have : Flat π := hprops.2.1
  have : Surjective π := hprops.2.2.1
  have : LocallyOfFinitePresentation π := hprops.2.2.2.1
  have heff : ∀ {Z : Scheme.{0}} (g : Z ⟶ rmModuli2 Xsh), EffectiveEpi (pullback.fst g π) :=
    fun {Z} g ↦ by
      have hpb := (IsPullback.of_hasPullback g π).flip
      have := MorphismProperty.of_isPullback (P := @Surjective) hpb inferInstance
      have := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
      have := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
      infer_instance
  let eIso : (Over.pullback π).obj A_Q ≅ Xsh.A_U := asIso e'.hom
  let grpX' : GrpObj ((Over.pullback π).obj A_Q) := GrpObj.ofIso eIso.symm
  let ηHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π (𝟙_ (Over (rmModuli2 Xsh)))) D :=
    { hom := Functor.OplaxMonoidal.η (Over.pullback π) ≫ η[Xsh.A_U]
      map_act := by
        have hk : pullback.map π (((Over.pullback π).obj (𝟙_ (Over (rmModuli2 Xsh)))).hom ≫ π)
              π (Xsh.A_U.hom ≫ π) (𝟙 _)
              (Functor.OplaxMonoidal.η (Over.pullback π) ≫ η[Xsh.A_U]).left (𝟙 _) (by simp) (by simp) =
            pullback.lift (pullback.fst π _) (pullback.snd π _ ≫ pullback.snd (𝟙 _) π)
              (by rw [Category.assoc]; exact pullback.condition) ≫
            pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[Xsh.A_U].left)
              (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) :=
          pullback.hom_ext (by simp) (by simp)
        rw [hk, Category.assoc, h_one]
        simp only [Over.comp_left, Over.η_pullback_left]
        erw [pullback.lift_fst_assoc]
        rw [← Category.assoc]
        exact (congrArg (· ≫ η[Xsh.A_U].left)
          (TauCeti.DescentDatum.baseChange_act_snd π (𝟙_ (Over (rmModuli2 Xsh))))).symm }
  let η_Q : 𝟙_ (Over (rmModuli2 Xsh)) ⟶ A_Q := (e'.inv.comp ηHom).descend
  have hη_map : (Over.pullback π).map η_Q = Functor.OplaxMonoidal.η (Over.pullback π) ≫ grpX'.one := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom
      (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e'.inv.comp ηHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [ηHom]; rw [Category.assoc]; rfl
  let μHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)) D :=
    { hom := Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U]
      map_act := by
        let T := pullback π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π)
        let s : T ⟶ Xsh.U_sh.toScheme := pullback.fst π _
        let δ := (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q).left
        let z : T ⟶ (Xsh.A_U ⊗ Xsh.A_U).left := pullback.snd π _ ≫ δ ≫ (eIso.hom ⊗ₘ eIso.hom).left
        let a : T ⟶ Xsh.A_U.left := z ≫ pullback.fst Xsh.A_U.hom Xsh.A_U.hom
        let b : T ⟶ Xsh.A_U.left := z ≫ pullback.snd Xsh.A_U.hom Xsh.A_U.hom
        have hb : a ≫ Xsh.A_U.hom = b ≫ Xsh.A_U.hom := by simp [a, b, pullback.condition]
        have hz_hom : z ≫ (Xsh.A_U ⊗ Xsh.A_U).hom ≫ π =
            pullback.snd π _ ≫ ((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π := by
          simp only [z, δ, ← Category.assoc]; congr 1; simp only [Category.assoc, ← Over.comp_left, Over.w]
        have ha : s ≫ π = a ≫ Xsh.A_U.hom ≫ π := by
          rw [← Category.assoc, show a ≫ Xsh.A_U.hom = z ≫ (Xsh.A_U ⊗ Xsh.A_U).hom by simp [a],
            Category.assoc, hz_hom]; exact pullback.condition
        have hμδ : (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q).left ≫ δ = 𝟙 _ := by
          rw [← Over.comp_left, Functor.Monoidal.μ_δ]; rfl
        have hcoord (pQ : ((Over.pullback π).obj A_Q ⊗ (Over.pullback π).obj A_Q) ⟶ (Over.pullback π).obj A_Q)
            (pQ0 : (A_Q ⊗ A_Q).left ⟶ A_Q.left)
            (hp : (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q).left ≫
                pullback.fst (A_Q ⊗ A_Q).hom π ≫ pQ0 = pQ.left ≫ pullback.fst A_Q.hom π)
            (pX : (Xsh.A_U ⊗ Xsh.A_U).left ⟶ Xsh.A_U.left)
            (hpe : pQ.left ≫ eIso.hom.left = (eIso.hom ⊗ₘ eIso.hom).left ≫ pX)
            (hc : T ⟶ Xsh.A_U.left) (hca : hc = z ≫ pX) (hcp : s ≫ π = hc ≫ Xsh.A_U.hom ≫ π) :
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
              pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (Xsh.A_U.hom ≫ π)
                (𝟙 _) eIso.hom.left (𝟙 _) (by simp) (by simp) ≫ D.act := e'.map_act.symm
          simp only [Category.assoc] at h1' ⊢
          rw [← hpe, h1', heact, ← Category.assoc]; congr 1
          exact pullback.hom_ext (by simp) (by simp [hca, z, hpe])
        have hsa := hcoord (Over.homMk (pullback.fst _ _) rfl) (pullback.fst A_Q.hom A_Q.hom)
          (Over.μ_pullback_left_fst_fst A_Q A_Q) (pullback.fst Xsh.A_U.hom Xsh.A_U.hom) (by simp) a rfl ha
        have hsb := hcoord (Over.homMk (pullback.snd _ _) pullback.condition.symm)
          (pullback.snd A_Q.hom A_Q.hom) (Over.μ_pullback_left_fst_snd A_Q A_Q)
          (pullback.snd Xsh.A_U.hom Xsh.A_U.hom) (by simp)
          b rfl (ha.trans (by rw [← Category.assoc, hb, Category.assoc]))
        have h_act_rhs : (TauCeti.DescentDatum.baseChange π (A_Q ⊗ A_Q)).act ≫
            (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U]).left =
            pullback.lift (pullback.lift s a ha ≫ D.act)
              (pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act)
              (by simp [π, D.act_hom]) ≫ μ[Xsh.A_U].left := by
          simp only [Over.comp_left, ← Category.assoc]
          exact congrArg (· ≫ μ[Xsh.A_U].left)
            (pullback.hom_ext (by simpa [Category.assoc] using hsa) (by simpa [Category.assoc] using hsb))
        have h_act_lhs : pullback.map π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π) π (Xsh.A_U.hom ≫ π)
              (𝟙 _) (Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U]).left
              (𝟙 _) (by simp) (by rw [← Category.assoc, Over.w]; simp) ≫ D.act =
            pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left)
              (by rw [Category.assoc, Over.w_assoc]
                  change s ≫ π =
                    (pullback.lift a b hb ≫ pullback.fst Xsh.A_U.hom Xsh.A_U.hom) ≫ Xsh.A_U.hom ≫ π
                  rw [pullback.lift_fst, ha]) ≫ D.act :=
          congrArg (· ≫ D.act) (pullback.hom_ext (by simp [π, s]) (by
            have hz' : (pullback.snd π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π) ≫ δ) ≫
                  (eIso.hom ⊗ₘ eIso.hom).left = pullback.lift a b hb := by
              rw [Category.assoc]; apply pullback.hom_ext
              · dsimp only [a, z]; simp only [Category.assoc, Over.tensorHom_left, pullback.lift_fst]
              · dsimp only [b, z]; simp only [Category.assoc, Over.tensorHom_left, pullback.lift_snd]
            rw [pullback.lift_snd]
            trans ((pullback.snd π (((Over.pullback π).obj (A_Q ⊗ A_Q)).hom ≫ π) ≫ δ) ≫
                (eIso.hom ⊗ₘ eIso.hom).left) ≫ μ[Xsh.A_U].left
            · simp only [Over.comp_left, Category.assoc, δ]
            · rw [hz', pullback.lift_snd]))
        rw [h_act_lhs, h_act_rhs]; exact h_mul T s a b ha hb }
  let μ_Q : A_Q ⊗ A_Q ⟶ A_Q := (e'.inv.comp μHom).descend
  have hμ_map : (Over.pullback π).map μ_Q = Functor.OplaxMonoidal.δ (Over.pullback π) A_Q A_Q ≫ grpX'.mul := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom
      (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e'.inv.comp μHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [μHom]; rw [Category.assoc, Category.assoc]; rfl
  let ιHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange π A_Q) D :=
    { hom := eIso.hom ≫ ι[Xsh.A_U]
      map_act := by
        let T := pullback π (((Over.pullback π).obj A_Q).hom ≫ π)
        let s : T ⟶ Xsh.U_sh.toScheme := pullback.fst π _
        let a : T ⟶ Xsh.A_U.left := pullback.snd π _ ≫ eIso.hom.left
        let b := a ≫ ι[Xsh.A_U].left
        have ha : s ≫ π = a ≫ Xsh.A_U.hom ≫ π := by simp [s, a, pullback.condition]
        have hb : a ≫ Xsh.A_U.hom = b ≫ Xsh.A_U.hom := by simp [b]
        let sa := pullback.lift s a ha ≫ D.act
        let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act
        let sa' : Over.mk s ⟶ Xsh.A_U := Over.homMk sa (by simp [π, sa, D.act_hom])
        have hmul_eq : lift (Over.homMk sb (by simp [π, sb, D.act_hom])) sa' ≫ μ[Xsh.A_U] =
            toUnit (Over.mk s) ≫ η[Xsh.A_U] := by
          ext1; change pullback.lift sb sa (by simp [π, sa, sb, D.act_hom]) ≫ μ[Xsh.A_U].left = _
          rw [← h_mul T s b a (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) hb.symm]
          have hba : pullback.lift b a hb.symm ≫ μ[Xsh.A_U].left = a ≫ Xsh.A_U.hom ≫ η[Xsh.A_U].left := by
            have h := congrArg CommaMorphism.left
              (GrpObj.lift_comp_inv_left (Over.homMk a rfl : Over.mk (a ≫ Xsh.A_U.hom) ⟶ Xsh.A_U))
            dsimp [Over.homMk, Over.mk] at h
            simpa only [Over.comp_left, Over.lift_left, Over.toUnit_left, Category.assoc] using h
          have h2 : pullback.lift s (pullback.lift b a hb.symm ≫ μ[Xsh.A_U].left)
                (by rw [Category.assoc, Over.w_assoc]; exact ha.trans (by
                  simp only [Over.tensorObj_hom, Category.assoc, pullback.lift_fst_assoc]; rw [← Category.assoc, hb, Category.assoc])) ≫ D.act =
              (pullback.lift s (a ≫ Xsh.A_U.hom) (ha.trans (Category.assoc _ _ _).symm) ≫
                pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[Xsh.A_U].left)
                  (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp [π]))) ≫ D.act :=
            congrArg (· ≫ D.act) (pullback.hom_ext
              (by simp only [Category.assoc, pullback.lift_fst])
              (by simp only [Category.assoc, pullback.lift_snd]; rw [pullback.lift_snd_assoc, hba]; simp only [a, Category.assoc]))
          rw [h2, Category.assoc, h_one]; simp [π, Over.toUnit_left, s]
        have hsbl : sb = sa ≫ ι[Xsh.A_U].left := congrArg CommaMorphism.left
          (GrpObj.lift_left_mul_ext sa' (hmul_eq.trans (GrpObj.lift_comp_inv_left sa').symm))
        have hlhs : pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (Xsh.A_U.hom ≫ π)
              (𝟙 _) (eIso.hom ≫ ι[Xsh.A_U]).left (𝟙 _) (by simp) (by simp) ≫ D.act = sb :=
          congrArg (· ≫ D.act) (pullback.hom_ext (by simp [π, s]) (by simp [π, a, b]))
        have hrhs : (TauCeti.DescentDatum.baseChange π A_Q).act ≫ (eIso.hom ≫ ι[Xsh.A_U]).left =
            sa ≫ ι[Xsh.A_U].left := by
          simp only [Over.comp_left, ← Category.assoc]; congr 1
          calc (TauCeti.DescentDatum.baseChange π A_Q).act ≫ eIso.hom.left
              = pullback.map π (((Over.pullback π).obj A_Q).hom ≫ π) π (Xsh.A_U.hom ≫ π)
                  (𝟙 _) e'.hom.left (𝟙 _) (by simp) (by simp [π]) ≫ D.act := e'.map_act.symm
            _ = sa := congrArg (· ≫ D.act) (pullback.hom_ext (by simp [π, s]) (by simp [π, s, a, eIso]))
        rw [hlhs, hrhs, hsbl] }
  let ι_Q : A_Q ⟶ A_Q := (e'.inv.comp ιHom).descend
  have hι_map : (Over.pullback π).map ι_Q = grpX'.inv := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom
      (TauCeti.DescentDatum.baseChangeHom_descend (p := π) (e'.inv.comp ιHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.inv_hom] at h
    rw [h]; dsimp [ιHom]; rw [Category.assoc]; rfl
  have hF_inj' : ∀ {U V : Over (rmModuli2 Xsh)} {f₁ f₂ : U ⟶ V},
      (Over.pullback π).map f₁ = (Over.pullback π).map f₂ → f₁ = f₂ := hF_inj
  let grpQ : GrpObj A_Q :=
    { one := η_Q, mul := μ_Q, inv := ι_Q
      one_mul := hF_inj' <| by
        rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Category.assoc, Category.assoc, hμ_map,
          Functor.Monoidal.μ_δ_assoc, hη_map, MonoidalCategory.comp_whiskerRight, Category.assoc,
          grpX'.one_mul, Functor.Monoidal.map_leftUnitor]
      mul_one := hF_inj' <| by
        rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Category.assoc, Category.assoc, hμ_map,
          Functor.Monoidal.μ_δ_assoc, hη_map, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          grpX'.mul_one, Functor.Monoidal.map_rightUnitor]
      mul_assoc := hF_inj' <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
          Functor.Monoidal.map_associator, hμ_map, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
        rw [grpX'.mul_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      left_inv := hF_inj' <| by
        rw [Functor.map_comp, ← Functor.Monoidal.lift_μ, CategoryTheory.Functor.map_id, Category.assoc,
          hμ_map, Functor.Monoidal.μ_δ_assoc, hι_map, grpX'.left_inv, Functor.map_comp, hη_map,
          ← Functor.Monoidal.toUnit_ε_assoc]; simp
      right_inv := hF_inj' <| by
        rw [Functor.map_comp, ← Functor.Monoidal.lift_μ, CategoryTheory.Functor.map_id, Category.assoc,
          hμ_map, Functor.Monoidal.μ_δ_assoc, hι_map, grpX'.right_inv, Functor.map_comp, hη_map,
          ← Functor.Monoidal.toUnit_ε_assoc]; simp }
  refine ⟨grpQ, ?_, ?_⟩
  · change (Functor.LaxMonoidal.ε (Over.pullback π) ≫ (Over.pullback π).map grpQ.one) ≫ eIso.hom = η[Xsh.A_U]
    rw [show grpQ.one = η_Q from rfl, hη_map, Functor.Monoidal.ε_η_assoc]
    change (η[Xsh.A_U] ≫ eIso.inv) ≫ eIso.hom = _; simp
  · change (Functor.LaxMonoidal.μ (Over.pullback π) A_Q A_Q ≫ (Over.pullback π).map grpQ.mul) ≫ eIso.hom =
      (eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U]
    rw [show grpQ.mul = μ_Q from rfl, hμ_map, Functor.Monoidal.μ_δ_assoc]
    change ((eIso.hom ⊗ₘ eIso.hom) ≫ μ[Xsh.A_U] ≫ eIso.inv) ≫ eIso.hom = _; simp

end Lib.HilbertModularForms.Geometry.Engine
