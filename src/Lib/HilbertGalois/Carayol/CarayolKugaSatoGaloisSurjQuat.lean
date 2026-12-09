module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseModelCore
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps

/-!
# `B`-Equivariance of Complex Isogeny Lifts

Proves `carayol_isog_lift_quat_comm`: any `ℂ`-linear lift `Ψ` of an `𝒪`- and `𝓞 E`-linear morphism
`ψ' : x₀.groupScheme ⟶ x₁.groupScheme` between `L.G_Y.complexPts n₀` and `L.G_Y.complexPts n₁`
intertwines `carayolQuatActionFun d e₀ n₀.2 q` and `carayolQuatActionFun d e₀ n₁.2 q` for all `q : B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section IsogQuatComm

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

/-- `ℂ`-linear lift `Ψ` of an `𝒪`- and `𝓞 E`-linear morphism between two `L.G_Y.complexPts` fibres
commutes with `carayolQuatActionFun` for every `q : carayolAlg D (cmCompositum F d)`. -/
theorem carayol_isog_lift_quat_comm (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (n₀ n₁ : carayolSimilAdelic D d × UpperHalfPlane) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let e₀ := Classical.choice hindef.1
    ∀ (m₀ : CarayolTorusModel (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₀)))
      (m₁ : CarayolTorusModel (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁)))
      (_hm₀_e : ∀ v, (m₀.uniformisation.expMap v).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₀))).left = (L.e_Y n₀ v).left)
      (_hm₁_e : ∀ v, (m₁.uniformisation.expMap v).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁))).left = (L.e_Y n₁ v).left)
      (ψ' : CarayolThetaObject.groupScheme (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₀)) ⟶
            CarayolThetaObject.groupScheme (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n₁)))
      [New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ']
      (_hquat' : ∀ q : 𝒪.carrier,
        CarayolThetaObject.quatAct (X := X_Y) _ q ≫ ψ' = ψ' ≫ CarayolThetaObject.quatAct (X := X_Y) _ q)
      (Ψ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
      (_hΨ_exp : ∀ u, m₀.uniformisation.expMap u ≫ ψ' = m₁.uniformisation.expMap (Ψ u)),
      ∀ (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F),
        Ψ (carayolQuatActionFun d e₀ n₀.2 q u) = carayolQuatActionFun d e₀ n₁.2 q (Ψ u) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let E := cmCompositum F d; let B := carayolAlg D E
  intro X_Y e₀ m₀ m₁ hm₀_e hm₁_e ψ' hlin' hquat' Ψ hΨ_exp
  have hsec_eq {n : carayolSimilAdelic D d × UpperHalfPlane}
      {s₁ s₂ : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))}
      (h : s₁.left ≫ (CarayolThetaObject.toFamily (X := X_Y) _).left =
           s₂.left ≫ (CarayolThetaObject.toFamily (X := X_Y) _).left) : s₁ = s₂ := by
    apply ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv
      (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).injective
    exact Over.OverMorphism.ext h
  have h_ord : ∀ q ∈ carayolOrder 𝒪 d, ∀ u,
      Ψ (carayolQuatActionFun d e₀ n₀.2 q u) = carayolQuatActionFun d e₀ n₁.2 q (Ψ u) := by
    intro q hq
    refine Subring.closure_induction (p := fun q _ ↦ ∀ u,
        Ψ (carayolQuatActionFun d e₀ n₀.2 q u) = carayolQuatActionFun d e₀ n₁.2 q (Ψ u))
      ?_
      (fun u ↦ by
        have h0 (w : UpperHalfPlane) (v : carayolTangentSpace F) : carayolQuatActionFun d e₀ w 0 v = 0 := by
          change carayolQuatActionHom hindef d e₀ w 0 v = 0; simp [map_zero]
        rw [h0, h0, map_zero])
      (fun u ↦ by
        have h1 (w : UpperHalfPlane) (v : carayolTangentSpace F) : carayolQuatActionFun d e₀ w 1 v = v := by
          change carayolQuatActionHom hindef d e₀ w 1 v = v; simp [map_one]
        rw [h1, h1])
      (fun x y _ _ hx hy u ↦ by
        have ha (w : UpperHalfPlane) (v : carayolTangentSpace F) :
            carayolQuatActionFun d e₀ w (x + y) v = carayolQuatActionFun d e₀ w x v + carayolQuatActionFun d e₀ w y v := by
          change carayolQuatActionHom hindef d e₀ w (x + y) v = _; simp [map_add]; rfl
        rw [ha, ha, map_add, hx, hy])
      (fun x _ hx u ↦ by
        have hn (w : UpperHalfPlane) (v : carayolTangentSpace F) :
            carayolQuatActionFun d e₀ w (-x) v = -carayolQuatActionFun d e₀ w x v := by
          change carayolQuatActionHom hindef d e₀ w (-x) v = _; simp [map_neg]; rfl
        rw [hn, hn, map_neg, hx])
      (fun x y _ _ hx hy u ↦ by
        have hm (w : UpperHalfPlane) (v : carayolTangentSpace F) :
            carayolQuatActionFun d e₀ w (x * y) v = carayolQuatActionFun d e₀ w x (carayolQuatActionFun d e₀ w y v) := by
          change carayolQuatActionHom hindef d e₀ w (x * y) v = _; simp [map_mul]; rfl
        rw [hm, hm, hx, hy]) hq
    rintro _ (⟨c, rfl⟩ | ⟨q', hq', rfl⟩)
    · intro u
      have hcm_eq (w : UpperHalfPlane) (v : carayolTangentSpace F) :
          carayolQuatActionFun d e₀ w (algebraMap E B (c : E)) v = carayolCMActionLin τ₀ d w c v :=
        (carayolQuatActionFun_cm_eq e₀ w c v).symm
      let L₁ : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
        Ψ.toContinuousLinearMap.comp (carayolQuatActionHom hindef d e₀ n₀.2 (algebraMap E B (c : E)))
      let L₂ : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
        (carayolQuatActionHom hindef d e₀ n₁.2 (algebraMap E B (c : E))).comp Ψ.toContinuousLinearMap
      suffices L₁ = L₂ from congrArg (fun f : carayolTangentSpace F →L[ℂ] carayolTangentSpace F ↦ f u) this
      refine m₁.uniformisation.linear_ext fun v ↦ ?_
      change m₁.uniformisation.expMap (Ψ (carayolQuatActionFun d e₀ n₀.2 _ v)) =
        m₁.uniformisation.expMap (carayolQuatActionFun d e₀ n₁.2 _ (Ψ v))
      rw [← hΨ_exp, hcm_eq, hcm_eq]
      have hsm (n : carayolSimilAdelic D d × UpperHalfPlane)
          (m : CarayolTorusModel (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))
          (hm_e : ∀ v, (m.uniformisation.expMap v).left ≫
            (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).left = (L.e_Y n v).left)
          (w : carayolTangentSpace F) :
          m.uniformisation.expMap (carayolCMActionLin τ₀ d n.2 c w) = c • m.uniformisation.expMap w := by
        apply hsec_eq
        rw [hm_e]
        have hsm_e : (L.e_Y n (carayolCMActionLin τ₀ d n.2 c w)).left = (c • L.e_Y n w).left :=
          (congrArg CommaMorphism.left (L.e_Y_smul n c w)).symm
        have hpe := congrArg CommaMorphism.left
          (((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv
            (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).map_smul c (m.uniformisation.expMap w))
        have h1 : (((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv
            (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))) (m.uniformisation.expMap w)) = L.e_Y n w :=
          Over.OverMorphism.ext (hm_e w)
        rw [h1] at hpe
        exact hsm_e.trans hpe.symm
      rw [hsm n₀ m₀ hm₀_e, hsm n₁ m₁ hm₁_e, hlin'.smul_comp, hΨ_exp]
    · intro u
      let L₁ : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
        Ψ.toContinuousLinearMap.comp (carayolQuatActionHom hindef d e₀ n₀.2 (quatMap (algebraMap F E) q'))
      let L₂ : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
        (carayolQuatActionHom hindef d e₀ n₁.2 (quatMap (algebraMap F E) q')).comp Ψ.toContinuousLinearMap
      suffices L₁ = L₂ from congrArg (fun f : carayolTangentSpace F →L[ℂ] carayolTangentSpace F ↦ f u) this
      refine m₁.uniformisation.linear_ext fun v ↦ ?_
      change m₁.uniformisation.expMap (Ψ (carayolQuatActionFun d e₀ n₀.2 _ v)) =
        m₁.uniformisation.expMap (carayolQuatActionFun d e₀ n₁.2 _ (Ψ v))
      rw [← hΨ_exp]
      have hq_exp (n : carayolSimilAdelic D d × UpperHalfPlane)
          (m : CarayolTorusModel (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))
          (hm_e : ∀ v, (m.uniformisation.expMap v).left ≫
            (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).left = (L.e_Y n v).left)
          (w : carayolTangentSpace F) :
          m.uniformisation.expMap (carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F E) q') w) =
            m.uniformisation.expMap w ≫ CarayolThetaObject.quatAct (X := X_Y) _ ⟨q', hq'⟩ := by
        apply hsec_eq
        rw [hm_e]
        have hq_fam := congrArg CommaMorphism.left (CarayolThetaObject.pointEquiv_quatAct (X := X_Y)
          (L.G_Y.complexPts (L.hκ_Y.symm.mp n)) ⟨q', hq'⟩ (m.uniformisation.expMap w))
        simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] at hq_fam
        rw [Over.comp_left, hq_fam, hm_e]
        apply L.h_gbc.isPullback.hom_ext ?_ (by
          rw [Over.w]
          exact (Over.w (L.e_Y n w)).symm.trans
            ((congrArg ((L.e_Y n w).left ≫ ·) (Over.w (X_Y.quatAct ⟨q', hq'⟩)).symm).trans
              (Category.assoc _ _ _).symm))
        have hqL : (X_Y.quatAct ⟨q', hq'⟩).left ≫ L.toBaseAb.left = L.toBaseAb.left ≫ (pkg.X.quatAct ⟨q', hq'⟩).left :=
          congrArg CommaMorphism.left (L.h_gbc.pointEquiv.apply_symm_apply (L.toBaseAb ≫ pkg.X.quatAct ⟨q', hq'⟩))
        have hq_pkg := congrArg CommaMorphism.left (pkg.he_quat (pkg.hκ.symm.mp n) ⟨q', hq'⟩ w)
        have hmp : pkg.hκ.mp (pkg.hκ.symm.mp n) = n :=
          (fun {α β : Type} (h : α = β) (b : β) ↦ (by subst h; rfl : h.mp (h.symm.mp b) = b)) pkg.hκ n
        rw [hmp] at hq_pkg
        rw [L.e_Y_toBaseAb]
        exact hq_pkg.symm.trans <|
          (congrArg (· ≫ (pkg.X.quatAct ⟨q', hq'⟩).left) (L.e_Y_toBaseAb n w).symm).trans <|
            (Category.assoc _ _ _).trans <|
              (congrArg ((L.e_Y n w).left ≫ ·) hqL.symm).trans (Category.assoc _ _ _).symm
      rw [hq_exp n₀ m₀ hm₀_e, hq_exp n₁ m₁ hm₁_e, Category.assoc, hquat' ⟨q', hq'⟩,
        ← Category.assoc, hΨ_exp]
  intro q u
  have hq_span : q ∈ Submodule.span ℚ (carayolOrder 𝒪 d : Set B) := by rw [carayolOrder_span_rat 𝒪 d]; trivial
  refine Submodule.span_induction (fun x hx ↦ h_ord x hx u)
    (by
      have h0 (w : UpperHalfPlane) (v : carayolTangentSpace F) : carayolQuatActionFun d e₀ w 0 v = 0 := by
        change carayolQuatActionHom hindef d e₀ w 0 v = 0; simp [map_zero]
      rw [h0, h0, map_zero])
    (fun x y _ _ hx hy ↦ by
      have ha (w : UpperHalfPlane) (v : carayolTangentSpace F) :
          carayolQuatActionFun d e₀ w (x + y) v = carayolQuatActionFun d e₀ w x v + carayolQuatActionFun d e₀ w y v := by
        change carayolQuatActionHom hindef d e₀ w (x + y) v = _; simp [map_add]; rfl
      rw [ha, ha, map_add, hx, hy])
    (fun r x _ hx ↦ by
      have hs (w : UpperHalfPlane) (v : carayolTangentSpace F) :
          carayolQuatActionFun d e₀ w (r • x) v = (r : ℂ) • carayolQuatActionFun d e₀ w x v := by
        have hrx : r • x = algebraMap E B (r : E) * x := by
          rcases x with ⟨a, b, c, e⟩
          change r • (⟨a, b, c, e⟩ : B) = ⟨(r : E), 0, 0, 0⟩ * ⟨a, b, c, e⟩
          ext <;> simp [Rat.smul_def]
        rw [hrx]
        change carayolQuatActionHom hindef d e₀ w (algebraMap E B (r : E) * x) v = _
        rw [map_mul]; change carayolQuatActionFun d e₀ w (algebraMap E B (r : E)) _ = _
        unfold carayolQuatActionFun
        have hre (τ' : InfinitePlace F) : carayolRealEmb F d e₀ (algebraMap E B (r : E)) τ' = (r : ℂ) • 1 := by
          change carayolRealEmb F d e₀ ⟨(r : E), 0, 0, 0⟩ τ' = _
          by_cases hτ : τ' = τ₀
          · subst hτ; simp [carayolRealEmb, splitQuatToMat]
          · ext a' b'; fin_cases a' <;> fin_cases b' <;> simp [carayolRealEmb, hτ, ramQuatToMat]
        have htz := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) w
        ext τ' a' b'; simp only [hre, smul_one_mul]
        change carayolTangentMap τ₀ (fun _ ↦ -1) w ((r : ℝ) • _) τ' a' b' =
          (r : ℂ) * carayolQuatActionFun d e₀ w x v τ' a' b'
        rw [htz.2.2.2.1]; change (r : ℝ) • carayolTangentMap τ₀ (fun _ ↦ -1) w _ τ' a' b' = _
        rw [htz.2.1]; simp only [Complex.real_smul, Complex.ofReal_ratCast]; rfl
      rw [hs, hs, map_smul, hx]) hq_span

end IsogQuatComm

end Lib.HilbertGalois.Carayol
