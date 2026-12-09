module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.HilbertGalois.Carayol.CarayolComplexBSignature
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolThetaStructure
import Lib.Shimura.ArcExtension
import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Auxiliary theta-morphism and CM-action helpers for `CarayolKugaSatoBaseModel`

Isolates the `CarayolThetaFamily` theta-morphism constructor, rigidity wrapper, CM-action identity,
and complex-fibre `𝓞 E`-trace equality used by `CarayolKugaSatoBaseModel`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section BaseModelCore

/-- Opaque-`X` core: builds the additive polarization-preserving homomorphism
`f : x'.groupScheme ⟶ x.groupScheme` over `Spec ℂ` from a `CarayolTorusModel` on `x'` and a
uniformization with theta coordinates on `x`. -/
theorem carayol_exists_hom_of_torusModel_and_unif {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x' x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (m_x : CarayolTorusModel (X := X) x')
    (u : New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ))
    {B_x : New.ThetaTori.LatticeForm u.lattice} {χ_x : (Fin (carayolAbelianDim F) → ℂ) → ℂ}
    {θ_x : (Fin (carayolAbelianDim F) → ℂ) → H → ℂ}
    (hθ_x : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) x.lineBundle B_x χ_x θ_x)
    (Ψ : (Fin (carayolAbelianDim F) → ℂ) ≃L[ℂ] carayolTangentSpace F)
    (hlat_map : ∀ w, w ∈ m_x.uniformisation.lattice ↔ Ψ.symm w ∈ u.lattice)
    (h_riem : New.riemannForm (New.pullForm Ψ.symm.toContinuousLinearMap B_x) = New.riemannForm m_x.B)
    (h_char : ∀ l ∈ m_x.uniformisation.lattice, χ_x (Ψ.symm l) = m_x.χ l) :
    ∃ f : x'.groupScheme ⟶ x.groupScheme,
      New.IsAdditive f ∧
      (∀ w, m_x.uniformisation.expMap w ≫ f = u.expMap (Ψ.symm w)) ∧
      x.lineBundle.picClass.pull f.left = x'.lineBundle.picClass := by
  let _ := ‹NumberField.IsTotallyReal F›
  let s' : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
    u.expMap.comp Ψ.symm.toAddEquiv.toAddMonoidHom
  have h_kill : ∀ l ∈ m_x.uniformisation.lattice, s' l = 0 := fun l hl ↦ (u.eq_zero_iff _).mp ((hlat_map l).mp hl)
  have h_pull_x : New.HasThetaCoords m_x.uniformisation.lattice (New.atGeneric s') x.lineBundle
      (B_x.pullForm Ψ.symm.toContinuousLinearMap) (χ_x ∘ Ψ.symm) (θ_x ∘ Ψ.symm) :=
    hθ_x.pull Ψ.symm.toContinuousLinearMap (f := 𝟙 _) (e' := New.atGeneric s')
      (fun w ↦ by simp [New.atGeneric, s']) (fun l hl ↦ (hlat_map l).mp hl)
  obtain ⟨θ₀, h_coords⟩ : ∃ θ₀ : carayolTangentSpace F → _ → ℂ,
      New.HasThetaCoords m_x.uniformisation.lattice (New.atGeneric s') x.lineBundle
        (1 • m_x.B) (m_x.χ ^ 1) θ₀ := by
    have h_AH := m_x.hasThetaCoords.isAppellHumbert.nsmul 1
    refine ⟨_, h_pull_x.isLinearSystem, h_AH,
      fun i ↦ h_pull_x.isAppellHumbert.exp_mul_mem_thetaSpace h_AH (by rw [one_smul]; exact h_riem)
        (fun l hl ↦ by rw [Pi.pow_apply, pow_one]; exact h_char l hl) (h_pull_x.mem_thetaSpace i),
      fun w ↦ (hθ_x.hasFieldCoords (Ψ.symm w)).smul (Complex.exp_ne_zero _).isUnit⟩
  have _ : New.IsPosRiemann m_x.B := m_x.isPosRiemann
  obtain ⟨hn_unit, h_tl⟩ := carayol_tors_lift (X := X) (y := x') m_x
  obtain ⟨f, hf_add, hf_exp, hf_cls⟩ := New.Variety.exists_hom_of_hasThetaCoords
    m_x.uniformisation m_x.hasThetaCoords (s' := s') h_kill hn_unit
    (fun b hb ↦ (h_tl b hb).imp_right fun ⟨T, hT, _⟩ ↦ ⟨T, hT⟩)
    x.isProjEmbedding x'.isProjEmbedding x'.classLaws.1 x.classLaws.1 h_coords
  exact ⟨f, hf_add, hf_exp, by rw [one_smul] at hf_cls; exact hf_cls⟩

/-- Opaque-`X` rigidity wrapper over `Spec ℂ`: an `𝓞 E`-linear homomorphism preserving polarization
pairing and all level points identifies `x₀ = y` and satisfies `f.left ≫ y.toFamily.left = x₀.toFamily.left`. -/
theorem carayol_eq_and_toFamily_of_hom_self {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x₀ y : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hrig : CarayolHasSpanningCoords x₀) (hbase : x₀ ≫ τ = y ≫ τ)
    (f : x₀.groupScheme ⟶ y.groupScheme) [New.IsLinear (R := 𝓞 (cmCompositum F d)) f]
    (hpair : ∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (u v : T ⟶ x₀.groupScheme),
      y.lineBundle.picClass.pairing (u ≫ f) (v ≫ f) = x₀.lineBundle.picClass.pairing u v)
    (hlev : ∀ l : Lev, x₀.levelPoints l ≫ f = y.levelPoints l) :
    x₀ = y ∧ f.left ≫ y.toFamily.left = x₀.toFamily.left := by
  have hid : New.specMap (RingHom.id ℂ) ≫ x₀ = x₀ := by
    rw [show New.specMap (RingHom.id ℂ) = 𝟙 _ from Spec.map_id _, Category.id_comp]
  have hgen : ∀ (x₁ : CarayolThetaObject X (Spec (CommRingCat.of ℂ))) (h : x₁ = x₀),
      x₁ ≫ τ = y ≫ τ →
      (∀ (f' : x₁.groupScheme ⟶ y.groupScheme) [New.IsLinear (R := 𝓞 (cmCompositum F d)) f'],
        (∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (u v : T ⟶ x₁.groupScheme),
          y.lineBundle.picClass.pairing (u ≫ f') (v ≫ f') = x₁.lineBundle.picClass.pairing u v) →
        (∀ l : Lev, x₁.levelPoints l ≫ f' = y.levelPoints l) →
        x₁ = y ∧ f'.left ≫ y.toFamily.left = x₁.toFamily.left) →
      x₀ = y ∧ f.left ≫ y.toFamily.left = x₀.toFamily.left := by
    rintro _ rfl _ h1; exact h1 f hpair hlev
  exact hgen (New.specMap (RingHom.id ℂ) ≫ x₀) hid (by rw [hid]; exact hbase) fun f' _ hp hl ↦
    carayol_eq_and_toFamily_of_hom hrig (by rw [hid]; exact hbase) f' hp hl

/-- Opaque-`X` rigidity wrapper over `Spec ℂ`: an `𝓞 E`-linear homomorphism preserving polarization
pairing and all level points identifies `x₀ = y`. -/
theorem carayol_eq_of_hom_self {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x₀ y : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hrig : CarayolHasSpanningCoords x₀) (hbase : x₀ ≫ τ = y ≫ τ)
    (f : x₀.groupScheme ⟶ y.groupScheme) [New.IsLinear (R := 𝓞 (cmCompositum F d)) f]
    (hpair : ∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (u v : T ⟶ x₀.groupScheme),
      y.lineBundle.picClass.pairing (u ≫ f) (v ≫ f) = x₀.lineBundle.picClass.pairing u v)
    (hlev : ∀ l : Lev, x₀.levelPoints l ≫ f = y.levelPoints l) : x₀ = y :=
  (carayol_eq_and_toFamily_of_hom_self hrig hbase f hpair hlev).1

/-- `carayolQuatActionFun` restricted to `𝓞 E_d ⊆ B` agrees with `carayolCMActionFun`. -/
lemma carayolQuatActionFun_cm_eq {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (w : carayolTangentSpace F) :
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z c w =
      carayolQuatActionFun d e₀ z
        (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d)) w := by
  unfold carayolQuatActionFun carayolCMActionFun
  refine congrArg (fun M τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z M τ i j) (funext fun τ' ↦ ?_)
  have hre : carayolRealEmb F d e₀
        (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d)) τ' =
      (cmEmbAt F d τ' (c : cmCompositum F d)) • 1 := by
    change carayolRealEmb F d e₀ ⟨(c : cmCompositum F d), 0, 0, 0⟩ τ' = _
    by_cases hτ : τ' = τ₀
    · subst hτ; simp [carayolRealEmb, splitQuatToMat]
    · ext a' b'; fin_cases a' <;> fin_cases b' <;> simp [carayolRealEmb, hτ, ramQuatToMat]
  rw [hre, smul_one_mul]

/-- `𝓞 E`-trace equality at any complex fibre `x` of `L.G_Y.base` over `cmEmbAt F d τ₀`. -/
theorem carayol_arc_cm_trace_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (x : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of ℂ)))
      (_hx_over : x ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp
        (carayolLevelLocRing D d S_bad pkg.r
          (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val)))
      (u : New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ))
      (FB : carayolAlg D (cmCompositum F d) →+* ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ] (Fin (carayolAbelianDim F) → ℂ)))
      (_hFB_E : ∀ (c : 𝓞 (cmCompositum F d)) w,
        u.expMap (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d)) w) =
          c • u.expMap w)
      (_hFB_D : ∀ (q : 𝒪.carrier) w,
        u.expMap (FB (quatMap (algebraMap F (cmCompositum F d)) q.val) w) = u.expMap w ≫ x.quatAct q)
      (z₀ : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)),
      LinearMap.trace ℂ (Fin (carayolAbelianDim F) → ℂ)
        (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d))).toLinearMap =
      LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c) := by
  intro x hx_over u FB hFB_E hFB_D z₀ c
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let η : L.S_Y → (Spec (CommRingCat.of ℂ) ⟶ L.G_Y.base.left) := fun i ↦ L.G_Y.complexPts (L.hκ_Y.symm.mp (L.j_Y i))
  let m_η (i : L.S_Y) := (carayolLevelCover_torusModel_complex L (L.j_Y i)).choose
  have hexp (i : L.S_Y) (w : carayolTangentSpace F) : (m_η i).uniformisation.expMap w =
      ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (η i)).pointEquiv (T := 𝟙_ _)).symm (L.e_Y (L.j_Y i) w) := by
    rw [(carayolLevelCover_torusModel_complex L (L.j_Y i)).choose_spec.1]; rfl
  let τ_Y := L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)
  have hτ_eq (t : Spec (CommRingCat.of ℂ) ⟶ L.G_Y.base.left)
      (ht : t ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp
        (carayolLevelLocRing D d S_bad pkg.r
          (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val))) :
      t ≫ τ_Y = New.specMap ((cmEmbAt F d τ₀).comp (algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d))) := by
    dsimp only [τ_Y]; rw [← Category.assoc, ht, ← Spec.map_comp]; rfl
  have hu_cm (i : L.S_Y) (c' : 𝓞 (cmCompositum F d)) (w : carayolTangentSpace F) :
      (m_η i).uniformisation.expMap (carayolCMActionLin τ₀ d (L.j_Y i).2 c' w) = c' • (m_η i).uniformisation.expMap w := by
    rw [hexp, hexp]
    exact (congrArg ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (η i)).pointEquiv (T := 𝟙_ _)).symm
      (L.e_Y_smul (L.j_Y i) c' w).symm).trans (LinearEquiv.map_smul _ c' _)
  have hu_quat (i : L.S_Y) (q : 𝒪.carrier) (w : carayolTangentSpace F) :
      (m_η i).uniformisation.expMap (carayolQuatActionHom hindef d e₀ (L.j_Y i).2
        (quatMap (algebraMap F (cmCompositum F d)) q.val) w) =
        (m_η i).uniformisation.expMap w ≫ CarayolThetaObject.quatAct (X := X_Y) (η i) q := by
    rw [hexp, hexp]; let e_i := (CarayolThetaObject.isGroupBaseChange (X := X_Y) (η i)).pointEquiv (T := 𝟙_ _)
    apply e_i.injective
    have hq_eq := CarayolThetaObject.pointEquiv_quatAct (X := X_Y) (η i) q (e_i.symm (L.e_Y (L.j_Y i) w))
    change e_i (e_i.symm (L.e_Y (L.j_Y i) _)) = e_i (e_i.symm (L.e_Y (L.j_Y i) w) ≫ _)
    rw [hq_eq]; erw [e_i.apply_symm_apply, e_i.apply_symm_apply]
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    have hqL : (X_Y.quatAct q).left ≫ L.toBaseAb.left = L.toBaseAb.left ≫ (pkg.X.quatAct q).left :=
      congrArg CommaMorphism.left (L.h_gbc.pointEquiv.apply_symm_apply (L.toBaseAb ≫ pkg.X.quatAct q))
    change (L.e_Y (L.j_Y i) _).left ≫ L.toBaseAb.left = ((L.e_Y (L.j_Y i) w).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left
    have h1 : ((L.e_Y (L.j_Y i) w).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left =
        (L.e_Y (L.j_Y i) w).left ≫ (L.toBaseAb.left ≫ (pkg.X.quatAct q).left) :=
      (Category.assoc _ _ _).trans (congrArg ((L.e_Y (L.j_Y i) w).left ≫ ·) hqL)
    have h2 : (L.e_Y (L.j_Y i) w).left ≫ (L.toBaseAb.left ≫ (pkg.X.quatAct q).left) =
        (pkg.e (pkg.hκ.symm.mp (L.j_Y i)) w).left ≫ (pkg.X.quatAct q).left :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pkg.X.quatAct q).left) (L.e_Y_toBaseAb (L.j_Y i) w))
    have hq := congrArg CommaMorphism.left (pkg.he_quat (pkg.hκ.symm.mp (L.j_Y i)) q w)
    have hmp : pkg.hκ.mp (pkg.hκ.symm.mp (L.j_Y i)) = L.j_Y i :=
      (fun {α β : Type} (h : α = β) (b : β) ↦ (by subst h; rfl : h.mp (h.symm.mp b) = b)) pkg.hκ (L.j_Y i)
    rw [hmp] at hq; exact (L.e_Y_toBaseAb (L.j_Y i) _).trans (hq.symm.trans (h2.symm.trans h1.symm))
  let Gc : 𝓞 (cmCompositum F d) →+* ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ] (Fin (carayolAbelianDim F) → ℂ)) :=
    FB.comp ((algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d))).comp
      (algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d)))
  let Fq : 𝒪.carrier → ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ] (Fin (carayolAbelianDim F) → ℂ)) :=
    fun q ↦ FB (quatMap (algebraMap F (cmCompositum F d)) q.val)
  have htr1 := carayol_complex_fibre_trace_eq hindef 𝒪 d e₀ X_Y η L.h_dense
    (fun i ↦ hτ_eq (η i) (L.h_over _)) (fun i ↦ (L.j_Y i).2) (fun i ↦ (m_η i).uniformisation)
    hu_cm hu_quat x (hτ_eq x hx_over) (Module.finrank_fin_fun ℂ) u Gc hFB_E Fq hFB_D c 1 z₀
  have hFq1 : (Fq 1).toLinearMap = LinearMap.id := by ext w; simp [Fq]
  have hQ1 : (carayolQuatActionHom hindef d e₀ z₀
      (quatMap (algebraMap F (cmCompositum F d)) (1 : 𝒪.carrier).val)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun w ↦ by
      ext τ i j; simp [carayolQuatActionHom, carayolQuatActionFun, quatMap, carayolRealEmb_one hindef d,
        (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀).2.1]
  rw [hFq1, hQ1, LinearMap.comp_id, LinearMap.comp_id] at htr1; exact htr1

end BaseModelCore

end Lib.HilbertGalois.Carayol
