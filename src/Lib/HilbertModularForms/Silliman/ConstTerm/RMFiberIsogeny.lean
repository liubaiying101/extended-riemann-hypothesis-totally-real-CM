module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Silliman.ConstTerm.RMRosatiSymmetry
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Algebraic Complex RM Fiber Isogenies from Commensurable Lattices

Proves `exists_rm_fiber_isogeny_of_linear`: given any two concrete RM universal abelian families
`X₁, X₂` and any `ℂ`-linear `𝓞_F`-equivariant map `F_lin : V_F → V_F` sending `rmLattice P₁ τ₁`
into `rmLattice P₂ τ₂` with `q · E₂(F_lin u, F_lin v) = E₁(a · u, v)` for `q > 0` and totally
positive `a ∈ 𝓞_F`, constructs an algebraic `𝓞_F`-linear homomorphism
`φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU τ₂)` realizing `F_lin` together with the exact Picard
relation `(4 * q) • φ^* [N₂] + 2 • [a^* N₁] + 2 • [N₁] = 2 • [(a + 1)^* N₁]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FiberIsogeny

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- Tensoring a projective embedding on `X / S` with any linear system on `X` yields a projective
embedding on `X / S`. -/
lemma isProjEmbedding_mul_isLinearSystem {X S : Scheme.{0}} {ι κ : Type}
    {L : LineBundle X ι} {M : LineBundle X κ} {s : X ⟶ S}
    (hL : L.IsProjEmbedding s) (hM : M.IsLinearSystem) :
    (L.mul M).IsProjEmbedding s where
  isLinearSystem := hL.isLinearSystem.mul hM
  isProper := hL.isProper
  eq_of_transition_eq {p A x y} hx hy h_coord h_base := by
    obtain ⟨hxL, hxM⟩ : LandsIn x (L.opens p.1) ∧ LandsIn x (M.opens p.2) := by simpa using hx
    obtain ⟨hyL, hyM⟩ : LandsIn y (L.opens p.1) ∧ LandsIn y (M.opens p.2) := by simpa using hy
    refine hL.eq_of_transition_eq hxL hyL (fun j ↦ ?_) h_base
    simpa [LineBundle.transition_self, hxM, hyM] using h_coord (j, p.2)

private lemma rmIntAction_mul (c₁ c₂ : 𝓞 F) (z : RMComplexSpace F) :
    rmIntAction (c₁ * c₂) z = rmIntAction c₁ (rmIntAction c₂ z) := by
  ext w; simp [rmIntAction, map_mul, mul_assoc]
private lemma rmIntAction_natCast (k : ℕ) (z : RMComplexSpace F) :
    rmIntAction (k : 𝓞 F) z = k • z := by ext w; simp [rmIntAction]
private lemma rmIntAction_injective {c : 𝓞 F} (hc : c ≠ 0) : Function.Injective (rmIntAction c) := by
  intro u v huv; ext w
  have h0 : (realEmb w (c : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    map_ne_zero_of_mem_nonZeroDivisors _ (realEmb w).injective
      (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hc))
  have hw := congrFun huv w
  simp only [rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at hw
  exact mul_left_cancel₀ h0 hw
private lemma rmAutomorphyForm_riemannForm_rmIntAction_adj (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (c : 𝓞 F) (u v : RMComplexSpace F) :
    (rmAutomorphyForm e n τ).riemannForm (rmIntAction c u) v =
      (rmAutomorphyForm e n τ).riemannForm u (rmIntAction c v) := by
  simp only [New.riemannForm_def, rmAutomorphyForm_rmIntAction_adj]

omit [NumberField.IsTotallyReal F] in
/-- Every nonzero algebraic integer `c : 𝓞 F` divides a positive natural number in `𝓞 F`. -/
lemma exists_nat_dvd_of_ne_zero {c : 𝓞 F} (hc : c ≠ 0) :
    ∃ (N : ℕ) (c' : 𝓞 F), N ≠ 0 ∧ c' * c = (N : 𝓞 F) := by
  let I : Ideal (𝓞 F) := Ideal.span {c}
  have hN0 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simp [I, hc])
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  exact ⟨Ideal.absNorm I, c', hN0, by rw [mul_comm, ← hc']⟩

private lemma rm_fiberBundle_pairing_dualLattice_eq_zero
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {y : RMComplexSpace F} (hy : y ∈ rmDualLattice P e (r * r * n) τ) :
    (X.fiberBundle (X.ηU τ)).picClass.pairing
        (toUnit (X.fiber (X.ηU τ)) ≫ (X.u τ).expMap y) (𝟙 (X.fiber (X.ηU τ))) = 0 := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  obtain ⟨c_th, hc_th⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X (X.ηU τ) ht
  obtain ⟨ω, hω_sub⟩ := exists_rmLevelLift_sub_mem P he hN0 τ hy
  let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  have hdiff : rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω) - y ∈ (X.u τ).lattice := by
    rw [X.u_lattice τ, (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
    simpa [sub_add_sub_cancel] using add_mem
      (rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ ω) hω_sub
  have hexp : (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω)) = (X.u τ).expMap y :=
    sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff]; exact hdiff)
  have hsω : ht.pullSection (X.dualLevelSections ω) = (X.u τ).expMap y := by
    apply OverMorphism.ext; refine ht.isPullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    rw [ht.pullSection_comp]; have hσ := X.σ_at (ι_lvl ω) τ; rw [ht.pointEquiv_apply, hexp] at hσ
    exact congrArg CommaMorphism.left hσ
  obtain ⟨Φ, hΦ, -⟩ := hc_th.theta_law 1 ω
  exact exists_isTranslationLift_iff.mp ⟨Φ, by
    have h1 : (((1 : ℤ) • 𝟙 (X.fiber (X.ηU τ))) ≫ translation (ht.pullSection (X.dualLevelSections ω))).left =
        (translation ((X.u τ).expMap y)).left := by rw [one_zsmul, Category.id_comp, hsω]
    rwa [IsTranslationLift, ← h1]⟩

/-- Core algebraic fiber isogeny existence: given any `ℂ`-linear `𝓞_F`-equivariant map `F_lin`
between complex RM lattices whose pulled-back Riemann form satisfies
`q · E₂(F_lin u, F_lin v) = E₁(a · u, v)` for `q > 0` and totally positive `a ∈ 𝓞_F`, produces an
algebraic `𝓞_F`-linear homomorphism `φ : A₁ ⟶ A₂` realizing `F_lin` together with the exact Picard
relation `(4 * q) • φ^* [N₂] + 2 • [a^* N₁] + 2 • [N₁] = 2 • [(a + 1)^* N₁]`. -/
theorem exists_rm_fiber_isogeny_of_linear
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))]
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    (τ₁ τ₂ : HilbertHalfSpace F) (F_lin : RMComplexSpace F →L[ℂ] RMComplexSpace F)
    (hF_lat : ∀ l ∈ rmLattice P₁ τ₁, F_lin l ∈ rmLattice P₂ τ₂)
    (hF_smul : ∀ (d : 𝓞 F) (z : RMComplexSpace F), F_lin (rmIntAction d z) = rmIntAction d (F_lin z))
    {q : ℕ} (hq : q ≠ 0) {a : 𝓞 F} (ha_pos : NumberField.IsTotallyPositive (a : F))
    (h_riem : ∀ u v : RMComplexSpace F,
      (q : ℝ) * (rmAutomorphyForm e₂ (r₂ * r₂ * n₂) τ₂).riemannForm (F_lin u) (F_lin v) =
        (rmAutomorphyForm e₁ (r₁ * r₁ * n₁) τ₁).riemannForm (rmIntAction a u) v) :
    ∃ φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU τ₂),
      IsAdditive φ ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ = φ ≫ (d • 𝟙 (X₂.fiber (X₂.ηU τ₂)))) ∧
      (∀ z : RMComplexSpace F, (X₁.u τ₁).expMap z ≫ φ = (X₂.u τ₂).expMap (F_lin z)) ∧
      (4 * q) • ((X₂.fiberBundle (X₂.ηU τ₂)).picClass.pull φ.left) +
        2 • ((X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left) +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass =
        2 • ((X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull
          ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left) := by
  let A₁ := X₁.fiber (X₁.ηU τ₁); let A₂ := X₂.fiber (X₂.ηU τ₂)
  let N₁ := X₁.fiberBundle (X₁.ηU τ₁); let N₂ := X₂.fiberBundle (X₂.ηU τ₂)
  let u₁ := X₁.u τ₁; let u₂ := X₂.u τ₂
  let B₁ : ThetaTori.LatticeForm u₁.lattice := rmAutomorphyForm e₁ (r₁ * r₁ * n₁) τ₁
  let B₂ : ThetaTori.LatticeForm u₂.lattice := rmAutomorphyForm e₂ (r₂ * r₂ * n₂) τ₂
  let χ₁ := rmMultiplier e₁ (r₁ * r₁ * n₁) τ₁; let χ₂ := rmMultiplier e₂ (r₂ * r₂ * n₂) τ₂
  have hN1_0 : r₁ * r₁ * n₁ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁.pos.ne' hr₁.pos.ne') hn₁.pos.ne'
  have hEmb₁ : N₁.IsProjEmbedding A₁.hom :=
    X₁.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (X₁.ηU τ₁)).isPullback
  have hEmb₂ : N₂.IsProjEmbedding A₂.hom :=
    X₂.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).isPullback
  have hPar₁ : N₁.picClass.ParallelogramLaw := by
    have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X₁.A_U) (X₁.ηU τ₁)
    simp [Pic.ParallelogramLaw, N₁, ↓ht.atPoint_picClass_pull, X₁.parallelogram _]
  have hPar₂ : N₂.picClass.ParallelogramLaw := by
    have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU τ₂)
    simp [Pic.ParallelogramLaw, N₂, ↓ht.atPoint_picClass_pull, X₂.parallelogram _]
  have ha1_ne : a + 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos : 0 < realEmb w (a : F) :=
      NumberField.isTotallyPositive_iff.mp ha_pos w (IsTotallyReal.isReal w)
    have hsum : realEmb w ((a + 1 : 𝓞 F) : F) = 0 := by rw [h0]; simp
    simp only [map_add, map_one] at hsum; linarith
  have h_u1_lat (d : 𝓞 F) (l : RMComplexSpace F) (hl : l ∈ u₁.lattice) :
      rmIntAction d l ∈ u₁.lattice := by
    rw [X₁.u_lattice τ₁] at hl ⊢; exact rmIntAction_mem_rmLattice P₁ τ₁ d hl
  have h_u1_smul (d : 𝓞 F) (z : RMComplexSpace F) :
      atGeneric u₁.expMap (rmIntAction d z) = atGeneric u₁.expMap z ≫ (d • 𝟙 A₁).left := by
    change ((X₁.u τ₁).expMap (rmIntAction d z)).left = ((X₁.u τ₁).expMap z).left ≫ (d • 𝟙 A₁).left
    rw [X₁.u_smul τ₁ d z, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
  let N_dom := (N₁.pull ((a + 1) • 𝟙 A₁).left).pow 2
  let B_dom : ThetaTori.LatticeForm u₁.lattice := 2 • B₁.pullForm (rmIntAction (a + 1))
  let χ_dom : RMComplexSpace F → ℂ := (χ₁ ∘ rmIntAction (a + 1)) ^ 2
  have h_dom_theta : HasThetaCoords u₁.lattice (atGeneric u₁.expMap) N_dom B_dom χ_dom
      (fun z p ↦ ∏ k : Fin 2, flip (rmLevelThetaCoord P₁ e₁ n₁ r₁ τ₁) (rmIntAction (a + 1) z) (p k)) :=
    ((X₁.u_theta τ₁).pull (rmIntAction (a + 1)) (h_u1_smul (a + 1)) (h_u1_lat (a + 1))).pow 2
  have : IsPosRiemann B_dom := ⟨fun u hu ↦ by
    have hpos₁ : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann he₁.2.1 hN1_0 τ₁
    have hne : rmIntAction (a + 1) u ≠ 0 := fun h0 ↦
      hu (rmIntAction_injective ha1_ne (by simpa using h0))
    have hI : rmIntAction (a + 1) (Complex.I • u) = Complex.I • rmIntAction (a + 1) u := map_smul _ _ _
    change 0 < (RealComplexForm.riemannForm (2 • B₁.pullForm (rmIntAction (a + 1)))) u (Complex.I • u)
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, riemannForm_pullForm, hI, nsmul_eq_mul]
    exact mul_pos two_pos (hpos₁.riemannForm_pos _ hne)⟩
  let s' : RMComplexSpace F →+ (𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁ ⊗ A₂) :=
    AddMonoidHom.mk' (fun z ↦ lift (u₁.expMap z) (u₂.expMap (F_lin z))) fun x y ↦ by
      ext1 <;> simp [map_add, add_comp]
  have hs' : ∀ l ∈ u₁.lattice, s' l = 0 := fun l hl ↦ by
    have hl2 : F_lin l ∈ u₂.lattice := (X₂.u_lattice τ₂).symm ▸ hF_lat l (X₁.u_lattice τ₁ ▸ hl)
    ext1 <;> simp [s', (u₁.eq_zero_iff l).1 hl, (u₂.eq_zero_iff (F_lin l)).1 hl2]
  let N_base := (N₁.pow 2).mul ((N₁.pull (a • 𝟙 A₁).left).pow 2)
  have hN_base : N_base.IsProjEmbedding A₁.hom :=
    isProjEmbedding_mul_isLinearSystem (hEmb₁.pow two_ne_zero)
      (LineBundle.IsLinearSystem.pi fun _ : Fin 2 ↦ hEmb₁.isLinearSystem.pull _)
  let Q := ((N₂.pow (4 * q)).pull (snd A₁ A₂).left).mul (N_base.pull (fst A₁ A₂).left)
  have hQ : Q.IsProjEmbedding (A₁ ⊗ A₂).hom := by
    have h_snd : ((N₂.pow (4 * q)).pull (snd A₁ A₂).left).IsProjEmbedding (fst A₁ A₂).left :=
      (hEmb₂.pow (mul_ne_zero (by norm_num) hq)).of_isPullback (.flip (.of_hasPullback _ _))
    simpa [Q] using h_snd.mul hN_base
  have hF_u2 (l : RMComplexSpace F) (hl : l ∈ u₁.lattice) : F_lin l ∈ u₂.lattice :=
    (X₂.u_lattice τ₂).symm ▸ hF_lat l (X₁.u_lattice τ₁ ▸ hl)
  have hQ_left := ((X₂.u_theta τ₂).pow (4 * q)).pull (e' := atGeneric s') (f := (snd A₁ A₂).left)
    F_lin (fun z ↦ by
      dsimp only [s', u₂]
      rw [atGeneric_eq, atGeneric_eq, AddMonoidHom.mk'_apply, ← Over.comp_left, lift_snd]) hF_u2
  have hQ_right := (((X₁.u_theta τ₁).pow 2).mul
    (((X₁.u_theta τ₁).pull (rmIntAction a) (h_u1_smul a) (h_u1_lat a)).pow 2)).pull
    (e' := atGeneric s') (f := (fst A₁ A₂).left) (1 : RMComplexSpace F →L[ℂ] RMComplexSpace F)
    (fun z ↦ by
      dsimp only [s', u₁]
      rw [atGeneric_eq, atGeneric_eq, AddMonoidHom.mk'_apply, ← Over.comp_left, lift_fst]; rfl)
    fun _ h ↦ h
  have hQ_raw := hQ_left.mul hQ_right
  have hQ_riem :
      RealComplexForm.riemannForm (RealComplexForm.pullForm F_lin ((4 * q) • B₂) +
        RealComplexForm.pullForm (1 : RMComplexSpace F →L[ℂ] RMComplexSpace F)
          (2 • B₁ + 2 • B₁.pullForm (rmIntAction a))) =
        B_dom.riemannForm := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    have hmul : (4 : ℝ) * (q : ℝ) * B₂.riemannForm (F_lin u) (F_lin v) =
        4 * B₁.riemannForm (rmIntAction a u) v := by rw [mul_assoc, h_riem u v]
    have h_a1 (x : RMComplexSpace F) : rmIntAction (a + 1) x = rmIntAction a x + x := by
      ext w; simp [rmIntAction, map_add, add_mul]
    have h_adj : B₁.riemannForm (rmIntAction a u) v = B₁.riemannForm u (rmIntAction a v) :=
      rmAutomorphyForm_riemannForm_rmIntAction_adj e₁ (r₁ * r₁ * n₁) τ₁ a u v
    dsimp only [B_dom]
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, riemannForm_pullForm,
      one_apply_eq_self, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hmul, h_a1, h_adj]
    ring
  have hQ_char : ∀ l ∈ u₁.lattice,
      (((χ₂ ^ (4 * q)) ∘ F_lin *
        ((χ₁ ^ 2 * (χ₁ ∘ rmIntAction a) ^ 2) ∘
          (1 : RMComplexSpace F →L[ℂ] RMComplexSpace F)) : RMComplexSpace F → ℂ)) l =
        χ_dom l := fun l hl ↦ by
    have hl1 : l ∈ rmLattice P₁ τ₁ := X₁.u_lattice τ₁ ▸ hl
    have h1 : χ₁ l ^ 2 = 1 := rmMultiplier_sq_eq_one P₁ he₁.1 (r₁ * r₁ * n₁) τ₁ l hl1
    have h1a : χ₁ (rmIntAction a l) ^ 2 = 1 :=
      rmMultiplier_sq_eq_one P₁ he₁.1 (r₁ * r₁ * n₁) τ₁ _ (rmIntAction_mem_rmLattice P₁ τ₁ a hl1)
    have h1a1 : χ₁ (rmIntAction (a + 1) l) ^ 2 = 1 :=
      rmMultiplier_sq_eq_one P₁ he₁.1 (r₁ * r₁ * n₁) τ₁ _
        (rmIntAction_mem_rmLattice P₁ τ₁ (a + 1) hl1)
    have h2 : χ₂ (F_lin l) ^ 2 = 1 :=
      rmMultiplier_sq_eq_one P₂ he₂.1 (r₂ * r₂ * n₂) τ₂ _ (hF_lat l hl1)
    have h2pow : χ₂ (F_lin l) ^ (4 * q) = 1 := by
      rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, h2, one_pow]
    simp [χ_dom, h1, h1a, h1a1, h2pow]
  obtain ⟨fQ, hfQ⟩ : ∃ fQ, HasThetaCoords u₁.lattice (atGeneric s') Q B_dom χ_dom fQ :=
    ⟨_, hQ_raw.isLinearSystem, h_dom_theta.isAppellHumbert,
      fun j ↦ hQ_raw.isAppellHumbert.exp_mul_mem_thetaSpace h_dom_theta.isAppellHumbert
        hQ_riem hQ_char (hQ_raw.mem_thetaSpace j),
      fun w ↦ (hQ_raw.hasFieldCoords w).smul (by simp)⟩
  let c_a : 𝓞 F := 2 * (a + 1) ^ 2
  have hca_ne : c_a ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha1_ne)
  obtain ⟨N_ca, c_a', hNca0, hca_mul⟩ := exists_nat_dvd_of_ne_zero hca_ne
  let d₁ : ℕ := Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))
  let n_tors : ℕ := d₁ * N_ca
  have hd1_ne : d₁ ≠ 0 := by
    have : Nonempty (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) := ⟨0⟩
    exact Nat.card_pos.ne'
  have hntors_ne : n_tors ≠ 0 := mul_ne_zero hd1_ne hNca0
  have h_dual_mem (b : RMComplexSpace F) (hb : b ∈ B_dom.dualLattice) :
      rmIntAction c_a b ∈ rmDualLattice P₁ e₁ (r₁ * r₁ * n₁) τ₁ := by
    intro l hl
    obtain ⟨k, hk⟩ := hb l (X₁.u_lattice τ₁ ▸ hl)
    refine ⟨k, ?_⟩
    rw [← hk]
    change (rmAutomorphyForm e₁ (r₁ * r₁ * n₁) τ₁).riemannForm
        (rmIntAction (2 * (a + 1) ^ 2) b) l =
      (RealComplexForm.riemannForm (2 • B₁.pullForm (rmIntAction (a + 1)))) b l
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, riemannForm_pullForm, nsmul_eq_mul,
      sq, rmIntAction_mul, rmIntAction_mul, show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) from rfl,
      rmIntAction_natCast 2, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
      rmAutomorphyForm_riemannForm_rmIntAction_adj e₁ (r₁ * r₁ * n₁) τ₁ (a + 1)]
  have h_tors_lift : ∀ b ∈ B_dom.dualLattice,
      n_tors • b ∈ u₁.lattice ∧ ∃ Φ : Module.End ℂ (N_dom.H0 ℂ),
        IsTranslationLift N_dom (u₁.expMap b) Φ := by
    intro b hb
    have hca_b := h_dual_mem b hb
    refine ⟨?_, ?_⟩
    · have hNca_b : N_ca • b ∈ rmDualLattice P₁ e₁ (r₁ * r₁ * n₁) τ₁ := by
        intro l hl
        have h_eq : N_ca • b = rmIntAction c_a' (rmIntAction c_a b) := by
          rw [← rmIntAction_mul, hca_mul, rmIntAction_natCast]
        rw [h_eq, rmAutomorphyForm_riemannForm_rmIntAction_adj]
        exact hca_b _ (rmIntAction_mem_rmLattice P₁ τ₁ c_a' hl)
      rw [X₁.u_lattice τ₁, show n_tors = N_ca * d₁ from mul_comm d₁ N_ca, mul_nsmul]
      exact card_rmLevelIndex_nsmul_mem_rmLattice P₁ he₁ hN1_0 τ₁ hNca_b
    · rw [exists_isTranslationLift_iff]
      have h_pair : N_dom.picClass.pairing (toUnit A₁ ≫ u₁.expMap b) (𝟙 A₁) =
          N₁.picClass.pairing (toUnit A₁ ≫ u₁.expMap (rmIntAction c_a b)) (𝟙 A₁) := by
        have hNdom : N_dom.picClass = 2 • N₁.picClass.pull ((a + 1) • 𝟙 A₁).left := by simp [N_dom]
        have h2p : (2 • N₁.picClass.pull ((a + 1) • 𝟙 A₁).left).pairing
              (toUnit A₁ ≫ u₁.expMap b) (𝟙 A₁) =
            2 • (N₁.picClass.pull ((a + 1) • 𝟙 A₁).left).pairing
              (toUnit A₁ ≫ u₁.expMap b) (𝟙 A₁) := by
          simp [Pic.pairing, Pic.atPoint, smul_sub, smul_add]
        rw [hNdom, h2p, Variety.pairing_comp, ModuleObj.comp_smul, Category.comp_id,
          Category.id_comp,
          ← two_nsmul_rm_fiberBundle_pairing_smul_comm (hr3 := hr3₁) hpad₁ hT₁ X₁ (X₁.ηU τ₁)
            (a + 1),
          ← hPar₁.pairing_nsmul_left, ← Nat.cast_smul_eq_nsmul (𝓞 F) 2]
        congr 1
        rw [smul_smul, smul_smul, show ((2 : ℕ) : 𝓞 F) * (a + 1) * (a + 1) = c_a by
          simp [c_a, sq, mul_assoc], ← ModuleObj.comp_smul, ← X₁.u_smul τ₁ c_a b]
      rw [h_pair]
      exact rm_fiberBundle_pairing_dualLattice_eq_zero hT₁ X₁ τ₁ hca_b
  let N_dom' := N_dom.pull (fst A₁ A₂).left
  let ν : (A₁ ⊗ A₂).left ⟶ (A₁ ⊗ A₂).left := (n_tors • 𝟙 (A₁ ⊗ A₂)).left
  have h_pull_d (d : 𝓞 F) :
      Pic.pull (n_tors • 𝟙 A₁).left (N₁.picClass.pull (d • 𝟙 A₁).left) =
        n_tors ^ 2 • N₁.picClass.pull (d • 𝟙 A₁).left := by
    have hcomm : (n_tors • 𝟙 A₁) ≫ (d • 𝟙 A₁) = (d • 𝟙 A₁) ≫ (n_tors • 𝟙 A₁) := by
      rw [ModuleObj.comp_smul, Category.comp_id, comp_nsmul, Category.comp_id, smul_comm]
    rw [← Pic.pull_comp, ← Over.comp_left, hcomm, Over.comp_left, Pic.pull_comp,
      pull_nsmul_eq_sq_smul hPar₁ n_tors, map_nsmul]
  have h_cls :
      ((N_dom'.pull ν).mul (Q.pow (n_tors ^ 2))).picClass =
        ((Q.pull ν).mul (N_dom'.pow (n_tors ^ 2))).picClass := by
    have hN1_sq : (N₁.picClass.pull (n_tors • 𝟙 A₁).left).pull (fst A₁ A₂).left =
        n_tors ^ 2 • N₁.picClass.pull (fst A₁ A₂).left := by rw [pull_nsmul_eq_sq_smul hPar₁ n_tors, map_nsmul]
    have hN1a_sq : ((N₁.picClass.pull (a • 𝟙 A₁).left).pull (n_tors • 𝟙 A₁).left).pull (fst A₁ A₂).left =
        n_tors ^ 2 • (N₁.picClass.pull (a • 𝟙 A₁).left).pull (fst A₁ A₂).left := by rw [h_pull_d a, map_nsmul]
    have hN1a1_sq : ((N₁.picClass.pull ((a + 1) • 𝟙 A₁).left).pull (n_tors • 𝟙 A₁).left).pull (fst A₁ A₂).left =
        n_tors ^ 2 • (N₁.picClass.pull ((a + 1) • 𝟙 A₁).left).pull (fst A₁ A₂).left := by rw [h_pull_d (a + 1), map_nsmul]
    have hN2_sq : (N₂.picClass.pull (n_tors • 𝟙 A₂).left).pull (snd A₁ A₂).left =
        n_tors ^ 2 • N₂.picClass.pull (snd A₁ A₂).left := by rw [pull_nsmul_eq_sq_smul hPar₂ n_tors, map_nsmul]
    have hfst : ν ≫ (fst A₁ A₂).left = (fst A₁ A₂).left ≫ (n_tors • 𝟙 A₁).left := by
      rw [← Over.comp_left, ← Over.comp_left]; congr 1; rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
    have hsnd : ν ≫ (snd A₁ A₂).left = (snd A₁ A₂).left ≫ (n_tors • 𝟙 A₂).left := by
      rw [← Over.comp_left, ← Over.comp_left]; congr 1; rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
    have hpull_fst (c : Pic A₁.left) :
        (c.pull (fst A₁ A₂).left).pull ν = (c.pull (n_tors • 𝟙 A₁).left).pull (fst A₁ A₂).left := by
      rw [← Pic.pull_comp, hfst, Pic.pull_comp]
    have hpull_snd (c : Pic A₂.left) :
        (c.pull (snd A₁ A₂).left).pull ν = (c.pull (n_tors • 𝟙 A₂).left).pull (snd A₁ A₂).left := by
      rw [← Pic.pull_comp, hsnd, Pic.pull_comp]
    simp only [Q, N_base, N_dom', N_dom, LineBundle.picClass_mul, picClass_pow,
      ← Pic.pull_picClass, map_add, map_nsmul, hpull_fst, hpull_snd, hN1_sq, hN1a_sq, hN1a1_sq,
      hN2_sq]
    module
  obtain ⟨e, he, he_cls, he_fst⟩ :=
    exists_section_of_hasThetaCoords u₁ h_dom_theta hs' (Nat.cast_ne_zero.mpr hntors_ne).isUnit
      h_tors_lift hQ (fst A₁ A₂) rfl (fun z ↦ by dsimp only [s']; exact lift_fst _ _) hfQ rfl h_cls
  let φ : A₁ ⟶ A₂ := e ≫ snd A₁ A₂
  have hφ_exp (z : RMComplexSpace F) : u₁.expMap z ≫ φ = u₂.expMap (F_lin z) := by
    simp [φ, reassoc_of% he, s']
  have hunit {X : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_add : IsAdditive φ := by
    have : Smooth (A₁ ⊗ A₁).hom := by rw [tensorObj_hom]; infer_instance
    refine isAdditive_of_universal ((isSeparatingFamily_atGeneric_of_surjective
      (homEquivToProd.symm.surjective.comp (u₁.surjective.prodMap u₁.surjective))).hom_ext ?_)
    rintro ⟨z₁, z₂⟩
    have hpt : (toUnit (Over.mk ValuativeArc.genericPt) ≫
        (homEquivToProd.symm ∘ Prod.map u₁.expMap u₁.expMap) (z₁, z₂)) =
        lift (u₁.expMap z₁) (u₁.expMap z₂) := by
      ext1 <;> simp [hunit]
    rw [hpt, ← Category.assoc, comp_add, comp_add, lift_fst, lift_snd, ← map_add, hφ_exp,
      ← Category.assoc _ (fst A₁ A₁), lift_fst, ← Category.assoc _ (snd A₁ A₁), lift_snd,
      hφ_exp, hφ_exp, map_add, map_add]
  have hφ_lin (d : 𝓞 F) : (d • 𝟙 A₁) ≫ φ = φ ≫ (d • 𝟙 A₂) := by
    refine (isSeparatingFamily_atGeneric_of_surjective u₁.surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    calc u₁.expMap z ≫ (d • 𝟙 A₁) ≫ φ
        = (u₁.expMap z ≫ (d • 𝟙 A₁)) ≫ φ := (Category.assoc ..).symm
      _ = u₂.expMap (F_lin (rmIntAction d z)) := by
          rw [ModuleObj.comp_smul, Category.comp_id, ← X₁.u_smul τ₁ d z, hφ_exp]
      _ = (u₁.expMap z ≫ φ) ≫ (d • 𝟙 A₂) := by
          rw [hF_smul, X₂.u_smul τ₂ d (F_lin z), ← hφ_exp, ModuleObj.comp_smul, Category.comp_id]
      _ = u₁.expMap z ≫ φ ≫ (d • 𝟙 A₂) := Category.assoc ..
  have hφ_pic :
      (4 * q) • (N₂.picClass.pull φ.left) + 2 • (N₁.picClass.pull (a • 𝟙 A₁).left) +
        2 • N₁.picClass = 2 • (N₁.picClass.pull ((a + 1) • 𝟙 A₁).left) := by
    have h1 := he_cls
    simp only [Q, N_base, N_dom, ← Pic.pull_picClass, LineBundle.picClass_mul, picClass_pow,
      map_add, map_nsmul, ← Pic.pull_comp, ← Over.comp_left, ← Category.assoc, he_fst,
      Category.id_comp, Over.id_left, Pic.pull_id] at h1
    rw [show (e ≫ snd A₁ A₂).left = φ.left from rfl] at h1
    rw [← h1]; abel
  exact ⟨φ, hφ_add, hφ_lin, hφ_exp, hφ_pic⟩

end FiberIsogeny

end Lib.HilbertModularForms.Silliman.ConstTerm
