module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplitAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplitIdemp
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.RingTheory.Coherent.Basic

/-!
# Rank-1 Property of Torsor Eigenbundles

Proves `rank_torsorEigenbundle`: every eigenbundle `ℒ_χ` in the decomposition
`[2^s]_* 𝒪_{A'} ≅ ⨁_χ ℒ_χ` has constant rank `1`, via Chinese Remainder Theorem on the `|G|`
distinct `Ω`-points of `[2^s]⁻¹(a₀)` and connectedness of `A'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite Polynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory MonObj TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Every torsor eigenbundle `ℒ_χ` has constant rank `1` on `A'`.** -/
theorem rank_torsorEigenbundle {S' : Scheme.{0}} [ConnectedSpace S']
    (A' : AbelianScheme S') [IsCommMonObj A'.toOver] {g ℓ s : ℕ}
    [SmoothOfRelativeDimension g A'.toOver.hom]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    {Ω : Type} [Field Ω] (x' : Spec (.of Ω) ⟶ S')
    (hinj : Function.Injective (fun y : torsionSections A' (ℓ ^ s) ↦ x' ≫ y.1.left))
    (χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ) (a : A'.toScheme) :
    letI : Nontrivial Γ(S', ⊤) := nontrivial_globalSections_of_nonempty S'
    (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ).rank a = 1 := by
  classical
  have : Nontrivial Γ(S', ⊤) := nontrivial_globalSections_of_nonempty S'
  have : ConnectedSpace A'.toScheme := connectedSpace_abelianScheme A'
  let G := torsionSections A' (ℓ ^ s)
  let f := (mulByOver A' (ℓ ^ s)).left
  have hℓs : IsUnit ((ℓ ^ s : ℕ) : Γ(S', ⊤)) := by push_cast; exact hℓu.pow s
  have : IsFinite f := isFinite_mulByOver A' hℓs
  have : Flat f := flat_mulByOver A' hℓs
  have : LocallyOfFinitePresentation f := by have := etale_mulByOver A' hℓs; infer_instance
  let ℰ_flf : FiniteLocallyFreeSheaf A'.toScheme :=
    (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf A'.toScheme))
  let a0_hom : Spec (.of Ω) ⟶ A'.toScheme := x' ≫ A'.zeroSection
  let a0 : A'.toScheme := a0_hom.base default
  obtain ⟨U, hU, ha0U, -⟩ := exists_isAffineOpen_mem_and_subset (x := a0) (U := ⊤) trivial
  let V : A'.toScheme.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let R : Type := Γ(A'.toScheme, U)
  let B : Type := Γ(A'.toScheme, V)
  let _ : Algebra R B := (f.app U).hom.toAlgebra
  let ev0 : R →+* Ω := evalOnOpen U a0_hom ha0U
  let _ : Algebra R Ω := ev0.toAlgebra
  have hpy_f (y : G) : (x' ≫ y.1.left) ≫ f = a0_hom := by
    have hy : y.1 ≫ mulByOver A' (ℓ ^ s) = CartesianMonoidalCategory.toUnit _ ≫ η[A'.toOver] := by
      let _ : GrpObj A'.toOver := A'.grpObj
      rw [mulByOver, MonObj.comp_pow, Category.comp_id]; exact y.2
    have hyl : y.1.left ≫ f = A'.zeroSection := by
      refine ((Over.comp_left (f := y.1) (g := mulByOver A' (ℓ ^ s))).symm.trans
        (congrArg Over.Hom.left hy)).trans ?_
      rw [CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _) (𝟙 _),
        Category.id_comp]
    rw [Category.assoc, hyl]
  have hpyV (y : G) : (x' ≫ y.1.left).base default ∈ V := by
    change f.base ((x' ≫ y.1.left).base default) ∈ U
    exact (congrArg (fun φ : Spec (.of Ω) ⟶ A'.toScheme ↦ φ.base default) (hpy_f y)).symm ▸ ha0U
  let ev (y : G) : B →+* Ω := evalOnOpen V (x' ≫ y.1.left) (hpyV y)
  have hev_comp (y : G) : (ev y).comp (algebraMap R B) = ev0 := by
    refine (evalOnOpen_comp f U (x' ≫ y.1.left) (hpyV y)).trans ?_
    change evalOnOpen U ((x' ≫ y.1.left) ≫ f) _ = evalOnOpen U a0_hom ha0U
    congr 1; exact hpy_f y
  let evAlg (y : G) : B →ₐ[R] Ω := { ev y with commutes' := fun r ↦ RingHom.congr_fun (hev_comp y) r }
  let ev' (y : G) : (Ω ⊗[R] B) →ₐ[Ω] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) (evAlg y) (fun _ _ ↦ Commute.all _ _)
  let EV : (Ω ⊗[R] B) →ₐ[Ω] (G → Ω) := AlgHom.pi ev'
  have hEV_surj : Function.Surjective EV := by
    let m (y : G) : Ideal (Ω ⊗[R] B) := RingHom.ker (ev' y).toRingHom
    have hmax (y : G) : (m y).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨c ⊗ₜ[R] 1, by simp [ev']⟩
    have hne : Pairwise fun y₁ y₂ ↦ m y₁ ≠ m y₂ := fun y₁ y₂ hneq heq ↦ hneq <| by
      have hev'_eq : ev' y₁ = ev' y₂ := AlgHom.ext fun t ↦ by
        have hmem : t - algebraMap Ω (Ω ⊗[R] B) (ev' y₁ t) ∈ m y₁ := by
          simp [m, RingHom.mem_ker, ev', Algebra.TensorProduct.algebraMap_apply]
        rw [heq] at hmem
        have h0 : ev' y₂ t - ev' y₁ t = 0 := by
          simpa [m, RingHom.mem_ker, ev', Algebra.TensorProduct.algebraMap_apply] using hmem
        exact (sub_eq_zero.mp h0).symm
      have hev_eq : ev y₁ = ev y₂ := by
        ext b; simpa [ev', evAlg] using AlgHom.congr_fun hev'_eq (1 ⊗ₜ[R] b)
      have hp_eq : x' ≫ y₁.1.left = x' ≫ y₂.1.left := by
        rw [evalOnOpen_eq_fromSpec hV (x' ≫ y₁.1.left) (hpyV y₁),
          evalOnOpen_eq_fromSpec hV (x' ≫ y₂.1.left) (hpyV y₂)]
        congr 2; exact CommRingCat.hom_ext hev_eq
      exact hinj hp_eq
    have hcop : Pairwise fun y₁ y₂ ↦ IsCoprime (m y₁) (m y₂) := fun y₁ y₂ hneq ↦
      Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne (hmax y₁) (hmax y₂) (hne hneq))
    intro v
    let q := Ideal.quotientInfRingEquivPiQuotient m hcop
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective
      (q.symm fun y ↦ Ideal.Quotient.mk (m y) (v y ⊗ₜ[R] 1))
    refine ⟨t, funext fun y ↦ ?_⟩
    have hqy := congrFun (q.apply_symm_apply fun y ↦ Ideal.Quotient.mk (m y) (v y ⊗ₜ[R] 1)) y
    rw [← ht] at hqy
    have hmem : t - v y ⊗ₜ[R] 1 ∈ m y := Ideal.Quotient.eq.mp hqy
    have h0 : ev' y t - v y = 0 := by simpa [m, RingHom.mem_ker, ev'] using hmem
    exact sub_eq_zero.mp h0
  let ℰ := (Scheme.Modules.pushforward f).obj (𝟙_ A'.toScheme.Modules)
  have hℰ_eq : ℰ_flf.obj = ℰ :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj f (𝟙_ (FiniteLocallyFreeSheaf A'.toScheme))
  let toRLinear {M N : A'.toScheme.Modules} (φ : M ⟶ N) : Γ(M, U) →ₗ[R] Γ(N, U) :=
    { toFun := (φ.val.app (op U)).hom
      map_add' := (φ.val.app (op U)).hom.map_add
      map_smul' := fun r x ↦ (φ.val.app (op U)).hom.map_smul r x }
  let toBLinear (φ : ℰ ⟶ ℰ) : B →ₗ[R] B := toRLinear φ
  let eB : Γ(ℰ_flf.obj, U) ≃ₗ[R] B :=
    LinearEquiv.ofLinearMap (toRLinear (eqToIso hℰ_eq).hom) (toRLinear (eqToIso hℰ_eq).inv)
      (by ext x; exact ConcreteCategory.congr_hom (congrArg (fun ψ : ℰ ⟶ ℰ ↦ ψ.val.app (op U))
        (eqToIso hℰ_eq).inv_hom_id) x)
      (by ext x; exact ConcreteCategory.congr_hom (congrArg (fun ψ : ℰ_flf.obj ⟶ ℰ_flf.obj ↦
        ψ.val.app (op U)) (eqToIso hℰ_eq).hom_inv_id) x)
  have hfin_B : Module.Finite R B := by
    have : Module.Finite R Γ(ℰ_flf.obj, U) :=
      ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen ℰ_flf.obj).mp
        ℰ_flf.property U hU).1
    exact Module.Finite.equiv eB
  have : FiniteDimensional Ω (Ω ⊗[R] B) := inferInstance
  have hdim_eq : Module.finrank Ω (Ω ⊗[R] B) = Module.finrank Ω (G → Ω) := by
    have h1 : Module.finrank Ω (Ω ⊗[R] B) = ℰ_flf.rank a0 := by
      rw [← (LinearEquiv.baseChange R Ω Γ(ℰ_flf.obj, U) B eB).finrank_eq]
      exact finrank_baseChange_sections_eq_rank ℰ_flf hU a0_hom ha0U
    have h2' : ℰ_flf.rank a0 = f.finrank a0 :=
      FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f a0
    rw [h1, h2', finrank_mulByOver (g := g) A' hℓs a0, ← hGcard, Module.finrank_pi]
  have hEV_bij : Function.Bijective EV.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hEV_surj, hEV_surj⟩
  let EV_eq : (Ω ⊗[R] B) ≃ₗ[Ω] (G → Ω) := LinearEquiv.ofBijective EV.toLinearMap hEV_bij
  have hpy_tr (y w : G) : (x' ≫ y.1.left) ≫ (translateOver A' w.1).left = x' ≫ (y * w).1.left := by
    have h1 : y.1 ≫ translateOver A' w.1 = (y * w).1 := by
      rw [translateOver, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
        CartesianMonoidalCategory.toUnit_unique (y.1 ≫ _) (𝟙 (𝟙_ (Over S'))), Category.id_comp]
      rfl
    rw [Category.assoc, ← Over.comp_left, h1]
  have hEV_act (w : G) (t : Ω ⊗[R] B) (y : G) :
      EV (LinearMap.baseChange Ω (toBLinear (torsorAction A' (ℓ ^ s) w)) t) y = EV t (y * w) := by
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
    | tmul c b =>
      rw [LinearMap.baseChange_tmul]
      simp only [EV, AlgHom.pi_apply, ev', Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
        evAlg, AlgHom.coe_mk]
      congr 1
      let tw := (translateOver A' w.1).left
      have hpre : tw ⁻¹ᵁ V = V := by rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver]
      have hnat := (x' ≫ y.1.left).naturality (eqToHom hpre.symm).op
      have hmor : tw.app V ≫ A'.toScheme.presheaf.map (eqToHom hpre.symm).op ≫
          (x' ≫ y.1.left).app V ≫ (Spec (.of Ω)).presheaf.map
            (eqToHom (eq_top_iff.mpr fun z _ ↦ by
              rw [Subsingleton.elim z default]; exact hpyV y : (x' ≫ y.1.left) ⁻¹ᵁ V = ⊤).symm).op ≫
          (Scheme.ΓSpecIso (.of Ω)).hom =
          ((x' ≫ y.1.left) ≫ tw).app V ≫ (Spec (.of Ω)).presheaf.map
            (eqToHom (eq_top_iff.mpr fun z _ ↦ by
              rw [Subsingleton.elim z default]; rw [hpy_tr]; exact hpyV (y * w) :
              ((x' ≫ y.1.left) ≫ tw) ⁻¹ᵁ V = ⊤).symm).op ≫
          (Scheme.ΓSpecIso (.of Ω)).hom := by
        rw [← Category.assoc (A'.toScheme.presheaf.map _), hnat, Category.assoc]
        refine Eq.trans ?_ (Category.assoc (tw.app V) ((x' ≫ y.1.left).app (tw ⁻¹ᵁ V)) _).symm
        refine congrArg (tw.app V ≫ ·) (congrArg ((x' ≫ y.1.left).app (tw ⁻¹ᵁ V) ≫ ·) ?_)
        rw [← Category.assoc ((Spec (.of Ω)).presheaf.map _), ← (Spec (.of Ω)).presheaf.map_comp]
        exact congrArg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
          (congrArg (Spec (.of Ω)).presheaf.map (Subsingleton.elim _ _))
      have hres := ConcreteCategory.congr_hom hmor b
      change ev y (((torsorAction A' (ℓ ^ s) w).val.app (op U)) b) = ev (y * w) b
      rw [torsorAction_app A' (ℓ ^ s) w U b]
      refine hres.trans ?_
      change evalOnOpen V ((x' ≫ y.1.left) ≫ tw) (by rw [hpy_tr]; exact hpyV (y * w)) b =
        evalOnOpen V (x' ≫ (y * w).1.left) (hpyV (y * w)) b
      congr 2; exact hpy_tr y w
  let evS : Γ(S', ⊤) →+* Ω := (x'.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom
  have hev0_top (c : Γ(S', ⊤)) :
      ev0 (A'.toScheme.presheaf.map U.leTop.op (A'.toOver.hom.appTop c)) = evS c := by
    have hnat := a0_hom.naturality U.leTop.op
    have htop : a0_hom ⁻¹ᵁ U = ⊤ :=
      eq_top_iff.mpr fun z _ ↦ by rw [Subsingleton.elim z default]; exact ha0U
    have hmor : A'.toOver.hom.appTop ≫ A'.toScheme.presheaf.map U.leTop.op ≫ a0_hom.app U ≫
        (Spec (.of Ω)).presheaf.map (eqToHom htop.symm).op ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
        x'.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom := by
      rw [← Category.assoc (A'.toScheme.presheaf.map _), hnat, Category.assoc,
        ← Category.assoc A'.toOver.hom.appTop]
      change (A'.toOver.hom.appTop ≫ a0_hom.appTop) ≫ _ = _
      rw [← Scheme.Hom.comp_appTop,
        show a0_hom ≫ A'.toOver.hom = x' by
          dsimp only [a0_hom]; rw [Category.assoc, A'.zeroSection_comp_toOver_hom, Category.comp_id],
        ← Category.assoc ((Spec (.of Ω)).presheaf.map _), ← (Spec (.of Ω)).presheaf.map_comp]
      exact congrArg (x'.appTop ≫ ·)
        ((congrArg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
          ((congrArg (Spec (.of Ω)).presheaf.map
            (Subsingleton.elim _ (𝟙 (op (⊤ : (Spec (.of Ω)).Opens))))).trans
            ((Spec (.of Ω)).presheaf.map_id _))).trans (Category.id_comp _))
    exact ConcreteCategory.congr_hom hmor c
  have hGu : IsUnit ((Fintype.card G : ℕ) : Γ(S', ⊤)) := by
    rw [hGcard]; push_cast; exact (hℓu.pow s).pow (2 * g)
  let invG : Γ(S', ⊤) := (hGu.unit⁻¹ : Γ(S', ⊤)ˣ)
  let e_base : (Ω ⊗[R] B) →ₗ[Ω] (Ω ⊗[R] B) :=
    LinearMap.baseChange Ω (toBLinear (torsorIdempotent A' ℓ s hℓu hGcard χ))
  let vχ : G → Ω := fun y ↦ evS ((χ y : Γ(S', ⊤)ˣ) : Γ(S', ⊤))
  have hEV_idem (t : Ω ⊗[R] B) :
      EV (e_base t) = (evS invG * ∑ u : G, evS ((χ u⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * EV t u) • vχ := by
    have hbase_smul (c : Γ(S', ⊤)) (φ : ℰ ⟶ ℰ) (z : Ω ⊗[R] B) :
        LinearMap.baseChange Ω (toBLinear (ℰ.globalSectionsSmul (A'.toOver.hom.appTop c) ≫ φ)) z =
        evS c • LinearMap.baseChange Ω (toBLinear φ) z := by
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
      | tmul k b =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        have hcomp : toBLinear (ℰ.globalSectionsSmul (A'.toOver.hom.appTop c) ≫ φ) b =
            (A'.toScheme.presheaf.map U.leTop.op (A'.toOver.hom.appTop c)) • toBLinear φ b := by
          change (φ.app U) ((ℰ.globalSectionsSmul (A'.toOver.hom.appTop c)).app U b) = _
          rw [globalSectionsSmul_app]; exact φ.app_smul _ b
        rw [hcomp, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          show A'.toScheme.presheaf.map U.leTop.op (A'.toOver.hom.appTop c) • k = evS c * k by
            rw [Algebra.smul_def]; exact congrArg (· * k) (hev0_top c),
          ← smul_eq_mul, TensorProduct.smul_tmul']
    have he_eq : e_base t = evS invG • ∑ w : G,
        evS ((χ w⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) •
          LinearMap.baseChange Ω (toBLinear (torsorAction A' (ℓ ^ s) w)) t := by
      change LinearMap.baseChange Ω (toBLinear (torsorIdempotent A' ℓ s hℓu hGcard χ)) t = _
      unfold torsorIdempotent
      rw [hbase_smul]
      congr 1
      have hsum_app (s0 : Finset G) (F : G → (ℰ ⟶ ℰ)) :
          LinearMap.baseChange Ω (toBLinear (∑ w ∈ s0, F w)) t =
          ∑ w ∈ s0, LinearMap.baseChange Ω (toBLinear (F w)) t := by
        induction s0 using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          change LinearMap.baseChange Ω (0 : B →ₗ[R] B) t = 0
          simp
        | insert a u ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have hadd : toBLinear (F a + ∑ w ∈ u, F w) = toBLinear (F a) + toBLinear (∑ w ∈ u, F w) :=
            rfl
          rw [hadd, LinearMap.baseChange_add]; rfl
      rw [hsum_app]
      refine Finset.sum_congr rfl fun w _ ↦ hbase_smul _ _ t
    ext y
    rw [he_eq, show EV (evS invG • _) = evS invG • EV _ from LinearMap.map_smul EV.toLinearMap _ _,
      map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ (c : Ω) (z : Ω ⊗[R] B), EV (c • z) = c • EV z from
      fun c z ↦ LinearMap.map_smul EV.toLinearMap c z, Pi.smul_apply, smul_eq_mul, hEV_act]
    rw [Fintype.sum_equiv (Equiv.mulLeft y)
      (fun w ↦ evS ((χ w⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * EV t (y * w))
      (fun u ↦ evS ((χ y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) *
        (evS ((χ u⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * EV t u)) fun w ↦ ?_]
    · rw [← Finset.mul_sum]; dsimp only [vχ]; ring
    · change evS ((χ w⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * EV t (y * w) =
        evS ((χ y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) *
          (evS ((χ (y * w)⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * EV t (y * w))
      rw [← mul_assoc, ← map_mul evS]
      congr 2
      have : ((χ y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((χ (y * w)⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) =
          ((χ w⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, ← map_mul,
          show y * (y * w)⁻¹ = w⁻¹ from Subtype.ext (by
            change y.1 * (y.1 * w.1)⁻¹ = w.1⁻¹
            rw [mul_inv_rev, mul_comm w.1⁻¹, mul_inv_cancel_left])]
      exact this.symm
  have hrange_eq : Submodule.map EV_eq.toLinearMap (LinearMap.range e_base) = Submodule.span Ω {vχ} := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [show EV_eq.toLinearMap (e_base t) = EV (e_base t) from rfl, hEV_idem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨e_base (EV_eq.symm vχ), ⟨EV_eq.symm vχ, rfl⟩, ?_⟩
      rw [show EV_eq.toLinearMap (e_base (EV_eq.symm vχ)) = EV (e_base (EV_eq.symm vχ)) from rfl,
        hEV_idem]
      have hsymm (u : G) : EV (EV_eq.symm vχ) u = vχ u := congrFun (EV_eq.apply_symm_apply vχ) u
      simp_rw [hsymm]
      have hcoeff : evS invG * ∑ u : G, evS ((χ u⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * vχ u = 1 := by
        have h1 (u : G) : evS ((χ u⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * vχ u = 1 := by
          dsimp only [vχ]; rw [← map_mul evS]
          have : ((χ u⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((χ u : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) = 1 := by
            rw [← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
          rw [this, map_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [← map_natCast evS, ← map_mul evS]
        have : invG * ((Fintype.card G : ℕ) : Γ(S', ⊤)) = 1 :=
          (congrArg ((hGu.unit⁻¹ : Γ(S', ⊤)ˣ).val * ·) hGu.unit_spec.symm).trans hGu.unit.inv_val
        rw [this, map_one]
      rw [hcoeff, one_smul]
  have hvχ_ne : vχ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [vχ, map_one, OneMemClass.coe_one, Units.val_one, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hfin_range : Module.finrank Ω (LinearMap.range e_base) = 1 := by
    have h1 := (EV_eq.submoduleMap (LinearMap.range e_base)).finrank_eq
    rw [hrange_eq, finrank_span_singleton hvχ_ne] at h1
    exact h1
  let L := torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ
  have hidem : torsorIdempotent A' ℓ s hℓu hGcard χ ≫ torsorIdempotent A' ℓ s hℓu hGcard χ =
      torsorIdempotent A' ℓ s hℓu hGcard χ := by
    simpa using torsorIdempotent_comp_torsorIdempotent A' ℓ s hℓ hℓu hs hζ hGcard χ χ
  let ℰ_flf' : FiniteLocallyFreeSheaf A'.toScheme := ⟨ℰ, hℰ_eq ▸ ℰ_flf.property⟩
  obtain ⟨-, hsec, hfac⟩ := isFiniteLocallyFree_image_idempotent ℰ_flf'
    (torsorIdempotent A' ℓ s hℓu hGcard χ) hidem
  let ι_R : Γ(L.obj, U) →ₗ[R] B := toRLinear (image.ι (torsorIdempotent A' ℓ s hℓu hGcard χ))
  let π_R : B →ₗ[R] Γ(L.obj, U) := toRLinear (factorThruImage (torsorIdempotent A' ℓ s hℓu hGcard χ))
  let ι_Ω : (Ω ⊗[R] Γ(L.obj, U)) →ₗ[Ω] (Ω ⊗[R] B) := LinearMap.baseChange Ω ι_R
  let π_Ω : (Ω ⊗[R] B) →ₗ[Ω] (Ω ⊗[R] Γ(L.obj, U)) := LinearMap.baseChange Ω π_R
  have hsec_Ω : π_Ω.comp ι_Ω = LinearMap.id := by
    have h : π_R.comp ι_R = LinearMap.id := by
      ext x; exact ConcreteCategory.congr_hom (congrArg (fun φ : L.obj ⟶ L.obj ↦ φ.val.app (op U)) hsec) x
    change (LinearMap.baseChange Ω π_R).comp (LinearMap.baseChange Ω ι_R) = LinearMap.id
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  have hfac_Ω : ι_Ω.comp π_Ω = e_base := by
    have h : ι_R.comp π_R = toBLinear (torsorIdempotent A' ℓ s hℓu hGcard χ) := by
      ext x; exact ConcreteCategory.congr_hom (congrArg (fun φ : ℰ ⟶ ℰ ↦ φ.val.app (op U)) hfac) x
    change (LinearMap.baseChange Ω ι_R).comp (LinearMap.baseChange Ω π_R) = _
    rw [← LinearMap.baseChange_comp, h]
  have hrange_ι : LinearMap.range ι_Ω = LinearMap.range e_base := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact ⟨ι_Ω w, by rw [← hfac_Ω, LinearMap.comp_apply, ← LinearMap.comp_apply π_Ω ι_Ω, hsec_Ω, LinearMap.id_apply]⟩
    · rintro _ ⟨z, rfl⟩; exact ⟨π_Ω z, by rw [← hfac_Ω, LinearMap.comp_apply]⟩
  have hfin_L : Module.finrank Ω (Ω ⊗[R] Γ(L.obj, U)) = 1 := by
    have hinj_ι : Function.Injective ι_Ω := Function.LeftInverse.injective fun w ↦
      LinearMap.congr_fun hsec_Ω w
    rw [(LinearEquiv.ofInjective ι_Ω hinj_ι).finrank_eq, hrange_ι, hfin_range]
  have hrk0 : L.rank a0 = 1 :=
    (finrank_baseChange_sections_eq_rank L hU a0_hom ha0U).symm.trans hfin_L
  exact (L.rank.isLocallyConstant.apply_eq_of_isPreconnected
    (isPreconnected_univ (α := A'.toScheme)) trivial trivial).trans hrk0

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
