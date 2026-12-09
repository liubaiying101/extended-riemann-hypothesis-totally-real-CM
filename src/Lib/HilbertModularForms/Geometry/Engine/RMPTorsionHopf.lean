module

public import Lib.General.Geometry.PointsOfProperSchemes
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMHopfQuotientDim
import Lib.HilbertModularForms.Geometry.Engine.RMKernelHopfHelpers
import Lib.HilbertModularForms.Geometry.Engine.RMPointRigidity
import Lib.HilbertModularForms.Geometry.Engine.RMTruncPolyHelpers
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Hopf Algebra of `A₀[p]` and Primitive Dimension Bound `dim_k Prim(H_inv) ≤ g`

Constructs the finite commutative cocommutative Hopf algebra `S = k[A₀[p]]` of the `p`-torsion
kernel of a geometric fibre `x₀ = specMap χ ≫ y` along a valuative arc `y` extending `X.ηU τ`:
- `dim_k S = p ^ (2 * g)` via flatness of `A_V[p]` over `V` and Cartier's theorem over `ℂ`;
- `𝓞_F`-action `α_act : 𝓞 F → (S →ₐ[k] S)` representing `a • ι`;
- truncated polynomial isomorphism `Q = frobeniusQuotient H p ≃ₐ[k] k[X₁,…,X_g]/(Xᵢ^p)`;
- `dim_k (primSubmodule H_inv) ≤ Module.finrank ℚ F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits MonoidalCategory
  CartesianMonoidalCategory MvPolynomial NumberField Over TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The truncated polynomial ring `k[X₁, …, X_g] / (X₁^p, …, X_g^p)`. -/
abbrev RMTruncPoly (k : Type) [Field k] (g p : ℕ) : Type :=
  MvPolynomial (Fin g) k ⧸
    Ideal.span (Set.range fun i : Fin g ↦ (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p)

/-- Augmentation `Xᵢ ↦ 0` on `RMTruncPoly k g p`. -/
def rmTruncPolyEvalZero (k : Type) [Field k] (g p : ℕ) [Fact p.Prime] :
    RMTruncPoly k g p →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (fun _ : Fin g ↦ (0 : k))) fun a ha ↦ by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
    rintro _ ⟨j, rfl⟩
    simp [(Fact.out : p.Prime).ne_zero]

/-- Concrete `p`-torsion Hopf data attached to a geometric fibre `x₀` of `X`. -/
structure RMPTorsionHopfData {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] (p : ℕ) [Fact p.Prime] (x₀ : Spec (.of k) ⟶ X.U_ab.toScheme) : Type 1 where
  S : CommAlgCat k
  [finDim : FiniteDimensional k S]
  ι : specOver k S ⟶ X.fiber x₀
  isKer : IsFiniteKernelRing (p • 𝟙 (X.fiber x₀)) S ι
  H : FiniteCommHopfAlg k S
  H_inv : FiniteCommHopfAlg k (frobeniusInvariantSubalg H p)
  α_act : 𝓞 F → (S →ₐ[k] S)
  comul_spec : specOver.map H.comul ≫ ι =
    specOver.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S) ≫ ι +
    specOver.map (Algebra.TensorProduct.includeRight : S →ₐ[k] S ⊗[k] S) ≫ ι
  counit_spec : specOver.map H.counit ≫ ι = 0
  α_act_spec : ∀ a : 𝓞 F, specOver.map (α_act a) ≫ ι = a • ι
  H_inv_comul : ∀ h : frobeniusInvariantSubalg H p,
    Algebra.TensorProduct.map (frobeniusInvariantSubalg H p).val
      (frobeniusInvariantSubalg H p).val (H_inv.comul h) = H.comul h.val
  quotEquiv : frobeniusQuotient H p ≃ₐ[k] RMTruncPoly k (Module.finrank ℚ F) p
  quotEquiv_counit : ∀ s : S,
    rmTruncPolyEvalZero k (Module.finrank ℚ F) p (quotEquiv (frobeniusQuotMap H p s)) = H.counit s
  prim_le : Module.finrank k (primSubmodule H_inv) ≤ Module.finrank ℚ F

attribute [instance] RMPTorsionHopfData.finDim


theorem exists_rmTruncPoly_pderiv_derivation {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] (j : Fin g) :
    ∃ D : Derivation k (RMTruncPoly k g p) (RMTruncPoly k g p),
      ∀ q : MvPolynomial (Fin g) k,
        D (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (MvPolynomial.pderiv j q) :=
  exists_rmTruncPolyAux_pderiv_derivation j

theorem rmTruncPoly_eq_zero_of_pderiv_eq_zero {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] (f : RMTruncPoly k g p)
    (h0 : rmTruncPolyEvalZero k g p f = 0)
    (hd : ∀ j : Fin g,
      Ideal.Quotient.mk _ (MvPolynomial.pderiv j (Quotient.out f)) = (0 : RMTruncPoly k g p)) :
    f = 0 :=
  rmTruncPolyAux_eq_zero_of_pderiv_eq_zero f h0 hd

/-- Concrete inhabitation of `RMPTorsionHopfData` at every geometric fibre `x₀ = specMap χ ≫ y`
along a valuative arc `y` extending `X.ηU τ`. -/
theorem exists_rmPTorsionHopfData (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (χ : V →+* k) :
    Nonempty (RMPTorsionHopfData X p (specMap χ ≫ y)) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set x₀ := specMap χ ≫ y
  set A₀ := X.fiber x₀
  obtain ⟨S, ι, isKer, hdim⟩ := finrank_kernel_eq P he hn hr hr1 i ιO X hy χ (p := p)
  have : FiniteDimensional k S := isKer.finite
  have := isKer.isClosedImmersion
  have : Mono ι := mono_of_mono_left ι
  obtain ⟨H, α_act, hcomul, hcounit, hα⟩ := exists_hopf_of_kernel isKer
  obtain ⟨H_inv, hH_inv_comul, _⟩ := exists_frobeniusInvariantHopf H p
  have hd : SmoothOfRelativeDimension (Module.finrank ℚ F) A₀.hom :=
    rmConcreteFamily_fiber_smoothOfRelativeDimension X x₀
  obtain ⟨V_op, z, hz_mem, hz⟩ := exists_isEtaleChart
    ((0 : 𝟙_ (Over (Spec (.of k))) ⟶ A₀).left (IsLocalRing.closedPoint k)) hd
  have h0_in : LandsIn (0 : specOver k k ⟶ A₀).left V_op := by
    have h1 : (Over.homMk (𝟙 (Spec (.of k))) (by simp [specOver]) :
        specOver k k ⟶ 𝟙_ (Over (Spec (.of k)))) ≫ (0 : 𝟙_ (Over (Spec (.of k))) ⟶ A₀) =
        (0 : specOver k k ⟶ A₀) := AddMonObj.comp_zero _
    have h0_eq : (0 : specOver k k ⟶ A₀).left = (0 : 𝟙_ (Over (Spec (.of k))) ⟶ A₀).left :=
      (congrArg CommaMorphism.left h1.symm).trans (Category.id_comp _)
    intro x _
    change (0 : specOver k k ⟶ A₀).left x ∈ V_op
    have hx : x = IsLocalRing.closedPoint k := @Subsingleton.elim (PrimeSpectrum k) _ x _
    rw [h0_eq, hx]
    exact hz_mem
  let g := Module.finrank ℚ F
  let T_alg := RMTruncPoly k g p
  let ε_T := rmTruncPolyEvalZero k g p
  have : IsLocalRing T_alg := rmTruncPoly_isLocalRing g p
  have : IsNoetherianRing T_alg :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have : Nontrivial T_alg := ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg ε_T h)⟩⟩
  have : CharP T_alg p := charP_of_injective_algebraMap (algebraMap k T_alg).injective p
  have hT_nil : ∃ N ≥ 1, (RingHom.ker ε_T.toRingHom) ^ N = ⊥ := by
    obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical T_alg
    refine ⟨N + 1, Nat.succ_pos N, le_bot_iff.mp ?_⟩
    have hle : RingHom.ker ε_T.toRingHom ≤ nilradical T_alg := fun x hx ↦
      ⟨p, rmTruncPoly_ker_pow_eq_zero hx⟩
    exact (pow_le_pow_left' hle (N + 1)).trans
      ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans (le_of_eq hN))
  obtain ⟨NT, hNT1, hNT_nil⟩ := hT_nil
  let c₀ : Fin g → k := fun j ↦ PointFn.ofSection (z j) (.of k) (0 : specOver k k ⟶ A₀).left
  let l_T : Fin g → T_alg := fun j ↦ Ideal.Quotient.mk _ (MvPolynomial.X j) + algebraMap k T_alg (c₀ j)
  obtain ⟨y_Q, ⟨hyQ_0, hyQ_in, hyQ_z⟩, _⟩ :=
    existsUnique_lift_of_isNilpotent hz h0_in NT hNT1 ε_T hNT_nil l_T fun j ↦ by
      change ε_T (Ideal.Quotient.mk _ (MvPolynomial.X j) + algebraMap k T_alg (c₀ j)) = c₀ j
      rw [map_add, AlgHom.commutes]; simp [ε_T, rmTruncPolyEvalZero]
  have hx_span : RMHasSpanningCoords X x₀ :=
    rm_hasSpanningCoords_of_arc P he hn hr hr1 i ιO hT X hy χ
  have hfrob : specMap (frobenius T_alg p) ≫ y_Q.left =
      specMap (frobenius T_alg p) ≫ (0 : specOver k T_alg ⟶ A₀).left := by
    have hfr_eq : frobenius T_alg p =
        (algebraMap k T_alg).comp ((frobenius k p).comp ε_T.toRingHom) :=
      RingHom.ext fun x ↦ by
        change x ^ p = algebraMap k T_alg ((ε_T x) ^ p)
        exact rmTruncPoly_pow_p g p x
    dsimp only [specMap]
    rw [hfr_eq, ofHom_comp, ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc]
    have h0_left : Spec.map (ofHom ε_T.toRingHom) ≫ y_Q.left = (0 : specOver k k ⟶ A₀).left :=
      congrArg CommaMorphism.left hyQ_0
    rw [h0_left]
    have h0_T : (0 : specOver k T_alg ⟶ A₀).left =
        Spec.map (ofHom (algebraMap k T_alg)) ≫ (0 : specOver k k ⟶ A₀).left := by
      have h1 : specOver.map (Algebra.ofId k T_alg) ≫ (0 : specOver k k ⟶ A₀) =
          (0 : specOver k T_alg ⟶ A₀) := AddMonObj.comp_zero _
      rw [← h1]; rfl
    rw [h0_T, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext a
    simp
  have hpyQ : p • y_Q = 0 := rm_nsmul_eq_zero_of_frobenius_eq_zero hT X hx_span y_Q hfrob
  have hyQ_ker := isKer.exists_comp_eq y_Q (by simpa [comp_nsmul] using hpyQ)
  let eqvS := Equiv.ofBijective _ (specOver.map_bijective (R := k) (C := S) (D := T_alg))
  let φ : S →ₐ[k] T_alg := eqvS.symm hyQ_ker.choose
  have hφ_spec : specOver.map φ ≫ ι = y_Q := by
    change eqvS (eqvS.symm hyQ_ker.choose) ≫ ι = y_Q
    rw [eqvS.apply_symm_apply, hyQ_ker.choose_spec]
  have hεφ : ε_T.comp φ = H.counit := by
    apply (specOver.map_bijective (R := k)).injective
    apply (cancel_mono ι).mp
    rw [← specOver.map_comp_assoc, hφ_spec, hyQ_0, hcounit]
  have hker_φ : frobeniusIdeal H p ≤ RingHom.ker φ.toRingHom := by
    rw [frobeniusIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
    refine rmTruncPoly_ker_pow_eq_zero ?_
    change (ε_T.comp φ) a = 0; rw [hεφ]; exact ha
  let φ_Q : frobeniusQuotient H p →ₐ[k] T_alg := Ideal.Quotient.liftₐ _ φ hker_φ
  have hφQ_comp : φ_Q.comp (frobeniusQuotMap H p) = φ := by ext s; rfl
  let Q := frobeniusQuotient H p
  let ι_Q : specOver k Q ⟶ A₀ := specOver.map (frobeniusQuotMap H p) ≫ ι
  have hιQ_in : LandsIn ι_Q.left V_op := by
    intro q _
    let P_S : Ideal S := (Spec.map (ofHom (frobeniusQuotMap H p).toRingHom) q).asIdeal
    have hP_prime : P_S.IsPrime := (Spec.map (ofHom (frobeniusQuotMap H p).toRingHom) q).isPrime
    have haug_le : augIdeal H ≤ P_S := fun a ha ↦ by
      have ha_mem : a ^ p ∈ frobeniusIdeal H p := Ideal.subset_span ⟨a, ha, rfl⟩
      have h0 : (frobeniusQuotMap H p) (a ^ p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha_mem
      have hmem : a ^ p ∈ P_S := by
        change (frobeniusQuotMap H p).toRingHom (a ^ p) ∈ q.asIdeal
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0]; exact q.asIdeal.zero_mem
      exact Ideal.IsPrime.mem_of_pow_mem hP_prime p hmem
    have haug_max : (augIdeal H).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective H.counit fun c ↦ ⟨algebraMap k S c, by simp⟩
    have hP_eq : P_S = augIdeal H := (haug_max.eq_of_le hP_prime.ne_top haug_le).symm
    have hpt_eq : Spec.map (ofHom (frobeniusQuotMap H p).toRingHom) q =
        Spec.map (ofHom H.counit.toRingHom) (IsLocalRing.closedPoint k) := by
      apply PrimeSpectrum.ext
      change P_S = Ideal.comap H.counit.toRingHom (IsLocalRing.maximalIdeal k)
      rw [hP_eq, IsLocalRing.maximalIdeal_eq_bot]
      rfl
    change ι.left (Spec.map (ofHom (frobeniusQuotMap H p).toRingHom) q) ∈ V_op
    rw [hpt_eq]
    change (specOver.map H.counit ≫ ι).left (IsLocalRing.closedPoint k) ∈ V_op
    rw [hcounit]
    exact @h0_in (IsLocalRing.closedPoint k) trivial
  have hker_counit : frobeniusIdeal H p ≤ RingHom.ker H.counit.toRingHom := by
    rw [frobeniusIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change H.counit (a ^ p) = 0
    rw [map_pow, show H.counit a = 0 from ha, zero_pow hp0]
  let counit_Q : Q →ₐ[k] k := Ideal.Quotient.liftₐ _ H.counit hker_counit
  have hcounitQ_spec : specOver.map counit_Q ≫ ι_Q = 0 := by
    have h1 : counit_Q.comp (frobeniusQuotMap H p) = H.counit := by ext s; rfl
    dsimp only [ι_Q]; rw [← Category.assoc, specOver.map_comp, h1, hcounit]
  have hQ_pow : ∀ q : Q, counit_Q q = 0 → q ^ p = 0 := fun q hq ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s, hq, rfl⟩)
  let u : Fin g → Q := fun j ↦ PointFn.ofSection (z j) (.of Q) ι_Q.left - algebraMap k Q (c₀ j)
  have hu_counit (j : Fin g) : counit_Q (u j) = 0 := by
    have h1 := PointFn.isRegularOn_ofSection (z j) (ofHom counit_Q.toRingHom) hιQ_in (t := ι_Q.left)
    have h2 : Spec.map (ofHom counit_Q.toRingHom) ≫ ι_Q.left = (0 : specOver k k ⟶ A₀).left :=
      congrArg CommaMorphism.left hcounitQ_spec
    rw [h2] at h1; simp [u, h1, c₀]
  let ψ_Q : T_alg →ₐ[k] Q := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval u) fun a ha ↦ by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
    rintro _ ⟨j, rfl⟩; simpa using hQ_pow (u j) (hu_counit j)
  have hψX (j : Fin g) : ψ_Q (Ideal.Quotient.mk _ (MvPolynomial.X j)) = u j :=
    MvPolynomial.aeval_X u j
  have h_right : φ_Q.comp ψ_Q = AlgHom.id k T_alg := by
    apply Ideal.Quotient.algHom_ext; ext j
    have h1 := PointFn.isRegularOn_ofSection (z j) (ofHom φ_Q.toRingHom) hιQ_in (t := ι_Q.left)
    have h2 : Spec.map (ofHom φ_Q.toRingHom) ≫ ι_Q.left = y_Q.left :=
      congrArg CommaMorphism.left (show specOver.map φ_Q ≫ ι_Q = y_Q by
        dsimp only [ι_Q]; rw [← Category.assoc, specOver.map_comp, hφQ_comp, hφ_spec])
    rw [h2] at h1
    have hzj : PointFn.ofSection (z j) (.of T_alg) y_Q.left = l_T j := congrFun hyQ_z j
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψX]
    dsimp only [u]
    rw [map_sub, AlgHom.commutes]
    have h1' : φ_Q (PointFn.ofSection (z j) (.of Q) ι_Q.left) = l_T j := h1.symm.trans hzj
    rw [h1']; simp [l_T]; rfl
  have h_left : ψ_Q.comp φ_Q = AlgHom.id k Q := by
    have : FiniteDimensional k Q := Module.Finite.of_surjective
      (frobeniusQuotMap H p).toLinearMap Ideal.Quotient.mk_surjective
    have : IsArtinianRing Q := IsArtinianRing.of_finite k Q
    obtain ⟨NQ, hNQ⟩ := IsNoetherianRing.isNilpotent_nilradical Q
    have hQ_nil : (RingHom.ker counit_Q.toRingHom) ^ (NQ + 1) = ⊥ := le_bot_iff.mp <|
      (pow_le_pow_left' (fun q hq ↦ ⟨p, hQ_pow q hq⟩) (NQ + 1)).trans
        ((Ideal.pow_le_pow_right (Nat.le_succ NQ)).trans (le_of_eq hNQ))
    let l_Q : Fin g → Q := fun j ↦ PointFn.ofSection (z j) (.of Q) ι_Q.left
    have hl_Q (j : Fin g) : counit_Q (l_Q j) = c₀ j := by
      have h1 := PointFn.isRegularOn_ofSection (z j) (ofHom counit_Q.toRingHom) hιQ_in (t := ι_Q.left)
      have h2 : Spec.map (ofHom counit_Q.toRingHom) ≫ ι_Q.left = (0 : specOver k k ⟶ A₀).left :=
        congrArg CommaMorphism.left hcounitQ_spec
      rw [h2] at h1; exact h1.symm
    obtain ⟨_, _, huniq_Q⟩ := existsUnique_lift_of_isNilpotent hz h0_in (NQ + 1) (Nat.succ_pos NQ)
      counit_Q hQ_nil l_Q hl_Q
    let y' : specOver k Q ⟶ A₀ := specOver.map ψ_Q ≫ y_Q
    have hy'_counit : counit_Q.comp ψ_Q = ε_T := by
      apply Ideal.Quotient.algHom_ext; ext j
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψX]
      exact (hu_counit j).trans (by simp [ε_T, rmTruncPolyEvalZero])
    have hy'_eq : y' = ι_Q := by
      have h1 := huniq_Q y' ⟨by
          dsimp only [y']; rw [← Category.assoc, specOver.map_comp, hy'_counit, hyQ_0],
        hyQ_in.comp _, by
        ext j
        have hreg := PointFn.isRegularOn_ofSection (z j) (ofHom ψ_Q.toRingHom) hyQ_in (t := y_Q.left)
        change PointFn.ofSection (z j) (.of Q) (Spec.map (ofHom ψ_Q.toRingHom) ≫ y_Q.left) = l_Q j
        rw [hreg]
        have hzj : PointFn.ofSection (z j) (.of T_alg) y_Q.left = l_T j := congrFun hyQ_z j
        change ψ_Q (PointFn.ofSection (z j) (.of T_alg) y_Q.left) = l_Q j
        rw [hzj]
        change ψ_Q (Ideal.Quotient.mk _ (MvPolynomial.X j) + algebraMap k T_alg (c₀ j)) = l_Q j
        rw [map_add, hψX, AlgHom.commutes]; simp [u, l_Q]⟩
      exact h1.trans (huniq_Q ι_Q ⟨hcounitQ_spec, hιQ_in, rfl⟩).symm
    have hcomp_eq : specOver.map ((ψ_Q.comp φ_Q).comp (frobeniusQuotMap H p)) ≫ ι =
        specOver.map (frobeniusQuotMap H p) ≫ ι := by
      rw [AlgHom.comp_assoc, ← specOver.map_comp_assoc, hφQ_comp, hφ_spec]
      exact hy'_eq
    have hcomp_alg : (ψ_Q.comp φ_Q).comp (frobeniusQuotMap H p) = frobeniusQuotMap H p :=
      (specOver.map_bijective (R := k)).injective ((cancel_mono ι).mp hcomp_eq)
    ext q; obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q; exact AlgHom.congr_fun hcomp_alg s
  let quotEquiv : Q ≃ₐ[k] T_alg := AlgEquiv.ofAlgHom φ_Q ψ_Q h_right h_left
  have hquot_counit : ∀ s : S,
      ε_T (quotEquiv (frobeniusQuotMap H p s)) = H.counit s := fun s ↦ by
    change (ε_T.comp (φ_Q.comp (frobeniusQuotMap H p))) s = H.counit s
    rw [hφQ_comp, hεφ]
  let x_gen : Fin g → S := fun j ↦ Quotient.out (quotEquiv.symm (Ideal.Quotient.mk _ (MvPolynomial.X j)))
  have hx_gen0 (j : Fin g) : H.counit (x_gen j) = 0 := by
    rw [← hquot_counit (x_gen j)]
    have hq : frobeniusQuotMap H p (x_gen j) = quotEquiv.symm (Ideal.Quotient.mk _ (MvPolynomial.X j)) :=
      Quotient.out_eq _
    rw [hq, quotEquiv.apply_symm_apply]; simp [ε_T, rmTruncPolyEvalZero]
  have hx_basis := rmTruncPoly_basis (k := k) g p
  have hbasis : LinearIndependent k
      (fun a : Fin g → Fin p ↦ ∏ j : Fin g, (frobeniusQuotMap H p (x_gen j)) ^ (a j : ℕ)) ∧
      Submodule.span k (Set.range
        (fun a : Fin g → Fin p ↦ ∏ j : Fin g, (frobeniusQuotMap H p (x_gen j)) ^ (a j : ℕ))) = ⊤ := by
    have hfun : (fun a : Fin g → Fin p ↦ ∏ j : Fin g, (frobeniusQuotMap H p (x_gen j)) ^ (a j : ℕ)) =
        quotEquiv.symm.toLinearEquiv ∘
          (fun a : Fin g → Fin p ↦
            ∏ j : Fin g, (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X j)) ^ (a j : ℕ)) := by
      ext a
      have hq (j : Fin g) : frobeniusQuotMap H p (x_gen j) =
          quotEquiv.symm (Ideal.Quotient.mk (rmTruncIdeal k g p) (MvPolynomial.X j)) :=
        Quotient.out_eq _
      simp [hq, map_prod, map_pow]
    rw [hfun]
    refine ⟨hx_basis.1.map' _ quotEquiv.symm.toLinearEquiv.ker, ?_⟩
    rw [Set.range_comp]
    change Submodule.span k ((quotEquiv.symm.toLinearEquiv : T_alg →ₗ[k] Q) '' _) = ⊤
    rw [← Submodule.map_span, hx_basis.2, Submodule.map_top, LinearEquiv.range]
  exact ⟨{
    S := S
    ι := ι
    isKer := isKer
    H := H
    H_inv := H_inv
    α_act := α_act
    comul_spec := hcomul
    counit_spec := hcounit
    α_act_spec := hα
    H_inv_comul := hH_inv_comul
    quotEquiv := quotEquiv
    quotEquiv_counit := hquot_counit
    prim_le := finrank_prim_frobeniusInvariant_le H p g hdim x_gen hx_gen0 hbasis H_inv
  }⟩

end Lib.HilbertModularForms.Geometry.Engine
