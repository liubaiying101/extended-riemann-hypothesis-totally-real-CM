module

public import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
public import Lib.HilbertModularForms.Geometry.Engine.RMPTorsionHopf
import Lib.HilbertModularForms.Geometry.Engine.RMKernelHopfHelpers
import Lib.Shimura.CongruenceRelation.KernelReduction
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_finrank_kernel_eq [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {V : Type} [CommRing V] [ValuativeArc V] {τ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ Xsh.U_sh.toScheme}
    (hy : ValuativeArc.genericPt (O := V) ≫ y = Xsh.ηU (τ, 0))
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (χ : V →+* k) :
    ∃ (S_alg : CommAlgCat k) (ι : specOver k S_alg ⟶ xshFiber Xsh (specMap χ ≫ y)),
      IsFiniteKernelRing (p • 𝟙 (xshFiber Xsh (specMap χ ≫ y))) S_alg ι ∧
      Module.finrank k S_alg = p ^ (2 * Module.finrank ℚ F) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := xsh_isIsogeny_nsmul Xsh y hp0
  obtain ⟨S_V, ι_V, hkerV⟩ := exists_finite_kernel_ring (f := p • 𝟙 (xshFiber Xsh y)) inferInstance
  have : Module.Finite V S_V := hkerV.finite
  have : Module.Flat V S_V := hkerV.flat
  have : Module.Free V S_V := Module.free_of_flat_of_isLocalRing
  algebraize [χ]
  obtain ⟨ι_k, hker_k⟩ := isFiniteKernelRing_baseChange
    (xshFiberMap_isGroupBaseChange Xsh (rfl : specMap χ ≫ y = specMap χ ≫ y)) hkerV
  have hy' : specMap (algebraMap V ℂ) ≫ y = Xsh.ηU (τ, 0) := by
    rw [← ValuativeArc.genericPt_eq, hy]
  obtain ⟨ι_ℂ, hker_ℂ⟩ := isFiniteKernelRing_baseChange
    (xshFiberMap_isGroupBaseChange Xsh hy') hkerV
  let S_ℂ := CommAlgCat.of ℂ (ℂ ⊗[V] S_V)
  have := hker_ℂ.isClosedImmersion
  have : Mono ι_ℂ := mono_of_mono_left ι_ℂ
  have : Module.Finite ℂ S_ℂ := hker_ℂ.finite
  let b := Module.Free.chooseBasis V S_V
  have hfin_eq : Module.finrank k (k ⊗[V] S_V) = Module.finrank ℂ S_ℂ := by
    rw [Module.finrank_eq_card_basis (b.baseChange k), Module.finrank_eq_card_basis (b.baseChange ℂ)]
  have hpιℂ : p • ι_ℂ = 0 := by simpa [comp_nsmul] using hker_ℂ.comp_eq_zero
  let e_unit : specOver ℂ ℂ ≅ 𝟙_ (Over (Spec (.of ℂ))) := Over.isoMk (Iso.refl _) (by simp)
  let eqv := Equiv.ofBijective _ (specOver.map_bijective (R := ℂ) (C := S_ℂ) (D := ℂ))
  let toTors : (S_ℂ →ₐ[ℂ] ℂ) →
      {z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ xshFiber Xsh (Xsh.ηU (τ, 0)) // p • z = 0} := fun o ↦
    ⟨e_unit.inv ≫ specOver.map o ≫ ι_ℂ, by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 F), ← ModuleObj.comp_smul, ← ModuleObj.comp_smul,
        Nat.cast_smul_eq_nsmul, hpιℂ, AddMonObj.comp_zero, AddMonObj.comp_zero]⟩
  have hbij : Function.Bijective toTors := by
    refine ⟨fun o₁ o₂ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · apply (specOver.map_bijective (R := ℂ)).injective
      rw [← cancel_mono ι_ℂ, ← cancel_epi e_unit.inv]
      exact congrArg Subtype.val h
    · obtain ⟨w, hw⟩ := hker_ℂ.exists_comp_eq (e_unit.hom ≫ z) (by
        rw [comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul (𝓞 F), ← ModuleObj.comp_smul,
          Nat.cast_smul_eq_nsmul, hz, AddMonObj.comp_zero])
      refine ⟨eqv.symm w, Subtype.ext ?_⟩
      change e_unit.inv ≫ eqv (eqv.symm w) ≫ ι_ℂ = z
      rw [eqv.apply_symm_apply, hw, e_unit.inv_hom_id_assoc]
  have hdim_F : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
    rw [Module.finrank_pi, NumberField.IsTotallyReal.finrank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hcard : Nat.card (S_ℂ →ₐ[ℂ] ℂ) = p ^ (2 * Module.finrank ℚ F) := by
    rw [Nat.card_congr (Equiv.ofBijective toTors hbij), (Xsh.u (τ, 0)).card_torsion hp0,
      hdim_F, mul_comm]
  have : Finite (S_ℂ →ₐ[ℂ] ℂ) := Nat.finite_of_card_ne_zero (hcard.symm ▸ pow_ne_zero _ hp0)
  let : Fintype (S_ℂ →ₐ[ℂ] ℂ) := Fintype.ofFinite _
  have hev_inj : Function.Injective (⟨⟨fun (s : S_ℂ) (o : S_ℂ →ₐ[ℂ] ℂ) ↦ o s,
      fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩ : S_ℂ →ₗ[ℂ] ((S_ℂ →ₐ[ℂ] ℂ) → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro s hs; by_contra hs0
    have hcoset : ∀ {T : Over (Spec (.of ℂ))} (x y z : T ⟶ specOver ℂ S_ℂ),
        ∃ w : T ⟶ specOver ℂ S_ℂ, w ≫ ι_ℂ = x ≫ ι_ℂ - y ≫ ι_ℂ + z ≫ ι_ℂ :=
      fun x y z ↦ hker_ℂ.exists_comp_eq _ (by
        rw [comp_nsmul, Category.comp_id, smul_add, smul_sub, ← comp_nsmul, ← comp_nsmul,
          ← comp_nsmul, hpιℂ, AddMonObj.comp_zero, AddMonObj.comp_zero, AddMonObj.comp_zero,
          sub_self, add_zero])
    obtain ⟨o, ho⟩ := cartier (V := ℂ) ℂ inferInstance hcoset hs0
    exact ho (congrFun hs o)
  have hfin_le : Module.finrank ℂ S_ℂ ≤ p ^ (2 * Module.finrank ℚ F) :=
    (LinearMap.finrank_le_finrank_of_injective hev_inj).trans (by
      rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, hcard])
  have hfin_ge : p ^ (2 * Module.finrank ℚ F) ≤ Module.finrank ℂ S_ℂ := by
    rw [← hcard, Nat.card_eq_fintype_card]
    have hli : LinearIndependent ℂ (fun o : S_ℂ →ₐ[ℂ] ℂ ↦ o.toLinearMap) := by
      have h1 := (linearIndependent_monoidHom S_ℂ ℂ).comp (fun o : S_ℂ →ₐ[ℂ] ℂ ↦ o.toMonoidHom)
        (fun o₁ o₂ h ↦ AlgHom.ext fun x ↦ congrArg (fun f : S_ℂ →* ℂ ↦ f x) h)
      rw [Fintype.linearIndependent_iff]
      intro c hc o
      exact linearIndependent_iff'.mp h1 Finset.univ c
        (funext fun s ↦ by simpa using LinearMap.congr_fun hc s) o (Finset.mem_univ o)
    simpa only [Fintype.card_eq_nat_card, Subspace.dual_finrank_eq] using hli.fintype_card_le_finrank
  exact ⟨CommAlgCat.of k (k ⊗[V] S_V), ι_k, hker_k,
    hfin_eq.trans (le_antisymm hfin_le hfin_ge)⟩

abbrev rmTruncIdeal2 (k : Type) [Field k] (g p : ℕ) : Ideal (MvPolynomial (Fin g) k) :=
  Ideal.span (Set.range fun i : Fin g ↦ (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p)

noncomputable def rmTruncPolyProj2 (k : Type) [Field k] (g p : ℕ)
    (q : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  ∑ m ∈ q.support.filter (fun m : Fin g →₀ ℕ ↦ ∀ i, m i < p),
    MvPolynomial.monomial m (q.coeff m)

lemma mk_rmTruncPolyProj2 {k : Type} [Field k] {g p : ℕ} (q : MvPolynomial (Fin g) k) :
    Ideal.Quotient.mk (rmTruncIdeal2 k g p) (rmTruncPolyProj2 k g p q) =
      Ideal.Quotient.mk (rmTruncIdeal2 k g p) q := by
  rw [eq_comm, Ideal.Quotient.eq]
  have hdiff : q - rmTruncPolyProj2 k g p q =
      ∑ m ∈ q.support.filter (fun m : Fin g →₀ ℕ ↦ ¬ ∀ i, m i < p),
        MvPolynomial.monomial m (q.coeff m) := by
    rw [sub_eq_iff_eq_add', eq_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans q.as_sum.symm
  rw [hdiff]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  obtain ⟨i, hi⟩ := not_forall.mp (Finset.mem_filter.mp hm).2
  have hmul : MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i p) (q.coeff m) *
        (MvPolynomial.X i : MvPolynomial (Fin g) k) ^ p := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (q.coeff m)) (Finsupp.ext fun j ↦ ?_)
    by_cases h : j = i
    · subst h; simp [Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
    · simp [h]
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma coeff_eq_zero_of_mem_rmTruncIdeal2 {k : Type} [Field k] {g p : ℕ}
    {h : MvPolynomial (Fin g) k} (hh : h ∈ rmTruncIdeal2 k g p)
    {m : Fin g →₀ ℕ} (hm : ∀ i, m i < p) : h.coeff m = 0 := by
  induction hh using Submodule.span_induction generalizing m with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    dsimp only; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hjm
    · exact absurd (hjm ▸ hm j) (by simp)
    · rfl
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx hm, hy hm]
  | smul r a _ ha =>
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hle : x.2 ≤ m := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ le_add_self
    rw [ha fun i ↦ lt_of_le_of_lt (hle i) (hm i), mul_zero]

lemma rmTruncPoly2_basis {k : Type} [Field k] (g p : ℕ) [Fact p.Prime] :
    LinearIndependent k
      (fun a : Fin g → Fin p ↦
        ∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal2 k g p) (MvPolynomial.X i)) ^ (a i : ℕ)) ∧
    Submodule.span k (Set.range
      (fun a : Fin g → Fin p ↦
        ∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal2 k g p) (MvPolynomial.X i)) ^ (a i : ℕ))) = ⊤ := by
  let μ : (Fin g → Fin p) ↪ (Fin g →₀ ℕ) :=
    ⟨fun a ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (a i : ℕ)), fun a b h ↦ by
      ext i; exact congrArg (fun f : Fin g →₀ ℕ ↦ f i) h⟩
  have hprod (a : Fin g → Fin p) :
      (∏ i : Fin g, (Ideal.Quotient.mk (rmTruncIdeal2 k g p) (MvPolynomial.X i)) ^ (a i : ℕ)) =
        Ideal.Quotient.mk (rmTruncIdeal2 k g p) (MvPolynomial.monomial (μ a) 1) := by
    simp_rw [← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal2 k g p), ← map_pow, ← map_prod]
    congr 1; rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hmem : ∑ a : Fin g → Fin p, c a • MvPolynomial.monomial (μ a) (1 : k) ∈ rmTruncIdeal2 k g p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal2 k g p), map_sum]
      simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← hprod]
      exact hc
    have hcoeff := coeff_eq_zero_of_mem_rmTruncIdeal2 hmem (m := μ b) fun i ↦ (b i).isLt
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, μ.injective.eq_iff] using hcoeff
  · refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
    induction f using Quotient.inductionOn with | _ q =>
    change Ideal.Quotient.mk (rmTruncIdeal2 k g p) q ∈ _
    rw [← mk_rmTruncPolyProj2 q, rmTruncPolyProj2, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    let a : Fin g → Fin p := fun i ↦ ⟨m i, (Finset.mem_filter.mp hm).2 i⟩
    have hma : μ a = m := Finsupp.ext fun _ ↦ rfl
    have hsm : MvPolynomial.monomial m (q.coeff m) = q.coeff m • MvPolynomial.monomial (μ a) 1 := by
      rw [hma, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, ← Ideal.Quotient.mkₐ_eq_mk k (rmTruncIdeal2 k g p), map_smul,
      Ideal.Quotient.mkₐ_eq_mk, ← hprod a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma rmTruncPoly2_ker_pow_eq_zero {k : Type} [Field k] {g p : ℕ}
    [Fact p.Prime] [CharP k p] {f : RMTruncPoly k g p}
    (hf : rmTruncPolyEvalZero k g p f = 0) : f ^ p = 0 := by
  have : Nontrivial (RMTruncPoly k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZero k g p) h)⟩⟩
  have : CharP (RMTruncPoly k g p) p :=
    charP_of_injective_algebraMap (algebraMap k (RMTruncPoly k g p)).injective p
  have : ExpChar (RMTruncPoly k g p) p := ExpChar.prime Fact.out
  let J : Ideal (RMTruncPoly k g p) :=
    { carrier := {x : RMTruncPoly k g p | x ^ p = 0}
      zero_mem' := zero_pow (Fact.out : p.Prime).ne_zero
      add_mem' := fun {a b} ha hb ↦ by rw [Set.mem_ofPred_eq, add_pow_char, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by rw [Set.mem_ofPred_eq, smul_eq_mul, mul_pow, ha, mul_zero] }
  change f ∈ J
  induction f using Quotient.inductionOn with | _ q =>
  change rmTruncPolyEvalZero k g p (Ideal.Quotient.mk (rmTruncIdeal2 k g p) q) = 0 at hf
  change MvPolynomial.aeval (fun _ : Fin g ↦ (0 : k)) q = 0 at hf
  have hq0 : q.coeff 0 = 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_zero, MvPolynomial.constantCoeff_eq] using hf
  change Ideal.Quotient.mk (rmTruncIdeal2 k g p) q ∈ J
  rw [q.as_sum, map_sum]
  refine J.sum_mem fun m hm ↦ ?_
  have hm0 : m ≠ 0 := fun h ↦ by simp [h, hq0] at hm
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
  have hdiv : MvPolynomial.monomial m (q.coeff m) =
      MvPolynomial.X j * MvPolynomial.monomial (m - Finsupp.single j 1) (q.coeff m) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (q.coeff m)) (Finsupp.ext fun i ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp [Nat.add_sub_cancel' (Nat.pos_of_ne_zero hj)]
    · simp [hij]
  rw [hdiv, map_mul]
  refine J.mul_mem_right _ ?_
  change (Ideal.Quotient.mk (rmTruncIdeal2 k g p) (MvPolynomial.X j)) ^ p = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨j, rfl⟩

lemma rmTruncPoly2_isLocalRing {k : Type} [Field k] (g p : ℕ)
    [Fact p.Prime] [CharP k p] : IsLocalRing (RMTruncPoly k g p) := by
  have : Nontrivial (RMTruncPoly k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZero k g p) h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : rmTruncPolyEvalZero k g p a = 0
  · right; rw [sub_eq_add_neg]
    exact (IsNilpotent.neg ⟨p, rmTruncPoly2_ker_pow_eq_zero ha⟩).isUnit_one_add
  · left
    let c := rmTruncPolyEvalZero k g p a
    let u := ((IsUnit.mk0 c ha).map (algebraMap k (RMTruncPoly k g p))).unit
    have hnil : IsNilpotent ((u⁻¹ : (RMTruncPoly k g p)ˣ) * (a - algebraMap k _ c)) :=
      (Commute.all _ _).isNilpotent_mul_left ⟨p, rmTruncPoly2_ker_pow_eq_zero (by
        rw [map_sub, AlgHom.commutes]; simp [c])⟩
    have hu : (u : RMTruncPoly k g p) = algebraMap k _ c := rfl
    have heq : a = (u : RMTruncPoly k g p) * (1 + ↑u⁻¹ * (a - algebraMap k _ c)) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu]; ring
    rw [heq]
    exact u.isUnit.mul hnil.isUnit_one_add

lemma rmTruncPoly2_pow_p {k : Type} [Field k] (g p : ℕ)
    [Fact p.Prime] [CharP k p] (x : RMTruncPoly k g p) :
    x ^ p = algebraMap k (RMTruncPoly k g p) ((rmTruncPolyEvalZero k g p x) ^ p) := by
  have : Nontrivial (RMTruncPoly k g p) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (rmTruncPolyEvalZero k g p) h)⟩⟩
  have : CharP (RMTruncPoly k g p) p :=
    charP_of_injective_algebraMap (algebraMap k (RMTruncPoly k g p)).injective p
  have : ExpChar (RMTruncPoly k g p) p := ExpChar.prime Fact.out
  let c := rmTruncPolyEvalZero k g p x
  have hxp : (x - algebraMap k _ c) ^ p = 0 :=
    rmTruncPoly2_ker_pow_eq_zero (by rw [map_sub, AlgHom.commutes]; simp [c])
  conv_lhs => rw [← add_sub_cancel (algebraMap k _ c) x, add_pow_char, hxp, add_zero, ← map_pow]


end Lib.HilbertModularForms.Geometry.Engine
