module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.PowerSeries.Basic
import Lib.HilbertModularForms.Silliman.Dyadic.FrobVerschiebungEisenstein
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.RingTheory.Localization.AtPrime.Extension

/-!
# Irreducibility of 1D `Ig(2^b)` from Eisenstein Formal Fiber and Domain Stalks

Proves:
1. `faithfullyFlat_tensorProduct_left`: base change of a faithfully flat algebra `R_hat / R_loc`
   to `B_loc` (`B_loc ⊗[R_loc] R_hat`) is faithfully flat.
2. `isLocalDomain_of_tensor_complete`: if `B_loc ⊗[R_loc] R_hat` is a local domain, so is `B_loc`.
3. `existsUnique_prime_and_isDomain_stalk_of_formal_eisenstein`: when the formal fiber at a closed
   point `p` of `Spec B₀` is `k⟦t⟧⟦T⟧ ⧸ (H)` with Eisenstein `H`, there is a unique prime `q` of
   `B` over `p`, and `Localization.AtPrime q` is an integral domain.
4. `irreducibleSpace_of_domain_stalks_and_unique_fiber`: a finite cover `π : Ig ⟶ X₀` of an
   integral locally Noetherian scheme, having domain stalks, dominant components, and a unique
   point over some `x_ss : X₀`, is irreducible (`IrreducibleSpace Ig`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries TopologicalSpace
open scoped TensorProduct

section FaithfullyFlatDescent

/-- Base change of a faithfully flat `R_loc`-algebra `R_hat` along `R_loc → B_loc` is faithfully
flat over `B_loc`. -/
theorem faithfullyFlat_tensorProduct_left
    (R_loc R_hat B_loc : Type*) [CommRing R_loc] [CommRing R_hat] [CommRing B_loc]
    [Algebra R_loc R_hat] [Algebra R_loc B_loc] [Module.FaithfullyFlat R_loc R_hat] :
    Module.FaithfullyFlat B_loc (B_loc ⊗[R_loc] R_hat) := by
  have hflat : Module.Flat B_loc (B_loc ⊗[R_loc] R_hat) :=
    Module.Flat.baseChange R_loc B_loc R_hat
  refine ⟨fun m hm htop ↦ ?_⟩
  let k := B_loc ⧸ m
  have : Nontrivial k := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
  have hnon : Nontrivial (k ⊗[R_loc] R_hat) :=
    Module.FaithfullyFlat.rTensor_nontrivial R_loc R_hat k
  let φ : k ⊗[R_loc] R_hat →ₗ[R_loc] k ⊗[B_loc] (B_loc ⊗[R_loc] R_hat) :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun r ↦ a ⊗ₜ[B_loc] (1 ⊗ₜ[R_loc] r)
            map_add' := fun r₁ r₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
            map_smul' := fun c r ↦ by
              change a ⊗ₜ[B_loc] ((1 : B_loc) ⊗ₜ[R_loc] (c • r)) = c • (a ⊗ₜ[B_loc] (1 ⊗ₜ[R_loc] r))
              rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
        map_add' := fun a₁ a₂ ↦ by ext r; simp [TensorProduct.add_tmul]
        map_smul' := fun c a ↦ by
          ext r
          change (c • a) ⊗ₜ[B_loc] (1 ⊗ₜ[R_loc] r) = c • (a ⊗ₜ[B_loc] (1 ⊗ₜ[R_loc] r))
          rw [TensorProduct.smul_tmul'] }
  have hsub : ∀ z : k ⊗[B_loc] (B_loc ⊗[R_loc] R_hat), z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : b ∈ m • (⊤ : Submodule B_loc (B_loc ⊗[R_loc] R_hat)) := by
        rw [htop]; exact Submodule.mem_top
      refine Submodule.smul_induction_on hb (fun r hr c _ ↦ ?_) (fun c₁ c₂ h₁ h₂ ↦ ?_)
      · rw [← TensorProduct.smul_tmul]
        have ha0 : r • a = 0 := by
          obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
          change Ideal.Quotient.mk m (r * a') = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right a' m hr)
        rw [ha0, TensorProduct.zero_tmul]
      · rw [TensorProduct.tmul_add, h₁, h₂, add_zero]
    | add c₁ c₂ h₁ h₂ => rw [h₁, h₂, add_zero]
  let inner (a : k) : B_loc ⊗[R_loc] R_hat →+ k ⊗[R_loc] R_hat :=
    let f : B_loc →+ R_hat →+ k ⊗[R_loc] R_hat :=
      { toFun := fun b ↦
          { toFun := fun r ↦ (b • a) ⊗ₜ[R_loc] r
            map_zero' := by simp
            map_add' := fun r₁ r₂ ↦ TensorProduct.tmul_add _ _ _ }
        map_zero' := AddMonoidHom.ext fun r ↦ by
          change ((0 : B_loc) • a) ⊗ₜ[R_loc] r = 0
          rw [zero_smul, TensorProduct.zero_tmul]
        map_add' := fun b₁ b₂ ↦ AddMonoidHom.ext fun r ↦ by
          change ((b₁ + b₂) • a) ⊗ₜ[R_loc] r = (b₁ • a) ⊗ₜ[R_loc] r + (b₂ • a) ⊗ₜ[R_loc] r
          rw [add_smul, TensorProduct.add_tmul] }
    TensorProduct.liftAddHom f fun r b s ↦ by
      change ((r • b) • a) ⊗ₜ[R_loc] s = (b • a) ⊗ₜ[R_loc] (r • s)
      rw [smul_assoc, TensorProduct.smul_tmul]
  let g : k →+ (B_loc ⊗[R_loc] R_hat) →+ k ⊗[R_loc] R_hat :=
    { toFun := inner
      map_zero' := AddMonoidHom.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul b s => change (b • (0 : k)) ⊗ₜ[R_loc] s = 0; rw [smul_zero, TensorProduct.zero_tmul]
        | add x₁ x₂ h₁ h₂ =>
          change inner 0 (x₁ + x₂) = 0
          rw [map_add, h₁, h₂]; simp
      map_add' := fun a₁ a₂ ↦ AddMonoidHom.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul b s =>
          change (b • (a₁ + a₂)) ⊗ₜ[R_loc] s = (b • a₁) ⊗ₜ[R_loc] s + (b • a₂) ⊗ₜ[R_loc] s
          rw [smul_add, TensorProduct.add_tmul]
        | add x₁ x₂ h₁ h₂ =>
          change (inner (a₁ + a₂)) (x₁ + x₂) = (inner a₁) (x₁ + x₂) + (inner a₂) (x₁ + x₂)
          change (inner (a₁ + a₂)) x₁ = (inner a₁) x₁ + (inner a₂) x₁ at h₁
          change (inner (a₁ + a₂)) x₂ = (inner a₁) x₂ + (inner a₂) x₂ at h₂
          rw [map_add, map_add, map_add, h₁, h₂]; abel }
  let ψ : k ⊗[B_loc] (B_loc ⊗[R_loc] R_hat) →+ k ⊗[R_loc] R_hat :=
    TensorProduct.liftAddHom g fun r a x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul b s =>
        change (b • (r • a)) ⊗ₜ[R_loc] s = ((r * b) • a) ⊗ₜ[R_loc] s
        rw [← mul_smul, mul_comm b r]
      | add x₁ x₂ h₁ h₂ =>
        change inner (r • a) (x₁ + x₂) = inner a (r • (x₁ + x₂))
        rw [TensorProduct.smul_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
  have hψφ : ∀ w : k ⊗[R_loc] R_hat, ψ (φ w) = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a r =>
      change (1 • a) ⊗ₜ[R_loc] r = a ⊗ₜ[R_loc] r
      rw [one_smul]
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  obtain ⟨z, hz0⟩ := exists_ne (0 : k ⊗[R_loc] R_hat)
  apply hz0
  calc z = ψ (φ z) := (hψφ z).symm
    _ = ψ 0 := by rw [hsub (φ z)]
    _ = 0 := map_zero ψ

/-- If `B_loc ⊗[R_loc] R_hat` is isomorphic to a local domain `Q` and `R_hat / R_loc` is faithfully
flat, then `B_loc` is a local domain. -/
theorem isLocalDomain_of_tensor_complete
    {R_loc R_hat B_loc Q : Type*}
    [CommRing R_loc] [CommRing R_hat] [CommRing B_loc] [CommRing Q]
    [Algebra R_loc R_hat] [Algebra R_loc B_loc] [Module.FaithfullyFlat R_loc R_hat]
    [IsDomain Q] [IsLocalRing Q]
    (e : (B_loc ⊗[R_loc] R_hat) ≃+* Q) :
    IsLocalRing B_loc ∧ IsDomain B_loc := by
  have : Module.FaithfullyFlat B_loc (B_loc ⊗[R_loc] R_hat) :=
    faithfullyFlat_tensorProduct_left R_loc R_hat B_loc
  have hdom : IsDomain (B_loc ⊗[R_loc] R_hat) := e.injective.isDomain e.toRingHom
  have hloc : IsLocalRing (B_loc ⊗[R_loc] R_hat) := by
    have : IsLocalHom e.toRingHom :=
      ⟨fun a ha ↦ by
        rw [← e.symm_apply_apply a]
        exact ha.map e.symm.toRingHom⟩
    exact e.toRingHom.domain_isLocalRing
  refine ⟨Module.FaithfullyFlat.isLocalRing B_loc (B_loc ⊗[R_loc] R_hat), ?_⟩
  have hinj : Function.Injective (algebraMap B_loc (B_loc ⊗[R_loc] R_hat)) :=
    (@Module.FaithfullyFlat.faithfulSMul B_loc (B_loc ⊗[R_loc] R_hat) _ _ _ _).algebraMap_injective
  exact hinj.isDomain (algebraMap B_loc (B_loc ⊗[R_loc] R_hat))

end FaithfullyFlatDescent

section EisensteinFiber

/-- When `B` is integral over `B₀`, `p` is a maximal ideal of `B₀`, `R_loc = Localization.AtPrime p`,
and the formal fiber `(R_loc ⊗[B₀] B) ⊗[R_loc] k⟦t⟧` is isomorphic to `k⟦t⟧⟦T⟧ ⧸ (H)` for an
Eisenstein series `H`, there is a unique prime `q` of `B` lying over `p`, and
`Localization.AtPrime q` is an integral domain. -/
theorem existsUnique_prime_and_isDomain_stalk_of_formal_eisenstein
    {B₀ B : Type*} [CommRing B₀] [CommRing B] [Algebra B₀ B] [Algebra.IsIntegral B₀ B]
    (p : Ideal B₀) [p.IsMaximal]
    (k : Type*) [Field k]
    [Algebra (Localization.AtPrime p) (PowerSeries k)]
    [Module.FaithfullyFlat (Localization.AtPrime p) (PowerSeries k)]
    {d : ℕ} (hd : 1 ≤ d)
    (H : PowerSeries (PowerSeries k))
    (hH0 : PowerSeries.coeff 0 H = PowerSeries.X)
    (hHlt : ∀ i < d, PowerSeries.X ∣ PowerSeries.coeff i H)
    (hHd : IsUnit (PowerSeries.coeff d H))
    (e : ((Localization.AtPrime p ⊗[B₀] B) ⊗[Localization.AtPrime p] PowerSeries k) ≃+*
      (PowerSeries (PowerSeries k) ⧸ Ideal.span {H})) :
    (∃! q : Ideal B, q.IsPrime ∧ q.LiesOver p) ∧
      ∀ (q : Ideal B) [q.IsPrime], q.LiesOver p → IsDomain (Localization.AtPrime q) := by
  let R_loc := Localization.AtPrime p
  let B_loc := R_loc ⊗[B₀] B
  obtain ⟨hQdom, hQloc⟩ := eisenstein_powerSeries_quot_isLocalDomain hd H hH0 hHlt hHd
  obtain ⟨hBloc, hBdom⟩ := isLocalDomain_of_tensor_complete e
  let _ : Algebra B B_loc := Algebra.TensorProduct.includeRight.toAlgebra
  have hScalar : IsScalarTower B₀ B B_loc :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap B₀ R_loc x ⊗ₜ[B₀] (1 : B) = (1 : R_loc) ⊗ₜ[B₀] algebraMap B₀ B x
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  have hB_int : Algebra.IsIntegral R_loc B_loc := Algebra.IsIntegral.tensorProduct B₀ R_loc B
  have hLoc : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) B_loc := inferInstance
  let eqv := IsLocalization.AtPrime.maximalSpectrumEquivPrimesOver (R := B₀) (S := B) p R_loc B_loc
  have huniq_max : Unique (MaximalSpectrum B_loc) :=
    ⟨⟨⟨maximalIdeal B_loc, maximalIdeal.isMaximal B_loc⟩⟩, fun m ↦
      MaximalSpectrum.ext (eq_maximalIdeal m.isMaximal)⟩
  have huniq_over : Unique (p.primesOver B) := Equiv.unique eqv.symm
  have huniq_q : ∃! q : Ideal B, q.IsPrime ∧ q.LiesOver p := by
    refine ⟨huniq_over.default.1, ⟨huniq_over.default.2.1, huniq_over.default.2.2⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq_over.uniq ⟨q, hq1, hq2⟩)
  refine ⟨huniq_q, fun q hq1 hq2 ↦ ?_⟩
  have hgreatest : IsGreatest {J : Ideal B | J.comap (algebraMap B₀ B) ≤ p} q := by
    refine ⟨hq2.over.symm.le, fun J hJ ↦ ?_⟩
    have hdisj : Disjoint (Algebra.algebraMapSubmonoid B p.primeCompl : Set B) J := by
      rw [Set.disjoint_iff]
      rintro x ⟨⟨y, hy, rfl⟩, hxJ⟩
      exact hy (hJ hxJ)
    have hJtop : J.map (algebraMap B B_loc) ≠ ⊤ := by
      intro htop
      have h1 : (1 : B_loc) ∈ Submodule.span B_loc (algebraMap B B_loc '' (J : Set B)) := by
        simpa [Ideal.map] using (htop ▸ Submodule.mem_top : (1 : B_loc) ∈ J.map (algebraMap B B_loc))
      have hspan : ∀ z ∈ Submodule.span B_loc (algebraMap B B_loc '' (J : Set B)),
          ∃ s : Algebra.algebraMapSubmonoid B p.primeCompl, ∃ y ∈ J,
            algebraMap B B_loc s.1 * z = algebraMap B B_loc y := by
        intro z hz
        induction hz using Submodule.span_induction with
        | zero => exact ⟨1, 0, J.zero_mem, by simp⟩
        | mem x hx =>
          obtain ⟨y, hyJ, rfl⟩ := hx
          exact ⟨1, y, hyJ, by simp⟩
        | add x₁ x₂ _ _ hx₁ hx₂ =>
          obtain ⟨s₁, y₁, hy₁, h₁⟩ := hx₁
          obtain ⟨s₂, y₂, hy₂, h₂⟩ := hx₂
          refine ⟨s₁ * s₂, s₂.1 * y₁ + s₁.1 * y₂,
            J.add_mem (J.mul_mem_left _ hy₁) (J.mul_mem_left _ hy₂), ?_⟩
          simp only [Submonoid.coe_mul, map_add, map_mul]
          calc algebraMap B B_loc s₁.1 * algebraMap B B_loc s₂.1 * (x₁ + x₂)
              = algebraMap B B_loc s₂.1 * (algebraMap B B_loc s₁.1 * x₁) +
                  algebraMap B B_loc s₁.1 * (algebraMap B B_loc s₂.1 * x₂) := by ring
            _ = algebraMap B B_loc s₂.1 * algebraMap B B_loc y₁ +
                  algebraMap B B_loc s₁.1 * algebraMap B B_loc y₂ := by rw [h₁, h₂]
        | smul a x _ hx =>
          obtain ⟨s, y, hy, h⟩ := hx
          obtain ⟨⟨a', t⟩, ha⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B p.primeCompl) a
          refine ⟨s * t, a' * y, J.mul_mem_left a' hy, ?_⟩
          simp only [Submonoid.coe_mul, map_mul, smul_eq_mul]
          calc algebraMap B B_loc s.1 * algebraMap B B_loc t.1 * (a * x)
              = (a * algebraMap B B_loc t.1) * (algebraMap B B_loc s.1 * x) := by ring
            _ = algebraMap B B_loc a' * algebraMap B B_loc y := by rw [← ha, h]
      obtain ⟨s, y, hyJ, hsy⟩ := hspan 1 h1
      have hsy' : algebraMap B B_loc s.1 = algebraMap B B_loc y := by simpa [mul_one] using hsy
      obtain ⟨c, hc⟩ :=
        (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid B p.primeCompl) B_loc).mp hsy'
      exact Set.disjoint_left.mp hdisj (Submonoid.mul_mem _ c.2 s.2)
        (by rw [hc]; exact J.mul_mem_left c.1 hyJ)
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJtop
    let m : MaximalSpectrum B_loc := ⟨M, hM⟩
    have hm_eq : (eqv m).val = q :=
      congrArg Subtype.val ((huniq_over.uniq (eqv m)).trans (huniq_over.uniq ⟨q, hq1, hq2⟩).symm)
    rw [← hm_eq, IsLocalization.AtPrime.coe_maximalSpectrumEquivPrimesOver_apply]
    exact fun x hx ↦ Ideal.mem_comap.mpr (hJM (Ideal.mem_map_of_mem _ hx))
  have hloc_q : IsLocalization.AtPrime B_loc q :=
    IsLocalization.isLocalization_atPrime_of_isGreatest_comap_le hgreatest B_loc
  let e_q : Localization.AtPrime q ≃+* B_loc :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B_loc).toRingEquiv
  exact e_q.injective.isDomain e_q.toRingHom

end EisensteinFiber

section Irreducibility

/-- **Main GAP 3 Irreducibility Theorem:**
If `π : Ig ⟶ X₀` is a finite morphism of locally Noetherian schemes, `X₀` is integral, `Ig` is
nonempty with domain stalks, every irreducible component of `Ig` dominates `X₀`, and there is a
unique point `y_ss` of `Ig` above some `x_ss : X₀`, then `IrreducibleSpace Ig`. -/
theorem irreducibleSpace_of_domain_stalks_and_unique_fiber
    {X₀ Ig : Scheme.{0}} [AlgebraicGeometry.IsIntegral X₀] [IsLocallyNoetherian X₀]
    [IsLocallyNoetherian Ig] [Nonempty Ig]
    (π : Ig ⟶ X₀) [IsFinite π]
    (x_ss : X₀)
    (hunique : ∃! y_ss : Ig, π.base y_ss = x_ss)
    (hstalks : ∀ y : Ig, IsDomain (Ig.presheaf.stalk y))
    (hdom : ∀ c ∈ irreducibleComponents (Ig : Type _), ∃ η ∈ c, π.base η = genericPoint X₀) :
    IrreducibleSpace Ig := by
  obtain ⟨y_ss, -, hy_uniq⟩ := hunique
  have (y : Ig) : Unique (minimalPrimes (Ig.presheaf.stalk y)) :=
    have := hstalks y; inferInstance
  have hy_mem_all : ∀ c ∈ irreducibleComponents (Ig : Type _), y_ss ∈ c := by
    intro c hc
    have hclosed : IsClosed (π.base '' c) :=
      π.isClosedMap c (isClosed_of_mem_irreducibleComponents c hc)
    obtain ⟨η, hηc, hηeq⟩ := hdom c hc
    have hgen : genericPoint X₀ ∈ π.base '' c := ⟨η, hηc, hηeq⟩
    have huniv : π.base '' c = Set.univ := by
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have hgen_cl : closure {genericPoint X₀} = Set.univ :=
        IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ (X := X₀)) isClosed_univ
      rw [← hgen_cl]
      exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hgen)
    have hx : x_ss ∈ π.base '' c := huniv ▸ Set.mem_univ x_ss
    obtain ⟨y, hyc, hyx⟩ := hx
    rwa [← hy_uniq y hyx]
  obtain ⟨c₀, hc₀_mem, hc₀_uniq⟩ :=
    TauCeti.AlgebraicGeometry.existsUnique_mem_irreducibleComponents_of_unique_minimalPrime_stalk y_ss
  have hc_eq : ∀ c ∈ irreducibleComponents (Ig : Type _), c = c₀.1 := fun c hc ↦
    congrArg Subtype.val (hc₀_uniq ⟨c, hc⟩ (hy_mem_all c hc))
  have hc₀_univ : (c₀.1 : Set Ig) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    have hyu : y ∈ ⋃₀ irreducibleComponents (Ig : Type _) := by
      rw [sUnion_irreducibleComponents]; exact Set.mem_univ y
    obtain ⟨c, hc, hyc⟩ := hyu
    rwa [hc_eq c hc] at hyc
  have hirr : IsIrreducible (Set.univ : Set Ig) := hc₀_univ ▸ c₀.2.1
  exact @IrreducibleSpace.mk Ig _ ⟨hirr.2⟩ inferInstance

/-- Scheme-level bridge: from an affine open `V_map : Spec B₀ ⟶ X₀` around `x_ss` and its preimage
`W_map : Spec B ⟶ Ig` (`Spec.algebraMap B₀ B ≫ V_map = W_map ≫ π`) satisfying the Eisenstein formal
fiber condition, deduces `∃! y_ss, π.base y_ss = x_ss` and `IsDomain (Ig.presheaf.stalk y_ss)`. -/
theorem unique_fiber_and_isDomain_stalk_of_affine_chart
    {X₀ Ig : Scheme.{0}} (π : Ig ⟶ X₀)
    {B₀ B : Type} [CommRing B₀] [CommRing B] [Algebra B₀ B] [Algebra.IsIntegral B₀ B]
    (V_map : Spec (.of B₀) ⟶ X₀) [IsOpenImmersion V_map]
    (W_map : Spec (.of B) ⟶ Ig) [IsOpenImmersion W_map]
    (hcomm : Spec.algebraMap B₀ B ≫ V_map = W_map ≫ π)
    (hpre : π ⁻¹ᵁ V_map.opensRange = W_map.opensRange)
    {x_ss : X₀} (x₀ : Spec (.of B₀)) (hx₀ : V_map.base x₀ = x_ss)
    [x₀.asIdeal.IsMaximal]
    (k : Type) [Field k]
    [Algebra (Localization.AtPrime x₀.asIdeal) (PowerSeries k)]
    [Module.FaithfullyFlat (Localization.AtPrime x₀.asIdeal) (PowerSeries k)]
    {d : ℕ} (hd : 1 ≤ d)
    (H : PowerSeries (PowerSeries k))
    (hH0 : PowerSeries.coeff 0 H = PowerSeries.X)
    (hHlt : ∀ i < d, PowerSeries.X ∣ PowerSeries.coeff i H)
    (hHd : IsUnit (PowerSeries.coeff d H))
    (e : ((Localization.AtPrime x₀.asIdeal ⊗[B₀] B) ⊗[Localization.AtPrime x₀.asIdeal] PowerSeries k) ≃+*
      (PowerSeries (PowerSeries k) ⧸ Ideal.span {H})) :
    (∃! y_ss : Ig, π.base y_ss = x_ss) ∧
      ∀ y_ss : Ig, π.base y_ss = x_ss → IsDomain (Ig.presheaf.stalk y_ss) := by
  obtain ⟨⟨q₀, ⟨hq₀_p, hq₀_lo⟩, hq₀_uniq⟩, hdom_q⟩ :=
    existsUnique_prime_and_isDomain_stalk_of_formal_eisenstein x₀.asIdeal k hd H hH0 hHlt hHd e
  let qpt₀ : Spec (.of B) := ⟨q₀, hq₀_p⟩
  have hpt_eq (q : Spec (.of B)) : (Spec.algebraMap B₀ B).base q = x₀ ↔ q.asIdeal.LiesOver x₀.asIdeal :=
    ⟨fun h ↦ ⟨(congrArg PrimeSpectrum.asIdeal h).symm⟩,
      fun h ↦ PrimeSpectrum.ext h.over.symm⟩
  have hqpt₀ : (Spec.algebraMap B₀ B).base qpt₀ = x₀ := (hpt_eq qpt₀).mpr hq₀_lo
  have hpi_w (q : Spec (.of B)) : π.base (W_map.base q) = V_map.base ((Spec.algebraMap B₀ B).base q) := by
    have := congrArg (fun f : Spec (.of B) ⟶ X₀ ↦ f.base q) hcomm
    exact this.symm
  refine ⟨⟨W_map.base qpt₀, by dsimp only; rw [hpi_w qpt₀, hqpt₀, hx₀], fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hy_mem : y ∈ W_map.opensRange := by
      rw [← hpre]; exact ⟨x₀, hx₀.trans hy.symm⟩
    obtain ⟨q, hqy⟩ := W_map.mem_opensRange.mp hy_mem
    have hqx₀ : (Spec.algebraMap B₀ B).base q = x₀ :=
      V_map.isOpenEmbedding.injective (by rw [← hpi_w q, hqy, hy, hx₀])
    have hq_eq : q = qpt₀ := PrimeSpectrum.ext (hq₀_uniq q.asIdeal ⟨q.isPrime, (hpt_eq q).mp hqx₀⟩)
    rw [← hqy, hq_eq]
  · have hy_mem : y ∈ W_map.opensRange := by
      rw [← hpre]; exact ⟨x₀, hx₀.trans hy.symm⟩
    obtain ⟨q, hqy⟩ := W_map.mem_opensRange.mp hy_mem
    have hqx₀ : (Spec.algebraMap B₀ B).base q = x₀ :=
      V_map.isOpenEmbedding.injective (by rw [← hpi_w q, hqy, hy, hx₀])
    have : q.asIdeal.IsPrime := q.isPrime
    have hdom : IsDomain (Localization.AtPrime q.asIdeal) :=
      hdom_q q.asIdeal ((hpt_eq q).mp hqx₀)
    have e_stalk : Ig.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal := by
      rw [← hqy]
      exact (asIso (W_map.stalkMap q) ≪≫ Spec.stalkIso (.of B) q).commRingCatIsoToRingEquiv
    exact e_stalk.injective.isDomain e_stalk.toRingHom

end Irreducibility

end Lib.HilbertModularForms.Silliman.Dyadic
