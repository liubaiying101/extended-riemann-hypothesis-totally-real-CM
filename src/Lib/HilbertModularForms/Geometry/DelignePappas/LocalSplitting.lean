module

public import Lib.HilbertModularForms.Geometry.DelignePappas.AdjoinRootPi
public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalDecomp
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Local Unramified Eisenstein Splitting at a Single Prime

Proves `exists_splitting_for_prime`: for a finite extension `L / ℚ_[p]` and an unramified extension
`M / ℚ_[p]` of degree divisible by `f(L/ℚ_[p])`, `𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[L]` decomposes as a finite
product of monogenic Eisenstein algebras `AdjoinRoot (E_v i).poly` whose degrees sum to
`[L : ℚ_[p]]`. Also provides the tensor-over-finite-product equivalence `tensorPiRightEquiv`.
-/

@[expose] public section

noncomputable section

open TensorProduct ValuativeRel IsLocalRing Polynomial TauCeti
open scoped IntermediateField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

def mapEisensteinDatum {K L₀ M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [Algebra K L₀] [Algebra.IsAlgebraic K L₀]
    [ValuativeExtension K L₀] [IsUnramified K L₀]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M] [IsUnramified K M]
    (σ : L₀ →ₐ[K] M) (h : 𝒪[L₀][X]) (hm : h.Monic) (heis : h.IsEisensteinAt 𝓂[L₀])
    (hdeg : 0 < h.natDegree) :
    EisensteinDatum 𝒪[M] 𝓂[M] where
  poly := h.map σ.integerRingHom.toRingHom
  monic := hm.map _
  eisenstein := by
    let := σ.toAlgebra
    have : IsScalarTower K L₀ M := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
    have : ValuativeExtension L₀ M := σ.valuativeExtension
    have : IsUnramified L₀ M := IsUnramified.tower_top K L₀ M
    have hmap_eq : σ.integerRingHom.toRingHom = algebraMap 𝒪[L₀] 𝒪[M] := by
      ext x
      change (σ.integerRingHom x : M) = (algebraMap 𝒪[L₀] 𝒪[M] x : M)
      rw [AlgHom.coe_integerRingHom_apply, Valuation.HasExtension.val_algebraMap]
      rfl
    have hmap : 𝓂[L₀].map (algebraMap 𝒪[L₀] 𝒪[M]) = 𝓂[M] := IsUnramified.map_maximalIdeal
    rw [hmap_eq]
    refine ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    · rw [(hm.map _).leadingCoeff]
      exact Ideal.IsPrime.one_notMem inferInstance
    · rw [hm.natDegree_map] at hn
      rw [coeff_map, ← hmap]
      exact Ideal.mem_map_of_mem _ (heis.mem hn)
    · rw [coeff_map]
      have hirr0 : Irreducible (h.coeff 0) := heis.irreducible_coeff_zero hdeg
      have hirr1 : Irreducible (algebraMap 𝒪[L₀] 𝒪[M] (h.coeff 0)) :=
        IsUnramified.irreducible_algebraMap hirr0
      intro hmem
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[M]
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      rw [sq, mul_assoc] at hq
      rcases hirr1.isUnit_or_isUnit hq with hu | hu
      · exact hπ.not_isUnit hu
      · exact hπ.not_isUnit (isUnit_of_mul_isUnit_left hu)
  pos_deg := by simpa [hm.natDegree_map] using hdeg

theorem exists_splitting_for_prime {p : ℕ} [Fact p.Prime] {d : ℕ} (hd0 : d ≠ 0)
    (M : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension ℚ_[p] M] [IsUnramified ℚ_[p] M]
    (hM_eq : M = unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) d)
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [Module.Finite ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (hf_dvd : inertiaDegree ℚ_[p] L ∣ d) :
    ∃ (I_v : Type) (_ : Fintype I_v) (E_v : I_v → EisensteinDatum 𝒪[M] 𝓂[M]),
      Nonempty ((𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[L]) ≃ₐ[𝒪[M]] ∀ i : I_v, AdjoinRoot (E_v i).poly) ∧
      (∑ i : I_v, (E_v i).poly.natDegree) = Module.finrank ℚ_[p] L := by
  let Ω := AlgebraicClosure ℚ_[p]
  let f := inertiaDegree ℚ_[p] L
  have hf_pos : 0 < f := inertiaDegree_pos
  let L₀ := unramifiedExtension ℚ_[p] L f
  let := finiteIntermediateFieldValuativeRel ℚ_[p] L L₀
  let := finiteIntermediateFieldTopology ℚ_[p] L L₀
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] L L₀
  have := finiteIntermediateField_valuativeExtension ℚ_[p] L L₀
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_natCard_residueField_sub_one L
  have hζ' : IsPrimitiveRoot ζ (Nat.card 𝓀[ℚ_[p]] ^ f - 1) := by
    simpa [f, natCard_residueField ℚ_[p] L] using hζ
  have : IsUnramified ℚ_[p] L₀ := isUnramified_unramifiedExtension_of_isPrimitiveRoot hζ'
  have hL₀_rank : Module.finrank ℚ_[p] L₀ = f :=
    finrank_unramifiedExtension_of_isPrimitiveRoot hf_pos.ne' hζ'
  have hL₀_tot : IsTotallyRamified L₀ L := by
    rw [isTotallyRamified_iff_inertiaDegree_eq_one]
    have ht := inertiaDegree_tower (K := ℚ_[p]) (L := L₀) L
    rw [IsUnramified.inertiaDegree_eq_finrank (K := ℚ_[p]) (L := L₀), hL₀_rank] at ht
    exact Nat.eq_of_mul_eq_mul_left hf_pos (by simpa [f] using ht.symm)
  obtain ⟨a, ha, hu⟩ :=
    (isUnramified_iff_exists_adjoin_eq_top_and_isUnit_aeval_derivative_minpoly
      (K := ℚ_[p]) (L := L₀)).1 inferInstance
  let g := minpoly 𝒪[ℚ_[p]] a
  have hg_monic : g.Monic := minpoly.monic (IsIntegral.of_finite _ a)
  let pb : PowerBasis 𝒪[ℚ_[p]] 𝒪[L₀] := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite _ a) ha
  have haK : ℚ_[p]⟮(a : L₀)⟯ = ⊤ := by
    simpa [Algebra.algebraMap_ofSubsemiring_apply] using
      TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top (K := ℚ_[p]) (L := L₀) ha
  have hg_deg : g.natDegree = f := by
    have hpb := pb.natDegree_minpoly
    rw [PowerBasis.ofAdjoinEqTop'_gen] at hpb
    rw [hpb, ← pb.finrank, finrank_integerRing ℚ_[p] L₀, hL₀_rank]
  let eL₀ : AdjoinRoot g ≃ₐ[𝒪[ℚ_[p]]] 𝒪[L₀] :=
    AdjoinRoot.equiv' g pb (by rw [PowerBasis.ofAdjoinEqTop'_gen, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]) (by
      rw [PowerBasis.ofAdjoinEqTop'_gen]
      exact minpoly.aeval _ _)
  let : Algebra.IsAlgebraic ℚ_[p] L₀ := Algebra.IsAlgebraic.of_finite ℚ_[p] L₀
  have hle_ext (τ : L₀ →ₐ[ℚ_[p]] Ω) : τ.fieldRange ≤ M := by
    rw [τ.fieldRange_eq_unramifiedExtension, IsUnramified.inertiaDegree_eq_finrank, hL₀_rank, hM_eq]
    exact unramifiedExtension_le_of_dvd hd0 hf_dvd
  let I_v := (L₀ →ₐ[ℚ_[p]] M)
  have hσ_inj : Function.Injective (fun σ : I_v ↦ σ (a : L₀)) := fun σ₁ σ₂ h ↦
    TauCeti.IntermediateField.algHom_ext_of_adjoin_eq_top haK (by simpa using h)
  have hI_fin : Finite I_v := by
    have hne : minpoly ℚ_[p] (a : L₀) ≠ 0 :=
      (minpoly.monic (IsIntegral.of_finite ℚ_[p] (a : L₀))).ne_zero
    let toRoot : I_v → (minpoly ℚ_[p] (a : L₀)).rootSet M := fun σ ↦
      ⟨σ (a : L₀), Polynomial.mem_rootSet.mpr ⟨hne, by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩⟩
    exact Finite.of_injective toRoot fun σ₁ σ₂ h ↦ hσ_inj (congrArg Subtype.val h)
  let : Fintype I_v := Fintype.ofFinite _
  let : DecidableEq I_v := Classical.decEq _
  let e_emb : I_v ≃ (L₀ →ₐ[ℚ_[p]] Ω) :=
    { toFun := fun σ ↦ M.val.comp σ
      invFun := fun τ ↦ τ.codRestrict M.toSubalgebra fun x ↦ hle_ext τ ⟨x, rfl⟩
      left_inv := fun σ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun τ ↦ AlgHom.ext fun _ ↦ rfl }
  have hcard : Fintype.card I_v = f := by
    rw [Fintype.card_congr e_emb, AlgHom.card ℚ_[p] L₀ Ω, hL₀_rank]
  let r : I_v → 𝒪[M] := fun σ ↦ σ.integerRingHom a
  have hr_inj : Function.Injective r := fun σ₁ σ₂ h ↦
    hσ_inj (by simpa [r, AlgHom.coe_integerRingHom_apply] using congrArg (fun x : 𝒪[M] ↦ (x : M)) h)
  let gW := g.map (algebraMap 𝒪[ℚ_[p]] 𝒪[M])
  have hgW_monic : gW.Monic := hg_monic.map _
  have hgW_deg : gW.natDegree = Fintype.card I_v := by
    rw [hg_monic.natDegree_map, hg_deg, hcard]
  have hgW_root : ∀ σ : I_v, gW.IsRoot (r σ) := fun σ ↦ by
    rw [IsRoot, eval_map]
    have h0 : eval₂ (algebraMap 𝒪[ℚ_[p]] 𝒪[L₀]) a g = 0 := minpoly.aeval 𝒪[ℚ_[p]] a
    have h1 := congrArg σ.integerRingHom.toRingHom h0
    rw [map_zero, Polynomial.hom_eval₂] at h1
    convert h1 using 2
    exact RingHom.ext fun x ↦ (σ.integerRingHom.commutes x).symm
  have hgW_deriv : ∀ σ : I_v, IsUnit (aeval (r σ) (derivative gW)) := fun σ ↦ by
    rw [show derivative gW = (derivative g).map (algebraMap 𝒪[ℚ_[p]] 𝒪[M]) from
      derivative_map g _]
    rw [aeval_map_algebraMap, aeval_def]
    have h1 : eval₂ (algebraMap 𝒪[ℚ_[p]] 𝒪[M]) (σ.integerRingHom a) (derivative g) =
        σ.integerRingHom.toRingHom (aeval a (derivative g)) := by
      rw [aeval_def, Polynomial.hom_eval₂]
      congr 1; exact RingHom.ext fun x ↦ (σ.integerRingHom.commutes x).symm
    rw [h1]
    exact hu.map σ.integerRingHom.toRingHom
  let eW : (𝒪[M] ⊗[𝒪[ℚ_[p]]] AdjoinRoot g) ≃ₐ[𝒪[M]] AdjoinRoot gW :=
    (AdjoinRoot.tensorAlgEquiv g _ rfl).trans
      (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid 𝒪[ℚ_[p]] 𝒪[M] 𝒪[M]) _ _ (by
        rw [Polynomial.map_map]
        convert Associated.refl gW
        refine RingHom.ext fun x ↦ Subtype.ext ?_
        change ((Algebra.TensorProduct.rid 𝒪[ℚ_[p]] 𝒪[M] 𝒪[M]) (1 ⊗ₜ x) : M) = _
        rw [Algebra.TensorProduct.rid_tmul]
        simp [Algebra.smul_def]))
  let Φ : (𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[L₀]) ≃ₐ[𝒪[M]] (I_v → 𝒪[M]) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl eL₀.symm).trans
      (eW.trans (adjoinRootPiEquiv gW hgW_monic r hr_inj hgW_deg hgW_root hgW_deriv))
  let σ_hom (σ : I_v) : 𝒪[L₀] →ₐ[𝒪[ℚ_[p]]] 𝒪[M] := σ.integerRingHom
  have hΦ (y : 𝒪[L₀]) (σ : I_v) : Φ (1 ⊗ₜ[𝒪[ℚ_[p]]] y) σ = σ_hom σ y := by
    let φ₁ : 𝒪[L₀] →ₐ[𝒪[ℚ_[p]]] 𝒪[M] :=
      ((Pi.evalAlgHom 𝒪[M] _ σ).restrictScalars 𝒪[ℚ_[p]]).comp
        ((Φ.toAlgHom.restrictScalars 𝒪[ℚ_[p]]).comp Algebra.TensorProduct.includeRight)
    have ha_eq : φ₁ a = σ_hom σ a := by
      change Φ (1 ⊗ₜ[𝒪[ℚ_[p]]] a) σ = σ_hom σ a
      have heL₀a : eL₀.symm a = AdjoinRoot.root g := by
        rw [← PowerBasis.ofAdjoinEqTop'_gen (IsIntegral.of_finite _ a) ha]
        exact pb.lift_gen (AdjoinRoot.root g) (by
          rw [PowerBasis.ofAdjoinEqTop'_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      have heWa : eW (1 ⊗ₜ[𝒪[ℚ_[p]]] AdjoinRoot.root g) = AdjoinRoot.root gW := by
        dsimp only [eW, AlgEquiv.trans_apply]
        rw [AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
      simp only [Φ, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      change (adjoinRootPiEquiv gW hgW_monic r hr_inj hgW_deg hgW_root hgW_deriv)
        (eW (1 ⊗ₜ[𝒪[ℚ_[p]]] eL₀.symm a)) σ = _
      rw [heL₀a, heWa, adjoinRootPiEquiv_root]
    have : φ₁ = σ_hom σ := pb.algHom_ext (by simpa [pb] using ha_eq)
    exact congrArg (fun f : 𝒪[L₀] →ₐ[𝒪[ℚ_[p]]] 𝒪[M] ↦ f y) this
  obtain ⟨h₀, ϖ, heis₀, hroot₀, hgen₀, hKgen₀⟩ := hL₀_tot.exists_eisenstein_adjoin_eq_top
  have hϖ : Irreducible ϖ := TauCeti.irreducible_of_eisenstein_adjoin_eq_top h₀ heis₀ ϖ hroot₀ hKgen₀
  let h := minpoly 𝒪[L₀] ϖ
  have hm : h.Monic := minpoly.monic (IsIntegral.of_finite _ ϖ)
  have heis : h.IsEisensteinAt 𝓂[L₀] := hL₀_tot.isEisensteinAt_minpoly hϖ
  have hdeg_pos : 0 < h.natDegree := minpoly.natDegree_pos (IsIntegral.of_finite _ ϖ)
  let pbL : PowerBasis 𝒪[L₀] 𝒪[L] :=
    PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite _ ϖ) hgen₀
  let eL : 𝒪[L] ≃ₐ[𝒪[L₀]] AdjoinRoot h :=
    (AdjoinRoot.equiv' h pbL (by rw [PowerBasis.ofAdjoinEqTop'_gen, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]) (by rw [PowerBasis.ofAdjoinEqTop'_gen]; exact minpoly.aeval _ _)).symm
  have heL : eL ϖ = AdjoinRoot.root h := by
    rw [← PowerBasis.ofAdjoinEqTop'_gen (IsIntegral.of_finite _ ϖ) hgen₀]
    exact pbL.lift_gen _ (by
      rw [PowerBasis.ofAdjoinEqTop'_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have : IsScalarTower 𝒪[ℚ_[p]] 𝒪[L₀] 𝒪[L] :=
    .of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] L₀ L x)
  let Ψ := tensorAdjoinRootPiEquiv Φ σ_hom hΦ h ϖ eL heL
  let E_v (σ : I_v) : EisensteinDatum 𝒪[M] 𝓂[M] :=
    mapEisensteinDatum (K := ℚ_[p]) σ h hm heis hdeg_pos
  refine ⟨I_v, inferInstance, E_v, ⟨Ψ⟩, ?_⟩
  have hdeg_each (σ : I_v) : (E_v σ).poly.natDegree = Module.finrank L₀ L := by
    change (h.map (σ_hom σ).toRingHom).natDegree = Module.finrank L₀ L
    have hpb := pbL.natDegree_minpoly
    rw [PowerBasis.ofAdjoinEqTop'_gen] at hpb
    rw [hm.natDegree_map, hpb, ← pbL.finrank, finrank_integerRing]
  simp_rw [hdeg_each, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard, ← hL₀_rank]
  exact Module.finrank_mul_finrank ℚ_[p] L₀ L

def tensorPiRightEquiv {R W ι : Type*} [CommRing R] [CommRing W] [Algebra R W]
    [Fintype ι] [DecidableEq ι] (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] :
    (W ⊗[R] ∀ i, B i) ≃ₐ[W] (∀ i, W ⊗[R] B i) :=
  let f_to : (W ⊗[R] ∀ i, B i) →ₐ[W] ∀ i, W ⊗[R] B i :=
    AlgHom.pi fun i ↦
      { __ := (Algebra.TensorProduct.map (AlgHom.id R W) (Pi.evalAlgHom R B i)).toRingHom
        commutes' w := by simp [Algebra.TensorProduct.algebraMap_apply] }
  let l_inv (i : ι) : (W ⊗[R] B i) →ₗ[W] (W ⊗[R] ∀ j, B j) :=
    let g : (W ⊗[R] B i) →ₗ[R] (W ⊗[R] ∀ j, B j) := LinearMap.lTensor W (LinearMap.single R B i)
    { __ := g
      map_smul' w x := by
        induction x using TensorProduct.inductionOn with
        | tmul w₁ b =>
          change g ((w * w₁) ⊗ₜ[R] b) = w • g (w₁ ⊗ₜ[R] b)
          simp only [g, LinearMap.lTensor_tmul]; rfl
        | add x y hx hy =>
          change g (w • (x + y)) = w • g (x + y)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy }
  let f_inv : (∀ i, W ⊗[R] B i) →ₐ[W] (W ⊗[R] ∀ i, B i) :=
    AlgHom.ofLinearMap (∑ i : ι, (l_inv i).comp (LinearMap.proj i))
      (by
        simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, Pi.one_apply]
        have h1 : (1 : ∀ i, B i) = ∑ i, Pi.single i (1 : B i) := by ext j; simp
        rw [Algebra.TensorProduct.one_def, h1, TensorProduct.tmul_sum]; rfl)
      (by
        intro f g
        simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_eq_single v (fun w _ hwv ↦ ?_) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        · induction (f v) using TensorProduct.inductionOn with
          | tmul w₁ b₁ =>
            induction (g v) using TensorProduct.inductionOn with
            | tmul w₂ b₂ =>
              rw [Algebra.TensorProduct.tmul_mul_tmul]
              change (w₁ * w₂) ⊗ₜ[R] Pi.single v (b₁ * b₂) =
                (w₁ ⊗ₜ[R] Pi.single v b₁) * (w₂ ⊗ₜ[R] Pi.single v b₂)
              rw [Algebra.TensorProduct.tmul_mul_tmul]
              refine congrArg (fun x : ∀ u, B u ↦ (w₁ * w₂) ⊗ₜ[R] x) ?_
              funext u; by_cases hu : u = v
              · subst hu; simp only [Pi.mul_apply, Pi.single_eq_same]
              · simp only [Pi.mul_apply, Pi.single_eq_of_ne hu, mul_zero]
            | add x y hx hy => simp [mul_add, hx, hy]
          | add x y hx hy => simp [add_mul, map_add, hx, hy]
        · induction (f v) using TensorProduct.inductionOn with
          | tmul w₁ b₁ =>
            induction (g w) using TensorProduct.inductionOn with
            | tmul w₂ b₂ =>
              change (w₁ ⊗ₜ[R] Pi.single v b₁) * (w₂ ⊗ₜ[R] Pi.single w b₂) = 0
              have h0 : Pi.single v b₁ * Pi.single w b₂ = 0 := by
                funext u; by_cases hu : u = v
                · subst hu; simp only [Pi.mul_apply, Pi.single_eq_of_ne hwv.symm, mul_zero,
                    Pi.zero_apply]
                · simp only [Pi.mul_apply, Pi.single_eq_of_ne hu, zero_mul, Pi.zero_apply]
              rw [Algebra.TensorProduct.tmul_mul_tmul, h0, TensorProduct.tmul_zero]
            | add x y hx hy => simp [mul_add, hx, hy]
          | add x y hx hy => simp [add_mul, map_add, hx, hy])
  AlgEquiv.ofAlgHom f_to f_inv
    (by
      ext f v
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      rw [show f_inv f = ∑ w : ι, l_inv w (f w) from by dsimp [f_inv]; simp]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single v]
      · induction (f v) using TensorProduct.inductionOn with
        | tmul w b => simp [f_to, l_inv, Pi.single_eq_same]
        | add x y hx hy => simp [map_add, hx, hy]
      · intro w _ hwv
        induction (f w) using TensorProduct.inductionOn with
        | tmul w₁ b => simp [f_to, l_inv, Pi.single_eq_of_ne (Ne.symm hwv)]
        | add x y hx hy => simp [map_add, hx, hy]
      · intro hv; exact absurd (Finset.mem_univ v) hv)
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · ext g
        change f_inv (f_to (1 ⊗ₜ[R] g)) = 1 ⊗ₜ[R] g
        rw [show f_inv (f_to (1 ⊗ₜ[R] g)) = ∑ v : ι, l_inv v (f_to (1 ⊗ₜ[R] g) v) from by
          dsimp [f_inv]; simp]
        have hsing (v : ι) : l_inv v (f_to (1 ⊗ₜ[R] g) v) = 1 ⊗ₜ[R] Pi.single v (g v) := by
          simp [f_to, l_inv]
        simp_rw [hsing, ← TensorProduct.tmul_sum, Finset.univ_sum_single])

end Lib.HilbertModularForms.Geometry.DelignePappas
