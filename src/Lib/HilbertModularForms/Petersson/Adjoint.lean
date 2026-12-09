module

public import Lib.HilbertModularForms.Hecke.CosetDecomp
public import Lib.HilbertModularForms.Interface.HilbertNewforms
public import Lib.HilbertModularForms.Petersson.InnerProduct
import Lib.HilbertModularForms.Petersson.Basic
import Mathlib.Tactic.TypeStar

/-!
# Petersson adjoints of diamond and good Hecke operators

Proves unitarity of `diamond 𝔫 𝔞` (`diamond_unitary`), the double-coset adjoint formula
`heckeOperator_adjoint_inv`, and the good-prime Hecke adjointness
`⟨heckeT k 𝔫 𝔮 f, g⟩ = (charOnIdeal χ 𝔮)⁻¹ * ⟨f, heckeT k 𝔫 𝔮 g⟩` for `𝔮 ∤ 𝔫` (`heckeT_adjoint`),
assembling `peterssonData : PeterssonData F k 𝔫`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Local Weyl-element matrix `[[0, -1], [1, 0]]` at `𝔮` and `1` at all other finite places. -/
def swapAtPlace (𝔮 : HeightOneSpectrum (𝓞 F)) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  singlePlaceGL 𝔮 ⟨!![0, -1; 1, 0], !![0, 1; -1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

open Classical in omit [IsTotallyReal F] in
private theorem singlePlaceMatrix_apply_self (𝔮 : HeightOneSpectrum (𝓞 F)) (M : Matrix (Fin 2) (Fin 2) (New.LocField 𝔮)) (i j : Fin 2) :
    singlePlaceMatrix 𝔮 M i j 𝔮 = M i j := by change (if h : 𝔮 = 𝔮 then h ▸ M i j else _) = _; simp

open Classical in omit [IsTotallyReal F] in
private theorem singlePlaceMatrix_apply_ne {𝔮 v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔮) (M : Matrix (Fin 2) (Fin 2) (New.LocField 𝔮)) (i j : Fin 2) :
    singlePlaceMatrix 𝔮 M i j v = if i = j then 1 else 0 := by change (if h : v = 𝔮 then h ▸ M i j else _) = _; rw [dite_eq_right hv]

omit [IsTotallyReal F] in private theorem swapAtPlace_inv (𝔮 : HeightOneSpectrum (𝓞 F)) :
    (swapAtPlace 𝔮)⁻¹ = singlePlaceGL 𝔮 ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
      by ext a b; fin_cases a <;> fin_cases b <;> simp, by ext a b; fin_cases a <;> fin_cases b <;> simp⟩ := by rw [swapAtPlace, ← map_inv]; rfl

omit [IsTotallyReal F] in private theorem single_mem_completedIdeal_of_not_dvd {𝔫 : (Ideal (𝓞 F))⁰} {𝔮 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1) {y : 𝔮.adicCompletion F} (hy : y ∈ 𝔮.adicCompletionIntegers F) :
    (⟨single F 𝔮 y, (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr hy)⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0, single_mem_finiteAdelicIdeal_iff,
    show FractionalIdeal.count F 𝔮 (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) = 0 from by
      rw [FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔫0).mpr hndvd, neg_zero, WithZero.exp_zero]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F _).mp hy

theorem swapAtPlace_mem_K1 {𝔫 : (Ideal (𝓞 F))⁰} {𝔮 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1) : swapAtPlace 𝔮 ∈ K1 𝔫 := by
  let _ := ‹NumberField.IsTotallyReal F›; rw [K1, mem_level1_iff]
  have hmat (M : Matrix (Fin 2) (Fin 2) (New.LocField 𝔮)) (hM : ∀ i j, M i j ∈ 𝔮.adicCompletionIntegers F) (i j : Fin 2) :
      singlePlaceMatrix 𝔮 M i j ∈ integralAdeles (𝓞 F) F := (mem_integralAdeles).mpr fun v ↦ by
    by_cases hv : v = 𝔮
    · subst hv; rw [singlePlaceMatrix_apply_self]; exact hM i j
    · rw [singlePlaceMatrix_apply_ne hv]; split_ifs <;> simp [one_mem, zero_mem]
  have hg : ∀ i j, ((swapAtPlace 𝔮 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
    hmat _ fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [zero_mem, one_mem]
  have hginv : ∀ i j, (↑(swapAtPlace 𝔮)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [swapAtPlace_inv]; exact hmat !![0, 1; -1, 0] fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [zero_mem, one_mem]
  have hmk {x : integralAdeles (𝓞 F) F} {y : 𝔮.adicCompletion F} (hy : y ∈ 𝔮.adicCompletionIntegers F)
      (hself : (x : 𝔸ᶠ[𝓞 F, F]) 𝔮 = y) (hne : ∀ v ≠ 𝔮, (x : 𝔸ᶠ[𝓞 F, F]) v = 0) : x ∈ completedIdeal F 𝔫.1 := by
    have hx : x = ⟨single F 𝔮 y, (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr hy)⟩ := by
      apply Subtype.ext; apply DFunLike.coe_injective; funext v; by_cases hv : v = 𝔮
      · subst hv; simpa [single_apply_self] using hself
      · simpa [single_apply_of_ne hv] using hne v hv
    exact hx ▸ single_mem_completedIdeal_of_not_dvd hndvd hy
  refine ⟨hg, hginv,
    hmk (one_mem _) (by change singlePlaceMatrix 𝔮 !![0, -1; 1, 0] 1 0 𝔮 = 1; rw [singlePlaceMatrix_apply_self]; simp)
      (fun v hv ↦ by change singlePlaceMatrix 𝔮 !![0, -1; 1, 0] 1 0 v = 0; rw [singlePlaceMatrix_apply_ne hv]; simp),
    hmk (neg_mem (one_mem _)) (by change singlePlaceMatrix 𝔮 !![0, -1; 1, 0] 1 1 𝔮 - 1 = -1; rw [singlePlaceMatrix_apply_self]; simp)
      (fun v hv ↦ by change singlePlaceMatrix 𝔮 !![0, -1; 1, 0] 1 1 v - 1 = 0; rw [singlePlaceMatrix_apply_ne hv]; simp)⟩

theorem swapAtPlace_conj_diag_primeUniformizer (𝔮 : HeightOneSpectrum (𝓞 F)) :
    let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime
    swapAtPlace 𝔮 * diagGL ϖ 1 * (swapAtPlace 𝔮)⁻¹ = diagGL 1 ϖ := by
  let _ := ‹NumberField.IsTotallyReal F›; intro ϖ; apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  have hs : ((swapAtPlace 𝔮 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix _ _ _) = singlePlaceMatrix 𝔮 !![0, -1; 1, 0] := rfl
  have hsi : (↑(swapAtPlace 𝔮)⁻¹ : Matrix _ _ _) = singlePlaceMatrix 𝔮 !![0, 1; -1, 0] := by rw [swapAtPlace_inv]; rfl
  have hdiag (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(a : 𝔸ᶠ[𝓞 F, F]), 0; 0, (b : 𝔸ᶠ[𝓞 F, F])] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [diagGL, TauCeti.diagGL_apply]
  rw [Units.val_mul, Units.val_mul, hs, hsi, hdiag, hdiag]
  change (∑ k : Fin 2, (singlePlaceMatrix 𝔮 !![0, -1; 1, 0] * !![(ϖ : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1]) i k * singlePlaceMatrix 𝔮 !![0, 1; -1, 0] k j) v = (!![1, 0; 0, (ϖ : 𝔸ᶠ[𝓞 F, F])] i j) v
  simp only [Fin.sum_univ_two, Matrix.mul_apply, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v = 𝔮
  · subst hv; fin_cases i <;> fin_cases j <;> simp [singlePlaceMatrix_apply_self, FiniteAdeleRing.zero_apply, FiniteAdeleRing.one_apply]
  · have h1 := primeUniformizer_apply_ne (primeIdeal0 𝔮) 𝔮.isPrime (hv : v ≠ primePlace (primeIdeal0 𝔮) 𝔮.isPrime)
    fin_cases i <;> fin_cases j <;> simp [singlePlaceMatrix_apply_ne hv, FiniteAdeleRing.zero_apply, FiniteAdeleRing.one_apply, show (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 from h1]

omit [IsTotallyReal F] in private theorem scalarGL_mem_center (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    scalarGL x ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
  Subgroup.mem_center_iff.mpr fun g ↦ by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

omit [IsTotallyReal F] in private theorem diagGL_inv_first (a : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a 1)⁻¹ = scalarGL a⁻¹ * diagGL 1 a := by
  have h1 : diagGL 1 a * diagGL a 1 = scalarGL a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]
  exact inv_eq_of_mul_eq_one_left (by rw [mul_assoc, h1, ← map_mul, inv_mul_cancel, map_one])

omit [IsTotallyReal F] in private theorem map_conj_eq_self_of_mem {H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} {x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hx : x ∈ H) : H.map (MulAut.conj x).toMonoidHom = H := by
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ H.mul_mem (H.mul_mem hx hz) (H.inv_mem hx), fun hy ↦ ⟨x⁻¹ * y * x, H.mul_mem (H.mul_mem (H.inv_mem hx) hy) hx, by group⟩⟩

omit [IsTotallyReal F] in private theorem map_conj_comp (a b : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj (a * b)).toMonoidHom := by
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hzy⟩ ↦ ⟨w, hw, by rw [← hzy]; group⟩, fun ⟨w, hw, hwy⟩ ↦ ⟨b * w * b⁻¹, ⟨w, hw, rfl⟩, by rw [← hwy]; group⟩⟩

omit [IsTotallyReal F] in private theorem map_conj_central_mul {z a : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hz : z ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    H.map (MulAut.conj (z * a)).toMonoidHom = H.map (MulAut.conj a).toMonoidHom := by
  have hcz := Subgroup.mem_center_iff.mp hz; ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hstep (w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : z * a * w * (z * a)⁻¹ = a * w * a⁻¹ := by
    rw [show z * a * w * (z * a)⁻¹ = z * (a * w * a⁻¹) * z⁻¹ by group, ← hcz (a * w * a⁻¹), mul_assoc, mul_inv_cancel, mul_one]
  exact ⟨fun ⟨w, hw, hwy⟩ ↦ ⟨w, hw, hwy ▸ (hstep w).symm⟩, fun ⟨w, hw, hwy⟩ ↦ ⟨w, hw, hwy ▸ hstep w⟩⟩

theorem diamond_unitary {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (f g : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 ⟨diamond 𝔫 𝔞 f.1, diamond_mem_CuspForms 𝔞 f.2⟩
      ⟨diamond 𝔫 𝔞 g.1, diamond_mem_CuspForms 𝔞 g.2⟩ = peterssonInner k 𝔫 f g := by
  have hopen := isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) := fun v ↦ Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hconj : (K1 𝔫).map (MulAut.conj (scalarGL (primeToIdele 𝔫 𝔞))).toMonoidHom = K1 𝔫 := by
    have h := map_conj_central_mul (a := 1) (scalarGL_mem_center (primeToIdele 𝔫 𝔞)) (K1 𝔫)
    rwa [mul_one, show (MulAut.conj (1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom = MonoidHom.id _ from by ext; simp, Subgroup.map_id] at h
  have hrt := peterssonInnerLevel_rightTranslate hopen (isCompact_level1 F 𝔫.1) (scalarGL (primeToIdele 𝔫 𝔞)) f.2 g.2
  rw [hconj] at hrt; exact hrt

private theorem rightTranslate_mem_CuspForms {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {f : AdelicFn F} (hf : f ∈ CuspForms k U) : rightTranslate h f ∈ CuspForms k (U.map (MulAut.conj h).toMonoidHom) := by
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ ?_, mem_invariantSubmodule_iff.mpr fun u hu z x ↦ ?_⟩,
      fun x ↦ hf.1.1.2 (x * h)⟩, fun x ↦ hf.1.2 (x * h)⟩, fun x ↦ hf.2 (x * h)⟩
  · simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (x * h)
  · rcases Subgroup.mem_map.mp hu with ⟨y, hy, rfl⟩; change f z (x * (h * y * h⁻¹) * h) = f z (x * h)
    rw [show x * (h * y * h⁻¹) * h = (x * h) * y by group]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 y hy z (x * h)

private theorem CuspForms_antitone {k : ℤ} {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h : U₁ ≤ U₂) :
    CuspForms (F := F) k U₂ ≤ CuspForms k U₁ := fun _ hf ↦ ⟨ModularForms_antitone k h hf.1, hf.2⟩

omit [IsTotallyReal F] in private theorem isOpen_map_conj {H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (H : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsOpen ((H.map (MulAut.conj x).toMonoidHom : Subgroup _) : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  have heq : (H.map (MulAut.conj x).toMonoidHom : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = (fun y ↦ x⁻¹ * y * x) ⁻¹' (H : Set _) := by
    ext y; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx]; simpa [mul_assoc] using hz, fun hy ↦ ⟨x⁻¹ * y * x, hy, by group⟩⟩
  rw [heq]; exact hopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)

omit [IsTotallyReal F] in private theorem relIndex_pos_of_isOpen_le {U K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt : IsCompact (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : 0 < U.relIndex K := by
  have : DiscreteTopology (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ U) := QuotientGroup.discreteTopology hopen
  let S := (QuotientGroup.mk : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → _ ⧸ U) '' (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
  have : Finite S := ((hcpt.image QuotientGroup.continuous_mk).finite_of_discrete).to_subtype
  have : Finite (K ⧸ U.subgroupOf K) := Finite.of_injective
    (fun q : K ⧸ U.subgroupOf K ↦ (⟨QuotientGroup.mk ((q.out : K) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      ((q.out : K) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), (q.out : K).2, rfl⟩ : S))
    fun q₁ q₂ h ↦ by have hq := QuotientGroup.eq.mp (congrArg Subtype.val h); rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]; exact hq
  rw [Subgroup.relIndex, Subgroup.index]; exact Nat.card_pos

private theorem peterssonInnerLevel_sum_left {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {ι : Type*} (s : Finset ι) (φ : ι → AdelicFn F) (hφ : ∀ i ∈ s, φ i ∈ CuspForms k U) {g : AdelicFn F} (hg : g ∈ CuspForms k U) :
    peterssonInnerLevel k U (∑ i ∈ s, φ i) g = ∑ i ∈ s, peterssonInnerLevel k U (φ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [peterssonInnerLevel_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, peterssonInnerLevel_add_left hopen hcpt
      (hφ a (Finset.mem_insert_self a s)) (Submodule.sum_mem _ fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)) hg, ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

omit [IsTotallyReal F] in private theorem centerIn_map_conj (H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    centerIn (H.map (MulAut.conj x).toMonoidHom) = centerIn H := by
  have hcent_diag {γ : GL (Fin 2) F} (hγ : γ ∈ Subgroup.center (GL (Fin 2) F)) : diagEmb γ ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    have hcomm := Subgroup.mem_center_iff.mp hγ
    have h1 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F)) (hcomm (Matrix.GeneralLinearGroup.upperRightHom (1 : F)))
    have h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 0
    have h0011 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
      have h := congrFun (congrFun h1 0) 1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.upperRightHom_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul] at h
      exact (add_right_cancel (by rw [add_comm, h])).symm
    let sw : GL (Fin 2) F := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have h01 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
      have h2 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F)) (hcomm sw)
      simpa [sw, Matrix.mul_apply, Fin.sum_univ_two, h10] using (congrFun (congrFun h2 0) 0).symm
    rw [Subgroup.mem_center_iff]; intro y; apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h0011, mul_comm]
  ext γ; simp only [centerIn, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨hγ, y, hy, hyx⟩ ↦ ⟨hγ, ?_⟩, fun ⟨hγ, hy⟩ ↦ ⟨hγ, diagEmb γ, hy, by rw [Subgroup.mem_center_iff.mp (hcent_diag hγ) x, mul_assoc, mul_inv_cancel, mul_one]⟩⟩
  rwa [← show y = diagEmb γ from by calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
    _ = x⁻¹ * (diagEmb γ * x) := by rw [hyx, mul_assoc]
    _ = diagEmb γ := by rw [← Subgroup.mem_center_iff.mp (hcent_diag hγ) x, inv_mul_cancel_left]]

omit [IsTotallyReal F] in private theorem relIndex_inf_conj (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    [Fintype (DecompQuotient K K g₀)] : (K ⊓ K.map (MulAut.conj g₀).toMonoidHom).relIndex K = Fintype.card (DecompQuotient K K g₀) := by
  rw [Subgroup.relIndex, ← Nat.card_eq_fintype_card]; congr 1; ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv, and_iff_right x.2]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ by rwa [← hwx, show g₀⁻¹ * (g₀ * w * g₀⁻¹) * g₀ = w by group], fun hx ↦ ⟨g₀⁻¹ * x * g₀, hx, by group⟩⟩

private theorem heckeOperator_conj_term {k : ℤ} {K U M : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hUK : U ≤ K) (hU_open : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hU_cpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hM_eq : M = K ⊓ K.map (MulAut.conj g₀⁻¹).toMonoidHom) (hM_cpt : IsCompact (M : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    [Fintype (DecompQuotient K K g₀)] (v : DecompQuotient K K g₀)
    (hUv_le : U ≤ (K ⊓ K.map (MulAut.conj g₀).toMonoidHom).map (MulAut.conj (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom)
    {f g : AdelicFn F} (hf : f ∈ CuspForms k K) (hg : g ∈ CuspForms k K) :
    ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ) * ((centerIn U).relIndex (centerIn K) : ℂ) *
      peterssonInnerLevel k U (rightTranslate ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) f) g =
    (U.relIndex K : ℂ) * peterssonInnerLevel k M f (rightTranslate g₀⁻¹ g) := by
  let hv := (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀; let Uv := U.map (MulAut.conj hv⁻¹).toMonoidHom
  have hK_inf : (K ⊓ K.map (MulAut.conj g₀).toMonoidHom).map (MulAut.conj (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom = K ⊓ K.map (MulAut.conj hv).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj _).injective, map_conj_eq_self_of_mem v.out.2, map_conj_comp]
  have hU_le_Kinf : U ≤ K ⊓ K.map (MulAut.conj hv).toMonoidHom := hUv_le.trans_eq hK_inf
  have hM_conj : (K ⊓ K.map (MulAut.conj hv).toMonoidHom).map (MulAut.conj hv⁻¹).toMonoidHom = M := by
    rw [hM_eq, Subgroup.map_inf _ _ _ (MulAut.conj hv⁻¹).injective]
    conv_lhs => arg 1; rw [← map_conj_eq_self_of_mem v.out.2, map_conj_comp, show hv⁻¹ * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = g₀⁻¹ by simp [hv]]
    rw [map_conj_comp, inv_mul_cancel, show (MulAut.conj (1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom = MonoidHom.id _ from by ext; simp, Subgroup.map_id, inf_comm]
  have hrt2 : rightTranslate hv⁻¹ g = rightTranslate g₀⁻¹ g := by
    ext z x; change g z (x * (g₀⁻¹ * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹)) = g z (x * g₀⁻¹); rw [← mul_assoc]; exact mem_invariantSubmodule_iff.mp hg.1.1.1.2 _ (K.inv_mem v.out.2) z _
  have hrt_eq := peterssonInnerLevel_rightTranslate hU_open hU_cpt hv⁻¹ (CuspForms_antitone (hU_le_Kinf.trans inf_le_right) (rightTranslate_mem_CuspForms hv hf)) (CuspForms_antitone hUK hg)
  rw [show rightTranslate hv⁻¹ (rightTranslate hv f) = f from by ext z x; simp [rightTranslate, mul_assoc], hrt2] at hrt_eq
  have hle_M := peterssonInnerLevel_le_subgroup ((Subgroup.map_mono hU_le_Kinf).trans_eq hM_conj) (isOpen_map_conj hU_open hv⁻¹) hM_cpt
    (CuspForms_antitone (hM_eq ▸ inf_le_left) hf) (CuspForms_antitone (hM_eq ▸ inf_le_right) (rightTranslate_mem_CuspForms g₀⁻¹ hg))
  have hc_eq : (centerIn Uv).relIndex (centerIn M) = (centerIn U).relIndex (centerIn K) := by
    have hci (A B : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : centerIn (A ⊓ B) = centerIn A ⊓ centerIn B := by ext γ; simp [centerIn]; tauto
    rw [centerIn_map_conj, hM_eq, hci, centerIn_map_conj, inf_idem]
  have hidx_K : (K ⊓ K.map (MulAut.conj hv).toMonoidHom).relIndex K = Fintype.card (DecompQuotient K K g₀) := by
    rw [← relIndex_inf_conj K g₀, ← hK_inf]
    have h := Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom) (K ⊓ K.map (MulAut.conj g₀).toMonoidHom) K (MulAut.conj _).injective
    rwa [map_conj_eq_self_of_mem v.out.2] at h
  have hmul_idx : Uv.relIndex M * Fintype.card (DecompQuotient K K g₀) = U.relIndex K := by
    rw [← hM_conj, Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj hv⁻¹).toMonoidHom) _ _ (MulAut.conj hv⁻¹).injective, ← hidx_K]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hU_le_Kinf inf_le_left
  rw [hrt_eq, hc_eq] at hle_M
  rw [mul_assoc, hle_M, ← mul_assoc, mul_comm ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ), ← Nat.cast_mul, hmul_idx]

private theorem peterssonInnerLevel_heckeOperator_left {k : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt : IsCompact (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f g : AdelicFn F} (hf : f ∈ CuspForms k K) (hg : g ∈ CuspForms k K) :
    peterssonInnerLevel k K (heckeOperator g₀ K f) g = peterssonInnerLevel k (K ⊓ K.map (MulAut.conj g₀⁻¹).toMonoidHom) f (rightTranslate g₀⁻¹ g) := by
  have hfin : Finite (DecompQuotient K K g₀) := finite_decompQuotient_of_isOpen_isCompact hopen hcpt g₀
  let : Fintype (DecompQuotient K K g₀) := Fintype.ofFinite _
  let M : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := K ⊓ K.map (MulAut.conj g₀⁻¹).toMonoidHom
  let F_sub : DecompQuotient K K g₀ → Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := fun v ↦ (K ⊓ K.map (MulAut.conj g₀).toMonoidHom).map (MulAut.conj (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom
  let U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := ⨅ v, F_sub v
  have hUK : U ≤ K := by obtain ⟨v₀⟩ := (inferInstance : Nonempty (DecompQuotient K K g₀)); exact (iInf_le F_sub v₀).trans ((Subgroup.map_mono inf_le_left).trans_eq (map_conj_eq_self_of_mem v₀.out.2))
  have hU_open : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [show (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = ⋂ v, (F_sub v : Set _) from by ext y; simp [U]]; exact isOpen_iInter_of_finite fun _ ↦ isOpen_map_conj (hopen.inter (isOpen_map_conj hopen g₀)) _
  have hU_cpt := hcpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen U hU_open) hUK
  have hM_cpt := hcpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen M (hopen.inter (isOpen_map_conj hopen g₀⁻¹))) inf_le_left
  have hsum_eq : peterssonInnerLevel k U (heckeOperator g₀ K f) g = ∑ v : DecompQuotient K K g₀, peterssonInnerLevel k U (rightTranslate ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) f) g := by
    rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply]; refine peterssonInnerLevel_sum_left hU_open hU_cpt Finset.univ _ (fun v _ ↦ ?_) (CuspForms_antitone hUK hg)
    have hle : U ≤ K ⊓ K.map (MulAut.conj ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀)).toMonoidHom :=
      (iInf_le F_sub v).trans_eq (by dsimp only [F_sub]; rw [Subgroup.map_inf _ _ _ (MulAut.conj _).injective, map_conj_eq_self_of_mem v.out.2, map_conj_comp])
    exact CuspForms_antitone (hle.trans inf_le_right) (rightTranslate_mem_CuspForms _ hf)
  have htot : ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ) * (U.relIndex K : ℂ) * peterssonInnerLevel k K (heckeOperator g₀ K f) g =
      ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ) * (U.relIndex K : ℂ) * peterssonInnerLevel k M f (rightTranslate g₀⁻¹ g) := by
    rw [mul_assoc, ← peterssonInnerLevel_le_subgroup hUK hU_open hcpt (heckeOperator_mem_CuspForms hf) hg, hsum_eq, Finset.mul_sum, Finset.mul_sum]
    have hsum_term := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ heckeOperator_conj_term g₀ hUK hU_open hU_cpt rfl hM_cpt v (iInf_le F_sub v) hf hg
    have hassoc : (∑ x : DecompQuotient K K g₀, ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ) * (((centerIn U).relIndex (centerIn K) : ℂ) * peterssonInnerLevel k U (rightTranslate ((x.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) f) g)) =
      ∑ x : DecompQuotient K K g₀, ((Fintype.card (DecompQuotient K K g₀) : ℕ) : ℂ) * ((centerIn U).relIndex (centerIn K) : ℂ) * peterssonInnerLevel k U (rightTranslate ((x.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g₀) f) g := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hassoc, hsum_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (Nat.cast_ne_zero.mpr (relIndex_pos_of_isOpen_le hU_open hcpt).ne')) htot

theorem heckeOperator_adjoint_inv {k : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt : IsCompact (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hidx : (K ⊓ K.map (MulAut.conj g₀).toMonoidHom).relIndex K = (K ⊓ K.map (MulAut.conj g₀⁻¹).toMonoidHom).relIndex K)
    {f g : AdelicFn F} (hf : f ∈ CuspForms k K) (hg : g ∈ CuspForms k K) :
    peterssonInnerLevel k K (heckeOperator g₀ K f) g = peterssonInnerLevel k K f (heckeOperator g₀⁻¹ K g) := by
  have _ := hidx; have h1 := peterssonInnerLevel_heckeOperator_left hopen hcpt g₀ hf hg
  have h2 := congrArg (starRingEnd ℂ) (peterssonInnerLevel_heckeOperator_left hopen hcpt g₀⁻¹ hg hf)
  simp only [peterssonInnerLevel_conj_symm, inv_inv] at h2
  let M' : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := K ⊓ K.map (MulAut.conj g₀).toMonoidHom
  have hM'_open : IsOpen (M' : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := hopen.inter (isOpen_map_conj hopen g₀)
  have hmap : M'.map (MulAut.conj g₀⁻¹).toMonoidHom = K ⊓ K.map (MulAut.conj g₀⁻¹).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g₀⁻¹).injective, map_conj_comp, inv_mul_cancel,
      show (MulAut.conj (1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).toMonoidHom = MonoidHom.id _ from by ext; simp, Subgroup.map_id, inf_comm]
  have hrt := peterssonInnerLevel_rightTranslate hM'_open (hcpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen M' hM'_open) inf_le_left) g₀⁻¹
    (CuspForms_antitone inf_le_right (rightTranslate_mem_CuspForms g₀ hf)) (CuspForms_antitone inf_le_left hg)
  rw [hmap, show rightTranslate g₀⁻¹ (rightTranslate g₀ f) = f from by ext z x; simp [rightTranslate, mul_assoc]] at hrt; rw [h1, h2, ← hrt]

theorem heckeOperator_inv_eq_char_inv_smul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {𝔮 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1) {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔫 χ) :
    let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime
    heckeOperator (diagGL ϖ 1)⁻¹ (K1 𝔫) g = (charOnIdeal χ 𝔮.asIdeal)⁻¹ • heckeOperator (diagGL ϖ 1) (K1 𝔫) g := by
  intro ϖ; have hfin1 := finite_decompQuotient_K1 𝔫 (diagGL ϖ 1); have hfin2 := finite_decompQuotient_K1 𝔫 (diagGL 1 ϖ)
  have hfin3 := finite_decompQuotient_K1 𝔫 (scalarGL ϖ⁻¹ * diagGL 1 ϖ)
  have hcent_mul : heckeOperator (scalarGL ϖ⁻¹ * diagGL 1 ϖ) (K1 𝔫) g = rightTranslate (scalarGL ϖ⁻¹) (heckeOperator (diagGL 1 ϖ) (K1 𝔫) g) := by
    let : Fintype (DecompQuotient (K1 𝔫) (K1 𝔫) (diagGL 1 ϖ)) := Fintype.ofFinite _
    have hcent := Subgroup.mem_center_iff.mp (scalarGL_mem_center ϖ⁻¹)
    have hsum_left := heckeOperator_eq_sum_of_leftCosets
        (fun v : DecompQuotient (K1 𝔫) (K1 𝔫) (diagGL 1 ϖ) ↦ scalarGL ϖ⁻¹ * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ))
        (fun v ↦ mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, (K1 𝔫).one_mem, by rw [mul_one, ← mul_assoc, ← hcent v.out, mul_assoc]⟩)
        (fun x hx ↦ by
          obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx
          let v : DecompQuotient (K1 𝔫) (K1 𝔫) (diagGL 1 ϖ) := QuotientGroup.mk ⟨k₁, hk₁⟩
          obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct (diagGL 1 ϖ) • K1 𝔫).subgroupOf (K1 𝔫)) ⟨k₁, hk₁⟩
          have hout : (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = k₁ * n := by simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
          refine ⟨v, QuotientGroup.eq.mpr ?_⟩
          rw [show (scalarGL ϖ⁻¹ * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ))⁻¹ * (k₁ * (scalarGL ϖ⁻¹ * diagGL 1 ϖ) * k₂) =
            ((diagGL 1 ϖ)⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ)⁻¹ * k₂ by rw [hout, ← mul_assoc k₁ (scalarGL ϖ⁻¹) (diagGL 1 ϖ), hcent k₁]; group]
          exact (K1 𝔫).mul_mem ((K1 𝔫).inv_mem (conj_mem_of_stabilizer _ n)) hk₂)
        (fun v₁ v₂ h ↦ by
          rw [QuotientGroup.eq, show (scalarGL ϖ⁻¹ * ((v₁.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ))⁻¹ * (scalarGL ϖ⁻¹ * ((v₂.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ)) =
            ((v₁.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ)⁻¹ * ((v₂.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * diagGL 1 ϖ) by group] at h
          exact mk_out_mul_injective (K1 𝔫) (K1 𝔫) (diagGL 1 ϖ) (QuotientGroup.eq.mpr h)) hg.1.1.1.1.2
    rw [hsum_left, heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ext z x; simp [rightTranslate, mul_assoc]
  have hmem : 𝔮.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff]
    refine ⟨by simpa [Ideal.zero_eq_bot] using 𝔮.ne_bot, fun v hv hdvd ↦ hndvd ?_⟩
    have hvn : v.asIdeal ∣ 𝔫.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp hv; rwa [← (𝔮.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm]
  let 𝔮_id : idealsPrimeTo (narrowRayModulus 𝔫) := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support ⟨𝔮.asIdeal, hmem⟩
  have hgd := (Submodule.mem_iInf _).1 hg.1.2 𝔮_id
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hgd
  have hscal : rightTranslate (scalarGL ϖ) g = (charOnIdeal χ 𝔮.asIdeal : ℂ) • g := by
    rw [diamond_eq_rightTranslate_scalarGL 𝔮_id ((toFractionalIdeal_primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime).trans
        (Units.ext (by simp [𝔮_id, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, primeIdeal0])).symm)
        (fun v hv ↦ primeUniformizer_apply_ne (primeIdeal0 𝔮) 𝔮.isPrime fun heq ↦ hndvd (by simpa [heq, primePlace, primeIdeal0] using hv)) hg.1.1, hgd]
    simp only [charOnIdeal, hmem, ↓reduceDIte, idealClass_apply, 𝔮_id]
  have hscal_inv : rightTranslate (scalarGL ϖ⁻¹) g = (charOnIdeal χ 𝔮.asIdeal)⁻¹ • g := by
    calc rightTranslate (scalarGL ϖ⁻¹) g = rightTranslate (scalarGL ϖ⁻¹) ((charOnIdeal χ 𝔮.asIdeal)⁻¹ • ((charOnIdeal χ 𝔮.asIdeal : ℂ) • g)) := by
          rw [smul_smul, inv_mul_cancel₀ (by simp [charOnIdeal, hmem]), one_smul]
      _ = (charOnIdeal χ 𝔮.asIdeal)⁻¹ • g := by
          rw [map_smul, ← hscal]; congr 1; ext z x; change g z (x * scalarGL ϖ⁻¹ * scalarGL ϖ) = g z x
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hdc : diagGL 1 ϖ ∈ doubleCoset (diagGL ϖ 1) (K1 𝔫 : Set _) (K1 𝔫) :=
    mem_doubleCoset.mpr ⟨swapAtPlace 𝔮, swapAtPlace_mem_K1 hndvd, (swapAtPlace 𝔮)⁻¹, (K1 𝔫).inv_mem (swapAtPlace_mem_K1 hndvd), (swapAtPlace_conj_diag_primeUniformizer 𝔮).symm⟩
  rw [diagGL_inv_first ϖ, hcent_mul, heckeOperator_comm_rightTranslate_central (scalarGL_mem_center ϖ⁻¹),
    hscal_inv, map_smul, heckeOperator_eq_of_mem_doubleCoset hdc hg.1.1.1.1.2]

theorem heckeT_adjoint {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔮 : HeightOneSpectrum (𝓞 F))
    (hndvd : ¬ 𝔮.asIdeal ∣ 𝔫.1) (f g : AdelicFn F)
    (hf : f ∈ CuspFormsChar k 𝔫 χ) (hg : g ∈ CuspFormsChar k 𝔫 χ) :
    peterssonInner k 𝔫
        ⟨heckeT k 𝔫 (primeIdeal0 𝔮) f, heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hf)⟩
        ⟨g, CuspFormsChar_le_CuspForms k 𝔫 χ hg⟩ =
      (charOnIdeal χ 𝔮.asIdeal)⁻¹ *
        peterssonInner k 𝔫 ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ hf⟩
          ⟨heckeT k 𝔫 (primeIdeal0 𝔮) g, heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hg)⟩ := by
  let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime
  have hfin1 := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮))) 1); have hfin2 := finite_decompQuotient_K1 𝔫 (diagGL ϖ 1)
  let u := (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮)))⁻¹ * ϖ
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_idealIdele, toFractionalIdeal_primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime, inv_mul_cancel]
  have hdc : diagGL ϖ 1 ∈ doubleCoset (diagGL (idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮))) 1) (K1 𝔫 : Set _) (K1 𝔫) :=
    mem_doubleCoset.mpr ⟨1, (K1 𝔫).one_mem, diagGL u 1, diagGL_mem_K1_of_mem_integralUnits 𝔫 hu, by
      rw [one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, u]⟩
  have heq (x : AdelicFn F) (hx : x ∈ invariantSubmodule (K1 𝔫)) :
      heckeT k 𝔫 (primeIdeal0 𝔮) x = heckeNormFactor k (primeIdeal0 𝔮) • heckeOperator (diagGL ϖ 1) (K1 𝔫) x := by
    rw [heckeT, LinearMap.smul_apply, heckeOperator_eq_of_mem_doubleCoset hdc hx]
  have hopen := isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) := fun v ↦ Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hidx : (K1 𝔫 ⊓ (K1 𝔫).map (MulAut.conj (diagGL ϖ 1)).toMonoidHom).relIndex (K1 𝔫) =
      (K1 𝔫 ⊓ (K1 𝔫).map (MulAut.conj (diagGL ϖ 1)⁻¹).toMonoidHom).relIndex (K1 𝔫) := by
    have hmap_inv : (K1 𝔫).map (MulAut.conj (diagGL ϖ 1)⁻¹).toMonoidHom = ((K1 𝔫).map (MulAut.conj (diagGL ϖ 1)).toMonoidHom).map (MulAut.conj (swapAtPlace 𝔮)).toMonoidHom := by
      rw [show (diagGL ϖ 1)⁻¹ = scalarGL ϖ⁻¹ * (swapAtPlace 𝔮 * diagGL ϖ 1 * (swapAtPlace 𝔮)⁻¹) by rw [swapAtPlace_conj_diag_primeUniformizer 𝔮]; exact diagGL_inv_first ϖ,
        map_conj_central_mul (scalarGL_mem_center ϖ⁻¹), ← map_conj_comp, ← map_conj_comp, map_conj_eq_self_of_mem ((K1 𝔫).inv_mem (swapAtPlace_mem_K1 hndvd))]
    have hK_rel := Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj (swapAtPlace 𝔮)).toMonoidHom)
      (K1 𝔫 ⊓ (K1 𝔫).map (MulAut.conj (diagGL ϖ 1)).toMonoidHom) (K1 𝔫) (MulAut.conj (swapAtPlace 𝔮)).injective
    rwa [Subgroup.map_inf _ _ _ (MulAut.conj _).injective, map_conj_eq_self_of_mem (swapAtPlace_mem_K1 hndvd), ← hmap_inv, eq_comm] at hK_rel
  have hreal : starRingEnd ℂ (heckeNormFactor k (primeIdeal0 𝔮)) = heckeNormFactor k (primeIdeal0 𝔮) := Complex.conj_ofReal _
  have hadj := heckeOperator_adjoint_inv hopen (isCompact_level1 F 𝔫.1) (diagGL ϖ 1) hidx (CuspFormsChar_le_CuspForms k 𝔫 χ hf) (CuspFormsChar_le_CuspForms k 𝔫 χ hg)
  change peterssonInnerLevel k (K1 𝔫) (heckeT k 𝔫 (primeIdeal0 𝔮) f) g = (charOnIdeal χ 𝔮.asIdeal)⁻¹ * peterssonInnerLevel k (K1 𝔫) f (heckeT k 𝔫 (primeIdeal0 𝔮) g)
  rw [heq f hf.1.1.1.1.2, heq g hg.1.1.1.1.2, peterssonInnerLevel_smul_left, hreal, hadj,
    heckeOperator_inv_eq_char_inv_smul χ hndvd hg, peterssonInnerLevel_smul_right, peterssonInnerLevel_smul_right]; ring

/-- Bundled `PeterssonData F k 𝔫` satisfying frozen Wave 0 seam `S-#5` (`HilbertNewforms.lean`). -/
def peterssonData (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) : PeterssonData F k 𝔫 where
  inner := peterssonInner k 𝔫
  inner_add_right := peterssonInner_add_right
  inner_smul_right := peterssonInner_smul_right
  conj_symm := peterssonInner_conj_symm
  pos_def := peterssonInner_pos_def
  diamond_unitary := diamond_unitary
  heckeT_adjoint := heckeT_adjoint

/-- Existence witness matching `HilbertNewformProp.petersson`. -/
theorem exists_peterssonData (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℤ) (_hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) : Nonempty (PeterssonData F k 𝔫) :=
  ⟨peterssonData F k 𝔫⟩

end Lib.HilbertModularForms
