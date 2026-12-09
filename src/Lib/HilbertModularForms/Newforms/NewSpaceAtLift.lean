module

public import Lib.HilbertModularForms.Newforms.NewSpace
import Lib.HilbertModularForms.Newforms.CoprimeFilter
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Petersson.Basic
import Lib.LFunctions.Factorization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Preservation of `newSpaceAt` under coprime level embedding

Establishes level-change orthogonality (`peterssonInnerLevel_eq_zero_iff_of_le`), coset-average
orthogonality (`coset_avg_peterssonInnerLevel_eq_zero`), and preservation of `newSpaceAt` under
multiplication of the level by a coprime ideal `𝔡` (`newSpaceAt_of_newSpace_mul_coprime`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem finite_quotient_of_le {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (_hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : Finite (U₂ ⧸ U₁.subgroupOf U₂) := by
  have := isCompact_iff_compactSpace.mp hcpt₂; have : DiscreteTopology (U₂ ⧸ U₁.subgroupOf U₂) := QuotientGroup.discreteTopology (hopen₁.preimage continuous_subtypeVal)
  exact Set.finite_univ_iff.mp <| by simpa [Set.image_univ, QuotientGroup.mk_surjective.range_eq] using (isCompact_univ.image QuotientGroup.continuous_mk).finite_of_discrete

omit [NumberField.IsTotallyReal F] in
private theorem relIndex_centerIn_pos_of_le {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) : 0 < (centerIn (F := F) U₁).relIndex (centerIn U₂) := by
  have := finite_quotient_of_le hle hopen₁ hcpt₂
  let φ : centerIn (F := F) U₂ ⧸ (centerIn U₁).subgroupOf (centerIn U₂) → U₂ ⧸ U₁.subgroupOf U₂ :=
    Quotient.map' (fun x ↦ ⟨diagEmb x.1, x.2.2⟩) fun x y h ↦ by rw [QuotientGroup.leftRel_apply] at h ⊢; simpa [Subgroup.mem_subgroupOf, map_mul, map_inv] using h.2
  have hinj : Function.Injective φ := Quotient.ind₂ fun x y h ↦ by
    change QuotientGroup.mk (s := U₁.subgroupOf U₂) ⟨diagEmb x.1, x.2.2⟩ = QuotientGroup.mk (s := U₁.subgroupOf U₂) ⟨diagEmb y.1, y.2.2⟩ at h
    rw [QuotientGroup.eq] at h ⊢; exact ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ x.2.1) y.2.1, by simpa [Subgroup.mem_subgroupOf, map_mul, map_inv] using h⟩
  have := Finite.of_injective φ hinj; exact Nat.card_pos

/-- Changing the compact open level `U₁ ≤ U₂` preserves vanishing of the Petersson pairing on
`CuspForms k U₂`. -/
theorem peterssonInnerLevel_eq_zero_iff_of_le {k : ℤ} {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f g : AdelicFn F} (hf : f ∈ CuspForms k U₂) (hg : g ∈ CuspForms k U₂) :
    peterssonInnerLevel k U₁ f g = 0 ↔ peterssonInnerLevel k U₂ f g = 0 := by
  have := finite_quotient_of_le hle hopen₁ hcpt₂
  have h := peterssonInnerLevel_le_subgroup hle hopen₁ hcpt₂ hf hg
  have hc : ((centerIn (F := F) U₁).relIndex (centerIn U₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (relIndex_centerIn_pos_of_le hle hopen₁ hcpt₂).ne'
  have hu : (U₁.relIndex U₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := U₂ ⧸ U₁.subgroupOf U₂)).ne'
  exact ⟨fun h0 ↦ by rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h.symm).resolve_left hu,
    fun h0 ↦ by rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hc⟩

private theorem rightTranslate_mem_CuspForms {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f : AdelicFn F} (hf : f ∈ CuspForms k U) :
    rightTranslate h₀ f ∈ CuspForms k (U.map (MulAut.conj h₀).toMonoidHom) := by
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun u' hu' z g ↦ ?_⟩, fun g ↦ hf.1.1.2 (g * h₀)⟩,
    fun g ↦ hf.1.2 (g * h₀)⟩, fun g ↦ hf.2 (g * h₀)⟩
  · simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * h₀)
  · obtain ⟨u, hu, rfl⟩ := hu'; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [show g * (h₀ * u * h₀⁻¹) * h₀ = (g * h₀) * u by group]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (g * h₀)

omit [NumberField.IsTotallyReal F] in
private theorem centerIn_conj (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    centerIn (F := F) (U.map (MulAut.conj h).toMonoidHom) = centerIn U := by
  ext γ; simp only [centerIn, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr_right fun hzc ↦ ?_; obtain ⟨a, rfl⟩ := mem_center_GL2_isScalar hzc
  have hcomm : ∀ x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], x * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * x⁻¹ = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := fun x ↦ by
    have hx : x * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * x := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [hx, mul_inv_cancel_right]
  exact ⟨fun ⟨v, hv, hvh⟩ ↦ by
    have hv' : v = h⁻¹ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * h := by rw [← hvh]; group
    rwa [hv', show h⁻¹ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) * h = _ from by simpa using hcomm h⁻¹] at hv, fun hu ↦ ⟨_, hu, hcomm h⟩⟩

open Classical in
private theorem peterssonInnerLevel_sum_left {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {ι : Type*} (s : Finset ι) (g : ι → AdelicFn F) (hg : ∀ i ∈ s, g i ∈ CuspForms k U) {f : AdelicFn F} (hf : f ∈ CuspForms k U) :
    peterssonInnerLevel k U (∑ i ∈ s, g i) f = ∑ i ∈ s, peterssonInnerLevel k U (g i) f := by
  induction s using Finset.induction_on with
  | empty => simp [peterssonInnerLevel_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, peterssonInnerLevel_add_left hopen hcpt
      (hg a (Finset.mem_insert_self a s)) (Submodule.sum_mem _ fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hf,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Coset-average orthogonality: if `f ∈ CuspForms k U₂`, `g ∈ CuspForms k U₁` with `U₁ ≤ U₂`
open/compact and finite coset representatives `R` of `U₂ / U₁`, then `⟨∑_{r ∈ R} R(r) g, f⟩_{U₂}`
is a nonzero rational multiple of `⟨g, f⟩_{U₁}`, so vanishing of the averaged pairing forces
`peterssonInnerLevel k U₁ g f = 0`. -/
theorem coset_avg_peterssonInnerLevel_eq_zero {k : ℤ} {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f g : AdelicFn F} (hf : f ∈ CuspForms k U₂) (hg : g ∈ CuspForms k U₁)
    (ι : Type*) [Fintype ι] [Nonempty ι] (r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hrU₂ : ∀ i, r i ∈ U₂)
    (hsum_mem : (∑ i : ι, rightTranslate (r i) g) ∈ CuspForms k U₂)
    (hsum_orth : peterssonInnerLevel k U₂ (∑ i : ι, rightTranslate (r i) g) f = 0) :
    peterssonInnerLevel k U₁ g f = 0 := by
  let U' : ι → Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := fun i ↦ U₁.map (MulAut.conj (r i)).toMonoidHom
  let U₀ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := ⨅ i : ι, U' i
  have hopen₀ : IsOpen (U₀ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [show (U₀ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = ⋂ i : ι, (U' i : Set _) by ext x; simp [U₀]]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    rw [show (U' i : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = (fun x ↦ (r i)⁻¹ * x * r i) ⁻¹' (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) by
      ext x; simp only [U', SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ by simpa [← hux, mul_assoc] using hu, fun hx ↦ ⟨(r i)⁻¹ * x * r i, hx, by group⟩⟩]
    exact hopen₁.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hU₀_le : ∀ i, U₀ ≤ U' i := fun i ↦ iInf_le _ i
  have hU'i_le : ∀ i, U' i ≤ U₂ := fun i x hx ↦ by obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx; exact mul_mem (mul_mem (hrU₂ i) (hle hu)) (inv_mem (hrU₂ i))
  have hU₀_le_U₂ : U₀ ≤ U₂ := (hU₀_le (Classical.arbitrary ι)).trans (hU'i_le _)
  have hcpt₀ : IsCompact (U₀ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := hcpt₂.of_isClosed_subset (Subgroup.isClosed_of_isOpen U₀ hopen₀) hU₀_le_U₂
  have hcpt₁ : IsCompact (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := hcpt₂.of_isClosed_subset (Subgroup.isClosed_of_isOpen U₁ hopen₁) hle
  have hcpt' : ∀ i, IsCompact (U' i : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := fun i ↦ (Subgroup.coe_map (MulAut.conj (r i)).toMonoidHom U₁).symm ▸ hcpt₁.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hsum_eq : ∑ i : ι, peterssonInnerLevel k U₀ (rightTranslate (r i) g) f = 0 := by
    rw [← peterssonInnerLevel_sum_left hopen₀ hcpt₀ Finset.univ _ (fun i _ ↦ ⟨ModularForms_antitone k (hU₀_le i) (rightTranslate_mem_CuspForms (r i) hg).1, (rightTranslate_mem_CuspForms (r i) hg).2⟩) ⟨ModularForms_antitone k hU₀_le_U₂ hf.1, hf.2⟩]
    exact (peterssonInnerLevel_eq_zero_iff_of_le hU₀_le_U₂ hopen₀ hcpt₂ hsum_mem hf).mpr hsum_orth
  have hterm : ∀ i : ι, ((centerIn (F := F) U₀).relIndex (centerIn U₁) : ℂ) * (U₁.relIndex U₂ : ℂ) * peterssonInnerLevel k U₀ (rightTranslate (r i) g) f = (U₀.relIndex U₂ : ℂ) * peterssonInnerLevel k U₁ g f := fun i ↦ by
    have hle_sub := peterssonInnerLevel_le_subgroup (hU₀_le i) hopen₀ (hcpt' i) (rightTranslate_mem_CuspForms (r i) hg) ⟨ModularForms_antitone k (hU'i_le i) hf.1, hf.2⟩
    have hrf : rightTranslate (r i) f = f := by ext z x; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 (r i) (hrU₂ i) z x
    have hrt := peterssonInnerLevel_rightTranslate hopen₁ hcpt₁ (r i) hg ⟨ModularForms_antitone k hle hf.1, hf.2⟩
    rw [hrf] at hrt; rw [centerIn_conj, hrt] at hle_sub
    have hU₂ : U₂.map (MulAut.conj (r i)).toMonoidHom = U₂ := by
      ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mul_mem (mul_mem (hrU₂ i) hy) (inv_mem (hrU₂ i)), fun hx ↦ ⟨(r i)⁻¹ * x * r i, mul_mem (mul_mem (inv_mem (hrU₂ i)) hx) (hrU₂ i), by group⟩⟩
    have hmul_idx : U₀.relIndex (U' i) * U₁.relIndex U₂ = U₀.relIndex U₂ := by
      rw [← show (U' i).relIndex U₂ = U₁.relIndex U₂ from (congrArg ((U' i).relIndex ·) hU₂.symm).trans (Subgroup.relIndex_map_map_of_injective U₁ U₂ (MulAut.conj (r i)).injective)]
      exact Subgroup.relIndex_mul_relIndex U₀ (U' i) U₂ (hU₀_le i) (hU'i_le i)
    calc ((centerIn (F := F) U₀).relIndex (centerIn U₁) : ℂ) * (U₁.relIndex U₂ : ℂ) * peterssonInnerLevel k U₀ (rightTranslate (r i) g) f
        = (U₁.relIndex U₂ : ℂ) * (((centerIn (F := F) U₀).relIndex (centerIn U₁) : ℂ) * peterssonInnerLevel k U₀ (rightTranslate (r i) g) f) := by ring
      _ = (U₁.relIndex U₂ : ℂ) * ((U₀.relIndex (U' i) : ℂ) * peterssonInnerLevel k U₁ g f) := by rw [hle_sub]
      _ = (U₀.relIndex U₂ : ℂ) * peterssonInnerLevel k U₁ g f := by rw [← mul_assoc, ← Nat.cast_mul, mul_comm (U₁.relIndex U₂), hmul_idx]
  have hsum_const : (Fintype.card ι : ℂ) * ((U₀.relIndex U₂ : ℂ) * peterssonInnerLevel k U₁ g f) = 0 := by
    calc (Fintype.card ι : ℂ) * ((U₀.relIndex U₂ : ℂ) * peterssonInnerLevel k U₁ g f) = ∑ _i : ι, (U₀.relIndex U₂ : ℂ) * peterssonInnerLevel k U₁ g f := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ i : ι, ((centerIn (F := F) U₀).relIndex (centerIn U₁) : ℂ) * (U₁.relIndex U₂ : ℂ) * peterssonInnerLevel k U₀ (rightTranslate (r i) g) f := Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
      _ = 0 := by rw [← Finset.mul_sum, hsum_eq, mul_zero]
  have := finite_quotient_of_le hU₀_le_U₂ hopen₀ hcpt₂
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum_const).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).resolve_left (Nat.cast_ne_zero.mpr (Nat.card_pos (α := U₂ ⧸ U₀.subgroupOf U₂)).ne')

omit [NumberField.IsTotallyReal F] in
private def restrictMatrix (P : HeightOneSpectrum (𝓞 F) → Prop) (A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  open Classical in Matrix.of fun i j ↦ ⟨fun v ↦ if P v then (A i j) v else (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v, by
    filter_upwards [(A i j).2, ((1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j).2] with v hv1 hv2; split_ifs <;> assumption⟩

omit [NumberField.IsTotallyReal F] in open Classical in
private theorem restrictMatrix_one (P : HeightOneSpectrum (𝓞 F) → Prop) : restrictMatrix (F := F) P 1 = 1 := by
  apply Matrix.ext; intro i j; apply Subtype.ext; funext v; change (if P v then (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v else (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v) = _; split_ifs <;> rfl

omit [NumberField.IsTotallyReal F] in open Classical in
private theorem restrictMatrix_mul (P : HeightOneSpectrum (𝓞 F) → Prop) (A B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    restrictMatrix (F := F) P (A * B) = restrictMatrix P A * restrictMatrix P B := by
  apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  change (if P v then (A * B) i j v else (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v) = (∑ k : Fin 2, restrictMatrix P A i k * restrictMatrix P B k j) v
  simp only [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  change (if P v then _ else _) = (if P v then (A i 0) v else _) * (if P v then (B 0 j) v else _) + (if P v then (A i 1) v else _) * (if P v then (B 1 j) v else _)
  by_cases hv : P v <;> [simp [hv]; (simp only [hv, ↓reduceIte]; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply])]

omit [NumberField.IsTotallyReal F] in
private def restrictGL (P : HeightOneSpectrum (𝓞 F) → Prop) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] →* GL (Fin 2) 𝔸ᶠ[𝓞 F, F] where
  toFun g := ⟨restrictMatrix P g.1, restrictMatrix P g.2, by rw [← restrictMatrix_mul, g.3, restrictMatrix_one], by rw [← restrictMatrix_mul, g.4, restrictMatrix_one]⟩
  map_one' := Units.ext (restrictMatrix_one P); map_mul' g₁ g₂ := Units.ext (restrictMatrix_mul P g₁.1 g₂.1)

omit [NumberField.IsTotallyReal F] in
private theorem restrictGL_apply (P : HeightOneSpectrum (𝓞 F) → Prop) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    ((restrictGL P g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      open Classical in if P v then (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v else (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := rfl

omit [NumberField.IsTotallyReal F] in
private theorem restrictGL_inv_apply (P : HeightOneSpectrum (𝓞 F) → Prop) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    (((restrictGL P g)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      open Classical in if P v then ((g⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v else (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := by
  rw [← map_inv (restrictGL P) g]; rfl

omit [NumberField.IsTotallyReal F] in open Classical in
private theorem restrictGL_mem_K1 {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) :
    restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) u ∈ K1 𝔫 := by
  refine mem_K1_of_pointwise fun v ↦ ?_; by_cases hv : v.asIdeal ∣ 𝔡.1
  · have hcount : FractionalIdeal.count F v (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.count F v ((idealDiv 𝔫 (primeIdeal0 𝔭)).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      conv_lhs => rw [idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv]
      rw [count_mul_ideal0, count_eq_zero_of_not_dvd (not_dvd_of_ne fun h ↦ hndvd (congrArg HeightOneSpectrum.asIdeal h ▸ hv)), zero_add]
    exact ⟨idealDiv 𝔫 (primeIdeal0 𝔭), u, hu, hcount, fun i j ↦ by rw [restrictGL_apply, ite_eq_left hv], fun i j ↦ by rw [restrictGL_inv_apply, ite_eq_left hv]⟩
  · exact ⟨𝔫, 1, (K1 𝔫).one_mem, le_rfl, fun i j ↦ by rw [restrictGL_apply, ite_eq_right hv, Units.val_one], fun i j ↦ by rw [restrictGL_inv_apply, ite_eq_right hv, inv_one, Units.val_one]⟩

omit [NumberField.IsTotallyReal F] in open Classical in
private theorem restrictGL_inv_mul_mem_K1_mul {𝔫' 𝔡 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫') :
    (restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) u)⁻¹ * u ∈ K1 (𝔫' * 𝔡) := by
  let P : HeightOneSpectrum (𝓞 F) → Prop := fun v ↦ v.asIdeal ∣ 𝔡.1; refine mem_K1_of_pointwise fun v ↦ ?_
  by_cases hv : P v
  · have h1 : ∀ a b, (((restrictGL P u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by rw [restrictGL_inv_apply, ite_eq_left hv]
    have h2 : ∀ a b, ((restrictGL P u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by rw [restrictGL_apply, ite_eq_left hv]
    exact ⟨𝔫' * 𝔡, 1, (K1 (𝔫' * 𝔡)).one_mem, le_rfl,
      fun i j ↦ by rw [Units.val_mul]; exact (mul_apply_eq_at h1 (fun _ _ ↦ rfl) i j).trans (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]),
      fun i j ↦ by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact (mul_apply_eq_at (fun _ _ ↦ rfl) h2 i j).trans (by rw [← Units.val_mul, inv_mul_cancel, inv_one, Units.val_one])⟩
  · have h1 : ∀ a b, (((restrictGL P u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by rw [restrictGL_inv_apply, ite_eq_right hv]
    have h2 : ∀ a b, ((restrictGL P u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by rw [restrictGL_apply, ite_eq_right hv]
    exact ⟨𝔫', u, hu, by rw [count_mul_ideal0, count_eq_zero_of_not_dvd hv, add_zero],
      fun i j ↦ by rw [Units.val_mul]; exact (mul_apply_eq_at h1 (fun _ _ ↦ rfl) i j).trans (by simp),
      fun i j ↦ by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact (mul_apply_eq_at (fun _ _ ↦ rfl) h2 i j).trans (by simp)⟩

private lemma diamond_eq_of_rayClassMk_eq {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪))
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔪)} (heq : rayClassMk (narrowRayModulus 𝔪) 𝔞₁ = rayClassMk (narrowRayModulus 𝔪) 𝔞₂) :
    diamond 𝔪 𝔞₁ f = diamond 𝔪 𝔞₂ f := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  let x := primeToIdele 𝔪 𝔞₁; let y := primeToIdele 𝔪 𝔞₂; let γ_𝔸 := unitEmbedding (𝓞 F) F γ; let u := (y * γ_𝔸)⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, toFractionalIdeal_unitEmbedding, hγ_id]; simp
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 := by
    refine mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_; change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔪.1
    · have hγ_inv := mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔪)).inv_mem (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, x, y, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, primeToIdele_apply_eq_one 𝔪 𝔞₁ hv, primeToIdele_apply_eq_one 𝔪 𝔞₂ hv, inv_one, mul_one]; rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv); simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]; change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
      rwa [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔪)]
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (sub_mem (mem_integralAdeles.mp (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1 v) (one_mem _))
  have hself : rightTranslate (scalarGL γ_𝔸) f = f := by
    let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
    have hγ_pos : γ_mat ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]
    have hdiag : diagEmb γ_mat = scalarGL γ_𝔸 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, γ_𝔸, unitEmbedding_apply]
    have hsm : ∀ z : HilbertHalfSpace F, γ_mat • z = z := fun z ↦ by ext w; rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]; simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
    have hnp : 0 < Algebra.norm ℚ (γ : F) := NumberField.norm_pos_of_isTotallyPositive γ.ne_zero (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ hγ.pos (show ⟨w, hw⟩ ∈ (narrowRayModulus 𝔪).infinitePart from mem_narrowModulus_infinitePart _))
    ext z g; have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat hγ_pos g) z; simp only [slash, γ_mat, automorphyFactor_scalar, hnp, ↓reduceIte, one_mul] at haut
    rw [hsm, hdiag, show scalarGL γ_𝔸 * g = g * scalarGL γ_𝔸 by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]] at haut; simpa [rightTranslate] using haut
  change rightTranslate (scalarGL x) f = rightTranslate (scalarGL y) f; rw [show x = y * γ_𝔸 * u by simp [u, mul_assoc], map_mul, map_mul]; ext z g
  have h1 := mem_invariantSubmodule_iff.mp hf.1.1.2 _ (scalarGL_mem_K1_of_sub_one_mem 𝔪 hu hu_mem) z (g * (scalarGL y * scalarGL γ_𝔸))
  have h2 := congrFun (congrFun hself z) (g * scalarGL y); simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] at h2
  change f z (g * (scalarGL y * scalarGL γ_𝔸 * scalarGL u)) = f z (g * scalarGL y); rw [← mul_assoc g _ (scalarGL u), h1]; exact h2

private lemma levelRaise_eq_primeUniformizer {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {h : AdelicFn F} (hh : h ∈ CuspForms k (K1 𝔪)) :
    levelRaise k (primeIdeal0 𝔮) h = (((Ideal.absNorm (primeIdeal0 𝔮).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
      rightTranslate (diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime)⁻¹ 1) h := by
  let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime; let ι := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮))
  have hu : ι * ϖ⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv]
    exact (congrArg (· * (toFractionalIdeal ϖ)⁻¹) (toFractionalIdeal_idealIdele _)).trans (by rw [toFractionalIdeal_primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime, mul_inv_cancel])
  have hrt : rightTranslate (diagGL ϖ⁻¹ 1) h = rightTranslate (diagGL ι⁻¹ 1) h := by
    ext z x; change h z (x * diagGL ϖ⁻¹ 1) = h z (x * diagGL ι⁻¹ 1)
    rw [show diagGL ϖ⁻¹ 1 = diagGL ι⁻¹ 1 * diagGL (ι * ϖ⁻¹) 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two], ← mul_assoc]
    exact mem_invariantSubmodule_iff.mp hh.1.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔪 hu) z _
  rw [levelRaise, hrt]; rfl

omit [NumberField.IsTotallyReal F] in
private lemma restrictGL_comm_diag_unif {𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) g * diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ 1 =
      diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ 1 * restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) g := by
  apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext v; rw [Units.val_mul, Units.val_mul]
  let D_mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ 1
  let R_mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := restrictGL (fun w : HeightOneSpectrum (𝓞 F) ↦ w.asIdeal ∣ 𝔡.1) g
  change (R_mat * D_mat) i j v = (D_mat * R_mat) i j v
  by_cases hv : v = 𝔭
  · have hr1 : ∀ a b, R_mat a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by dsimp [R_mat]; rw [restrictGL_apply, ite_eq_right (hv ▸ hndvd)]
    rw [mul_apply_eq_at hr1 (fun _ _ ↦ rfl) i j, mul_apply_eq_at (fun _ _ ↦ rfl) hr1 i j, one_mul, mul_one]
  · have hd1 : ∀ a b, D_mat a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by dsimp [D_mat]; rw [← diagGL_inv]; exact (diag_unif_apply_ne 𝔭 hv).2 a b
    rw [mul_apply_eq_at (fun _ _ ↦ rfl) hd1 i j, mul_apply_eq_at hd1 (fun _ _ ↦ rfl) i j, mul_one, one_mul]

private theorem cuspFormsChar_of_level_eq {k : ℤ} {𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} (heq : 𝔪₁ = 𝔪₂) {χ₁ : NarrowRayClassGroup 𝔪₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔪₂ →* ℂˣ} (hχ : ∀ c : NarrowRayClassGroup 𝔪₁, χ₁ c = χ₂ (heq ▸ c)) {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔪₁ χ₁) : g ∈ CuspFormsChar k 𝔪₂ χ₂ := by
  subst heq; exact (MonoidHom.ext hχ : χ₁ = χ₂) ▸ hg

omit [NumberField.IsTotallyReal F] in
private theorem narrowClassMap_cast_eq {𝔪₁ 𝔪₂ 𝔫 : (Ideal (𝓞 F))⁰} (heq : 𝔪₁ = 𝔪₂) (h₁ : 𝔪₁.1 ∣ 𝔫.1) (h₂ : 𝔪₂.1 ∣ 𝔫.1) (y : NarrowRayClassGroup 𝔫) :
    heq ▸ narrowClassMap h₁ y = narrowClassMap h₂ y := by subst heq; rfl

private theorem coset_avg_mem_CuspFormsChar {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) (χ₀' : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ)
    [Fintype (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡)).subgroupOf (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))))]
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡) (χ₀'.comp (narrowClassMap (dvd_mul_right (idealDiv 𝔫 (primeIdeal0 𝔭)).1 𝔡.1)))) :
    (∑ q : K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡)).subgroupOf (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))),
      rightTranslate (restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) q.out.1) g) ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀' := by
  let 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔭); let S := (K1 (F := F) (𝔫' * 𝔡)).subgroupOf (K1 𝔫'); let ι := K1 (F := F) 𝔫' ⧸ S
  let r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := fun q ↦ restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) q.out.1
  let gbar := ∑ q : ι, rightTranslate (r q) g; have hgC := CuspFormsChar_le_CuspForms k (𝔫' * 𝔡) _ hg
  have hr_mem_n' : ∀ q : ι, r q ∈ K1 𝔫' := fun q ↦ level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self hdiv)) (restrictGL_mem_K1 hdiv hndvd q.out.2)
  have hr_quot : ∀ q : ι, QuotientGroup.mk (s := S) ⟨r q, hr_mem_n' q⟩ = q := fun q ↦ by
    rw [← QuotientGroup.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa [S, Subgroup.mem_subgroupOf] using restrictGL_inv_mul_mem_K1_mul q.out.2)
  have hinv : gbar ∈ invariantSubmodule (K1 𝔫') := by
    rw [mem_invariantSubmodule_iff]; intro u hu z x; simp only [gbar, Finset.sum_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K1 𝔫')) _ _ fun q ↦ ?_
    have hq : QuotientGroup.mk (s := S) ⟨r ((⟨u, hu⟩ : K1 𝔫') • q), hr_mem_n' _⟩ = QuotientGroup.mk (⟨u, hu⟩ * ⟨r q, hr_mem_n' q⟩) := by
      rw [hr_quot]; exact congrArg ((⟨u, hu⟩ : K1 𝔫') • ·) (hr_quot q).symm
    have hk : (r ((⟨u, hu⟩ : K1 𝔫') • q))⁻¹ * (u * r q) ∈ K1 (𝔫' * 𝔡) := by simpa [S, Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp hq
    change g z (x * u * r q) = g z (x * r ((⟨u, hu⟩ : K1 𝔫') • q))
    rw [mul_assoc x u (r q), show u * r q = r ((⟨u, hu⟩ : K1 𝔫') • q) * ((r ((⟨u, hu⟩ : K1 𝔫') • q))⁻¹ * (u * r q)) by group, ← mul_assoc x]
    exact mem_invariantSubmodule_iff.mp hgC.1.1.1.2 _ hk z _
  have hcusp : gbar ∈ CuspForms k (K1 𝔫') := ⟨⟨⟨⟨Submodule.sum_mem _ fun q _ ↦ mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ by
      simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hgC.1.1.1.1 γ hγ (x * r q), hinv⟩,
    Submodule.sum_mem _ fun q _ x ↦ hgC.1.1.2 (x * r q)⟩, Submodule.sum_mem _ fun q _ x ↦ hgC.1.2 (x * r q)⟩, Submodule.sum_mem _ fun q _ x ↦ hgC.2 (x * r q)⟩
  refine ⟨⟨hcusp.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hcusp.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hdvd_mod : narrowRayModulus 𝔫' ∣ narrowRayModulus (𝔫' * 𝔡) := Modulus.dvd_iff.mpr ⟨dvd_mul_right 𝔫'.1 𝔡.1, Finset.Subset.refl _⟩
  obtain ⟨c, hc⟩ := classMap_surjective hdvd_mod (rayClassMk (narrowRayModulus 𝔫') 𝔞); obtain ⟨𝔞', rfl⟩ := rayClassMk_surjective (narrowRayModulus (𝔫' * 𝔡)) c
  have hga' := (Submodule.mem_iInf _).1 hg.1.2 𝔞'; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hga'
  have hcomm_sum : rightTranslate (scalarGL (primeToIdele (𝔫' * 𝔡) 𝔞')) gbar = ∑ q : ι, rightTranslate (r q) (diamond (𝔫' * 𝔡) 𝔞' g) := by
    simp only [gbar, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; ext z y; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_assoc y, show scalarGL (primeToIdele (𝔫' * 𝔡) 𝔞') * r q = r q * scalarGL (primeToIdele (𝔫' * 𝔡) 𝔞') by
      ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm], ← mul_assoc y]; rfl
  rw [diamond_eq_of_rayClassMk_eq hcusp.1 (hc.symm.trans (classMap_rayClassMk hdvd_mod 𝔞')),
    ← diamond_eq_rightTranslate_scalarGL (TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdvd_mod) 𝔞')
      (by rw [toFractionalIdeal_primeToIdele (𝔫' * 𝔡) 𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
      (fun v hv ↦ primeToIdele_apply_eq_one (𝔫' * 𝔡) 𝔞' (dvd_trans hv (dvd_mul_right _ _))) hcusp.1, hcomm_sum, hga']
  simp only [map_smul, ← Finset.smul_sum]; exact congrArg (fun u : ℂˣ ↦ (u : ℂ) • gbar) (congrArg χ₀' hc)

open Classical in
private theorem newSpaceAt_of_newSpace_mul_coprime_aux {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) {f : AdelicFn F} (hf : f ∈ newSpace k 𝔫 χ) (hdiv_nd : 𝔭.asIdeal ∣ (𝔫 * 𝔡).1)
    (χ₀ : NarrowRayClassGroup (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) →* ℂˣ)
    (hχ₀ : χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv_nd)) = χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1)))
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) χ₀) :
    (g ∈ CuspForms k (K1 (𝔫 * 𝔡)) ∧ peterssonInnerLevel k (K1 (𝔫 * 𝔡)) g f = 0) ∧
      (levelRaise k (primeIdeal0 𝔭) g ∈ CuspForms k (K1 (𝔫 * 𝔡)) ∧ peterssonInnerLevel k (K1 (𝔫 * 𝔡)) (levelRaise k (primeIdeal0 𝔭) g) f = 0) := by
  obtain ⟨χ₀', hχ₀'⟩ : ∃ χ₀' : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ, χ₀'.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ := by
    by_contra hnot; exact not_factors_mul_coprime hdiv hndvd hnot ⟨χ₀, hχ₀⟩
  let 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔭); have hnd_eq : idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭) = 𝔫' * 𝔡 := idealDiv_mul_coprime hdiv
  have hχ_eq : ∀ c : NarrowRayClassGroup (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)), χ₀ c = (χ₀'.comp (narrowClassMap (dvd_mul_right 𝔫'.1 𝔡.1))) (hnd_eq ▸ c) := fun c ↦ by
    have hdvd_nd : narrowRayModulus (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ∣ narrowRayModulus (𝔫 * 𝔡) := Modulus.dvd_iff.mpr ⟨idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_nd, Finset.Subset.refl _⟩
    obtain ⟨y, rfl⟩ := classMap_surjective hdvd_nd c
    change χ₀ (narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_nd) y) =
      (χ₀'.comp (narrowClassMap (dvd_mul_right 𝔫'.1 𝔡.1))) (hnd_eq ▸ narrowClassMap (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_nd) y)
    rw [narrowClassMap_cast_eq hnd_eq (idealDiv_dvd_self (𝔮 := primeIdeal0 𝔭) hdiv_nd) (mul_dvd_mul_right (idealDiv_dvd_self hdiv) 𝔡.1) y,
      ← MonoidHom.comp_apply χ₀ (narrowClassMap (idealDiv_dvd_self hdiv_nd)), hχ₀, ← hχ₀']
    simp only [MonoidHom.comp_apply, narrowClassMap]; congr 1
    rw [← MonoidHom.comp_apply (classMap _), classMap_comp_classMap, ← MonoidHom.comp_apply (classMap _), classMap_comp_classMap]
  have hg' := cuspFormsChar_of_level_eq hnd_eq hχ_eq hg; have hg_cusp := CuspFormsChar_le_CuspForms k (𝔫' * 𝔡) _ hg'
  let ι := K1 (F := F) 𝔫' ⧸ (K1 (F := F) (𝔫' * 𝔡)).subgroupOf (K1 𝔫')
  have := finite_quotient_of_le (level1_mono F (Ideal.le_of_dvd (dvd_mul_right 𝔫'.1 𝔡.1))) (isOpen_level1 F (ne_zero_ideal0 (𝔫' * 𝔡))) (isCompact_level1 F 𝔫'.1)
  let : Fintype ι := Fintype.ofFinite _; have : Nonempty ι := ⟨QuotientGroup.mk 1⟩
  let r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := fun q ↦ restrictGL (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal ∣ 𝔡.1) q.out.1
  have hne : 𝔫' ≠ 𝔫 := fun heq ↦ by
    have hsp : 𝔫.1 = 𝔭.asIdeal * 𝔫'.1 := congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv)
    rw [heq] at hsp; exact 𝔭.isPrime.ne_top (by simpa [Ideal.one_eq_top] using (mul_eq_right₀ (ne_zero_ideal0 𝔫)).mp hsp.symm)
  have hgbar := coset_avg_mem_CuspFormsChar hdiv hndvd χ₀' hg'
  have hg_nd : g ∈ CuspForms k (K1 (𝔫 * 𝔡)) := ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (mul_dvd_mul_right (idealDiv_dvd_self hdiv) 𝔡.1))) hg_cusp.1, hg_cusp.2⟩
  have hnd_mul : (𝔫' * 𝔡) * primeIdeal0 𝔭 = 𝔫 * 𝔡 := by rw [mul_right_comm, mul_comm 𝔫' (primeIdeal0 𝔭), ← idealDiv_spec hdiv]
  have hlr_nd : levelRaise k (primeIdeal0 𝔭) g ∈ CuspForms k (K1 (𝔫 * 𝔡)) := by have hlr := levelRaise_mem_CuspForms (k := k) (𝔮 := primeIdeal0 𝔭) hg_cusp; rwa [hnd_mul] at hlr
  have h1 : (∑ q : ι, rightTranslate (r q) g) = levelRaise k 1 (∑ q : ι, rightTranslate (r q) g) := by
    ext z x; simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul]
    exact (mem_invariantSubmodule_iff.mp (CuspFormsChar_le_CuspForms k 𝔫' χ₀' hgbar).1.1.1.2 (diagGL _ 1)
      (diagGL_mem_K1_of_mem_integralUnits 𝔫' (by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_inv, toFractionalIdeal_idealIdele, map_one, inv_one])) z x).symm
  have hgbar_old : (∑ q : ι, rightTranslate (r q) g) ∈ oldSpace k 𝔫 χ := by
    rw [h1]; exact (le_iSup₂_of_le 𝔫' (idealDiv_dvd_self hdiv) <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀' hχ₀' <|
      le_iSup₂_of_le (1 : (Ideal (𝓞 F))⁰) (by rw [mul_one]; exact idealDiv_dvd_self hdiv) le_rfl : (CuspFormsChar k 𝔫' χ₀').map (levelRaise k 1) ≤ oldSpace k 𝔫 χ)
      (Submodule.mem_map_of_mem hgbar)
  have hsum_lr : (∑ q : ι, rightTranslate (r q) (levelRaise k (primeIdeal0 𝔭) g)) = levelRaise k (primeIdeal0 𝔭) (∑ q : ι, rightTranslate (r q) g) := by
    rw [levelRaise_eq_primeUniformizer 𝔭 hg_cusp, levelRaise_eq_primeUniformizer 𝔭 (CuspFormsChar_le_CuspForms k 𝔫' χ₀' hgbar), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [map_smul]; congr 1; ext z x
    simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]; dsimp only [r]; rw [restrictGL_comm_diag_unif hndvd q.out.1]
  have hlr_old : levelRaise k (primeIdeal0 𝔭) (∑ q : ι, rightTranslate (r q) g) ∈ oldSpace k 𝔫 χ :=
    (le_iSup₂_of_le 𝔫' (idealDiv_dvd_self hdiv) <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀' hχ₀' <|
      le_iSup₂_of_le (primeIdeal0 𝔭) (by rw [mul_comm, ← idealDiv_spec hdiv]) le_rfl : (CuspFormsChar k 𝔫' χ₀').map (levelRaise k (primeIdeal0 𝔭)) ≤ oldSpace k 𝔫 χ)
      (Submodule.mem_map_of_mem hgbar)
  refine ⟨⟨hg_nd, coset_avg_peterssonInnerLevel_eq_zero (level1_mono F (Ideal.le_of_dvd (dvd_mul_right 𝔫.1 𝔡.1))) (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔡)))
      (isCompact_level1 F 𝔫.1) (CuspFormsChar_le_CuspForms k 𝔫 χ hf.1) hg_nd ι r (fun q ↦ restrictGL_mem_K1 hdiv hndvd q.out.2)
      (CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hgbar_old)) (hf.2 _ hgbar_old)⟩,
    ⟨hlr_nd, coset_avg_peterssonInnerLevel_eq_zero (level1_mono F (Ideal.le_of_dvd (dvd_mul_right 𝔫.1 𝔡.1))) (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔡)))
      (isCompact_level1 F 𝔫.1) (CuspFormsChar_le_CuspForms k 𝔫 χ hf.1) hlr_nd ι r (fun q ↦ restrictGL_mem_K1 hdiv hndvd q.out.2)
      (by rw [hsum_lr]; exact CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hlr_old)) (by rw [hsum_lr]; exact hf.2 _ hlr_old)⟩⟩

/-- A form in `newSpace k 𝔫 χ` remains `𝔭`-new (`newSpaceAt`) at level `𝔫 * 𝔡` for every prime
`𝔭 ∣ 𝔫` coprime to `𝔡`. -/
theorem newSpaceAt_of_newSpace_mul_coprime {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1)
    {f : AdelicFn F} (hf : f ∈ newSpace k 𝔫 χ) :
    f ∈ newSpaceAt k (𝔫 * 𝔡) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1))) 𝔭 := by
  have hf_mem_nd := CuspFormsChar_le_mul (𝔡 := 𝔡) χ hf.1; have hf_cusp_nd := CuspFormsChar_le_CuspForms k (𝔫 * 𝔡) _ hf_mem_nd
  refine ⟨hf_mem_nd, fun g₀ hg₀ ↦ ?_⟩
  let K : Submodule ℂ (AdelicFn F) :=
    { carrier := {g | g ∈ CuspForms k (K1 (𝔫 * 𝔡)) ∧ peterssonInnerLevel k (K1 (𝔫 * 𝔡)) g f = 0}
      zero_mem' := ⟨Submodule.zero_mem _, peterssonInnerLevel_zero_left _ _ _⟩
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, by
        rw [peterssonInnerLevel_add_left (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔡))) (isCompact_level1 F (𝔫 * 𝔡).1) h₁.1 h₂.1 hf_cusp_nd, h₁.2, h₂.2, add_zero]⟩
      smul_mem' := fun c {g} hg ↦ ⟨Submodule.smul_mem _ c hg.1, by rw [peterssonInnerLevel_smul_left, hg.2, mul_zero]⟩ }
  refine ((iSup_le fun hdiv_nd ↦ iSup_le fun χ₀ ↦ iSup_le fun hχ₀ ↦ sup_le
      (fun _ hg ↦ (newSpaceAt_of_newSpace_mul_coprime_aux hdiv hndvd hf hdiv_nd χ₀ hχ₀ hg).1)
      (by rintro _ ⟨g, hg, rfl⟩; exact (newSpaceAt_of_newSpace_mul_coprime_aux hdiv hndvd hf hdiv_nd χ₀ hχ₀ hg).2) :
      oldSpaceAt k (𝔫 * 𝔡) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1))) 𝔭 ≤ K) hg₀).2

end Lib.HilbertModularForms
