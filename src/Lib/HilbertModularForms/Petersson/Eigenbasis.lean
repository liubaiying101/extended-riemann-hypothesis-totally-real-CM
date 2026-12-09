module

public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators
public import Lib.HilbertModularForms.Petersson.InnerProduct
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Petersson.Adjoint
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic.TypeStar

/-!
# Petersson-orthonormal eigenbasis for good Hecke operators

Shows that on `CuspFormsChar k 𝔫 χ` (and any good-Hecke-invariant subspace `W ≤ CuspFormsChar k 𝔫 χ`),
the good prime Hecke operators `heckeT k 𝔫 (primeIdeal0 v)` (`¬ v.asIdeal ∣ 𝔫.1`) commute pairwise
and become Petersson-symmetric after rescaling by a unit scalar `c` with `c² = χ(v)⁻¹`. Applying
Mathlib's `InnerProductSpace.JointEigenspace` spectral theorem produces a finite
Petersson-orthonormal basis of simultaneous good-Hecke eigenforms.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Restriction of `heckeT k 𝔫 (primeIdeal0 v)` to `CuspFormsChar k 𝔫 χ`. -/
def heckeTEndChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 F)) : Module.End ℂ (CuspFormsChar (F := F) k 𝔫 χ) where
  toFun f := ⟨heckeT k 𝔫 (primeIdeal0 v) f.1, heckeT_mem_CuspFormsChar f.2⟩
  map_add' f g := Subtype.ext (map_add (heckeT k 𝔫 (primeIdeal0 v)) f.1 g.1)
  map_smul' a f := Subtype.ext (map_smul (heckeT k 𝔫 (primeIdeal0 v)) a f.1)

/-- Predicate that `f ∈ S_k(𝔫, χ)` is a nonzero simultaneous eigenform for all good prime Hecke
operators `T_v` (`v ∤ 𝔫`). -/
def IsGoodHeckeEigenform (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (f : AdelicFn F) : Prop :=
  f ∈ CuspFormsChar k 𝔫 χ ∧ f ≠ 0 ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f

theorem heckeTEndChar_comm (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v₁ v₂ : HeightOneSpectrum (𝓞 F)) :
    Commute (heckeTEndChar (F := F) k 𝔫 χ v₁) (heckeTEndChar k 𝔫 χ v₂) :=
  LinearMap.ext fun f ↦ Subtype.ext
    (heckeT_comm_on_ModularForms v₁.isPrime v₂.isPrime
      (ModularFormsChar_le k 𝔫 χ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ f.2)))

theorem norm_charOnIdeal_eq_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔫.1) :
    ‖charOnIdeal χ v.asIdeal‖ = 1 := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›
  have hv : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    refine Modulus.mem_integralIdealsPrimeTo.mpr
      (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hwd ↦ ?_⟩)
    rw [Modulus.mem_support_iff] at hw
    have hveq : v.asIdeal = w.asIdeal :=
      (v.isPrime.isMaximal v.ne_bot).eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hwd)
    exact hndvd (hveq ▸ hw)
  simp only [charOnIdeal, hv, ↓reduceDIte]
  exact ((Units.coeHom ℂ).isOfFinOrder
    (MonoidHom.isOfFinOrder χ (isOfFinOrder_of_finite _))).norm_eq_one

theorem exists_unit_smul_heckeT_symmetric {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) :
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ f g : CuspFormsChar (F := F) k 𝔫 χ,
        peterssonInner k 𝔫
            ⟨(c • heckeTEndChar k 𝔫 χ v f).1, CuspFormsChar_le_CuspForms k 𝔫 χ (c • heckeTEndChar k 𝔫 χ v f).2⟩
            ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ g.2⟩ =
          peterssonInner k 𝔫
            ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ f.2⟩
            ⟨(c • heckeTEndChar k 𝔫 χ v g).1, CuspFormsChar_le_CuspForms k 𝔫 χ (c • heckeTEndChar k 𝔫 χ v g).2⟩ := by
  have hnorm : ‖charOnIdeal χ v.asIdeal‖ = 1 := norm_charOnIdeal_eq_one χ hndvd
  have hchar_ne : charOnIdeal χ v.asIdeal ≠ 0 := by
    intro h0
    simp [h0] at hnorm
  obtain ⟨c, hc_sq⟩ :=
    IsAlgClosed.exists_pow_nat_eq (charOnIdeal χ v.asIdeal)⁻¹ (show 0 < 2 by omega)
  have hc_ne : c ≠ 0 := by
    intro hc
    rw [hc, zero_pow (by omega)] at hc_sq
    exact inv_ne_zero hchar_ne hc_sq.symm
  have hconj_mul : starRingEnd ℂ c * c = 1 := by
    have hnorm_sq : ‖c‖ ^ 2 = 1 := by
      rw [← norm_pow, hc_sq, norm_inv, hnorm, inv_one]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_sq, Complex.ofReal_one]
  refine ⟨c, hc_ne, fun f g ↦ ?_⟩
  let Tf : CuspForms (F := F) k (K1 𝔫) :=
    ⟨heckeT k 𝔫 (primeIdeal0 v) f.1,
      heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ f.2)⟩
  let Tg : CuspForms (F := F) k (K1 𝔫) :=
    ⟨heckeT k 𝔫 (primeIdeal0 v) g.1,
      heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ g.2)⟩
  let f' : CuspForms (F := F) k (K1 𝔫) := ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ f.2⟩
  let g' : CuspForms (F := F) k (K1 𝔫) := ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ g.2⟩
  change peterssonInner k 𝔫 (c • Tf) g' = peterssonInner k 𝔫 f' (c • Tg)
  rw [peterssonInner_smul_left, peterssonInner_smul_right,
    heckeT_adjoint χ v hndvd f.1 g.1 f.2 g.2, ← hc_sq]
  calc
    starRingEnd ℂ c * (c ^ 2 * peterssonInner k 𝔫 f' Tg)
      = (starRingEnd ℂ c * c) * (c * peterssonInner k 𝔫 f' Tg) := by ring
    _ = c * peterssonInner k 𝔫 f' Tg := by rw [hconj_mul, one_mul]

/-- Good-Hecke eigenvalues satisfy `conj(a_v) = χ(v)⁻¹ * a_v` by `heckeT_adjoint`. -/
theorem conj_eigenvalue_eq_char_inv_mul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) (hne : f ≠ 0)
    {a : ℂ} (heig : heckeT k 𝔫 (primeIdeal0 v) f = a • f) :
    starRingEnd ℂ a = (charOnIdeal χ v.asIdeal)⁻¹ * a := by
  let f' : CuspForms (F := F) k (K1 𝔫) := ⟨f, CuspFormsChar_le_CuspForms k 𝔫 χ hf⟩
  have hf'_ne : f' ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  have hnorm_ne : peterssonInner k 𝔫 f' f' ≠ 0 := fun h ↦
    (peterssonInner_pos_def f' hf'_ne).1.ne' (by simp [h])
  have hadj := heckeT_adjoint χ v hndvd f f hf hf
  have hlhs : (⟨heckeT k 𝔫 (primeIdeal0 v) f,
      heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hf)⟩ : CuspForms (F := F) k (K1 𝔫)) =
      a • f' := Subtype.ext heig
  rw [hlhs, peterssonInner_smul_left, peterssonInner_smul_right, ← mul_assoc] at hadj
  exact mul_right_cancel₀ hnorm_ne hadj

@[instance_reducible]
private def peterssonCoreSub (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (W : Submodule ℂ (AdelicFn F))
    (hW : W ≤ CuspFormsChar k 𝔫 χ) : InnerProductSpace.Core ℂ W where
  inner f g := peterssonInner k 𝔫
    ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩
    ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW g.2)⟩
  conj_inner_symm f g := peterssonInner_conj_symm
    ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW g.2)⟩
    ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩
  re_inner_nonneg f := peterssonInner_self_re_nonneg
    ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩
  definite f hf :=
    Subtype.ext (congrArg (fun x : CuspForms (F := F) k (K1 𝔫) ↦ x.1)
      (peterssonInner_definite (f := ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩) hf))
  add_left f₁ f₂ g := peterssonInner_add_left
    ⟨f₁.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f₁.2)⟩
    ⟨f₂.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f₂.2)⟩
    ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW g.2)⟩
  smul_left f g a := peterssonInner_smul_left a
    ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩
    ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW g.2)⟩

/-- Every good-Hecke-invariant subspace `W ≤ S_k(𝔫, χ)` admits a finite Petersson-orthonormal
basis of simultaneous good-Hecke eigenforms. -/
theorem exists_peterssonOrthonormalBasis_goodHeckeEigenform_of_invariant (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (W : Submodule ℂ (AdelicFn F)) (hW : W ≤ CuspFormsChar k 𝔫 χ)
    (hinv : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∀ f ∈ W, heckeT k 𝔫 (primeIdeal0 v) f ∈ W) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Module.Basis ι ℂ W),
      (∀ i j, peterssonInner k 𝔫
          ⟨(b i).1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW (b i).2)⟩
          ⟨(b j).1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW (b j).2)⟩ =
        if i = j then 1 else 0) ∧
      (∀ i, IsGoodHeckeEigenform k 𝔫 χ (b i).1) := by
  classical
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  let : NormedAddCommGroup W := (peterssonCoreSub k 𝔫 χ W hW).toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore (peterssonCoreSub k 𝔫 χ W hW).toCore
  have hinner : ∀ f g : W, inner ℂ f g = peterssonInner k 𝔫
      ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW f.2)⟩
      ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ (hW g.2)⟩ := fun _ _ ↦ rfl
  let GoodPrime := {v : HeightOneSpectrum (𝓞 F) // ¬ v.asIdeal ∣ 𝔫.1}
  let scale : GoodPrime → ℂ :=
    fun q ↦ (exists_unit_smul_heckeT_symmetric (k := k) χ q.2).choose
  have hscale_ne : ∀ q, scale q ≠ 0 :=
    fun q ↦ (exists_unit_smul_heckeT_symmetric (k := k) χ q.2).choose_spec.1
  have hscale_sym : ∀ q, ∀ f g : CuspFormsChar (F := F) k 𝔫 χ,
      peterssonInner k 𝔫
          ⟨(scale q • heckeTEndChar k 𝔫 χ q.1 f).1,
            CuspFormsChar_le_CuspForms k 𝔫 χ (scale q • heckeTEndChar k 𝔫 χ q.1 f).2⟩
          ⟨g.1, CuspFormsChar_le_CuspForms k 𝔫 χ g.2⟩ =
        peterssonInner k 𝔫
          ⟨f.1, CuspFormsChar_le_CuspForms k 𝔫 χ f.2⟩
          ⟨(scale q • heckeTEndChar k 𝔫 χ q.1 g).1,
            CuspFormsChar_le_CuspForms k 𝔫 χ (scale q • heckeTEndChar k 𝔫 χ q.1 g).2⟩ :=
    fun q ↦ (exists_unit_smul_heckeT_symmetric (k := k) χ q.2).choose_spec.2
  let T (q : GoodPrime) : Module.End ℂ W :=
    scale q •
      { toFun := fun f ↦ ⟨heckeT k 𝔫 (primeIdeal0 q.1) f.1, hinv q.1 q.2 f.1 f.2⟩
        map_add' := fun f g ↦ Subtype.ext (map_add (heckeT k 𝔫 (primeIdeal0 q.1)) f.1 g.1)
        map_smul' := fun a f ↦ Subtype.ext (map_smul (heckeT k 𝔫 (primeIdeal0 q.1)) a f.1) }
  have hT_sym : ∀ q, (T q).IsSymmetric := fun q f g ↦ by
    rw [hinner, hinner]
    exact hscale_sym q ⟨f.1, hW f.2⟩ ⟨g.1, hW g.2⟩
  have hT_comm : Pairwise fun q₁ q₂ ↦ Commute (T q₁) (T q₂) := by
    intro q₁ q₂ _
    refine LinearMap.ext fun f ↦ Subtype.ext ?_
    change scale q₁ • heckeT k 𝔫 (primeIdeal0 q₁.1)
        (scale q₂ • heckeT k 𝔫 (primeIdeal0 q₂.1) f.1) =
      scale q₂ • heckeT k 𝔫 (primeIdeal0 q₂.1)
        (scale q₁ • heckeT k 𝔫 (primeIdeal0 q₁.1) f.1)
    rw [map_smul, map_smul, smul_comm (scale q₁),
      heckeT_comm_on_ModularForms q₁.1.isPrime q₂.1.isPrime
        (ModularFormsChar_le k 𝔫 χ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (hW f.2)))]
  let E : (GoodPrime → ℂ) → Submodule ℂ W :=
    fun α ↦ ⨅ q, Module.End.eigenspace (T q) (α q)
  have hInternal : DirectSum.IsInternal E :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT_sym hT_comm
  have hOrthogonal : OrthogonalFamily ℂ (fun α ↦ E α) (fun α ↦ (E α).subtypeₗᵢ) := by
    simpa only [E] using LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT_sym
  let J : (GoodPrime → ℂ) → Type _ := fun α ↦ Fin (Module.finrank ℂ (E α))
  let basisAt : ∀ α, Module.Basis (J α) ℂ (E α) :=
    fun α ↦ (stdOrthonormalBasis ℂ (E α)).toBasis
  let b₀ : Module.Basis (Σ α, J α) ℂ W := hInternal.collectedBasis basisAt
  have hb₀_orthonormal : Orthonormal ℂ b₀ :=
    hInternal.collectedBasis_orthonormal hOrthogonal fun α ↦ by
      simpa only [basisAt, OrthonormalBasis.coe_toBasis] using
        (stdOrthonormalBasis ℂ (E α)).orthonormal
  have : Finite (Σ α, J α) := Module.Finite.finite_basis b₀
  let : Fintype (Σ α, J α) := Fintype.ofFinite _
  let e := Fintype.equivFin (Σ α, J α)
  let b : Module.Basis (Fin (Fintype.card (Σ α, J α))) ℂ W := b₀.reindex e
  refine ⟨Fin (Fintype.card (Σ α, J α)), inferInstance, inferInstance, b, ?_, ?_⟩
  · intro i j
    rw [← hinner]
    have hbi : b i = b₀ (e.symm i) := Module.Basis.reindex_apply b₀ e i
    have hbj : b j = b₀ (e.symm j) := Module.Basis.reindex_apply b₀ e j
    rw [hbi, hbj, orthonormal_iff_ite.mp hb₀_orthonormal (e.symm i) (e.symm j)]
    simp only [e.symm.injective.eq_iff]
  · intro i
    have hbi : b i = b₀ (e.symm i) := Module.Basis.reindex_apply b₀ e i
    refine ⟨hW (b i).2, fun h ↦ hb₀_orthonormal.ne_zero (e.symm i)
        (Subtype.ext (by rw [← hbi]; exact h)), fun v hndvd ↦ ?_⟩
    let q : GoodPrime := ⟨v, hndvd⟩
    have hiE : b₀ (e.symm i) ∈ E (e.symm i).1 :=
      hInternal.collectedBasis_mem basisAt (e.symm i)
    have heig := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hiE q)
    rw [← hbi] at heig
    have hscaled : scale q • heckeT k 𝔫 (primeIdeal0 v) (b i).1 = (e.symm i).1 q • (b i).1 :=
      congrArg Subtype.val heig
    refine ⟨(scale q)⁻¹ * (e.symm i).1 q, ?_⟩
    have hmul := congrArg (fun x ↦ (scale q)⁻¹ • x) hscaled
    simpa [smul_smul, inv_mul_cancel₀ (hscale_ne q)] using hmul

/-- Existence of a finite Petersson-orthonormal good-Hecke eigenbasis on `S_k(𝔫, χ)`. -/
theorem exists_peterssonOrthonormalBasis_goodHeckeEigenform (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (b : Module.Basis ι ℂ (CuspFormsChar (F := F) k 𝔫 χ)),
      (∀ i j, peterssonInner k 𝔫
          ⟨(b i).1, CuspFormsChar_le_CuspForms k 𝔫 χ (b i).2⟩
          ⟨(b j).1, CuspFormsChar_le_CuspForms k 𝔫 χ (b j).2⟩ =
        if i = j then 1 else 0) ∧
      (∀ i, IsGoodHeckeEigenform k 𝔫 χ (b i).1) :=
  exists_peterssonOrthonormalBasis_goodHeckeEigenform_of_invariant k 𝔫 χ
    (CuspFormsChar k 𝔫 χ) le_rfl (fun _ _ _ hf ↦ heckeT_mem_CuspFormsChar hf)

end Lib.HilbertModularForms
