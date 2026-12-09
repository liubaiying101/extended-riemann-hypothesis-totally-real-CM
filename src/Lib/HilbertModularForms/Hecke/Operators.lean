module

public import Lib.HilbertModularForms.Analytic.Forms
public import TauCeti.NumberTheory.HeckeRing.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar

/-!
# Adelic Hecke operators `heckeOperator`, `T_𝔮`, and `U_𝔮`

Defines the double-coset Hecke operator `heckeOperator g K` on `AdelicFn F` via Tau Ceti's
`DoubleCoset.DecompQuotient`, and the DK-normalized operators `heckeT k 𝔫 𝔮` (`T_𝔮`) and
`heckeU k 𝔫 𝔮` (`U_𝔮`) at weight `k` and level `K₁(𝔫)`.

## Main definitions

* `Lib.HilbertModularForms.heckeOperator`: double-coset sum `∑ᶠ v, rightTranslate (v.out * g)`.
* `Lib.HilbertModularForms.heckeNormFactor`: `(N 𝔮)^{k/2 - 1}` matching DK eq. (97).
* `Lib.HilbertModularForms.heckeT`, `Lib.HilbertModularForms.heckeU`: analytic Hecke operators
  `T_𝔮` and `U_𝔮` for the double coset `K₁(𝔫) diag(ϖ_𝔮, 1) K₁(𝔫)`.

## Main results

* `Lib.HilbertModularForms.finite_decompQuotient_K1`, `Lib.HilbertModularForms.isHeckeTriple_K1`.
* `Lib.HilbertModularForms.heckeOperator_eq_sum_of_leftCosets`,
  `Lib.HilbertModularForms.heckeOperator_eq_of_mem_doubleCoset`.
* Preservation of `ModularForms`, `CuspForms`, `ModularFormsChar`, and `CuspFormsChar`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Double-coset Hecke operator `[K g K]` on `AdelicFn F`: the sum of right translations over the
left-coset representatives `v.out * g` (`v ∈ K ⧸ (K ∩ g K g⁻¹)`). -/
def heckeOperator (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  ∑ᶠ v : DecompQuotient K K g, rightTranslate ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)

/-- Normalization factor `(N 𝔮)^{k/2 - 1}` matching DK eq. (97) at weight `k`. -/
def heckeNormFactor (k : ℤ) (𝔮 : (Ideal (𝓞 F))⁰) : ℂ :=
  (((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ)

/-- Analytic Hecke operator `T_𝔮` at weight `k` and level `K₁(𝔫)` (DK §7.2.8). -/
def heckeT (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  heckeNormFactor k 𝔮 •
    heckeOperator (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1) (K1 𝔫)

/-- Analytic `U_𝔮` operator at weight `k` and level `K₁(𝔫)` (for `𝔮 ∣ 𝔫`, defined by the same
double coset `K₁(𝔫) diag(ϖ_𝔮, 1) K₁(𝔫)`). -/
abbrev heckeU (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  heckeT k 𝔫 𝔮

/-! ### Finiteness of double-coset decompositions for compact open levels -/

theorem finite_decompQuotient_of_isOpen_isCompact {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Finite (DecompQuotient K K g) := by
  have : DiscreteTopology (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) := QuotientGroup.discreteTopology hopen
  have hdc_cpt : IsCompact (doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K) :=
    (hcpt.mul isCompact_singleton).mul hcpt
  let img : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) :=
    (QuotientGroup.mk : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) ''
      doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K
  have himg_fin : img.Finite := (hdc_cpt.image QuotientGroup.continuous_mk).finite_of_discrete
  have : Finite img := himg_fin.to_subtype
  refine Finite.of_injective
    (fun v : DecompQuotient K K g ↦
      (⟨(((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K),
        ⟨(v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g,
          mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩, rfl⟩⟩ : img)) ?_
  intro v₁ v₂ h
  exact mk_out_mul_injective K K g (congrArg Subtype.val h)

theorem finite_decompQuotient_K1 (𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Finite (DecompQuotient (K1 𝔫) (K1 𝔫) g) := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) := fun v ↦
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact finite_decompQuotient_of_isOpen_isCompact (isOpen_level1 F h𝔫0) (isCompact_level1 F 𝔫.1) g

theorem isHeckeTriple_K1 (𝔫 : (Ideal (𝓞 F))⁰) :
    IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (K1 𝔫) (K1 𝔫) := by
  refine IsHeckeTriple.of_diagonal (fun _ _ ↦ trivial) (fun g _ ↦ ?_)
  change Subgroup.Commensurable (ConjAct.toConjAct g • K1 𝔫) (K1 𝔫)
  have h1 : Finite (DecompQuotient (K1 𝔫) (K1 𝔫) g) := finite_decompQuotient_K1 𝔫 g
  have h2 : Finite (DecompQuotient (K1 𝔫) (K1 𝔫) g⁻¹) := finite_decompQuotient_K1 𝔫 g⁻¹
  have hrel1 : (ConjAct.toConjAct g • K1 𝔫).IsFiniteRelIndex (K1 𝔫) :=
    ⟨by rw [Subgroup.relIndex, Subgroup.index]; exact Nat.card_pos.ne'⟩
  have hrel2 : (K1 𝔫).IsFiniteRelIndex (ConjAct.toConjAct g • K1 𝔫) := by
    refine ⟨?_⟩
    have hmap : (K1 𝔫).relIndex (ConjAct.toConjAct g • K1 𝔫) =
        ((K1 𝔫).map (MulAut.conj g⁻¹).toMonoidHom).relIndex
          ((ConjAct.toConjAct g • K1 𝔫).map (MulAut.conj g⁻¹).toMonoidHom) :=
      (Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g⁻¹).injective).symm
    have hL : (K1 𝔫).map (MulAut.conj g⁻¹).toMonoidHom = ConjAct.toConjAct g⁻¹ • K1 𝔫 := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, ConjAct.ofConjAct_inv,
        ConjAct.ofConjAct_toConjAct, mul_assoc]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, show g * (g⁻¹ * (y * g) * g⁻¹) = y by group],
        fun hx ↦ ⟨g * (x * g⁻¹), hx, by group⟩⟩
    have hR : (ConjAct.toConjAct g • K1 𝔫).map (MulAut.conj g⁻¹).toMonoidHom = K1 𝔫 := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_assoc]
      exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨g * x * g⁻¹, by simpa [mul_assoc] using hx,
        by group⟩⟩
    rw [hmap, hL, hR, Subgroup.relIndex, Subgroup.index]
    exact Nat.card_pos.ne'
  exact ⟨hrel1, hrel2⟩

/-! ### Evaluation, coset reindexing, and central commutation -/

theorem heckeOperator_apply {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} [Fintype (DecompQuotient K K g)]
    (f : AdelicFn F) (z : HilbertHalfSpace F) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    heckeOperator g K f z x =
      ∑ v : DecompQuotient K K g, f z (x * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) := by
  rw [heckeOperator, finsum_eq_sum_of_fintype]
  simp [rightTranslate]

theorem heckeOperator_eq_sum_of_leftCosets {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} [Finite (DecompQuotient K K g)]
    {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hmem : ∀ i, a i ∈ doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K)
    (hcover : ∀ x ∈ doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K,
      ∃ i, (a i : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = x)
    (hinj : Function.Injective fun i ↦ (a i : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K))
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule K) :
    heckeOperator g K f = ∑ i : ι, rightTranslate (a i) f := by
  classical
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hmatch : ∀ v : DecompQuotient K K g,
      ∃ i : ι, (a i : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g) :=
    fun v ↦ hcover _ (mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩)
  choose φ hφ using hmatch
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
    mk_out_mul_injective K K g ((hφ v₁).symm.trans ((congrArg (fun i ↦ (a i : _ ⧸ K)) h).trans (hφ v₂)))
  have hφ_surj : Function.Surjective φ := fun i ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := mem_doubleCoset.mp (hmem i)
    let v : DecompQuotient K K g := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁, hk₁⟩
    have hn' : g⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g ∈ K := conj_mem_of_stabilizer g n
    have hout : (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = k₁ * n := by
      simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq : ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = a i := by
      rw [QuotientGroup.eq, heq, hout]
      have hcalc : (k₁ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)⁻¹ * (k₁ * g * k₂) =
          (g⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)⁻¹ * k₂ := by group
      rw [hcalc]
      exact K.mul_mem (K.inv_mem hn') hk₂
    exact ⟨v, hinj ((hφ v).trans hq)⟩
  rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  refine Fintype.sum_bijective φ ⟨hφ_inj, hφ_surj⟩ _ _ fun v ↦ ?_
  have hu : ((a (φ v))⁻¹ * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) ∈ K :=
    QuotientGroup.eq.mp (hφ v)
  ext z x
  have hinv := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hf _) hu
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hinv
  have hval := congrFun (congrFun hinv z) (x * a (φ v))
  simpa [rightTranslate, mul_assoc] using hval

theorem heckeOperator_eq_of_mem_doubleCoset {g g' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    [Finite (DecompQuotient K K g)] [Finite (DecompQuotient K K g')]
    (hg' : g' ∈ doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule K) :
    heckeOperator g' K f = heckeOperator g K f := by
  let : Fintype (DecompQuotient K K g') := Fintype.ofFinite _
  have hdc : doubleCoset g' (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K =
      doubleCoset g (K : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) K := doubleCoset_eq_of_mem hg'
  symm
  rw [heckeOperator_eq_sum_of_leftCosets (fun v : DecompQuotient K K g' ↦
        (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g')
      (fun v ↦ hdc ▸ mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩)
      (fun x hx ↦ by
        obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp (hdc.symm ▸ hx)
        let v : DecompQuotient K K g' := QuotientGroup.mk ⟨k₁, hk₁⟩
        obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g' • K).subgroupOf K) ⟨k₁, hk₁⟩
        have hn' : g'⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g' ∈ K := conj_mem_of_stabilizer g' n
        have hout : (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = k₁ * n := by
          simpa [v, Subgroup.coe_mul] using congrArg Subtype.val hn
        refine ⟨v, QuotientGroup.eq.mpr ?_⟩
        rw [hout, show (k₁ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g')⁻¹ * (k₁ * g' * k₂) =
            (g'⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g')⁻¹ * k₂ by group]
        exact K.mul_mem (K.inv_mem hn') hk₂)
      (mk_out_mul_injective K K g') hf]
  rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem heckeOperator_comm_rightTranslate_central {g h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hh : h ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) [Finite (DecompQuotient K K g)]
    (f : AdelicFn F) :
    rightTranslate h (heckeOperator g K f) = heckeOperator g K (rightTranslate h f) := by
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  ext z x
  simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, heckeOperator_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_assoc, mul_assoc, Subgroup.mem_center_iff.mp hh ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)]

/-! ### Preservation of spaces of modular forms and cusp forms -/

section TotallyReal

variable [NumberField.IsTotallyReal F]

theorem heckeOperator_mem_ModularForms {k : ℤ} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} [Finite (DecompQuotient K K g)]
    {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    heckeOperator g K f ∈ ModularForms k K := by
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hsum : heckeOperator g K f =
      ∑ v : DecompQuotient K K g, rightTranslate ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g) f := by
    rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  have haut : heckeOperator g K f ∈ automorphicSubmodule k := by
    rw [hsum]
    refine Submodule.sum_mem _ fun v _ ↦ mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ ?_
    simpa [rightTranslate, mul_assoc] using
      mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (x * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g))
  have hinv : heckeOperator g K f ∈ invariantSubmodule K := by
    rw [mem_invariantSubmodule_iff]
    intro u hu z x
    rw [heckeOperator_apply, heckeOperator_apply]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K)) _ _ fun v ↦ ?_
    let S := (ConjAct.toConjAct g • K).subgroupOf K
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨u, hu⟩ * v.out)
    have hmk : (QuotientGroup.mk (s := S) (⟨u, hu⟩ * v.out) : DecompQuotient K K g) =
        (⟨u, hu⟩ : K) • v := by
      change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := S) v.out : DecompQuotient K K g) = _
      rw [QuotientGroup.out_eq']
    rw [hmk] at hn
    have hout : (((⟨u, hu⟩ : K) • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * n := by
      simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
    have hmul : x * (((((⟨u, hu⟩ : K) • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) =
        (x * u * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g)) *
          (g⁻¹ * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g) := by
      rw [hout]; group
    rw [MulAction.toPerm_apply, hmul]
    exact (mem_invariantSubmodule_iff.mp hf.1.1.2 _ (conj_mem_of_stabilizer g n) z _).symm
  have hhol : heckeOperator g K f ∈ holomorphicSubmodule := by
    rw [hsum]
    exact Submodule.sum_mem _ fun v _ x ↦ hf.1.2 (x * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g))
  have hbdd : heckeOperator g K f ∈ boundedAtCuspsSubmodule := by
    rw [hsum]
    exact Submodule.sum_mem _ fun v _ x ↦ hf.2 (x * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g))
  exact ⟨⟨⟨haut, hinv⟩, hhol⟩, hbdd⟩

theorem heckeOperator_mem_CuspForms {k : ℤ} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} [Finite (DecompQuotient K K g)]
    {f : AdelicFn F} (hf : f ∈ CuspForms k K) :
    heckeOperator g K f ∈ CuspForms k K := by
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  refine ⟨heckeOperator_mem_ModularForms hf.1, ?_⟩
  rw [heckeOperator, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun v _ x ↦ hf.2 (x * ((v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * g))

theorem heckeT_mem_ModularForms {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f ∈ ModularForms k (K1 𝔫) := by
  have := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  exact Submodule.smul_mem _ _ (heckeOperator_mem_ModularForms hf)

theorem heckeT_mem_CuspForms {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f ∈ CuspForms k (K1 𝔫) := by
  have := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  exact Submodule.smul_mem _ _ (heckeOperator_mem_CuspForms hf)

theorem heckeT_mem_ModularFormsChar {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    heckeT k 𝔫 𝔮 f ∈ ModularFormsChar k 𝔫 χ := by
  have := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  refine ⟨heckeT_mem_ModularForms hf.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have hfa := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfa ⊢
  have hcent : scalarGL (primeToIdele 𝔫 𝔞) ∈ Subgroup.center (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    rw [Subgroup.mem_center_iff]
    intro x
    ext i j
    simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  change diamond 𝔫 𝔞 (heckeT k 𝔫 𝔮 f) = _
  rw [heckeT, LinearMap.smul_apply, map_smul, diamond,
    heckeOperator_comm_rightTranslate_central hcent (K1 𝔫) f, ← diamond, hfa, map_smul, smul_comm]

theorem heckeT_mem_CuspFormsChar {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    heckeT k 𝔫 𝔮 f ∈ CuspFormsChar k 𝔫 χ :=
  ⟨heckeT_mem_ModularFormsChar hf.1, (heckeT_mem_CuspForms ⟨hf.1.1, hf.2⟩).2⟩

theorem heckeU_mem_ModularForms {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    heckeU k 𝔫 𝔮 f ∈ ModularForms k (K1 𝔫) :=
  heckeT_mem_ModularForms hf

theorem heckeU_mem_CuspForms {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ CuspForms k (K1 𝔫)) :
    heckeU k 𝔫 𝔮 f ∈ CuspForms k (K1 𝔫) :=
  heckeT_mem_CuspForms hf

theorem heckeU_mem_ModularFormsChar {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    heckeU k 𝔫 𝔮 f ∈ ModularFormsChar k 𝔫 χ :=
  heckeT_mem_ModularFormsChar hf

theorem heckeU_mem_CuspFormsChar {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    heckeU k 𝔫 𝔮 f ∈ CuspFormsChar k 𝔫 χ :=
  heckeT_mem_CuspFormsChar hf

end TotallyReal

end Lib.HilbertModularForms
