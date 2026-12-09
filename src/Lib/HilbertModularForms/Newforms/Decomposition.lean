module

public import Lib.HilbertModularForms.Newforms.NewSpace
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Newforms.CoprimeFilter
import Lib.HilbertModularForms.Newforms.NormalizedNewform
import Lib.HilbertModularForms.Newforms.StrongMultiplicityOne
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar

/-!
# Atkin–Lehner–Miyake–Casselman direct-sum decomposition `S_k(𝔫, χ) = ⨁ V_{f_i}`

Establishes the finite newform basis of `newSpace k 𝔫 χ` (`exists_newform_basis_newSpace`),
inclusion and linear independence of distinct oldclasses `oldSpanOfNewform`
(`oldSpanOfNewform_le_CuspFormsChar`, `iSupIndep_oldSpanOfNewform`), and the full direct-sum
decomposition `directSumDecomp` matching `HilbertNewformProp.directSumDecomp`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem cuspFormsChar_mono_level {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : 𝔫₁.1 ∣ 𝔫₂.1)
    (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔫₂ (χ.comp (narrowClassMap h)) := by
  have hcast : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪 = 𝔫₁ * idealDiv 𝔫₂ 𝔫₁) (hd : 𝔫₁.1 ∣ 𝔪.1),
      CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔪 (χ.comp (narrowClassMap hd)) := by
    intro 𝔪 hm _; subst hm; exact CuspFormsChar_le_mul χ
  exact hcast (idealDiv_spec h) h

private theorem levelRaise_mem_CuspFormsChar_of_dvd {k : ℤ} {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔪.1 ∣ 𝔫.1) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔪 χ₀) :
    levelRaise k 𝔡 f ∈ CuspFormsChar k 𝔫 χ := by
  have hmem := cuspFormsChar_mono_level h𝔡 _ ⟨levelRaise_mem_char hf.1,
    (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf)).2⟩
  rwa [MonoidHom.comp_assoc,
    show (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡)).comp (narrowClassMap h𝔡) =
      narrowClassMap hdiv from classMap_comp_classMap _ _, hχ] at hmem

/-- Every oldclass `V_f(𝔫)` of a cusp form `f ∈ S_k(𝔪, χ₀)` with `𝔪 ∣ 𝔫` and
`χ₀ ∘ narrowClassMap = χ` lies inside `S_k(𝔫, χ)`. -/
theorem oldSpanOfNewform_le_CuspFormsChar {k : ℤ} {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔪 χ₀) :
    oldSpanOfNewform k 𝔫 𝔪 f ≤ CuspFormsChar k 𝔫 χ :=
  Submodule.span_le.mpr fun _ ⟨_, h𝔡, hg⟩ ↦
    hg ▸ levelRaise_mem_CuspFormsChar_of_dvd hdiv h𝔡 hχ hf

/-- For `2 ≤ k`, `newSpace k 𝔫 χ` is spanned by a finite set of pairwise distinct normalized
newforms in `S_k(𝔫, χ)`. -/
theorem exists_newform_basis_newSpace (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → AdelicFn F),
      (∀ i, IsNormalizedNewform P k 𝔫 χ (f i)) ∧
      (∀ i j, i ≠ j → f i ≠ f j) ∧
      Submodule.span ℂ (Set.range f) = newSpace k 𝔫 χ := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ι, _, _, b, -, heig⟩ := exists_peterssonOrthonormalBasis_goodHeckeEigenform_of_invariant
    k 𝔫 χ (newSpace k 𝔫 χ) (newSpace_le_CuspFormsChar k 𝔫 χ)
    (fun _ hndvd _ hf ↦ heckeT_mem_newSpace hk1 hndvd hf)
  let c : ι → ℂ := fun i ↦ (qExp P k (b i).1).coeff 1
  have hc : ∀ i, c i ≠ 0 := fun i ↦
    coeff_one_ne_zero_of_mem_newSpace_eigenform P hk1 (b i).2 (heig i)
  let f : ι → AdelicFn F := fun i ↦ (c i)⁻¹ • (b i).1
  refine ⟨ι, inferInstance, f, fun i ↦ ?_, fun i j hij hEq ↦ ?_, le_antisymm ?_ ?_⟩
  · have hnew : f i ∈ newSpace k 𝔫 χ := (newSpace k 𝔫 χ).smul_mem (c i)⁻¹ (b i).2
    have hgeig : IsGoodHeckeEigenform k 𝔫 χ (f i) :=
      ⟨newSpace_le_CuspFormsChar k 𝔫 χ hnew, smul_ne_zero (inv_ne_zero (hc i)) (heig i).2.1,
        fun v hv ↦ let ⟨a, ha⟩ := (heig i).2.2 v hv
          ⟨a, by dsimp only [f]; rw [map_smul, ha, smul_comm]⟩⟩
    have hqsmul : qExp P k (f i) = (c i)⁻¹ • qExp P k (b i).1 :=
      (qExpLinear P k).map_smul (c i)⁻¹ ⟨(b i).1,
        ModularForms_le_holomorphic k (K1 𝔫) (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (heig i).1).1⟩
    have hc1 : (qExp P k (f i)).coeff 1 = 1 := by
      rw [hqsmul]; change (c i)⁻¹ * c i = 1; exact inv_mul_cancel₀ (hc i)
    exact isNormalizedNewform_of_mem_newSpace P hk1 hnew hgeig hc1
  · have hsub : (c i)⁻¹ • b i = (c j)⁻¹ • b j := Subtype.ext hEq
    have hrepr := congrArg (fun x ↦ b.repr x i) hsub
    simp [map_smul, hij.symm, inv_ne_zero (hc i)] at hrepr
  · exact Submodule.span_le.mpr fun _ ⟨i, hx⟩ ↦ hx ▸ (newSpace k 𝔫 χ).smul_mem (c i)⁻¹ (b i).2
  · intro x hx
    have hsum : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i).1 := by
      have h := congrArg (newSpace k 𝔫 χ).subtype (b.sum_repr ⟨x, hx⟩).symm
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using h
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hbi : (b i).1 = c i • f i := by simp [f, smul_smul, mul_inv_cancel₀ (hc i)]
    rw [hbi]
    exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

omit [NumberField.IsTotallyReal F] in
private theorem char_comp_eq_of_common_pullback {𝔫 𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰}
    (h₁ : 𝔪₁.1 ∣ 𝔫.1) (h₂ : 𝔪₂.1 ∣ 𝔫.1)
    {χ₁ : NarrowRayClassGroup 𝔪₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔪₂ →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ₁ : χ₁.comp (narrowClassMap h₁) = χ) (hχ₂ : χ₂.comp (narrowClassMap h₂) = χ) :
    χ₁.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_right 𝔪₁.1 𝔪₂.1)) =
      χ₂.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_left 𝔪₂.1 𝔪₁.1)) := by
  let 𝔏 := (𝔪₁ * 𝔪₂) * 𝔫
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := classMap_surjective
    (Modulus.dvd_iff.mpr ⟨dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1, Finset.Subset.refl _⟩ :
      narrowRayModulus (𝔪₁ * 𝔪₂) ∣ narrowRayModulus 𝔏) c
  have hL : (χ₁.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_right 𝔪₁.1 𝔪₂.1)))
      (narrowClassMap (𝔫 := 𝔏) (dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1) y) =
      χ (narrowClassMap (𝔫 := 𝔏) (dvd_mul_left 𝔫.1 (𝔪₁ * 𝔪₂).1) y) := by
    rw [← hχ₁]; simp only [MonoidHom.comp_apply, narrowClassMap]
    congr 1
    exact (DFunLike.congr_fun (classMap_comp_classMap _ _) y).trans
      (DFunLike.congr_fun (classMap_comp_classMap _ _) y).symm
  have hR : (χ₂.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_left 𝔪₂.1 𝔪₁.1)))
      (narrowClassMap (𝔫 := 𝔏) (dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1) y) =
      χ (narrowClassMap (𝔫 := 𝔏) (dvd_mul_left 𝔫.1 (𝔪₁ * 𝔪₂).1) y) := by
    rw [← hχ₂]; simp only [MonoidHom.comp_apply, narrowClassMap]
    congr 1
    exact (DFunLike.congr_fun (classMap_comp_classMap _ _) y).trans
      (DFunLike.congr_fun (classMap_comp_classMap _ _) y).symm
  exact hL.trans hR.symm

private theorem heckeT_eq_smul_of_mem_oldSpanOfNewform (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F}
    (hf : IsNormalizedNewform P k 𝔪 χ₀ f) {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {g : AdelicFn F} (hg : g ∈ oldSpanOfNewform k 𝔫 𝔪 f) :
    heckeT k 𝔫 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g := by
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨𝔡, h𝔡, rfl⟩
    rw [heckeT_levelRaise_eq hk hdiv h𝔡 hχ hndvd hf.1
      (levelRaise_mem_CuspFormsChar_of_dvd hdiv h𝔡 hχ hf.1), hf.2.2.1 v, map_smul]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul c _ _ h1 => rw [map_smul, h1, smul_comm]

/-- Pairwise distinct normalized newforms of levels `𝔪 i ∣ 𝔫` with compatible nebentypes have
independent oldclasses `oldSpanOfNewform k 𝔫 (𝔪 i) (f i)` inside `S_k(𝔫, χ)`. -/
theorem iSupIndep_oldSpanOfNewform (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {ι : Type*} [Fintype ι] (𝔪 : ι → (Ideal (𝓞 F))⁰) (hdiv : ∀ i, (𝔪 i).1 ∣ 𝔫.1)
    (χ₀ : ∀ i, NarrowRayClassGroup (𝔪 i) →* ℂˣ) (f : ι → AdelicFn F)
    (hχ : ∀ i, (χ₀ i).comp (narrowClassMap (hdiv i)) = χ)
    (hnew : ∀ i, IsNormalizedNewform P k (𝔪 i) (χ₀ i) (f i))
    (hinj : ∀ i j, i ≠ j → f i ≠ f j) :
    iSupIndep fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (f i) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let V : ι → Submodule ℂ (AdelicFn F) := fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (f i)
  have hsep : ∀ i j, i ≠ j → ∃ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 ∧
      (qExp P k (f i)).coeff (primeIdeal0 v) ≠ (qExp P k (f j)).coeff (primeIdeal0 v) := by
    intro i j hij
    by_contra hall; push Not at hall
    have heq := strongMultiplicityOne_of_char_eq P hk (hnew i) (hnew j)
      (char_comp_eq_of_common_pullback (hdiv i) (hdiv j) (hχ i) (hχ j))
      (narrowRayModulus 𝔫).support fun v hv ↦
        hall v (fun hd ↦ hv ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hd))
    exact hinj i j hij heq.2
  have hdisj : ∀ (i : ι) (s : Finset ι), i ∉ s → Disjoint (V i) (⨆ j ∈ s, V j) := by
    intro i s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert l s _ ih =>
      intro hi
      have hil : i ≠ l := fun h ↦ hi (h ▸ Finset.mem_insert_self l s)
      have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      obtain ⟨v, hndvd, hne⟩ := hsep i l hil
      have hinv : ∀ w ∈ ⨆ j ∈ s, V j, heckeT k 𝔫 (primeIdeal0 v) w ∈ ⨆ j ∈ s, V j := by
        intro w hw
        have hle : (⨆ j ∈ s, V j) ≤ (⨆ j ∈ s, V j).comap (heckeT k 𝔫 (primeIdeal0 v)) :=
          iSup₂_le fun j hj u hu ↦ by
            rw [Submodule.mem_comap,
              heckeT_eq_smul_of_mem_oldSpanOfNewform P hk1 (hdiv j) (hχ j) (hnew j) hndvd hu]
            exact Submodule.smul_mem _ _
              (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hu))
        exact hle hw
      rw [Finset.iSup_insert, Submodule.disjoint_def]
      intro x hxi hxls
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxls
      set a := (qExp P k (f i)).coeff (primeIdeal0 v)
      set b := (qExp P k (f l)).coeff (primeIdeal0 v)
      have hTyz : heckeT k 𝔫 (primeIdeal0 v) (y + z) - b • (y + z) = (a - b) • (y + z) := by
        rw [heckeT_eq_smul_of_mem_oldSpanOfNewform P hk1 (hdiv i) (hχ i) (hnew i) hndvd hxi,
          sub_smul]
      have hTz : heckeT k 𝔫 (primeIdeal0 v) (y + z) - b • (y + z) =
          heckeT k 𝔫 (primeIdeal0 v) z - b • z := by
        rw [map_add, smul_add,
          heckeT_eq_smul_of_mem_oldSpanOfNewform P hk1 (hdiv l) (hχ l) (hnew l) hndvd hy]
        abel
      have hzero : (a - b) • (y + z) = 0 := Submodule.disjoint_def.mp (ih his) _
        ((V i).smul_mem (a - b) hxi)
        (hTyz ▸ hTz ▸ Submodule.sub_mem _ (hinv z hz) (Submodule.smul_mem _ b hz))
      exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  rw [iSupIndep_def]
  intro i
  have hsupeq : (⨆ (j) (_ : j ≠ i), V j) = ⨆ j ∈ Finset.univ.erase i, V j := by
    simp [Finset.mem_erase]
  rw [hsupeq]
  exact hdisj i (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)

private theorem levelRaise_one_of_mem {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k 𝔫 (by simpa using levelRaise_mem (𝔮 := 1) hf) hf ?_
  rw [qExp_levelRaise P hf]
  ext 𝔞
  · simp [levelRaiseQ, QExpansion.coeff]
  · simp [levelRaiseQ, QExpansion.const]

private theorem levelRaise_mul_of_mem {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  have hb : levelRaise k b f ∈ ModularForms k (K1 (𝔫 * b)) := levelRaise_mem hf
  have hab : levelRaise k a (levelRaise k b f) ∈ ModularForms k (K1 (𝔫 * (a * b))) := by
    simpa [mul_assoc, mul_comm a b] using levelRaise_mem (𝔮 := a) hb
  refine qExp_injOn P k (𝔫 * (a * b)) (levelRaise_mem hf) hab ?_
  rw [qExp_levelRaise P hf, qExp_levelRaise P hb, qExp_levelRaise P hf, levelRaiseQ_comp]

omit [NumberField.IsTotallyReal F] in
private theorem finite_dvd_ideal0 (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite {𝔪 : (Ideal (𝓞 F))⁰ // 𝔪.1 ∣ 𝔫.1} := by
  classical
  have h𝔫0 : 𝔫.1 ≠ 0 := nonZeroDivisors.ne_zero 𝔫.2
  let S : Finset (Multiset (Ideal (𝓞 F))) :=
    (UniqueFactorizationMonoid.normalizedFactors 𝔫.1).powerset.toFinset
  refine Finite.of_injective (fun 𝔪 : {𝔪 : (Ideal (𝓞 F))⁰ // 𝔪.1 ∣ 𝔫.1} ↦
    (⟨UniqueFactorizationMonoid.normalizedFactors 𝔪.1.1,
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (nonZeroDivisors.ne_zero 𝔪.1.2) h𝔫0).mp 𝔪.2))⟩ : S)) ?_
  intro 𝔪₁ 𝔪₂ heq
  have hnf : UniqueFactorizationMonoid.normalizedFactors 𝔪₁.1.1 =
      UniqueFactorizationMonoid.normalizedFactors 𝔪₂.1.1 := congrArg Subtype.val heq
  have h12 : 𝔪₁.1.1 ∣ 𝔪₂.1.1 :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (nonZeroDivisors.ne_zero 𝔪₁.1.2) (nonZeroDivisors.ne_zero 𝔪₂.1.2)).mpr hnf.le
  have h21 : 𝔪₂.1.1 ∣ 𝔪₁.1.1 :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (nonZeroDivisors.ne_zero 𝔪₂.1.2) (nonZeroDivisors.ne_zero 𝔪₁.1.2)).mpr hnf.ge
  exact Subtype.ext (Subtype.ext (le_antisymm (Ideal.le_of_dvd h21) (Ideal.le_of_dvd h12)))

omit [NumberField.IsTotallyReal F] in
private theorem char_eq_of_comp_narrowClassMap_eq {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {χ₁ χ₂ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    (h : χ₁.comp (narrowClassMap hdiv) = χ₂.comp (narrowClassMap hdiv)) : χ₁ = χ₂ := by
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := classMap_surjective
    (Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩ : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫) c
  exact DFunLike.congr_fun h y

omit [NumberField.IsTotallyReal F] in
private theorem absNorm_lt_of_dvd_of_ne {𝔪 𝔩 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔩.1)
    (hne : 𝔪 ≠ 𝔩) : Ideal.absNorm 𝔪.1 < Ideal.absNorm 𝔩.1 := by
  let 𝔯 := idealDiv 𝔩 𝔪
  have hsp : 𝔩 = 𝔪 * 𝔯 := idealDiv_spec hdiv
  have h𝔯_ne1 : 𝔯.1 ≠ ⊤ := fun htop ↦ hne (by
    rw [hsp]; exact Subtype.ext (by simp [htop]))
  have h𝔯1 : 1 < Ideal.absNorm 𝔯.1 := by
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔯.2))
    have hne1 := Ideal.absNorm_eq_one_iff.not.mpr h𝔯_ne1
    omega
  have h𝔪pos : 0 < Ideal.absNorm 𝔪.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2))
  rw [hsp, Submonoid.coe_mul, map_mul]
  exact lt_mul_of_one_lt_right h𝔪pos h𝔯1

/-- **Atkin–Lehner–Miyake–Casselman direct-sum decomposition** matching
`HilbertNewformProp.directSumDecomp` in frozen Wave 0 seam `S-#5` (`Interface/HilbertNewforms.lean`). -/
theorem directSumDecomp (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ∃ (ι : Type) (_ : Fintype ι) (𝔪 : ι → (Ideal (𝓞 F))⁰)
      (hdiv : ∀ i, (𝔪 i).1 ∣ 𝔫.1) (χ₀ : ∀ i, NarrowRayClassGroup (𝔪 i) →* ℂˣ)
      (f : ι → AdelicFn F),
      (∀ i, (χ₀ i).comp (narrowClassMap (hdiv i)) = χ) ∧
      (∀ i, IsNormalizedNewform P k (𝔪 i) (χ₀ i) (f i)) ∧
      (∀ i j, i ≠ j → f i ≠ f j) ∧
      (iSupIndep fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (f i)) ∧
      (⨆ i, oldSpanOfNewform k 𝔫 (𝔪 i) (f i)) = CuspFormsChar k 𝔫 χ := by
  classical
  let D : Type := {𝔪 : (Ideal (𝓞 F))⁰ // ∃ h : 𝔪.1 ∣ 𝔫.1,
    ∃ ψ : NarrowRayClassGroup 𝔪 →* ℂˣ, ψ.comp (narrowClassMap h) = χ}
  have : Finite {𝔪 : (Ideal (𝓞 F))⁰ // 𝔪.1 ∣ 𝔫.1} := finite_dvd_ideal0 𝔫
  have : Finite D := Finite.of_injective (fun d : D ↦ (⟨d.1, d.2.1⟩ : {𝔪 : (Ideal (𝓞 F))⁰ // 𝔪.1 ∣ 𝔫.1}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {𝔪 : (Ideal (𝓞 F))⁰ // 𝔪.1 ∣ 𝔫.1} ↦ x.1) h)
  let : Fintype D := Fintype.ofFinite D
  let hdivD : ∀ d : D, d.1.1 ∣ 𝔫.1 := fun d ↦ d.2.1
  let χD : ∀ d : D, NarrowRayClassGroup d.1 →* ℂˣ := fun d ↦ d.2.2.choose
  have hχD : ∀ d : D, (χD d).comp (narrowClassMap (hdivD d)) = χ := fun d ↦ d.2.2.choose_spec
  let basis (d : D) := exists_newform_basis_newSpace P hk d.1 (χD d)
  let ιD : D → Type := fun d ↦ (basis d).choose
  let : ∀ d : D, Fintype (ιD d) := fun d ↦ (basis d).choose_spec.choose
  let fD : ∀ d : D, ιD d → AdelicFn F := fun d ↦ (basis d).choose_spec.choose_spec.choose
  have hnewD : ∀ (d : D) (j : ιD d), IsNormalizedNewform P k d.1 (χD d) (fD d j) :=
    fun d ↦ (basis d).choose_spec.choose_spec.choose_spec.1
  have hinjD : ∀ (d : D) (j₁ j₂ : ιD d), j₁ ≠ j₂ → fD d j₁ ≠ fD d j₂ :=
    fun d ↦ (basis d).choose_spec.choose_spec.choose_spec.2.1
  have hspanD : ∀ d : D, Submodule.span ℂ (Set.range (fD d)) = newSpace k d.1 (χD d) :=
    fun d ↦ (basis d).choose_spec.choose_spec.choose_spec.2.2
  let ι : Type := Σ d : D, ιD d
  let 𝔪 : ι → (Ideal (𝓞 F))⁰ := fun i ↦ i.1.1
  let hdiv : ∀ i, (𝔪 i).1 ∣ 𝔫.1 := fun i ↦ hdivD i.1
  let χ₀ : ∀ i, NarrowRayClassGroup (𝔪 i) →* ℂˣ := fun i ↦ χD i.1
  let f : ι → AdelicFn F := fun i ↦ fD i.1 i.2
  have hχ : ∀ i, (χ₀ i).comp (narrowClassMap (hdiv i)) = χ := fun i ↦ hχD i.1
  have hnew : ∀ i, IsNormalizedNewform P k (𝔪 i) (χ₀ i) (f i) := fun i ↦ hnewD i.1 i.2
  have hinj : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → f i₁ ≠ f i₂ := by
    rintro ⟨d₁, j₁⟩ ⟨d₂, j₂⟩ hne hfEq
    by_cases hd : d₁ = d₂
    · subst hd; exact hinjD d₁ j₁ j₂ (fun hj ↦ hne (hj ▸ rfl)) hfEq
    · have hlevel := (strongMultiplicityOne_of_char_eq P hk (hnewD d₁ j₁) (hnewD d₂ j₂)
        (char_comp_eq_of_common_pullback (hdivD d₁) (hdivD d₂) (hχD d₁) (hχD d₂))
        ∅ fun v _ ↦ congrArg (fun g ↦ (qExp P k g).coeff (primeIdeal0 v)) hfEq).1
      exact hd (Subtype.ext hlevel)
  have hindep : iSupIndep fun i ↦ oldSpanOfNewform k 𝔫 (𝔪 i) (f i) :=
    iSupIndep_oldSpanOfNewform P hk 𝔪 hdiv χ₀ f hχ hnew hinj
  let W : Submodule ℂ (AdelicFn F) := ⨆ i, oldSpanOfNewform k 𝔫 (𝔪 i) (f i)
  have hW_le : W ≤ CuspFormsChar k 𝔫 χ :=
    iSup_le fun i ↦ oldSpanOfNewform_le_CuspFormsChar (hdiv i) (hχ i) (hnew i).1
  have hcover : ∀ (N : ℕ) (𝔩 : (Ideal (𝓞 F))⁰), Ideal.absNorm 𝔩.1 = N →
      ∀ (hl : 𝔩.1 ∣ 𝔫.1) (ψ : NarrowRayClassGroup 𝔩 →* ℂˣ),
        ψ.comp (narrowClassMap hl) = χ →
        ∀ (𝔡 : (Ideal (𝓞 F))⁰), (𝔩 * 𝔡).1 ∣ 𝔫.1 →
          (CuspFormsChar k 𝔩 ψ).map (levelRaise k 𝔡) ≤ W := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro 𝔩 rfl hl ψ hψ 𝔡 h𝔡
      rw [← sup_oldSpace_newSpace k 𝔩 ψ, Submodule.map_sup]
      refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        refine iSup₂_le fun 𝔪₀ hdiv₀ ↦ iSup_le fun hne₀ ↦ iSup₂_le fun ψ₀ hψ₀ ↦
          iSup₂_le fun 𝔡₀ h𝔡₀ ↦ ?_
        rintro _ ⟨g, hg, rfl⟩
        rw [Submodule.mem_comap,
          ← levelRaise_mul_of_mem (CuspFormsChar_le_CuspForms k 𝔪₀ ψ₀ hg).1]
        have hm_dvd : 𝔪₀.1 ∣ 𝔫.1 := dvd_trans hdiv₀ hl
        have hψ₀_comp : ψ₀.comp (narrowClassMap hm_dvd) = χ := by
          rw [← hψ, ← hψ₀, MonoidHom.comp_assoc]; congr 1
          exact (classMap_comp_classMap _ _).symm
        have hmd_dvd : (𝔪₀ * (𝔡 * 𝔡₀)).1 ∣ 𝔫.1 := by
          have : (𝔪₀ * (𝔡 * 𝔡₀)).1 = (𝔪₀ * 𝔡₀).1 * 𝔡.1 := by
            simp only [Submonoid.coe_mul]; ring
          rw [this]
          exact dvd_trans (mul_dvd_mul_right h𝔡₀ 𝔡.1) h𝔡
        exact ih (Ideal.absNorm 𝔪₀.1) (absNorm_lt_of_dvd_of_ne hdiv₀ hne₀) 𝔪₀ rfl
          hm_dvd ψ₀ hψ₀_comp (𝔡 * 𝔡₀) hmd_dvd (Submodule.mem_map_of_mem hg)
      · let d : D := ⟨𝔩, hl, ψ, hψ⟩
        have hψ_eq : ψ = χD d := char_eq_of_comp_narrowClassMap_eq hl (hψ.trans (hχD d).symm)
        rw [hψ_eq, ← hspanD d, Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.mem_iSup_of_mem ⟨d, j⟩
          (Submodule.subset_span ⟨𝔡, h𝔡, rfl⟩)
  have hle_W : CuspFormsChar k 𝔫 χ ≤ W := by
    intro g hg
    have h1 : (CuspFormsChar k 𝔫 χ).map (levelRaise k 1) ≤ W :=
      hcover (Ideal.absNorm 𝔫.1) 𝔫 rfl dvd_rfl χ
        (MonoidHom.ext fun c ↦ by
          obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) c
          simp [narrowClassMap]) 1 (by simp)
    rw [← levelRaise_one_of_mem (CuspFormsChar_le_CuspForms k 𝔫 χ hg).1]
    exact h1 (Submodule.mem_map_of_mem hg)
  exact ⟨ι, inferInstance, 𝔪, hdiv, χ₀, f, hχ, hnew, hinj, hindep, le_antisymm hW_le hle_W⟩

end Lib.HilbertModularForms
