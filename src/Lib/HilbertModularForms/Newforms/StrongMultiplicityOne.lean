module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Newforms.CoprimeFilter
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalDichotomy
import Lib.HilbertModularForms.Newforms.NewSpaceAtLevelRaise
import Lib.HilbertModularForms.Newforms.NewSpaceAtLift
import Lib.HilbertModularForms.Newforms.NormalizedNewform
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Strong Multiplicity One

Re-exports `NewSpace` and `NormalizedNewform` and proves Strong Multiplicity One for normalized
Hilbert cuspidal newforms (`strongMultiplicityOne_of_char_eq` and `strongMultiplicityOne`, matching
`HilbertNewformProp.strongMultiplicityOne` in `Interface/HilbertNewforms.lean`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- If two narrow ray class characters `χ₁, χ₂` agree on all prime ideals coprime to `𝔫₁ · 𝔫₂`,
then their pullbacks to `G_{𝔫₁·𝔫₂}⁺` are equal. -/
theorem char_comp_eq_of_forall_prime_charOnIdeal_eq
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}
    (hχ : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫₁.1 → ¬ v.asIdeal ∣ 𝔫₂.1 →
      charOnIdeal χ₁ v.asIdeal = charOnIdeal χ₂ v.asIdeal) :
    χ₁.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_right 𝔫₁.1 𝔫₂.1)) =
      χ₂.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_left 𝔫₂.1 𝔫₁.1)) := by
  classical
  let ψ₁ := χ₁.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_right 𝔫₁.1 𝔫₂.1))
  let ψ₂ := χ₂.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_left 𝔫₂.1 𝔫₁.1))
  have hmain : ∀ (N : ℕ) (I : integralIdealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂))), Ideal.absNorm I.1 = N →
      ψ₁ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) I) = ψ₂ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) I) := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro I rfl; by_cases htop : I.1 = ⊤
      · rw [show I = 1 from Subtype.ext (by simpa using htop), map_one, map_one, map_one]
      · obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal I.1 htop
        have hI0 : I.1 ≠ ⊥ := (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.property)).1
        let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭.isPrime, fun hb ↦ hI0 (le_bot_iff.mp (hb ▸ hle))⟩
        have hvI : v.asIdeal ∣ I.1 := Ideal.dvd_iff_le.mpr hle
        let I0 : (Ideal (𝓞 F))⁰ := ⟨I.1, mem_nonZeroDivisors_of_ne_zero hI0⟩
        let J0 : (Ideal (𝓞 F))⁰ := idealDiv I0 (primeIdeal0 v)
        have hsp : I.1 = v.asIdeal * J0.1 := congrArg Subtype.val (idealDiv_spec (𝔪 := I0) (𝔮 := primeIdeal0 v) hvI)
        have hI_mem (v' : HeightOneSpectrum (𝓞 F)) (hv' : v'.asIdeal ∣ (𝔫₁ * 𝔫₂).1) : ¬ v'.asIdeal ∣ I.1 :=
          (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.property)).2 v'
            ((Modulus.mem_support_iff (narrowRayModulus (𝔫₁ * 𝔫₂)) v').mpr hv')
        have hv_ndvd : ¬ v.asIdeal ∣ (𝔫₁ * 𝔫₂).1 := fun hd ↦ hI_mem v hd hvI
        have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) :=
          mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime hv_ndvd
        have hJ_mem : J0.1 ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)) :=
          Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
            ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero J0.2,
              fun w hw hwd ↦ hI_mem w ((Modulus.mem_support_iff (narrowRayModulus (𝔫₁ * 𝔫₂)) w).mp hw)
                (dvd_trans hwd (by rw [hsp]; exact dvd_mul_left _ _))⟩)
        have hv_gt1 : 1 < Ideal.absNorm v.asIdeal := by
          have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
          have := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top; omega
        have hJ_lt : Ideal.absNorm J0.1 < Ideal.absNorm I.1 := by
          rw [hsp, map_mul]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
            (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero J0.2))) hv_gt1
        have hv_eq : ψ₁ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) ⟨v.asIdeal, hv_mem⟩) =
            ψ₂ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) ⟨v.asIdeal, hv_mem⟩) := Units.ext <| by
          rw [show (ψ₁ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) ⟨v.asIdeal, hv_mem⟩) : ℂ) = charOnIdeal χ₁ v.asIdeal by
                rw [← charOnIdeal_comp_narrowClassMap (dvd_mul_right 𝔫₁.1 𝔫₂.1) hv_ndvd]; simp only [ψ₁, charOnIdeal, hv_mem, ↓reduceDIte],
              show (ψ₂ (idealClass (narrowRayModulus (𝔫₁ * 𝔫₂)) ⟨v.asIdeal, hv_mem⟩) : ℂ) = charOnIdeal χ₂ v.asIdeal by
                rw [← charOnIdeal_comp_narrowClassMap (dvd_mul_left 𝔫₂.1 𝔫₁.1) hv_ndvd]; simp only [ψ₂, charOnIdeal, hv_mem, ↓reduceDIte]]
          exact hχ v (fun hd ↦ hv_ndvd (dvd_mul_of_dvd_left hd 𝔫₂.1)) (fun hd ↦ hv_ndvd (dvd_mul_of_dvd_right hd 𝔫₁.1))
        rw [show I = ⟨v.asIdeal, hv_mem⟩ * ⟨J0.1, hJ_mem⟩ from Subtype.ext hsp, idealClass_mul,
          map_mul, map_mul, hv_eq, ih (Ideal.absNorm J0.1) hJ_lt ⟨J0.1, hJ_mem⟩ rfl]
  refine MonoidHom.ext fun c ↦ ?_; obtain ⟨I, rfl⟩ := idealClass_surjective (narrowRayModulus (𝔫₁ * 𝔫₂)) c
  exact hmain (Ideal.absNorm I.1) I rfl

omit [NumberField.IsTotallyReal F] in
private theorem dvd_idealDiv_of_dvd_quot {𝔫 𝔞 𝔮 : (Ideal (𝓞 F))⁰}
    (h1 : 𝔞.1 ∣ 𝔫.1) (h2 : 𝔮.1 ∣ 𝔫.1) (h3 : 𝔮.1 ∣ (idealDiv 𝔫 𝔞).1) :
    𝔞.1 ∣ (idealDiv 𝔫 𝔮).1 := by
  obtain ⟨r, hr⟩ := h3
  exact ⟨r, mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) <| by
    rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := 𝔮) h2),
      congrArg Subtype.val (idealDiv_spec h1), Submonoid.coe_mul, hr]; ring⟩

private theorem newSpaceAt_congr {k : ℤ} {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hm : 𝔪 = 𝔫)
    {ψ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hψ : ∀ c : NarrowRayClassGroup 𝔫, ψ (narrowClassMap (by rw [hm]) c) = χ c)
    {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F} (hf : f ∈ newSpaceAt k 𝔪 ψ 𝔭) :
    f ∈ newSpaceAt k 𝔫 χ 𝔭 := by
  subst hm; have heq : ψ = χ := MonoidHom.ext fun c ↦ by simpa [narrowClassMap] using hψ c
  rwa [← heq]

private theorem levelRaise_one (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  classical
  have hq : levelRaiseQ (1 : (Ideal (𝓞 F))⁰) (qExp P k f) = qExp P k f := by
    ext 𝔞
    · have h1 := idealDiv_spec (show (1 : (Ideal (𝓞 F))⁰).1 ∣ 𝔞.1 from one_dvd _)
      rw [one_mul] at h1
      simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (1 : (Ideal (𝓞 F))⁰).1 ∣ 𝔞.1 from one_dvd _) h, ← h1]
    · simp [levelRaiseQ, QExpansion.const]
  exact qExp_injOn P k (𝔫 * 1) (levelRaise_mem hf) (by simpa using hf) ((qExp_levelRaise P hf).trans hq)

private theorem levelRaise_mul (P : PolarizationData F) {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  have hmem₂ : levelRaise k a (levelRaise k b f) ∈ ModularForms k (K1 (𝔫 * (a * b))) := by
    have h := levelRaise_mem (𝔮 := a) (levelRaise_mem (𝔮 := b) hf)
    rwa [show (𝔫 * b) * a = 𝔫 * (a * b) by ac_rfl] at h
  exact qExp_injOn P k (𝔫 * (a * b)) (levelRaise_mem hf) hmem₂ <| by
    rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf, ← levelRaiseQ_comp]

private theorem levelRaise_mem_oldSpaceAt (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 𝔮 : HeightOneSpectrum (𝓞 F)} (hdiv_p : 𝔭.asIdeal ∣ 𝔫.1) (hdiv_q : 𝔮.asIdeal ∣ 𝔫.1)
    (hne : 𝔮 ≠ 𝔭) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔮)) →* ℂˣ}
    (hχ₀ : χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv_q)) = χ) {w : AdelicFn F}
    (hw : w ∈ oldSpaceAt k (idealDiv 𝔫 (primeIdeal0 𝔮)) χ₀ 𝔭) :
    levelRaise k (primeIdeal0 𝔮) w ∈ oldSpaceAt k 𝔫 χ 𝔭 := by
  let p₀ := primeIdeal0 𝔭; let q₀ := primeIdeal0 𝔮
  have hdiv' : 𝔭.asIdeal ∣ (idealDiv 𝔫 q₀).1 := by
    have hsp := congrArg Subtype.val (idealDiv_spec (𝔮 := q₀) hdiv_q); rw [Submonoid.coe_mul] at hsp
    exact (𝔭.prime.dvd_or_dvd (hsp ▸ hdiv_p)).resolve_left (not_dvd_of_ne hne.symm)
  change w ∈ (oldSpaceAt k 𝔫 χ 𝔭).comap (levelRaise k q₀)
  refine (iSup_le fun _ ↦ iSup₂_le fun ψ₀ hψ₀ ↦ ?_ :
    oldSpaceAt k (idealDiv 𝔫 q₀) χ₀ 𝔭 ≤ (oldSpaceAt k 𝔫 χ 𝔭).comap (levelRaise k q₀)) hw
  let 𝔪' := idealDiv (idealDiv 𝔫 q₀) p₀; let 𝔪 := idealDiv 𝔫 p₀
  have hm_eq : 𝔪 = 𝔪' * q₀ := Subtype.ext <| mul_left_cancel₀ (nonZeroDivisors.ne_zero p₀.2) <| by
    rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := p₀) hdiv_p),
      congrArg Subtype.val (idealDiv_spec (𝔮 := q₀) hdiv_q), Submonoid.coe_mul,
      congrArg Subtype.val (idealDiv_spec (𝔪 := idealDiv 𝔫 q₀) (𝔮 := p₀) hdiv'),
      Submonoid.coe_mul, Submonoid.coe_mul, mul_comm q₀.1, mul_assoc]
  have hm_dvd : 𝔪'.1 ∣ 𝔪.1 := by rw [hm_eq]; exact dvd_mul_right _ _
  let ψ₁ := ψ₀.comp (narrowClassMap hm_dvd)
  have hψ₁ : ψ₁.comp (narrowClassMap (idealDiv_dvd_self hdiv_p)) = χ := by
    rw [MonoidHom.comp_assoc, show (narrowClassMap hm_dvd).comp (narrowClassMap (idealDiv_dvd_self hdiv_p)) =
      (narrowClassMap (idealDiv_dvd_self hdiv')).comp (narrowClassMap (idealDiv_dvd_self hdiv_q)) by
        simp only [narrowClassMap, classMap_comp_classMap], ← MonoidHom.comp_assoc, hψ₀, hχ₀]
  have hcast : ∀ {𝔞 : (Ideal (𝓞 F))⁰} (ha : 𝔞 = 𝔪' * q₀) (hda : 𝔪'.1 ∣ 𝔞.1) {x : AdelicFn F},
      x ∈ CuspFormsChar k 𝔪' ψ₀ → levelRaise k q₀ x ∈ CuspFormsChar k 𝔞 (ψ₀.comp (narrowClassMap hda)) := by
    intro 𝔞 ha hda x hx; subst ha
    exact ⟨levelRaise_mem_char hx.1, (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪' ψ₀ hx)).2⟩
  refine sup_le (fun x hx ↦ (le_iSup_of_le hdiv_p <| le_iSup₂_of_le ψ₁ hψ₁ le_sup_left :
      CuspFormsChar k 𝔪 ψ₁ ≤ oldSpaceAt k 𝔫 χ 𝔭) (hcast hm_eq hm_dvd hx)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_comap, ← levelRaise_mul P (CuspFormsChar_le_ModularFormsChar k 𝔪' ψ₀ hx).1,
    mul_comm q₀ p₀, levelRaise_mul P (CuspFormsChar_le_ModularFormsChar k 𝔪' ψ₀ hx).1]
  exact (le_iSup_of_le hdiv_p <| le_iSup₂_of_le ψ₁ hψ₁ le_sup_right :
    (CuspFormsChar k 𝔪 ψ₁).map (levelRaise k p₀) ≤ oldSpaceAt k 𝔫 χ 𝔭)
    (Submodule.mem_map_of_mem (hcast hm_eq hm_dvd hx))

private theorem coeff_eq_zero_coprime_of_notMem (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    {d : AdelicFn F} (hd : d ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔪.1) →
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) → (qExp P k d).coeff 𝔪 = 0)
    (𝔪 : (Ideal (𝓞 F))⁰) (h𝔪 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) :
    (qExp P k d).coeff 𝔪 = 0 := by
  classical
  have hind : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔫.1) →
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔪.1) →
        (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) → (qExp P k d).coeff 𝔪 = 0) →
      ∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔪.1) →
        (qExp P k d).coeff 𝔪 = 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ hT 𝔪 h𝔪n ↦ hT 𝔪 (fun _ hv ↦ absurd hv (Finset.notMem_empty _)) h𝔪n
    | @insert 𝔮 T _ ih =>
      intro hT_ndvd hT_van; refine ih (fun v hv ↦ hT_ndvd v (Finset.mem_insert_of_mem hv)) fun 𝔪 h𝔪T h𝔪n ↦
        qExp_coeff_eq_zero_drop_good_prime P hk (hT_ndvd 𝔮 (Finset.mem_insert_self 𝔮 T)) (T ∪ (narrowRayModulus 𝔫).support) hd
          (fun 𝔞 h𝔞 ↦ hT_van 𝔞 (fun v hv ↦ h𝔞 v ((Finset.mem_insert.mp hv).elim Or.inl (fun h ↦ Or.inr (Finset.mem_union_left _ h))))
            (fun v hv ↦ h𝔞 v (Or.inr (Finset.mem_union_right _ ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)))))
          𝔪 (fun v hv ↦ (Finset.mem_union.mp hv).elim (h𝔪T v) fun hvn ↦ h𝔪n v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp hvn))
  exact hind (S.filter fun v ↦ ¬ v.asIdeal ∣ 𝔫.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2) (fun 𝔪 h𝔪S' h𝔪n ↦
    hvan 𝔪 (fun v hvS ↦ by by_cases hvn : v.asIdeal ∣ 𝔫.1; exact h𝔪n v hvn; exact h𝔪S' v (Finset.mem_filter.mpr ⟨hvS, hvn⟩)) h𝔪n) 𝔪 h𝔪

private theorem heckeT_level_eq_coeff (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₀ 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔫₀.1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔫₀ →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ : χ₀.comp (narrowClassMap hdiv) = χ)
    {f : AdelicFn F} (hf : IsNormalizedNewform P k 𝔫₀ χ₀ f) (hf_mem : f ∈ CuspFormsChar k 𝔫 χ)
    {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔫.1) :
    heckeT k 𝔫 (primeIdeal0 v) f = (qExp P k f).coeff (primeIdeal0 v) • f := by
  have hlr : levelRaise k (1 : (Ideal (𝓞 F))⁰) f = f :=
    levelRaise_one P (CuspFormsChar_le_ModularFormsChar k 𝔫₀ χ₀ hf.1).1
  conv_lhs => rw [← hlr]
  rw [heckeT_levelRaise_eq hk hdiv (by simpa using hdiv) hχ hndvd hf.1 (by simpa [hlr] using hf_mem),
    hf.2.2.1 v, map_smul, hlr]

private theorem strongMultiplicityOne_dvd (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ} {f₁ f₂ : AdelicFn F}
    (hf₁ : IsNormalizedNewform P k 𝔫₁ χ₁ f₁) (hf₂ : IsNormalizedNewform P k 𝔫₂ χ₂ f₂)
    (hχ : χ₁.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_right 𝔫₁.1 𝔫₂.1)) =
      χ₂.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_left 𝔫₂.1 𝔫₁.1)))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hagree : ∀ v ∉ S, (qExp P k f₁).coeff (primeIdeal0 v) = (qExp P k f₂).coeff (primeIdeal0 v)) :
    𝔫₁.1 ∣ 𝔫₂.1 := by
  classical
  by_contra hnot_dvd
  have hn_nz : 𝔫₁.1 ⊓ 𝔫₂.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero (𝔫₁ * 𝔫₂).2
    (le_bot_iff.mp ((le_inf Ideal.mul_le_left Ideal.mul_le_right).trans (by simp [h0])))
  let 𝔫 : (Ideal (𝓞 F))⁰ := ⟨𝔫₁.1 ⊓ 𝔫₂.1, mem_nonZeroDivisors_of_ne_zero hn_nz⟩
  have hdiv₁ : 𝔫₁.1 ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr inf_le_left
  have hdiv₂ : 𝔫₂.1 ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr inf_le_right
  have hdvd_mul : 𝔫.1 ∣ (𝔫₁ * 𝔫₂).1 := Ideal.dvd_iff_le.mpr (le_inf Ideal.mul_le_left Ideal.mul_le_right)
  let 𝔡₁ := idealDiv 𝔫 𝔫₁; let 𝔡₂ := idealDiv 𝔫 𝔫₂
  have hd₂_ne1 : 𝔡₂ ≠ 1 := fun h1 ↦ hnot_dvd <| by
    have hsp := idealDiv_spec hdiv₂; rw [show idealDiv 𝔫 𝔫₂ = 𝔡₂ from rfl, h1, mul_one] at hsp; exact hsp ▸ hdiv₁
  obtain ⟨𝔭, h𝔭_max, hp_le⟩ := Ideal.exists_le_maximal 𝔡₂.1 fun ht ↦ hd₂_ne1 (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
  let 𝔭₀ : HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭_max.isPrime, fun hb ↦
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔡₂.2 : 𝔡₂.1 ≠ ⊥) (le_bot_iff.mp (hb ▸ hp_le))⟩
  have hp_d₂ : 𝔭₀.asIdeal ∣ 𝔡₂.1 := Ideal.dvd_iff_le.mpr hp_le
  have hdiv_p : 𝔭₀.asIdeal ∣ 𝔫.1 := by rw [idealDiv_spec hdiv₂]; exact dvd_mul_of_dvd_right hp_d₂ _
  have hndvd_d₁ : ¬ 𝔭₀.asIdeal ∣ 𝔡₁.1 := fun hp_d₁ ↦ by
    have heq_n : (idealDiv 𝔫 (primeIdeal0 𝔭₀)).1 = 𝔫.1 := le_antisymm
      (le_inf (Ideal.le_of_dvd (dvd_idealDiv_of_dvd_quot hdiv₁ hdiv_p hp_d₁))
        (Ideal.le_of_dvd (dvd_idealDiv_of_dvd_quot hdiv₂ hdiv_p hp_d₂)))
      (Ideal.le_of_dvd (idealDiv_dvd_self hdiv_p))
    have htop : (primeIdeal0 𝔭₀).1 * 𝔫.1 = ⊤ * 𝔫.1 := by
      conv_lhs => rhs; rw [← heq_n]
      rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔭₀) hdiv_p), Ideal.top_mul]
    exact 𝔭₀.isPrime.ne_top (mul_right_cancel₀ (nonZeroDivisors.ne_zero 𝔫.2) htop)
  have hp₁ : 𝔭₀.asIdeal ∣ 𝔫₁.1 := (𝔭₀.prime.dvd_or_dvd (by
    rwa [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec hdiv₁)] : 𝔭₀.asIdeal ∣ 𝔫₁.1 * 𝔡₁.1)).resolve_right hndvd_d₁
  have hn₂_dvd : 𝔫₂.1 ∣ (idealDiv 𝔫 (primeIdeal0 𝔭₀)).1 := dvd_idealDiv_of_dvd_quot hdiv₂ hdiv_p hp_d₂
  let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := χ₁.comp (narrowClassMap hdiv₁)
  have hχ₂ : χ₂.comp (narrowClassMap hdiv₂) = χ := MonoidHom.ext fun c ↦ by
    obtain ⟨y, rfl⟩ := classMap_surjective (Modulus.dvd_iff.mpr ⟨hdvd_mul, Finset.Subset.refl _⟩ :
      narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔫₁ * 𝔫₂)) c
    have h1 := congrArg (· y) hχ
    dsimp only [χ]; simp only [MonoidHom.comp_apply, narrowClassMap, classMap_classMap] at h1 ⊢; exact h1.symm
  have hf₁_newAt : f₁ ∈ newSpaceAt k 𝔫 χ 𝔭₀ := newSpaceAt_congr (idealDiv_spec hdiv₁).symm
    (fun c ↦ by simp only [χ, MonoidHom.comp_apply, narrowClassMap, classMap_classMap])
    (newSpaceAt_of_newSpace_mul_coprime hp₁ hndvd_d₁ (mem_newSpace_of_isNormalizedNewform P (by omega) hf₁))
  have hf₂_oldAt : f₂ ∈ oldSpaceAt k 𝔫 χ 𝔭₀ := by
    let ψ₂ := χ₂.comp (narrowClassMap hn₂_dvd)
    have hψ₂ : ψ₂.comp (narrowClassMap (idealDiv_dvd_self hdiv_p)) = χ := by
      rw [MonoidHom.comp_assoc]; simp only [narrowClassMap, classMap_comp_classMap]; exact hχ₂
    have hcast : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪 = 𝔫₂ * idealDiv (idealDiv 𝔫 (primeIdeal0 𝔭₀)) 𝔫₂)
        (hd : 𝔫₂.1 ∣ 𝔪.1), CuspFormsChar (F := F) k 𝔫₂ χ₂ ≤ CuspFormsChar k 𝔪 (χ₂.comp (narrowClassMap hd)) := by
      intro 𝔪 hm _; subst hm; exact CuspFormsChar_le_mul χ₂
    exact (le_iSup_of_le hdiv_p <| le_iSup₂_of_le ψ₂ hψ₂ le_sup_left :
      CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭₀)) ψ₂ ≤ oldSpaceAt k 𝔫 χ 𝔭₀)
      (hcast (idealDiv_spec hn₂_dvd) hn₂_dvd hf₂.1)
  have hf₂_cusp : f₂ ∈ CuspFormsChar k 𝔫 χ := oldSpace_le_CuspFormsChar k 𝔫 χ (oldSpaceAt_le_oldSpace k 𝔫 χ 𝔭₀ hf₂_oldAt)
  have hd_mem : f₁ - f₂ ∈ CuspFormsChar k 𝔫 χ := (CuspFormsChar k 𝔫 χ).sub_mem hf₁_newAt.1 hf₂_cusp
  have hd1 : (qExp P k (f₁ - f₂)).coeff 1 = 0 := by
    have hsub : qExp P k (f₁ - f₂) = qExp P k f₁ - qExp P k f₂ := (qExpLinear P k).map_sub
      ⟨f₁, ModularForms_le_holomorphic k _ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf₁_newAt.1).1⟩
      ⟨f₂, ModularForms_le_holomorphic k _ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf₂_cusp).1⟩
    rw [hsub]; change (qExp P k f₁).coeff 1 - (qExp P k f₂).coeff 1 = 0; rw [hf₁.2.1, hf₂.2.1, sub_self]
  let M := (narrowRayModulus 𝔫).support
  have hM : ∀ 𝔮 ∈ M, 𝔮.asIdeal ∣ 𝔫.1 := fun 𝔮 h𝔮 ↦ (Modulus.mem_support_iff (narrowRayModulus 𝔫) 𝔮).mp h𝔮
  obtain ⟨g, hg, hd_sum⟩ := exists_eq_sum_oldSpaceAt_of_forall_coprime P (by omega) M hM hd_mem
    fun 𝔪 h𝔪 ↦ coeff_eq_zero_coprime_of_notMem P (by omega) S hd_mem
      (coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform P (by omega) S hd_mem hd1 fun v hvS hndvd ↦
        ⟨(qExp P k f₁).coeff (primeIdeal0 v), by
          rw [map_sub, heckeT_level_eq_coeff P (by omega) hdiv₁ rfl hf₁ hf₁_newAt.1 hndvd,
            heckeT_level_eq_coeff P (by omega) hdiv₂ hχ₂ hf₂ hf₂_cusp hndvd, hagree v hvS, smul_sub]⟩)
      𝔪 fun v hv ↦ h𝔪 v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)
  have hq0_c1 : (qExp P k (0 : AdelicFn F)).coeff 1 = 0 :=
    congrArg (fun q : QExpansion F ℂ ↦ q.coeff 1) (qExpLinear P k).map_zero
  have hsplit : ∀ 𝔮 : M, ∃ w u : AdelicFn F,
      w ∈ oldSpaceAt k 𝔫 χ 𝔭₀ ∧ u ∈ newSpaceAt k 𝔫 χ 𝔭₀ ∧ (qExp P k u).coeff 1 = 0 ∧ g 𝔮 = w + u := by
    intro 𝔮; by_cases hqp : 𝔮.1 = 𝔭₀
    · exact ⟨g 𝔮, 0, hqp ▸ (hg 𝔮).1, (newSpaceAt k 𝔫 χ 𝔭₀).zero_mem, hq0_c1, (add_zero _).symm⟩
    · have hg_cusp : g 𝔮 ∈ CuspFormsChar k 𝔫 χ :=
        oldSpace_le_CuspFormsChar k 𝔫 χ (oldSpaceAt_le_oldSpace k 𝔫 χ 𝔮.1 (hg 𝔮).1)
      rcases local_conductor_dichotomy P (hM 𝔮.1 𝔮.2) hg_cusp (hg 𝔮).2 with hg0 | ⟨χ₀, hχ₀, hh₀, hlr⟩
      · exact ⟨0, 0, (oldSpaceAt k 𝔫 χ 𝔭₀).zero_mem, (newSpaceAt k 𝔫 χ 𝔭₀).zero_mem, hq0_c1, by simp [hg0]⟩
      · let 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔮.1)
        obtain ⟨w₀, hw₀, u₀, hu₀C, hu₀_orth, hh₀_eq⟩ := exists_orth_decomp (oldSpaceAt k 𝔫' χ₀ 𝔭₀)
          ((oldSpaceAt_le_oldSpace k 𝔫' χ₀ 𝔭₀).trans (oldSpace_le_CuspFormsChar k 𝔫' χ₀)) hh₀
        have hdiv'_p : 𝔭₀.asIdeal ∣ 𝔫'.1 := by
          have hsp := congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔮.1) (hM 𝔮.1 𝔮.2))
          rw [Submonoid.coe_mul] at hsp
          exact (𝔭₀.prime.dvd_or_dvd (hsp ▸ hdiv_p)).resolve_left (not_dvd_of_ne (Ne.symm hqp))
        have hu_mem : levelRaise k (primeIdeal0 𝔮.1) u₀ ∈ newSpaceAt k 𝔫 χ 𝔭₀ :=
          newSpaceAt_congr ((mul_comm _ _).trans (idealDiv_spec (hM 𝔮.1 𝔮.2)).symm)
            (fun c ↦ by simp only [MonoidHom.comp_apply, narrowClassMap, classMap_classMap]; exact congrArg (· c) hχ₀)
            (levelRaise_prime_mem_newSpaceAt hdiv'_p hqp ⟨hu₀C, hu₀_orth⟩)
        have hu_c1 : (qExp P k (levelRaise k (primeIdeal0 𝔮.1) u₀)).coeff 1 = 0 := by
          rw [qExp_levelRaise P (CuspFormsChar_le_ModularFormsChar k 𝔫' χ₀ hu₀C).1]
          have hnd1 : ¬ 𝔮.1.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun hd ↦
            𝔮.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd hd (by simp)) isUnit_one)
          simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, primeIdeal0_val]
          exact ite_eq_right hnd1
        refine ⟨levelRaise k (primeIdeal0 𝔮.1) w₀, levelRaise k (primeIdeal0 𝔮.1) u₀,
          levelRaise_mem_oldSpaceAt P hdiv_p (hM 𝔮.1 𝔮.2) hqp hχ₀ hw₀, hu_mem, hu_c1, ?_⟩
        rw [hlr, hh₀_eq, map_add]
  choose w u hw_mem hu_mem hu_c1 hg_eq using hsplit
  have hsum_eq : f₁ - ∑ 𝔮 : M, u 𝔮 = f₂ + ∑ 𝔮 : M, w 𝔮 := by
    have h1 : f₁ - f₂ = ∑ 𝔮 : M, w 𝔮 + ∑ 𝔮 : M, u 𝔮 := by
      rw [hd_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun 𝔮 _ ↦ hg_eq 𝔮
    rw [sub_eq_iff_eq_add] at h1; rw [h1]; abel
  have hbot : f₁ - ∑ 𝔮 : M, u 𝔮 ∈ oldSpaceAt k 𝔫 χ 𝔭₀ ⊓ newSpaceAt k 𝔫 χ 𝔭₀ :=
    ⟨hsum_eq ▸ (oldSpaceAt k 𝔫 χ 𝔭₀).add_mem hf₂_oldAt ((oldSpaceAt k 𝔫 χ 𝔭₀).sum_mem fun 𝔮 _ ↦ hw_mem 𝔮),
      (newSpaceAt k 𝔫 χ 𝔭₀).sub_mem hf₁_newAt ((newSpaceAt k 𝔫 χ 𝔭₀).sum_mem fun 𝔮 _ ↦ hu_mem 𝔮)⟩
  have heq_sum : f₁ = ∑ 𝔮 : M, u 𝔮 := sub_eq_zero.mp <| congrArg Subtype.val
    (peterssonInner_definite (f := ⟨_, CuspFormsChar_le_CuspForms k 𝔫 χ hbot.2.1⟩) (hbot.2.2 _ hbot.1))
  have hc1_eq : (qExp P k f₁).coeff 1 = ∑ 𝔮 : M, (qExp P k (u 𝔮)).coeff 1 := by
    have hq_sum : qExp P k f₁ = ∑ 𝔮 : M, qExp P k (u 𝔮) :=
      (congrArg (qExpLinear P k) (Subtype.ext (by simpa using heq_sum) :
        (⟨f₁, ModularForms_le_holomorphic k _ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf₁_newAt.1).1⟩ :
          holomorphicSubmodule) = ∑ 𝔮 : M, ⟨u 𝔮, ModularForms_le_holomorphic k _
            (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (hu_mem 𝔮).1).1⟩)).trans (map_sum (qExpLinear P k) _ _)
    rw [hq_sum]; simp only [QExpansion.coeff, Prod.fst_sum, Finset.sum_apply]
  rw [hf₁.2.1, Finset.sum_eq_zero fun 𝔮 _ ↦ hu_c1 𝔮] at hc1_eq; exact one_ne_zero hc1_eq

private theorem isGoodHeckeEigenform_of_isNormalizedNewform (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : IsNormalizedNewform P k 𝔫 χ f) : IsGoodHeckeEigenform k 𝔫 χ f :=
  ⟨hf.1, fun h0 ↦ by
    have h0' : (qExp P k (0 : AdelicFn F)).coeff 1 = 0 :=
      congrArg (fun q : QExpansion F ℂ ↦ q.coeff 1) (qExpLinear P k).map_zero
    have h1 := hf.2.1; rw [h0, h0'] at h1; exact one_ne_zero h1.symm, fun v _ ↦ ⟨_, hf.2.2.1 v⟩⟩

/-- **Strong Multiplicity One (compatible nebentypes, pure Miyake–Atkin–Lehner–Li):**
two normalized newforms of levels `𝔫₁, 𝔫₂` whose nebentypes agree on `G_{𝔫₁·𝔫₂}⁺` and whose prime
coefficients agree outside a finite set `S` have `𝔫₁ = 𝔫₂` and `f₁ = f₂`. -/
theorem strongMultiplicityOne_of_char_eq (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
    {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ} {f₁ f₂ : AdelicFn F}
    (hf₁ : IsNormalizedNewform P k 𝔫₁ χ₁ f₁) (hf₂ : IsNormalizedNewform P k 𝔫₂ χ₂ f₂)
    (hχ : χ₁.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_right 𝔫₁.1 𝔫₂.1)) =
      χ₂.comp (narrowClassMap (𝔫 := 𝔫₁ * 𝔫₂) (dvd_mul_left 𝔫₂.1 𝔫₁.1)))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hagree : ∀ v ∉ S,
      (qExp P k f₁).coeff (primeIdeal0 v) = (qExp P k f₂).coeff (primeIdeal0 v)) :
    𝔫₁ = 𝔫₂ ∧ f₁ = f₂ := by
  have hdvd₁₂ : 𝔫₁.1 ∣ 𝔫₂.1 := strongMultiplicityOne_dvd P hk hf₁ hf₂ hχ S hagree
  have hχ_swap : χ₂.comp (narrowClassMap (𝔫 := 𝔫₂ * 𝔫₁) (dvd_mul_right 𝔫₂.1 𝔫₁.1)) =
      χ₁.comp (narrowClassMap (𝔫 := 𝔫₂ * 𝔫₁) (dvd_mul_left 𝔫₁.1 𝔫₂.1)) := by
    refine char_comp_eq_of_forall_prime_charOnIdeal_eq fun v hv₂ hv₁ ↦ ?_
    have hv₁₂ : ¬ v.asIdeal ∣ (𝔫₁ * 𝔫₂).1 := fun hd ↦
      (v.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hd)).elim
        (fun h ↦ hv₁ (Ideal.dvd_iff_le.mpr h)) (fun h ↦ hv₂ (Ideal.dvd_iff_le.mpr h))
    rw [← charOnIdeal_comp_narrowClassMap (dvd_mul_left 𝔫₂.1 𝔫₁.1) hv₁₂, ← hχ,
      charOnIdeal_comp_narrowClassMap (dvd_mul_right 𝔫₁.1 𝔫₂.1) hv₁₂]
  have hdvd₂₁ : 𝔫₂.1 ∣ 𝔫₁.1 :=
    strongMultiplicityOne_dvd P hk hf₂ hf₁ hχ_swap S fun v hv ↦ (hagree v hv).symm
  have hn_eq : 𝔫₁ = 𝔫₂ := Subtype.ext (dvd_antisymm hdvd₁₂ hdvd₂₁)
  subst hn_eq
  have hχ_eq : χ₁ = χ₂ := MonoidHom.ext fun c ↦ by
    obtain ⟨y, rfl⟩ := classMap_surjective (Modulus.dvd_iff.mpr ⟨dvd_mul_right 𝔫₁.1 𝔫₁.1,
      Finset.Subset.refl _⟩ : narrowRayModulus 𝔫₁ ∣ narrowRayModulus (𝔫₁ * 𝔫₁)) c
    exact (congrArg (· y) hχ : _)
  subst hχ_eq
  refine ⟨rfl, ?_⟩
  obtain ⟨c, _, hc⟩ := multiplicityOne_newSpace P (by omega)
    (mem_newSpace_of_isNormalizedNewform P (by omega) hf₁)
    (mem_newSpace_of_isNormalizedNewform P (by omega) hf₂)
    (isGoodHeckeEigenform_of_isNormalizedNewform P hf₁)
    (isGoodHeckeEigenform_of_isNormalizedNewform P hf₂) S
    fun v hv _ ↦ ⟨(qExp P k f₁).coeff (primeIdeal0 v), hf₁.2.2.1 v, by rw [hagree v hv, hf₂.2.2.1 v]⟩
  have hc1 : (1 : ℂ) = c := by
    have hq := congrArg (fun q : QExpansion F ℂ ↦ q.coeff 1)
      ((congrArg (qExp P k) hc).trans ((qExpLinear P k).map_smul c
        ⟨f₂, ModularForms_le_holomorphic k _ (CuspFormsChar_le_ModularFormsChar k 𝔫₁ χ₁ hf₂.1).1⟩))
    change (qExp P k f₁).coeff 1 = c * (qExp P k f₂).coeff 1 at hq
    rwa [hf₁.2.1, hf₂.2.1, mul_one] at hq
  rw [hc, ← hc1, one_smul]

/-- **Strong Multiplicity One** matching `HilbertNewformProp.strongMultiplicityOne` in frozen
Wave 0 seam `S-#5` (`Interface/HilbertNewforms.lean`). -/
theorem strongMultiplicityOne (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (f₁ f₂ : AdelicFn F)
    (hf₁ : IsNormalizedNewform P k 𝔫₁ χ₁ f₁) (hf₂ : IsNormalizedNewform P k 𝔫₂ χ₂ f₂)
    (hχ : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫₁.1 → ¬ v.asIdeal ∣ 𝔫₂.1 →
      charOnIdeal χ₁ v.asIdeal = charOnIdeal χ₂ v.asIdeal)
    (hagree : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v ∉ S, (qExp P k f₁).coeff (primeIdeal0 v) = (qExp P k f₂).coeff (primeIdeal0 v)) :
    𝔫₁ = 𝔫₂ ∧ f₁ = f₂ := by
  obtain ⟨S, hS⟩ := hagree
  exact strongMultiplicityOne_of_char_eq P hk hf₁ hf₂
    (char_comp_eq_of_forall_prime_charOnIdeal_eq hχ) S hS

end Lib.HilbertModularForms
