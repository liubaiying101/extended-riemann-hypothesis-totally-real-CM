module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
import Lib.HilbertGalois.Carayol.CarayolExpandingNorm
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Mathlib.RingTheory.PiTensorProduct

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}

lemma carayol_goodPlace_arith {τ₀ : InfinitePlace F} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} (_hr3 : 3 ≤ r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    (h𝒪_max : ∀ u : New.FinPlace F, u ∉ S_bad → D.IsSplitAtFinPlace u →
      ∃ φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x)
    {H : Type} [AddCommGroup H] [Finite H] {Lev : Type} [AddCommGroup Lev]
    [Module (𝓞 (cmCompositum F d)) Lev]
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} (_hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    (_hη_over : ηn ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (hmax : (M.hom (α (closedPoint v.valuationSubring))).asIdeal.IsMaximal)
    (hcard : Nat.card H = N_T) (hlev_kill : ∃ i_lev : ℕ, ∀ l : Lev, (r ^ i_lev * N_T) • l = 0) :
    let R := carayolGoodLocRing D d S_bad r N_T hw
    let k₀ := ResidueField v.valuationSubring
    let ρ₀ : 𝓞 (cmCompositum F d) →+* k₀ :=
      (Spec.preimage ((New.specMap (residue v.valuationSubring) ≫ α) ≫
        M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R))).hom
    ∃ (wE : New.FinPlace (cmCompositum F d)) (p : ℕ) (_ : Fact p.Prime)
      (_U : CarayolLocalMatrixUnits 𝒪 (wE.below F)) (b : ℤ)
      (c e_w levInt : 𝓞 (cmCompositum F d)),
      CarayolGoodPlace D d S_bad r N_T wE ∧
      CharP k₀ p ∧
      RingHom.ker ρ₀ = wE.asIdeal ∧
      ρ₀ (carayolHalfInt F d - b) = 0 ∧
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) ∧
      c ∈ wE.asIdeal ∧ c ≠ 0 ∧ e_w - 1 ∈ wE.asIdeal ∧
      (∀ a ∈ wE.asIdeal, c ∣ e_w * a) ∧
      (∀ l : Lev, levInt • l = 0) ∧
      Ideal.span {levInt} ⊔ wE.asIdeal *
        Ideal.span {(p : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} = ⊤ ∧
      IsUnit (Nat.card H : k₀) ∧
      IsUnit (algebraMap (𝓞 (cmCompositum F d)) R
        (star (carayolHalfInt F d) - carayolHalfInt F d)) := by
  intro R k₀ ρ₀
  let ψ : R →+* v.valuationSubring := (Spec.preimage (α ≫ M.hom)).hom
  have hm_eq : Ideal.comap ψ (maximalIdeal v.valuationSubring) =
      (M.hom (α (closedPoint v.valuationSubring))).asIdeal := by
    have hspec : Spec.map (Spec.preimage (α ≫ M.hom)) (closedPoint v.valuationSubring) =
        M.hom (α (closedPoint v.valuationSubring)) := by
      rw [Spec.map_preimage]; rfl
    rw [← hspec]; rfl
  have hm_max : (Ideal.comap ψ (maximalIdeal v.valuationSubring)).IsMaximal := hm_eq ▸ hmax
  obtain ⟨wE, hwE_good, hwE_comap⟩ := (carayolGoodLocRing_properties hw).2.2.2.1 _ hm_max
  have hwE_good' := hwE_good
  have hρ₀_eq : ρ₀ = (residue v.valuationSubring).comp
      (ψ.comp (algebraMap (𝓞 (cmCompositum F d)) R)) := by
    ext x
    dsimp only [ρ₀, ψ, New.specMap]
    have h_eq : ((Spec.map (CommRingCat.ofHom (residue v.valuationSubring)) ≫ α) ≫ M.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R))) =
        Spec.map (CommRingCat.ofHom (residue v.valuationSubring)) ≫ ((α ≫ M.hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R))) := by
      simp only [Category.assoc]
    rw [h_eq, Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
    rfl
  have hker_ρ₀ : RingHom.ker ρ₀ = wE.asIdeal := by
    rw [hρ₀_eq, ← RingHom.comap_ker, IsLocalRing.ker_residue, ← Ideal.comap_comap]
    exact hwE_comap
  rcases hwE_good with ⟨p, hp, hp_w, hchi, hp_r, hp_NT, hsib, hu_not_bad, hD_split⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_k₀ : ((p : ℕ) : k₀) = 0 := by
    rw [← map_natCast ρ₀, ← RingHom.mem_ker, hker_ρ₀]
    exact hp_w
  have hchar_k₀ : CharP k₀ p := ⟨fun n ↦ by
    constructor
    · intro hn
      by_contra hndvd
      obtain ⟨u₁, u₂, hu⟩ := (Nat.isCoprime_iff_coprime.mpr
        (hp.coprime_iff_not_dvd.mpr hndvd).symm).map (Int.castRingHom k₀)
      rw [show (Int.castRingHom k₀) (n : ℤ) = ((n : ℕ) : k₀) from rfl,
        show (Int.castRingHom k₀) (p : ℤ) = ((p : ℕ) : k₀) from rfl,
        hn, hp_k₀, mul_zero, mul_zero, add_zero] at hu
      exact zero_ne_one hu
    · rintro ⟨m, rfl⟩
      simp [hp_k₀]⟩
  obtain ⟨φ_D, hφ_D⟩ := h𝒪_max (wE.below F) hu_not_bad hD_split
  obtain ⟨U⟩ := exists_carayol_localMatrixUnits 𝒪 (wE.below F) φ_D hφ_D
  have hu_p : (p : 𝓞 F) ∈ (wE.below F).asIdeal := by
    simpa using (New.FinPlace.mem_comap (algebraMap F (cmCompositum F d))
      (w := wE) (x := (p : 𝓞 F))).mpr (by simpa using hp_w)
  obtain ⟨b, w', -, -, -, hb_wE, -, hcop⟩ :=
    exists_carayol_split_beta_and_second_prime hchi hu_p hsib rfl
  have hb_ρ₀ : ρ₀ (carayolHalfInt F d - b) = 0 := by
    rw [← RingHom.mem_ker, hker_ρ₀]; exact hb_wE
  obtain ⟨c, hc_span⟩ : ∃ c : 𝓞 (cmCompositum F d),
      wE.asIdeal • wE.asIdeal ⊔ Ideal.span {c} = wE.asIdeal :=
    IsDedekindDomain.exists_sup_span_eq wE.asIdeal.smul_le_right (by simpa using wE.ne_bot)
  have hc_mem : c ∈ wE.asIdeal := hc_span.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self c))
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have h_idem : wE.asIdeal * wE.asIdeal = wE.asIdeal * 1 := by
      simpa [smul_eq_mul, Ideal.span_singleton_zero, mul_one] using hc_span
    have h_top : wE.asIdeal = ⊤ := by
      rw [← Ideal.one_eq_top]
      exact mul_left_cancel₀ (by simpa using wE.ne_bot) h_idem
    exact wE.isMaximal.ne_top h_top
  have h_sub_le : wE.asIdeal ≤ Ideal.span {c} ⊔ wE.asIdeal • wE.asIdeal := by
    conv_lhs => rw [← hc_span, sup_comm]
  obtain ⟨e_w, hew_sub, hew_mul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := wE.asIdeal)
      (N := Ideal.span {c}) (N' := wE.asIdeal) (P := wE.asIdeal)
      (IsNoetherian.noetherian wE.asIdeal) le_rfl h_sub_le
  have hew_dvd : ∀ a ∈ wE.asIdeal, c ∣ e_w * a := fun a ha ↦
    Ideal.mem_span_singleton.mp (hew_mul (Submodule.smul_mem_pointwise_smul a e_w wE.asIdeal ha))
  obtain ⟨i_lev, hi_lev⟩ := hlev_kill
  let levInt : 𝓞 (cmCompositum F d) := ((r ^ i_lev * N_T : ℕ) : 𝓞 (cmCompositum F d))
  have hlev_kill' : ∀ l : Lev, levInt • l = 0 := fun l ↦ by
    change ((r ^ i_lev * N_T : ℕ) : 𝓞 (cmCompositum F d)) • l = 0
    rw [Nat.cast_smul_eq_nsmul]
    exact hi_lev l
  have hp_ndvd_lev : ¬ p ∣ r ^ i_lev * N_T := fun h ↦
    (hp.dvd_mul.mp h).elim (fun h1 ↦ hp_r (hp.dvd_of_dvd_pow h1)) hp_NT
  have hcop_lev : IsCoprime levInt (p : 𝓞 (cmCompositum F d)) := by
    simpa [levInt] using (Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr hp_ndvd_lev).symm).map
      (Int.castRingHom (𝓞 (cmCompositum F d)))
  have hlev_cop_wE : Ideal.span {levInt} ⊔ wE.asIdeal = ⊤ := by
    obtain ⟨u₁, u₂, hu⟩ := hcop_lev
    rw [Ideal.eq_top_iff_one, ← hu]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hp_w))
  have hlev_cop_p : Ideal.span {levInt} ⊔
      Ideal.span {(p : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} = ⊤ := by
    obtain ⟨u₁, u₂, hu⟩ := hcop_lev
    rw [Ideal.eq_top_iff_one, ← hu]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
  have hlev_cop : Ideal.span {levInt} ⊔ wE.asIdeal *
      Ideal.span {(p : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left hlev_cop_wE, hlev_cop_p]
  have hcard_unit : IsUnit (Nat.card H : k₀) := by
    rw [hcard, CharP.isUnit_natCast_iff hp]
    exact hp_NT
  have hstar_notMem : ∀ w : New.FinPlace (cmCompositum F d),
      CarayolGoodPlace D d S_bad r N_T w →
      star (carayolHalfInt F d) - carayolHalfInt F d ∉ w.asIdeal := by
    rintro w ⟨pw, hpw, hpw_mem, hchi_w, -⟩ hmem
    have hsq : (star (carayolHalfInt F d) - carayolHalfInt F d) ^ 2 =
        -(d : 𝓞 (cmCompositum F d)) := by
      apply Subtype.ext
      have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
      have hst : ((star (carayolHalfInt F d) : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          1 - (carayolHalfInt F d : cmCompositum F d) := by
        rw [carayolHalfInt_star]
        rfl
      change (((star (carayolHalfInt F d) : 𝓞 (cmCompositum F d)) : cmCompositum F d) -
          (carayolHalfInt F d : cmCompositum F d)) ^ 2 = -(d : cmCompositum F d)
      rw [hst]
      have hsq_d := sqrtNegDGen_sq F d
      linear_combination ((2 * (carayolHalfInt F d : cmCompositum F d) - 1) + sqrtNegDGen F d) * h2 + hsq_d
    have hd_mem : (d : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
      rw [← Ideal.neg_mem_iff, ← hsq, pow_two]
      exact w.asIdeal.mul_mem_left _ hmem
    have hd_prime : d.Prime := Fact.out
    have hpd : pw = d := by
      by_contra hne
      obtain ⟨u₁, u₂, hu⟩ := (Nat.isCoprime_iff_coprime.mpr
        ((hpw.coprime_iff_not_dvd.mpr fun h ↦ hne ((hd_prime.eq_one_or_self_of_dvd _ h).resolve_left
          hpw.ne_one)))).map (Int.castRingHom (𝓞 (cmCompositum F d)))
      have h1 : (1 : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
        rw [← hu]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hpw_mem) (w.asIdeal.mul_mem_left _ hd_mem)
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    rw [hpd] at hchi_w
    rcases New.chiK_cases d d with ⟨_, h0⟩ | ⟨hne, _⟩
    · simp [hchi_w] at h0
    · exact hne rfl
  have hstar_sub : star (carayolHalfInt F d) - carayolHalfInt F d ∈
      carayolGoodSubmonoid D d S_bad r N_T := by
    simp only [carayolGoodSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
    exact hstar_notMem
  have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r N_T) R :=
    Localization.subalgebra.isLocalization_subalgebra (cmCompositum F d)
      (carayolGoodSubmonoid D d S_bad r N_T) (carayolGoodSubmonoid_le_nzd hw)
  have hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) R
      (star (carayolHalfInt F d) - carayolHalfInt F d)) :=
    IsLocalization.map_units R ⟨_, hstar_sub⟩
  exact ⟨wE, p, ⟨hp⟩, U, b, c, e_w, levInt, hwE_good', hchar_k₀, hker_ρ₀, hb_ρ₀, hcop,
    hc_mem, hc_ne, hew_sub, hew_dvd, hlev_kill', hlev_cop, hcard_unit, hstar_unit⟩

noncomputable def carayolFcm {τ₀ : InfinitePlace F} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane) :
    𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F) :=
  { toFun := fun c ↦
      { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z c
        map_add' := fun u v ↦ by ext τ' i j; simp [carayolCMActionFun_apply_eq, mul_add]
        map_smul' := fun r u ↦ by
          ext τ' i j
          simp only [carayolCMActionFun_apply_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          open scoped Classical in split_ifs <;> ring }
    map_one' := by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      have h1 : carayolCMActionFun τ₀ (fun _ ↦ -1) d z 1 u τ' i j = u τ' i j := by
        rw [carayolCMActionFun_apply_eq]
        open scoped Classical in split_ifs <;> simp
      exact h1
    map_mul' := fun a b ↦ by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z (a * b) u τ' i j =
        carayolCMActionFun τ₀ (fun _ ↦ -1) d z a (carayolCMActionFun τ₀ (fun _ ↦ -1) d z b u) τ' i j
      simp only [carayolCMActionFun_apply_eq]
      open scoped Classical in split_ifs <;> simp [mul_assoc]
    map_zero' := by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z 0 u τ' i j = 0
      rw [carayolCMActionFun_apply_eq]
      open scoped Classical in split_ifs <;> simp
    map_add' := fun a b ↦ by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z (a + b) u τ' i j =
        carayolCMActionFun τ₀ (fun _ ↦ -1) d z a u τ' i j +
          carayolCMActionFun τ₀ (fun _ ↦ -1) d z b u τ' i j
      simp only [carayolCMActionFun_apply_eq]
      open scoped Classical in split_ifs <;> simp [add_mul] }

noncomputable def carayolFcmE (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    cmCompositum F d →+* (carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F) :=
  let cmScale (τ' : InfinitePlace F) (j : Fin 2) : cmCompositum F d →+* ℂ :=
    { toFun := fun c ↦ open scoped Classical in
        if τ' = τ₀ then (if j = 0 then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
        else star (cmEmbAt F d τ' c)
      map_one' := by open scoped Classical in split_ifs <;> simp
      map_mul' := fun a b ↦ by open scoped Classical in split_ifs <;> simp
      map_zero' := by open scoped Classical in split_ifs <;> simp
      map_add' := fun a b ↦ by open scoped Classical in split_ifs <;> simp }
  { toFun := fun c ↦
      { toFun := fun u τ' i j ↦ cmScale τ' j c * u τ' i j
        map_add' := fun u v ↦ by ext τ' i j; simp [mul_add]
        map_smul' := fun r u ↦ by ext τ' i j; simp; ring }
    map_one' := by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change cmScale τ' j 1 * u τ' i j = u τ' i j
      simp [map_one]
    map_mul' := fun a b ↦ by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change cmScale τ' j (a * b) * u τ' i j = cmScale τ' j a * (cmScale τ' j b * u τ' i j)
      rw [map_mul, mul_assoc]
    map_zero' := by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change cmScale τ' j 0 * u τ' i j = 0
      simp [map_zero]
    map_add' := fun a b ↦ by
      refine LinearMap.ext fun u ↦ ?_; ext τ' i j
      change cmScale τ' j (a + b) * u τ' i j =
        cmScale τ' j a * u τ' i j + cmScale τ' j b * u τ' i j
      rw [map_add, add_mul] }

noncomputable def carayolLOSub (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane)
    (L : Submodule ℤ (carayolTangentSpace F))
    (hL_cm : ∀ c : 𝓞 (cmCompositum F d), ∀ u ∈ L,
      carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u ∈ L) :
    letI : Module (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
      Module.compHom (carayolTangentSpace F) (carayolFcm (τ₀ := τ₀) (d := d) z)
    Submodule (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
  letI : Module (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
    Module.compHom (carayolTangentSpace F) (carayolFcm (τ₀ := τ₀) (d := d) z)
  { carrier := L
    zero_mem' := L.zero_mem
    add_mem' := fun ha hb ↦ L.add_mem ha hb
    smul_mem' := fun c u hu ↦ hL_cm c u hu }

noncomputable def carayolLwSub (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane)
    (L : Submodule ℤ (carayolTangentSpace F))
    (hL_cm : ∀ c : 𝓞 (cmCompositum F d), ∀ u ∈ L,
      carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u ∈ L)
    (wE : New.FinPlace (cmCompositum F d)) :
    letI : Module (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
      Module.compHom (carayolTangentSpace F) (carayolFcm (τ₀ := τ₀) (d := d) z)
    Submodule (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
  letI : Module (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
    Module.compHom (carayolTangentSpace F) (carayolFcm (τ₀ := τ₀) (d := d) z)
  { carrier := { u | ∀ a ∈ wE.asIdeal, a • u ∈ L }
    zero_mem' := fun a _ ↦ by rw [smul_zero]; exact L.zero_mem
    add_mem' := fun hu hv a ha ↦ by rw [smul_add]; exact L.add_mem (hu a ha) (hv a ha)
    smul_mem' := fun c u hu a ha ↦ by
      rw [smul_comm]
      exact hL_cm c (a • u) (hu a ha) }


end Lib.HilbertGalois.Carayol
