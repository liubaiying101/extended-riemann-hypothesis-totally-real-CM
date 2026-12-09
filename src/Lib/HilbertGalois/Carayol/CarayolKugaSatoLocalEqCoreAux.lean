module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpec
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCore0
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCore0Aux
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Carayol LocalEq Core Aux: Shared Congruence Engine for `CarayolSimilSplitCoverGeom`

Factors the arithmetic extraction (`carayolLevelSubmonoid_goodPlace_of_closurePlace`,
`carayolGoodPlace_star_sub_unit`) and the unified valuative-arc congruence relation proof
(`carayolSplitCoverGeom_cong_common`) used by both `h_cong_away` and `h_cong_at_ell` in
`CarayolKugaSatoLocalEqCore.lean`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Submodule
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CoreCongruenceAux

lemma carayolLevelSubmonoid_goodPlace_of_closurePlace {D : QuatAlg F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} {α_lev : 𝓞 (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    {w : New.FinPlace (cmCompositum F d)} {A : New.ClosurePlace} (hA : New.IsPlaceOver A w)
    (hR_A : ∀ x : carayolLevelLocRing D d S_bad r N_T α_lev hw_lev,
      algebraMap (carayolLevelLocRing D d S_bad r N_T α_lev hw_lev) New.Ω x ∈ A) :
    CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal := by
  let E := cmCompositum F d
  let M' := carayolLevelSubmonoid D d S_bad r N_T α_lev
  let R' := carayolLevelLocRing D d S_bad r N_T α_lev hw_lev
  have _ : IsLocalization M' R' := Localization.subalgebra.isLocalization_subalgebra _ _ _
  have hdisj : Disjoint M'.carrier w.asIdeal := by
    rw [Set.disjoint_left]
    intro x hxM hxw
    have hunit : IsUnit (algebraMap (𝓞 E) R' x) := IsLocalization.map_units R' ⟨x, hxM⟩
    obtain ⟨u, hu⟩ := hunit
    have hx_val_lt : A.valuation (algebraMap E New.Ω x) < 1 := (hA x).mpr hxw
    have hu_le : A.valuation (algebraMap R' New.Ω u.inv) ≤ 1 := A.valuation_le_one ⟨_, hR_A u.inv⟩
    have hmul : algebraMap E New.Ω x * algebraMap R' New.Ω u.inv = 1 := by
      have h1 : algebraMap (𝓞 E) R' x * u.inv = 1 := by rw [← hu]; exact u.mul_inv
      have h2 := congrArg (algebraMap R' New.Ω) h1
      rw [map_mul, map_one, ← IsScalarTower.algebraMap_apply (𝓞 E) R' New.Ω,
        IsScalarTower.algebraMap_apply (𝓞 E) E New.Ω] at h2
      exact h2
    have hlt : A.valuation (algebraMap E New.Ω x * algebraMap R' New.Ω u.inv) < 1 := by
      rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hx_val_lt hu_le
    rw [hmul, Valuation.map_one] at hlt
    exact lt_irrefl 1 hlt
  by_contra hnot
  obtain ⟨n, hn, y, hy⟩ := New.exists_ideal_pow_eq_span_singleton w.asIdeal
  have hy_w : y ∈ w.asIdeal := Ideal.pow_le_self hn (hy ▸ Ideal.subset_span (Set.mem_singleton y))
  have hy_M' : y ∈ M' := by
    simp only [M', carayolLevelSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
    intro u hu hy_u
    have h_le : w.asIdeal ^ n ≤ u.asIdeal := by rw [hy, Ideal.span_le, Set.singleton_subset_iff]; exact hy_u
    have h_eq : w = u := w.ext (w.isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le h_le))
    exact hnot (h_eq ▸ hu)
  exact Set.disjoint_left.mp hdisj hy_M' hy_w

lemma carayolGoodPlace_star_sub_unit {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    IsUnit ((algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))
      (star (carayolHalfInt F d) - carayolHalfInt F d)) := by
  let E := cmCompositum F d
  let R := carayolGoodLocRing D d S_bad r N_T hw
  have hstar_notMem : ∀ w : New.FinPlace E, CarayolGoodPlace D d S_bad r N_T w →
      star (carayolHalfInt F d) - carayolHalfInt F d ∉ w.asIdeal := by
    rintro w ⟨pw, hpw, hpw_mem, hchi_w, -⟩ hmem
    have hsq : (star (carayolHalfInt F d) - carayolHalfInt F d) ^ 2 = -(d : 𝓞 E) := by
      apply Subtype.ext
      have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
      have hst : ((star (carayolHalfInt F d) : 𝓞 E) : E) = 1 - (carayolHalfInt F d : E) := by
        rw [carayolHalfInt_star]; rfl
      change (((star (carayolHalfInt F d) : 𝓞 E) : E) - (carayolHalfInt F d : E)) ^ 2 = -(d : E)
      rw [hst]
      linear_combination ((2 * (carayolHalfInt F d : E) - 1) + sqrtNegDGen F d) * h2 + sqrtNegDGen_sq F d
    have hd_mem : (d : 𝓞 E) ∈ w.asIdeal := by
      rw [← Ideal.neg_mem_iff, ← hsq, pow_two]; exact w.asIdeal.mul_mem_left _ hmem
    have hd_prime : d.Prime := Fact.out
    have hpd : pw = d := by
      by_contra hne
      obtain ⟨u₁, u₂, hu⟩ := (Nat.isCoprime_iff_coprime.mpr
        (hpw.coprime_iff_not_dvd.mpr fun h ↦ hne ((hd_prime.eq_one_or_self_of_dvd _ h).resolve_left
          hpw.ne_one))).map (Int.castRingHom (𝓞 E))
      have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
        rw [← hu]; exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hpw_mem) (w.asIdeal.mul_mem_left _ hd_mem)
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    rw [hpd] at hchi_w
    rcases New.chiK_cases d d with ⟨_, h0⟩ | ⟨hne, _⟩
    · simp [hchi_w] at h0
    · exact hne rfl
  have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r N_T) R :=
    Localization.subalgebra.isLocalization_subalgebra E (carayolGoodSubmonoid D d S_bad r N_T)
      (carayolGoodSubmonoid_le_nzd hw)
  exact IsLocalization.map_units R ⟨_,
    show _ ∈ carayolGoodSubmonoid D d S_bad r N_T from by
      simp only [carayolGoodSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
      exact hstar_notMem⟩

lemma carayol_nat_eq_of_primes_mem_finPlace {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h1 : (p₁ : 𝓞 E) ∈ w.asIdeal) (h2 : (p₂ : 𝓞 E) ∈ w.asIdeal) : p₁ = p₂ := by
  by_contra hne
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr (hp₁.coprime_iff_not_dvd.mpr fun hd ↦
    hne ((hp₂.eq_one_or_self_of_dvd p₁ hd).resolve_left hp₁.ne_one))).map (Int.castRingHom (𝓞 E))
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huv ▸ w.asIdeal.add_mem
    (w.asIdeal.mul_mem_left _ (by simpa using h1)) (w.asIdeal.mul_mem_left _ (by simpa using h2))))

theorem carayolSplitCoverGeom_cong_common {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom)
    (ν : ℕ) {p₀ f₀ : ℕ} (hp₀ : p₀.Prime) (hf₀ : 1 ≤ f₀) {b₀ : ℤ}
    (hdvd₀ : (p₀ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop₀ : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p₀ : (p₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w₀ : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hw_q_pf₀ : w.q = p₀ ^ f₀) (hstar : star w ≠ w)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
        M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d (star w)
          ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    [Fintype (CarayolDim1Subspace w)]
    (G : CarayolSimilSplitCoverGeom F
      (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
      (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) w)
    {ι : Type} [Finite ι] (pts : ι → CarayolSimilModuliPoint F D d ν)
    (pt : ι → (New.specOver (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
      ℂ ⟶ G.W))
    (h_dense : New.IsDenseFamily (fun i ↦ (pt i).left))
    (hπ : ∀ i, pt i ≫ G.π₁ = L.datumPt hR_alg ν (pts i))
    (huT : ∀ i (L' : CarayolDim1Subspace (w.below F)),
      pt i ≫ G.uT (carayolSplitDim1Equiv w G.hwE_q L') =
        L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v L'.1)))
    (huS : ∀ i, pt i ≫ G.uS () =
      L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v ⊤)))
    {p f : ℕ} [Fact p.Prime] (A : New.ClosurePlace) (hA : New.IsPlaceOver A w)
    (hR_A : ∀ r : CommRingCat.of (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev),
      algebraMap (CommRingCat.of _) New.Ω r ∈ A)
    (hval_p : A.valuation p < 1) (hwq : w.q = p ^ f)
    (𝔭 : Set (CommRingCat.of (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)))
    (h𝔭 : ∀ a_int : 𝓞 (cmCompositum F d), a_int ∈ w.asIdeal →
      algebraMap (𝓞 (cmCompositum F d)) _ a_int ∈ 𝔭) :
    New.Variety.CongruenceRelation (carayolLegMult (p ^ f)) 𝔭 p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap G.π₁ G.uT G.uS) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let E := cmCompositum F d
  let 𝓡 := carayolLevelLocRing D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
  have _ : Countable 𝓡 := Subtype.countable
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  have _ : IsLocallyNoetherian G.W.left := LocallyOfFiniteType.isLocallyNoetherian G.W.hom
  obtain ⟨hw_good, hlie⟩ := carayolLevelSubmonoid_goodPlace_of_closurePlace hA hR_A
  obtain ⟨p', hp', hp'_w, _, h_pr', h_pN', -, -⟩ := hw_good
  have hp_w : (p : 𝓞 E) ∈ w.asIdeal := (hA p).mp (by simpa using hval_p)
  have hp_eq : p = p₀ := carayol_nat_eq_of_primes_mem_finPlace Fact.out hp₀ hp_w hw_p₀
  have hp_eq' : p = p' := carayol_nat_eq_of_primes_mem_finPlace Fact.out hp' hp_w hp'_w
  have hf_eq : f = f₀ := by
    have hpow : p₀ ^ f = p₀ ^ f₀ := by rw [← hw_q_pf₀, hwq, hp_eq]
    exact Nat.pow_right_injective hp₀.two_le hpow
  subst hp_eq hf_eq
  have h_pr : ¬ p ∣ pkg.r := hp_eq' ▸ h_pr'
  have h_pN : ¬ p ∣ Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) :=
    hp_eq' ▸ h_pN'
  have hstar_unit := carayolGoodPlace_star_sub_unit pkg.hw
  rw [← hw_q_pf₀]
  refine carayol_kugaSato_congruenceRelation w (R := CommRingCat.of 𝓡) G.π₁ G.uT G.uS
    fun z _ hz_van ↦ ?_
  obtain ⟨i, v_arc, α, h_start, h_closed⟩ := New.exists_valuative_arc_of_isDenseFamily _ h_dense z
  let V := v_arc.valuationSubring; let K := ResidueField V; let π := IsLocalRing.residue V
  let f₀_pt : Spec (CommRingCat.of K) ⟶ G.W.left := New.specMap π ≫ α
  have h_pt : f₀_pt (closedPoint _) = z := (congrArg α (PrimeSpectrum.comap_residue _ _)).trans h_closed
  subst h_pt
  let ρ' := (Scheme.descResidueField (Scheme.stalkClosedPointTo f₀_pt)).hom
  have h_centre_ρ : New.specMap π ≫ α =
      New.specMap ρ' ≫ G.W.left.fromSpecResidueField (f₀_pt (closedPoint _)) :=
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ f₀_pt).symm
  have _ : CharP K p := charP_of_injective_ringHom ρ'.injective p
  let ρ₀_k : 𝓞 E →+* K :=
    (Spec.preimage (New.specMap ρ' ≫ G.W.left.fromSpecResidueField _ ≫ G.W.hom ≫
      New.specMap (algebraMap (𝓞 E) 𝓡))).hom
  have hker_ρk : RingHom.ker ρ₀_k = w.asIdeal := by
    refine (w.isMaximal.eq_of_le (RingHom.ker_ne_top ρ₀_k) fun a ha ↦ ?_).symm
    rw [RingHom.mem_ker]; dsimp only [ρ₀_k]
    rw [← Category.assoc (G.W.left.fromSpecResidueField _), Spec.preimage_comp, Spec.preimage_comp]
    have h0 := hz_van (algebraMap (𝓞 E) 𝓡 a) (h𝔭 a ha)
    have h1 : (Spec.preimage (G.W.left.fromSpecResidueField (f₀_pt (closedPoint _)) ≫ G.W.hom)).hom
        (algebraMap (𝓞 E) 𝓡 a) = 0 := h0
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, New.specMap, Spec.preimage_map,
      CommRingCat.hom_ofHom] at h1 ⊢
    rw [h1, map_zero]
  let eIdx := Equiv.ofBijective _ (carayolLegToSubspace_bijective w)
  let iso := carayolKugaSatoIso L.G_Y L.toThetaFamily rfl ν
  let tA : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
      (Spec (CommRingCat.of V) ⟶ (L.toThetaFamily.fibrePower (Fin ν)).left) :=
    fun B ↦ α ≫ (carayolLegMap G.π₁ G.uT G.uS (eIdx.symm B)).left ≫ iso.inv.left
  let yA : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)) :=
    fun B ↦ tA B ≫ (L.toThetaFamily.fibrePower (Fin ν)).hom
  let QA_V : ∀ B, Fin ν → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ (yA B).groupScheme) :=
    fun B j ↦ ((yA B).isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm
      (Over.homMk (tA B ≫ L.toThetaFamily.fibreProj j)
        (by rw [Category.assoc, (Limits.Pi.π (fun _ : Fin ν ↦ L.toThetaFamily.total) j).w]; rfl))
  have hx₀_base : Spec.preimage ((New.specMap π ≫ yA ⊥) ≫ L.G_Y.base.hom ≫
      New.specMap (algebraMap (𝓞 E) 𝓡)) = CommRingCat.ofHom ρ₀_k := by
    apply CommRingCat.hom_ext; ext r
    have hbot : eIdx.symm ⊥ = .inl () := eIdx.symm_apply_eq.mpr rfl
    have hw_eq : yA ⊥ ≫ L.G_Y.base.hom = α ≫ G.W.hom := by
      dsimp only [yA, tA]; rw [hbot]
      have hiso : iso.inv.left ≫ (L.toThetaFamily.fibrePower (Fin ν)).hom ≫ L.G_Y.base.hom =
          (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := iso.inv.w
      rw [Category.assoc, Category.assoc, Category.assoc (carayolLegMap _ _ _ (.inl ())).left, hiso]
      change α ≫ G.π₁.left ≫ (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom = _
      rw [G.π₁.w]
    have h_all : (New.specMap π ≫ yA ⊥) ≫ L.G_Y.base.hom =
        New.specMap ρ' ≫ G.W.left.fromSpecResidueField _ ≫ G.W.hom := by
      rw [Category.assoc, hw_eq, ← Category.assoc, h_centre_ρ, Category.assoc]
    rw [← Category.assoc (New.specMap π ≫ yA ⊥), h_all]
    simp only [Category.assoc]
    rfl
  let e₀ := Classical.choice hindef.1; let h_el : Submodule (New.ResField w) (Fin 2 → New.ResField w) → carayolSimilAdelic D d :=
    fun B ↦ carayolHeckeIsogElem (f := f) hp₀ hdvd₀ hcop₀ w hstar φ_v
      ((carayolSplitSubmoduleEquiv w G.hwE_q).symm B)
  have hleg_eq (B : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      pt i ≫ carayolLegMap G.π₁ G.uT G.uS (eIdx.symm B) =
        L.datumPt hR_alg ν ((pts i).act (h_el B)) := by
    have hB : carayolLegToSubspace w (eIdx.symm B) = B := eIdx.apply_symm_apply B
    rcases hidx : eIdx.symm B with u_unit | L_E | u_unit
    · cases u_unit
      rw [hidx] at hB
      have hB0 : B = ⊥ := hB.symm
      rw [hB0]
      have h1 : h_el ⊥ = 1 := by
        dsimp [h_el]; rw [carayolSplitSubmoduleEquiv_symm_bot]; simp [carayolHeckeIsogElem]
      simpa [h1, CarayolSimilModuliPoint.act, carayolLegMap] using hπ i
    · rw [hidx] at hB
      have hB0 : B = L_E.1 := hB.symm
      rw [hB0]
      let L' := (carayolSplitDim1Equiv w G.hwE_q).symm L_E
      have hL' : carayolSplitDim1Equiv w G.hwE_q L' = L_E :=
        (carayolSplitDim1Equiv w G.hwE_q).apply_symm_apply L_E
      simpa [carayolLegMap, hL', h_el,
        show L'.1 = (carayolSplitSubmoduleEquiv w G.hwE_q).symm L_E.1 from rfl] using huT i L'
    · cases u_unit
      rw [hidx] at hB
      have hB0 : B = ⊤ := hB.symm
      rw [hB0]
      have htop : (carayolSplitSubmoduleEquiv w G.hwE_q).symm ⊤ = ⊤ :=
        OrderIso.map_top (carayolSplitSubmoduleEquiv w G.hwE_q).symm
      simpa [carayolLegMap, h_el, htop] using huS i
  have htA_gen (B : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      New.ValuativeArc.genericPt (O := V) ≫ tA B =
        (Limits.Pi.lift fun j ↦ L.e_Y ((pts i).g * h_el B,
          carayolCanonZ hindef d (e₀ := e₀) ((pts i).g * h_el B) (pts i).z)
          (carayolCanonTorusIso hindef hindef.1 d ((pts i).g * h_el B) (pts i).z
            ((pts i).marked j))).left := by
    dsimp only [tA]
    rw [← Category.assoc, New.ValuativeArc.genericPt_eq]
    erw [h_start]
    rw [← Category.assoc,
      show (pt i).left ≫ (carayolLegMap G.π₁ G.uT G.uS (eIdx.symm B)).left =
        (pt i ≫ carayolLegMap G.π₁ G.uT G.uS (eIdx.symm B)).left from rfl,
      hleg_eq B]
    change (_ ≫ iso.hom.left) ≫ iso.inv.left = _
    rw [Category.assoc, show iso.hom.left ≫ iso.inv.left = 𝟙 _ from
      congrArg CommaMorphism.left iso.hom_inv_id, Category.comp_id]
    rfl
  have hyA_gen (B : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      New.ValuativeArc.genericPt (O := V) ≫ yA B =
        L.G_Y.complexPts (L.hκ_Y.symm.mp ((pts i).g * h_el B,
          carayolCanonZ hindef d (e₀ := e₀) ((pts i).g * h_el B) (pts i).z)) := by
    dsimp only [yA]; rw [← Category.assoc, htA_gen B]
    exact (Limits.Pi.lift fun j ↦ L.e_Y ((pts i).g * h_el B,
      carayolCanonZ hindef d (e₀ := e₀) ((pts i).g * h_el B) (pts i).z)
      (carayolCanonTorusIso hindef hindef.1 d ((pts i).g * h_el B) (pts i).z
        ((pts i).marked j))).w
  have hqa_pt (B₀ : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (j : Fin ν) :
      (QA_V B₀ j).left ≫ (yA B₀).toFamily.left = tA B₀ ≫ L.toThetaFamily.fibreProj j := by
    let m_j : (Over.map (yA B₀)).obj (𝟙_ (Over (Spec (CommRingCat.of V)))) ⟶ L.toThetaFamily.total :=
      Over.homMk (tA B₀ ≫ L.toThetaFamily.fibreProj j)
        (by rw [Category.assoc, (Limits.Pi.π (fun _ : Fin ν ↦ L.toThetaFamily.total) j).w]; rfl)
    have h1 := ((yA B₀).isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply m_j
    have h1L := congrArg CommaMorphism.left h1
    change (((yA B₀).isGroupBaseChange.pointEquiv (T := 𝟙_ _)) (QA_V B₀ j)).left =
      tA B₀ ≫ L.toThetaFamily.fibreProj j at h1L
    rw [New.IsGroupBaseChange.pointEquiv_apply] at h1L
    change (QA_V B₀ j).left ≫ (yA B₀).toFamily.left = _ at h1L
    exact h1L
  have hQA_gen (B : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (j : Fin ν) :
      (carayolPullbackMapBC (X := L.toThetaFamily) (hyA_gen B)).pullSection (QA_V B j) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
            (L.G_Y.complexPts (L.hκ_Y.symm.mp _))).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y _ (carayolCanonTorusIso hindef hindef.1 d ((pts i).g * h_el B) (pts i).z
            ((pts i).marked j))) := by
    let x_gen : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of ℂ)) :=
      L.G_Y.complexPts (L.hκ_Y.symm.mp ((pts i).g * h_el B,
        carayolCanonZ hindef d (e₀ := e₀) ((pts i).g * h_el B) (pts i).z))
    let e_gen := (CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily) x_gen).pointEquiv (T := 𝟙_ _)
    refine e_gen.injective (Eq.trans ?_ (e_gen.apply_symm_apply _).symm)
    apply Over.OverMorphism.ext
    rw [New.IsGroupBaseChange.pointEquiv_apply]
    change ((carayolPullbackMapBC (X := L.toThetaFamily) (hyA_gen B)).pullSection (QA_V B j)).left ≫
      x_gen.toFamily.left = _
    have hcomp : ((yA B).pullbackMap (hyA_gen B)).left ≫ (yA B).toFamily.left =
        x_gen.toFamily.left :=
      (yA B).isGroupBaseChange.isPullback.lift_fst _ _ _
    rw [← hcomp, ← Category.assoc, (carayolPullbackMapBC (hyA_gen B)).pullSection_comp (QA_V B j),
      Category.assoc]
    rw [hqa_pt B j, ← Category.assoc, htA_gen B]
    exact congrArg Over.Hom.left (Limits.Pi.lift_comp_π _ j)
  obtain ⟨U, v_pt, hU_ne, hv_fac, hv_eq⟩ := carayolLevelCover_arc_factorsThrough_sup L ν
    (pts i).g (pts i).z w hp₀ hf₀ hdvd₀ hcop₀ hw_p₀ hβ_w₀ hstar G.hwE_q hw_q_pf₀ hw_not_neg
    φ_v hmax_v hφ_w hφ_st hlie h_pr h_pN hα_unit hstar_unit ρ₀_k hker_ρk yA hx₀_base QA_V
    hyA_gen (pts i).marked hQA_gen
  refine ⟨K, inferInstance, ρ', U, v_pt, hU_ne, hv_fac, fun idx ↦ ?_⟩
  let B := carayolLegToSubspace w idx
  have hB_idx : eIdx.symm B = idx := eIdx.symm_apply_apply idx
  have hexp : 2 - Module.finrank (New.ResField w) B = carayolLegExp idx := by
    have h_fin_eq : ∀ (A₁ A₂ : Submodule (New.ResField w) (Fin 2 → New.ResField w)),
        A₁ = A₂ → Module.finrank (New.ResField w) A₁ = Module.finrank (New.ResField w) A₂ := by
      rintro A₁ _ rfl; rfl
    have h_aux (idx₀ : CarayolLegIdx (CarayolDim1Subspace w) Unit) :
        2 - Module.finrank (New.ResField w) (carayolLegToSubspace w idx₀) = carayolLegExp idx₀ := by
      rcases idx₀ with ⟨⟩ | L_E | ⟨⟩
      · rw [h_fin_eq (carayolLegToSubspace w (.inl ())) ⊥ rfl, finrank_bot]; rfl
      · rw [h_fin_eq (carayolLegToSubspace w (.inr (.inl L_E))) L_E.1 rfl, L_E.2]; rfl
      · rw [h_fin_eq (carayolLegToSubspace w (.inr (.inr ()))) ⊤ rfl, finrank_top, Module.finrank_fin_fun]; rfl
    exact h_aux idx
  have hpt_of : (yA B).pointOf (QA_V B) = tA B := by
    let p₁ : Over.mk (yA B) ⟶ L.toThetaFamily.fibrePower (Fin ν) :=
      Over.homMk ((yA B).pointOf (QA_V B)) ((yA B).pointOf_hom (QA_V B))
    let p₂ : Over.mk (yA B) ⟶ L.toThetaFamily.fibrePower (Fin ν) := Over.homMk (tA B) rfl
    exact congrArg CommaMorphism.left <| Limits.Pi.hom_ext p₁ p₂ fun j ↦ Over.OverMorphism.ext <| by
      change (yA B).pointOf (QA_V B) ≫ L.toThetaFamily.fibreProj j = tA B ≫ L.toThetaFamily.fibreProj j
      rw [CarayolThetaObject.pointOf_proj]
      exact hqa_pt B j
  have hspec : Spec.map (CommRingCat.ofHom (iterateFrobenius K p (carayolLegExp idx * f))) ≫
      New.specMap ρ' ≫ G.W.left.fromSpecResidueField _ ≫
        (carayolLegMap G.π₁ G.uT G.uS idx).left =
      New.specMap ((iterateFrobenius K p ((2 - Module.finrank (New.ResField w) B) * f)).comp π) ≫
        (yA B).pointOf (QA_V B) ≫ iso.hom.left := by
    rw [← Category.assoc (New.specMap ρ') (G.W.left.fromSpecResidueField _), ← h_centre_ρ, hexp]
    dsimp only [New.specMap]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, hpt_of]
    dsimp only [tA]; rw [hB_idx, Category.assoc, Category.assoc (carayolLegMap _ _ _ idx).left,
      show iso.inv.left ≫ iso.hom.left = 𝟙 _ from congrArg CommaMorphism.left iso.inv_hom_id,
      Category.comp_id]
  rw [hspec, hv_eq B]

end CoreCongruenceAux

end Lib.HilbertGalois.Carayol
