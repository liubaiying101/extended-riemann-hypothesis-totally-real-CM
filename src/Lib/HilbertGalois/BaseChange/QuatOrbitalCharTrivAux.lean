module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-! # Auxiliary local compactness and inert/split place lemmas for `QuatOrbitalCharTriv` -/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
  AdicCompletionExtension ValuativeRel

namespace Lib.HilbertGalois.BaseChange

section CharTrivAux

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma charTrivAux_val_eq_one_of_mem_locMaxCompact_scalar {u : New.FinPlace F}
    {z : (New.LocField u)ˣ} (hz : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locMaxCompact u) :
    Valued.v z.val = 1 := by
  obtain ⟨M, hM⟩ := hz
  have hle (w : (New.LocField u)ˣ) (N : GL (Fin 2) (New.LocInt u))
      (hN : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) N =
        Matrix.GeneralLinearGroup.scalar (Fin 2) w) : Valued.v w.val ≤ 1 := by
    have h00 : (N.val 0 0 : New.LocField u) = w.val := by
      simpa [Matrix.algebraMap_eq_diagonal] using
        congrArg (fun g : GL (Fin 2) (New.LocField u) ↦ g.val 0 0) hN
    exact h00 ▸ New.mem_LocInt.mp (N.val 0 0).prop
  refine le_antisymm (hle z M hM) ?_
  have h2 := hle z⁻¹ M⁻¹ (by rw [map_inv, hM, map_inv])
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
  rwa [inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr z.ne_zero))] at h2

omit [NumberField.IsTotallyReal F] in
lemma charTrivAux_evalAt_scalarAdelic {D : QuatAlg F} (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (z : (New.𝔸f F)ˣ) :
    Units.map φ_u.toMonoidHom (D.evalAt u (D.scalarAdelic z)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (New.ideleAt u z) := by
  apply Units.ext
  have hq : (D.evalAt u (D.scalarAdelic z) : D.atFinPlace u) =
      algebraMap (New.LocField u) (D.atFinPlace u) (New.ideleAt u z).val := by ext <;> rfl
  change φ_u (D.evalAt u (D.scalarAdelic z) : D.atFinPlace u) = _
  rw [hq, φ_u.commutes]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, New.ideleAt]

variable [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] [NumberField.IsTotallyReal L] in
lemma charTrivAux_comap_below_eq (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    (New.FinPlace.comap σ.toRingHom w).below F = w.below F := by
  ext a; simp only [New.FinPlace.below, New.FinPlace.mem_comap]
  rw [show RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
    RingOfIntegers.mapRingHom (algebraMap F L) a from by ext; simp [σ.commutes]]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] [NumberField.IsTotallyReal L] in
lemma charTrivAux_comap_sigma_pow (σ : L ≃ₐ[F] L) (n : ℕ) (w : New.FinPlace L) :
    (New.FinPlace.comap σ.toRingHom)^[n] w = New.FinPlace.comap (σ ^ n).toRingHom w := by
  induction n with
  | zero => ext x; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ext x; rfl

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] [NumberField.IsTotallyReal L] in
lemma charTrivAux_gal_surj_zpowers {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (g : L ≃ₐ[F] L) : ∃ i : Fin p, σ ^ i.1 = g := by
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  have hcard : Fintype.card (L ≃ₐ[F] L) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have hinj : Function.Injective (fun i : Fin p ↦ σ ^ i.1) := fun i j hij ↦
    Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩).2 g

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_v_locMap_eq_of_ramificationIdx_eq_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (z : New.LocField u) :
    Valued.v (New.locMap (algebraMap F L) hw z) = Valued.v z := by
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer F
  have hz : Valued.v (New.locMap (algebraMap F L) hw (algebraMap F (New.LocField u) π)) = WithZero.exp (-1) := by
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, ← HeightOneSpectrum.valuation_liesOver L u w, hram, pow_one, hπ]
  refine New.v_locMap_eq_of_isUnit_log (algebraMap F L) hw ⟨algebraMap F (New.LocField u) π, ?_⟩ z; rw [hz]; simp

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_locMap_eq_algebraMap (w : New.FinPlace L) [w.asIdeal.LiesOver (w.below F).asIdeal] :
    New.locMap (algebraMap F L) rfl = algebraMap (New.LocField (w.below F)) (New.LocField w) := by
  simpa [← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra] using
    HeightOneSpectrum.eq_adicCompletionExtension_of_continuous F L (w.below F) w
      (New.continuous_locMap (algebraMap F L) rfl) (fun z ↦ New.locMap_algebraMap _ _ z)

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_localNormAt_locMap_self {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (e f : ℕ) (he : w.asIdeal.ramificationIdx (𝓞 F) = e)
    (hf : w.asIdeal.inertiaDeg (𝓞 F) = f) (a : (New.LocField u)ˣ) :
    localNormAt hw (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom a) = a ^ (e * f) := by
  subst hw; have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have h_map := charTrivAux_locMap_eq_algebraMap (F := F) w
  have hfin : Module.finrank (New.LocField (w.below F)) (New.LocField w) = e * f := by
    rw [HeightOneSpectrum.finrank_adicCompletion, he, hf]
  have h_eq := (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).2
    (Units.map (New.locMap (algebraMap F L) rfl).toMonoidHom a)
  apply Units.ext; change (New.localNorm F w _).val = (a ^ (e * f)).val
  rw [h_eq, Units.coe_map, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, h_map]
  refine (congrArg (fun inst ↦ @Algebra.norm (New.LocField (w.below F)) (New.LocField w) _ _ inst
    (algebraMap (New.LocField (w.below F)) (New.LocField w) a.val))
    toAlgebra_algebraMap).trans ?_
  rw [Algebra.norm_algebraMap, hfin, ← Units.val_pow_eq_pow_val]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_v_localNormAt {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (a : (New.LocField w)ˣ) : Valued.v (localNormAt hw a).val = Valued.v (New.localNorm F w a).val := by
  subst hw; rfl

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_adeleNorm_locIdele_at {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (a : (New.LocField w)ˣ) :
    Units.map (New.adeleNorm F L) (New.locIdele w a) = New.locIdele u (localNormAt hw a) := by
  subst hw; exact New.adeleNorm_locIdele w a

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma charTrivAux_split_ram_inertia_eq_one {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {u : New.FinPlace F} (hsplit : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    {w : New.FinPlace L} (hw : w.below F = u) :
    {w' : New.FinPlace L | w'.below F = u}.ncard = p ∧
    w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have hmul := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
  rw [show w.below F = u from hw, hdeg] at hmul
  have hnc : {w' : New.FinPlace L | w'.below F = u}.ncard = p := by
    refine (hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_left fun h1 ↦ ?_
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsplit; obtain ⟨w', hw'⟩ := Set.ncard_eq_one.mp h1
    exact hne (((Set.ext_iff.mp hw' w₁).mp hw₁).trans ((Set.ext_iff.mp hw' w₂).mp hw₂).symm)
  rw [hnc] at hmul
  exact ⟨hnc, mul_eq_one.mp (mul_left_cancel₀ hp.ne_zero (hmul.trans (mul_one p).symm))⟩

/-- At an inert unramified place `u` (`w.q = u.q ^ p`), there is a unique `σ`-fixed place `w`
above `u`, and `z ∈ F_uˣ` is a local norm from `L_w` iff `p ∣ (Valued.v z.val).log`. -/
theorem charTrivAux_inert_place_structure {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) {u : New.FinPlace F}
    (hinert : ∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) :
    (∃! w : New.FinPlace L, w.below F = u) ∧
    ∀ (w : New.FinPlace L) (hw : w.below F = u),
      New.FinPlace.comap σ.toRingHom w = w ∧
      ∀ z : (New.LocField u)ˣ, z ∈ (localNormAt hw).range ↔ (p : ℤ) ∣ (Valued.v z.val).log := by
  have _ := ‹NumberField.IsTotallyReal F›
  have _ := ‹NumberField.IsTotallyReal L›
  have _ := hσ_ord
  obtain ⟨w₀, hw₀⟩ := New.FinPlace.comap_surjective (algebraMap F L) u
  have hq_f (w : New.FinPlace L) (hw : w.below F = u) : w.asIdeal.inertiaDeg (𝓞 F) = p := by
    have hpow := (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    change (w.below F).q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q at hpow
    rw [hw, hinert w hw] at hpow; exact Nat.pow_right_injective (New.FinPlace.one_lt_q u) hpow
  have hmul₀ := w₀.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
  rw [show w₀.below F = u from hw₀, hdeg, hq_f w₀ hw₀, ← mul_assoc] at hmul₀
  have hge : {w : New.FinPlace L | w.below F = u}.ncard * w₀.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    mul_right_cancel₀ hp.ne_zero (hmul₀.trans (one_mul p).symm)
  obtain ⟨w_u, hw_u⟩ := Set.ncard_eq_one.mp (mul_eq_one.mp hge).1
  have huniq : ∃! w : New.FinPlace L, w.below F = u :=
    ⟨w_u, (Set.ext_iff.mp hw_u w_u).mpr rfl, fun w hw ↦ (Set.ext_iff.mp hw_u w).mp hw⟩
  refine ⟨huniq, fun w hw ↦ ⟨huniq.unique ((charTrivAux_comap_below_eq σ w).trans hw) hw, fun z ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨y, rfl⟩
    have hv : Valued.v (localNormAt hw y).val = Valued.v y.val ^ p := by
      have hq := hinert w hw; subst hw; exact New.v_localNorm hq.symm y
    have hpow : Valued.v y.val ^ p = WithZero.exp ((p : ℤ) * (Valued.v y.val).log) := by
      conv_lhs => rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr y.ne_zero)]
      rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]
    rw [hv, hpow, WithZero.log_exp]; exact dvd_mul_right _ _
  · rintro ⟨m, hm⟩
    have he : w.asIdeal.ramificationIdx (𝓞 F) = 1 := huniq.unique hw hw₀ ▸ (mul_eq_one.mp hge).2
    let π := New.uniformizer u; let z₁ : (New.LocField u)ˣ := z * (π ^ p) ^ m
    have hz₁_val : Valued.v z₁.val = 1 := by
      rw [Units.val_mul, Valuation.map_mul, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr z.ne_zero), hm]
      simp [π, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add, mul_comm]
    have hy₁ : ∃ y₁ : (New.LocField w)ˣ, localNormAt hw y₁ = z₁ := by
      rcases hw with rfl
      have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
      have : Finite (𝓞 F ⧸ (w.below F).asIdeal) := Ring.HasFiniteQuotients.finiteQuotient (w.below F).ne_bot
      have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
      have h_map := charTrivAux_locMap_eq_algebraMap (F := F) w
      have : TauCeti.IsUnramified (New.LocField (w.below F)) (New.LocField w) := by
        rw [TauCeti.isUnramified_iff_normalizedValuation_algebraMap]; intro a; apply WithZero.coe_injective
        rw [← TauCeti.normalizedValuationWithZero_coe, ← TauCeti.normalizedValuationWithZero_coe,
          HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
          HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, Units.coe_map, MonoidHom.coe_ofClass, ← h_map]
        exact congrArg (·⁻¹) (charTrivAux_v_locMap_eq_of_ramificationIdx_eq_one rfl he a.val)
      have hz_filt := (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff (w.below F)).mpr hz₁_val
      rw [← TauCeti.map_normUnits_unitFiltration (New.LocField (w.below F)) (New.LocField w) 0] at hz_filt
      obtain ⟨y₁, -, hy₁_eq⟩ := hz_filt; refine ⟨y₁, Units.ext ?_⟩
      change (New.localNorm F w y₁).val = z₁.val; rw [(New.IsPlaceOver.finite_and_localNorm_eq_norm F w).2 y₁, Units.coe_map]
      have h2 := congrArg Units.val hy₁_eq; rw [TauCeti.Algebra.coe_normUnits] at h2; rw [← h2]
      exact congrArg (fun inst ↦ @Algebra.norm (New.LocField (w.below F)) (New.LocField w) _ _ inst y₁.val)
        (by rw [h_map, toAlgebra_algebraMap])
    obtain ⟨y₁, hy₁_eq⟩ := hy₁
    let π_w : (New.LocField w)ˣ := Units.map (New.locMap (algebraMap F L) hw).toMonoidHom π
    have hnorm_πw := charTrivAux_localNormAt_locMap_self hw 1 p he (hq_f w hw) π
    rw [one_mul] at hnorm_πw; refine ⟨y₁ * π_w ^ (-m), ?_⟩
    rw [map_mul, map_zpow, hy₁_eq, hnorm_πw]; simp [z₁]

lemma charTrivAux_isOpen_of_isLocalLevelAt {K : Type} [Field K] [NumberField K]
    (D : QuatAlg K) (H : Subgroup D.QuatAdelic) (hH : IsOpen (H : Set D.QuatAdelic)) (u : New.FinPlace K)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (L_u : Subgroup (GL (Fin 2) (New.LocField u))) (hlev : IsLocalLevelAt D H u φ_u L_u) :
    IsOpen (L_u : Set (GL (Fin 2) (New.LocField u))) := by
  let toAd (y : D.atFinPlace u) : D.AdelicRing :=
    ⟨1 + New.singleAdele u (y.re - 1), New.singleAdele u y.imI, New.singleAdele u y.imJ, New.singleAdele u y.imK⟩
  have hcoord (q : D.atFinPlace u → New.LocField u) (hq : ∀ a b, q (a + b) = q a + q b)
      (hqs : ∀ (s : New.LocField u) a, q (s • a) = s * q a) :
      Continuous (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ q (φ_u.symm M)) := by
    rw [show (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ q (φ_u.symm M)) =
        fun M ↦ ∑ r : Fin 2, ∑ c : Fin 2, M r c * q (φ_u.symm (matUnit (New.LocField u) r c)) from by
      ext1 M; conv_lhs => rw [mat_decomp M]; simp only [Fin.sum_univ_two, map_add, map_smul, hq, hqs]
      simp only [Fin.sum_univ_two]]
    fun_prop
  have htoAd : Continuous (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ toAd (φ_u.symm M)) := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro i
    have h0 := hcoord QuaternionAlgebra.re (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have h1 := hcoord QuaternionAlgebra.imI (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have h2 := hcoord QuaternionAlgebra.imJ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have h3 := hcoord QuaternionAlgebra.imK (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, toAd] <;> fun_prop
  have hcont : Continuous ((D.singleQuatUnit u).comp (Units.map φ_u.symm.toMonoidHom)) := by
    rw [Units.continuous_iff]; refine ⟨htoAd.comp Units.continuous_val, ?_⟩
    change Continuous fun g : GL (Fin 2) (New.LocField u) ↦
      (((D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))⁻¹ : D.QuatAdelic) : D.AdelicRing)
    rw [show (fun g : GL (Fin 2) (New.LocField u) ↦
        (((D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))⁻¹ : D.QuatAdelic) : D.AdelicRing)) =
        fun g ↦ toAd (φ_u.symm (g⁻¹).val) from by ext1 g; rw [← map_inv, ← map_inv]; rfl]
    exact htoAd.comp Units.continuous_coe_inv
  have hev (g : GL (Fin 2) (New.LocField u)) :
      Units.map φ_u.toMonoidHom (D.evalAt u (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))) = g := by
    apply Units.ext; change φ_u (quatMap (New.evalAt u) (D.singleQuatUnit u _).val) = g.val
    have h1 : quatMap (New.evalAt u) (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g)).val = φ_u.symm g.val :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele u ((φ_u.symm g.val).re - 1) : New.𝔸f K) u = _; simp)
        (by change (New.singleAdele u (φ_u.symm g.val).imI : New.𝔸f K) u = _; simp)
        (by change (New.singleAdele u (φ_u.symm g.val).imJ : New.𝔸f K) u = _; simp)
        (by change (New.singleAdele u (φ_u.symm g.val).imK : New.𝔸f K) u = _; simp)
    rw [h1, φ_u.apply_symm_apply]
  have hpre : (L_u : Set (GL (Fin 2) (New.LocField u))) =
      ((D.singleQuatUnit u).comp (Units.map φ_u.symm.toMonoidHom)) ⁻¹' (H : Set D.QuatAdelic) := by
    ext g; refine ⟨fun hg ↦ hlev.1 g hg, fun hg ↦ ?_⟩
    have h2 := hlev.2 _ hg; dsimp only [MonoidHom.comp_apply] at h2; rwa [hev g] at h2
  exact hpre ▸ hH.preimage hcont

lemma charTrivAux_isCompact_of_isOpen_of_localOrder {K : Type} [Field K] [NumberField K]
    (D : QuatAlg K) (𝒪 : D.QuatOrder) (u : New.FinPlace K)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (L_u : Subgroup (GL (Fin 2) (New.LocField u)))
    (hopen : IsOpen (L_u : Set (GL (Fin 2) (New.LocField u))))
    (hord : ∀ g ∈ L_u, φ_u.symm g.val ∈ D.localOrder 𝒪 u) :
    IsCompact (L_u : Set (GL (Fin 2) (New.LocField u))) := by
  classical
  obtain ⟨s, hs_sub, hs_span⟩ := 𝒪.exists_fg
  let S_mod : Submodule (New.LocInt u) (D.atFinPlace u) :=
    Submodule.span (New.LocInt u) (quatMap (algebraMap K (New.LocField u)) '' (s : Set D.Carrier))
  have hof_order {a : D.Carrier} (ha : a ∈ 𝒪.carrier) : quatMap (algebraMap K (New.LocField u)) a ∈ S_mod := by
    obtain ⟨c, hc⟩ := hs_span a ha; rw [hc, map_sum]; refine S_mod.sum_mem fun y _ ↦ ?_
    let cy : New.LocInt u := ⟨algebraMap K (New.LocField u) (c y : K), New.mem_LocInt.mpr
      (by rw [New.v_algebraMap_eq_intValuation]; exact u.intValuation_le_one (c y))⟩
    have hsm : quatMap (algebraMap K (New.LocField u)) ((c y : K) • (y : D.Carrier)) =
        (cy : New.LocField u) • quatMap (algebraMap K (New.LocField u)) y.1 := by
      ext <;> simp [cy, quatMap, Algebra.smul_def]
    rw [hsm]; exact S_mod.smul_mem cy (Submodule.subset_span ⟨y.1, y.2, rfl⟩)
  have hmul {x y : D.atFinPlace u} (hx : x ∈ S_mod) (hy : y ∈ S_mod) : x * y ∈ S_mod := by
    refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ S_mod) (fun _ ha ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact S_mod.add_mem h1 h2)
      (fun r _ _ h1 ↦ by rw [smul_mul_assoc]; exact S_mod.smul_mem r h1) hx
    rcases ha with ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun b _ ↦ quatMap _ a * b ∈ S_mod) (fun _ hb ↦ ?_)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact S_mod.add_mem h1 h2)
      (fun r _ _ h1 ↦ by rw [mul_smul_comm]; exact S_mod.smul_mem r h1) hy
    rcases hb with ⟨b, hb, rfl⟩
    rw [← map_mul]; exact hof_order (𝒪.carrier.mul_mem (hs_sub a ha) (hs_sub b hb))
  let spanSub : Subring (D.atFinPlace u) :=
    { carrier := S_mod, one_mem' := by simpa using hof_order 𝒪.carrier.one_mem,
      zero_mem' := S_mod.zero_mem, add_mem' := S_mod.add_mem, neg_mem' := S_mod.neg_mem, mul_mem' := hmul }
  have hord_le : D.localOrder 𝒪 u ≤ spanSub := Subring.closure_le.mpr <| Set.union_subset
    (by rintro _ ⟨r, rfl⟩; change algebraMap (New.LocField u) (D.atFinPlace u) (r : New.LocField u) ∈ S_mod
        rw [show algebraMap (New.LocField u) (D.atFinPlace u) (r : New.LocField u) = (r : New.LocField u) • (1 : D.atFinPlace u)
          from Algebra.algebraMap_eq_smul_one _]
        exact S_mod.smul_mem r (by simpa using hof_order 𝒪.carrier.one_mem))
    (by rintro _ ⟨a, ha, rfl⟩; exact hof_order ha)
  let B : WithZero (Multiplicative ℤ) := s.sup fun y ↦ Finset.univ.sup fun i : Fin 2 ↦
    Finset.univ.sup fun j : Fin 2 ↦ Valued.v (φ_u (quatMap (algebraMap K (New.LocField u)) y) i j)
  let n : ℕ := if hB : B = 0 then 0 else Int.toNat (WithZero.log B)
  have hB_le : B ≤ WithZero.exp (n : ℤ) := by
    by_cases hB : B = 0
    · simp [hB]
    · simp only [n, hB, ↓reduceDIte]; conv_lhs => rw [← WithZero.exp_log hB]
      exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)
  have hord_bd (z : D.atFinPlace u) (hz : z ∈ D.localOrder 𝒪 u) (i j : Fin 2) :
      Valued.v (φ_u z i j) ≤ WithZero.exp (n : ℤ) := by
    refine Submodule.span_induction (p := fun w _ ↦ Valued.v (φ_u w i j) ≤ WithZero.exp (n : ℤ))
      (fun _ hw ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, Matrix.add_apply]; exact (Valuation.map_add _ _ _).trans (max_le ha hb))
      (fun r _ _ ha ↦ by
        change Valued.v (φ_u ((r : New.LocField u) • _) i j) ≤ _
        rw [map_smul, Matrix.smul_apply, smul_eq_mul, Valuation.map_mul]
        exact (mul_le_of_le_one_left' (New.mem_LocInt.mp r.prop)).trans ha) (hord_le hz)
    rcases hw with ⟨y, hy, rfl⟩
    exact (Finset.le_sup (f := fun j' ↦ Valued.v (φ_u _ i j')) (Finset.mem_univ j)).trans <|
      (Finset.le_sup (f := fun i' ↦ Finset.univ.sup fun j' ↦ Valued.v (φ_u _ i' j')) (Finset.mem_univ i)).trans <|
        (Finset.le_sup (f := fun y' ↦ Finset.univ.sup fun i' ↦ Finset.univ.sup fun j' ↦
          Valued.v (φ_u (quatMap (algebraMap K (New.LocField u)) y') i' j')) hy).trans hB_le
  let box : Set (New.LocField u) :=
    (fun x : New.LocField u ↦ ((New.uniformizer u)⁻¹ ^ n).val * x) '' (New.LocInt u : Set (New.LocField u))
  have hbox_mem {x : New.LocField u} (hx : Valued.v x ≤ WithZero.exp (n : ℤ)) : x ∈ box := by
    refine ⟨(New.uniformizer u ^ n).val * x, New.mem_LocInt.mpr ?_, ?_⟩
    · rw [Valuation.map_mul, Units.val_pow_eq_pow_val, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
      exact (mul_le_mul_of_nonneg_left hx zero_le).trans_eq (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
    · dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_mul]
  let S_mat : Set (Matrix (Fin 2) (Fin 2) (New.LocField u)) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ box
  have hS_mat : IsCompact S_mat := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    (New.isCompact_LocInt u).image (continuous_const.mul continuous_id)
  have hGL_c : IsCompact {g : GL (Fin 2) (New.LocField u) | g.val ∈ S_mat ∧ (g⁻¹).val ∈ S_mat} := by
    convert Units.isClosedEmbedding_embedProduct.isCompact_preimage (hS_mat.prod (hS_mat.image MulOpposite.continuous_op)) using 1
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
      Set.mem_image, MulOpposite.op_inj, exists_eq_right]
  refine hGL_c.of_isClosed_subset (L_u.isClosed_of_isOpen hopen) fun g hg ↦ ⟨?_, ?_⟩
  · intro i _ j _; simpa [φ_u.apply_symm_apply] using hbox_mem (hord_bd _ (hord g hg) i j)
  · intro i _ j _; simpa [φ_u.apply_symm_apply] using hbox_mem (hord_bd _ (hord g⁻¹ (L_u.inv_mem hg)) i j)

end CharTrivAux

end Lib.HilbertGalois.BaseChange
