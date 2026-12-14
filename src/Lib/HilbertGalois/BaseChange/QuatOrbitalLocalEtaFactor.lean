module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalEtaAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Global assembly of the local `η`-twist and local-norm criterion

Assembles `localEtaAux_wild_place`, `localEtaAux_inert_place`, `split_place_structure`, and
`localOrbitalSum_eq_one_of_unit_disc` into `localEtaFactor_of_mat` (generic in the local test
matrix family `matF`, serving both the `q₀`-regularized and `U_{v₀}`-regularized variants) and
`localEtaFactor_main`, constructing the canonical finite idele `z` for
`QuatOrbitalNormKernel.localOrbitalSum_eta_factor_and_localNorm`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalEtaFactor

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

private def EtaRhsAt (σ : L ≃ₐ[F] L) (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (γ : Q.D.Carrierˣ) (u : New.FinPlace F) (a : Fˣ) : Prop :=
  let γ_au := Units.map (Q.φ u).toMonoidHom
    (Q.D.evalAt u (Q.D.diagEmb (Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ)))
  (∀ (w : New.FinPlace L) (hw : w.below F = u) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
    ∃ δ_w : GL (Fin 2) (New.LocField w),
      IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w γ_au) ∧
  (u ∉ Q.S → u ∉ S.Ram_aux → (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
    (2 * (p : ℤ)) ∣ (Valued.v γ_au.val.det).log)

private def EtaPlaceProp (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (matF : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) (γ : Q.D.Carrierˣ)
    (u : New.FinPlace F) (z_u : (New.LocField u)ˣ) : Prop :=
  let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
  (u ≠ v → u ∉ S.Ram_aux → Valued.v γ_u.val.det = 1 → z_u = 1) ∧
  (∀ i : Fin p,
    localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
      (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
        (matF u)) γ_u =
    ((S.η (New.locIdele u z_u) : ℂˣ) : ℂ)⁻¹ ^ i.1 *
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (matF u)) γ_u) ∧
  (∀ a : Fˣ, EtaRhsAt σ S γ u a → ∃ (w : New.FinPlace L) (hw : w.below F = u),
    New.ideleAt u (New.principalIdele a) * z_u ∈ (localNormAt hw).range) ∧
  (∀ a : Fˣ, (∀ (w : New.FinPlace L) (hw : w.below F = u),
    (∀ w' : New.FinPlace L, w'.below F = u → w' = w) →
    New.ideleAt u (New.principalIdele a) * z_u ∈ (localNormAt hw).range) → EtaRhsAt σ S γ u a)

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
private lemma ideleAt_mem_localNorm_of_adeleNorm_unique {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (huniq : ∀ w' : New.FinPlace L, w'.below F = u → w' = w)
    {y : (New.𝔸f F)ˣ} (hy : y ∈ (Units.map (New.adeleNorm F L)).range) :
    New.ideleAt u y ∈ (localNormAt hw).range := by
  obtain ⟨x', rfl⟩ := hy
  refine ⟨New.ideleAt w x', Units.ext ((New.locMap (algebraMap F L) hw).injective ?_)⟩
  have hw_fix : New.FinPlace.comap σ.toRingHom w = w :=
    huniq _ ((charTrivAux_comap_below_eq σ w).trans hw)
  have he_inj : Function.Injective (fun i : Fin p ↦ σ ^ i.1) := fun i j hij ↦
    Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
  have hcard : Fintype.card Gal(L/F) = p := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  let e : Fin p ≃ Gal(L/F) := Equiv.ofBijective (fun i : Fin p ↦ σ ^ i.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨he_inj, by rw [Fintype.card_fin, hcard]⟩)
  have h_unfold : New.locMap (algebraMap F L) hw (New.ideleAt u (Units.map (New.adeleNorm F L) x')).val =
      (New.finAdeleIncl F L (New.adeleNorm F L x'.val)) w :=
    (New.adeleMap_apply (algebraMap F L) hw (New.adeleNorm F L x'.val)).symm
  rw [locMap_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix (New.ideleAt w x'), h_unfold,
    New.finAdeleIncl_adeleNorm]
  have heval : (∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) x'.val) w =
      ∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) x'.val w :=
    map_prod (New.evalAt w) (fun τ : Gal(L/F) ↦ New.adeleMap (τ : L →+* L) x'.val) Finset.univ
  rw [heval, ← Fintype.prod_equiv e _ (fun τ ↦ New.adeleMap (τ : L →+* L) x'.val w) (fun _ ↦ rfl),
    ← Fin.prod_univ_eq_prod_range (fun i ↦ (New.locMap σ.toRingHom hw_fix ^ i) (New.ideleAt w x').val)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfix_i : New.FinPlace.comap ((σ ^ i.1 : L ≃ₐ[F] L) : L →+* L) w = w :=
    huniq _ ((charTrivAux_comap_below_eq (σ ^ i.1) w).trans hw)
  have hloc_eq : New.locMap ((σ ^ i.1 : L ≃ₐ[F] L) : L →+* L) hfix_i =
      New.locMap σ.toRingHom hw_fix ^ i.1 := by
    have hcont : ∀ n : ℕ, Continuous (New.locMap σ.toRingHom hw_fix ^ n) := fun n ↦ by
      induction n with
      | zero => simpa using continuous_id
      | succ n ih => rw [pow_succ']; exact (New.continuous_locMap _ hw_fix).comp ih
    refine RingHom.ext ((HeightOneSpectrum.denseRange_algebraMap L w).eq (fun z ↦ ?_)
      (New.continuous_locMap _ hfix_i) (hcont i.1))
    rw [New.locMap_algebraMap]
    induction i.1 with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change algebraMap L (New.LocField w) (σ ((σ ^ n) z)) =
        New.locMap σ.toRingHom hw_fix ((New.locMap σ.toRingHom hw_fix ^ n) (algebraMap L (New.LocField w) z))
      rw [← ih, New.locMap_algebraMap]; rfl
  rw [← hloc_eq]; exact (New.adeleMap_apply _ hfix_i x'.val).symm

omit [NumberField.IsTotallyReal F] in
private lemma diagEmb_scalar_evalAt (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (u : New.FinPlace F) (a : Fˣ) (γ : D.Carrierˣ) :
    Units.map (φ u).toMonoidHom
        (D.evalAt u (D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a * γ))) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (New.ideleAt u (New.principalIdele a)) *
        Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)) := by
  have hdiag : D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
      D.scalarAdelic (New.principalIdele a) :=
    Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
  rw [map_mul, hdiag, map_mul, map_mul, charTrivAux_evalAt_scalarAdelic u (φ u)]

/-- **Parameterized local `η`-twist extraction and local-norm criterion**: works for any local test
matrix family `matF` agreeing with `diagGL ![x^M, 1]` at `v`, `diagGL ![S.x_aux u ^ M_aux u, 1]`
at `S.Ram_aux`, and `1` at inert unramified places and off a finite set `s_bad`. -/
theorem localEtaFactor_of_mat (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hw_v_q : w_v.q = v.q) (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (M : ℕ) (hM : S.r₀ ≤ M) (M_aux : New.FinPlace F → ℕ)
    (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (matF : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (s_bad : Finset (New.FinPlace F))
    (hs_bad_v : v ∈ s_bad) (hs_bad_S : Q.S ⊆ s_bad)
    (hs_bad_ram : ∀ u ∈ S.Ram_aux, u ∈ s_bad)
    (hmat_v : matF v = TauCeti.diagGL ![x ^ M, 1])
    (hmat_ram : ∀ u ∈ S.Ram_aux, matF u = TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])
    (hmat_inert : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) → matF u = 1)
    (hmat_off : ∀ u ∉ s_bad, matF u = 1)
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hO_ne : ∀ u : New.FinPlace F, ∃ i : Fin p,
      let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
          (matF u)) γ_u ≠ 0) :
    ∃ z : (New.𝔸f F)ˣ,
      (∀ i : Fin p,
        (∏ᶠ u : New.FinPlace F,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
              (matF u)) γ_u) =
        ((S.η z : ℂˣ) : ℂ)⁻¹ ^ i.1 *
          ∏ᶠ u : New.FinPlace F,
            let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
            localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
              (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
                (matF u)) γ_u) ∧
      ∀ a : Fˣ,
        let γ_a := Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ
        (New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
          (∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
            (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
            ∃ δ_w : GL (Fin 2) (New.LocField w),
              IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
                (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a)))) ∧
          (∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
            (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
            (2 * (p : ℤ)) ∣ (Valued.v
              (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a))).val.det).log)) := by
  classical
  have htr_det : ∀ u : New.FinPlace F,
      (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.trace =
        algebraMap F (New.LocField u) (2 * γ.val.re) ∧
      (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det =
        algebraMap F (New.LocField u) (quatNrd γ.val) := fun u ↦ by
    have htd := testFnAux_algEquiv_trace_det_quat (Q.φ u) (Q.D.evalAt u (Q.D.diagEmb γ)).val
    have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    exact ⟨htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat]),
      htd.2.trans (by rw [hev]; simp [quatNrd, quatMap])⟩
  have h_at (u : New.FinPlace F) : ∃ z_u : (New.LocField u)ˣ, EtaPlaceProp S matF γ u z_u := by
    let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
    have hcomp_char (i : Fin p) :
        (Q.ω * S.η ^ i.1).comp (New.locIdele u) =
          Q.ω.comp (New.locIdele u) * (S.η.comp (New.locIdele u)) ^ i.1 := by
      ext t; simp
    have hsplit_case (hsplit : ∃ w₁ w₂ : New.FinPlace L,
        w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) :
        ∃ z_u : (New.LocField u)ˣ, EtaPlaceProp S matF γ u z_u := by
      obtain ⟨w₀, hw₀⟩ := New.FinPlace.comap_surjective (algebraMap F L) u
      have hstr := split_place_structure S hp hdeg hσ_ord hsplit hw₀
      refine ⟨1, fun _ _ _ ↦ rfl, fun i ↦ ?_, fun a _ ↦ ?_, fun a _ ↦ ?_⟩
      · have hchar_eq : (Q.ω * S.η ^ i.1).comp (New.locIdele u) = Q.ω.comp (New.locIdele u) := by
          ext t; simp [hstr.2.2.2.2 t]
        simp [hchar_eq]
      · obtain ⟨_, he, hf⟩ := charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit hw₀
        refine ⟨w₀, hw₀, Units.map (New.locMap (algebraMap F L) hw₀).toMonoidHom
          (New.ideleAt u (New.principalIdele a)), ?_⟩
        rw [charTrivAux_localNormAt_locMap_self hw₀ 1 1 he hf, one_mul, pow_one, mul_one]
      · refine ⟨fun w hw hw_fix ↦ False.elim ?_, fun _ _ hinert ↦ False.elim ?_⟩
        · have h01 : (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, hp.one_lt⟩ := by simp [Fin.ext_iff]
          exact h01 ((split_place_structure S hp hdeg hσ_ord hsplit hw).2.1
            (by simpa [Function.iterate_one] using hw_fix.symm))
        · have ⟨w₁, _, _, hw₁, _⟩ := hsplit
          have hpow := (w₁.below F).asIdeal.absNorm_pow_inertiaDeg w₁.asIdeal
          change (w₁.below F).q ^ w₁.asIdeal.inertiaDeg (𝓞 F) = w₁.q at hpow
          have hf1 := (charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit hw₁).2.2
          rw [hw₁, hf1, pow_one, hinert w₁ hw₁] at hpow
          exact hp.ne_one (Nat.pow_right_injective (New.FinPlace.one_lt_q u)
            (hpow.symm.trans (pow_one u.q).symm))
    by_cases huv : u = v
    · cases huv
      have hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v :=
        hw_v_uniq _ ((charTrivAux_comap_below_eq σ w_v).trans hw_v)
      obtain ⟨hU₂_unit, hU₂_cong, hω_u, hKv⟩ := S.K'_F_loc_v
      obtain ⟨z_v, hz_ord, hz_norm⟩ := localEtaAux_wild_place hw_v hw_v_q hp hdeg σ hσ_ord hw_fix
        S.r'_pos (le_trans (le_max_left _ _) (S.r₀_ge.trans hM)) hx S.hx_L hU₂_unit hU₂_cong
        (Subgroup.map_le_range _ _) (Q.ω.comp (New.locIdele v)) (S.η.comp (New.locIdele v))
        (fun t ⟨s, hs, hst⟩ ↦ hst ▸ hω_u s hs) (S.η_localNorm v w_v hw_v) γ_u
        (let ⟨i, hi⟩ := hO_ne v; ⟨i, by rwa [hKv, hmat_v, hcomp_char i] at hi⟩)
      refine ⟨z_v, fun hne _ _ ↦ absurd rfl hne, fun i ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rw [hKv, hmat_v, hcomp_char i]; exact hz_ord i
      · exact ⟨w_v, hw_v, (hz_norm (New.ideleAt v (New.principalIdele a))).mpr
          (by rw [← diagEmb_scalar_evalAt Q.D Q.φ v a γ]; exact ha.1 w_v hw_v hw_fix)⟩
      · refine ⟨fun w hw _ ↦ ?_, fun hvS ↦ absurd Q.v_mem_S hvS⟩
        have hw_eq := hw_v_uniq w hw; subst w; rw [diagEmb_scalar_evalAt Q.D Q.φ v a γ]
        exact (hz_norm (New.ideleAt v (New.principalIdele a))).mp (ha w_v hw_v hw_v_uniq)
    · by_cases huS : u ∈ Q.S
      · exact hsplit_case (hS_split u huS huv).2
      · by_cases huR : u ∈ S.Ram_aux
        · obtain ⟨_, hwu, hq, _, hx_aux, huniq, _, hwu', hx_eq, hU₂_unit, hU₂_cong, hKu⟩ :=
            S.Ram_aux_props u huR
          have hmat_u := hmat_ram u huR
          have hw_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u :=
            huniq _ ((charTrivAux_comap_below_eq σ (S.w_aux u)).trans hwu)
          obtain ⟨z_u, hz_ord, hz_norm⟩ := localEtaAux_wild_place hwu' hq hp hdeg σ hσ_ord hw_fix
            one_pos (hM_aux u huR) hx_aux hx_eq.symm hU₂_unit hU₂_cong (Subgroup.map_le_range _ _)
            (Q.ω.comp (New.locIdele u)) (S.η.comp (New.locIdele u))
            (fun t ht ↦ omega_unram_off_S Q huS t (hU₂_unit t ht))
            (S.η_localNorm u (S.w_aux u) hwu') γ_u
            (let ⟨i, hi⟩ := hO_ne u; ⟨i, by rwa [hKu, hmat_u, hcomp_char i] at hi⟩)
          refine ⟨z_u, fun _ hR ↦ absurd huR hR, fun i ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
          · rw [hKu, hmat_u, hcomp_char i]; exact hz_ord i
          · exact ⟨S.w_aux u, hwu', (hz_norm (New.ideleAt u (New.principalIdele a))).mpr
              (by rw [← diagEmb_scalar_evalAt Q.D Q.φ u a γ]; exact ha.1 (S.w_aux u) hwu' hw_fix)⟩
          · refine ⟨fun w hw _ ↦ ?_, fun _ hR ↦ absurd huR hR⟩
            obtain rfl := huniq w hw; rw [diagEmb_scalar_evalAt Q.D Q.φ u a γ]
            exact (hz_norm (New.ideleAt u (New.principalIdele a))).mp (ha (S.w_aux u) hwu' huniq)
        · obtain ⟨hKu, _, hsplit_or_inert⟩ := S.unram_off_SL u huS huR
          rcases hsplit_or_inert with ⟨hsplit, _⟩ | hinert
          · exact hsplit_case hsplit
          · obtain ⟨⟨w₀, hw₀, huniq⟩, hstruct⟩ := inert_place_structure hp hdeg σ hσ_ord hinert
            have hmat_u := hmat_inert u huS huR hinert
            have hreg_u : γ_u.val.trace ^ 2 ≠ 4 * γ_u.val.det := by
              rw [(htr_det u).1, (htr_det u).2]
              exact fun heq ↦ hreg ((algebraMap F (New.LocField u)).injective
                (by simpa [map_ofNat] using heq))
            obtain ⟨z_u, hz_det, hz_ord, hz_norm⟩ := localEtaAux_inert_place hw₀ hp hdeg
              (hinert w₀ hw₀) σ hσ_ord (hstruct w₀ hw₀).1 (hstruct w₀ hw₀).2
              (Q.ω.comp (New.locIdele u)) (S.η.comp (New.locIdele u))
              (omega_unram_off_S Q huS) (S.η_localNorm u w₀ hw₀) γ_u hreg_u
              (let ⟨i, hi⟩ := hO_ne u; ⟨i, by rwa [hKu, hmat_u, hcomp_char i] at hi⟩)
            refine ⟨z_u, fun _ _ hdet1 ↦ hz_det hdet1, fun i ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
            · rw [hKu, hmat_u, hcomp_char i]; exact hz_ord i
            · refine ⟨w₀, hw₀, (hz_norm (New.ideleAt u (New.principalIdele a))).mpr ?_⟩
              rw [← diagEmb_scalar_evalAt Q.D Q.φ u a γ]
              exact ⟨ha.2 huS huR hinert, ha.1 w₀ hw₀ (hstruct w₀ hw₀).1⟩
            · have hmem := (hz_norm (New.ideleAt u (New.principalIdele a))).mp (ha w₀ hw₀ huniq)
              rw [← diagEmb_scalar_evalAt Q.D Q.φ u a γ] at hmem
              refine ⟨fun w hw _ ↦ ?_, fun _ _ _ ↦ hmem.1⟩
              obtain rfl := huniq w hw; exact hmem.2
  choose z_loc hz_det hz_ord hz_rhs hz_lhs using h_at
  have hnrd_ne : quatNrd γ.val ≠ 0 := fun h0 ↦ zero_ne_one (by
    have hmul := congrArg quatNrd (show γ.val * γ⁻¹.val = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rwa [map_mul, map_one, h0, zero_mul] at hmul)
  have hdet_cofin : ∀ᶠ u in Filter.cofinite,
      Valued.v (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det = 1 :=
    Filter.eventually_cofinite.mpr
      ((New.finite_setOf_valued_val_ne_one (New.principalIdele (Units.mk0 (quatNrd γ.val) hnrd_ne))).subset
        fun u hu ↦ by change Valued.v (algebraMap F (New.LocField u) (quatNrd γ.val)) ≠ 1; rw [← (htr_det u).2]; exact hu)
  have hbad_cofin : ∀ᶠ u in Filter.cofinite, u ∉ s_bad :=
    Filter.eventually_cofinite.mpr (s_bad.finite_toSet.subset fun _ h ↦ not_not.mp h)
  have hz_cofin : ∀ᶠ u in Filter.cofinite, z_loc u = 1 :=
    (hbad_cofin.and hdet_cofin).mono fun u ⟨hu, hdet1⟩ ↦ hz_det u
      (fun h ↦ hu (h ▸ hs_bad_v)) (fun h ↦ hu (hs_bad_ram u h)) hdet1
  let s_z : Finset (New.FinPlace F) := (Filter.eventually_cofinite.mp hz_cofin).toFinset
  let z : (New.𝔸f F)ˣ := ∏ u ∈ s_z, New.locIdele u (z_loc u)
  have hz_at (u : New.FinPlace F) : New.ideleAt u z = z_loc u := by
    rw [New.ideleAt_prod_locIdele]; split_ifs with hu
    · rfl
    · exact (not_not.mp fun h ↦ hu ((Set.Finite.mem_toFinset _).mpr h)).symm
  have hdisc_cofin : ∀ᶠ u in Filter.cofinite,
      Valued.v ((Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.trace ^ 2 -
        4 * (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det) = 1 :=
    Filter.eventually_cofinite.mpr
      ((New.finite_setOf_valued_val_ne_one (New.principalIdele
        (Units.mk0 ((2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val) (sub_ne_zero.mpr hreg)))).subset
        fun u hu ↦ by
          change Valued.v (algebraMap F (New.LocField u) ((2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val)) ≠ 1
          simpa [map_sub, map_pow, map_mul, map_ofNat, ← (htr_det u).1, ← (htr_det u).2] using hu)
  have hK_cofin : ∀ᶠ u in Filter.cofinite,
      Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ)) ∈ S.K'_F_loc u :=
    Filter.eventually_cofinite.mpr ((restricted_prod_K'_F S).1 (Q.D.diagEmb γ))
  have hO_cofin (ψ : (New.𝔸f F)ˣ →* ℂˣ)
      (hψ : ∀ᶠ u in Filter.cofinite, ∀ t : (New.LocField u)ˣ,
        Valued.v t.val = 1 → ψ (New.locIdele u t) = 1) :
      ∀ᶠ u in Filter.cofinite,
        let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
          (localDoubleCosetTestFn (ψ.comp (New.locIdele u)) (S.K'_F_loc u) (matF u)) γ_u = 1 := by
    refine (hbad_cofin.and (hK_cofin.and (hdisc_cofin.and hψ))).mono
      fun u ⟨hu, hKu_mem, hdisc, hψu⟩ ↦ ?_
    have hKu_eq := (S.unram_off_SL u (fun h ↦ hu (hs_bad_S h)) (fun h ↦ hu (hs_bad_ram u h))).1
    rw [hKu_eq, hmat_off u hu]
    exact localOrbitalSum_eq_one_of_unit_disc (ψ.comp (New.locIdele u)) hψu _ (hKu_eq ▸ hKu_mem) hdisc
  refine ⟨z, fun i ↦ ?_, fun a ↦ ⟨fun ha ↦ ?_, fun ⟨ha1, ha2⟩ ↦ ?_⟩⟩
  · have hsupp_i : (Function.mulSupport _).Finite := Filter.eventually_cofinite.mp <|
      hO_cofin (Q.ω * S.η ^ i.1) <| (hbad_cofin.and (New.eventually_unramified S.η S.η_open)).mono
        fun u ⟨hu, hηu⟩ t ht ↦ by simp [omega_unram_off_S Q (fun h ↦ hu (hs_bad_S h)) t ht, hηu t ht]
    have hsupp_0 : (Function.mulSupport _).Finite := Filter.eventually_cofinite.mp <|
      hO_cofin Q.ω <| hbad_cofin.mono fun u hu t ht ↦
        omega_unram_off_S Q (fun h ↦ hu (hs_bad_S h)) t ht
    have hsupp_η : (Function.mulSupport fun u : New.FinPlace F ↦
        ((S.η (New.locIdele u (z_loc u)) : ℂˣ) : ℂ)⁻¹ ^ i.1).Finite :=
      (Filter.eventually_cofinite.mp hz_cofin).subset fun u hu hzu ↦ hu (by simp [hzu])
    simp_rw [fun u ↦ hz_ord u i]
    rw [finprod_mul_distrib hsupp_η hsupp_0, finprod_eq_prod_of_mulSupport_subset _ (s := s_z) fun u hu ↦
      (Set.Finite.mem_toFinset _).mpr fun hzu ↦ hu (by simp [hzu])]
    congr 1; simp [z, map_prod, Units.coe_prod, Finset.prod_inv_distrib, Finset.prod_pow]
  · have hall : ∀ u : New.FinPlace F, _ := fun u ↦ hz_lhs u a fun w hw huniq ↦ by
      have hmem := ideleAt_mem_localNorm_of_adeleNorm_unique hp hdeg σ hσ_ord hw huniq ha
      simpa [map_mul, hz_at u] using hmem
    exact ⟨fun u w hw hw_fix ↦ (hall u).1 w hw hw_fix, fun u huS huR hinert ↦ (hall u).2 huS huR hinert⟩
  · refine New.mem_of_locIdele_mem
      (Subgroup.isClosed_of_isOpen _ (New.isOpen_range_finite_idele_norm F L)) fun u ↦ ?_
    obtain ⟨w, hw, t, ht⟩ := hz_rhs u a ⟨fun w hw hw_fix ↦ ha1 u w hw hw_fix, ha2 u⟩
    refine ⟨New.locIdele w t, ?_⟩
    rw [charTrivAux_adeleNorm_locIdele_at hw t, ht, ← hz_at u, ← map_mul]

/-- **Local `η`-twist extraction and local-norm criterion**: for regular `γ ∈ Q.Dˣ` whose
twisted orbital sum is nonzero at every place, assembles the canonical finite idele `z ∈ (𝔸_F^f)ˣ`
such that `∏ᶠ u, O_{γ, u}(φ_{u, i}) = (S.η z)⁻¹ ^ i * ∏ᶠ u, O_{γ, u}(φ_{u, 0})` and
`principalIdele a * z ∈ N((𝔸_L^f)ˣ)` iff `a * γ` is a local twisted norm at every `σ`-fixed place
and satisfies `2 p ∣ v_u(det(a * γ))` at every inert unramified place. -/
theorem localEtaFactor_main (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hw_v_q : w_v.q = v.q) (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (M : ℕ) (hM : S.r₀ ≤ M) (M_aux : New.FinPlace F → ℕ)
    (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u) (T : List (New.FinPlace F))
    (hT_split : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (hO_ne : ∀ u : New.FinPlace F, ∃ i : Fin p,
      let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
          (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u ≠ 0) :
    ∃ z : (New.𝔸f F)ˣ,
      (∀ i : Fin p,
        (∏ᶠ u : New.FinPlace F,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u)
              (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u) =
        ((S.η z : ℂˣ) : ℂ)⁻¹ ^ i.1 *
          ∏ᶠ u : New.FinPlace F,
            let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
            localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
              (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
                (heckeLocalMatF S q₀ M M_aux T g_T u)) γ_u) ∧
      ∀ a : Fˣ,
        let γ_a := Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ
        (New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
          (∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
            (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
            ∃ δ_w : GL (Fin 2) (New.LocField w),
              IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
                (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a)))) ∧
          (∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
            (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
            (2 * (p : ℤ)) ∣ (Valued.v
              (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ_a))).val.det).log)) := by
  classical
  let s_bad : Finset (New.FinPlace F) := insert q₀ (insert v (Q.S ∪ S.Ram_aux.toFinset ∪ T.toFinset))
  have hne_vq0 : v ≠ q₀ := fun h ↦ hq₀_S (h ▸ Q.v_mem_S)
  refine localEtaFactor_of_mat hp hdeg hσ_ord hw_v_q hw_v_uniq hx hS_split S M hM M_aux hM_aux
    (heckeLocalMatF S q₀ M M_aux T g_T) s_bad (by simp [s_bad])
    (fun _ h ↦ by simp [s_bad, h]) (fun _ h ↦ by simp [s_bad, h])
    (by simp [heckeLocalMatF, hne_vq0])
    (fun u huR ↦ by
      have huS : u ∉ Q.S := (S.Ram_aux_props u huR).1
      have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
      have huniq := (S.Ram_aux_props u huR).2.2.2.2.2.1
      have hne_uq0 : u ≠ q₀ := fun h ↦ by
        obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := h ▸ hq₀_split
        exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      simp [heckeLocalMatF, hne_uq0, huv, huR])
    (fun u huS huR hinert ↦ by
      have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
      obtain ⟨⟨w₀, hw₀, huniq⟩, _⟩ := inert_place_structure hp hdeg σ hσ_ord hinert
      have hne_uq0 : u ≠ q₀ := fun h ↦ by
        obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := h ▸ hq₀_split
        exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      have hnotT : u ∉ T := fun h ↦ by
        obtain ⟨_, _, w₁, w₂, hne, hw₁, hw₂⟩ := hT_split u h
        exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      simp [heckeLocalMatF, hne_uq0, huv, huR, hnotT])
    (fun u hu ↦ by
      simp only [s_bad, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hu
      simp [heckeLocalMatF, hu.1, hu.2.1, hu.2.2.1.2, hu.2.2.2])
    γ hreg hO_ne

end LocalEtaFactor
end Lib.HilbertGalois.BaseChange
