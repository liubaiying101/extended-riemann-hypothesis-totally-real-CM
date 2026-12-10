module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeBridgeDefs
public import Lib.HilbertGalois.Carayol.SplitPrimeBiquadraticBase
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCompletion
import Lib.HilbertGalois.BaseChange.CentralCharExtension
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedCyclicStep
import Lib.HilbertGalois.BaseChange.TotallyRealStepHelpers
import Lib.HilbertGalois.BaseChange.V0CyclicBaseChangeStep
import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
import Lib.HilbertGalois.Carayol.CarayolSplitPrimeBridge
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Carayol.SplitPrimeBiquadraticHelpers
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Zero-new-seam discharge of `SplitPrimeBiquadraticBridgeProp`

Proves `splitPrimeBiquadraticBridgeProp_proved : SplitPrimeBiquadraticBridgeProp` by strong
induction on `(localUnitChar Q.ω u).ker.index` using `U_{v₀}`-regularized ramified prime-degree
cyclic base change (`TotallyRealRamifiedCyclicStep` + `V0CyclicBaseChangeStep`) and
`exists_locally_conj_of_open_subgroups`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertGalois.BaseChange Lib.HilbertModularForms Lib.HilbertGalois.Rational
open scoped NumberField nonZeroDivisors Matrix Pointwise

namespace Lib.HilbertGalois.Carayol

section BiquadDischarge

private theorem exists_geom_rep_of_quatOrdinaryData_aux (hJL : QuaternionJLProp)
    (hCar : CarayolSplitPrimeShimuraProp) {ℓ : ℕ} [New.ThePrime ℓ]
    {F₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ New.Ω]
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (a_O d_O : New.FinPlace F₀ → O') :
    ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [NumberField.IsTotallyReal E]
      [Algebra F₀ E] [Algebra E New.Ω] [IsScalarTower F₀ E New.Ω],
      2 ≤ Module.finrank ℚ E → Even (Module.finrank ℚ E) →
      ∀ {u v₀ : New.FinPlace E}, (ℓ : 𝓞 E) ∈ u.asIdeal → (ℓ : 𝓞 E) ∈ v₀.asIdeal → u ≠ v₀ →
      ∀ (Q : QuatOrdinaryData ℓ E k O' ι u),
      (localUnitChar Q.ω u).ker.index ≤ n →
      v₀ ∈ Q.S → ∀ (r_v0 : ℕ), 0 < r_v0 → IsLocalLevelAt Q.D Q.K v₀ (Q.φ v₀) (locK1 v₀ r_v0) →
      ∀ (α_v0 : O'), IsUnit α_v0 → quatHeckeU Q.D v₀ (Q.φ v₀) Q.K Q.f_D = ι α_v0 • Q.f_D →
      (∀ w : New.FinPlace E, w ∉ Q.S → w.q = (w.below F₀).q →
        Q.a_T w = ι (a_O (w.below F₀)) ∧ (w.q : ℂ) * Q.a_S w = ι (d_O (w.below F₀))) →
      ∃ R : New.GalRep ℓ E (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
        ∀ w : New.FinPlace E, w ∉ Q.S → (ℓ : 𝓞 E) ∉ w.asIdeal → HasSiblingPlace w →
          w.q = (w.below F₀).q → ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, R g = 1) ∧
            ∀ σ : Gal(New.Ω/E), New.IsFrob A w.q σ⁻¹ →
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O (w.below F₀)) ∧
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O (w.below F₀)) := by
  classical
  have : Fact ℓ.Prime := inferInstance
  let fg (v : New.FinPlace F₀) : Finset (𝓞 F₀) := (IsNoetherian.noetherian v.asIdeal).choose
  have hfg (v : New.FinPlace F₀) : Submodule.span (𝓞 F₀) (fg v : Set (𝓞 F₀)) = v.asIdeal :=
    (IsNoetherian.noetherian v.asIdeal).choose_spec
  have : Countable (New.FinPlace F₀) := Function.Injective.countable (f := fg) fun v₁ v₂ h ↦
    IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hfg v₁, ← hfg v₂, h])
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι
    ((Set.countable_range a_O).union (Set.countable_range d_O))
  let : New.PadicIso ℓ := ιp
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ _ _ _ hdegE hevenE u v₀ hu hv₀ huv Q hm_le hv₀_S r_v0 hr_v0 hlev_v0 α_v0 hα_v0 hU_v0 hmatch
    by_cases hm1 : (localUnitChar Q.ω u).ker.index = 1
    · exact exists_geom_rep_of_unramified_quat hJL hCar hdegE hevenE hu hv₀ huv hk_odd hk3 hι j
        Q (localUnitChar_eq_one_of_ker_index_eq_one hm1) hmatch
    have hχ_open := localUnitChar_isOpen_ker u Q.ω_open
    have : Finite ((New.LocInt u)ˣ ⧸ (localUnitChar Q.ω u).ker) :=
      localUnitChar_ker_finiteIndex u (localUnitChar Q.ω u) hχ_open
    have hm_pos : 0 < (localUnitChar Q.ω u).ker.index := Nat.card_pos
    let m := (localUnitChar Q.ω u).ker.index; let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hχ_ne : localUnitChar Q.ω u ≠ 1 := fun h1 ↦
      hm1 (by rw [h1, MonoidHom.ker_one, Subgroup.index_top])
    obtain ⟨H, hH_open, hH_idx, hxH, hH_ram, hH_pow⟩ :=
      exists_local_index_prime_subgroup u (localUnitChar Q.ω u) hχ_open hχ_ne
        (New.uniformizer u) (New.v_uniformizer u) p hp (Subgroup.index_ker (localUnitChar Q.ω u) ▸ hp_dvd)
    have hH_pow' : ∀ z : (New.LocInt u)ˣ, Units.map (New.LocInt u).subtype.toMonoidHom z ∈ H →
        localUnitChar Q.ω u z ^ (m / p) = 1 := fun z hz ↦ by
      have h := hH_pow z hz; dsimp only [m]; rwa [← Subgroup.index_ker] at h
    have hN2pℓ : ((2 * p * ℓ : ℕ) : 𝓞 E) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hp.ne_zero) (Fact.out : ℓ.Prime).ne_zero)
    let T_tame : Finset (New.FinPlace E) :=
      (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hN2pℓ)).toFinset
    have h_tame_mem : ∀ w : New.FinPlace E,
        (2 : 𝓞 E) ∈ w.asIdeal ∨ (p : 𝓞 E) ∈ w.asIdeal ∨ (ℓ : 𝓞 E) ∈ w.asIdeal → w ∈ T_tame := by
      intro w hw
      refine (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hN2pℓ)).mem_toFinset.mpr
        (Ideal.dvd_span_singleton.mpr ?_)
      rcases hw with h2 | hp' | hℓ'
      · simpa [Nat.cast_mul, mul_assoc] using w.asIdeal.mul_mem_right ((p * ℓ : ℕ) : 𝓞 E) h2
      · simpa [Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using w.asIdeal.mul_mem_right ((2 * ℓ : ℕ) : 𝓞 E) hp'
      · simpa [Nat.cast_mul, mul_assoc] using w.asIdeal.mul_mem_left ((2 * p : ℕ) : 𝓞 E) hℓ'
    let P_E : New.FinPlace E → Polynomial ℂ :=
      carayolHeckePolySystem (fun w ↦ ι (a_O (w.below F₀))) (fun w ↦ ι (d_O (w.below F₀)) * (w.q : ℂ)⁻¹)
    have h_step (S_avoid : Finset (New.FinPlace E)) :
        ∃ (N : Subgroup Gal(New.Ω/E)) (ρ : N →* GL (Fin 2) (PadicAlgCl ℓ)),
          N.IsOpen ∧ N.Normal ∧ New.GaloisRep.Attached P_E ρ N.subtype ∧
          (∀ w : New.FinPlace E, w ∈ Q.S ∨ w ∈ S_avoid → w ≠ u →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A w → New.decompGroup Gal(New.Ω/E) A ≤ N) ∧
          (∀ w : New.FinPlace E, w ∉ Q.S → w ∈ S_avoid → (ℓ : 𝓞 E) ∉ w.asIdeal →
            w.q = (w.below F₀).q → ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
              (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, ∀ hm : g ∈ N, ρ ⟨g, hm⟩ = 1) ∧
              (∀ σ : Gal(New.Ω/E), New.IsFrob A w.q σ⁻¹ → ∀ hm : σ ∈ N,
                (ρ ⟨σ, hm⟩ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O (w.below F₀)) ∧
                (ρ ⟨σ, hm⟩ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O (w.below F₀)))) ∧
          ∃ (r₀ : New.FinPlace E) (A₀ : New.ClosurePlace),
            r₀ ∉ Q.S ∧ r₀ ∉ S_avoid ∧ r₀.q.Prime ∧ (ℓ : 𝓞 E) ∉ r₀.asIdeal ∧ New.IsPlaceOver A₀ r₀ ∧
            (∀ Hgal : Subgroup Gal(New.Ω/E), (New.inertiaGroup Gal(New.Ω/E) A₀ : Set Gal(New.Ω/E)) ⊆ Hgal →
              ∀ g : Gal(New.Ω/E), ∃ h ∈ Hgal, g * h ∈ N) := by
      obtain ⟨L, _, _, _, _, _, _, _, σ, w_u, hw_u, r₀, A₀, hdeg_L, hσ_ord, hw_u_q, hw_u_uniq,
          hnorm_eq, hr₀_Q, hr₀_tav, hr₀_pr, hA₀, hN_open, hN_norm, hS_split, hN_dec, hN_gen⟩ :=
        exists_totallyReal_ramified_cyclic_step u (New.uniformizer u) (New.v_uniformizer u)
          p hp H hH_open hH_idx hxH hH_ram Q.S (T_tame ∪ S_avoid) Q.v_mem_S
      have hr₀_tame : r₀ ∉ T_tame := fun h ↦ hr₀_tav (Finset.mem_union_left _ h)
      have hr₀_av : r₀ ∉ S_avoid := fun h ↦ hr₀_tav (Finset.mem_union_right _ h)
      obtain ⟨hw_v0_q, w₁₀, w₂₀, _, hw₁₀, _⟩ := hS_split v₀ (Or.inl hv₀_S) huv.symm
      have hwu_ne_w10 : w_u ≠ w₁₀ := fun h ↦ huv (hw_u.symm.trans (h ▸ hw₁₀))
      have hwu_ell : (ℓ : 𝓞 L) ∈ w_u.asIdeal := by
        simpa [New.FinPlace.below] using (hw_u.symm ▸ hu : (ℓ : 𝓞 E) ∈ (w_u.below E).asIdeal)
      have hw10_ell : (ℓ : 𝓞 L) ∈ w₁₀.asIdeal := by
        simpa [New.FinPlace.below] using (hw₁₀.symm ▸ hv₀ : (ℓ : 𝓞 E) ∈ (w₁₀.below E).asIdeal)
      have hS_tame : ∀ w : New.FinPlace E, (2 : 𝓞 E) ∈ w.asIdeal ∨ (p : 𝓞 E) ∈ w.asIdeal →
          w ∈ Q.S ∨ ∀ w' : New.FinPlace L, w'.below E = w → w'.asIdeal.ramificationIdx (𝓞 E) = 1 := by
        intro w hw
        by_cases hwu : w = u
        · exact Or.inl (hwu ▸ Q.v_mem_S)
        · right; intro w' hw'
          obtain ⟨_, w₁, w₂, hne₁₂, hw₁, hw₂⟩ := hS_split w
            (Or.inr (Finset.mem_union_left _ (h_tame_mem w (hw.elim .inl (fun h ↦ .inr (.inl h)))))) hwu
          have hmul := w'.ncard_mul_ramificationIdx_mul_inertiaDeg (K := E)
          rw [hw', hdeg_L] at hmul
          have hfin : ({w₀ : New.FinPlace L | w₀.below E = w}).Finite :=
            Set.finite_of_ncard_ne_zero fun h0 ↦ hp.ne_zero (by simpa [h0] using hmul.symm)
          have h2 : 2 ≤ ({w₀ : New.FinPlace L | w₀.below E = w}).ncard := by
            simpa [Set.ncard_pair hne₁₂] using Set.ncard_le_ncard
              (Set.insert_subset hw₁ (Set.singleton_subset_iff.mpr hw₂)) hfin
          have hdvd : ({w₀ : New.FinPlace L | w₀.below E = w}).ncard ∣ p :=
            ⟨w'.asIdeal.ramificationIdx (𝓞 E) * w'.asIdeal.inertiaDeg (𝓞 E), by linarith⟩
          have hnc : ({w₀ : New.FinPlace L | w₀.below E = w}).ncard = p :=
            (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
          rw [hnc] at hmul
          have hef : w'.asIdeal.ramificationIdx (𝓞 E) * w'.asIdeal.inertiaDeg (𝓞 E) = 1 :=
            Nat.mul_left_cancel hp.pos (by linarith)
          exact Nat.eq_one_of_mul_eq_one_right hef
      obtain ⟨Q_L, -, hω_L, hlev_L_v0, hU_L_v0, hQ_L_off, hQ_L_off_split⟩ :=
        v0_exists_cyclic_baseChange_quatOrdinaryData hk3 Q v₀ hv₀_S huv.symm r_v0 hr_v0 hlev_v0
          (ι α_v0) (hα_v0.map ι).ne_zero hU_v0 hp hdeg_L σ hσ_ord w_u hw_u hw_u_q hw_u_uniq
          (New.uniformizer u) (New.v_uniformizer u) (hnorm_eq ▸ hxH)
          (fun w' hw' hne' ↦ hS_split w' (Or.inl hw') hne') hS_tame w₁₀ hw₁₀
      have hw10_S : w₁₀ ∈ Q_L.S := by_contra fun h ↦ (hQ_L_off w₁₀ h).1 (hw₁₀ ▸ hv₀_S)
      have hidx_lt : (localUnitChar Q_L.ω w_u).ker.index < n := lt_of_lt_of_le
        (hω_L.symm ▸ localUnitChar_pullback_index_lt u hw_u hw_u_q Q.ω_open hp hp_dvd H hnorm_eq hH_pow') hm_le
      have hdeg_QL : 2 ≤ Module.finrank ℚ L := by
        rw [← Module.finrank_mul_finrank ℚ E L, hdeg_L]; exact le_trans hdegE (Nat.le_mul_of_pos_right _ hp.pos)
      have heven_QL : Even (Module.finrank ℚ L) := by
        rw [← Module.finrank_mul_finrank ℚ E L, hdeg_L]; exact hevenE.mul_right p
      let _ : Algebra F₀ L := Algebra.compHom L (algebraMap F₀ E)
      have _ : IsScalarTower F₀ E L := IsScalarTower.of_algebraMap_eq' rfl
      have _ : IsScalarTower F₀ L New.Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
        change algebraMap F₀ New.Ω x = algebraMap L New.Ω (algebraMap E L (algebraMap F₀ E x))
        rw [← IsScalarTower.algebraMap_apply E L New.Ω, ← IsScalarTower.algebraMap_apply F₀ E New.Ω]
      have hbb (w : New.FinPlace L) : (w.below E).below F₀ = w.below F₀ := below_below_eq w
      have hmatch_L : ∀ w : New.FinPlace L, w ∉ Q_L.S → w.q = (w.below F₀).q →
          Q_L.a_T w = ι (a_O (w.below F₀)) ∧ (w.q : ℂ) * Q_L.a_S w = ι (d_O (w.below F₀)) := fun w hw hwq ↦ by
        obtain ⟨hwE, hEF₀⟩ := q_eq_of_tower (E := E) hwq
        obtain ⟨hE_not, hTS⟩ := hQ_L_off w hw
        obtain ⟨hT_eq, hS_eq⟩ := hTS hwE
        obtain ⟨hT₀, hS₀⟩ := hmatch (w.below E) hE_not hEF₀
        rw [hbb w] at hT₀ hS₀
        exact ⟨hT_eq.trans hT₀, by rw [hwE, hS_eq]; exact hS₀⟩
      obtain ⟨R_L, hR_L_cont, hR_L_nd, hR_L_good⟩ :=
        ih ((localUnitChar Q_L.ω w_u).ker.index) hidx_lt L hdeg_QL heven_QL hwu_ell hw10_ell hwu_ne_w10
          Q_L le_rfl hw10_S r_v0 hr_v0 hlev_L_v0 α_v0 hα_v0 hU_L_v0 hmatch_L
      let N_L := (AlgEquiv.restrictScalarsHom E : Gal(New.Ω/L) →* Gal(New.Ω/E)).range
      have : N_L.Normal := hN_norm; have : Fact N_L.IsOpen := ⟨hN_open⟩
      let ρ_L : N_L →* GL (Fin 2) (PadicAlgCl ℓ) := R_L.comp (restrictScalarsEquiv E L).symm.toMonoidHom
      have hρ_L_att : New.GaloisRep.Attached P_E ρ_L N_L.subtype := by
        let _ : New.IsProGalois N_L L New.Ω :=
          { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv (restrictScalarsEquiv E L).symm fun _ _ ↦ rfl
            toCompactSpace := isCompact_iff_compactSpace.mp (N_L.isClosed_of_isOpen hN_open).isCompact
            isOpen_stabilizer := fun z ↦ (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/E)) z).preimage continuous_subtypeVal }
        have : IsClosed (N_L : Set Gal(New.Ω/E)) := N_L.isClosed_of_isOpen hN_open
        refine ⟨hR_L_cont.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl),
          hR_L_nd.comp _ (by rw [MonoidHom.range_eq_top.mpr (restrictScalarsEquiv E L).symm.surjective]; infer_instance),
          hN_open.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
        let D_L : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 L))
        have hD_L : D_L ≠ 0 := by simpa [D_L, Ideal.absNorm_eq_zero_iff] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 L)
        let S_bad : Finset (New.FinPlace E) := Q.S ∪ Q_L.S.image (·.below E)
        have h_most : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
            y.place ∉ S_bad ∧ (ℓ : 𝓞 E) ∉ y.place.asIdeal ∧ (D_L : 𝓞 E) ∉ y.place.asIdeal ∧
              New.inertiaGroup Gal(New.Ω/E) y.valuationSubring ≤ N_L :=
          New.eventually_mostFrobenii (S_bad.finite_toSet.eventually_cofinite_notMem.and
            ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and
              ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hD_L))).eventually_cofinite_notMem.and
                (New.finite_ramified hN_open)))) fun y ⟨hS, hℓ, hD, hI⟩ ↦
            ⟨hS, hℓ, fun hmem ↦ hD (Ideal.dvd_span_singleton.mpr hmem), hI _ y.isPlaceOver⟩
        filter_upwards [h_most] with y ⟨hyS, hyℓ, hyD, hyI⟩ x hx i
        have hdec := y.isPlaceOver.decompGroup_le y.isFrob_inv hN_open hyI (hx ▸ N_L.inv_mem x.prop)
        obtain ⟨w, hw, hw_below⟩ := y.isPlaceOver.exists_above (L := L)
        have hw_q : w.q = y.place.q := ((y.isPlaceOver.ramification_in_tower N_L hw).1 hdec).1
        have hw_ndiff : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 L) := fun hdvd ↦ hyD <| by
          have hm₀ : (D_L : 𝓞 L) ∈ w.asIdeal := Ideal.dvd_iff_le.mp hdvd (Ideal.absNorm_mem _)
          rw [← hw_below]; simpa [New.FinPlace.below] using hm₀
        have hw_sib : HasSiblingPlace w :=
          hasSiblingPlace_of_prime_q_unramified hdeg_QL (hw_q ▸ y.prime_q)
            (not_mem_sq_of_not_dvd_different_biquad (hw_q ▸ y.prime_q) hw_ndiff)
        have hw_S : w ∉ Q_L.S := fun hmem ↦ hyS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hmem, hw_below⟩))
        have hw_ell : (ℓ : 𝓞 L) ∉ w.asIdeal := fun hmem ↦ hyℓ <| by
          rw [← hw_below]; simpa [New.FinPlace.below] using hmem
        have hw_q_F0 : w.q = (w.below F₀).q := q_eq_below_of_prime (hw_q ▸ y.prime_q)
        obtain ⟨htr, hdet⟩ := (hR_L_good w hw_S hw_ell hw_sib hw_q_F0 y.valuationSubring hw).2
          ((restrictScalarsEquiv E L).symm x) (by change New.IsFrob _ _ x.val⁻¹; rw [hw_q, show x.val = y.frob from hx]; exact y.isFrob_inv)
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        have htr' : (R_L ((restrictScalarsEquiv E L).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
            New.ιℓ (ι (a_O (y.place.below F₀))) := by
          rw [htr, ← hbb w, hw_below, hιp _ (Or.inl ⟨_, rfl⟩)]
        have hdet' : (R_L ((restrictScalarsEquiv E L).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
            New.ιℓ ((y.place.q : ℂ) * (ι (d_O (y.place.below F₀)) * (y.place.q : ℂ)⁻¹)) := by
          have hq0 : (y.place.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr y.prime_q.ne_zero
          rw [hdet, ← hbb w, hw_below, mul_left_comm, mul_inv_cancel₀ hq0, mul_one, hιp _ (Or.inr ⟨_, rfl⟩)]
        change ‖((R_L ((restrictScalarsEquiv E L).symm x)).val.charpoly - (P_E y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
        rw [matrix_fin2_charpoly_eq, htr', hdet']; dsimp [P_E, carayolHeckePolySystem]
        rw [carayolHeckePoly_map, carayolHeckePoly]; simp [map_mul, map_natCast]; exact hη.le
      refine ⟨N_L, ρ_L, hN_open, hN_norm, hρ_L_att,
        fun w hw hwu A hA ↦ hN_dec w (by rcases hw with h | h <;> simp [h]) hwu A hA,
        fun w hwQ hwav hw_ell hw_qF0 A hA ↦ ?_, r₀, A₀, hr₀_Q, hr₀_av, hr₀_pr,
        fun hmem ↦ hr₀_tame (h_tame_mem r₀ (.inr (.inr hmem))), hA₀, hN_gen⟩
      have hwu : w ≠ u := fun h ↦ hwQ (h ▸ Q.v_mem_S)
      obtain ⟨w_L, hw_L, hw_L_below⟩ := hA.exists_above (L := L)
      obtain ⟨hw_q_fn, w₁, w₂, hne₁₂, hw₁_b, hw₂_b⟩ := hS_split w (by simp [hwav]) hwu
      have hw_L_q : w_L.q = w.q := hw_q_fn w_L hw_L_below
      have hw_L_S : w_L ∉ Q_L.S := hQ_L_off_split w_L (hw_L_below ▸ hwQ)
        ⟨w₁, w₂, hne₁₂, hw_L_below.symm ▸ hw₁_b, hw_L_below.symm ▸ hw₂_b⟩
      have hw_L_ell : (ℓ : 𝓞 L) ∉ w_L.asIdeal := fun hmem ↦ hw_ell <| by
        rw [← hw_L_below]; simpa [New.FinPlace.below] using hmem
      obtain ⟨q_p, -, -, hpw, hp_prime, -⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
      obtain ⟨w', hw'_ne, hw'_b⟩ : ∃ w' : New.FinPlace L, w' ≠ w_L ∧ w'.below E = w := by
        by_cases h : w_L = w₁ <;> [exact ⟨w₂, h ▸ hne₁₂.symm, hw₂_b⟩; exact ⟨w₁, Ne.symm h, hw₁_b⟩]
      have hpw_L : (q_p : 𝓞 L) ∈ w_L.asIdeal := by
        simpa [New.FinPlace.below] using (hw_L_below.symm ▸ hpw : (q_p : 𝓞 E) ∈ (w_L.below E).asIdeal)
      have hpw' : (q_p : 𝓞 L) ∈ w'.asIdeal := by
        simpa [New.FinPlace.below] using (hw'_b.symm ▸ hpw : (q_p : 𝓞 E) ∈ (w'.below E).asIdeal)
      have hw_L_sib : HasSiblingPlace w_L := hasSiblingPlace_of_ne_prime hp_prime hw'_ne hpw_L hpw'
      have hw_L_qF0 : w_L.q = (w_L.below F₀).q := by
        rw [hw_L_q, hw_qF0, ← hbb w_L, hw_L_below]
      have hgood := hR_L_good w_L hw_L_S hw_L_ell hw_L_sib hw_L_qF0 A hw_L
      refine ⟨fun g hg hm ↦ ?_, fun σ hσ hm ↦ ?_⟩
      · simpa [ρ_L] using hgood.1 ((restrictScalarsEquiv E L).symm ⟨g, hm⟩) hg
      · obtain ⟨htr, hdet⟩ := hgood.2 ((restrictScalarsEquiv E L).symm ⟨σ, hm⟩)
          (by change New.IsFrob A w_L.q σ⁻¹; rwa [hw_L_q])
        rw [← hbb w_L, hw_L_below] at htr hdet
        exact ⟨htr, hdet⟩
    obtain ⟨N₀, ρ₀, -, hN₀_norm, hρ₀, -, -, r₀, A₀, hr₀_Q, -, hr₀_pr, hr₀_ell, hA₀, h_gen⟩ := h_step ∅
    let S_fin (T : ℕ) : Finset (New.FinPlace E) :=
      ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_pos T).ne'))).subset
        (show {v : New.FinPlace E | v.q ≤ T} ⊆ {v : New.FinPlace E | v.asIdeal ∣ Ideal.span {(T.factorial : 𝓞 E)}} from fun v hv ↦ by
          obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (by simp [New.FinPlace.q, Ideal.absNorm_eq_zero_iff, v.ne_bot])) hv
          exact Ideal.dvd_span_singleton.mpr (by rw [hm, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)))).toFinset ∪ {r₀}
    have hmem_S (T : ℕ) (w : New.FinPlace E) (hw : w.q ≤ T) : w ∈ S_fin T := by simp [S_fin, hw]
    have hr₀_S (T : ℕ) : r₀ ∈ S_fin T := by simp [S_fin]
    choose N ρ hN_open hN_norm hρ hN_dec hN_good _ using fun T : ℕ ↦ h_step (S_fin T)
    obtain ⟨R, hR_cont, hR_nd, Q_conj, hQ_conj⟩ := exists_locally_conj_of_open_subgroups hρ₀ hρ h_gen
      (fun s hs c T ↦ by
        let hs' := New.IsFrob.conj hs c
        have hr₀u : r₀ ≠ u := fun h ↦ hr₀_Q (h ▸ Q.v_mem_S)
        have hm := hN_dec T r₀ (Or.inr (hr₀_S T)) hr₀u (c • A₀) (hA₀.smul c) hs'.1
        exact ⟨hm, (hN_good T r₀ hr₀_Q (hr₀_S T) hr₀_ell (q_eq_below_of_prime hr₀_pr) (c • A₀) (hA₀.smul c)).1 _ hs' hm⟩)
    refine ⟨R, hR_cont, hR_nd, fun w hwQ hw_ell _ hw_qF0 A hA ↦ ?_⟩
    have hwu : w ≠ u := fun h ↦ hwQ (h ▸ Q.v_mem_S)
    have hdec := hN_dec w.q w (Or.inr (hmem_S w.q w le_rfl)) hwu A hA
    have hgood := hN_good w.q w hwQ (hmem_S w.q w le_rfl) hw_ell hw_qF0 A hA
    refine ⟨fun g hg ↦ ?_, fun σ hσ ↦ ?_⟩
    · have hm : g ∈ N w.q := hdec hg.1
      rw [hQ_conj w.q ⟨g, hm⟩, hgood.1 g hg hm, mul_one, mul_inv_cancel]
    · have hm : σ ∈ N w.q := inv_mem_iff.mp (hdec hσ.1)
      obtain ⟨htr, hdet⟩ := hgood.2 σ hσ hm
      rw [show (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
          (Q_conj w.q).val * (ρ w.q ⟨σ, hm⟩).val * ((Q_conj w.q)⁻¹).val from
        congrArg Units.val (hQ_conj w.q ⟨σ, hm⟩)]
      refine ⟨?_, ?_⟩
      · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul]
        exact htr
      · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
        exact hdet

private lemma below_id {F : Type} [Field F] [NumberField F] (w : New.FinPlace F) :
    w.below F = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    change RingOfIntegers.mapRingHom (RingHom.id F) x ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [show RingOfIntegers.mapRingHom (RingHom.id F) x = x from Subtype.ext rfl])

/-- Direct zero-new-seam even-degree two-place realization under `CarayolSplitPrimeShimuraProp`
(no `SphericalAtUQuatCongruenceProp` needed). -/
theorem exists_geom_rep_even_two_places_splitPrime_proved (hJL : QuaternionJLProp)
    (hCar : CarayolSplitPrimeShimuraProp) {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {u v₀ : New.FinPlace F} (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal) (huv : u ≠ v₀)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) := by
  have : Fact ℓ.Prime := inferInstance
  obtain ⟨Q, -, hv₀_S, ⟨r_v0, hr_v0, hlev_v0⟩, hU_v0, hS_iff, h_coeff⟩ :=
    quatOrdinaryData_of_cuspForm_two hJL hdeg heven hk_odd hk3 h𝔫 hι hf hf0 ha hα hαu u v₀ hu hv₀
  let a_O : New.FinPlace F → O' := a
  let d_O : New.FinPlace F → O' := fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  have hmatch : ∀ w : New.FinPlace F, w ∉ Q.S → w.q = (w.below F).q →
      Q.a_T w = ι (a_O (w.below F)) ∧ (w.q : ℂ) * Q.a_S w = ι (d_O (w.below F)) := by
    intro w hw _
    obtain ⟨hT, hS⟩ := h_coeff w hw
    refine ⟨by simpa [a_O, below_id w] using hT, ?_⟩
    rw [below_id w, hS]; dsimp [d_O]; rw [map_mul, map_pow, map_natCast, ← New.FinPlace.q, mul_left_comm, ← pow_succ']
    rw [show k - 2 + 1 = k - 1 by omega]
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ :=
    exists_geom_rep_of_quatOrdinaryData_aux hJL hCar hk_odd hk3 hι j a_O d_O
      (localUnitChar Q.ω u).ker.index F hdeg heven hu hv₀ huv Q le_rfl hv₀_S r_v0 hr_v0 hlev_v0
      (α v₀) (hαu v₀ hv₀) hU_v0 hmatch
  refine ⟨R, hR_cont, hR_nd, fun v hndvd hv_ell hv_sib A hA ↦ ?_⟩
  have hvS : v ∉ Q.S := (hS_iff v).mpr hndvd
  simpa [a_O, d_O, below_id v] using hR_good v hvS hv_ell hv_sib (by rw [below_id v]) A hA

/-- Zero-new-seam proof of `SplitPrimeBiquadraticBridgeProp`. -/
theorem splitPrimeBiquadraticBridgeProp_proved : SplitPrimeBiquadraticBridgeProp :=
  fun hJL hCar _ ↦ exists_geom_rep_even_two_places_splitPrime_proved hJL hCar

/-- **Zero-new-seam Split-Prime Main Bridge Theorem (`G-#2` + `G-#3a_splitPrime` → `G-#3b`)**:
eliminates `SphericalAtUQuatCongruenceProp` and `SplitPrimeBiquadraticBridgeProp` completely. -/
theorem hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_proved (hJL : QuaternionJLProp)
    (hCar : CarayolSplitPrimeShimuraProp) : HilbertGalRepExistenceProp :=
  hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_of_twoPlace hJL
    (@exists_geom_rep_even_two_places_splitPrime_proved hJL hCar)

end BiquadDischarge

end Lib.HilbertGalois.Carayol
