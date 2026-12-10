module

public import Lib.HilbertGalois.Carayol.CarayolTangentLwQuotAux

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

noncomputable def carayolLwQuotEquiv (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane)
    (L : Submodule ℤ (carayolTangentSpace F)) [New.IsFullRankLattice L]
    (hL_cm : ∀ c : 𝓞 (cmCompositum F d), ∀ u ∈ L,
      carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u ∈ L)
    (wE : New.FinPlace (cmCompositum F d)) :
    letI : Module (𝓞 (cmCompositum F d)) (carayolTangentSpace F) :=
      Module.compHom (carayolTangentSpace F) (carayolFcm (τ₀ := τ₀) (d := d) z)
    let L_O := carayolLOSub τ₀ d z L hL_cm
    let L_w := carayolLwSub τ₀ d z L hL_cm wE
    (L_w ⧸ L_O.comap L_w.subtype) ≃+
      (Fin 4 → (𝓞 (cmCompositum F d) ⧸ wE.asIdeal)) := by
  let E := cmCompositum F d
  let Fcm := carayolFcm (τ₀ := τ₀) (d := d) z
  let Fcm_E := carayolFcmE τ₀ d
  letI : Module (𝓞 E) (carayolTangentSpace F) := Module.compHom (carayolTangentSpace F) Fcm
  letI : Module E (carayolTangentSpace F) := Module.compHom (carayolTangentSpace F) Fcm_E
  have hFcm_coe (a : 𝓞 E) : Fcm a = Fcm_E (a : E) := carayolFcm_coe τ₀ d z a
  have h_smul_E_ne_zero {c : E} (hc : c ≠ 0) {u : carayolTangentSpace F} (hcu : c • u = 0) :
      u = 0 := carayolFcmE_smul_ne_zero τ₀ d hc hcu
  let L_O := carayolLOSub τ₀ d z L hL_cm
  let R_w := Localization.AtPrime wE.asIdeal
  have hwE_max : wE.asIdeal.IsMaximal := wE.isMaximal
  have _ : IsDiscreteValuationRing R_w :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 E) wE.ne_bot R_w
  let toE : R_w →+* E := carayolRwToE (F := F) d wE
  have h_toE_inj : Function.Injective toE := carayolRwToE_injective (F := F) d wE
  letI : Module R_w (carayolTangentSpace F) :=
    Module.compHom (carayolTangentSpace F) (Fcm_E.comp toE)
  have h_tower_ORw : IsScalarTower (𝓞 E) R_w (carayolTangentSpace F) :=
    ⟨fun a r u ↦ by
      rw [Algebra.smul_def]
      change Fcm_E (toE (algebraMap (𝓞 E) R_w a * r)) u = Fcm a (Fcm_E (toE r) u)
      rw [hFcm_coe, map_mul, carayolRwToE_algebraMap, map_mul]; rfl⟩
  have h_smul_Rw (r : R_w) (u : carayolTangentSpace F) : r • u = (toE r) • u := rfl
  let M_O : Submodule R_w (carayolTangentSpace F) :=
    Submodule.span R_w (L_O : Set (carayolTangentSpace F))
  obtain ⟨h_M_O_fg, h_M_O_free, hm_eq_4⟩ := carayol_finrank_MO_eq_four τ₀ d z L hL_cm wE
  letI := h_M_O_fg
  letI := h_M_O_free
  let modMO : Module R_w M_O := inferInstance
  letI : SMul R_w M_O := modMO.toSMul
  letI : HSMul R_w M_O M_O := @instHSMul R_w M_O modMO.toSMul
  let bM := Module.finBasis R_w M_O
  let m_w := IsLocalRing.maximalIdeal R_w
  let ϖ : R_w := Submodule.IsPrincipal.generator m_w
  have hm_w_span : m_w = Ideal.span {ϖ} := (Submodule.IsPrincipal.span_singleton_generator m_w).symm
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    have hm_bot : m_w = ⊥ := by rw [hm_w_span, h0, Ideal.span_singleton_zero]
    exact IsDiscreteValuationRing.not_isField R_w
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hm_bot)
  have h_toE_ϖ_ne : toE ϖ ≠ 0 := (map_ne_zero_iff toE h_toE_inj).mpr hϖ_ne
  let L_w := carayolLwSub τ₀ d z L hL_cm wE
  let M_w : Submodule R_w (carayolTangentSpace F) :=
    { carrier := { u | ϖ • u ∈ M_O }
      zero_mem' := by change ϖ • (0 : carayolTangentSpace F) ∈ M_O; rw [smul_zero]; exact M_O.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        change ϖ • (a + b) ∈ M_O; rw [smul_add]; exact M_O.add_mem ha hb
      smul_mem' := fun r {a} ha ↦ by
        change ϖ • (r • a) ∈ M_O
        rw [smul_smul, mul_comm ϖ r, ← smul_smul]
        exact M_O.smul_mem r ha }
  have h_LO_le_MO : (L_O : Set (carayolTangentSpace F)) ≤ (M_O : Set (carayolTangentSpace F)) :=
    fun u hu ↦ Submodule.subset_span hu
  have h_act_ORw (c : 𝓞 E) (x : carayolTangentSpace F) :
      (algebraMap (𝓞 E) R_w c) • x = c • x := by
    rw [← mul_one (algebraMap (𝓞 E) R_w c), ← Algebra.smul_def, h_tower_ORw.smul_assoc, one_smul]
  have h_Lw_le_Mw : (L_w : Set (carayolTangentSpace F)) ≤ (M_w : Set (carayolTangentSpace F)) := by
    intro u hu
    have h_mem_MO : ∀ x ∈ Ideal.map (algebraMap (𝓞 E) R_w) wE.asIdeal, x • u ∈ M_O := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        change algebraMap (𝓞 E) R_w a • u ∈ M_O
        rw [h_act_ORw]
        exact h_LO_le_MO (hu a ha)
      | zero => rw [zero_smul]; exact M_O.zero_mem
      | add y z _ _ hy hz => rw [add_smul]; exact M_O.add_mem hy hz
      | smul r y _ hy => rw [smul_eq_mul, mul_smul]; exact M_O.smul_mem r hy
    exact h_mem_MO ϖ ((IsLocalization.AtPrime.map_eq_maximalIdeal wE.asIdeal R_w).symm ▸
      Submodule.IsPrincipal.generator_mem m_w)
  have h_clear_denom (x : carayolTangentSpace F) (hx : x ∈ M_O) :
      ∃ s ∈ wE.asIdeal.primeCompl, s • x ∈ L_O := by
    induction hx using Submodule.span_induction with
    | mem u hu => exact ⟨1, wE.asIdeal.primeCompl.one_mem, by simpa using hu⟩
    | zero => exact ⟨1, wE.asIdeal.primeCompl.one_mem, by rw [smul_zero]; exact L_O.zero_mem⟩
    | add u v _ _ hu hv =>
      obtain ⟨s₁, hs₁, hu₁⟩ := hu
      obtain ⟨s₂, hs₂, hv₂⟩ := hv
      refine ⟨s₁ * s₂, wE.asIdeal.primeCompl.mul_mem hs₁ hs₂, ?_⟩
      rw [smul_add, show (s₁ * s₂) • u = s₂ • (s₁ • u) from by rw [mul_comm, mul_smul], mul_smul]
      exact L_O.add_mem (L_O.smul_mem s₂ hu₁) (L_O.smul_mem s₁ hv₂)
    | smul r u _ hu =>
      obtain ⟨s₀, hs₀, hu₀⟩ := hu
      obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective wE.asIdeal.primeCompl r
      refine ⟨s₀ * t.1, wE.asIdeal.primeCompl.mul_mem hs₀ t.2, ?_⟩
      have h_eq : (s₀ * t.1) • (IsLocalization.mk' R_w a t • u) = a • (s₀ • u) := by
        have hmk : IsLocalization.mk' R_w a t * algebraMap (𝓞 E) R_w t.1 =
            algebraMap (𝓞 E) R_w a :=
          h_toE_inj (by
            have h_spec : (a : E) = (t.1 : E) * toE (IsLocalization.mk' R_w a t) := by
              dsimp only [toE, carayolRwToE]
              exact (IsLocalization.lift_mk'_spec (S := R_w) (g := algebraMap (𝓞 E) E) _ a
                (IsLocalization.lift _ (IsLocalization.mk' R_w a t)) t).mp rfl
            rw [map_mul, carayolRwToE_algebraMap, carayolRwToE_algebraMap, mul_comm, ← h_spec])
        rw [mul_smul, show t.1 • (IsLocalization.mk' R_w a t • u) =
            (IsLocalization.mk' R_w a t * algebraMap (𝓞 E) R_w t.1) • u from by
          rw [mul_comm, mul_smul, ← h_act_ORw], hmk, h_act_ORw,
          smul_smul, mul_comm s₀ a, ← smul_smul]
      rw [h_eq]
      exact L_O.smul_mem a hu₀
  let L_O_in : Submodule (𝓞 E) L_w := L_O.comap L_w.subtype
  let M_O_in : Submodule R_w M_w := M_O.comap M_w.subtype
  have h_quot_equiv : (L_w ⧸ L_O_in) ≃+ (M_w ⧸ M_O_in) := by
    let φ : L_w →+ (M_w ⧸ M_O_in) :=
      { toFun := fun u ↦ Submodule.Quotient.mk ⟨u.1, h_Lw_le_Mw u.2⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have h_cop_wE (s : 𝓞 E) (hs : s ∈ wE.asIdeal.primeCompl) :
        ∃ r : 𝓞 E, ∃ a ∈ wE.asIdeal, r * s + a = 1 := by
      have hsup : wE.asIdeal ⊔ Ideal.span {s} = ⊤ := by
        by_contra hne
        have heq := hwE_max.eq_of_le hne le_sup_left
        exact hs (heq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
      have h1 : (1 : 𝓞 E) ∈ wE.asIdeal ⊔ Ideal.span {s} := hsup.symm ▸ Submodule.mem_top
      obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp h1
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨r, a, ha, by rw [mul_comm, add_comm, hay]⟩
    have hker : φ.ker = L_O_in.toAddSubgroup := by
      ext ⟨u, hu⟩
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
      change Submodule.Quotient.mk (⟨u, h_Lw_le_Mw hu⟩ : M_w) = 0 ↔ u ∈ L_O
      rw [Submodule.Quotient.mk_eq_zero]
      change u ∈ M_O ↔ u ∈ L_O
      constructor
      · intro huM
        obtain ⟨s, hs, hsu⟩ := h_clear_denom u huM
        obtain ⟨r, a, ha, h1⟩ := h_cop_wE s hs
        have h_eq : u = r • (s • u) + a • u := by
          rw [smul_smul, ← add_smul, h1, one_smul]
        rw [h_eq]
        exact L_O.add_mem (L_O.smul_mem r hsu) (hu a ha)
      · intro huL; exact h_LO_le_MO huL
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective (p := M_O_in) x
      have hw_mem (a : 𝓞 E) (ha : a ∈ wE.asIdeal) : a • v ∈ M_O := by
        have ha_m : algebraMap (𝓞 E) R_w a ∈ m_w := by
          rw [show m_w = Ideal.map (algebraMap (𝓞 E) R_w) wE.asIdeal from
            (IsLocalization.AtPrime.map_eq_maximalIdeal wE.asIdeal R_w).symm]
          exact Ideal.mem_map_of_mem _ ha
        rw [hm_w_span] at ha_m
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha_m
        have h1 : a • v = r • (ϖ • v) := by
          rw [← h_act_ORw, hr, mul_comm, mul_smul]
        rw [h1]
        exact M_O.smul_mem r hv
      obtain ⟨g, hg⟩ := IsNoetherian.noetherian wE.asIdeal
      have hfin : ∀ i : g, ∃ s ∈ wE.asIdeal.primeCompl, s • ((i.1 : 𝓞 E) • v) ∈ L_O :=
        fun i ↦ h_clear_denom _ (hw_mem i.1 (hg ▸ Ideal.subset_span i.2))
      choose si hsi_compl hsi_mem using hfin
      let s₀ : 𝓞 E := ∏ i : g, si i
      have hs₀_compl : s₀ ∈ wE.asIdeal.primeCompl :=
        Submonoid.prod_mem wE.asIdeal.primeCompl fun i _ ↦ hsi_compl i
      have hs₀v : s₀ • v ∈ L_w := by
        intro a ha
        rw [← hg] at ha
        change a • (s₀ • v) ∈ L_O
        induction ha using Submodule.span_induction with
        | mem b hb =>
          let i : g := ⟨b, hb⟩
          have hdvd : si i ∣ s₀ := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          obtain ⟨t, ht⟩ := hdvd
          have h_eq : b • (s₀ • v) = t • (si i • (b • v)) := by
            rw [smul_smul, ht, show b * (si i * t) = t * (si i * b) from by ring, mul_smul, mul_smul]
          rw [h_eq]
          exact L_O.smul_mem t (hsi_mem i)
        | zero => rw [zero_smul]; exact L_O.zero_mem
        | add a₁ a₂ _ _ ha₁ ha₂ => rw [add_smul]; exact L_O.add_mem ha₁ ha₂
        | smul r a _ ha =>
          rw [smul_eq_mul, mul_smul]
          exact L_O.smul_mem r ha
      obtain ⟨r, a, ha, h1⟩ := h_cop_wE s₀ hs₀_compl
      refine ⟨⟨r • (s₀ • v), L_w.smul_mem r hs₀v⟩, ?_⟩
      change Submodule.Quotient.mk (⟨r • (s₀ • v), _⟩ : M_w) = Submodule.Quotient.mk ⟨v, hv⟩
      rw [Submodule.Quotient.eq]
      change r • (s₀ • v) - v ∈ M_O
      have hdiff : r • (s₀ • v) - v = -(a • v) := by
        have h_sum : r • (s₀ • v) + a • v = v := by
          rw [← mul_smul, ← add_smul, h1, one_smul]
        calc r • (s₀ • v) - v
            = r • (s₀ • v) - (r • (s₀ • v) + a • v) := by rw [h_sum]
          _ = -(a • v) := by abel
      rw [hdiff]
      exact M_O.neg_mem (hw_mem a ha)
    exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have h_Mw_equiv : (M_w ⧸ M_O_in) ≃+ (Fin 4 → (R_w ⧸ m_w)) := by
    let ψ₁ : M_w →ₗ[R_w] M_O :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨ϖ • u, hu⟩
        map_add' := fun ⟨u₁, _⟩ ⟨u₂, _⟩ ↦ Subtype.ext (smul_add ϖ u₁ u₂)
        map_smul' := fun r ⟨u, _⟩ ↦ Subtype.ext (by
          change ϖ • (r • u) = r • (ϖ • u)
          rw [smul_smul, mul_comm ϖ r, ← smul_smul]) }
    have hψ₁_bij : Function.Bijective ψ₁ := by
      constructor
      · intro ⟨u₁, _⟩ ⟨u₂, _⟩ h
        have h0 : ϖ • (u₁ - u₂) = 0 := by
          rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h
        rw [h_smul_Rw] at h0
        exact Subtype.ext (sub_eq_zero.mp (h_smul_E_ne_zero h_toE_ϖ_ne h0))
      · intro ⟨x, hx⟩
        refine ⟨⟨(toE ϖ)⁻¹ • x, ?_⟩, Subtype.ext ?_⟩
        · change ϖ • ((toE ϖ)⁻¹ • x) ∈ M_O
          rw [h_smul_Rw, smul_smul, mul_inv_cancel₀ h_toE_ϖ_ne, one_smul]
          exact hx
        · change ϖ • ((toE ϖ)⁻¹ • x) = x
          rw [h_smul_Rw, smul_smul, mul_inv_cancel₀ h_toE_ϖ_ne, one_smul]
    let e₁ : M_w ≃ₗ[R_w] M_O := LinearEquiv.ofBijective ψ₁ hψ₁_bij
    let bM₄ : Module.Basis (Fin 4) R_w M_O := bM.reindex (finCongr hm_eq_4)
    let ψ₂ : M_O →ₗ[R_w] (Fin 4 → R_w ⧸ m_w) :=
      { toFun := fun x i ↦ Ideal.Quotient.mk m_w (bM₄.repr x i)
        map_add' := fun x y ↦ by ext i; simp [map_add]
        map_smul' := fun r x ↦ by ext i; simp [map_smul]; rfl }
    have hψ₂_surj : Function.Surjective ψ₂ := by
      intro f
      choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (f i)
      refine ⟨bM₄.equivFun.symm r, ?_⟩
      ext i
      change Ideal.Quotient.mk m_w (bM₄.equivFun (bM₄.equivFun.symm r) i) = f i
      rw [bM₄.equivFun.apply_symm_apply, hr i]
    have hψ₂_ker : LinearMap.ker ψ₂ = M_O_in.map e₁.toLinearMap := by
      ext x
      simp only [LinearMap.mem_ker, ψ₂, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
        Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe, M_O_in]
      constructor
      · intro hx
        have hx' : ∀ i, ∃ r : R_w, bM₄.repr x i = ϖ * r := fun i ↦
          Ideal.mem_span_singleton.mp (hm_w_span ▸ Ideal.Quotient.eq_zero_iff_mem.mp (hx i))
        choose r hr using hx'
        refine ⟨⟨∑ i, r i • (bM₄ i : carayolTangentSpace F), ?_⟩, ?_, Subtype.ext ?_⟩
        · change ϖ • (∑ i, r i • (bM₄ i : carayolTangentSpace F)) ∈ M_O
          rw [Finset.smul_sum]
          refine M_O.sum_mem fun i _ ↦ ?_
          have h_eq : ϖ • (r i • (bM₄ i : carayolTangentSpace F)) =
              (ϖ * r i) • (bM₄ i : carayolTangentSpace F) := by
            rw [smul_smul]
          rw [h_eq, ← hr i]
          exact M_O.smul_mem _ (bM₄ i).2
        · change ∑ i, r i • (bM₄ i : carayolTangentSpace F) ∈ M_O
          exact M_O.sum_mem fun i _ ↦ M_O.smul_mem _ (bM₄ i).2
        · change ϖ • ∑ i, r i • (bM₄ i : carayolTangentSpace F) = x.1
          rw [Finset.smul_sum]
          have h_sum : ∑ i, ϖ • (r i • (bM₄ i : carayolTangentSpace F)) =
              ∑ i, (bM₄.repr x i) • (bM₄ i : carayolTangentSpace F) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_smul, ← hr i]
          rw [h_sum]
          have hrep := congrArg Subtype.val (bM₄.sum_repr x)
          rw [Submodule.coe_sum] at hrep
          exact hrep
      · rintro ⟨⟨y, hy⟩, hyM, rfl⟩ i
        have hy_eq : ψ₁ ⟨y, hy⟩ = ϖ • (⟨y, hyM⟩ : M_O) := Subtype.ext rfl
        change Ideal.Quotient.mk m_w (bM₄.repr (ψ₁ ⟨y, hy⟩) i) = 0
        rw [hy_eq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          Ideal.Quotient.eq_zero_iff_mem, hm_w_span]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ϖ)
    let e_quot := (Submodule.quotEquivOfEq _ _ hψ₂_ker.symm).trans
      (ψ₂.quotKerEquivOfSurjective hψ₂_surj)
    let e_left : (M_w ⧸ M_O_in) ≃ₗ[R_w] (M_O ⧸ M_O_in.map e₁.toLinearMap) :=
      Submodule.Quotient.equiv M_O_in (M_O_in.map e₁.toLinearMap) e₁ rfl
    exact (e_left.trans e_quot).toAddEquiv
  let h_res_equiv : (R_w ⧸ m_w) ≃+* (𝓞 E ⧸ wE.asIdeal) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal wE.asIdeal R_w).symm
  exact h_quot_equiv.trans (h_Mw_equiv.trans (AddEquiv.piCongrRight fun _ ↦ h_res_equiv.toAddEquiv))

end Lib.HilbertGalois.Carayol
