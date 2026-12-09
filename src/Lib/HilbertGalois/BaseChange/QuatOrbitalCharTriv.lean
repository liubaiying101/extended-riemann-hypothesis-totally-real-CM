module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Sheaves.Presheaf

/-! # Local compactness, split/inert place structure, and central-character triviality -/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
  AdicCompletionExtension ValuativeRel

namespace Lib.HilbertGalois.BaseChange

section CharTriv

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `Q.ω` is unramified at every place `u ∉ Q.S` (since `Q.f_D ≠ 0` is `GL₂(𝓞_u)`-invariant). -/
theorem omega_unram_off_S {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v) {u : New.FinPlace F}
    (hu : u ∉ Q.S) (z : (New.LocField u)ˣ) (hz : Valued.v z.val = 1) :
    Q.ω (New.locIdele u z) = 1 := by
  let x : (New.LocInt u)ˣ :=
    ⟨⟨z.val, New.mem_LocInt.mpr hz.le⟩,
     ⟨z⁻¹.val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hz, inv_one])⟩,
     Subtype.ext z.val_inv, Subtype.ext z.inv_val⟩
  have hmat : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) x) = Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x]
  have hmem : Q.D.scalarAdelic (New.locIdele u z) ∈ Q.K := by
    rw [← quatLocEmb_scalar (D := Q.D) (u := u) (φ_u := Q.φ u) z, quatLocEmb, ← hmat]
    exact (Q.maxCompact_off u hu).1 _
  obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne
  have hω_eq := Q.f_D_mem.2 (New.locIdele u z) g; rw [Q.f_D_mem.1.2.2 _ hmem g] at hω_eq
  exact Units.ext (smul_left_injective ℂ hg (by simpa [one_smul] using hω_eq.symm))

variable [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- At an inert unramified place `u` (`w.q = u.q ^ p`), there is a unique `σ`-fixed place `w`
above `u`, and `z ∈ F_uˣ` is a local norm from `L_w` iff `p ∣ (Valued.v z.val).log`. -/
theorem inert_place_structure {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) {u : New.FinPlace F}
    (hinert : ∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) :
    (∃! w : New.FinPlace L, w.below F = u) ∧
    ∀ (w : New.FinPlace L) (hw : w.below F = u),
      New.FinPlace.comap σ.toRingHom w = w ∧
      ∀ z : (New.LocField u)ˣ, z ∈ (localNormAt hw).range ↔ (p : ℤ) ∣ (Valued.v z.val).log :=
  charTrivAux_inert_place_structure hp hdeg σ hσ_ord hinert

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
  {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)

/-- Every local level subgroup `S.K'_F_loc u` and `S.K_L_loc w` is open and compact. -/
theorem isOpen_isCompact_K_loc :
    (∀ u : New.FinPlace F,
      IsOpen (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u))) ∧
      IsCompact (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u)))) ∧
    (∀ w : New.FinPlace L,
      IsOpen (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w))) ∧
      IsCompact (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w)))) := by
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · have ho := charTrivAux_isOpen_of_isLocalLevelAt Q.D S.K'_F S.K'_F_open u (Q.φ u) (S.K'_F_loc u)
      ((mem_K'_F_iff_and_isLocalLevelAt S).2 u)
    exact ⟨ho, charTrivAux_isCompact_of_isOpen_of_localOrder Q.D Q.𝒪 u (Q.φ u) (S.K'_F_loc u) ho (S.K'_F_loc_order u)⟩
  · have ho := charTrivAux_isOpen_of_isLocalLevelAt (baseChangeQuat Q.D L) S.K_L S.K_L_open w
      (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) (S.K_L_loc w)
      ((mem_K_L_iff_and_isLocalLevelAt S).2 w)
    exact ⟨ho, charTrivAux_isCompact_of_isOpen_of_localOrder (baseChangeQuat Q.D L) S.𝒪_L w
      (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) (S.K_L_loc w) ho (S.K_L_loc_order w)⟩

/-- At a split place `u` of a cyclic prime-degree extension `L / F`, `comap σ` cyclically
permutes the `p` places above `u`, `New.locMap` is bijective, and `S.η` is locally trivial. -/
theorem split_place_structure (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p) {u : New.FinPlace F}
    (hsplit : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    {w₀ : New.FinPlace L} (hw₀ : w₀.below F = u) :
    (∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u) ∧
    Function.Injective (fun i : Fin p ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀) ∧
    (∀ w : New.FinPlace L, w.below F = u →
      ∃ i : Fin p, (New.FinPlace.comap σ.toRingHom)^[i.1] w₀ = w) ∧
    (∀ (w : New.FinPlace L) (hw : w.below F = u),
      Function.Bijective (New.locMap (algebraMap F L) hw)) ∧
    (∀ z : (New.LocField u)ˣ, S.η (New.locIdele u z) = 1) := by
  have h1 (n : ℕ) : ((New.FinPlace.comap σ.toRingHom)^[n] w₀).below F = u := by
    induction n with
    | zero => exact hw₀
    | succ n ih => rw [Function.iterate_succ_apply', charTrivAux_comap_below_eq, ih]
  have h3 (w : New.FinPlace L) (hw : w.below F = u) :
      ∃ i : Fin p, (New.FinPlace.comap σ.toRingHom)^[i.1] w₀ = w := by
    obtain ⟨g, hg⟩ := New.FinPlace.exists_gal_comap_eq (hw₀.trans hw.symm)
    obtain ⟨i, rfl⟩ := charTrivAux_gal_surj_zpowers hp hdeg σ hσ_ord g
    exact ⟨i, (charTrivAux_comap_sigma_pow σ i.1 w₀).trans hg⟩
  have ⟨hncard_p, he₀, hf₀⟩ := charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit hw₀
  have h2 : Function.Injective (fun i : Fin p ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w₀) := by
    let A : Set (New.FinPlace L) := {w | w.below F = u}
    let : Fintype A := (Set.finite_of_ncard_ne_zero (hncard_p ▸ hp.ne_zero)).fintype
    let f : Fin p → A := fun i ↦ ⟨(New.FinPlace.comap σ.toRingHom)^[i.1] w₀, h1 i.1⟩
    have hf_surj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by obtain ⟨i, hi⟩ := h3 w hw; exact ⟨i, Subtype.ext hi⟩
    have hcard : Fintype.card A = Fintype.card (Fin p) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hncard_p]
    exact fun i j hij ↦ ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard.symm⟩).1 (Subtype.ext hij)
  have h4 (w : New.FinPlace L) (hw : w.below F = u) : Function.Bijective (New.locMap (algebraMap F L) hw) := by
    refine ⟨(New.locMap (algebraMap F L) hw).injective, ?_⟩
    obtain ⟨_, he, hf⟩ := charTrivAux_split_ram_inertia_eq_one hp hdeg hsplit hw; rcases hw with rfl
    have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
    have h_map := charTrivAux_locMap_eq_algebraMap (F := F) w
    have hfin : Module.finrank (New.LocField (w.below F)) (New.LocField w) = 1 := by
      rw [HeightOneSpectrum.finrank_adicCompletion, he, hf, one_mul]
    have h_alg_eq : (New.locMap (algebraMap F L) rfl).toAlgebra =
        HeightOneSpectrum.adicCompletionExtensionAlgebra F L (w.below F) w := by rw [h_map, toAlgebra_algebraMap]
    have : Module.Finite (New.LocField (w.below F)) (New.LocField w) :=
      h_alg_eq ▸ (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).1
    have hsurj : Function.Surjective (Algebra.linearMap (New.LocField (w.below F)) (New.LocField w)) :=
      LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <| by
        rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap (New.LocField (w.below F)) (New.LocField w))),
          Module.finrank_self, hfin]
    rw [h_map]; exact fun y ↦ hsurj y
  have h5 (z : (New.LocField u)ˣ) : S.η (New.locIdele u z) = 1 := by
    rw [S.η_localNorm u w₀ hw₀ z]
    have hnorm := charTrivAux_localNormAt_locMap_self hw₀ 1 1 he₀ hf₀ z
    rw [one_mul, pow_one] at hnorm; exact ⟨_, hnorm⟩
  exact ⟨fun i ↦ h1 i.1, h2, h3, h4, h5⟩

/-- `Q.ω * S.η ^ i` is trivial on central ideles inside `S.K'_F`. -/
theorem omega_eta_triv_on_K'_F (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (i : Fin p) (z : (New.𝔸f F)ˣ) (hz : Q.D.scalarAdelic z ∈ S.K'_F) :
    (Q.ω * S.η ^ i.1) z = 1 := by
  have hz_loc (u : New.FinPlace F) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) (New.ideleAt u z) ∈ S.K'_F_loc u := by
    rw [← charTrivAux_evalAt_scalarAdelic u (Q.φ u) z]; exact ((S.K'_F_prod (Q.D.scalarAdelic z)).mp hz).2 u
  have hω_loc (u : New.FinPlace F) : Q.ω (New.locIdele u (New.ideleAt u z)) = 1 := by
    by_cases huv : u = v
    · subst huv; obtain ⟨_, _, hωU₂, hKv⟩ := S.K'_F_loc_v
      have hmem := hz_loc u; rw [hKv] at hmem; obtain ⟨_, _, y, ⟨a, ha, rfl⟩, hy_eq⟩ := hmem
      exact (congrArg (fun t ↦ Q.ω (New.locIdele u t)) (Units.ext (by simpa [Matrix.algebraMap_eq_diagonal] using hy_eq.symm))).trans (hωU₂ a ha)
    · by_cases huS : u ∈ Q.S
      · obtain ⟨_, w₁, _, _, hw₁, _⟩ := hS_split u huS huv
        exact (S.K'_F_loc_le_K_L_split u huS huv w₁ hw₁).1 _ (hz_loc u)
      · by_cases huR : u ∈ S.Ram_aux
        · obtain ⟨-, -, -, -, -, -, -, _, _, hU₂_unit, _, hKu⟩ := S.Ram_aux_props u huR
          have hmem := hz_loc u; rw [hKu] at hmem; obtain ⟨_, _, y, hyU₂, hy_eq⟩ := hmem
          have hy' : (New.ideleAt u z).val = y.val := by simpa [Matrix.algebraMap_eq_diagonal] using hy_eq.symm
          exact omega_unram_off_S Q huS _ (hy' ▸ hU₂_unit y hyU₂)
        · exact omega_unram_off_S Q huS _
            (charTrivAux_val_eq_one_of_mem_locMaxCompact_scalar ((S.unram_off_SL u huS huR).1 ▸ hz_loc u))
  have hη_loc (u : New.FinPlace F) : S.η (New.locIdele u (New.ideleAt u z)) = 1 := by
    by_cases huv : u = v
    · subst huv; obtain ⟨_, _, _, hKv⟩ := S.K'_F_loc_v
      have hmem := hz_loc u; rw [hKv] at hmem; obtain ⟨_, _, y, ⟨a, _, rfl⟩, hy_eq⟩ := hmem
      exact (S.η_localNorm u w_v hw_v _).mpr ⟨a, Units.ext (by simpa [Matrix.algebraMap_eq_diagonal] using hy_eq)⟩
    · by_cases huS : u ∈ Q.S
      · obtain ⟨_, w₁, w₂, hne, hw₁, hw₂⟩ := hS_split u huS huv
        exact (split_place_structure S hp hdeg hσ_ord ⟨w₁, w₂, hne, hw₁, hw₂⟩ hw₁).2.2.2.2 _
      · by_cases huR : u ∈ S.Ram_aux
        · obtain ⟨-, -, -, -, -, -, -, hwu, _, _, _, hKu⟩ := S.Ram_aux_props u huR
          have hmem := hz_loc u; rw [hKu] at hmem; obtain ⟨_, _, y, ⟨a, _, rfl⟩, hy_eq⟩ := hmem
          exact (S.η_localNorm u (S.w_aux u) hwu _).mpr ⟨a, Units.ext (by simpa [Matrix.algebraMap_eq_diagonal] using hy_eq)⟩
        · obtain ⟨hKu, -, hsplit_or_inert⟩ := S.unram_off_SL u huS huR
          rcases hsplit_or_inert with ⟨⟨w₁, w₂, hne, hw₁, hw₂⟩, -⟩ | hinert
          · exact (split_place_structure S hp hdeg hσ_ord ⟨w₁, w₂, hne, hw₁, hw₂⟩ hw₁).2.2.2.2 _
          · obtain ⟨⟨w, hw, -⟩, hstruct⟩ := inert_place_structure hp hdeg σ hσ_ord hinert
            have hv1 := charTrivAux_val_eq_one_of_mem_locMaxCompact_scalar (hKu ▸ hz_loc u)
            exact (S.η_localNorm u w hw _).mpr ((hstruct w hw).2 _ |>.mpr (by simp [hv1]))
  have hω_z := New.mem_of_locIdele_mem (Q.ω.ker.isClosed_of_isOpen Q.ω_open) hω_loc
  have hη_z := New.mem_of_locIdele_mem (S.η.ker.isClosed_of_isOpen S.η_open) hη_loc
  simp [show Q.ω z = 1 from hω_z, show S.η z = 1 from hη_z]

/-- `ω_L = Q.ω ∘ N_{L/F}` is trivial on central ideles inside `S.K_L`. -/
theorem omega_L_triv_on_K_L (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (z : (New.𝔸f L)ˣ) (hz : (baseChangeQuat Q.D L).scalarAdelic z ∈ S.K_L) :
    Q.ω (Units.map (New.adeleNorm F L) z) = 1 := by
  let ω_L : (New.𝔸f L)ˣ →* ℂˣ := Q.ω.comp (Units.map (New.adeleNorm F L))
  refine New.mem_of_locIdele_mem (H := ω_L.ker)
    (ω_L.ker.isClosed_of_isOpen (Q.ω_open.preimage (New.continuous_adeleNorm F L).units_map)) fun w ↦ ?_
  change Q.ω (Units.map (New.adeleNorm F L) (New.locIdele w (New.ideleAt w z))) = 1
  let u := w.below F; have hw : w.below F = u := rfl; let z_w := New.ideleAt w z
  have hz_loc : Matrix.GeneralLinearGroup.scalar (Fin 2) z_w ∈ S.K_L_loc w := by
    rw [← charTrivAux_evalAt_scalarAdelic w (baseChangeFinSplit Q.D hw (Q.φ u)) z]
    exact ((S.K_L_prod ((baseChangeQuat Q.D L).scalarAdelic z)).mp hz).2 w
  by_cases huv : u = v
  · obtain ⟨g, hg⟩ := New.FinPlace.exists_gal_comap_eq (hw.trans (huv.trans hw_v.symm)).symm
    obtain ⟨n, hn⟩ := charTrivAux_gal_surj_zpowers hp hdeg σ hσ_ord g
    have hg' : New.FinPlace.comap (σ ^ n.1).toRingHom w_v = w := hn.symm ▸ hg
    let k₀ := (baseChangeQuat Q.D L).scalarAdelic (New.locIdele w z_w)
    have hk₀_mem : k₀ ∈ S.K_L := by
      dsimp only [k₀]
      rw [← quatLocEmb_scalar (D := baseChangeQuat Q.D L) (u := w)
        (φ_u := baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) z_w]
      exact ((mem_K_L_iff_and_isLocalLevelAt S).2 w).1 _ hz_loc
    have hgal_n (m : ℕ) (a : (New.𝔸f L)ˣ) :
        (galoisAdelic Q.D σ)^[m] ((baseChangeQuat Q.D L).scalarAdelic a) =
          (baseChangeQuat Q.D L).scalarAdelic (a.map (New.adeleMap (σ ^ m).toRingHom).toMonoidHom) := by
      induction m generalizing a with
      | zero => ext1; ext <;> simp [QuatAlg.scalarAdelic]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']; apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
        · ext1 q; change New.adeleMap σ.toRingHom (New.adeleMap (σ ^ m).toRingHom a.val) q =
            New.adeleMap ((σ * σ ^ m : L ≃ₐ[F] L) : L →+* L) a.val q; rw [New.adeleMap_adeleMap]; rfl
        all_goals simp [galoisAdelic, QuatAlg.scalarAdelic]
    have hkn_mem : (galoisAdelic Q.D σ)^[n.1] k₀ ∈ S.K_L := by
      clear hg hg' hn; induction n.1 with
      | zero => exact hk₀_mem
      | succ m ih => rw [Function.iterate_succ_apply']; exact S.K_L_gal _ ih
    let z'_w : (New.LocField w_v)ˣ := z_w.map (New.locMap (σ ^ n.1).toRingHom hg').toMonoidHom
    have hidele_eq : (New.locIdele w z_w).map (New.adeleMap (σ ^ n.1).toRingHom).toMonoidHom =
        New.locIdele w_v z'_w := by
      ext w' : 2; change New.adeleMap (σ ^ n.1).toRingHom (New.locIdele w z_w).val w' = _
      by_cases hw' : w' = w_v
      · subst hw'; rw [New.adeleMap_apply (σ ^ n.1).toRingHom hg', New.locIdele_apply_self,
          New.locIdele_apply_self]; rfl
      · have hne_w : New.FinPlace.comap (σ ^ n.1).toRingHom w' ≠ w := fun heq ↦ hw' <| by
          ext y
          have heq' : New.FinPlace.comap g.toRingHom w' = w := hn ▸ heq
          have h1 := SetLike.ext_iff.mp (congrArg HeightOneSpectrum.asIdeal (heq'.trans hg.symm))
            (RingOfIntegers.mapRingHom (g⁻¹).toRingHom y)
          rw [New.FinPlace.mem_comap, New.FinPlace.mem_comap] at h1
          have hidL : RingOfIntegers.mapRingHom g.toRingHom
              (RingOfIntegers.mapRingHom (g⁻¹).toRingHom y) = y :=
            Subtype.ext (g.apply_symm_apply (y : L))
          have hidR : RingOfIntegers.mapRingHom (g : L →+* L)
              (RingOfIntegers.mapRingHom (g⁻¹).toRingHom y) = y :=
            Subtype.ext (g.apply_symm_apply (y : L))
          rw [hidL, hidR] at h1; exact h1
        rw [New.adeleMap_apply (σ ^ n.1).toRingHom rfl, New.locIdele_apply_of_ne hne_w, map_one,
          New.locIdele_apply_of_ne hw']
    rw [hgal_n n.1 (New.locIdele w z_w), hidele_eq] at hkn_mem
    have hz'_loc : Matrix.GeneralLinearGroup.scalar (Fin 2) z'_w ∈ locK1 w_v S.r_w := by
      have hmem_wv := ((S.K_L_prod _).mp hkn_mem).2 w_v
      rw [charTrivAux_evalAt_scalarAdelic w_v (baseChangeFinSplit Q.D (rfl : w_v.below F = w_v.below F)
        (Q.φ (w_v.below F))) (New.locIdele w_v z'_w), New.ideleAt_locIdele, S.K_L_loc_wv] at hmem_wv
      exact hmem_wv
    obtain ⟨_, _, hωU₂, _⟩ := S.K'_F_loc_v
    have hnorm_eq : Units.map (New.adeleNorm F L) (New.locIdele w_v z'_w) =
        Units.map (New.adeleNorm F L) (New.locIdele w z_w) := by
      rw [← hidele_eq]; apply Units.ext; apply New.adeleMap_injective (algebraMap F L)
      change New.finAdeleIncl F L (New.adeleNorm F L (New.adeleMap (σ ^ n.1).toRingHom (New.locIdele w z_w).val)) =
        New.finAdeleIncl F L (New.adeleNorm F L (New.locIdele w z_w).val)
      rw [New.finAdeleIncl_adeleNorm, New.finAdeleIncl_adeleNorm]
      refine Fintype.prod_equiv (Equiv.mulRight (σ ^ n.1)) _ _ fun τ ↦ ?_
      change New.adeleMap (τ : L →+* L) (New.adeleMap (σ ^ n.1).toRingHom (New.locIdele w z_w).val) =
        New.adeleMap ((τ * σ ^ n.1 : L ≃ₐ[F] L) : L →+* L) (New.locIdele w z_w).val
      rw [New.adeleMap_adeleMap]; rfl
    change Q.ω (Units.map (New.adeleNorm F L) (New.locIdele w z_w)) = 1
    rw [← hnorm_eq, charTrivAux_adeleNorm_locIdele_at hw_v z'_w]
    exact hωU₂ z'_w (show Valued.v (z'_w.val - 1) ≤ WithZero.exp (-(S.r_w : ℤ)) by
      simpa [Matrix.algebraMap_eq_diagonal] using hz'_loc.2)
  · rw [show New.ideleAt w z = z_w from rfl, charTrivAux_adeleNorm_locIdele_at hw z_w]
    by_cases huS : u ∈ Q.S
    · obtain ⟨_, w₁, w₂, hne, hw₁, hw₂⟩ := hS_split u huS huv
      have hstr := split_place_structure S hp hdeg hσ_ord ⟨w₁, w₂, hne, hw₁, hw₂⟩ hw₁
      obtain ⟨z₀, hz₀⟩ := (hstr.2.2.2.1 w hw).2 z_w.val
      let z₀_u : (New.LocField u)ˣ := Units.mk0 z₀ (fun h0 ↦ z_w.ne_zero (by rw [← hz₀, h0, map_zero]))
      have hz₀_map : Units.map (New.locMap (algebraMap F L) hw).toMonoidHom z₀_u = z_w := Units.ext hz₀
      have hsc_map : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀_u) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) z_w := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [z₀_u, hz₀]
      have hsc_in := (S.K'_F_loc_le_K_L_split u huS huv w hw).2 _ |>.mpr (hsc_map.symm ▸ hz_loc)
      obtain ⟨_, he, hf⟩ := charTrivAux_split_ram_inertia_eq_one hp hdeg ⟨w₁, w₂, hne, hw₁, hw₂⟩ hw
      have hnorm := charTrivAux_localNormAt_locMap_self hw 1 1 he hf z₀_u
      rw [one_mul, pow_one, hz₀_map] at hnorm; rw [hnorm]
      exact (S.K'_F_loc_le_K_L_split u huS huv w hw).1 z₀_u hsc_in
    · have hof_v1 (f : ℕ) (hq : w.q = u.q ^ f) (hzv1 : Valued.v z_w.val = 1) :
          Q.ω (New.locIdele u (localNormAt hw z_w)) = 1 := by
        have hnv1 : Valued.v (localNormAt hw z_w).val = 1 := by
          have hv := New.v_localNorm (K := F) (w := w) (f := f) (by simpa [u] using hq.symm) z_w
          rw [charTrivAux_v_localNormAt hw z_w]; exact hv.trans (by simp [hzv1])
        exact omega_unram_off_S Q huS _ hnv1
      by_cases huR : u ∈ S.Ram_aux
      · obtain ⟨-, hw_u, hq, _, _, huniq, hKw, _⟩ := S.Ram_aux_props u huR
        have h_aux (w' : New.FinPlace L) (hw'_eq : w' = S.w_aux u) (hw' : w'.below F = u)
            (hz' : Matrix.GeneralLinearGroup.scalar (Fin 2) (New.ideleAt w' z) ∈ S.K_L_loc w') :
            Q.ω (New.locIdele u (localNormAt hw' (New.ideleAt w' z))) = 1 := by
          subst hw'_eq
          have hz_k1 : Matrix.GeneralLinearGroup.scalar (Fin 2) (New.ideleAt (S.w_aux u) z) ∈ locK1 (S.w_aux u) 1 :=
            hKw ▸ hz'
          have hlt : Valued.v ((New.ideleAt (S.w_aux u) z).val - 1) < 1 :=
            hz_k1.2.trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
          refine omega_unram_off_S Q huS _ ?_
          have hv := New.v_localNorm (K := F) (w := S.w_aux u) (f := 1)
            (by simpa [hw_u] using hq.symm) (New.ideleAt (S.w_aux u) z)
          rw [charTrivAux_v_localNormAt hw' (New.ideleAt (S.w_aux u) z)]
          exact hv.trans (by simp [show Valued.v (New.ideleAt (S.w_aux u) z).val = 1 from by
            rw [show (New.ideleAt (S.w_aux u) z).val = 1 + ((New.ideleAt (S.w_aux u) z).val - 1) by ring,
              Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hlt), map_one]])
        exact h_aux w (huniq w hw) hw hz_loc
      · obtain ⟨-, hL_off, hsplit_or_inert⟩ := S.unram_off_SL u huS huR
        have hzv1 := charTrivAux_val_eq_one_of_mem_locMaxCompact_scalar ((hL_off w hw).2 ▸ hz_loc)
        rcases hsplit_or_inert with ⟨-, hq⟩ | hq
        · exact hof_v1 1 (by simpa using hq w hw) hzv1
        · exact hof_v1 p (hq w hw) hzv1

end CharTriv

end Lib.HilbertGalois.BaseChange
