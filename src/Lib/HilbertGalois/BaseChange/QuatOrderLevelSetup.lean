module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.LocalTameMatching
import Lib.HilbertGalois.BaseChange.LocalTameNorm
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrder
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrderAux
import Lib.HilbertGalois.BaseChange.QuatClassFieldChar
import Lib.HilbertGalois.BaseChange.QuatClassFieldLocal
import Lib.HilbertGalois.BaseChange.QuatOrderAdelicLevel
import Lib.HilbertGalois.BaseChange.QuatOrderStabilization

/-!
# Construction of `q₀`-independent level, order, and `f_aux` setup

Assembles `QuatClassFieldChar`, `QuatBaseChangeOrder`, `QuatOrderAdelicLevel`,
`QuatOrderStabilization`, and `LocalTameMatching` into `exists_twisted_trace_level_setup`,
building `TwistedTraceSetup Q p σ w_v hw_v x` independent of the auxiliary regularity prime `q₀`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section OrderLevelSetup

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

private lemma comap_below_eq {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    (w.comap σ.toRingHom).below F = w.below F := by
  ext a
  simp only [New.FinPlace.below, New.FinPlace.mem_comap]
  have h : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
      RingOfIntegers.mapRingHom (algebraMap F L) a := by
    ext; simp [σ.commutes]
  rw [h]

private lemma locPrincipalCong_le_locK1 {F : Type} [Field F] [NumberField F]
    (w : New.FinPlace F) (r : ℕ) : locPrincipalCong w r ≤ locK1 w r := by
  rintro g ⟨M, rfl, hM⟩
  exact ⟨⟨M, rfl, by simpa using hM 1 0⟩, by simpa using hM 1 1⟩

private lemma locK1_le_locMaxCompact {F : Type} [Field F] [NumberField F]
    (w : New.FinPlace F) (r : ℕ) : locK1 w r ≤ locMaxCompact w := fun _ hg ↦
  locGamma0_le_locMaxCompact w r hg.1

private lemma localOrder_mem_of_singleQuatUnit_mem {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {g : GL (Fin 2) (New.LocField u)}
    (hg : D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g) ∈ K) :
    φ_u.symm g.val ∈ D.localOrder 𝒪 u := by
  have h1 := (hK_le hg u).1
  have hev : (D.evalAt u (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))).val =
      φ_u.symm g.val := by
    have h2 := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ φ_u.symm m.val)
      (evalAt_quatLocEmb (D := D) (u := u) (φ_u := φ_u) g)
    simpa [quatLocEmb] using h2
  rwa [hev] at h1

private lemma isMaximalCompactAt_of_isLocalLevelAt {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    (hlev : IsLocalLevelAt D K u φ_u (locMaxCompact u)) : IsMaximalCompactAt D K u φ_u :=
  ⟨fun M ↦ hlev.1 _ ⟨M, rfl⟩, fun k hk ↦ hlev.2 k hk⟩

private def restrictedSubgroup {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (L_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u))) :
    Subgroup D.QuatAdelic where
  carrier := {g | g ∈ D.adelicOrderUnits 𝒪 ∧
    ∀ u : New.FinPlace F, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ L_loc u}
  one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
  mul_mem' {_ _} ha hb := ⟨mul_mem ha.1 hb.1, fun u ↦ by
    simpa only [map_mul] using mul_mem (ha.2 u) (hb.2 u)⟩
  inv_mem' {_} ha := ⟨inv_mem ha.1, fun u ↦ by
    simpa only [map_inv] using inv_mem (ha.2 u)⟩

/-- Constructs the `q₀`-independent `TwistedTraceSetup` for a totally real prime-degree cyclic
extension `L / F` totally ramified at `v` with `x ∈ range (localNormAt hw_v)`, split at
`Q.S \ {v}`, and tamely ramified off `Q.S`. -/
theorem exists_twisted_trace_level_setup {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hx_norm : x ∈ (localNormAt hw_v).range)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal → u ∈ Q.S) :
    Nonempty (TwistedTraceSetup Q p σ w_v hw_v x) := by
  classical
  let _ := hk3
  obtain ⟨η, hη_open, hη_pow, hη_prin, hη_norm⟩ := exists_classFieldChar (L := L) hp hdeg
  obtain ⟨x_L, hx_L⟩ := hx_norm
  obtain ⟨𝒪_L, h𝒪_L⟩ :=
    exists_baseChange_maximal_order (L := L) Q.D Q.𝒪 Q.φ Q.K Q.K_le Q.S Q.maxCompact_off
  obtain ⟨r_w, r', hr_w, hr', hr_le, hU₂_unit, hU₂_rv, hω_U₂, hU₂_cong⟩ :=
    exists_norm_unitCong_level hp hdeg σ hσ_ord hw_v hw_v_q hw_v_uniq Q.ω Q.ω_open Q.r_v Q.r_v_pos
  have hS_ram : ({u : New.FinPlace F |
      ∃ w : New.FinPlace L, w.below F = u ∧ 1 < w.asIdeal.ramificationIdx (𝓞 F)}).Finite :=
    finite_ramified_places (F := F) (L := L)
  let Ram_fin : Finset (New.FinPlace F) := hS_ram.toFinset.filter (· ∉ Q.S)
  let Ram_aux : List (New.FinPlace F) := Ram_fin.toList
  have hRam_mem (u : New.FinPlace F) : u ∈ Ram_aux ↔
      u ∉ Q.S ∧ ∃ w : New.FinPlace L, w.below F = u ∧ 1 < w.asIdeal.ramificationIdx (𝓞 F) := by
    simp [Ram_aux, Ram_fin, and_comm]
  have hRam_tot (u : New.FinPlace F) (hu : u ∈ Ram_aux) :
      ∃ w : New.FinPlace L, w.below F = u ∧ w.q = u.q ∧
        w.asIdeal.ramificationIdx (𝓞 F) = p ∧ ∀ w' : New.FinPlace L, w'.below F = u → w' = w := by
    obtain ⟨_, w₀, hw₀, hram0⟩ := (hRam_mem u).mp hu
    rcases prime_galois_place_trichotomy hp hdeg u with ⟨_, h⟩ | h | h
    · exfalso; exact hram0.ne' (h w₀ hw₀).2
    · exfalso; exact hram0.ne' (h w₀ hw₀).2
    · exact h
  let w_aux : New.FinPlace F → New.FinPlace L := fun u ↦
    if hu : u ∈ Ram_aux then (hRam_tot u hu).choose else w_v
  have hw_aux_spec {u : New.FinPlace F} (hu : u ∈ Ram_aux) :
      (w_aux u).below F = u ∧ (w_aux u).q = u.q ∧
        (w_aux u).asIdeal.ramificationIdx (𝓞 F) = p ∧
        ∀ w' : New.FinPlace L, w'.below F = u → w' = w_aux u := by
    dsimp only [w_aux]; split_ifs; exact (hRam_tot u hu).choose_spec
  let x_aux : ∀ u : New.FinPlace F, (New.LocField u)ˣ := fun u ↦
    if hu : u ∈ Ram_aux then localNormAt (hw_aux_spec hu).1 (New.uniformizer (w_aux u)) else 1
  have hfin_above (u : New.FinPlace F) : ({w : New.FinPlace L | w.below F = u}).Finite := by
    by_cases hne : ({w : New.FinPlace L | w.below F = u}).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hmul := w₀.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
      rw [hw₀, hdeg] at hmul
      exact Set.finite_of_ncard_ne_zero fun h0 ↦ hp.ne_zero (by simpa [h0] using hmul.symm)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
  let S_L : Finset (New.FinPlace L) :=
    (Q.S ∪ Ram_fin).biUnion fun u ↦ (hfin_above u).toFinset
  have hmem_SL (w : New.FinPlace L) : w ∈ S_L ↔ w.below F ∈ Q.S ∨ w.below F ∈ Ram_aux := by
    simp [S_L, Ram_aux, Finset.mem_biUnion, Set.Finite.mem_toFinset]
  have hsplit_m (u : New.FinPlace F) :=
    exists_principalCong_mem_open Q.D u (Q.φ u) Q.K Q.K_open Q.ω Q.ω_open
  let m_split : New.FinPlace F → ℕ := fun u ↦ (hsplit_m u).choose
  have hm_pos (u : New.FinPlace F) : 0 < m_split u := (hsplit_m u).choose_spec.1
  have hm_K (u : New.FinPlace F) := (hsplit_m u).choose_spec.2.1
  have hm_ω (u : New.FinPlace F) := (hsplit_m u).choose_spec.2.2
  have haux_unit {u : New.FinPlace F} (hu : u ∈ Ram_aux) :
      ∀ z ∈ (locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1),
        Valued.v (z : New.LocField u) = 1 :=
    tame_norm_unit (hw_aux_spec hu).1 (hw_aux_spec hu).2.1
  have haux_cong {u : New.FinPlace F} (hu : u ∈ Ram_aux) :
      ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-1) →
        ∃ a : (New.LocField u)ˣ,
          a ∈ (locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1) ∧
          (a : New.LocField u) = z :=
    tame_norm_cong (hw_aux_spec hu).1 hp hdeg
      (fun hp_mem ↦ ((hRam_mem u).mp hu).1 (hS_tame u (Or.inr hp_mem)))
      σ hσ_ord ((hw_aux_spec hu).2.2.2 _ ((comap_below_eq σ (w_aux u)).trans (hw_aux_spec hu).1))
  let K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)) := fun u ↦
    if huv : u = v then
      huv ▸ locWildLevel v r' (localNormAt hw_v).range
        ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong
    else if u ∈ Q.S then locPrincipalCong u (m_split u)
    else if hu : u ∈ Ram_aux then
      locWildLevel u 1 (localNormAt (hw_aux_spec hu).1).range
        ((locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1))
        (haux_unit hu) (haux_cong hu)
    else locMaxCompact u
  let K'_F : Subgroup Q.D.QuatAdelic := restrictedSubgroup Q.D Q.𝒪 Q.φ K'_F_loc
  let φ_L : ∀ w : New.FinPlace L, (baseChangeQuat Q.D L).atFinPlace w ≃ₐ[New.LocField w]
      Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
  let K_L_loc : ∀ w : New.FinPlace L, Subgroup (GL (Fin 2) (New.LocField w)) := fun w ↦
    if w.below F = v then locK1 w r_w
    else if w.below F ∈ Q.S then locPrincipalCong w (m_split (w.below F))
    else if w.below F ∈ Ram_aux then locK1 w 1
    else locMaxCompact w
  let K_L : Subgroup (baseChangeQuat Q.D L).QuatAdelic :=
    restrictedSubgroup (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc
  have hK_L_loc_max (w : New.FinPlace L) : K_L_loc w ≤ locMaxCompact w := by
    dsimp only [K_L_loc]; split_ifs
    · exact locK1_le_locMaxCompact w r_w
    · exact fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩
    · exact locK1_le_locMaxCompact w 1
    · exact le_rfl
  have hK_L_loc_order (w : New.FinPlace L) (g : GL (Fin 2) (New.LocField w)) (hg : g ∈ K_L_loc w) :
      (φ_L w).symm g.val ∈ (baseChangeQuat Q.D L).localOrder 𝒪_L w := by
    obtain ⟨M, hM⟩ := hK_L_loc_max w hg
    exact (h𝒪_L w _).mpr ⟨M.val, by simpa [φ_L] using congrArg Units.val hM⟩
  have hK_L_open : IsOpen (K_L : Set (baseChangeQuat Q.D L).QuatAdelic) := by
    refine isOpen_restrictedLevel (baseChangeQuat Q.D L) 𝒪_L φ_L S_L K_L_loc K_L (fun _ ↦ Iff.rfl)
      (fun w _ y hy ↦ (h𝒪_L w y).mp hy) (fun w hw ↦ ?_) (fun w _ ↦ ?_)
    · have hw' := mt (hmem_SL w).mpr hw; push Not at hw'
      have hwv : w.below F ≠ v := fun h ↦ hw'.1 (h ▸ Q.v_mem_S)
      simp only [K_L_loc, hwv, ↓reduceIte, hw'.1, hw'.2]
    · dsimp only [K_L_loc]; split_ifs
      · exact isOpen_of_locPrincipalCong_le w _ hr_w (locPrincipalCong_le_locK1 w r_w)
      · exact isOpen_of_locPrincipalCong_le w _ (hm_pos _) le_rfl
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (locPrincipalCong_le_locK1 w 1)
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩)
  have hK'_in_Q (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)) (hg : g ∈ K'_F_loc u) :
      Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom g) ∈ Q.K := by
    dsimp only [K'_F_loc] at hg; split_ifs at hg with huv huS huR
    · subst huv
      rcases hg with ⟨⟨M, rfl, hg10⟩, _, a, haU₂, ha11⟩
      exact Q.level_at_v.1 _ ⟨⟨M, rfl, hg10.trans (WithZero.exp_le_exp.mpr (by omega))⟩,
        by rw [← ha11]; exact hU₂_rv a haU₂⟩
    · exact hm_K u g hg
    · obtain ⟨M, rfl⟩ := locGamma0_le_locMaxCompact u 1 hg.1
      exact (Q.maxCompact_off u huS).1 M
    · obtain ⟨M, rfl⟩ := hg; exact (Q.maxCompact_off u huS).1 M
  have hK'_F_v_eq : K'_F_loc v = locWildLevel v r' (localNormAt hw_v).range
      ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong := by
    dsimp only [K'_F_loc]; simp
  have hK'_split_eq {u : New.FinPlace F} (huv : u ≠ v) (huS : u ∈ Q.S) :
      K'_F_loc u = locPrincipalCong u (m_split u) := by
    dsimp only [K'_F_loc]; simp [huv, huS]
  have hK'_ram_eq {u : New.FinPlace F} (hu : u ∈ Ram_aux) :
      K'_F_loc u = locWildLevel u 1 (localNormAt (hw_aux_spec hu).1).range
        ((locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1))
        (haux_unit hu) (haux_cong hu) := by
    have huS : u ∉ Q.S := ((hRam_mem u).mp hu).1
    have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
    dsimp only [K'_F_loc]; simp [huv, huS, hu]
  have hK'_off_eq {u : New.FinPlace F} (huS : u ∉ Q.S) (huR : u ∉ Ram_aux) :
      K'_F_loc u = locMaxCompact u := by
    have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
    dsimp only [K'_F_loc]; simp [huv, huS, huR]
  have hK_L_wv_eq : K_L_loc w_v = locK1 w_v r_w := by
    dsimp only [K_L_loc]; simp [hw_v]
  have hK'_F_open : IsOpen (K'_F : Set Q.D.QuatAdelic) := by
    refine isOpen_restrictedLevel Q.D Q.𝒪 Q.φ (Q.S ∪ Ram_fin) K'_F_loc K'_F (fun _ ↦ Iff.rfl)
      (fun u hu y hy ↦ (localOrder_eq_matInt_of_isMaximalCompactAt Q.D Q.𝒪 Q.K u (Q.φ u) Q.K_le
        (Q.maxCompact_off u fun h ↦ hu (Finset.mem_union_left _ h)) y).mp hy)
      (fun u hu ↦ hK'_off_eq (fun h ↦ hu (Finset.mem_union_left _ h))
        (fun h ↦ hu (Finset.mem_union_right _ (by simpa [Ram_aux] using h)))) (fun u _ ↦ ?_)
    · dsimp only [K'_F_loc]; split_ifs with huv _ huR
      · subst huv; exact isOpen_of_locPrincipalCong_le u _ hr'
          (locPrincipalCong_le_locWildLevel u hr' (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
            hU₂_unit hU₂_cong)
      · exact isOpen_of_locPrincipalCong_le u _ (hm_pos u) le_rfl
      · exact isOpen_of_locPrincipalCong_le u _ one_pos
          (locPrincipalCong_le_locWildLevel u one_pos (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
            (haux_unit huR) (haux_cong huR))
      · exact isOpen_of_locPrincipalCong_le u _ one_pos (fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩)
  have hK'_F_le : K'_F ≤ Q.K :=
    restrictedLevel_le_of_isOpen Q.D Q.𝒪 Q.φ (Q.S ∪ Ram_fin) Q.K Q.K_open
      (fun u hu ↦ Q.maxCompact_off u fun h ↦ hu (Finset.mem_union_left _ h))
      K'_F_loc K'_F (fun _ ↦ Iff.rfl)
      (fun u hu ↦ le_of_eq (hK'_off_eq (fun h ↦ hu (Finset.mem_union_left _ h))
        (fun h ↦ hu (Finset.mem_union_right _ (by simpa [Ram_aux] using h)))))
      (fun u _ g hg ↦ hK'_in_Q u g hg)
  obtain ⟨f_aux, lam_aux, hf_mem, hf_ne, hf_Uv, hf_Uaux, hf_Toff⟩ :=
    exists_ram_aux_stabilization Q hx Ram_aux Ram_fin.nodup_toList
      (fun u hu ↦ ((hRam_mem u).mp hu).1) x_aux
      (fun u hu ↦ by
        dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
        exact (val_localNormAt_eq (hw_aux_spec hu).1 (hw_aux_spec hu).2.1
          (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u)))
      K'_F_loc K'_F (fun _ ↦ Iff.rfl) hK'_F_le
      ⟨r', hr', _, _, hU₂_unit, hU₂_cong, hK'_F_v_eq⟩
      (fun u hu ↦ ⟨_, _, haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩) (fun _ ↦ hK'_off_eq)
  have hnot_ram {u : New.FinPlace F} (huSL : ∀ w : New.FinPlace L, w.below F = u → w ∉ S_L) :
      u ∉ Ram_aux := fun hu ↦
    huSL (w_aux u) (hw_aux_spec hu).1
      ((hmem_SL (w_aux u)).mpr (by rw [(hw_aux_spec hu).1]; exact Or.inr hu))
  refine ⟨⟨𝒪_L, K_L, S_L, r_w, r', max r' r_w, K'_F, K'_F_loc, K_L_loc, Ram_aux, w_aux, x_aux,
    x_L, hx_L, η, hη_open, hη_pow, hη_prin, hη_norm, hK_L_open, fun _ hg ↦ hg.1, h𝒪_L w_v,
    ?_, (hmem_SL w_v).mpr (Or.inl (hw_v ▸ Q.v_mem_S)), fun w hw ↦ (hmem_SL w).mpr (Or.inl hw),
    ?_, hr_w, hr', le_rfl, ?_, fun _ ↦ Iff.rfl, hK_L_wv_eq, hK_L_loc_order,
    hK'_F_open, hK'_F_le, fun _ ↦ Iff.rfl, ?_, ?_, ⟨hU₂_unit, hU₂_cong, hω_U₂, hK'_F_v_eq⟩,
    Ram_fin.nodup_toList, ?_, ?_, ?_, f_aux, lam_aux, hf_mem, hf_ne, hf_Uv, hf_Uaux,
    fun u huS huSL ↦ hf_Toff u huS (hnot_ram huSL)⟩⟩
  · have hcomp : ∀ (g : (baseChangeQuat Q.D L).QuatAdelic) (hg : g ∈ K_L) (w : New.FinPlace L),
        Units.map (φ_L w).toMonoidHom ((baseChangeQuat Q.D L).evalAt w (galoisAdelic Q.D σ g)) ∈
          K_L_loc w := by
      intro g hg w
      rw [baseChangeFinSplit_evalAt_galoisAdelic]
      have hmem := hg.2 (w.comap σ.toRingHom)
      have hgal := galois_map_local_levels σ w
      dsimp only [K_L_loc] at hmem ⊢
      rw [comap_below_eq σ w] at hmem
      split_ifs at hmem ⊢
      · exact (hgal r_w _).2.1 hmem
      · exact (hgal (m_split (w.below F)) _).2.2 hmem
      · exact (hgal 1 _).2.1 hmem
      · exact (hgal 0 _).1 hmem
    intro g hg
    refine ⟨fun w ↦ ⟨by simpa using hK_L_loc_order w _ (hcomp g hg w), by
      rw [← map_inv (galoisAdelic Q.D σ)]
      simpa using hK_L_loc_order w _ (hcomp g⁻¹ (inv_mem hg) w)⟩, hcomp g hg⟩
  · intro w hw
    have hw' := mt (hmem_SL w).mpr hw; push Not at hw'
    have hwv : w.below F ≠ v := fun h ↦ hw'.1 (h ▸ Q.v_mem_S)
    have hloc : K_L_loc w = locMaxCompact w := by
      simp only [K_L_loc, hwv, ↓reduceIte, hw'.1, hw'.2]
    exact isMaximalCompactAt_of_isLocalLevelAt <| hloc ▸
      isLocalLevelAt_of_restrictedLevel (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc K_L
        (fun _ ↦ Iff.rfl) w (hK_L_loc_order w)
  · exact hK_L_wv_eq ▸ isLocalLevelAt_of_restrictedLevel
      (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc K_L (fun _ ↦ Iff.rfl) w_v (hK_L_loc_order w_v)
  · intro u g hg
    by_cases huv : u = v
    · subst huv; rw [hK'_F_v_eq] at hg
      obtain ⟨M, hM⟩ := locGamma0_le_locMaxCompact u r' hg.1
      exact (Q.localOrder_at_v _).mpr ⟨M.val, by simpa using congrArg Units.val hM⟩
    · exact localOrder_mem_of_singleQuatUnit_mem Q.D Q.𝒪 Q.K Q.K_le u (Q.φ u) (hK'_in_Q u g hg)
  · intro u huS huv w hw
    have hF_eq := hK'_split_eq huv huS
    have hL_eq : K_L_loc w = locPrincipalCong w (m_split u) := by
      simp only [K_L_loc, hw, huv, ↓reduceIte, huS]
    refine ⟨fun z hz ↦ hm_ω u z (hF_eq ▸ hz), fun g ↦ ?_⟩
    rw [hF_eq, hL_eq]
    have hram : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
      obtain ⟨_, ⟨w₁, w₂, hne, hw₁, hw₂⟩⟩ := hS_split u huS huv
      rcases prime_galois_place_trichotomy hp hdeg u with ⟨_, h⟩ | h | ⟨w₀, _, _, _, huniq⟩
      · exact (h w hw).2
      · exact (h w hw).2
      · exfalso; exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
    exact locPrincipalCong_map_locMap_iff hw hram (m_split u) g
  · intro u hu
    obtain ⟨huS, _⟩ := (hRam_mem u).mp hu
    have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
    obtain ⟨hwu, hq, _, huniq⟩ := hw_aux_spec hu
    refine ⟨huS, hwu, hq, (hmem_SL (w_aux u)).mpr (by rw [hwu]; exact Or.inr hu), ?_, huniq, ?_, hwu, ?_,
      haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩
    · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
      exact (val_localNormAt_eq hwu hq (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u))
    · dsimp only [K_L_loc]; simp [hwu, huv, huS, hu]
    · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
  · intro u huS huR
    refine ⟨hK'_off_eq huS huR, fun w hw ↦ ⟨mt (hmem_SL w).mp (by rw [hw]; push Not; exact ⟨huS, huR⟩),
      by have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
         simp only [K_L_loc, hw, huv, ↓reduceIte, huS, huR]⟩, ?_⟩
    rcases prime_galois_place_trichotomy hp hdeg u with ⟨hsplit, hq⟩ | h | ⟨w₀, hw₀, _, hram, _⟩
    · exact Or.inl ⟨hsplit, fun w hw ↦ (hq w hw).1⟩
    · exact Or.inr fun w hw ↦ (h w hw).1
    · exfalso; exact huR ((hRam_mem u).mpr ⟨huS, w₀, hw₀, hram ▸ hp.one_lt⟩)
  · intro u huS huSL
    have hloc := hK'_off_eq huS (hnot_ram huSL)
    exact isMaximalCompactAt_of_isLocalLevelAt <| hloc ▸
      isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F (fun _ ↦ Iff.rfl) u
        (fun g hg ↦ localOrder_mem_of_singleQuatUnit_mem Q.D Q.𝒪 Q.K Q.K_le u (Q.φ u)
          (hK'_in_Q u g hg))

end OrderLevelSetup

end Lib.HilbertGalois.BaseChange
