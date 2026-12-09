module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.LocalTameMatching
import Lib.HilbertGalois.BaseChange.LocalTameNorm
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrder
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrderAux
import Lib.HilbertGalois.BaseChange.QuatClassFieldChar
import Lib.HilbertGalois.BaseChange.QuatClassFieldLocal
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrderAdelicLevel
import Lib.HilbertGalois.BaseChange.QuatOrderStabilization
import Lib.HilbertGalois.BaseChange.V0OrderLevelSetupAux
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# `v₀`-regularized level, order, and `f_aux` setup

Constructs `S : TwistedTraceSetup Q p σ w_v hw_v x` with `S.K'_F_loc v₀ = locK1 v₀ r_v0`
and `S.K_L_loc w = locK1 w r_v0` at all `w ∣ v₀`, preserving `U_{v₀}`-eigenvalue `α_v0` on `S.f_aux`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0OrderLevelSetup

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- Constructs `S : TwistedTraceSetup Q p σ w_v hw_v x` keeping `locK1 v₀ r_v0` at `v₀ ∈ Q.S \ {v}`
and preserving `quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F S.f_aux = α_v0 • S.f_aux`. -/
theorem exists_v0_twisted_trace_level_setup {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hlev_v0 : IsLocalLevelAt Q.D Q.K v₀ (Q.φ v₀) (locK1 v₀ r_v0))
    (α_v0 : ℂ) (hU_v0 : quatHeckeU Q.D v₀ (Q.φ v₀) Q.K Q.f_D = α_v0 • Q.f_D)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hx_norm : x ∈ (localNormAt hw_v).range)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal →
      u ∈ Q.S ∨ ∀ w : New.FinPlace L, w.below F = u → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∃ S : TwistedTraceSetup Q p σ w_v hw_v x,
      S.K'_F_loc v₀ = locK1 v₀ r_v0 ∧
      (∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0) ∧
      quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F S.f_aux = α_v0 • S.f_aux ∧
      (∀ u ∈ S.Ram_aux, (p : 𝓞 F) ∉ u.asIdeal) := by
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
      (fun hp_mem ↦ by
        rcases hS_tame u (Or.inr hp_mem) with huQ | hu_unram
        · exact ((hRam_mem u).mp hu).1 huQ
        · obtain ⟨_, w₀, hw₀, hram0⟩ := (hRam_mem u).mp hu; exact hram0.ne' (hu_unram w₀ hw₀))
      σ hσ_ord ((hw_aux_spec hu).2.2.2 _ ((comap_below_eq_v0 σ (w_aux u)).trans (hw_aux_spec hu).1))
  let K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)) := fun u ↦
    if huv : u = v then
      huv ▸ locWildLevel v r' (localNormAt hw_v).range
        ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong
    else if u = v₀ then locK1 u r_v0
    else if u ∈ Q.S then locPrincipalCong u (m_split u)
    else if hu : u ∈ Ram_aux then
      locWildLevel u 1 (localNormAt (hw_aux_spec hu).1).range
        ((locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1))
        (haux_unit hu) (haux_cong hu)
    else locMaxCompact u
  let K'_F : Subgroup Q.D.QuatAdelic := restrictedSubgroup_v0 Q.D Q.𝒪 Q.φ K'_F_loc
  let φ_L : ∀ w : New.FinPlace L, (baseChangeQuat Q.D L).atFinPlace w ≃ₐ[New.LocField w]
      Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
  let K_L_loc : ∀ w : New.FinPlace L, Subgroup (GL (Fin 2) (New.LocField w)) := fun w ↦
    if w.below F = v then locK1 w r_w
    else if w.below F = v₀ then locK1 w r_v0
    else if w.below F ∈ Q.S then locPrincipalCong w (m_split (w.below F))
    else if w.below F ∈ Ram_aux then locK1 w 1
    else locMaxCompact w
  let K_L : Subgroup (baseChangeQuat Q.D L).QuatAdelic :=
    restrictedSubgroup_v0 (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc
  have hK_L_loc_max (w : New.FinPlace L) : K_L_loc w ≤ locMaxCompact w := by
    dsimp only [K_L_loc]; split_ifs
    · exact locK1_le_locMaxCompact_v0 w r_w
    · exact locK1_le_locMaxCompact_v0 w r_v0
    · exact fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩
    · exact locK1_le_locMaxCompact_v0 w 1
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
      have hwv0 : w.below F ≠ v₀ := fun h ↦ hw'.1 (h ▸ hv₀_S)
      simp only [K_L_loc, hwv, hwv0, ↓reduceIte, hw'.1, hw'.2]
    · dsimp only [K_L_loc]; split_ifs
      · exact isOpen_of_locPrincipalCong_le w _ hr_w (locPrincipalCong_le_locK1_v0 w r_w)
      · exact isOpen_of_locPrincipalCong_le w _ hr_v0 (locPrincipalCong_le_locK1_v0 w r_v0)
      · exact isOpen_of_locPrincipalCong_le w _ (hm_pos _) le_rfl
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (locPrincipalCong_le_locK1_v0 w 1)
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩)
  have hK'_in_Q (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)) (hg : g ∈ K'_F_loc u) :
      Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom g) ∈ Q.K := by
    dsimp only [K'_F_loc] at hg; split_ifs at hg with huv huv0 huS huR
    · subst huv
      rcases hg with ⟨⟨M, rfl, hg10⟩, _, a, haU₂, ha11⟩
      exact Q.level_at_v.1 _ ⟨⟨M, rfl, hg10.trans (WithZero.exp_le_exp.mpr (by omega))⟩,
        by rw [← ha11]; exact hU₂_rv a haU₂⟩
    · subst huv0; exact hlev_v0.1 g hg
    · exact hm_K u g hg
    · obtain ⟨M, rfl⟩ := locGamma0_le_locMaxCompact u 1 hg.1
      exact (Q.maxCompact_off u huS).1 M
    · obtain ⟨M, rfl⟩ := hg; exact (Q.maxCompact_off u huS).1 M
  have hK'_F_v_eq : K'_F_loc v = locWildLevel v r' (localNormAt hw_v).range
      ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong := by
    dsimp only [K'_F_loc]; simp
  have hK'_F_v0_eq : K'_F_loc v₀ = locK1 v₀ r_v0 := by
    dsimp only [K'_F_loc]; simp [hv₀_ne]
  have hK'_split_eq {u : New.FinPlace F} (huv : u ≠ v) (huv0 : u ≠ v₀) (huS : u ∈ Q.S) :
      K'_F_loc u = locPrincipalCong u (m_split u) := by
    dsimp only [K'_F_loc]; simp [huv, huv0, huS]
  have hK'_ram_eq {u : New.FinPlace F} (hu : u ∈ Ram_aux) :
      K'_F_loc u = locWildLevel u 1 (localNormAt (hw_aux_spec hu).1).range
        ((locUnitCong (w_aux u) 1 one_pos).map (localNormAt (hw_aux_spec hu).1))
        (haux_unit hu) (haux_cong hu) := by
    have huS : u ∉ Q.S := ((hRam_mem u).mp hu).1
    have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
    have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
    dsimp only [K'_F_loc]; simp [huv, huv0, huS, hu]
  have hK'_off_eq {u : New.FinPlace F} (huS : u ∉ Q.S) (huR : u ∉ Ram_aux) :
      K'_F_loc u = locMaxCompact u := by
    have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
    have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
    dsimp only [K'_F_loc]; simp [huv, huv0, huS, huR]
  have hK_L_wv_eq : K_L_loc w_v = locK1 w_v r_w := by
    dsimp only [K_L_loc]; simp [hw_v]
  have hK_L_v0_eq : ∀ w : New.FinPlace L, w.below F = v₀ → K_L_loc w = locK1 w r_v0 := fun w hw ↦ by
    dsimp only [K_L_loc]; simp [hw, hv₀_ne]
  have hK'_F_open : IsOpen (K'_F : Set Q.D.QuatAdelic) := by
    refine isOpen_restrictedLevel Q.D Q.𝒪 Q.φ (Q.S ∪ Ram_fin) K'_F_loc K'_F (fun _ ↦ Iff.rfl)
      (fun u hu y hy ↦ (localOrder_eq_matInt_of_isMaximalCompactAt Q.D Q.𝒪 Q.K u (Q.φ u) Q.K_le
        (Q.maxCompact_off u fun h ↦ hu (Finset.mem_union_left _ h)) y).mp hy)
      (fun u hu ↦ hK'_off_eq (fun h ↦ hu (Finset.mem_union_left _ h))
        (fun h ↦ hu (Finset.mem_union_right _ (by simpa [Ram_aux] using h)))) (fun u _ ↦ ?_)
    · dsimp only [K'_F_loc]; split_ifs with huv _ _ huR
      · subst huv; exact isOpen_of_locPrincipalCong_le u _ hr'
          (locPrincipalCong_le_locWildLevel u hr' (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
            hU₂_unit hU₂_cong)
      · exact isOpen_of_locPrincipalCong_le u _ hr_v0 (locPrincipalCong_le_locK1_v0 u r_v0)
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
  have hv0_open : IsOpen (locK1 v₀ r_v0 : Set (GL (Fin 2) (New.LocField v₀))) :=
    charTrivAux_isOpen_of_isLocalLevelAt Q.D Q.K Q.K_open v₀ (Q.φ v₀) (locK1 v₀ r_v0) hlev_v0
  have hv0_cpt : IsCompact (locK1 v₀ r_v0 : Set (GL (Fin 2) (New.LocField v₀))) :=
    charTrivAux_isCompact_of_isOpen_of_localOrder Q.D Q.𝒪 v₀ (Q.φ v₀) (locK1 v₀ r_v0) hv0_open
      fun g hg ↦ localOrder_mem_of_singleQuatUnit_mem_v0 Q.D Q.𝒪 Q.K Q.K_le v₀ (Q.φ v₀) (hlev_v0.1 g hg)
  have : Finite (DecompQuotient (locK1 v₀ r_v0) (locK1 v₀ r_v0) (TauCeti.diagGL ![New.uniformizer v₀, 1])) :=
    finite_decompQuotient_loc hv0_open hv0_cpt _
  let _ := Fintype.ofFinite (DecompQuotient (locK1 v₀ r_v0) (locK1 v₀ r_v0) (TauCeti.diagGL ![New.uniformizer v₀, 1]))
  let U0_sum (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) : DefiniteQuatFn Q.D (QuatWeight.parallel k) :=
    ∑ q : DecompQuotient (locK1 v₀ r_v0) (locK1 v₀ r_v0) (TauCeti.diagGL ![New.uniformizer v₀, 1]),
      quatRightTranslate (quatLocEmb Q.D v₀ (Q.φ v₀) (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) f
  have hP0 : U0_sum Q.f_D = α_v0 • Q.f_D := by
    have heq := quatHeckeOp_eq_sum_decomp_v0 hlev_v0 (TauCeti.diagGL ![New.uniformizer v₀, 1]) Q.f_D_mem.1.2.2
    rw [quatLocEmb_diagGL] at heq; exact heq.symm.trans hU_v0
  have hP_step : ∀ (u : New.FinPlace F) (_ : u ∈ Ram_aux) (c₁ c₂ : ℂ)
      (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)), U0_sum f = α_v0 • f →
      U0_sum (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 (x_aux u)) f) =
        α_v0 • (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 (x_aux u)) f) :=
    fun u hu c₁ c₂ f hfP ↦ U0_sum_preserving_step α_v0
      (fun (h : v₀ = u) ↦ ((hRam_mem u).mp hu).1 (h ▸ hv₀_S)) (x_aux u) c₁ c₂ f hfP
  obtain ⟨f_aux, lam_aux, hf_mem, hf_ne, hf_U0sum, hf_Uv, hf_Uaux, hf_Toff⟩ :=
    exists_ram_aux_stabilization_preserving Q hx Ram_aux Ram_fin.nodup_toList
      (fun u hu ↦ ((hRam_mem u).mp hu).1) x_aux
      (fun u hu ↦ by
        dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
        exact (val_localNormAt_eq (hw_aux_spec hu).1 (hw_aux_spec hu).2.1
          (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u)))
      K'_F_loc K'_F (fun _ ↦ Iff.rfl) hK'_F_le
      ⟨r', hr', _, _, hU₂_unit, hU₂_cong, hK'_F_v_eq⟩
      (fun u hu ↦ ⟨_, _, haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩) (fun _ ↦ hK'_off_eq)
      (fun f ↦ U0_sum f = α_v0 • f) hP0 hP_step
  have hnot_ram {u : New.FinPlace F} (huSL : ∀ w : New.FinPlace L, w.below F = u → w ∉ S_L) :
      u ∉ Ram_aux := fun hu ↦
    huSL (w_aux u) (hw_aux_spec hu).1
      ((hmem_SL (w_aux u)).mpr (by rw [(hw_aux_spec hu).1]; exact Or.inr hu))
  have hord_F : ∀ (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)), g ∈ K'_F_loc u →
      (Q.φ u).symm g.val ∈ Q.D.localOrder Q.𝒪 u := by
    intro u g hg
    by_cases huv : u = v
    · subst huv; rw [hK'_F_v_eq] at hg
      obtain ⟨M, hM⟩ := locGamma0_le_locMaxCompact u r' hg.1
      exact (Q.localOrder_at_v _).mpr ⟨M.val, by simpa using congrArg Units.val hM⟩
    · exact localOrder_mem_of_singleQuatUnit_mem_v0 Q.D Q.𝒪 Q.K Q.K_le u (Q.φ u) (hK'_in_Q u g hg)
  let S : TwistedTraceSetup Q p σ w_v hw_v x :=
    { 𝒪_L := 𝒪_L, K_L := K_L, S_L := S_L, r_w := r_w, r' := r', r₀ := max r' r_w
      K'_F := K'_F, K'_F_loc := K'_F_loc, K_L_loc := K_L_loc, Ram_aux := Ram_aux
      w_aux := w_aux, x_aux := x_aux, x_L := x_L, hx_L := hx_L, η := η
      η_open := hη_open, η_pow := hη_pow, η_principal := hη_prin, η_localNorm := hη_norm
      K_L_open := hK_L_open, K_L_le := fun _ hg ↦ hg.1, localOrder_at_wv := h𝒪_L w_v
      K_L_gal := by
        have hcomp : ∀ (g : (baseChangeQuat Q.D L).QuatAdelic) (hg : g ∈ K_L) (w : New.FinPlace L),
            Units.map (φ_L w).toMonoidHom ((baseChangeQuat Q.D L).evalAt w (galoisAdelic Q.D σ g)) ∈
              K_L_loc w := fun g hg w ↦ by
          rw [baseChangeFinSplit_evalAt_galoisAdelic]
          have hmem := hg.2 (w.comap σ.toRingHom)
          have hgal := galois_map_local_levels σ w
          dsimp only [K_L_loc] at hmem ⊢; rw [comap_below_eq_v0 σ w] at hmem
          split_ifs at hmem ⊢
          · exact (hgal r_w _).2.1 hmem
          · exact (hgal r_v0 _).2.1 hmem
          · exact (hgal (m_split (w.below F)) _).2.2 hmem
          · exact (hgal 1 _).2.1 hmem
          · exact (hgal 0 _).1 hmem
        intro g hg
        exact ⟨fun w ↦ ⟨by simpa using hK_L_loc_order w _ (hcomp g hg w), by
          rw [← map_inv (galoisAdelic Q.D σ)]
          simpa using hK_L_loc_order w _ (hcomp g⁻¹ (inv_mem hg) w)⟩, hcomp g hg⟩
      wv_mem_SL := (hmem_SL w_v).mpr (Or.inl (hw_v ▸ Q.v_mem_S))
      S_sub_SL := fun w hw ↦ (hmem_SL w).mpr (Or.inl hw)
      maxCompact_off_SL := fun w hw ↦ by
        have hw' := mt (hmem_SL w).mpr hw; push Not at hw'
        have hwv : w.below F ≠ v := fun h ↦ hw'.1 (h ▸ Q.v_mem_S)
        have hwv0 : w.below F ≠ v₀ := fun h ↦ hw'.1 (h ▸ hv₀_S)
        have hloc : K_L_loc w = locMaxCompact w := by
          simp only [K_L_loc, hwv, hwv0, ↓reduceIte, hw'.1, hw'.2]
        exact isMaximalCompactAt_of_isLocalLevelAt_v0 <| hloc ▸
          isLocalLevelAt_of_restrictedLevel (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc K_L
            (fun _ ↦ Iff.rfl) w (hK_L_loc_order w)
      r_w_pos := hr_w, r'_pos := hr', r₀_ge := le_rfl
      level_at_wv := hK_L_wv_eq ▸ isLocalLevelAt_of_restrictedLevel
        (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc K_L (fun _ ↦ Iff.rfl) w_v (hK_L_loc_order w_v)
      K_L_prod := fun _ ↦ Iff.rfl, K_L_loc_wv := hK_L_wv_eq, K_L_loc_order := hK_L_loc_order
      K'_F_open := hK'_F_open, K'_F_le := hK'_F_le, K'_F_prod := fun _ ↦ Iff.rfl
      K'_F_loc_order := hord_F
      K'_F_loc_le_K_L_split := fun u huS huv w hw ↦ by
        have hram : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
          obtain ⟨_, ⟨w₁, w₂, hne, hw₁, hw₂⟩⟩ := hS_split u huS huv
          rcases prime_galois_place_trichotomy hp hdeg u with ⟨_, h⟩ | h | ⟨w₀, _, _, _, huniq⟩
          · exact (h w hw).2
          · exact (h w hw).2
          · exfalso; exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
        by_cases huv0 : u = v₀
        · subst huv0
          rw [hK'_F_v0_eq, hK_L_v0_eq w hw]
          refine ⟨fun z hz ↦ ?_, fun g ↦ locK1_map_locMap_iff hw hram r_v0 g⟩
          have hmem : Q.D.scalarAdelic (New.locIdele u z) ∈ Q.K := by
            have hsc : Q.D.scalarAdelic (New.locIdele u z) =
                Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom
                  (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) := by
              rw [← quatLocEmb_scalar (D := Q.D) (u := u) (φ_u := Q.φ u) z]; rfl
            rw [hsc]; exact hlev_v0.1 _ hz
          obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne
          have hω := Q.f_D_mem.2 (New.locIdele u z) g
          rw [Q.f_D_mem.1.2.2 _ hmem g] at hω
          exact Units.ext (smul_left_injective ℂ hg (by simpa [one_smul] using hω.symm))
        · have hF_eq := hK'_split_eq huv huv0 huS
          have hL_eq : K_L_loc w = locPrincipalCong w (m_split u) := by
            simp only [K_L_loc, hw, huv, huv0, ↓reduceIte, huS]
          rw [hF_eq, hL_eq]
          exact ⟨fun z hz ↦ hm_ω u z hz, fun g ↦ locPrincipalCong_map_locMap_iff hw hram (m_split u) g⟩
      K'_F_loc_v := ⟨hU₂_unit, hU₂_cong, hω_U₂, hK'_F_v_eq⟩
      Ram_aux_nodup := Ram_fin.nodup_toList
      Ram_aux_props := fun u hu ↦ by
        obtain ⟨huS, _⟩ := (hRam_mem u).mp hu
        have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
        have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
        obtain ⟨hwu, hq, _, huniq⟩ := hw_aux_spec hu
        refine ⟨huS, hwu, hq, (hmem_SL (w_aux u)).mpr (by rw [hwu]; exact Or.inr hu), ?_, huniq,
          ?_, hwu, ?_, haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩
        · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
          exact (val_localNormAt_eq hwu hq (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u))
        · dsimp only [K_L_loc]; simp [hwu, huv, huv0, huS, hu]
        · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
      unram_off_SL := fun u huS huR ↦ by
        refine ⟨hK'_off_eq huS huR, fun w hw ↦ ⟨mt (hmem_SL w).mp (by rw [hw]; push Not; exact ⟨huS, huR⟩),
          by have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
             have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
             simp only [K_L_loc, hw, huv, huv0, ↓reduceIte, huS, huR]⟩, ?_⟩
        rcases prime_galois_place_trichotomy hp hdeg u with ⟨hsplit, hq⟩ | h | ⟨w₀, hw₀, _, hram, _⟩
        · exact Or.inl ⟨hsplit, fun w hw ↦ (hq w hw).1⟩
        · exact Or.inr fun w hw ↦ (h w hw).1
        · exfalso; exact huR ((hRam_mem u).mpr ⟨huS, w₀, hw₀, hram ▸ hp.one_lt⟩)
      maxCompact_F_off := fun u huS huSL ↦ by
        have hloc := hK'_off_eq huS (hnot_ram huSL)
        exact isMaximalCompactAt_of_isLocalLevelAt_v0 <| hloc ▸
          isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F (fun _ ↦ Iff.rfl) u (hord_F u)
      f_aux := f_aux, lam_aux := lam_aux, f_aux_mem := hf_mem, f_aux_ne := hf_ne
      f_aux_U_v := hf_Uv, f_aux_U_aux := hf_Uaux
      f_aux_T_off := fun u huS huSL ↦ hf_Toff u huS (hnot_ram huSL) }
  have hlev_S_v0 : IsLocalLevelAt Q.D S.K'_F v₀ (Q.φ v₀) (locK1 v₀ r_v0) := by
    have h := isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F (fun _ ↦ Iff.rfl) v₀ (hord_F v₀)
    simpa [S, hK'_F_v0_eq] using h
  have hU_faux : quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F S.f_aux = α_v0 • S.f_aux := by
    have heq := quatHeckeOp_eq_sum_decomp_v0 hlev_S_v0 (TauCeti.diagGL ![New.uniformizer v₀, 1])
      S.f_aux_mem.1.2.2
    rw [quatLocEmb_diagGL] at heq
    exact heq.trans hf_U0sum
  exact ⟨S, hK'_F_v0_eq, hK_L_v0_eq, hU_faux, fun u hu hp_mem ↦ by
    rcases hS_tame u (Or.inr hp_mem) with huQ | hu_unram
    · exact ((hRam_mem u).mp hu).1 huQ
    · obtain ⟨_, w₀, hw₀, hram0⟩ := (hRam_mem u).mp hu; exact hram0.ne' (hu_unram w₀ hw₀)⟩

end V0OrderLevelSetup

end Lib.HilbertGalois.BaseChange
