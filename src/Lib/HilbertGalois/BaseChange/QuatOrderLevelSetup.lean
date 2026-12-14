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
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrderAdelicLevel
import Lib.HilbertGalois.BaseChange.QuatOrderStabilization
import Lib.HilbertGalois.BaseChange.V0OrderLevelSetupAux

/-!
# Construction of level, order, and `f_aux` setup for twisted base change

Assembles `QuatClassFieldChar`, `QuatBaseChangeOrder`, `QuatOrderAdelicLevel`,
`QuatOrderStabilization`, and `LocalTameMatching` into `TwistedTraceSetup Q p σ w_v hw_v x`,
covering both:
* `exists_twisted_trace_level_setup` (`q₀`-independent level with principal congruence subgroups at
  `Q.S \ {v}`), and
* `exists_v0_twisted_trace_level_setup` (`U_{v₀}`-regularized level preserving `locK1 v₀ r_v0`
  and `U_{v₀}`-eigenvalue `α_v0` at a split place `v₀ ∈ Q.S \ {v}`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section OrderLevelSetup

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- Optional second split place `v₀ ∈ Q.S \ {v}` whose `locK1 v₀ r_v0` level and `U_{v₀}`
eigenvalue `α_v0` are preserved by the stabilized test form `S.f_aux`. -/
private structure V0LevelSpec {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v) where
  v₀ : New.FinPlace F
  hv₀_S : v₀ ∈ Q.S
  hv₀_ne : v₀ ≠ v
  r_v0 : ℕ
  hr_v0 : 0 < r_v0
  hlev_v0 : IsLocalLevelAt Q.D Q.K v₀ (Q.φ v₀) (locK1 v₀ r_v0)
  α_v0 : ℂ
  hU_v0 : quatHeckeU Q.D v₀ (Q.φ v₀) Q.K Q.f_D = α_v0 • Q.f_D

private noncomputable def v0U0Sum {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (sp : V0LevelSpec Q) (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) :
    DefiniteQuatFn Q.D (QuatWeight.parallel k) :=
  have hv0_open : IsOpen (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isOpen_of_isLocalLevelAt Q.D Q.K Q.K_open sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) sp.hlev_v0
  have hv0_cpt : IsCompact (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isCompact_of_isOpen_of_localOrder Q.D Q.𝒪 sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) hv0_open fun g hg ↦
        localOrder_mem_of_singleQuatUnit_mem_v0 Q.D Q.𝒪 Q.K Q.K_le sp.v₀ (Q.φ sp.v₀)
          (sp.hlev_v0.1 g hg)
  have _ : Finite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
      (TauCeti.diagGL ![New.uniformizer sp.v₀, 1])) :=
    finite_decompQuotient_loc hv0_open hv0_cpt _
  let _ := Fintype.ofFinite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
    (TauCeti.diagGL ![New.uniformizer sp.v₀, 1]))
  ∑ q : DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
      (TauCeti.diagGL ![New.uniformizer sp.v₀, 1]),
    quatRightTranslate (quatLocEmb Q.D sp.v₀ (Q.φ sp.v₀)
      (q.out.1 * TauCeti.diagGL ![New.uniformizer sp.v₀, 1])) f

private lemma quatHeckeU_eq_v0U0Sum {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v) (sp : V0LevelSpec Q)
    {K : Subgroup Q.D.QuatAdelic}
    (hlev : IsLocalLevelAt Q.D K sp.v₀ (Q.φ sp.v₀) (locK1 sp.v₀ sp.r_v0))
    {f : DefiniteQuatFn Q.D (QuatWeight.parallel k)} (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    quatHeckeU Q.D sp.v₀ (Q.φ sp.v₀) K f = v0U0Sum Q sp f := by
  have hv0_open : IsOpen (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isOpen_of_isLocalLevelAt Q.D Q.K Q.K_open sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) sp.hlev_v0
  have hv0_cpt : IsCompact (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isCompact_of_isOpen_of_localOrder Q.D Q.𝒪 sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) hv0_open fun g hg ↦
        localOrder_mem_of_singleQuatUnit_mem_v0 Q.D Q.𝒪 Q.K Q.K_le sp.v₀ (Q.φ sp.v₀)
          (sp.hlev_v0.1 g hg)
  have _ : Finite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
      (TauCeti.diagGL ![New.uniformizer sp.v₀, 1])) :=
    finite_decompQuotient_loc hv0_open hv0_cpt _
  let _ := Fintype.ofFinite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
    (TauCeti.diagGL ![New.uniformizer sp.v₀, 1]))
  have heq := quatHeckeOp_eq_sum_decomp_v0 hlev (TauCeti.diagGL ![New.uniformizer sp.v₀, 1]) hf
  rw [quatLocEmb_diagGL] at heq
  exact heq

private lemma v0U0Sum_preserving_step {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v) (sp : V0LevelSpec Q)
    {u : New.FinPlace F} (huv0 : sp.v₀ ≠ u) (x_u : (New.LocField u)ˣ)
    (c₁ c₂ : ℂ) (f : DefiniteQuatFn Q.D (QuatWeight.parallel k))
    (hfP : v0U0Sum Q sp f = sp.α_v0 • f) :
    v0U0Sum Q sp (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 x_u) f) =
      sp.α_v0 • (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 x_u) f) := by
  have hv0_open : IsOpen (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isOpen_of_isLocalLevelAt Q.D Q.K Q.K_open sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) sp.hlev_v0
  have hv0_cpt : IsCompact (locK1 sp.v₀ sp.r_v0 : Set (GL (Fin 2) (New.LocField sp.v₀))) :=
    charTrivAux_isCompact_of_isOpen_of_localOrder Q.D Q.𝒪 sp.v₀ (Q.φ sp.v₀)
      (locK1 sp.v₀ sp.r_v0) hv0_open fun g hg ↦
        localOrder_mem_of_singleQuatUnit_mem_v0 Q.D Q.𝒪 Q.K Q.K_le sp.v₀ (Q.φ sp.v₀)
          (sp.hlev_v0.1 g hg)
  have _ : Finite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
      (TauCeti.diagGL ![New.uniformizer sp.v₀, 1])) :=
    finite_decompQuotient_loc hv0_open hv0_cpt _
  let _ := Fintype.ofFinite (DecompQuotient (locK1 sp.v₀ sp.r_v0) (locK1 sp.v₀ sp.r_v0)
    (TauCeti.diagGL ![New.uniformizer sp.v₀, 1]))
  exact U0_sum_preserving_step sp.α_v0 huv0 x_u c₁ c₂ f hfP

private lemma exists_twisted_trace_level_setup_aux {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (spec : Option (V0LevelSpec Q))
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
      (∀ sp ∈ spec, S.K'_F_loc sp.v₀ = locK1 sp.v₀ sp.r_v0 ∧
        (∀ w : New.FinPlace L, w.below F = sp.v₀ → S.K_L_loc w = locK1 w sp.r_v0) ∧
        quatHeckeU Q.D sp.v₀ (Q.φ sp.v₀) S.K'_F S.f_aux = sp.α_v0 • S.f_aux) ∧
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
  let splitF (u : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField u)) :=
    match spec with
    | some sp => if u = sp.v₀ then locK1 u sp.r_v0 else locPrincipalCong u (m_split u)
    | none => locPrincipalCong u (m_split u)
  let splitL (w : New.FinPlace L) : Subgroup (GL (Fin 2) (New.LocField w)) :=
    match spec with
    | some sp => if w.below F = sp.v₀ then locK1 w sp.r_v0 else locPrincipalCong w (m_split (w.below F))
    | none => locPrincipalCong w (m_split (w.below F))
  have hsplitL_max (w : New.FinPlace L) : splitL w ≤ locMaxCompact w := by
    rcases spec with _ | sp <;> dsimp only [splitL]
    · exact fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩
    · split_ifs
      · exact locK1_le_locMaxCompact_v0 w sp.r_v0
      · exact fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩
  have hsplitL_open (w : New.FinPlace L) : IsOpen (splitL w : Set (GL (Fin 2) (New.LocField w))) := by
    rcases spec with _ | sp <;> dsimp only [splitL]
    · exact isOpen_of_locPrincipalCong_le w _ (hm_pos _) le_rfl
    · split_ifs
      · exact isOpen_of_locPrincipalCong_le w _ sp.hr_v0 (locPrincipalCong_le_locK1_v0 w sp.r_v0)
      · exact isOpen_of_locPrincipalCong_le w _ (hm_pos _) le_rfl
  have hsplitF_open (u : New.FinPlace F) : IsOpen (splitF u : Set (GL (Fin 2) (New.LocField u))) := by
    rcases spec with _ | sp <;> dsimp only [splitF]
    · exact isOpen_of_locPrincipalCong_le u _ (hm_pos u) le_rfl
    · split_ifs
      · exact isOpen_of_locPrincipalCong_le u _ sp.hr_v0 (locPrincipalCong_le_locK1_v0 u sp.r_v0)
      · exact isOpen_of_locPrincipalCong_le u _ (hm_pos u) le_rfl
  have hsplitF_in_Q (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)) (hg : g ∈ splitF u) :
      Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom g) ∈ Q.K := by
    rcases spec with _ | sp <;> dsimp only [splitF] at hg
    · exact hm_K u g hg
    · split_ifs at hg with hu0
      · subst hu0; exact sp.hlev_v0.1 g hg
      · exact hm_K u g hg
  let K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)) := fun u ↦
    if huv : u = v then
      huv ▸ locWildLevel v r' (localNormAt hw_v).range
        ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong
    else if u ∈ Q.S then splitF u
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
    else if w.below F ∈ Q.S then splitL w
    else if w.below F ∈ Ram_aux then locK1 w 1
    else locMaxCompact w
  let K_L : Subgroup (baseChangeQuat Q.D L).QuatAdelic :=
    restrictedSubgroup_v0 (baseChangeQuat Q.D L) 𝒪_L φ_L K_L_loc
  have hK_L_loc_max (w : New.FinPlace L) : K_L_loc w ≤ locMaxCompact w := by
    dsimp only [K_L_loc]; split_ifs
    · exact locK1_le_locMaxCompact_v0 w r_w
    · exact hsplitL_max w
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
      simp only [K_L_loc, hwv, ↓reduceIte, hw'.1, hw'.2]
    · dsimp only [K_L_loc]; split_ifs
      · exact isOpen_of_locPrincipalCong_le w _ hr_w (locPrincipalCong_le_locK1_v0 w r_w)
      · exact hsplitL_open w
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (locPrincipalCong_le_locK1_v0 w 1)
      · exact isOpen_of_locPrincipalCong_le w _ one_pos (fun _ ⟨M, hM, _⟩ ↦ ⟨M, hM⟩)
  have hK'_in_Q (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)) (hg : g ∈ K'_F_loc u) :
      Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom g) ∈ Q.K := by
    dsimp only [K'_F_loc] at hg; split_ifs at hg with huv huS huR
    · subst huv
      rcases hg with ⟨⟨M, rfl, hg10⟩, _, a, haU₂, ha11⟩
      exact Q.level_at_v.1 _ ⟨⟨M, rfl, hg10.trans (WithZero.exp_le_exp.mpr (by omega))⟩,
        by rw [← ha11]; exact hU₂_rv a haU₂⟩
    · exact hsplitF_in_Q u g hg
    · obtain ⟨M, rfl⟩ := locGamma0_le_locMaxCompact u 1 hg.1
      exact (Q.maxCompact_off u huS).1 M
    · obtain ⟨M, rfl⟩ := hg; exact (Q.maxCompact_off u huS).1 M
  have hK'_F_v_eq : K'_F_loc v = locWildLevel v r' (localNormAt hw_v).range
      ((locUnitCong w_v r_w hr_w).map (localNormAt hw_v)) hU₂_unit hU₂_cong := by
    dsimp only [K'_F_loc]; simp
  have hK'_split_eq {u : New.FinPlace F} (huv : u ≠ v) (huS : u ∈ Q.S) : K'_F_loc u = splitF u := by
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
      · exact hsplitF_open u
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
  let P (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) : Prop :=
    ∀ sp ∈ spec, v0U0Sum Q sp f = sp.α_v0 • f
  have hP0 : P Q.f_D := fun sp _ ↦
    (quatHeckeU_eq_v0U0Sum Q sp sp.hlev_v0 Q.f_D_mem.1.2.2).symm.trans sp.hU_v0
  have hP_step : ∀ (u : New.FinPlace F) (_ : u ∈ Ram_aux) (c₁ c₂ : ℂ)
      (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)), P f →
      P (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 (x_aux u)) f) :=
    fun u hu c₁ c₂ f hfP sp hsp ↦ v0U0Sum_preserving_step Q sp
      (fun (h : sp.v₀ = u) ↦ ((hRam_mem u).mp hu).1 (h ▸ sp.hv₀_S)) (x_aux u) c₁ c₂ f (hfP sp hsp)
  obtain ⟨f_aux, lam_aux, hf_mem, hf_ne, hf_P, hf_Uv, hf_Uaux, hf_Toff⟩ :=
    exists_ram_aux_stabilization_preserving Q hx Ram_aux Ram_fin.nodup_toList
      (fun u hu ↦ ((hRam_mem u).mp hu).1) x_aux
      (fun u hu ↦ by
        dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
        exact (val_localNormAt_eq (hw_aux_spec hu).1 (hw_aux_spec hu).2.1
          (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u)))
      K'_F_loc K'_F (fun _ ↦ Iff.rfl) hK'_F_le
      ⟨r', hr', _, _, hU₂_unit, hU₂_cong, hK'_F_v_eq⟩
      (fun u hu ↦ ⟨_, _, haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩) (fun _ ↦ hK'_off_eq)
      P hP0 hP_step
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
          · rcases spec with _ | sp <;> dsimp only [splitL] at hmem ⊢ <;> rw [comap_below_eq_v0 σ w] at hmem
            · exact (hgal (m_split (w.below F)) _).2.2 hmem
            · split_ifs at hmem ⊢
              · exact (hgal sp.r_v0 _).2.1 hmem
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
        have hloc : K_L_loc w = locMaxCompact w := by
          simp only [K_L_loc, hwv, ↓reduceIte, hw'.1, hw'.2]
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
        have hF_eq := hK'_split_eq huv huS
        have hL_eq : K_L_loc w = splitL w := by
          simp only [K_L_loc, hw, huv, ↓reduceIte, huS]
        rw [hF_eq, hL_eq]
        rcases spec with _ | sp <;> dsimp only [splitF, splitL] <;> rw [hw]
        · exact ⟨fun z hz ↦ hm_ω u z hz, fun g ↦ locPrincipalCong_map_locMap_iff hw hram (m_split u) g⟩
        · by_cases huv0 : u = sp.v₀
          · simp only [huv0, ↓reduceIte]
            have hlev_u : IsLocalLevelAt Q.D Q.K u (Q.φ u) (locK1 u sp.r_v0) := huv0 ▸ sp.hlev_v0
            refine ⟨fun z hz ↦ ?_, fun g ↦ locK1_map_locMap_iff hw hram sp.r_v0 g⟩
            have hmem : Q.D.scalarAdelic (New.locIdele u z) ∈ Q.K := by
              have hsc : Q.D.scalarAdelic (New.locIdele u z) =
                  Q.D.singleQuatUnit u (Units.map (Q.φ u).symm.toMonoidHom
                    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) := by
                rw [← quatLocEmb_scalar (D := Q.D) (u := u) (φ_u := Q.φ u) z]; rfl
              rw [hsc]; exact hlev_u.1 _ hz
            obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne
            have hω := Q.f_D_mem.2 (New.locIdele u z) g
            rw [Q.f_D_mem.1.2.2 _ hmem g] at hω
            exact Units.ext (smul_left_injective ℂ hg (by simpa [one_smul] using hω.symm))
          · simp only [huv0, ↓reduceIte]
            exact ⟨fun z hz ↦ hm_ω u z hz, fun g ↦ locPrincipalCong_map_locMap_iff hw hram (m_split u) g⟩
      K'_F_loc_v := ⟨hU₂_unit, hU₂_cong, hω_U₂, hK'_F_v_eq⟩
      Ram_aux_nodup := Ram_fin.nodup_toList
      Ram_aux_props := fun u hu ↦ by
        obtain ⟨huS, _⟩ := (hRam_mem u).mp hu
        have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
        obtain ⟨hwu, hq, _, huniq⟩ := hw_aux_spec hu
        refine ⟨huS, hwu, hq, (hmem_SL (w_aux u)).mpr (by rw [hwu]; exact Or.inr hu), ?_, huniq,
          ?_, hwu, ?_, haux_unit hu, haux_cong hu, hK'_ram_eq hu⟩
        · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
          exact (val_localNormAt_eq hwu hq (New.uniformizer (w_aux u))).trans (New.v_uniformizer (w_aux u))
        · dsimp only [K_L_loc]; simp [hwu, huv, huS, hu]
        · dsimp only [x_aux]; simp only [hu, ↓reduceDIte]
      unram_off_SL := fun u huS huR ↦ by
        refine ⟨hK'_off_eq huS huR, fun w hw ↦ ⟨mt (hmem_SL w).mp (by rw [hw]; push Not; exact ⟨huS, huR⟩),
          by have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
             simp only [K_L_loc, hw, huv, ↓reduceIte, huS, huR]⟩, ?_⟩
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
  refine ⟨S, fun sp hsp ↦ ?_, fun u hu hp_mem ↦ ?_⟩
  · have hsp_eq : spec = some sp := Option.mem_def.mp hsp
    have hKF_v0 : S.K'_F_loc sp.v₀ = locK1 sp.v₀ sp.r_v0 := by
      change K'_F_loc sp.v₀ = locK1 sp.v₀ sp.r_v0
      rw [hK'_split_eq sp.hv₀_ne sp.hv₀_S]
      simp [splitF, hsp_eq]
    have hKL_v0 : ∀ w : New.FinPlace L, w.below F = sp.v₀ → S.K_L_loc w = locK1 w sp.r_v0 := fun w hw ↦ by
      change K_L_loc w = locK1 w sp.r_v0
      simp only [K_L_loc, hw, sp.hv₀_ne, ↓reduceIte, sp.hv₀_S, splitL, hsp_eq]
    have hlev_S_v0 : IsLocalLevelAt Q.D S.K'_F sp.v₀ (Q.φ sp.v₀) (locK1 sp.v₀ sp.r_v0) := by
      have h := isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F (fun _ ↦ Iff.rfl) sp.v₀ (hord_F sp.v₀)
      change IsLocalLevelAt Q.D K'_F sp.v₀ (Q.φ sp.v₀) (locK1 sp.v₀ sp.r_v0)
      rw [← show K'_F_loc sp.v₀ = locK1 sp.v₀ sp.r_v0 from hKF_v0]
      exact h
    have hU_faux : quatHeckeU Q.D sp.v₀ (Q.φ sp.v₀) S.K'_F S.f_aux = sp.α_v0 • S.f_aux :=
      (quatHeckeU_eq_v0U0Sum Q sp hlev_S_v0 S.f_aux_mem.1.2.2).trans (hf_P sp hsp)
    exact ⟨hKF_v0, hKL_v0, hU_faux⟩
  · rcases hS_tame u (Or.inr hp_mem) with huQ | hu_unram
    · exact ((hRam_mem u).mp hu).1 huQ
    · obtain ⟨_, w₀, hw₀, hram0⟩ := (hRam_mem u).mp hu; exact hram0.ne' (hu_unram w₀ hw₀)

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
    Nonempty (TwistedTraceSetup Q p σ w_v hw_v x) :=
  let ⟨S, _, _⟩ := exists_twisted_trace_level_setup_aux hk3 Q none hp hdeg σ hσ_ord w_v hw_v
    hw_v_q hw_v_uniq x hx hx_norm hS_split (fun u hu ↦ Or.inl (hS_tame u hu))
  ⟨S⟩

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
      (∀ u ∈ S.Ram_aux, (p : 𝓞 F) ∉ u.asIdeal) :=
  let sp : V0LevelSpec Q := ⟨v₀, hv₀_S, hv₀_ne, r_v0, hr_v0, hlev_v0, α_v0, hU_v0⟩
  let ⟨S, hsp, hRam⟩ := exists_twisted_trace_level_setup_aux hk3 Q (some sp) hp hdeg σ hσ_ord
    w_v hw_v hw_v_q hw_v_uniq x hx hx_norm hS_split hS_tame
  let ⟨h1, h2, h3⟩ := hsp sp rfl
  ⟨S, h1, h2, h3, hRam⟩

end OrderLevelSetup

end Lib.HilbertGalois.BaseChange
