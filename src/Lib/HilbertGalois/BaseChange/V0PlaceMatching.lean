module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorization
public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
public import Lib.HilbertGalois.BaseChange.V0OrbitalTestFn
public import Lib.HilbertGalois.BaseChange.V0PlaceMatchingAux
public import Lib.HilbertGalois.BaseChange.V0PlaceMatchingAux2
import Lib.HilbertGalois.BaseChange.LocalSplitMatching
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticMatching
import Lib.HilbertGalois.BaseChange.LocalUnramSplitMatching
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Place-by-place matching of global (twisted) orbital sums with `U_{v₀}^{M_{v₀}}`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0PlaceMatching

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

theorem v0_single_doubleCoset_matched_orbital_eq {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {σ : L ≃ₐ[F] L} (hσ_ord : orderOf σ = p)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_v0 : ∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (hC_v : ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
      (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
      IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ →
      γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
          (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
      C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
          (TauCeti.diagGL ![x ^ M, 1])) γ)
    (hC_aux : ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
      (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
      (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
      IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
          (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
      C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat Q.D L).Carrierˣ)
    (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let ZK_L : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
    let H_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ).map D_L.diagEmb
    let Z_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ ⊓ quatCenterSubgroup D_L).map D_L.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_δ : Set D_L.QuatAdelic) (ZK_L : Set D_L.QuatAdelic),
      ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct y.out • ZK_L)) : ℂ)⁻¹) *
        ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w)
          (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w)
          (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
            (D_L.evalAt w (y.out⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y.out)))) =
    open scoped Classical in
    if ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
        (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
        (2 * (p : ℤ)) ∣ (Valued.v
          (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det).log then
      (C_v * (S.Ram_aux.map C_aux).prod) * quatOrbitalVol Q.D Q.φ γ *
        ∏ᶠ u : New.FinPlace F,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
              (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u)) γ_u
    else 0 := by
  classical
  intro D_L ω_L ZK_L H_δ Z_δ
  let γ_of (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) :=
    Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
  let O_F (u : New.FinPlace F) : ℂ :=
    localOrbitalSum (locCentralizer (γ_of u)) (locCompactModCenter (γ_of u)) (S.K'_F_loc u)
      (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
        (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u)) (γ_of u)
  let c_u (u : New.FinPlace F) : ℂ := if u = v then C_v else if u ∈ S.Ram_aux then C_aux u else 1
  let f_loc (u : New.FinPlace F) : ℂ :=
    if u ∉ Q.S ∧ u ∉ S.Ram_aux ∧ (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) ∧
        ¬ (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log then 0
    else c_u u * O_F u
  have hreg_u (u : New.FinPlace F) : (γ_of u).val.trace ^ 2 ≠ 4 * (γ_of u).val.det := fun h ↦ by
    have htd := testFnAux_algEquiv_trace_det_quat (Q.φ u) (Q.D.evalAt u (Q.D.diagEmb γ)).val
    have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    have htr : (γ_of u).val.trace = algebraMap F (New.LocField u) (2 * γ.val.re) :=
      htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat])
    have hdt : (γ_of u).val.det = algebraMap F (New.LocField u) (quatNrd γ.val) :=
      htd.2.trans (by rw [hev]; simp [quatNrd, quatMap])
    rw [htr, hdt] at h
    exact hreg ((algebraMap F (New.LocField u)).injective (by simpa [map_pow, map_mul, map_ofNat] using h))
  have h_scal := v0_testFnAux_scalar_triv hp hdeg hσ_ord hw_v_q hx S v₀ r_v0 hr_v0 hKF_v0
    w₁₀ hw₁₀ hw₁₀_split hKL_v0 M_v0 M M_aux T w_pick hT g_T
  have h_nonsplit : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      let σ_loc := New.locMap σ.toRingHom hw_fix
      let δ_w := Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
        (Q.φ (w.below F))).toMonoidHom (D_L.evalAt w (D_L.diagEmb δ))
      f_loc u = localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ_w)
        (locTwistedCompactModCenter σ_loc δ_w) (S.K_L_loc w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hw))
          (S.K_L_loc w) (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w)) δ_w := by
    intro u w hw hw_fix σ_loc δ_w
    have hloc := v0_isLocalNormAt_of_globalTwistedNorm Q.D Q.φ σ γ δ hnorm hw hw_fix
    by_cases huv : u = v
    · obtain rfl := huv.symm; obtain rfl := (hw_v_uniq w hw).symm
      have hgw : heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w_v =
          TauCeti.diagGL ![S.x_L ^ M, 1] :=
        heckeLocalMatL_v0_at_wv S v₀ w₁₀ hw₁₀
          (fun h ↦ hv₀_ne (hw₁₀.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v)))
          M_v0 M M_aux T w_pick g_T
      have hgf : heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T v = TauCeti.diagGL ![x ^ M, 1] :=
        heckeLocalMatF_v0_at_v S v₀ hv₀_ne M_v0 M M_aux T g_T
      rw [show f_loc v = C_v * O_F v by simp [f_loc, c_u, Q.v_mem_S], S.K_L_loc_wv, hgw,
        hC_v (γ_of v) δ_w hw_fix hloc (hreg_u v)]
      simp only [O_F, hgf]
    · by_cases huR : u ∈ S.Ram_aux
      · obtain rfl := (S.Ram_aux_props u huR).2.2.2.2.2.1 w hw
        obtain ⟨_, hwu, _, _, _, _, hKw, _⟩ := S.Ram_aux_props u huR
        have hgw := heckeLocalMatL_v0_at_Ram S v₀ hv₀_S w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T huR
        have hgf := heckeLocalMatF_v0_at_Ram S v₀ hv₀_S M_v0 M M_aux T g_T huR
        rw [show f_loc u = C_aux u * O_F u by simp [f_loc, c_u, huv, huR], hKw, hgw,
          hC_aux u huR hw hw_fix (γ_of u) δ_w hloc (hreg_u u)]
        simp only [O_F, hgf]
      · have hnot_split : ¬∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u :=
          fun hsp ↦ (split_place_structure S hp hdeg hσ_ord hsp hw).2.1.ne
            (show (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, hp.one_lt⟩ by simp [Fin.ext_iff])
            (by simpa using hw_fix.symm)
        have huS : u ∉ Q.S := fun h ↦ hnot_split (hS_split u h huv).2
        obtain ⟨hKF_u, hKL_w, hsplit_or_inert⟩ := S.unram_off_SL u huS huR
        have hinert := hsplit_or_inert.resolve_left (fun h ↦ hnot_split h.1)
        have hne_v0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
        have hnot_T : u ∉ T := fun h ↦ hnot_split (hT u h).2.2.2
        have hgw : heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w = 1 :=
          heckeLocalMatL_v0_eq_one_off S (w := w) (by
            simp only [heckeSupportL_v0, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, List.mem_toFinset, List.mem_map, not_or]
            refine ⟨⟨⟨fun h ↦ hne_v0 (hw.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw₁₀)),
              fun h ↦ huv (hw.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v))⟩,
              fun ⟨u', hu', h2⟩ ↦ huR (((S.Ram_aux_props u' hu').2.1.symm.trans
                ((congrArg (New.FinPlace.below F) h2).trans hw)) ▸ hu')⟩,
              fun ⟨u', hu', h2⟩ ↦ hnot_T (((hT u' hu').2.1.symm.trans
                ((congrArg (New.FinPlace.below F) h2).trans hw)) ▸ hu')⟩)
        have hgf : heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u = 1 :=
          heckeLocalMatF_v0_eq_one_off S (u := u) (by
            simp only [heckeSupportF_v0, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, List.mem_toFinset, not_or]; exact ⟨⟨⟨hne_v0, huv⟩, huR⟩, hnot_T⟩)
        have hω_u : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → (Q.ω.comp (New.locIdele u)) z = 1 :=
          omega_unram_off_S Q huS
        have hf_eq_u : f_loc u = if (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log then O_F u else 0 := by
          by_cases hdvd : (2 * (p : ℤ)) ∣ (Valued.v (γ_of u).val.det).log
          · simp [f_loc, c_u, huv, huR, hdvd]
          · dsimp only [f_loc]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨huS, huR, hinert, hdvd⟩ h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
        rw [(hKL_w w hw).2, hgw, hf_eq_u]; simp only [O_F, hKF_u, hgf]
        by_cases hellip : ∀ μ : New.LocField u, μ ^ 2 - (γ_of u).val.trace * μ + (γ_of u).val.det ≠ 0
        · exact (unramified_unit_elliptic_matching hw hp hdeg (hinert w hw) σ hσ_ord hw_fix
            (Q.ω.comp (New.locIdele u)) hω_u (γ_of u) δ_w hloc (hreg_u u) hellip).symm
        · push Not at hellip; obtain ⟨μ₀, hroot⟩ := hellip
          obtain ⟨h_u, μ₁, μ₂, hμ_ne, hdiag⟩ := v0_exists_conj_diag_of_root (γ_of u) (hreg_u u) hroot
          rw [unramified_unit_split_matching hw hp hdeg (hinert w hw) σ hσ_ord hw_fix
            (Q.ω.comp (New.locIdele u)) hω_u (γ_of u) δ_w hloc ⟨h_u, μ₁, μ₂, hμ_ne, hdiag⟩]
          split_ifs with hdvd
          · rfl
          · exact (v0_inert_split_orbitalSum_zero_of_not_dvd hw hp hdeg (hinert w hw) σ hσ_ord hw_fix
              (Q.ω.comp (New.locIdele u)) (γ_of u) δ_w hloc hμ_ne hdiag hdvd).symm
  have h_split : ∀ u : New.FinPlace F,
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∃ (w₀ : New.FinPlace L)
        (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u)
        (e : ∀ i : Fin p, New.LocField u ≃+*
          New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)),
        (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) ∧
        let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦
          Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
            (Units.map (baseChangeFinSplit Q.D rfl (Q.φ _)).toMonoidHom
              (D_L.evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) (D_L.diagEmb δ)))
        let Φ_u : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun g ↦
          ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
            (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
              (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
                ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))) (g i)
        f_loc u = splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u)
          (splitTwistedCompactModCenter hp.pos δ_u)
          (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u) Φ_u δ_u := by
    intro u hsp
    have hu_not_v : u ≠ v := fun h ↦ by
      subst h; obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsp
      exact hne ((hw_v_uniq w₁ hw₁).trans (hw_v_uniq w₂ hw₂).symm)
    have hu_not_R : u ∉ S.Ram_aux := fun h ↦ by
      obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsp
      have huniq := (S.Ram_aux_props u h).2.2.2.2.2.1
      exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
    have hf_u : f_loc u = O_F u := by
      have hnot_in : ¬(∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) := fun hin ↦ by
        obtain ⟨w₁, w₂, hne12, hw₁, hw₂⟩ := hsp
        have hpow := (w₁.below F).asIdeal.absNorm_pow_inertiaDeg w₁.asIdeal
        change (w₁.below F).q ^ w₁.asIdeal.inertiaDeg (𝓞 F) = w₁.q at hpow
        have hf := (charTrivAux_split_ram_inertia_eq_one hp hdeg ⟨w₁, w₂, hne12, hw₁, hw₂⟩ hw₁).2.2
        rw [hw₁, hf, pow_one, hin w₁ hw₁] at hpow
        exact hp.ne_one (Nat.pow_right_injective (New.FinPlace.one_lt_q u) (hpow.symm.trans (pow_one u.q).symm))
      simp [f_loc, c_u, hu_not_v, hu_not_R, hnot_in]
    let w₀ : New.FinPlace L :=
      if u = v₀ then w₁₀ else if u ∈ T then w_pick u else (New.FinPlace.comap_surjective (algebraMap F L) u).choose
    have hw₀ : w₀.below F = u := by
      dsimp only [w₀]; split_ifs with h1 h2
      · exact h1 ▸ hw₁₀
      · exact (hT u h2).2.1
      · exact (New.FinPlace.comap_surjective (algebraMap F L) u).choose_spec
    obtain ⟨hw_i, hinj, _, hbij, _⟩ := split_place_structure S hp hdeg hσ_ord hsp hw₀
    let e (i : Fin p) : New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) :=
      RingEquiv.ofBijective (New.locMap (algebraMap F L) (hw_i i)) (hbij _ (hw_i i))
    have he (i : Fin p) (z : New.LocField u) : e i z = New.locMap (algebraMap F L) (hw_i i) z := rfl
    refine ⟨w₀, hw_i, e, he, ?_⟩; dsimp only
    let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦
      Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
        (Units.map (baseChangeFinSplit Q.D rfl (Q.φ _)).toMonoidHom
          (D_L.evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀) (D_L.diagEmb δ)))
    have hnorm_u : splitNorm δ_u = γ_of u := v0_splitNorm_delta_u_eq Q.D Q.φ hp σ γ δ hnorm hw_i e he
    have ⟨h0_eq, hi_eq⟩ := v0_split_hecke_h0_hi_eq hp S v₀ hv₀_S hv₀_ne w₁₀ hw₁₀ M_v0 M M_aux T
      w_pick hT g_T hu_not_v hu_not_R hw₀ rfl hw_i hinj hbij e he
    have hω_scal : ∀ z : (New.LocField u)ˣ,
        Matrix.GeneralLinearGroup.scalar (Fin 2) z * heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u ∈
          (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u))) *
            {heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u} *
            (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u))) →
        (Q.ω.comp (New.locIdele u)) z = 1 := fun z hz ↦ by
      have hmem := h_scal.1 u z hz
      by_cases huS : u ∈ Q.S
      · exact (S.K'_F_loc_le_K_L_split u huS hu_not_v w₀ hw₀).1 z hmem
      · rw [(S.unram_off_SL u huS hu_not_R).1] at hmem
        exact omega_unram_off_S Q huS z (charTrivAux_val_eq_one_of_mem_locMaxCompact_scalar hmem)
    have hmatch := split_local_orbital_matching hp (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
      (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u) hω_scal δ_u (hnorm_u.symm ▸ hreg_u u)
    rw [hf_u]; dsimp only [O_F]; rw [← hnorm_u, ← hmatch]
    refine congrArg (fun Φ' ↦ splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u)
        (splitTwistedCompactModCenter hp.pos δ_u) (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u)
        Φ' δ_u) (funext fun g ↦ ?_)
    have h0' : localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (Matrix.GeneralLinearGroup.map (e ⟨0, hp.pos⟩).symm.toRingHom
            (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
              ((New.FinPlace.comap σ.toRingHom)^[(⟨0, hp.pos⟩ : Fin p).1] w₀))) (g ⟨0, hp.pos⟩) =
        localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u) (g ⟨0, hp.pos⟩) := congrArg (fun x ↦
        localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) x (g ⟨0, hp.pos⟩)) h0_eq
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin p ↦ localDoubleCosetTestFn
        (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
          (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
            ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))) (g i)) (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p)),
      h0']
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase (⟨0, hp.pos⟩ : Fin p))
      (p := fun i : Fin p ↦ i.1 ≠ 0) (fun x ↦ by simp [Fin.ext_iff])]
    exact Fintype.prod_congr _ _ fun i ↦
      congrArg (fun m ↦ localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) m (g i.1))
        (hi_eq i).symm
  have hL_eq := globalTwistedOrbitalSum_eq_vol_mul_finprod_L hp hdeg hσ_ord hS_split hw_v_uniq S
    (heckeSupportL_v0 S w₁₀ T w_pick) (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T)
    (fun w hw ↦ heckeLocalMatL_v0_eq_one_off S hw) h_scal.2 γ hreg δ hnorm f_loc h_nonsplit h_split
  rw [hL_eq]
  have hsupp_c : (Function.mulSupport c_u).Finite :=
    (insert v S.Ram_aux.toFinset).finite_toSet.subset fun u hu ↦ by
      by_contra hnot; apply hu
      simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset, not_or] at hnot
      simp [c_u, hnot.1, hnot.2]
  have hsupp_OF := v0_finite_mulSupport_OF S v₀ M_v0 M M_aux T g_T γ hreg
  split_ifs with hcond
  · have hf_eq : f_loc = fun u ↦ c_u u * O_F u := funext fun u ↦ by
      dsimp only [f_loc]; split_ifs with h <;> [exact absurd (hcond u h.1 h.2.1 h.2.2.1) h.2.2.2; rfl]
    have hv_ram : v ∉ S.Ram_aux := fun h ↦ (S.Ram_aux_props v h).1 Q.v_mem_S
    have hprod_c : ∏ᶠ u : New.FinPlace F, c_u u = C_v * (S.Ram_aux.map C_aux).prod := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert v S.Ram_aux.toFinset) (fun u hu ↦ by
            by_contra hnot; apply hu
            simp only [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset, not_or] at hnot
            simp [c_u, hnot.1, hnot.2]),
        Finset.prod_insert (by simpa using hv_ram), ← List.prod_toFinset C_aux S.Ram_aux_nodup]
      simp only [c_u, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun u hu ↦ by
        have huR := List.mem_toFinset.mp hu; simp [show u ≠ v from fun h ↦ hv_ram (h ▸ huR), huR]
    rw [hf_eq, finprod_mul_distrib hsupp_c hsupp_OF, hprod_c]; ring
  · push Not at hcond; obtain ⟨u₀, hu₀_S, hu₀_R, hu₀_inert, hu₀_ndvd⟩ := hcond
    have hf_u0 : f_loc u₀ = 0 := by
      dsimp only [f_loc]; split_ifs with h; rfl; exact absurd ⟨hu₀_S, hu₀_R, hu₀_inert, hu₀_ndvd⟩ h
    have hfin_det : {u : New.FinPlace F | Valued.v (γ_of u).val.det ≠ 1}.Finite :=
      (((restricted_prod_K'_F S).1 (Q.D.diagEmb γ)).union (Q.S.finite_toSet.union
        S.Ram_aux.toFinset.finite_toSet)).subset fun u hu ↦ by
        by_contra hnot; simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, not_or] at hnot
        exact hu ((locMaxCompact_mem_iff _).mp ((S.unram_off_SL u hnot.2.1 hnot.2.2).1 ▸ not_not.mp hnot.1)).2
    have hsupp_f : (Function.mulSupport f_loc).Finite :=
      ((hsupp_c.union hsupp_OF).union hfin_det).subset fun u hu ↦ by
        by_contra hnot; apply hu
        simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_ofPred_eq, not_or, not_not] at hnot
        dsimp only [f_loc]
        split_ifs with h
        · exfalso; apply h.2.2.2; rw [hnot.2, WithZero.log_one]; exact dvd_zero _
        · dsimp only [O_F]; rw [hnot.1.1, one_mul]; exact hnot.1.2
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert u₀ hsupp_f.toFinset)
        (fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsupp_f.mem_toFinset.mpr hu))),
      Finset.prod_eq_zero (Finset.mem_insert_self u₀ _) hf_u0, mul_zero]

end V0PlaceMatching
end Lib.HilbertGalois.BaseChange
