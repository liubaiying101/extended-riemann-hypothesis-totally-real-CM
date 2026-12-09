module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Test-function support, regularity, and equivariance helpers for `QuatOrbitalClassMatching`
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section ClassMatchingAux4

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma classMatchingAux_heckeLocalMatF_supp [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (M : ℕ) (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (u : New.FinPlace F) (hu : u ∉ heckeSupportF S q₀ T) :
    heckeLocalMatF S q₀ M M_aux T g_T u = 1 := by
  simp only [heckeSupportF, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hu
  simp [heckeLocalMatF, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

lemma classMatchingAux_heckeLocalMatL_supp [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (w_q₀ : New.FinPlace L) (M : ℕ) (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (w_pick : New.FinPlace F → New.FinPlace L) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (w : New.FinPlace L) (hw : w ∉ heckeSupportL S w_q₀ T w_pick) :
    heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w = 1 := by
  simp only [heckeSupportL, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
    List.mem_map, not_or, not_exists, not_and] at hw
  have hram : ¬ (w.below F ∈ S.Ram_aux ∧ w = S.w_aux (w.below F)) := fun ⟨h1, h2⟩ ↦
    hw.2.2.1 (w.below F) h1 h2.symm
  have hT' : ¬ (w.below F ∈ T ∧ w = w_pick (w.below F)) := fun ⟨h1, h2⟩ ↦
    hw.2.2.2 (w.below F) h1 h2.symm
  simp [heckeLocalMatL, hw.1, hw.2.1, hram, hT']

lemma classMatchingAux_chi_unram [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, Q.D.scalarAdelic z ∈ S.K'_F → χ z = 1)
    (u : New.FinPlace F) (huS : u ∉ Q.S) (huR : u ∉ S.Ram_aux)
    (z : (New.LocField u)ˣ) (hz : Valued.v z.val = 1) :
    χ (New.locIdele u z) = 1 :=
  hχ_K (New.locIdele u z) <| (mem_K'_F_iff_and_isLocalLevelAt S).1 _ |>.2 fun w ↦ by
    by_cases hw : w = u
    · subst hw
      have hev : Units.map (Q.φ w).toMonoidHom (Q.D.evalAt w (Q.D.scalarAdelic (New.locIdele w z))) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) z := Units.ext <| by
        have h1 : (Q.D.evalAt w (Q.D.scalarAdelic (New.locIdele w z))).val =
            algebraMap (New.LocField w) (Q.D.atFinPlace w) z.val :=
          QuaternionAlgebra.ext (New.locIdele_apply_self w z) rfl rfl rfl
        change Q.φ w _ = _; rw [h1, (Q.φ w).commutes]
        ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.algebraMap_eq_diagonal]
      rw [hev, (S.unram_off_SL w huS huR).1]; exact classMatchingAux_scalar_mem_locMaxCompact w z hz
    · have hev : Q.D.evalAt w (Q.D.scalarAdelic (New.locIdele u z)) = 1 :=
        Units.ext (QuaternionAlgebra.ext (New.locIdele_apply_of_ne hw z) rfl rfl rfl)
      rw [hev, map_one]; exact (S.K'_F_loc w).one_mem

lemma classMatchingAux_omega_L_unram [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (ω_L : (New.𝔸f L)ˣ →* ℂˣ)
    (hω_L_K : ∀ z : (New.𝔸f L)ˣ, (baseChangeQuat Q.D L).scalarAdelic z ∈ S.K_L → ω_L z = 1)
    (w : New.FinPlace L) (hwS : w ∉ S.S_L) (z : (New.LocField w)ˣ) (hz : Valued.v z.val = 1) :
    ω_L (New.locIdele w z) = 1 := by
  let D_L := baseChangeQuat Q.D L
  let φ_L : ∀ w' : New.FinPlace L,
      D_L.atFinPlace w' ≃ₐ[New.LocField w'] Matrix (Fin 2) (Fin 2) (New.LocField w') :=
    fun w' ↦ baseChangeFinSplit Q.D rfl (Q.φ (w'.below F))
  exact hω_L_K (New.locIdele w z) <| (mem_K_L_iff_and_isLocalLevelAt S).1 _ |>.2 fun w' ↦ by
    by_cases hw' : w' = w
    · subst hw'
      have hev : Units.map (φ_L w').toMonoidHom (D_L.evalAt w' (D_L.scalarAdelic (New.locIdele w' z))) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) z := Units.ext <| by
        have h1 : (D_L.evalAt w' (D_L.scalarAdelic (New.locIdele w' z))).val =
            algebraMap (New.LocField w') (D_L.atFinPlace w') z.val :=
          QuaternionAlgebra.ext (New.locIdele_apply_self w' z) rfl rfl rfl
        change φ_L w' _ = _; rw [h1, (φ_L w').commutes]
        ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.algebraMap_eq_diagonal]
      have huS : w'.below F ∉ Q.S := fun h ↦ hwS (S.S_sub_SL w' h)
      have huR : w'.below F ∉ S.Ram_aux := fun h ↦
        hwS ((S.Ram_aux_props _ h).2.2.2.2.2.1 w' rfl ▸ (S.Ram_aux_props _ h).2.2.2.1)
      rw [hev, ((S.unram_off_SL _ huS huR).2.1 w' rfl).2]
      exact classMatchingAux_scalar_mem_locMaxCompact w' z hz
    · have hev : D_L.evalAt w' (D_L.scalarAdelic (New.locIdele w z)) = 1 :=
        Units.ext (QuaternionAlgebra.ext (New.locIdele_apply_of_ne hw' z) rfl rfl rfl)
      rw [hev, map_one]; exact (S.K_L_loc w').one_mem

lemma classMatchingAux_L_reg_of_ne [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (ω_L : (New.𝔸f L)ˣ →* ℂˣ)
    (hω_L_unram : ∀ w : New.FinPlace L, w ∉ S.S_L →
      ∀ z : (New.LocField w)ˣ, Valued.v z.val = 1 → ω_L (New.locIdele w z) = 1)
    (sL : Finset (New.FinPlace L)) (gL : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w))
    (hgL_supp : ∀ w, w ∉ sL → gL w = 1) (a_L : MonoidAlgebra ℂ (baseChangeQuat Q.D L).QuatAdelic)
    (hΦ_L_finprod : ∀ g : (baseChangeQuat Q.D L).QuatAdelic,
      quatCentralTestFn (baseChangeQuat Q.D L) S.K_L ω_L a_L g =
      ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w) (gL w)
        (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
          ((baseChangeQuat Q.D L).evalAt w g)))
    (hreg_L : ∀ (δ : (baseChangeQuat Q.D L).Carrierˣ) (g : (baseChangeQuat Q.D L).QuatAdelic),
      (∀ w : New.FinPlace L, ∃ z : (New.LocField w)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
          Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
            ((baseChangeQuat Q.D L).evalAt w (g⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ g)) ∈
        (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w))) * {gL w} * (S.K_L_loc w : Set (GL (Fin 2) (New.LocField w)))) →
      (2 * (globalTwistedNorm Q.D σ p δ).val.re) ^ 2 ≠ 4 * quatNrd (globalTwistedNorm Q.D σ p δ).val ∧
        (globalTwistedNorm Q.D σ p δ).val.re ≠ 0)
    (δ : (baseChangeQuat Q.D L).Carrierˣ) (g : (baseChangeQuat Q.D L).QuatAdelic)
    (hne : quatCentralTestFn (baseChangeQuat Q.D L) S.K_L ω_L a_L
      (g⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ g) ≠ 0) :
    (2 * (globalTwistedNorm Q.D σ p δ).val.re) ^ 2 ≠ 4 * quatNrd (globalTwistedNorm Q.D σ p δ).val ∧
      (globalTwistedNorm Q.D σ p δ).val.re ≠ 0 := by
  classical
  let D_L := baseChangeQuat Q.D L
  let φ_L : ∀ w : New.FinPlace L,
      D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
  rw [hΦ_L_finprod] at hne
  have hfin : (Function.mulSupport fun w ↦ localDoubleCosetTestFn (ω_L.comp (New.locIdele w))
      (S.K_L_loc w) (gL w) (Units.map (φ_L w).toMonoidHom
        (D_L.evalAt w (g⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ g)))).Finite := by
    refine (sL.finite_toSet.union (S.S_L.finite_toSet.union ((restricted_prod_K_L S).1
      (g⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ g)))).subset fun w hw ↦ ?_
    by_contra hnot; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at hnot
    have huS : w.below F ∉ Q.S := fun h ↦ hnot.2.1 (S.S_sub_SL w h)
    have huR : w.below F ∉ S.Ram_aux := fun h ↦
      hnot.2.1 ((S.Ram_aux_props _ h).2.2.2.2.2.1 w rfl ▸ (S.Ram_aux_props _ h).2.2.2.1)
    have hKL_w : S.K_L_loc w = locMaxCompact w := ((S.unram_off_SL _ huS huR).2.1 w rfl).2
    apply hw; change localDoubleCosetTestFn _ _ _ _ = 1; rw [hgL_supp w hnot.1, hKL_w]
    exact classMatchingAux_localDoubleCosetTestFn_eq_one_of_unram _ (hω_L_unram w hnot.2.1) (hKL_w ▸ hnot.2.2)
  refine hreg_L δ g fun w ↦ ?_
  have hloc := classMatchingAux_finprod_ne_zero_of_finite_mulSupport _ hfin hne w
  dsimp only [localDoubleCosetTestFn] at hloc
  split_ifs at hloc with hex
  · exact ⟨hex.choose, hex.choose_spec⟩
  · exact absurd rfl hloc

lemma classMatchingAux_F_reg_of_ne [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_unram : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → χ (New.locIdele u z) = 1)
    (sF : Finset (New.FinPlace F)) (gF : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (hgF_supp : ∀ u, u ∉ sF → gF u = 1) (a_F : MonoidAlgebra ℂ Q.D.QuatAdelic)
    (hΦ_F_finprod : ∀ g : Q.D.QuatAdelic, quatCentralTestFn Q.D S.K'_F χ a_F g =
      ∏ᶠ u : New.FinPlace F, localDoubleCosetTestFn (χ.comp (New.locIdele u))
        (S.K'_F_loc u) (gF u) (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g)))
    (hreg_F : ∀ (γ : Q.D.Carrierˣ) (g : Q.D.QuatAdelic),
      (∀ u : New.FinPlace F, ∃ z : (New.LocField u)ˣ,
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
          Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (g⁻¹ * Q.D.diagEmb γ * g)) ∈
        (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u))) * {gF u} * (S.K'_F_loc u : Set (GL (Fin 2) (New.LocField u)))) →
      (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧ γ.val.re ≠ 0)
    (γ : Q.D.Carrierˣ) (g : Q.D.QuatAdelic)
    (hne : quatCentralTestFn Q.D S.K'_F χ a_F (g⁻¹ * Q.D.diagEmb γ * g) ≠ 0) :
    (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧ γ.val.re ≠ 0 := by
  classical
  rw [hΦ_F_finprod] at hne
  have hfin : (Function.mulSupport fun u ↦ localDoubleCosetTestFn (χ.comp (New.locIdele u))
      (S.K'_F_loc u) (gF u) (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (g⁻¹ * Q.D.diagEmb γ * g)))).Finite := by
    refine (sF.finite_toSet.union (Q.S.finite_toSet.union (S.Ram_aux.finite_toSet.union
      ((restricted_prod_K'_F S).1 (g⁻¹ * Q.D.diagEmb γ * g))))).subset fun u hu ↦ ?_
    by_contra hnot; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at hnot
    have hKF_u : S.K'_F_loc u = locMaxCompact u := (S.unram_off_SL u hnot.2.1 hnot.2.2.1).1
    apply hu; change localDoubleCosetTestFn _ _ _ _ = 1; rw [hgF_supp u hnot.1, hKF_u]
    exact classMatchingAux_localDoubleCosetTestFn_eq_one_of_unram _ (hχ_unram u hnot.2.1 hnot.2.2.1) (hKF_u ▸ hnot.2.2.2)
  refine hreg_F γ g fun u ↦ ?_
  have hloc := classMatchingAux_finprod_ne_zero_of_finite_mulSupport _ hfin hne u
  dsimp only [localDoubleCosetTestFn] at hloc
  split_ifs at hloc with hex
  · exact ⟨hex.choose, hex.choose_spec⟩
  · exact absurd rfl hloc

lemma classMatchingAux_F_finprod_mulSupp [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L}
    {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_unram : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → χ (New.locIdele u z) = 1)
    (sF : Finset (New.FinPlace F)) (gF : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (hgF_supp : ∀ u, u ∉ sF → gF u = 1)
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    (Function.mulSupport fun u ↦
      let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (gF u)) γ_u).Finite := by
  let d : F := (2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val
  let du : Fˣ := Units.mk0 d (sub_ne_zero.mpr hreg)
  refine (sF.finite_toSet.union (Q.S.finite_toSet.union (S.Ram_aux.finite_toSet.union
    (((restricted_prod_K'_F S).1 (Q.D.diagEmb γ)).union
      (New.finite_setOf_valued_val_ne_one (New.principalIdele du)))))).subset fun u hu ↦ ?_
  by_contra hnot; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at hnot
  have hKF_u : S.K'_F_loc u = locMaxCompact u := (S.unram_off_SL u hnot.2.1 hnot.2.2.1).1
  let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
  have htd := classMatchingAux_trace_det_quat_algEquiv (Q.φ u) (Q.D.evalAt u (Q.D.diagEmb γ)).val
  have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
    QuaternionAlgebra.ext rfl rfl rfl rfl
  have hdisc_eq : γ_u.val.trace ^ 2 - 4 * γ_u.val.det = algebraMap F (New.LocField u) d := by
    change (Q.φ u (Q.D.evalAt u (Q.D.diagEmb γ)).val).trace ^ 2 -
      4 * (Q.φ u (Q.D.evalAt u (Q.D.diagEmb γ)).val).det = _
    rw [htd.1, htd.2, hev]; simp [quatNrd, quatMap, d, map_ofNat]
  have hdisc : Valued.v (γ_u.val.trace ^ 2 - 4 * γ_u.val.det) = 1 := by
    have hv_eq : Valued.v (algebraMap F (New.LocField u) d) = Valued.v ((New.principalIdele du : New.𝔸f F) u) := rfl
    rw [hdisc_eq, hv_eq]; exact hnot.2.2.2.2
  apply hu; change localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
    (localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (gF u)) γ_u = 1
  rw [hgF_supp u hnot.1, hKF_u]
  exact localOrbitalSum_eq_one_of_unit_disc _ (hχ_unram u hnot.2.1 hnot.2.2.1) γ_u (hKF_u ▸ hnot.2.2.2.1) hdisc

lemma classMatchingAux_Phi_L_ZK [IsGalois F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_L_gal : ∀ k ∈ K_L, galoisAdelic D σ k ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω_L_K : ∀ z : (New.𝔸f L)ˣ, (baseChangeQuat D L).scalarAdelic z ∈ K_L →
      ω.comp (Units.map (New.adeleNorm F L)) z = 1)
    (a_L : MonoidAlgebra ℂ (baseChangeQuat D L).QuatAdelic) (gL0 : (baseChangeQuat D L).QuatAdelic)
    (ha_L : ∀ q : (baseChangeQuat D L).QuatAdelic ⧸ K_L, New.Variety.cosetFn K_L a_L q =
      open scoped Classical in
      if q.out ∈ (K_L : Set (baseChangeQuat D L).QuatAdelic) * {gL0} * (K_L : Set (baseChangeQuat D L).QuatAdelic)
      then 1 else 0)
    (m : (baseChangeQuat D L).QuatAdelic)
    (hm : m ∈ (baseChangeQuat D L).scalarAdelic.range ⊔ K_L) (g : (baseChangeQuat D L).QuatAdelic) :
    quatCentralTestFn (baseChangeQuat D L) K_L (ω.comp (Units.map (New.adeleNorm F L))) a_L
        (m⁻¹ * g * galoisAdelic D σ m) =
      quatCentralTestFn (baseChangeQuat D L) K_L (ω.comp (Units.map (New.adeleNorm F L))) a_L g := by
  let D_L := baseChangeQuat D L
  let ω_L := ω.comp (Units.map (New.adeleNorm F L))
  obtain ⟨z, k₀, hk₀, rfl⟩ := classMatchingAux_mem_sup_scalarAdelic D_L K_L hm
  have hsc : galoisAdelic D σ (D_L.scalarAdelic z) =
      D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [galoisAdelic, QuatAlg.scalarAdelic])
      (by simp [galoisAdelic, QuatAlg.scalarAdelic]) (by simp [galoisAdelic, QuatAlg.scalarAdelic]))
  have hcent : ∀ (u : (New.𝔸f L)ˣ) (y : D_L.QuatAdelic), D_L.scalarAdelic u * y = y * D_L.scalarAdelic u :=
    fun u y ↦ Units.ext (Algebra.commutes (u : New.𝔸f L) (y : D_L.AdelicRing))
  have harg : k₀⁻¹ * (D_L.scalarAdelic z)⁻¹ * g *
      (D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom) * galoisAdelic D σ k₀) =
      k₀⁻¹ * (D_L.scalarAdelic (z⁻¹ * z.map (New.adeleMap σ.toRingHom).toMonoidHom) * g) *
        galoisAdelic D σ k₀ := by
    rw [← map_inv, map_mul]
    calc k₀⁻¹ * D_L.scalarAdelic z⁻¹ * g *
          (D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom) * galoisAdelic D σ k₀)
        = k₀⁻¹ * (D_L.scalarAdelic z⁻¹ * (g * D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom))) *
            galoisAdelic D σ k₀ := by group
      _ = k₀⁻¹ * (D_L.scalarAdelic z⁻¹ * (D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom) * g)) *
            galoisAdelic D σ k₀ := by rw [← hcent _ g]
      _ = _ := by group
  rw [mul_inv_rev, map_mul, hsc, harg]
  rw [quatCentralTestFn_equivariant D_L K_L ω_L hω_L_K a_L
    (fun k hk q ↦ classMatchingAux_cosetFn_left_inv_doubleCoset D_L K_L a_L gL0 ha_L k hk q)
    (K_L.inv_mem hk₀) (hK_L_gal k₀ hk₀)]
  dsimp only [ω_L]; rw [map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply,
    classMatchingAux_adeleNorm_adeleMap σ z, inv_mul_cancel, Units.val_one, inv_one, one_mul]

lemma classMatchingAux_Phi_L_center [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    [IsGalois F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω_L_K : ∀ z : (New.𝔸f L)ˣ, (baseChangeQuat D L).scalarAdelic z ∈ K_L →
      ω.comp (Units.map (New.adeleNorm F L)) z = 1)
    (hω_principal : ∀ a : Fˣ, (ω (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (a_L : MonoidAlgebra ℂ (baseChangeQuat D L).QuatAdelic) (gL0 : (baseChangeQuat D L).QuatAdelic)
    (ha_L : ∀ q : (baseChangeQuat D L).QuatAdelic ⧸ K_L, New.Variety.cosetFn K_L a_L q =
      open scoped Classical in
      if q.out ∈ (K_L : Set (baseChangeQuat D L).QuatAdelic) * {gL0} * (K_L : Set (baseChangeQuat D L).QuatAdelic)
      then 1 else 0)
    (z : (baseChangeQuat D L).Carrierˣ) (hz : z ∈ quatCenterSubgroup (baseChangeQuat D L))
    (δ : (baseChangeQuat D L).Carrierˣ) (g : (baseChangeQuat D L).QuatAdelic) :
    let D_L := baseChangeQuat D L
    let ω_L := ω.comp (Units.map (New.adeleNorm F L))
    let w_L : D_L.Carrierˣ → ℂ := fun δ ↦ LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
      ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) δ))
    quatCentralTestFn D_L K_L ω_L a_L (D_L.diagEmb z * g) * w_L (z * δ) =
      quatCentralTestFn D_L K_L ω_L a_L g * w_L δ := by
  let D_L := baseChangeQuat D L
  let ω_L := ω.comp (Units.map (New.adeleNorm F L))
  let w_L : D_L.Carrierˣ → ℂ := fun δ ↦ LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
    ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) δ))
  rcases hz with ⟨a, rfl⟩
  change quatCentralTestFn D_L K_L ω_L a_L (D_L.diagEmb _ * g) * w_L (_ * δ) =
    quatCentralTestFn D_L K_L ω_L a_L g * w_L δ
  rw [classMatchingAux_diagEmb_scalar, ← one_mul (D_L.scalarAdelic _ * g), ← mul_one (1 * _),
    quatCentralTestFn_equivariant D_L K_L ω_L hω_L_K a_L
      (fun k hk q ↦ classMatchingAux_cosetFn_left_inv_doubleCoset D_L K_L a_L gL0 ha_L k hk q)
      K_L.one_mem K_L.one_mem (New.principalIdele a) g]
  have hw : w_L (Units.map (algebraMap L D_L.Carrier).toMonoidHom a * δ) =
      ((Algebra.norm ℚ (a : L) : ℂ) ^ (k - 2)) * w_L δ := by
    dsimp only [w_L]
    rw [(D_L.weightRep (QuatWeight.parallel k)).map_mul, weightRep_central_scalar,
      smul_mul_assoc, one_mul, LinearMap.comp_smul, map_smul, smul_eq_mul]
  have hω_val : (ω_L (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : L) : ℂ) ^ (k - 2) := by
    change (ω (Units.map (New.adeleNorm F L) (New.principalIdele a)) : ℂ) = _
    rw [classMatchingAux_adeleNorm_principalIdele, hω_principal]; simp [Algebra.norm_norm]
  rw [hw, ← hω_val]
  have hne0 : (ω_L (New.principalIdele a) : ℂ) ≠ 0 := (ω_L (New.principalIdele a)).ne_zero
  field_simp [hne0]

end ClassMatchingAux4
end Lib.HilbertGalois.BaseChange
