module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef

/-! # List nodup helper for composite Hecke operators -/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0CompositeOpAux

lemma v0_composite_nodup_lists {F L : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra F L] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (T_dedup : List (New.FinPlace F)) (hT_nodup : T_dedup.Nodup)
    (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T_dedup, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) :
    (v₀ :: v :: S.Ram_aux ++ T_dedup).Nodup ∧
      (w₁₀ :: w_v :: S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick).Nodup := by
  classical
  let lF := v₀ :: v :: S.Ram_aux ++ T_dedup
  have hlF_nodup : lF.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, hT_nodup, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, S.Ram_aux_nodup⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact hv₀_ne rfl
        · exact (S.Ram_aux_props v₀ h).1 hv₀_S
      · exact (S.Ram_aux_props v h).1 Q.v_mem_S
    · intro u hu u' hu' h; subst h
      obtain ⟨huS, _, _, w₁, w₂, hne, hw₁, hw₂⟩ := hT u hu'
      rcases List.mem_cons.mp hu with rfl | h
      · exact huS hv₀_S
      · rcases List.mem_cons.mp h with rfl | huR
        · exact huS Q.v_mem_S
        · exact hne (((S.Ram_aux_props u huR).2.2.2.2.2.1 w₁ hw₁).trans
            ((S.Ram_aux_props u huR).2.2.2.2.2.1 w₂ hw₂).symm)
  let pickL : New.FinPlace F → New.FinPlace L := fun u ↦
    if u = v₀ then w₁₀ else if u = v then w_v else if u ∈ S.Ram_aux then S.w_aux u else w_pick u
  have hbelow_pick : ∀ u ∈ lF, (pickL u).below F = u := fun u hu ↦ by
    dsimp only [pickL]; split_ifs with h1 h2 h3
    · exact h1 ▸ hw₁₀
    · exact h2 ▸ hw_v
    · exact (S.Ram_aux_props u h3).2.1
    · rcases List.mem_append.mp hu with h | hT'
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl h1
        · rcases List.mem_cons.mp h with rfl | hR
          · exact absurd rfl h2
          · exact absurd hR h3
      · exact (hT u hT').2.1
  have hR : S.Ram_aux.map S.w_aux = S.Ram_aux.map pickL :=
    List.map_congr_left fun u hu ↦ by
      have huv0 : u ≠ v₀ := fun h ↦ (S.Ram_aux_props u hu).1 (h ▸ hv₀_S)
      have huv : u ≠ v := fun h ↦ (S.Ram_aux_props u hu).1 (h ▸ Q.v_mem_S)
      simp only [pickL, ite_eq_right_iff.mpr fun h ↦ absurd h huv0,
        ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  have hT' : T_dedup.map w_pick = T_dedup.map pickL :=
    List.map_congr_left fun u hu ↦ by
      obtain ⟨huS, _, _, w₁, w₂, hne, hw₁, hw₂⟩ := hT u hu
      have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
      have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
      have huR : u ∉ S.Ram_aux := fun h ↦
        hne (((S.Ram_aux_props u h).2.2.2.2.2.1 w₁ hw₁).trans
          ((S.Ram_aux_props u h).2.2.2.2.2.1 w₂ hw₂).symm)
      simp only [pickL, ite_eq_right_iff.mpr fun h ↦ absurd h huv0,
        ite_eq_right_iff.mpr fun h ↦ absurd h huv, ite_eq_right_iff.mpr fun h ↦ absurd h huR]
  have hlL_map : (w₁₀ :: w_v :: S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick) = lF.map pickL := by
    change w₁₀ :: w_v :: (S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick) =
      List.map pickL (v₀ :: v :: (S.Ram_aux ++ T_dedup))
    rw [List.map_cons, List.map_cons, List.map_append, ← hR, ← hT']
    simp only [pickL, ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h hv₀_ne.symm]
  refine ⟨hlF_nodup, hlL_map ▸ hlF_nodup.map_on fun u₁ hu₁ u₂ hu₂ h ↦ ?_⟩
  rw [← hbelow_pick u₁ hu₁, ← hbelow_pick u₂ hu₂, h]

end V0CompositeOpAux
end Lib.HilbertGalois.BaseChange
