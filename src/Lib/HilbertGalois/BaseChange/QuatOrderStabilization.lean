module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameHeckeLift
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrderAux
import Lib.HilbertGalois.BaseChange.QuatOrderAdelicLevel
import Lib.HilbertGalois.BaseChange.QuatOrderStabilizationAux

/-!
# Hecke stabilization of `Q.f_D` at auxiliary tame ramified places

Re-exports `QuatOrderStabilizationAux` and provides `exists_ram_aux_stabilization_preserving` and
`exists_ram_aux_stabilization`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section OrderStabilization

variable {F : Type} [Field F] [NumberField F]

/-- **Auxiliary-ramified stabilization** preserving any predicate `P` closed under
`c₁ • f + c₂ • R_w f` (`w ∈ Ram_aux`). -/
theorem exists_ram_aux_stabilization_preserving [NumberField.IsTotallyReal F] {ℓ : ℕ}
    [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (Ram_aux : List (New.FinPlace F)) (hRam_nodup : Ram_aux.Nodup)
    (hRam_off : ∀ u ∈ Ram_aux, u ∉ Q.S)
    (x_aux : ∀ u : New.FinPlace F, (New.LocField u)ˣ)
    (hx_aux : ∀ u ∈ Ram_aux, Valued.v (x_aux u).val = WithZero.exp (-1))
    (K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (K'_F : Subgroup Q.D.QuatAdelic)
    (hK'_F_prod : ∀ g : Q.D.QuatAdelic, g ∈ K'_F ↔ g ∈ Q.D.adelicOrderUnits Q.𝒪 ∧
      ∀ u : New.FinPlace F, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) ∈ K'_F_loc u)
    (hK'_F_le : K'_F ≤ Q.K)
    (hK'_v : ∃ (r' : ℕ) (_ : 0 < r') (H U₂ : Subgroup (New.LocField v)ˣ) (h1 : _) (h2 : _),
      K'_F_loc v = locWildLevel v r' H U₂ h1 h2)
    (hK'_ram : ∀ u ∈ Ram_aux, ∃ (H U₂ : Subgroup (New.LocField u)ˣ) (h1 : _) (h2 : _),
      K'_F_loc u = locWildLevel u 1 H U₂ h1 h2)
    (hK'_off : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ Ram_aux → K'_F_loc u = locMaxCompact u)
    (P : DefiniteQuatFn Q.D (QuatWeight.parallel k) → Prop) (hP₀ : P Q.f_D)
    (hP_step : ∀ (u : New.FinPlace F) (_ : u ∈ Ram_aux) (c₁ c₂ : ℂ)
      (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)), P f →
      P (c₁ • f + c₂ • quatRightTranslate (Q.D.diagAtPlace u (Q.φ u) 1 (x_aux u)) f)) :
    ∃ (f_aux : DefiniteQuatFn Q.D (QuatWeight.parallel k)) (lam_aux : New.FinPlace F → ℂ),
      f_aux ∈ DefiniteQuatFormsChar Q.D k K'_F Q.ω ∧ f_aux ≠ 0 ∧ P f_aux ∧
      quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) K'_F f_aux = ι Q.α_v • f_aux ∧
      (∀ u ∈ Ram_aux, lam_aux u ≠ 0 ∧
        quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (x_aux u) 1) K'_F f_aux = lam_aux u • f_aux) ∧
      (∀ u : New.FinPlace F, u ∉ Q.S → u ∉ Ram_aux →
        quatHeckeT Q.D u (Q.φ u) K'_F f_aux = Q.a_T u • f_aux) := by
  classical
  let K_L (L : List (New.FinPlace F)) : Subgroup Q.D.QuatAdelic :=
    { carrier := {g | g ∈ Q.K ∧ ∀ w ∈ L, Units.map (Q.φ w).toMonoidHom (Q.D.evalAt w g) ∈ K'_F_loc w}
      one_mem' := ⟨Q.K.one_mem, fun _ _ ↦ by simp⟩
      mul_mem' ha hb := ⟨Q.K.mul_mem ha.1 hb.1, fun w hw ↦ by
        rw [map_mul, map_mul]; exact (K'_F_loc w).mul_mem (ha.2 w hw) (hb.2 w hw)⟩
      inv_mem' ha := ⟨Q.K.inv_mem ha.1, fun w hw ↦ by
        rw [map_inv, map_inv]; exact (K'_F_loc w).inv_mem (ha.2 w hw)⟩ }
  have hK_L_max : ∀ (L : List (New.FinPlace F)) {w : New.FinPlace F},
      w ∉ Q.S → w ∉ L → IsMaximalCompactAt Q.D (K_L L) w (Q.φ w) := fun L w hwS hwL ↦
    ⟨fun M ↦ ⟨(Q.maxCompact_off w hwS).1 M, fun z hz ↦ by
      simp [evalAt_singleQuatUnit_ne' Q.D (fun h ↦ hwL (h ▸ hz) : z ≠ w)]⟩,
      fun k hk ↦ (Q.maxCompact_off w hwS).2 k hk.1⟩
  have hK_L_ram : ∀ (L : List (New.FinPlace F)) {w : New.FinPlace F},
      w ∈ L → w ∈ Ram_aux → IsLocalLevelAt Q.D (K_L L) w (Q.φ w) (K'_F_loc w) := fun L w hwL hwRam ↦
    ⟨fun g hg ↦ ⟨by
      obtain ⟨H, U₂, h1, h2, hloc⟩ := hK'_ram w hwRam
      obtain ⟨M, rfl⟩ := (locGamma0_le_locMaxCompact w 1) ((locWildLevel_le_locGamma0 one_pos h1 h2) (hloc ▸ hg))
      exact (Q.maxCompact_off w (hRam_off w hwRam)).1 M, fun z _ ↦ by
      by_cases hzw : z = w
      · subst hzw; rw [evalAt_singleQuatUnit_self', show Units.map (Q.φ z).toMonoidHom
          (Units.map (Q.φ z).symm.toMonoidHom g) = g from Units.ext (by simp)]; exact hg
      · rw [evalAt_singleQuatUnit_ne' Q.D hzw, map_one]; exact one_mem _⟩, fun k hk ↦ hk.2 w hwL⟩
  have hind : ∀ L : List (New.FinPlace F), L.Nodup → (∀ w ∈ L, w ∈ Ram_aux) →
      ∃ (f_L : DefiniteQuatFn Q.D (QuatWeight.parallel k)) (lam_L : New.FinPlace F → ℂ),
        f_L ∈ DefiniteQuatFormsChar Q.D k (K_L L) Q.ω ∧ f_L ≠ 0 ∧ P f_L ∧
        tameExplicitU Q.D v (Q.φ v) x f_L = ι Q.α_v • f_L ∧
        (∀ w ∈ L, lam_L w ≠ 0 ∧
          quatHeckeOp (Q.D.diagAtPlace w (Q.φ w) (x_aux w) 1) (K_L L) f_L = lam_L w • f_L) ∧
        (∀ w : New.FinPlace F, w ∉ Q.S → w ∉ L → quatHeckeT Q.D w (Q.φ w) (K_L L) f_L = Q.a_T w • f_L) := by
    intro L hNodup hSub; induction L with
    | nil =>
      refine ⟨Q.f_D, 0, ⟨⟨Q.f_D_mem.1.1, Q.f_D_mem.1.2.1, fun u hu g ↦ Q.f_D_mem.1.2.2 u hu.1 g⟩,
        Q.f_D_mem.2⟩, Q.f_D_ne, hP₀, tameExplicitU_v_f_D Q hx, fun _ h ↦ by simp at h, fun w hwS _ ↦ ?_⟩
      rw [quatHeckeT_eq_tameExplicitU_add (hK_L_max [] hwS (by simp)) (New.v_uniformizer w)
        (fun u hu g ↦ Q.f_D_mem.1.2.2 u hu.1 g),
        ← quatHeckeT_eq_tameExplicitU_add (Q.maxCompact_off w hwS) (New.v_uniformizer w) Q.f_D_mem.1.2.2]
      exact Q.heckeT_off w hwS
    | cons u L' ih =>
      have huL' : u ∉ L' := (List.nodup_cons.mp hNodup).1
      have huRam : u ∈ Ram_aux := hSub u List.mem_cons_self
      have hSub' : ∀ w ∈ L', w ∈ Ram_aux := fun w hw ↦ hSub w (List.mem_cons_of_mem u hw)
      obtain ⟨f', lam', hf'_mem, hf'_ne, hPf', hf'_v, hf'_ram, hf'_off⟩ := ih (List.nodup_cons.mp hNodup).2 hSub'
      obtain ⟨H, U₂, h1, h2, hloc⟩ := hK'_ram u huRam
      obtain ⟨c₁, c₂, lam_u, hlam_u_ne, hf''_ne, hf''_mem, hf''_U⟩ :=
        exists_spherical_to_heckeU_eigenform Q.D k u (Q.φ u) (K_L L') (K_L (u :: L'))
          (fun g hg ↦ ⟨hg.1, fun w hw ↦ hg.2 w (List.mem_cons_of_mem u hw)⟩)
          (hK_L_max L' (hRam_off u huRam) huL') (K'_F_loc u) (hK_L_ram (u :: L') List.mem_cons_self huRam)
          (hloc ▸ locWildLevel_le_locGamma0 one_pos h1 h2)
          (fun _ h00 h10 h11 h01 ↦ hloc ▸ unip_mem_locWildLevel h1 h2 h00 h10 h11 h01)
          Q.ω (localUnitChar_eq_one_off_S Q (hRam_off u huRam)) (x_aux u) (hx_aux u huRam) f'
          hf'_mem hf'_ne (Q.a_T u) (hf'_off u (hRam_off u huRam) huL')
      set R_u := quatRightTranslate (V := QuatWeightSpace F (QuatWeight.parallel k))
        (Q.D.diagAtPlace u (Q.φ u) 1 (x_aux u))
      refine ⟨c₁ • f' + c₂ • R_u f', fun w ↦ if w = u then lam_u else lam' w, hf''_mem, hf''_ne,
        hP_step u huRam c₁ c₂ f' hPf', ?_, ?_, ?_⟩
      · have huv : u ≠ v := fun h ↦ hRam_off u huRam (h ▸ Q.v_mem_S)
        rw [map_add, map_smul, map_smul, hf'_v, tameExplicitU_rightTranslate_comm huv f', hf'_v, map_smul, smul_add, smul_comm c₁, smul_comm c₂]
      · intro w hw; rcases List.mem_cons.mp hw with hwu | hwL'
        · subst hwu; exact ⟨by simp [hlam_u_ne], by simpa using hf''_U⟩
        · have hwu : w ≠ u := fun h ↦ huL' (h ▸ hwL')
          obtain ⟨hlam_ne, hU_w⟩ := hf'_ram w hwL'; obtain ⟨Hw, U₂w, h1w, h2w, hlocw⟩ := hK'_ram w (hSub' w hwL')
          rw [quatHeckeOp_locWildLevel_eq_tameExplicitU one_pos h1w h2w (hlocw ▸ hK_L_ram L' hwL' (hSub' w hwL')) (hx_aux w (hSub' w hwL')) hf'_mem.1.2.2] at hU_w
          refine ⟨by simpa [hwu] using hlam_ne, ?_⟩; simp only [hwu, ↓reduceIte]
          rw [quatHeckeOp_locWildLevel_eq_tameExplicitU one_pos h1w h2w
            (hlocw ▸ hK_L_ram (u :: L') (List.mem_cons_of_mem u hwL') (hSub' w hwL')) (hx_aux w (hSub' w hwL')) hf''_mem.1.2.2,
            map_add, map_smul, map_smul, hU_w, tameExplicitU_rightTranslate_comm hwu.symm f', hU_w, map_smul, smul_add, smul_comm c₁, smul_comm c₂]
      · intro w hwS hwcons
        exact quatHeckeT_lincomb_comm (fun h : u = w ↦ hwcons (h ▸ List.mem_cons_self))
          (hK_L_max L' hwS (fun h ↦ hwcons (List.mem_cons_of_mem u h))) (hK_L_max (u :: L') hwS hwcons)
          hf'_mem.1.2.2 (hf'_off w hwS (fun h ↦ hwcons (List.mem_cons_of_mem u h))) hf''_mem.1.2.2
  obtain ⟨f_aux, lam_aux, hf_mem, hf_ne, hPf_aux, hf_v, hf_ram, hf_off⟩ :=
    hind Ram_aux hRam_nodup (fun _ h ↦ h)
  have hK'_le_aux : K'_F ≤ K_L Ram_aux := fun g hg ↦ ⟨hK'_F_le hg, fun w _ ↦ (hK'_F_prod g).mp hg |>.2 w⟩
  have hf_mem' : f_aux ∈ DefiniteQuatFormsChar Q.D k K'_F Q.ω :=
    ⟨⟨hf_mem.1.1, hf_mem.1.2.1, fun w hw g ↦ hf_mem.1.2.2 w (hK'_le_aux hw) g⟩, hf_mem.2⟩
  have hord_off : ∀ {w : New.FinPlace F}, w ∉ Q.S → ∀ g ∈ K'_F_loc w, g ∈ locMaxCompact w →
      (Q.φ w).symm g.val ∈ Q.D.localOrder Q.𝒪 w := fun {w} hwS g _ ⟨M, hM⟩ ↦
    (localOrder_eq_matInt_of_isMaximalCompactAt Q.D Q.𝒪 Q.K w (Q.φ w) Q.K_le (Q.maxCompact_off w hwS) _).mpr
      ⟨M.val, by rw [AlgEquiv.apply_symm_apply, ← hM]; rfl⟩
  refine ⟨f_aux, lam_aux, hf_mem', hf_ne, hPf_aux, ?_, ?_, ?_⟩
  · obtain ⟨r', hr', H, U₂, h1, h2, hloc_v⟩ := hK'_v
    have hlev_v := hloc_v ▸ isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F hK'_F_prod v fun g hg ↦ by
      obtain ⟨M, hM⟩ := (locGamma0_le_locMaxCompact v 1) ((locWildLevel_le_locGamma0 hr' h1 h2) (hloc_v ▸ hg))
      exact (Q.localOrder_at_v _).mpr ⟨M.val, by rw [AlgEquiv.apply_symm_apply, ← hM]; rfl⟩
    rw [quatHeckeOp_locWildLevel_eq_tameExplicitU hr' h1 h2 hlev_v hx hf_mem'.1.2.2, hf_v]
  · intro u huRam
    obtain ⟨hlam_ne, hU_u⟩ := hf_ram u huRam; obtain ⟨H, U₂, h1, h2, hloc_u⟩ := hK'_ram u huRam
    have hlev1 := hloc_u ▸ isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F hK'_F_prod u
      fun g hg ↦ hord_off (hRam_off u huRam) g hg ((locGamma0_le_locMaxCompact u 1)
        ((locWildLevel_le_locGamma0 one_pos h1 h2) (hloc_u ▸ hg)))
    rw [quatHeckeOp_locWildLevel_eq_tameExplicitU one_pos h1 h2 (hloc_u ▸ hK_L_ram Ram_aux huRam huRam) (hx_aux u huRam) hf_mem.1.2.2] at hU_u
    exact ⟨hlam_ne, by rw [quatHeckeOp_locWildLevel_eq_tameExplicitU one_pos h1 h2 hlev1 (hx_aux u huRam) hf_mem'.1.2.2, hU_u]⟩
  · intro u huS huRam
    have hlev_u := hK'_off u huS huRam ▸ isLocalLevelAt_of_restrictedLevel Q.D Q.𝒪 Q.φ K'_F_loc K'_F
      hK'_F_prod u fun g hg ↦ hord_off huS g hg ((hK'_off u huS huRam) ▸ hg)
    rw [quatHeckeT_eq_tameExplicitU_add ⟨fun M ↦ hlev_u.1 _ ⟨M, rfl⟩, fun k hk ↦ hlev_u.2 k hk⟩ (New.v_uniformizer u) hf_mem'.1.2.2,
      ← quatHeckeT_eq_tameExplicitU_add (hK_L_max Ram_aux huS huRam) (New.v_uniformizer u) hf_mem.1.2.2]
    exact hf_off u huS huRam

/-- Exact stabilization on `Ram_aux` preserving `U_{v, x}` and off-`S ∪ Ram_aux` `T_u` eigenvalues. -/
theorem exists_ram_aux_stabilization [NumberField.IsTotallyReal F] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (Ram_aux : List (New.FinPlace F)) (hRam_nodup : Ram_aux.Nodup)
    (hRam_off : ∀ u ∈ Ram_aux, u ∉ Q.S)
    (x_aux : ∀ u : New.FinPlace F, (New.LocField u)ˣ)
    (hx_aux : ∀ u ∈ Ram_aux, Valued.v (x_aux u).val = WithZero.exp (-1))
    (K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (K'_F : Subgroup Q.D.QuatAdelic)
    (hK'_F_prod : ∀ g : Q.D.QuatAdelic, g ∈ K'_F ↔ g ∈ Q.D.adelicOrderUnits Q.𝒪 ∧
      ∀ u : New.FinPlace F, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) ∈ K'_F_loc u)
    (hK'_F_le : K'_F ≤ Q.K)
    (hK'_v : ∃ (r' : ℕ) (_ : 0 < r') (H U₂ : Subgroup (New.LocField v)ˣ) (h1 : _) (h2 : _),
      K'_F_loc v = locWildLevel v r' H U₂ h1 h2)
    (hK'_ram : ∀ u ∈ Ram_aux, ∃ (H U₂ : Subgroup (New.LocField u)ˣ) (h1 : _) (h2 : _),
      K'_F_loc u = locWildLevel u 1 H U₂ h1 h2)
    (hK'_off : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ Ram_aux → K'_F_loc u = locMaxCompact u) :
    ∃ (f_aux : DefiniteQuatFn Q.D (QuatWeight.parallel k)) (lam_aux : New.FinPlace F → ℂ),
      f_aux ∈ DefiniteQuatFormsChar Q.D k K'_F Q.ω ∧ f_aux ≠ 0 ∧
      quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) K'_F f_aux = ι Q.α_v • f_aux ∧
      (∀ u ∈ Ram_aux, lam_aux u ≠ 0 ∧
        quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (x_aux u) 1) K'_F f_aux = lam_aux u • f_aux) ∧
      (∀ u : New.FinPlace F, u ∉ Q.S → u ∉ Ram_aux →
        quatHeckeT Q.D u (Q.φ u) K'_F f_aux = Q.a_T u • f_aux) := by
  obtain ⟨f, lam, h1, h2, -, h3, h4, h5⟩ := exists_ram_aux_stabilization_preserving Q hx Ram_aux
    hRam_nodup hRam_off x_aux hx_aux K'_F_loc K'_F hK'_F_prod hK'_F_le hK'_v hK'_ram hK'_off
    (fun _ ↦ True) trivial (fun _ _ _ _ _ _ ↦ trivial)
  exact ⟨f, lam, h1, h2, h3, h4, h5⟩

end OrderStabilization

end Lib.HilbertGalois.BaseChange
