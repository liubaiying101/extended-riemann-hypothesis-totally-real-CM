module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOpAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOps
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux2
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpAux
import Mathlib.Topology.Sheaves.Presheaf

/-! # Composite Hecke operators with `U_{v₀}^{M_{v₀}}` -/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0CompositeOp

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

private lemma v0_composite_F {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T T_dedup : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hlF_nodup : (v₀ :: v :: S.Ram_aux ++ T_dedup).Nodup)
    (hT_mem : ∀ u, u ∈ T_dedup ↔ u ∈ T)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_Tj : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    ∃ rFj : MonoidAlgebra ℂ Q.D.QuatAdelic,
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : Q.D.QuatAdelic → V},
        (∀ u ∈ S.K'_F, ∀ g, f (g * u) = f g) →
        ((quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
          (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦
            quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod)
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (g_Tj u)) S.K'_F).prod f) =
          (New.rightRegular ℂ Q.D.QuatAdelic V).asAlgebraHom rFj f) ∧
      (∀ q : Q.D.QuatAdelic ⧸ S.K'_F, New.Variety.cosetFn S.K'_F rFj q = open scoped Classical in
        if q.out ∈ (S.K'_F : Set Q.D.QuatAdelic) *
            {quatFinProd Q.D Q.φ (heckeSupportF_v0 S v₀ T)
              (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_Tj)} *
            (S.K'_F : Set Q.D.QuatAdelic)
        then 1 else 0) := by
  classical
  have hlevF := (mem_K'_F_iff_and_isLocalLevelAt S).2
  have hocF := (isOpen_isCompact_K_loc S).1
  have hMv : S.r' ≤ M := le_trans (le_max_left _ _) (le_trans S.r₀_ge hM)
  let lF := v₀ :: v :: S.Ram_aux ++ T_dedup
  let gF := heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_Tj
  obtain ⟨rFj, hrFj_coset, hrFj_act⟩ := heckeOpsAux_exists_monoidAlgebra_of_distinct_hecke
    Q.φ S.K'_F_loc hlevF (fun u ↦ (hocF u).1) (fun u ↦ (hocF u).2) lF hlF_nodup gF
  refine ⟨rFj, ?_, ?_⟩
  · intro V _ _ f hf
    let hpF := fun u g₀ (g : Q.D.QuatAdelic → V) hg ↦
      compositeOpAux_quatHeckeOp_rightInv (hlevF u) (hocF u).1 (hocF u).2 g₀ g hg
    have hT_eq : (T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (g_Tj u)) S.K'_F).prod f =
        (T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f :=
      compositeOpAux_list_prod_eq_of_rightInv S.K'_F _ _ (fun u g hg ↦ hpF u (gF u) g hg) T_dedup
        (fun u hu g _ ↦ by
          obtain ⟨huS, _, _, w₁, w₂, hne, hw₁, hw₂⟩ := hT u ((hT_mem u).mp hu)
          have huR : u ∉ S.Ram_aux := fun hR ↦ hne (((S.Ram_aux_props u hR).2.2.2.2.2.1 w₁ hw₁).trans
            ((S.Ram_aux_props u hR).2.2.2.2.2.1 w₂ hw₂).symm)
          dsimp only [gF]; rw [heckeLocalMatF_v0_at_T S v₀ hv₀_S M_v0 M M_aux T g_Tj ((hT_mem u).mp hu) huS huR]) hf
    have hR_eq : (S.Ram_aux.map fun u ↦
            quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f) =
        (S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f) :=
      compositeOpAux_list_prod_eq_of_rightInv S.K'_F _ _ (fun u g hg ↦ hpF u (gF u) g hg) S.Ram_aux
        (fun u hu g hg ↦ by
          obtain ⟨_, _, _, _, hx_aux, _, _, _, _, hU₂_u, hU₂_c, hKu⟩ := S.Ram_aux_props u hu
          dsimp only [gF]; rw [heckeLocalMatF_v0_at_Ram S v₀ hv₀_S M_v0 M M_aux T g_Tj hu, quatLocEmb_diagGL]
          exact quatHeckeOp_wild_pow one_pos hU₂_u hU₂_c (hKu ▸ hlevF u) hx_aux (hM_aux u hu) hg)
        (compositeOpAux_list_prod_rightInv S.K'_F
          (fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F)
          (fun u g hg ↦ hpF u (gF u) g hg) T_dedup hf)
    have hRT_inv := compositeOpAux_list_prod_rightInv S.K'_F
      (fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F)
      (fun u g hg ↦ hpF u (gF u) g hg) (S.Ram_aux ++ T_dedup) hf
    rw [List.map_append, List.prod_append] at hRT_inv
    have hv_eq : (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M)
        ((S.Ram_aux.map fun u ↦
            quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (g_Tj u)) S.K'_F).prod f)) =
        quatHeckeOp (quatLocEmb Q.D v (Q.φ v) (gF v)) S.K'_F
          ((S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod
            ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f)) := by
      rw [hT_eq, hR_eq]; dsimp only [gF]
      rw [heckeLocalMatF_v0_at_v S v₀ hv₀_ne M_v0 M M_aux T g_Tj, quatLocEmb_diagGL]
      obtain ⟨hU₂_u, hU₂_c, _, hKv⟩ := S.K'_F_loc_v
      exact quatHeckeOp_wild_pow S.r'_pos hU₂_u hU₂_c (hKv ▸ hlevF v) hx (le_trans S.r'_pos hMv) hRT_inv
    have hv0_eq : (quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0)
        (quatHeckeOp (quatLocEmb Q.D v (Q.φ v) (gF v)) S.K'_F
          ((S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod
            ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f))) =
        quatHeckeOp (quatLocEmb Q.D v₀ (Q.φ v₀) (gF v₀)) S.K'_F
          (quatHeckeOp (quatLocEmb Q.D v (Q.φ v) (gF v)) S.K'_F
            ((S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod
              ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f))) := by
      dsimp only [gF]; rw [heckeLocalMatF_v0_at_v0 S v₀ M_v0 M M_aux T g_Tj, quatLocEmb_diagGL]
      exact quatHeckeU_locK1_pow hr_v0 (hKF_v0 ▸ hlevF v₀) (New.v_uniformizer v₀) hM_v0 (hpF v _ _ hRT_inv)
    have h_list : (lF.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f =
        quatHeckeOp (quatLocEmb Q.D v₀ (Q.φ v₀) (gF v₀)) S.K'_F
          (quatHeckeOp (quatLocEmb Q.D v (Q.φ v) (gF v)) S.K'_F
            ((S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod
              ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (gF u)) S.K'_F).prod f))) := by
      dsimp only [lF]
      rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons, List.map_append,
        List.prod_cons, List.prod_cons, List.prod_append, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp]
    change (quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ((quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) _) = _
    rw [hv_eq, hv0_eq, ← h_list, hrFj_act hf]
  · intro q; rw [hrFj_coset q, show lF.toFinset = heckeSupportF_v0 S v₀ T by
      ext u; simp only [lF, heckeSupportF_v0, List.cons_append, List.mem_toFinset, List.mem_cons,
        List.mem_append, hT_mem u, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h) <;> [exact .inl (.inl (.inl h)); exact .inl (.inl (.inr h)); exact .inl (.inr h); exact .inr h]
      · rintro (((h | h) | h) | h) <;> [exact .inl h; exact .inr (.inl h); exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h))]]

private lemma v0_composite_L {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {σ : L ≃ₐ[F] L} (hσ_ord : orderOf σ = p)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} (hw_v_q : w_v.q = v.q)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_w10 : S.K_L_loc w₁₀ = locK1 w₁₀ r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T T_dedup : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hlL_nodup : (w₁₀ :: w_v :: S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick).Nodup)
    (hT_mem : ∀ u, u ∈ T_dedup ↔ u ∈ T)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_Tj : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    let D_L := baseChangeQuat Q.D L
    let φ_L : ∀ w : New.FinPlace L, D_L.atFinPlace w ≃ₐ[New.LocField w]
        Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
    ∃ rLj : MonoidAlgebra ℂ D_L.QuatAdelic,
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D_L.QuatAdelic → V},
        (∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) →
        ((quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ∘ₗ
          (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod)
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb D_L (w_pick u) (φ_L (w_pick u))
            (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
              (g_Tj ((w_pick u).below F)))) S.K_L).prod f) =
          (New.rightRegular ℂ D_L.QuatAdelic V).asAlgebraHom rLj f) ∧
      (∀ q : D_L.QuatAdelic ⧸ S.K_L, New.Variety.cosetFn S.K_L rLj q = open scoped Classical in
        if q.out ∈ (S.K_L : Set D_L.QuatAdelic) *
            {quatFinProd D_L φ_L (heckeSupportL_v0 S w₁₀ T w_pick)
              (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_Tj)} *
            (S.K_L : Set D_L.QuatAdelic)
        then 1 else 0) := by
  classical
  intro D_L φ_L
  have hlevL := (mem_K_L_iff_and_isLocalLevelAt S).2
  have hocL := (isOpen_isCompact_K_loc S).2
  have hx_w10 : Valued.v (Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
      (New.uniformizer v₀)).val = WithZero.exp (-1) := by
    have hbij := (split_place_structure S hp hdeg hσ_ord hw₁₀_split hw₁₀).2.2.2.1 w₁₀ hw₁₀
    exact (testFnAux_v_locMap_of_bijective hw₁₀ hw₁₀ hbij (New.uniformizer v₀).val).trans
      (New.v_uniformizer v₀)
  have hxL_val : Valued.v S.x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
  have hMw : S.r_w ≤ M := le_trans (le_max_right _ _) (le_trans S.r₀_ge hM)
  let lL := w₁₀ :: w_v :: S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick
  let gL := heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_Tj
  obtain ⟨rLj, hrLj_coset, hrLj_act⟩ := heckeOpsAux_exists_monoidAlgebra_of_distinct_hecke
    φ_L S.K_L_loc hlevL (fun w ↦ (hocL w).1) (fun w ↦ (hocL w).2) lL hlL_nodup gL
  refine ⟨rLj, ?_, ?_⟩
  · intro V _ _ f hf
    let hpL := fun w g₀ (g : D_L.QuatAdelic → V) hg ↦
      compositeOpAux_quatHeckeOp_rightInv (hlevL w) (hocL w).1 (hocL w).2 g₀ g hg
    have hw10_ne_v : w₁₀ ≠ w_v := fun h ↦ hv₀_ne (hw₁₀.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v))
    have hT_eq : (T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb D_L (w_pick u) (φ_L (w_pick u))
          (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
            (g_Tj ((w_pick u).below F)))) S.K_L).prod f =
        ((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f := by
      conv_rhs => rw [List.map_map]
      exact compositeOpAux_list_prod_eq_of_rightInv S.K_L _ _ (fun u g hg ↦ hpL (w_pick u) _ g hg)
        T_dedup (fun u hu g _ ↦ by
          obtain ⟨huS, hwu, _, w₁, w₂, hne, hw₁, hw₂⟩ := hT u ((hT_mem u).mp hu)
          have huR : u ∉ S.Ram_aux := fun hR ↦ hne (((S.Ram_aux_props u hR).2.2.2.2.2.1 w₁ hw₁).trans
            ((S.Ram_aux_props u hR).2.2.2.2.2.1 w₂ hw₂).symm)
          dsimp only [Function.comp_def, gL]
          rw [heckeLocalMatL_v0_at_T S v₀ hv₀_S w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_Tj ((hT_mem u).mp hu) huS huR hwu]) hf
    have hT_inv := compositeOpAux_list_prod_rightInv S.K_L
      (fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L)
      (fun w g hg ↦ hpL w (gL w) g hg) (T_dedup.map w_pick) hf
    have hR_eq : (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod
          (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f) =
        ((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod
          (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f) := by
      conv_rhs => rw [List.map_map]
      exact compositeOpAux_list_prod_eq_of_rightInv S.K_L _ _ (fun u g hg ↦ hpL (S.w_aux u) (gL (S.w_aux u)) g hg)
        S.Ram_aux (fun u hu g hg ↦ by
          obtain ⟨_, _, _, _, _, _, hKw, _⟩ := S.Ram_aux_props u hu
          dsimp only [Function.comp_def, gL]
          rw [heckeLocalMatL_v0_at_Ram S v₀ hv₀_S w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_Tj hu, quatLocEmb_diagGL]
          exact quatHeckeU_locK1_pow one_pos (hKw ▸ hlevL (S.w_aux u)) (New.v_uniformizer (S.w_aux u)) (hM_aux u hu) hg) hT_inv
    have hRT_inv := compositeOpAux_list_prod_rightInv S.K_L
      (fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L)
      (fun w g hg ↦ hpL w (gL w) g hg)
      (S.Ram_aux.map S.w_aux ++ T_dedup.map w_pick) hf
    rw [List.map_append, List.prod_append] at hRT_inv
    have hwv_eq : (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M)
        ((S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod
          ((T_dedup.map fun u ↦ quatHeckeOp (quatLocEmb D_L (w_pick u) (φ_L (w_pick u))
            (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_Tj ((w_pick u).below F)))) S.K_L).prod f)) =
        quatHeckeOp (quatLocEmb D_L w_v (φ_L w_v) (gL w_v)) S.K_L
          (((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod
            (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f)) := by
      rw [hT_eq, hR_eq]; dsimp only [gL]
      rw [heckeLocalMatL_v0_at_wv S v₀ w₁₀ hw₁₀ hw10_ne_v M_v0 M M_aux T w_pick g_Tj, quatLocEmb_diagGL]
      exact quatHeckeU_locK1_pow S.r_w_pos (S.K_L_loc_wv ▸ hlevL w_v) hxL_val (le_trans S.r_w_pos hMw) hRT_inv
    have hw10_eq : (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0)
        (quatHeckeOp (quatLocEmb D_L w_v (φ_L w_v) (gL w_v)) S.K_L
          (((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod
            (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f))) =
        quatHeckeOp (quatLocEmb D_L w₁₀ (φ_L w₁₀) (gL w₁₀)) S.K_L
          (quatHeckeOp (quatLocEmb D_L w_v (φ_L w_v) (gL w_v)) S.K_L
            (((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod
              (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f))) := by
      dsimp only [gL]; rw [heckeLocalMatL_v0_at_w10 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_Tj, quatLocEmb_diagGL]
      exact quatHeckeU_locK1_pow hr_v0 (hKL_w10 ▸ hlevL w₁₀) hx_w10 hM_v0 (hpL w_v _ _ hRT_inv)
    have h_list : (lL.map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f =
        quatHeckeOp (quatLocEmb D_L w₁₀ (φ_L w₁₀) (gL w₁₀)) S.K_L
          (quatHeckeOp (quatLocEmb D_L w_v (φ_L w_v) (gL w_v)) S.K_L
            (((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod
              (((T_dedup.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w) (gL w)) S.K_L).prod f))) := by
      dsimp only [lL]
      rw [List.cons_append, List.cons_append, List.map_cons, List.map_cons, List.map_append,
        List.prod_cons, List.prod_cons, List.prod_append, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp]
    change (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ((quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) _) = _
    rw [hwv_eq, hw10_eq, ← h_list, hrLj_act hf]
  · intro q; rw [hrLj_coset q, show lL.toFinset = heckeSupportL_v0 S w₁₀ T w_pick by
      ext w; simp only [lL, heckeSupportL_v0, List.cons_append, List.mem_toFinset, List.mem_cons,
        List.mem_append, List.mem_map, hT_mem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h) <;> [exact .inl (.inl (.inl h)); exact .inl (.inl (.inr h)); exact .inl (.inr h); exact .inr h]
      · rintro (((h | h) | h) | h) <;> [exact .inl h; exact .inr (.inl h); exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h))]]

theorem exists_monoidAlgebra_of_composite_hecke_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {σ : L ≃ₐ[F] L} (hσ_ord : orderOf σ = p)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} (hw_v_q : w_v.q = v.q)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_w10 : S.K_L_loc w₁₀ = locK1 w₁₀ r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (e : New.FinPlace F → ℕ) :
    let D_L := baseChangeQuat Q.D L
    let φ_L : ∀ w : New.FinPlace L, D_L.atFinPlace w ≃ₐ[New.LocField w]
        Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
    let opF {V : Type} [AddCommGroup V] [Module ℂ V] : Module.End ℂ (Q.D.QuatAdelic → V) :=
      (quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
        (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
        (S.Ram_aux.map fun u ↦
          quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
        (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod
    let opL {V : Type} [AddCommGroup V] [Module ℂ V] : Module.End ℂ (D_L.QuatAdelic → V) :=
      (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ∘ₗ (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
        (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
        (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod
    ∃ (m : ℕ) (c : Fin m → ℂ) (g_T : Fin m → ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
      (rF : Fin m → MonoidAlgebra ℂ Q.D.QuatAdelic) (rL : Fin m → MonoidAlgebra ℂ D_L.QuatAdelic),
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (f : Q.D.QuatAdelic → V),
        (∀ u ∈ S.K'_F, ∀ g, f (g * u) = f g) →
        opF f = ∑ j : Fin m, c j • (New.rightRegular ℂ Q.D.QuatAdelic V).asAlgebraHom (rF j) f) ∧
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (f : D_L.QuatAdelic → V),
        (∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) →
        opL f = ∑ j : Fin m, c j • (New.rightRegular ℂ D_L.QuatAdelic V).asAlgebraHom (rL j) f) ∧
      (∀ (j : Fin m) (q : Q.D.QuatAdelic ⧸ S.K'_F), New.Variety.cosetFn S.K'_F (rF j) q = open scoped Classical in
        if q.out ∈ (S.K'_F : Set Q.D.QuatAdelic) *
            {quatFinProd Q.D Q.φ (heckeSupportF_v0 S v₀ T)
              (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T (g_T j))} *
            (S.K'_F : Set Q.D.QuatAdelic)
        then 1 else 0) ∧
      (∀ (j : Fin m) (q : D_L.QuatAdelic ⧸ S.K_L), New.Variety.cosetFn S.K_L (rL j) q = open scoped Classical in
        if q.out ∈ (S.K_L : Set D_L.QuatAdelic) *
            {quatFinProd D_L φ_L (heckeSupportL_v0 S w₁₀ T w_pick)
              (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick (g_T j))} *
            (S.K_L : Set D_L.QuatAdelic)
        then 1 else 0) := by
  classical
  intro D_L φ_L opF opL
  have hlevF := (mem_K'_F_iff_and_isLocalLevelAt S).2; have hlevL := (mem_K_L_iff_and_isLocalLevelAt S).2
  have hocF := (isOpen_isCompact_K_loc S).1; have hocL := (isOpen_isCompact_K_loc S).2
  let e' : New.FinPlace F → ℕ := fun u ↦ T.count u * e u
  obtain ⟨m, c, g_T, hexpF, hexpL⟩ := compositeOpAux_split_T_list_expansion hp hdeg hσ_ord S w_pick
    e' T.dedup (List.nodup_dedup T) fun u hu ↦ hT u (List.mem_dedup.mp hu)
  have hpresT_F : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (u : New.FinPlace F)
      (f : Q.D.QuatAdelic → V), (∀ k ∈ S.K'_F, ∀ g, f (g * k) = f g) →
      ∀ k ∈ S.K'_F, ∀ g, quatHeckeT Q.D u (Q.φ u) S.K'_F f (g * k) = quatHeckeT Q.D u (Q.φ u) S.K'_F f g :=
    fun u _ hf ↦ compositeOpAux_quatHeckeOp_rightInv (hlevF u) (hocF u).1 (hocF u).2 _ _ hf
  have hcommT_F : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (u₁ u₂ : New.FinPlace F)
      (f : Q.D.QuatAdelic → V), (∀ k ∈ S.K'_F, ∀ g, f (g * k) = f g) →
      quatHeckeT Q.D u₁ (Q.φ u₁) S.K'_F (quatHeckeT Q.D u₂ (Q.φ u₂) S.K'_F f) =
        quatHeckeT Q.D u₂ (Q.φ u₂) S.K'_F (quatHeckeT Q.D u₁ (Q.φ u₁) S.K'_F f) := fun u₁ u₂ f hf ↦ by
    by_cases h : u₁ = u₂
    · subst h; rfl
    · exact compositeOpAux_quatHeckeOp_commute_ne Q.φ S.K'_F_loc hlevF (fun u ↦ (hocF u).1) (fun u ↦ (hocF u).2) h _ _ hf
  have hpresT_L : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (u : New.FinPlace F)
      (f : D_L.QuatAdelic → V), (∀ k ∈ S.K_L, ∀ g, f (g * k) = f g) →
      ∀ k ∈ S.K_L, ∀ g, quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L f (g * k) =
        quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L f g :=
    fun u _ hf ↦ compositeOpAux_quatHeckeOp_rightInv (hlevL (w_pick u)) (hocL (w_pick u)).1 (hocL (w_pick u)).2 _ _ hf
  have hcommT_L : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (u₁ u₂ : New.FinPlace F)
      (f : D_L.QuatAdelic → V), (∀ k ∈ S.K_L, ∀ g, f (g * k) = f g) →
      quatHeckeT D_L (w_pick u₁) (φ_L (w_pick u₁)) S.K_L (quatHeckeT D_L (w_pick u₂) (φ_L (w_pick u₂)) S.K_L f) =
      quatHeckeT D_L (w_pick u₂) (φ_L (w_pick u₂)) S.K_L (quatHeckeT D_L (w_pick u₁) (φ_L (w_pick u₁)) S.K_L f) :=
    fun u₁ u₂ f hf ↦ by
      by_cases h : w_pick u₁ = w_pick u₂
      · rw [h]
      · exact compositeOpAux_quatHeckeOp_commute_ne φ_L S.K_L_loc hlevL (fun w ↦ (hocL w).1) (fun w ↦ (hocL w).2) h _ _ hf
  obtain ⟨hlF_nodup, hlL_nodup⟩ := v0_composite_nodup_lists S v₀ hv₀_S hv₀_ne w₁₀ hw₁₀ T.dedup
    (List.nodup_dedup T) w_pick fun u hu ↦ hT u (List.mem_dedup.mp hu)
  have hF_all := fun j : Fin m ↦ v0_composite_F hx S v₀ hv₀_S hv₀_ne r_v0 hr_v0 hKF_v0 M_v0 hM_v0
    M hM M_aux hM_aux T T.dedup w_pick hlF_nodup (fun _ ↦ List.mem_dedup) hT (g_T j)
  have hL_all := fun j : Fin m ↦ v0_composite_L hp hdeg hσ_ord hw_v_q hx S v₀ hv₀_S hv₀_ne r_v0 hr_v0
    w₁₀ hw₁₀ hw₁₀_split hKL_w10 M_v0 hM_v0 M hM M_aux hM_aux T T.dedup w_pick hlL_nodup (fun _ ↦ List.mem_dedup) hT (g_T j)
  choose rF hF_act hF_cos using hF_all
  choose rL hL_act hL_cos using hL_all
  refine ⟨m, c, g_T, rF, rL, ?_, ?_, hF_cos, hL_cos⟩
  · intro V _ _ f hf
    have hT_eq := compositeOpAux_list_prod_pow_dedup S.K'_F _ hpresT_F hcommT_F e T hf
    dsimp only [opF]; simp only [LinearMap.comp_apply]
    rw [hT_eq]
    change _ = ∑ j : Fin m, c j • (New.rightRegular ℂ Q.D.QuatAdelic V).asAlgebraHom (rF j) f
    rw [show (T.dedup.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ (T.count u * e u)) =
        T.dedup.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e' u from rfl, hexpF hf]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) (hF_act j hf)
  · intro V _ _ f hf
    have hT_eq := compositeOpAux_list_prod_pow_dedup S.K_L _ hpresT_L hcommT_L e T hf
    dsimp only [opL]; simp only [LinearMap.comp_apply]
    rw [hT_eq]; dsimp only [φ_L]
    rw [show (T.dedup.map fun u ↦ quatHeckeT D_L (w_pick u)
          (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F))) S.K_L ^ (T.count u * e u)) =
        T.dedup.map fun u ↦ quatHeckeT D_L (w_pick u)
          (baseChangeFinSplit Q.D rfl (Q.φ ((w_pick u).below F))) S.K_L ^ e' u from rfl, hexpL hf]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) (hL_act j hf)

end V0CompositeOp
end Lib.HilbertGalois.BaseChange
