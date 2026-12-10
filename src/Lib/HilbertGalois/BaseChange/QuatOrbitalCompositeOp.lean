module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOpAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOps
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Group-ring expansion of the composite Hecke operators on `F` and `L`

Defines `heckeSupportF`, `heckeSupportL`, `heckeLocalMatF`, `heckeLocalMatL` and proves
`exists_monoidAlgebra_of_composite_hecke`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section CompositeOp

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

/-- Finite support of the `F`-side pure double-coset operator. -/
def heckeSupportF (S : TwistedTraceSetup Q p σ w_v hw_v x) (q₀ : New.FinPlace F)
    (T : List (New.FinPlace F)) : Finset (New.FinPlace F) :=
  open scoped Classical in insert q₀ (insert v (S.Ram_aux.toFinset ∪ T.toFinset))

/-- Finite support of the `L`-side pure double-coset operator. -/
def heckeSupportL (S : TwistedTraceSetup Q p σ w_v hw_v x) (w_q₀ : New.FinPlace L)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L) :
    Finset (New.FinPlace L) :=
  open scoped Classical in
  insert w_q₀ (insert w_v ((S.Ram_aux.map S.w_aux).toFinset ∪ (T.map w_pick).toFinset))

/-- Local double-coset matrix on `F` at place `u` for a pure summand with `g_T` at `T`. -/
def heckeLocalMatF (S : TwistedTraceSetup Q p σ w_v hw_v x) (q₀ : New.FinPlace F)
    (M : ℕ) (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) :=
  open scoped Classical in
  if u = q₀ then TauCeti.diagGL ![New.uniformizer u, 1]
  else if hv : u = v then hv ▸ TauCeti.diagGL ![x ^ M, 1]
  else if u ∈ S.Ram_aux then TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1]
  else if u ∈ T then g_T u
  else 1

/-- Local double-coset matrix on `L` at place `w` for a pure summand with `g_T` at `T`. -/
def heckeLocalMatL (S : TwistedTraceSetup Q p σ w_v hw_v x) (w_q₀ : New.FinPlace L)
    (M : ℕ) (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (w : New.FinPlace L) : GL (Fin 2) (New.LocField w) :=
  open scoped Classical in
  if w = w_q₀ then
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
      (TauCeti.diagGL ![New.uniformizer (w.below F), 1])
  else if hwv : w = w_v then hwv ▸ TauCeti.diagGL ![S.x_L ^ M, 1]
  else if w.below F ∈ S.Ram_aux ∧ w = S.w_aux (w.below F) then
    TauCeti.diagGL ![New.uniformizer w ^ M_aux (w.below F), 1]
  else if w.below F ∈ T ∧ w = w_pick (w.below F) then
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T (w.below F))
  else 1

/-- **Matching group-ring expansion of the composite Hecke operators** on `F` and `L`. -/
theorem exists_monoidAlgebra_of_composite_hecke (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p) (hw_v_q : w_v.q = v.q)
    (hx : Valued.v x.val = WithZero.exp (-1)) (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (hw_q₀ : w_q₀.below F = q₀) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧ (w_pick u).q = u.q ∧
      w_pick u ∉ S.S_L ∧ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (e : New.FinPlace F → ℕ) :
    let D_L := baseChangeQuat Q.D L
    let φ_L := fun w : New.FinPlace L ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
    ∃ (m : ℕ) (c : Fin m → ℂ)
      (g_T : Fin m → ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
      (a_F : Fin m → MonoidAlgebra ℂ Q.D.QuatAdelic) (a_L : Fin m → MonoidAlgebra ℂ D_L.QuatAdelic),
      (∀ j q, New.Variety.cosetFn S.K'_F (a_F j) q = open scoped Classical in
        if q.out ∈ (S.K'_F : Set Q.D.QuatAdelic) *
          {quatFinProd Q.D Q.φ (heckeSupportF S q₀ T) (heckeLocalMatF S q₀ M M_aux T (g_T j))} *
          (S.K'_F : Set Q.D.QuatAdelic) then 1 else 0) ∧
      (∀ j q, New.Variety.cosetFn S.K_L (a_L j) q = open scoped Classical in
        if q.out ∈ (S.K_L : Set D_L.QuatAdelic) *
          {quatFinProd D_L φ_L (heckeSupportL S w_q₀ T w_pick)
            (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j))} *
          (S.K_L : Set D_L.QuatAdelic) then 1 else 0) ∧
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : Q.D.QuatAdelic → V},
        (∀ u ∈ S.K'_F, ∀ g, f (g * u) = f g) →
        (quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F ∘ₗ
          (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦
            quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f =
          (New.rightRegular ℂ Q.D.QuatAdelic V).asAlgebraHom (∑ j : Fin m, c j • a_F j) f) ∧
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D_L.QuatAdelic → V},
        (∀ u ∈ S.K_L, ∀ g, f (g * u) = f g) →
        (quatHeckeT D_L w_q₀ (φ_L w_q₀) S.K_L ∘ₗ (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
          (S.Ram_aux.map fun u ↦
            quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
          (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod) f =
          (New.rightRegular ℂ D_L.QuatAdelic V).asAlgebraHom
            (∑ j : Fin m, c j • a_L j) f) := by
  classical
  intro D_L φ_L
  let T₀ := T.dedup
  have hT₀_mem : ∀ u ∈ T₀, u ∈ T := fun u hu ↦ List.mem_dedup.mp hu
  obtain ⟨m, c, g_T, hTF, hTL⟩ := compositeOpAux_split_T_list_expansion hp hdeg hσ_ord S w_pick
    (fun u ↦ T.count u * e u) T₀ (List.nodup_dedup T) fun u hu ↦ by
      obtain ⟨h1, _, h3, _, h5, h6⟩ := hT u (hT₀_mem u hu); exact ⟨h1, h3, h5, h6⟩
  let l_F : List (New.FinPlace F) := q₀ :: v :: (S.Ram_aux ++ T₀)
  let l_L : List (New.FinPlace L) := w_q₀ :: w_v :: (S.Ram_aux.map S.w_aux ++ T₀.map w_pick)
  have hq₀_ne_v : q₀ ≠ v := fun h ↦ hq₀_S (h ▸ Q.v_mem_S)
  have hq₀_ram : q₀ ∉ S.Ram_aux := fun h ↦ (hq₀_SL (S.w_aux q₀) (S.Ram_aux_props q₀ h).2.1).1 (S.Ram_aux_props q₀ h).2.2.2.1
  have hq₀_T₀ : q₀ ∉ T₀ := fun h ↦ (hT q₀ (hT₀_mem q₀ h)).2.1 rfl
  have hv_ram : v ∉ S.Ram_aux := fun h ↦ (S.Ram_aux_props v h).1 Q.v_mem_S
  have hv_T₀ : v ∉ T₀ := fun h ↦ (hT v (hT₀_mem v h)).1 Q.v_mem_S
  have hdisj : ∀ u ∈ S.Ram_aux, u ∉ T₀ := fun u hram hTmem ↦ by
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := (hT u (hT₀_mem u hTmem)).2.2.2.2.2
    have hq := (S.Ram_aux_props u hram).2.2.2.2.2.1; exact hne ((hq w₁ hw₁).trans (hq w₂ hw₂).symm)
  have hl_F_nodup : l_F.Nodup := List.nodup_cons.mpr ⟨by simp [hq₀_ne_v, hq₀_ram, hq₀_T₀],
    List.nodup_cons.mpr ⟨by simp [hv_ram, hv_T₀], List.nodup_append.mpr ⟨S.Ram_aux_nodup, List.nodup_dedup T, fun a ha b hb h ↦ hdisj a ha (h ▸ hb)⟩⟩⟩
  have hl_L_nodup : l_L.Nodup := List.Nodup.of_map (fun w : New.FinPlace L ↦ w.below F) (by
    rw [show l_L.map (fun w : New.FinPlace L ↦ w.below F) = l_F by
      simp only [l_L, l_F, List.map_cons, List.map_append, List.map_map, hw_q₀, hw_v]
      congr 2; congr 1
      · exact (List.map_congr_left fun u hu ↦ (S.Ram_aux_props u hu).2.1).trans (List.map_id _)
      · exact (List.map_congr_left fun u hu ↦ (hT u (hT₀_mem u hu)).2.2.1).trans (List.map_id _)]
    exact hl_F_nodup)
  choose a_F haF_coset haF_act using fun j : Fin m ↦
    exists_monoidAlgebra_of_distinct_hecke Q.φ S.K'_F_loc (mem_K'_F_iff_and_isLocalLevelAt S).2
      (fun u ↦ ((isOpen_isCompact_K_loc S).1 u).1) (fun u ↦ ((isOpen_isCompact_K_loc S).1 u).2)
      l_F hl_F_nodup (heckeLocalMatF S q₀ M M_aux T (g_T j))
  choose a_L haL_coset haL_act using fun j : Fin m ↦
    exists_monoidAlgebra_of_distinct_hecke φ_L S.K_L_loc (mem_K_L_iff_and_isLocalLevelAt S).2
      (fun w ↦ ((isOpen_isCompact_K_loc S).2 w).1) (fun w ↦ ((isOpen_isCompact_K_loc S).2 w).2)
      l_L hl_L_nodup (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j))
  have hM_ge : 1 ≤ M := le_trans (le_trans S.r'_pos (le_max_left _ _)) (S.r₀_ge.trans hM)
  refine ⟨m, c, g_T, a_F, a_L,
    fun j q ↦ by rw [haF_coset j q, show l_F.toFinset = heckeSupportF S q₀ T by ext u; simp [l_F, heckeSupportF, T₀]],
    fun j q ↦ by rw [haL_coset j q, show l_L.toFinset = heckeSupportL S w_q₀ T w_pick by ext w; simp [l_L, heckeSupportL, T₀]], ?_, ?_⟩
  · intro V _ _ f hf
    let hpF := fun u g₀ (g : Q.D.QuatAdelic → V) hg ↦ compositeOpAux_quatHeckeOp_rightInv ((mem_K'_F_iff_and_isLocalLevelAt S).2 u)
      ((isOpen_isCompact_K_loc S).1 u).1 ((isOpen_isCompact_K_loc S).1 u).2 g₀ g hg
    have hcomm : ∀ u₁ u₂ (g : Q.D.QuatAdelic → V), (∀ k ∈ S.K'_F, ∀ y, g (y * k) = g y) →
        quatHeckeT Q.D u₁ (Q.φ u₁) S.K'_F (quatHeckeT Q.D u₂ (Q.φ u₂) S.K'_F g) =
          quatHeckeT Q.D u₂ (Q.φ u₂) S.K'_F (quatHeckeT Q.D u₁ (Q.φ u₁) S.K'_F g) := fun u₁ u₂ g hg ↦ by
      rcases eq_or_ne u₁ u₂ with rfl | hne
      · rfl
      · exact compositeOpAux_quatHeckeOp_commute_ne Q.φ S.K'_F_loc (mem_K'_F_iff_and_isLocalLevelAt S).2
          (fun u ↦ ((isOpen_isCompact_K_loc S).1 u).1) (fun u ↦ ((isOpen_isCompact_K_loc S).1 u).2) hne _ _ hg
    simp only [LinearMap.comp_apply]
    rw [compositeOpAux_list_prod_pow_dedup S.K'_F (fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F) (fun u g hg ↦ hpF u _ g hg) hcomm e T hf,
      hTF hf, map_sum, map_sum, map_sum, map_sum (New.rightRegular ℂ Q.D.QuatAdelic V).asAlgebraHom]
    simp_rw [map_smul]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) ?_
    have hT_eq := compositeOpAux_list_prod_eq_of_rightInv S.K'_F (fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (g_T j u)) S.K'_F)
      (fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F)
      (fun u g hg ↦ hpF u _ g hg) T₀ (fun u hu g _ ↦ by
        simp [heckeLocalMatF, show u ≠ q₀ from fun h ↦ hq₀_T₀ (h ▸ hu), show u ≠ v from fun h ↦ hv_T₀ (h ▸ hu),
          show u ∉ S.Ram_aux from fun h ↦ hdisj u h hu, hT₀_mem u hu]) hf
    have hram_eq : (S.Ram_aux.map fun u ↦ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod
          ((T₀.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod f) =
        (S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod
          ((T₀.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod f) := by
      refine compositeOpAux_list_prod_eq_of_rightInv S.K'_F _ _ (fun u g hg ↦ hpF u _ g hg) S.Ram_aux (fun u hu g hg ↦ ?_)
        (compositeOpAux_list_prod_rightInv S.K'_F _ (fun u g hg ↦ hpF u _ g hg) T₀ hf)
      obtain ⟨_, _, _, _, hx_u, _, _, _, _, hU₂_u, hU₂_c, hloc_u⟩ := S.Ram_aux_props u hu
      have hlev_u := (mem_K'_F_iff_and_isLocalLevelAt S).2 u; rw [hloc_u] at hlev_u
      rw [quatHeckeOp_wild_pow one_pos hU₂_u hU₂_c hlev_u hx_u (hM_aux u hu) hg,
        show heckeLocalMatF S q₀ M M_aux T (g_T j) u = TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1] by
          simp [heckeLocalMatF, show u ≠ q₀ from fun h ↦ hq₀_ram (h ▸ hu), show u ≠ v from fun h ↦ hv_ram (h ▸ hu), hu],
        quatLocEmb_diagGL]
    obtain ⟨hU₂_u, hU₂_c, _, hloc_v⟩ := S.K'_F_loc_v
    have hlev_v := (mem_K'_F_iff_and_isLocalLevelAt S).2 v; rw [hloc_v] at hlev_v
    have hjoin : (S.Ram_aux.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod
          ((T₀.map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod f) =
        ((S.Ram_aux ++ T₀).map fun u ↦ quatHeckeOp (quatLocEmb Q.D u (Q.φ u) (heckeLocalMatF S q₀ M M_aux T (g_T j) u)) S.K'_F).prod f := by
      rw [List.map_append, List.prod_append, mul_apply_eq_comp]
    rw [hT_eq, hram_eq, hjoin,
      quatHeckeOp_wild_pow S.r'_pos hU₂_u hU₂_c hlev_v hx hM_ge
        (compositeOpAux_list_prod_rightInv S.K'_F _ (fun u g hg ↦ hpF u _ g hg) (S.Ram_aux ++ T₀) hf),
      show quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) (x ^ M) 1) S.K'_F =
        quatHeckeOp (quatLocEmb Q.D v (Q.φ v) (heckeLocalMatF S q₀ M M_aux T (g_T j) v)) S.K'_F by
        simp [heckeLocalMatF, hq₀_ne_v.symm, quatLocEmb_diagGL],
      show quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F = quatHeckeOp (quatLocEmb Q.D q₀ (Q.φ q₀)
        (heckeLocalMatF S q₀ M M_aux T (g_T j) q₀)) S.K'_F by simp [heckeLocalMatF, quatHeckeT, quatLocEmb_diagGL],
      ← haF_act j hf]; simp [l_F]
  · intro V _ _ f hf
    let hpL := fun w g₀ (g : D_L.QuatAdelic → V) hg ↦ compositeOpAux_quatHeckeOp_rightInv ((mem_K_L_iff_and_isLocalLevelAt S).2 w)
      ((isOpen_isCompact_K_loc S).2 w).1 ((isOpen_isCompact_K_loc S).2 w).2 g₀ g hg
    have hcomm : ∀ u₁ u₂ (g : D_L.QuatAdelic → V), (∀ k ∈ S.K_L, ∀ y, g (y * k) = g y) →
        quatHeckeT D_L (w_pick u₁) (φ_L (w_pick u₁)) S.K_L (quatHeckeT D_L (w_pick u₂) (φ_L (w_pick u₂)) S.K_L g) =
          quatHeckeT D_L (w_pick u₂) (φ_L (w_pick u₂)) S.K_L (quatHeckeT D_L (w_pick u₁) (φ_L (w_pick u₁)) S.K_L g) := by
      intro u₁ u₂ g hg
      rcases eq_or_ne (w_pick u₁) (w_pick u₂) with heq | hne
      · rw [heq]
      · exact compositeOpAux_quatHeckeOp_commute_ne φ_L S.K_L_loc (mem_K_L_iff_and_isLocalLevelAt S).2
          (fun w ↦ ((isOpen_isCompact_K_loc S).2 w).1) (fun w ↦ ((isOpen_isCompact_K_loc S).2 w).2) hne _ _ hg
    simp only [LinearMap.comp_apply]
    rw [compositeOpAux_list_prod_pow_dedup S.K_L (fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L)
      (fun u g hg ↦ hpL (w_pick u) _ g hg) hcomm e T hf, hTL hf, map_sum, map_sum, map_sum,
      map_sum (New.rightRegular ℂ D_L.QuatAdelic V).asAlgebraHom]
    simp_rw [map_smul]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) ?_
    have hT_eq : (T₀.map fun u ↦ quatHeckeOp (quatLocEmb D_L (w_pick u) (φ_L (w_pick u))
          (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T j ((w_pick u).below F)))) S.K_L).prod f =
        ((T₀.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
          (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod f := by
      rw [List.map_map]; refine compositeOpAux_list_prod_eq_of_rightInv S.K_L _ _ (fun u g hg ↦ hpL (w_pick u) _ g hg) T₀ (fun u hu g _ ↦ ?_) hf
      have hw_bel := (hT u (hT₀_mem u hu)).2.2.1
      have hne_wq0 : w_pick u ≠ w_q₀ := fun h ↦ hq₀_T₀ ((by rw [← hw_bel, h, hw_q₀] : u = q₀) ▸ hu)
      have hne_wv : w_pick u ≠ w_v := fun h ↦ hv_T₀ ((by rw [← hw_bel, h, hw_v] : u = v) ▸ hu)
      have hnot_ram : u ∉ S.Ram_aux := fun h ↦ hdisj u h hu
      have hu_T : u ∈ T := hT₀_mem u hu
      rw [show heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) (w_pick u) =
          Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T j ((w_pick u).below F)) by
        simp [heckeLocalMatL, hne_wq0, hne_wv, hw_bel, hnot_ram, hu_T]]
    have hram_eq : (S.Ram_aux.map fun u ↦ quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod
          (((T₀.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
            (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod f) =
        ((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
          (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod
          (((T₀.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
            (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod f) := by
      rw [List.map_map (l := S.Ram_aux)]
      refine compositeOpAux_list_prod_eq_of_rightInv S.K_L _ _ (fun u g hg ↦ hpL (S.w_aux u) _ g hg) S.Ram_aux (fun u hu g hg ↦ ?_)
        (compositeOpAux_list_prod_rightInv S.K_L _ (fun w g hg ↦ hpL w _ g hg) (T₀.map w_pick) hf)
      have hlev_w := (mem_K_L_iff_and_isLocalLevelAt S).2 (S.w_aux u)
      rw [(S.Ram_aux_props u hu).2.2.2.2.2.2.1] at hlev_w
      have hw_bel := (S.Ram_aux_props u hu).2.1
      rw [quatHeckeU_locK1_pow one_pos hlev_w (New.v_uniformizer (S.w_aux u)) (hM_aux u hu) hg,
        show heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) (S.w_aux u) =
          TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1] by
          simp [heckeLocalMatL, show S.w_aux u ≠ w_q₀ from fun h ↦ hq₀_ram ((by rw [← hw_bel, h, hw_q₀] : u = q₀) ▸ hu),
            show S.w_aux u ≠ w_v from fun h ↦ hv_ram ((by rw [← hw_bel, h, hw_v] : u = v) ▸ hu), hw_bel, hu],
        quatLocEmb_diagGL]
    have hright_ram := compositeOpAux_list_prod_rightInv S.K_L _
      (fun w g hg ↦ hpL w (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w) g hg)
      (S.Ram_aux.map S.w_aux ++ T₀.map w_pick) hf
    have hxv : Valued.v S.x_L.val = WithZero.exp (-1) := by rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
    have hjoin : ((S.Ram_aux.map S.w_aux).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
          (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod
          (((T₀.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
            (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod f) =
        ((S.Ram_aux.map S.w_aux ++ T₀.map w_pick).map fun w ↦ quatHeckeOp (quatLocEmb D_L w (φ_L w)
          (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w)) S.K_L).prod f := by
      rw [List.map_append, List.prod_append, mul_apply_eq_comp]
    rw [hT_eq, hram_eq, hjoin,
      quatHeckeU_locK1_pow S.r_w_pos S.level_at_wv hxv hM_ge hright_ram,
      show quatHeckeOp (D_L.diagAtPlace w_v (φ_L w_v) (S.x_L ^ M) 1) S.K_L =
        quatHeckeOp (quatLocEmb D_L w_v (φ_L w_v) (heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w_v)) S.K_L by
        simp [heckeLocalMatL, show w_v ≠ w_q₀ from fun h ↦ hq₀_ne_v (by rw [← hw_q₀, ← h, hw_v]), quatLocEmb_diagGL],
      compositeOpAux_quatHeckeT_w_q0_eq hp hdeg hσ_ord S hq₀_SL hq₀_split hw_q₀ (hpL w_v _ _ hright_ram),
      ← show heckeLocalMatL S w_q₀ M M_aux T w_pick (g_T j) w_q₀ =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (TauCeti.diagGL ![New.uniformizer (w_q₀.below F), 1]) by
        simp [heckeLocalMatL],
      ← haL_act j hf]; dsimp only [D_L, φ_L]; simp [l_L]

end CompositeOp
end Lib.HilbertGalois.BaseChange
