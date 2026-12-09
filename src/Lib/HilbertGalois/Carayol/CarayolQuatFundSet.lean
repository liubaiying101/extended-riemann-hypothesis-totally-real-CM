module

public import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
public import Lib.HilbertGalois.Carayol.CarayolQuatLattice
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolQuatTraceDual
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-! Weak-approximation helper and dual-lattice norm lower bound for `CarayolQuatDoubleCoset`. -/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

section QuatFundSet
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma exists_quat_approx {D : QuatAlg F} (𝒪 : D.QuatOrder) (g : D.QuatAdelic)
    {M₀ m₂ dF : ℕ} (hM₀ : 0 < M₀) (hm₂ : 0 < m₂)
    (hbasis : ∀ i : Fin 4, (M₀ : F) • quatBasis D i ∈ 𝒪.carrier)
    (hm₂_loc : ∀ w : New.FinPlace F, ((m₂ : New.LocField w) • (D.evalAt w g).val) ∈ D.localOrder 𝒪 w)
    (y : D.Carrier) (v : New.FinPlace F) (a_v : D.atFinPlace v) :
    ∃ x : D.Carrier,
      (∀ w : New.FinPlace F, w ≠ v → quatMap (algebraMap F (New.LocField w)) x * (D.evalAt w g).val ∈ D.localOrder 𝒪 w) ∧
      (quatMap (algebraMap F (New.LocField v)) x - a_v) * (D.evalAt v g).val ∈ D.localOrder 𝒪 v ∧
      Valued.v ((dF : New.LocField v) * ((quatMap (algebraMap F (New.LocField v)) x - a_v) *
        star (quatMap (algebraMap F (New.LocField v)) y)).re) ≤ 1 := by
  classical
  let _ : NeZero m₂ := ⟨hm₂.ne'⟩
  let S_bad : Finset (New.FinPlace F) := insert v (New.finite_natCast_mem (K := F) m₂).toFinset
  have h_mem_of_coords (w : New.FinPlace F) (z : D.atFinPlace w)
      (hz : ∀ j : Fin 4, Valued.v (coordQuat j z) ≤ Valued.v ((M₀ : New.LocField w))) : z ∈ D.localOrder 𝒪 w := by
    choose c hc using fun j ↦ (Valued.v.isEquiv_valuation_valuationSubring (coordQuat j z) (M₀ : New.LocField w)).1 (hz j)
    have hc' (j : Fin 4) : (c j : New.LocField w) * (M₀ : New.LocField w) = coordQuat j z := hc j
    rw [show z = ∑ j : Fin 4, (c j : New.LocField w) • quatMap (algebraMap F (New.LocField w)) ((M₀ : F) • quatBasis D j) by
      rw [Fin.sum_univ_four]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatBasis, quatMap, Algebra.smul_def, hc', mul_comm] <;> rfl]
    exact (D.localOrder 𝒪 w).sum_mem fun j _ ↦ by
      rw [show (c j : New.LocField w) • quatMap (algebraMap F (New.LocField w)) ((M₀ : F) • quatBasis D j) =
          (algebraMap (New.LocField w) (D.atFinPlace w) ∘ algebraMap (New.LocInt w) (New.LocField w)) (c j) *
            quatMap (algebraMap F (New.LocField w)) ((M₀ : F) • quatBasis D j) by rw [Algebra.smul_def]; rfl]
      exact (D.localOrder 𝒪 w).mul_mem (Subring.subset_closure (Or.inl ⟨c j, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨_, hbasis j, rfl⟩))
  let a_ad : D.AdelicRing := ⟨New.singleAdele v a_v.re, New.singleAdele v a_v.imI, New.singleAdele v a_v.imJ, New.singleAdele v a_v.imK⟩
  let W₀ (w : New.FinPlace F) : Set (D.atFinPlace w) := {z | ∀ j : Fin 4, Valued.v (coordQuat j z) < Valued.v ((M₀ : New.LocField w))}
  have hW₀_open (w : New.FinPlace F) : IsOpen (W₀ w) := by
    rw [show W₀ w = ⋂ j : Fin 4, (fun z : D.atFinPlace w ↦ coordQuat j z) ⁻¹'
        {r : New.LocField w | Valued.v r < Valued.v ((M₀ : New.LocField w))} by ext; simp [W₀]]
    refine isOpen_iInter_of_finite fun j ↦ (New.isOpen_v_lt w _).preimage ?_
    have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField w) D.a) 0
        (algebraMap F (New.LocField w) D.b) : D.atFinPlace w → Fin 4 → New.LocField w) :=
      continuous_induced_dom
    fin_cases j <;> dsimp [coordQuat]
    · exact (continuous_apply 0).comp hc
    · exact (continuous_apply 1).comp hc
    · exact (continuous_apply 2).comp hc
    · exact (continuous_apply 3).comp hc
  have hW₀_zero (w : New.FinPlace F) : (0 : D.atFinPlace w) ∈ W₀ w := fun j ↦ by
    fin_cases j <;> simpa [coordQuat] using pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hM₀.ne' : (M₀ : New.LocField w) ≠ 0))
  let ev (w : New.FinPlace F) : D.AdelicRing →+* D.atFinPlace w := quatMap (New.evalAt w)
  have hev_cont (w : New.FinPlace F) : Continuous (ev w) := continuous_induced_rng.mpr (continuous_pi fun j ↦ by
    have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
        (algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → Fin 4 → New.𝔸f F) := continuous_induced_dom
    change Continuous fun z : D.AdelicRing ↦ QuaternionAlgebra.equivTuple (algebraMap F (New.LocField w) D.a) 0
        (algebraMap F (New.LocField w) D.b) (ev w z) j
    rw [show (fun z : D.AdelicRing ↦ QuaternionAlgebra.equivTuple (algebraMap F (New.LocField w) D.a) 0
        (algebraMap F (New.LocField w) D.b) (ev w z) j) = fun z ↦ New.evalAt w (QuaternionAlgebra.equivTuple
          (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b) z j) by ext z; fin_cases j <;> rfl]
    exact (New.continuous_evalAt w).comp ((continuous_apply j).comp hc))
  have hsub_cont : Continuous (fun z : D.AdelicRing ↦ z - a_ad) := continuous_induced_rng.mpr (continuous_pi fun j ↦ by
    have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
        (algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → Fin 4 → New.𝔸f F) := continuous_induced_dom
    have hq₀ : Continuous (fun z : D.AdelicRing ↦ coordQuat j z) := by
      fin_cases j <;> dsimp [coordQuat]
      · exact (continuous_apply 0).comp hc
      · exact (continuous_apply 1).comp hc
      · exact (continuous_apply 2).comp hc
      · exact (continuous_apply 3).comp hc
    change Continuous fun z : D.AdelicRing ↦ QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
        (algebraMap F (New.𝔸f F) D.b) (z - a_ad) j
    rw [show (fun z : D.AdelicRing ↦ QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
        (algebraMap F (New.𝔸f F) D.b) (z - a_ad) j) = fun z ↦ coordQuat j z - coordQuat j a_ad by
      ext z; fin_cases j <;> rfl]
    exact hq₀.sub continuous_const)
  let U_fin : Set D.AdelicRing := ⋂ j : Fin 4, (fun z : D.AdelicRing ↦ coordQuat j (z - a_ad)) ⁻¹'
    ((fun t : New.𝔸f F ↦ (M₀ : New.𝔸f F) • t) '' (New.Ô F : Set (New.𝔸f F)))
  have hU_fin_open : IsOpen U_fin := isOpen_iInter_of_finite fun j ↦ by
    have hc : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0
        (algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → Fin 4 → New.𝔸f F) := continuous_induced_dom
    have hq₀ : Continuous (fun z : D.AdelicRing ↦ coordQuat j z) := by
      fin_cases j <;> dsimp [coordQuat]
      · exact (continuous_apply 0).comp hc
      · exact (continuous_apply 1).comp hc
      · exact (continuous_apply 2).comp hc
      · exact (continuous_apply 3).comp hc
    have hsub : (fun z : D.AdelicRing ↦ coordQuat j (z - a_ad)) = fun z ↦ coordQuat j z - coordQuat j a_ad := by
      ext z; fin_cases j <;> rfl
    have hq : Continuous (fun z : D.AdelicRing ↦ coordQuat j (z - a_ad)) := by
      rw [hsub]; exact hq₀.sub continuous_const
    exact ((New.isUnit_natCast_finAdele hM₀.ne').isOpenMap_smul _ New.isOpen_Ô).preimage hq
  let U_S : Set D.AdelicRing := ⋂ w ∈ S_bad, (fun z : D.AdelicRing ↦ ev w (z - a_ad) * (D.evalAt w g).val) ⁻¹' W₀ w
  have hU_S_open : IsOpen U_S := isOpen_biInter_finset fun w _ ↦ (hW₀_open w).preimage <|
    continuous_quat_mul.comp (((hev_cont w).comp hsub_cont).prodMk continuous_const)
  let U_v : Set D.AdelicRing := (fun z : D.AdelicRing ↦ (dF : New.LocField v) *
    (ev v (z - a_ad) * star (quatMap (algebraMap F (New.LocField v)) y)).re) ⁻¹' {r : New.LocField v | Valued.v r < 1}
  have hU_v_open : IsOpen U_v := (New.isOpen_v_lt v 1).preimage <| continuous_const.mul <|
    (continuous_apply 0).comp <| continuous_induced_dom.comp <|
      continuous_quat_mul.comp (((hev_cont v).comp hsub_cont).prodMk continuous_const)
  have h_dense : DenseRange (quatMap (algebraMap F (New.𝔸f F)) : D.Carrier → D.AdelicRing) := by
    let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
    refine denseRange_iff_closure_range.mpr (Set.eq_univ_iff_forall.mpr fun a ↦
      mem_closure_iff.mpr fun U hU haU ↦ ?_)
    obtain ⟨V, hV_open, hVa⟩ := isOpen_induced_iff.mp hU
    rw [← hVa] at haU
    have hV_mem : V ∈ nhds (eqv a) := hV_open.mem_nhds haU
    rw [nhds_pi, Filter.mem_pi'] at hV_mem
    obtain ⟨I, t, ht_nhds, ht_sub⟩ := hV_mem
    have hex (j : Fin 4) : ∃ xj : F, algebraMap F (New.𝔸f F) xj ∈ t j := by
      obtain ⟨W, hW_sub, hW_open, haW⟩ := mem_nhds_iff.mp (ht_nhds j)
      obtain ⟨xj, hxW⟩ := New.denseRange_algebraMap_finAdele.exists_mem_open hW_open ⟨eqv a j, haW⟩
      exact ⟨xj, hW_sub hxW⟩
    choose x hx using hex
    refine ⟨quatMap (algebraMap F (New.𝔸f F)) ⟨x 0, x 1, x 2, x 3⟩, ?_, ⟨_, rfl⟩⟩
    rw [← hVa]
    exact ht_sub fun j _ ↦ by fin_cases j <;> exact hx _
  obtain ⟨x, ⟨hx_fin, hx_S⟩, hx_v⟩ := h_dense.exists_mem_open ((hU_fin_open.inter hU_S_open).inter hU_v_open)
    ⟨a_ad, ⟨⟨Set.mem_iInter.mpr fun j ↦ ⟨0, zero_mem _, by fin_cases j <;> simp [coordQuat]⟩,
      Set.mem_iInter₂.mpr fun w _ ↦ by simpa [U_S] using hW₀_zero w⟩, by simp [U_v]⟩⟩
  have hev_v : ev v (quatMap (algebraMap F (New.𝔸f F)) x - a_ad) = quatMap (algebraMap F (New.LocField v)) x - a_v := by
    have ha_v : ev v a_ad = a_v := QuaternionAlgebra.ext (New.singleAdele_same _ _) (New.singleAdele_same _ _)
      (New.singleAdele_same _ _) (New.singleAdele_same _ _)
    rw [map_sub, ha_v]; rfl
  refine ⟨x, fun w hwv ↦ ?_, h_mem_of_coords v _ fun j ↦ le_of_lt (by
    simpa [U_S, hev_v] using (Set.mem_iInter₂.mp hx_S v (Finset.mem_insert_self v _)) j),
    le_of_lt (by rw [Set.mem_preimage, Set.mem_ofPred_eq, hev_v] at hx_v; exact hx_v)⟩
  have hev_w : ev w (quatMap (algebraMap F (New.𝔸f F)) x - a_ad) = quatMap (algebraMap F (New.LocField w)) x := by
    have ha_w : ev w a_ad = 0 := QuaternionAlgebra.ext (New.singleAdele_of_ne hwv _) (New.singleAdele_of_ne hwv _)
      (New.singleAdele_of_ne hwv _) (New.singleAdele_of_ne hwv _)
    rw [map_sub, ha_w, sub_zero]; rfl
  by_cases hw : w ∈ S_bad
  · exact h_mem_of_coords w _ fun j ↦ le_of_lt (by simpa [U_S, hev_w] using (Set.mem_iInter₂.mp hx_S w hw) j)
  · have hm₂_inv : ((m₂ : New.LocField w)⁻¹) ∈ New.LocInt w := by
      have hnot : (m₂ : 𝓞 F) ∉ w.asIdeal := fun hmem ↦
        hw (Finset.mem_insert_of_mem ((New.finite_natCast_mem (K := F) m₂).mem_toFinset.mpr hmem))
      rw [New.mem_LocInt, map_inv₀, show Valued.v (m₂ : New.LocField w) = 1 from by simpa using New.v_algebraMap_eq_one hnot, inv_one]
    have hg_mem : (D.evalAt w g).val ∈ D.localOrder 𝒪 w := by
      have hmul := (D.localOrder 𝒪 w).mul_mem (Subring.subset_closure (Or.inl ⟨⟨_, hm₂_inv⟩, rfl⟩)) (hm₂_loc w)
      rwa [show (algebraMap (New.LocField w) (D.atFinPlace w) ∘ algebraMap (New.LocInt w) (New.LocField w)) ⟨_, hm₂_inv⟩ *
          ((m₂ : New.LocField w) • (D.evalAt w g).val) = (D.evalAt w g).val by
        change algebraMap (New.LocField w) (D.atFinPlace w) (m₂ : New.LocField w)⁻¹ * _ = _
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm₂.ne'), one_smul]] at hmul
    have hx_mem : quatMap (algebraMap F (New.LocField w)) x ∈ D.localOrder 𝒪 w := h_mem_of_coords w _ fun j ↦ by
      obtain ⟨t, ht, hxt⟩ := Set.mem_iInter.mp hx_fin j
      have h1 := congrArg (fun f : New.𝔸f F ↦ f w) hxt
      have h_eq : coordQuat j (quatMap (algebraMap F (New.LocField w)) x) = (M₀ : New.LocField w) * t w := by
        have h2 : coordQuat j (quatMap (algebraMap F (New.𝔸f F)) x - a_ad) w =
            coordQuat j (quatMap (algebraMap F (New.LocField w)) x) := by
          fin_cases j <;> simp [coordQuat, a_ad, New.singleAdele_of_ne hwv] <;> rfl
        rw [← h2, ← h1]; simp
      rw [h_eq, map_mul]; exact mul_le_of_le_one_right' (New.mem_Ô.mp ht w)
    exact (D.localOrder 𝒪 w).mul_mem hx_mem hg_mem

lemma quatAdelic_dual_norm_lower_bound {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (g : D.QuatAdelic) {M₀ dF M_ab m₂ : ℕ} (hM₀ : 0 < M₀) (hdF : 0 < dF) (hM_ab : 0 < M_ab)
    (hm₂ : 0 < m₂) (hbasis : ∀ i : Fin 4, (M₀ : F) • quatBasis D i ∈ 𝒪.carrier)
    (hdF_int : ∀ r : F, (∀ c : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F ((c : F) * r) = (k : ℚ)) →
      IsIntegral ℤ ((dF : F) * r))
    (hM_ab_int : ∀ i : Fin 3, IsIntegral ℤ ((M_ab : F) * ![D.a⁻¹, D.b⁻¹, (D.a * D.b)⁻¹] i))
    (hm₂_loc : ∀ w : New.FinPlace F, ((m₂ : New.LocField w) • (D.evalAt w g).val) ∈ D.localOrder 𝒪 w)
    {L_g L₀ : AddSubgroup D.Carrier}
    (hL_g : ∀ x, x ∈ L_g ↔ ∀ v : New.FinPlace F,
      quatMap (algebraMap F (New.LocField v)) x * (D.evalAt v g).val ∈ D.localOrder 𝒪 v)
    (hL₀_le : L₀ ≤ L_g) (hL₀_lat : IsQuatLattice L₀) :
    let M_tot : ℕ := M_ab * (dF * M₀) ^ 2
    let d_F : ℕ := Fintype.card (InfinitePlace F)
    let nrdUnit : D.QuatAdelic →* (New.𝔸f F)ˣ := Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom
    let ρ_g : ℝ := (M_tot : ℝ) ^ (-(1 / 2 : ℝ)) * (New.finIdeleAbs (nrdUnit g)) ^ (-(1 / (2 * d_F : ℝ)))
    ∀ z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (quatRealSpace F)) (quatRealLattice D L_g),
      z ≠ 0 → ρ_g ≤ ‖z‖ := by
  classical
  intro M_tot d_F nrdUnit ρ_g z hz hz0
  have hM_tot : 0 < M_tot := by positivity
  have hd_F_pos : 0 < d_F := Fintype.card_pos
  have hρ_pos : 0 < ρ_g := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM_tot) _)
    (Real.rpow_pos_of_pos New.ideleAbs_pos _)
  have hz₀ : z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (quatRealSpace F)) (quatRealLattice D L₀) :=
    fun w hw ↦ hz w ((mem_quatRealLattice_iff D L_g w).mpr <|
      let ⟨x, hx, hxw⟩ := (mem_quatRealLattice_iff D L₀ w).mp hw; ⟨x, hL₀_le hx, hxw⟩)
  obtain ⟨L', -, hL'⟩ := exists_quatTraceDual hL₀_lat
  obtain ⟨y, -, hy_eq⟩ := (mem_quatRealLattice_iff D L' _).mp (hL' z hz₀)
  have hy0 : y ≠ 0 := fun h ↦ hz0 (norm_eq_zero.mp <| by
    rw [← norm_quatRealSign D z, ← hy_eq, h, quatRealCoords_zero, norm_zero])
  have hy_nrd : D.nrd y ≠ 0 := nrd_ne_zero_of_indefinite hF2 hindef hy0
  have hv_nrd (v : New.FinPlace F) :
      Valued.v ((M_tot : New.LocField v) * algebraMap F (New.LocField v) (D.nrd y) * (nrdUnit g)⁻¹.val v) ≤ 1 := by
    let y_v := quatMap (algebraMap F (New.LocField v)) y
    let q_v := (D.evalAt v g⁻¹).val * star y_v
    have h_coord (i : Fin 4) : Valued.v ((dF * M₀ : New.LocField v) *
        (quatMap (algebraMap F (New.LocField v)) (quatBasis D i) * q_v).re) ≤ 1 := by
      let a_v := quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • quatBasis D i) * (D.evalAt v g⁻¹).val
      obtain ⟨x, hx_ne, hx_v1, hx_v2⟩ := exists_quat_approx 𝒪 g (dF := dF) hM₀ hm₂ hbasis hm₂_loc y v a_v
      have hxL : x ∈ L_g := (hL_g x).mpr fun w ↦ by
        by_cases hw : w = v
        · subst hw
          have ha_mem : a_v * (D.evalAt w g).val ∈ D.localOrder 𝒪 w := by
            dsimp only [a_v]
            rw [mul_assoc, ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one, mul_one]
            exact Subring.subset_closure (Or.inr ⟨_, hbasis i, rfl⟩)
          simpa [sub_mul] using (D.localOrder 𝒪 w).add_mem hx_v1 ha_mem
        · exact hx_ne w hw
      have htr : ∀ c : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F ((c : F) * quatPolar D x y) = (k : ℚ) := fun c ↦ by
        have hcx : (c : F) • x ∈ L_g := (hL_g _).mpr fun w ↦ by
          rw [Algebra.smul_def, map_mul, mul_assoc]
          exact (D.localOrder 𝒪 w).mul_mem (Subring.subset_closure (Or.inr ⟨_, 𝒪.int_mem c, rfl⟩)) ((hL_g x).mp hxL w)
        obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hz _ ((mem_quatRealLattice_iff D L_g _).mpr ⟨_, hcx, rfl⟩))
        refine ⟨k, Rat.cast_injective (α := ℝ) ?_⟩
        rw [← show quatPolar D ((c : F) • x) y = (c : F) * quatPolar D x y by simp [quatPolar, Algebra.smul_def]; ring,
          trace_eq_sum_realEmb, ← inner_coords_sign_coords, hy_eq, quatRealSign_involutive, real_inner_comm]
        simpa using hk.symm
      have hv1 : Valued.v ((dF : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) x * star y_v).re) ≤ 1 := by
        have h_eq1 : algebraMap F (New.LocField v) ((dF : F) * quatPolar D x y) =
            (dF : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) x * star y_v).re := by
          have hpol : quatPolar D x y = (x * star y).re := by simp [quatPolar]; ring
          rw [map_mul, map_natCast, hpol]; congr 1
          rw [show y_v = quatMap (algebraMap F (New.LocField v)) y from rfl,
            show star (quatMap (algebraMap F (New.LocField v)) y) = quatMap (algebraMap F (New.LocField v)) (star y) by
              ext <;> simp [quatMap],
            ← map_mul]; rfl
        exact h_eq1 ▸ New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hdF_int _ htr)) v
      have hsub : (dF : New.LocField v) * (a_v * star y_v).re =
          (dF : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) x * star y_v).re -
          (dF : New.LocField v) * ((quatMap (algebraMap F (New.LocField v)) x - a_v) * star y_v).re := by
        simp only [sub_mul, QuaternionAlgebra.re_sub]; ring
      have hm0 : (dF : New.LocField v) * (a_v * star y_v).re =
          (dF * M₀ : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) (quatBasis D i) * q_v).re := by
        have ha_eq : a_v * star y_v = (M₀ : New.LocField v) • (quatMap (algebraMap F (New.LocField v)) (quatBasis D i) * q_v) := by
          dsimp only [a_v, q_v]
          rw [mul_assoc, show quatMap (algebraMap F (New.LocField v)) ((M₀ : F) • quatBasis D i) =
              (M₀ : New.LocField v) • quatMap (algebraMap F (New.LocField v)) (quatBasis D i) by
            rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_mul, map_natCast, map_natCast],
            smul_mul_assoc]
        rw [ha_eq]; simp only [QuaternionAlgebra.re_smul, smul_eq_mul, mul_assoc]
      rw [← hm0, hsub]; exact le_trans (Valued.v.map_sub _ _) (max_le hv1 hx_v2)
    let c0 := (dF * M₀ : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) (quatBasis D 0) * q_v).re
    let c1 := (dF * M₀ : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) (quatBasis D 1) * q_v).re
    let c2 := (dF * M₀ : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) (quatBasis D 2) * q_v).re
    let c3 := (dF * M₀ : New.LocField v) * (quatMap (algebraMap F (New.LocField v)) (quatBasis D 3) * q_v).re
    have h_id : (M_tot : New.LocField v) * quatNrd q_v =
        (M_ab : New.LocField v) * c0 ^ 2 - algebraMap F (New.LocField v) ((M_ab : F) * D.a⁻¹) * c1 ^ 2 -
        algebraMap F (New.LocField v) ((M_ab : F) * D.b⁻¹) * c2 ^ 2 +
        algebraMap F (New.LocField v) ((M_ab : F) * (D.a * D.b)⁻¹) * c3 ^ 2 := by
      have ha : algebraMap F (New.LocField v) D.a ≠ 0 := (map_ne_zero _).mpr D.ha
      have hb : algebraMap F (New.LocField v) D.b ≠ 0 := (map_ne_zero _).mpr D.hb
      simp only [M_tot, c0, c1, c2, c3, quatBasis, quatMap, quatNrd, Nat.cast_mul, Nat.cast_pow, map_mul, map_inv₀, map_natCast]
      field_simp [ha, hb]; simp; ring
    have h_v_int (i : Fin 3) : Valued.v (algebraMap F (New.LocField v)
        ((M_ab : F) * ![D.a⁻¹, D.b⁻¹, (D.a * D.b)⁻¹] i)) ≤ 1 :=
      New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hM_ab_int i)) v
    have hq_nrd : quatNrd q_v = algebraMap F (New.LocField v) (D.nrd y) * (nrdUnit g)⁻¹.val v := by
      rw [show quatNrd q_v = quatNrd (D.evalAt v g⁻¹).val * quatNrd (star y_v) from map_mul quatNrd _ _, mul_comm]
      congr 1
      rw [show quatNrd (star y_v) = quatNrd y_v by simp [quatNrd]]
      rcases y with ⟨_, _, _, _⟩; simp [y_v, quatMap, QuatAlg.nrd, quatNrd]
    rw [mul_assoc (M_tot : New.LocField v), ← hq_nrd, h_id]
    have hM_ab_le : Valued.v (M_ab : New.LocField v) ≤ 1 := by
      simpa using New.mem_Ô.mp (New.coe_mem_Ô (M_ab : 𝓞 F)) v
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
    · refine (Valued.v.map_sub _ _).trans (max_le ?_ ?_)
      · refine (Valued.v.map_sub _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_pow]; exact mul_le_one' hM_ab_le (pow_le_one' (h_coord 0) 2)
        · rw [map_mul, map_pow]; exact mul_le_one' (h_v_int 0) (pow_le_one' (h_coord 1) 2)
      · rw [map_mul, map_pow]; exact mul_le_one' (h_v_int 1) (pow_le_one' (h_coord 2) 2)
    · rw [map_mul, map_pow]; exact mul_le_one' (h_v_int 2) (pow_le_one' (h_coord 3) 2)
  let u_y : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele (E := F) hM_tot.ne').unit *
    New.principalIdele (Units.mk0 (D.nrd y) hy_nrd) * (nrdUnit g)⁻¹
  have hu_y_mem : u_y.val ∈ New.Ô F := New.mem_Ô.mpr fun v ↦ by
    have hu_v : u_y.val v = (M_tot : New.LocField v) * algebraMap F (New.LocField v) (D.nrd y) * (nrdUnit g)⁻¹.val v := by
      calc u_y.val v
          = ((New.isUnit_natCast_finAdele (E := F) hM_tot.ne').unit : New.𝔸f F) v *
              (New.principalIdele (Units.mk0 (D.nrd y) hy_nrd) : New.𝔸f F) v * (nrdUnit g)⁻¹.val v := rfl
        _ = _ := by
            rw [show ((New.isUnit_natCast_finAdele (E := F) hM_tot.ne').unit : New.𝔸f F) v = (M_tot : New.LocField v) by
              simp]; rfl
    rw [hu_v]; exact hv_nrd v
  have h_abs_le := finIdeleAbs_le_one_of_mem_Ô hu_y_mem
  dsimp only [u_y] at h_abs_le
  simp only [map_mul, map_inv, finIdeleAbs_natCast_eq M_tot hM_tot, New.finIdeleAbs_principalIdele, Units.val_mk0] at h_abs_le
  push_cast at h_abs_le
  rw [← prod_abs_realEmb_eq_abs_norm] at h_abs_le
  have h_prod_pos : 0 < ∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)| :=
    Finset.prod_pos fun τ _ ↦ abs_pos.mpr ((map_ne_zero _).mpr hy_nrd)
  have h_lower : (M_tot : ℝ) ^ (-(d_F : ℤ)) * (New.finIdeleAbs (nrdUnit g))⁻¹ ≤
      ∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)| := by
    calc (M_tot : ℝ) ^ (-(d_F : ℤ)) * (New.finIdeleAbs (nrdUnit g))⁻¹
        = ((M_tot : ℝ) ^ (-(d_F : ℤ)) * (∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)|)⁻¹ *
            (New.finIdeleAbs (nrdUnit g))⁻¹) * (∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)|) := by
          field_simp [h_prod_pos.ne']
      _ ≤ 1 * (∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)|) := mul_le_mul_of_nonneg_right h_abs_le h_prod_pos.le
      _ = ∏ τ : InfinitePlace F, |realEmb τ (D.nrd y)| := one_mul _
  let s : InfinitePlace F → ℝ := fun τ ↦ ∑ i : Fin 4, (quatRealCoords D y) (τ, i) ^ 2
  have hs_prod : (M_tot : ℝ) ^ (-(d_F : ℤ)) * (New.finIdeleAbs (nrdUnit g))⁻¹ ≤ ∏ τ, s τ := by
    refine h_lower.trans ?_
    gcongr with τ
    dsimp only [s]; rw [← quatRealForm_coords D τ y]
    exact abs_quatRealForm_le D τ (quatRealCoords D y)
  have hfin_nn : 0 ≤ New.finIdeleAbs (nrdUnit g) := (New.ideleAbs_pos (x := New.finIdeleIncl (nrdUnit g))).le
  have hex_τ : ∃ τ : InfinitePlace F, ρ_g ^ 2 ≤ s τ := by
    by_contra! hlt
    have hprod_lt : ∏ τ : InfinitePlace F, s τ < (ρ_g ^ 2) ^ d_F := by
      obtain ⟨τ₀', -⟩ := Finset.univ_nonempty (α := InfinitePlace F)
      rw [show (ρ_g ^ 2) ^ d_F = ∏ _τ : InfinitePlace F, ρ_g ^ 2 by simp [d_F],
        ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ τ₀'),
        ← Finset.mul_prod_erase Finset.univ (fun _ ↦ ρ_g ^ 2) (Finset.mem_univ τ₀')]
      have hle_p : ∏ τ ∈ Finset.univ.erase τ₀', s τ ≤ ∏ _τ ∈ Finset.univ.erase τ₀', ρ_g ^ 2 := by
        gcongr with τ
        exact (hlt τ).le
      have hnn_p : 0 ≤ ∏ τ ∈ Finset.univ.erase τ₀', s τ :=
        Finset.prod_nonneg fun τ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hnn_p with h0 | hpos
      · rw [← h0, mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right (hlt τ₀') hpos).trans_le
          (mul_le_mul_of_nonneg_left hle_p (sq_nonneg ρ_g))
    have hpow_eq : (ρ_g ^ 2) ^ d_F = (M_tot : ℝ) ^ (-(d_F : ℤ)) * (New.finIdeleAbs (nrdUnit g))⁻¹ := by
      rw [← Real.rpow_natCast (ρ_g ^ 2) d_F, ← Real.rpow_natCast ρ_g 2]
      dsimp only [ρ_g]
      rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M_tot) _) (Real.rpow_nonneg hfin_nn _),
        ← Real.rpow_mul (Nat.cast_nonneg M_tot), ← Real.rpow_mul hfin_nn,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M_tot) _) (Real.rpow_nonneg hfin_nn _),
        ← Real.rpow_mul (Nat.cast_nonneg M_tot), ← Real.rpow_mul hfin_nn]
      have hd0 : (d_F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_F_pos.ne'
      rw [show (-(1 / 2 : ℝ) * (2 : ℕ)) * (d_F : ℕ) = -(d_F : ℝ) by push_cast; ring,
        show (-(1 / (2 * (d_F : ℝ))) * (2 : ℕ)) * (d_F : ℕ) = (-1 : ℝ) by push_cast; field_simp [hd0],
        Real.rpow_neg (Nat.cast_nonneg M_tot), Real.rpow_natCast, zpow_neg, zpow_natCast, Real.rpow_neg_one]
    linarith
  obtain ⟨τ₁, hτ₁⟩ := hex_τ
  have hsq : ρ_g ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← norm_quatRealSign D z, ← hy_eq, norm_sq_quatRealSpace]
    exact hτ₁.trans (Finset.single_le_sum (f := fun τ ↦ ∑ i : Fin 4, (quatRealCoords D y) (τ, i) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ τ₁))
  exact le_of_sq_le_sq hsq (norm_nonneg z)

end QuatFundSet
end Lib.HilbertGalois.Carayol
