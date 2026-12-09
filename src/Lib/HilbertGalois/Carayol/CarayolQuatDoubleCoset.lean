module

public import Lib.HilbertGalois.Carayol.CarayolComplexCurve
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolQuatFundSet
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Finiteness of `Eˣ \ (𝔸_E^f)ˣ / K_E` and `QuatCurveComponents D τ₀ K` (`Dˣ⁺ \ Dˣ(𝔸_F^f) / K`)

Uses `NumberField.RingOfIntegers.instFiniteClassGroup` and `New.isCompact_Ô` for the idele class
quotient, and `exists_quatMoved_firstMin` + `CarayolQuatFundSet` for finiteness of
`QuatCurveComponents D τ₀ K` (for any indefinite division quaternion algebra `D / F` with
`2 ≤ [F : ℚ]` and open `K ≤ D.adelicOrderUnits 𝒪`).
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

/-- For any number field `E` and any open subgroup `K_E ≤ (New.𝔸f E)ˣ`, the double-coset space
`Eˣ \ (New.𝔸f E)ˣ / K_E` is represented by a finite set of finite ideles. -/
theorem finite_idele_doubleCoset (E : Type) [Field E] [NumberField E]
    (K_E : Subgroup (New.𝔸f E)ˣ) (hK_open : IsOpen (K_E : Set (New.𝔸f E)ˣ)) :
    ∃ S : Finset (New.𝔸f E)ˣ, ∀ x : (New.𝔸f E)ˣ,
      ∃ (γ : Eˣ) (s : (New.𝔸f E)ˣ) (_ : s ∈ S) (k : (New.𝔸f E)ˣ) (_ : k ∈ K_E),
        x = Units.map (algebraMap E (New.𝔸f E)).toMonoidHom γ * s * k := by
  classical
  let c := New.finIdeleClassGroup (K := E)
  let R : Set (ClassGroup (𝓞 E)) := Set.range c
  have hR_fin : R.Finite := Set.toFinite R
  let r : ClassGroup (𝓞 E) → (New.𝔸f E)ˣ := fun y ↦ if hy : y ∈ R then hy.choose else 1
  obtain ⟨T, _, hT_fin, hT_cov⟩ := New.isCompact_idelesUnitOff_empty.elim_finite_subcover_image
    (fun u _ ↦ hK_open.preimage (continuous_const.mul continuous_id)) fun u hu ↦
    Set.mem_biUnion hu (by change u⁻¹ * u ∈ K_E; rw [inv_mul_cancel]; exact K_E.one_mem)
  let R₀ : Finset (New.𝔸f E)ˣ := hR_fin.toFinset.image r
  let S₀ : Finset (New.𝔸f E)ˣ := (hT_fin.toFinset ×ˢ R₀).image (fun p ↦ p.1 * p.2)
  refine ⟨S₀, fun x ↦ ?_⟩
  have hcx : c x ∈ R := Set.mem_range_self x
  have hrx_c : c (r (c x)) = c x := by dsimp [r]; rw [dite_eq_left hcx]; exact hcx.choose_spec
  have hker : x * (r (c x))⁻¹ ∈ c.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hrx_c, mul_inv_cancel]
  rw [New.ker_finIdeleClassGroup, Subgroup.mem_sup] at hker
  obtain ⟨_, ⟨γ, rfl⟩, u, hu, hxu⟩ := hker
  obtain ⟨t, ht, htu⟩ := Set.mem_iUnion₂.mp (hT_cov hu)
  refine ⟨γ, t * r (c x), Finset.mem_image.mpr ⟨(t, r (c x)), Finset.mem_product.mpr ⟨hT_fin.mem_toFinset.mpr ht,
    Finset.mem_image_of_mem r (hR_fin.mem_toFinset.mpr hcx)⟩, rfl⟩, t⁻¹ * u, htu, ?_⟩
  have h1 : u * r (c x) = t * r (c x) * (t⁻¹ * u) := by
    rw [mul_comm t, mul_assoc (r (c x)), mul_inv_cancel_left, mul_comm]
  calc x = (x * (r (c x))⁻¹) * r (c x) := (inv_mul_cancel_right _ _).symm
    _ = New.principalIdele γ * (u * r (c x)) := by rw [← hxu, mul_assoc]
    _ = New.principalIdele γ * (t * r (c x)) * (t⁻¹ * u) := by rw [h1]; simp only [mul_assoc]

section QuatDoubleCoset
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every element `g : D.QuatAdelic` can be moved on the left by some `γ ∈ D.Carrierˣ` into a fixed
compact subset of `D.QuatAdelic` (via `W3c4a` Minkowski short vectors `exists_quatMoved_firstMin`
in the adelic lattice `{x ∈ D | x_f · g ∈ 𝒪_f}`). -/
theorem exists_isCompact_quatAdelic_fundSet {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) :
    ∃ C : Set D.QuatAdelic, IsCompact C ∧
      ∀ g : D.QuatAdelic, ∃ γ : D.Carrierˣ, D.diagEmb γ * g ∈ C := by
  classical
  obtain ⟨M₀, hM₀, hbasis⟩ : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ i : Fin 4, (M₀ : F) • quatBasis D i ∈ 𝒪.carrier := by
    choose n hn_pos hn_mem using fun i : Fin 4 ↦ (isQuatLattice_order 𝒪).2 (quatBasis D i)
    refine ⟨∏ i : Fin 4, n i, Finset.prod_pos fun i _ ↦ hn_pos i, fun i ↦ ?_⟩
    let m : ℕ := ∏ j ∈ Finset.univ.erase i, n j
    rw [show ((∏ j : Fin 4, n j : ℕ) : F) • quatBasis D i =
        algebraMap F D.Carrier ((m : 𝓞 F) : F) * (n i • quatBasis D i) by
      rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i), mul_comm,
        ← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul F (n i), smul_smul]; simp [m]]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hn_mem i)
  obtain ⟨⟨M₁, hM₁, hÔ⟩, ⟨M₂, hM₂, hnrd_mem⟩⟩ := exists_localOrder_bounds 𝒪
  obtain ⟨dF, hdF, hdF_int⟩ := exists_pos_nat_mul_of_trace_int (F := F)
  obtain ⟨M_ab, hM_ab, hM_ab_int⟩ := exists_pos_nat_mul_mem_int ![D.a⁻¹, D.b⁻¹, (D.a * D.b)⁻¹]
  let M_tot : ℕ := M_ab * (dF * M₀) ^ 2
  have hM_tot : 0 < M_tot := by positivity
  let d_F : ℕ := Fintype.card (InfinitePlace F)
  have hd_F_pos : 0 < d_F := Fintype.card_pos
  let B₀ : ℝ := (8 * (d_F : ℝ) * Real.sqrt M_tot) ^ (2 * d_F)
  have hB₀ : 0 < B₀ := by positivity
  let c₀ : ℝ := (M₂ : ℝ) ^ (-(d_F : ℤ)) * B₀⁻¹
  have hc₀ : 0 < c₀ := by positivity
  let B_q : ℕ := Nat.floor c₀⁻¹
  let K_exp : ℕ := Nat.clog 2 (B_q + 1)
  let N_q : ℕ := ∏ k ∈ Finset.Icc 1 B_q, k
  have hN_q : 0 < N_q := Finset.prod_pos fun k hk ↦ (Finset.mem_Icc.mp hk).1
  let N_nrd : ℕ := M₂ * N_q ^ K_exp
  have hN_nrd : 0 < N_nrd := Nat.mul_pos hM₂ (pow_pos hN_q _)
  refine ⟨_, isCompact_quatAdelic_box D hM₁ (Nat.mul_pos hN_nrd hM₁), fun g ↦ ?_⟩
  let nrdUnit : D.QuatAdelic →* (New.𝔸f F)ˣ := Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom
  let L_g : AddSubgroup D.Carrier :=
    { carrier := {x | ∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) x * (D.evalAt v g).val ∈ D.localOrder 𝒪 v}
      zero_mem' := fun v ↦ by simp
      add_mem' := fun hx hy v ↦ by simp only [map_add, add_mul]; exact (D.localOrder 𝒪 v).add_mem (hx v) (hy v)
      neg_mem' := fun hx v ↦ by simp only [map_neg, neg_mul]; exact (D.localOrder 𝒪 v).neg_mem (hx v) }
  obtain ⟨m₂, hm₂, hm₂_loc⟩ : ∃ m₂ : ℕ, 0 < m₂ ∧ ∀ w : New.FinPlace F,
      ((m₂ : New.LocField w) • (D.evalAt w g).val) ∈ D.localOrder 𝒪 w := by
    obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô ![g.val.re, g.val.imI, g.val.imJ, g.val.imK]
    refine ⟨M₀ * N, Nat.mul_pos hM₀ (Nat.pos_of_ne_zero hN), fun w ↦ ?_⟩
    let c : Fin 4 → New.LocInt w := fun i ↦
      ⟨(N : New.LocField w) * (![g.val.re, g.val.imI, g.val.imJ, g.val.imK] i) w, by
        simpa [New.mem_LocInt] using New.mem_Ô.mp (hN_mem i) w⟩
    rw [show ((M₀ * N : ℕ) : New.LocField w) • (D.evalAt w g).val =
        ∑ i : Fin 4, (algebraMap (New.LocField w) (D.atFinPlace w) ∘ algebraMap (New.LocInt w) (New.LocField w)) (c i) *
          quatMap (algebraMap F (New.LocField w)) ((M₀ : F) • quatBasis D i) by
      have h_ev : (D.evalAt w g).val = ⟨g.val.re w, g.val.imI w, g.val.imJ w, g.val.imK w⟩ := rfl
      rw [h_ev, Fin.sum_univ_four]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (simp [c, quatBasis, quatMap]; ring)]
    exact (D.localOrder 𝒪 w).sum_mem fun i _ ↦
      (D.localOrder 𝒪 w).mul_mem (Subring.subset_closure (Or.inl ⟨c i, rfl⟩)) (Subring.subset_closure (Or.inr ⟨_, hbasis i, rfl⟩))
  have hfg := (isQuatLattice_order 𝒪).1; rw [AddSubgroup.fg_iff] at hfg
  obtain ⟨S₀, hS₀_cl, hS₀_fin⟩ := hfg
  let L₀ : AddSubgroup D.Carrier := AddSubgroup.closure ((fun x : D.Carrier ↦ (m₂ : D.Carrier) * x) '' S₀)
  have hL₀_le : L₀ ≤ L_g := (AddSubgroup.closure_le _).mpr fun z ⟨x, hx, hzx⟩ v ↦ by
    have hxO : x ∈ 𝒪.carrier := by change x ∈ 𝒪.carrier.toAddSubgroup; rw [← hS₀_cl]; exact AddSubgroup.subset_closure hx
    dsimp only at hzx
    rw [← hzx, Nat.cast_comm, map_mul, mul_assoc,
      show quatMap (algebraMap F (New.LocField v)) (m₂ : D.Carrier) * (D.evalAt v g).val =
        ((m₂ : New.LocField v) • (D.evalAt v g).val) by
      rw [show (m₂ : D.Carrier) = algebraMap F D.Carrier (m₂ : F) from rfl,
        show quatMap (algebraMap F (New.LocField v)) (algebraMap F D.Carrier (m₂ : F)) =
          algebraMap (New.LocField v) (D.atFinPlace v) (m₂ : New.LocField v) by
        ext <;> simp [quatMap]]
      exact (Algebra.smul_def (m₂ : New.LocField v) (D.evalAt v g).val).symm]
    exact (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inr ⟨x, hxO, rfl⟩)) (hm₂_loc v)
  have hL₀_lat : IsQuatLattice L₀ := by
    refine ⟨(AddSubgroup.fg_iff _).mpr ⟨_, rfl, hS₀_fin.image _⟩, fun x ↦ ?_⟩
    obtain ⟨n, hn, hnx⟩ := (isQuatLattice_order 𝒪).2 x
    have hmap : L₀ = 𝒪.carrier.toAddSubgroup.map (AddMonoidHom.mulLeft (m₂ : D.Carrier)) := by
      simp [L₀, ← hS₀_cl, AddMonoidHom.map_closure]
    refine ⟨m₂ * n, Nat.mul_pos hm₂ hn, hmap ▸ ⟨n • x, hnx, ?_⟩⟩
    change (m₂ : D.Carrier) * (n • x) = (m₂ * n) • x
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  let ρ_g : ℝ := (M_tot : ℝ) ^ (-(1 / 2 : ℝ)) * (New.finIdeleAbs (nrdUnit g)) ^ (-(1 / (2 * d_F : ℝ)))
  have hρ_pos : 0 < ρ_g := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM_tot) _)
    (Real.rpow_pos_of_pos New.ideleAbs_pos _)
  have h_dual := quatAdelic_dual_norm_lower_bound hF2 hindef 𝒪 g hM₀ hdF hM_ab hm₂ hbasis hdF_int
    hM_ab_int hm₂_loc (L_g := L_g) (fun _ ↦ Iff.rfl) hL₀_le hL₀_lat
  have hm_pos : 0 < Module.finrank ℝ (quatRealSpace F) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hd_F_pos (by decide)
  obtain ⟨b, hb_lat, hb_ne, hb_norm⟩ := New.weak_transference (quatRealLattice D L_g) hρ_pos h_dual hm_pos
  obtain ⟨γ, hγ_L, rfl⟩ := (mem_quatRealLattice_iff D L_g b).mp hb_lat
  have hγ0 : γ ≠ 0 := fun h ↦ hb_ne (by rw [h, quatRealCoords_zero])
  have hγ_nrd : D.nrd γ ≠ 0 := nrd_ne_zero_of_indefinite hF2 hindef hγ0
  have hγ_mul : γ * star γ = algebraMap F D.Carrier (D.nrd γ) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]; ext <;> simp [QuatAlg.nrd, quatNrd]
  let γ_u : D.Carrierˣ := ⟨γ, (D.nrd γ)⁻¹ • star γ,
    by rw [mul_smul_comm, hγ_mul, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hγ_nrd, map_one],
    by rw [smul_mul_assoc, show star γ * γ = γ * star γ by ext <;> simp <;> ring,
         hγ_mul, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hγ_nrd, map_one]⟩
  refine ⟨γ_u, ?_, ?_⟩
  · refine hÔ _ fun v ↦ ?_
    change (D.evalAt v (D.diagEmb γ_u * g)).val ∈ D.localOrder 𝒪 v
    rw [map_mul, Units.val_mul, show (D.evalAt v (D.diagEmb γ_u)).val = quatMap (algebraMap F (New.LocField v)) γ from rfl]
    exact hγ_L v
  · have h_fin_nrd_γ : ∏ τ : InfinitePlace F, |realEmb τ (D.nrd γ)| < B₀ * New.finIdeleAbs (nrdUnit g) := by
      have hle_b : ∏ τ : InfinitePlace F, |realEmb τ (D.nrd γ)| ≤ ‖quatRealCoords D γ‖ ^ (2 * d_F) := by
        calc ∏ τ : InfinitePlace F, |realEmb τ (D.nrd γ)|
            ≤ ∏ _τ : InfinitePlace F, ‖quatRealCoords D γ‖ ^ 2 := by
              gcongr with τ
              rw [← quatRealForm_coords D τ γ]
              refine (abs_quatRealForm_le D τ _).trans ?_
              rw [norm_sq_quatRealSpace]
              exact Finset.single_le_sum (f := fun τ ↦ ∑ i : Fin 4, (quatRealCoords D γ) (τ, i) ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ τ)
          _ = ‖quatRealCoords D γ‖ ^ (2 * d_F) := by simp [d_F, ← pow_mul, mul_comm]
      have hdim_eq : (Module.finrank ℝ (quatRealSpace F) : ℝ) = 4 * (d_F : ℝ) := by
        rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have hb_lt : ‖quatRealCoords D γ‖ < 8 * (d_F : ℝ) / ρ_g := by
        rw [hdim_eq] at hb_norm; exact hb_norm.trans_eq (by ring)
      calc ∏ τ : InfinitePlace F, |realEmb τ (D.nrd γ)|
          ≤ ‖quatRealCoords D γ‖ ^ (2 * d_F) := hle_b
        _ < (8 * (d_F : ℝ) / ρ_g) ^ (2 * d_F) := pow_lt_pow_left₀ hb_lt (norm_nonneg _) (by positivity)
        _ = B₀ * New.finIdeleAbs (nrdUnit g) := by
            have hfin_nn : 0 ≤ New.finIdeleAbs (nrdUnit g) := (New.ideleAbs_pos (x := New.finIdeleIncl (nrdUnit g))).le
            rw [div_pow, div_eq_mul_inv, show ρ_g ^ (2 * d_F) = (M_tot : ℝ) ^ (-(d_F : ℤ)) *
                (New.finIdeleAbs (nrdUnit g))⁻¹ from by
              rw [← Real.rpow_natCast ρ_g (2 * d_F)]
              dsimp only [ρ_g]
              rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M_tot) _) (Real.rpow_nonneg hfin_nn _),
                ← Real.rpow_mul (Nat.cast_nonneg M_tot), ← Real.rpow_mul hfin_nn]
              have hd0 : (d_F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_F_pos.ne'
              rw [show (-(1 / 2 : ℝ)) * (2 * d_F : ℕ) = -(d_F : ℝ) by push_cast; ring,
                show (-(1 / (2 * (d_F : ℝ)))) * (2 * d_F : ℕ) = (-1 : ℝ) by push_cast; field_simp [hd0],
                Real.rpow_neg (Nat.cast_nonneg M_tot), Real.rpow_natCast, zpow_neg, zpow_natCast, Real.rpow_neg_one]]
            rw [mul_inv, inv_inv]
            dsimp only [B₀]
            rw [mul_pow (8 * (d_F : ℝ)) (Real.sqrt M_tot),
              show (Real.sqrt M_tot) ^ (2 * d_F) = (Real.sqrt M_tot ^ 2) ^ d_F by rw [← pow_mul, mul_comm],
              Real.sq_sqrt (Nat.cast_nonneg M_tot), zpow_neg, zpow_natCast, inv_inv]; ring
    let c := D.diagEmb γ_u * g
    let u_c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit * nrdUnit c
    have hu_c_Ô : u_c.val ∈ New.Ô F := New.mem_Ô.mpr fun v ↦ by
      have hv_ord : (D.evalAt v c).val ∈ D.localOrder 𝒪 v := by
        rw [show c = D.diagEmb γ_u * g from rfl, map_mul, Units.val_mul,
          show (D.evalAt v (D.diagEmb γ_u)).val = quatMap (algebraMap F (New.LocField v)) γ from rfl]
        exact hγ_L v
      have hu_c_v : u_c.val v = (M₂ : New.LocField v) * quatNrd (D.evalAt v c).val := by
        calc u_c.val v
            = ((New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit : New.𝔸f F) v * (nrdUnit c).val v := rfl
          _ = _ := by
              rw [show ((New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit : New.𝔸f F) v = (M₂ : New.LocField v) by
                simp]; rfl
      rw [hu_c_v]; exact hnrd_mem v _ hv_ord
    have hc_abs : c₀ < New.finIdeleAbs u_c := by
      have hnrd_diag : nrdUnit (D.diagEmb γ_u) = New.principalIdele (Units.mk0 (D.nrd γ) hγ_nrd) :=
        Units.ext (by ext1 w; simp [γ_u, nrdUnit, QuatAlg.diagEmb, quatNrd, quatMap, QuatAlg.nrd])
      rw [show u_c = (New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit * (nrdUnit (D.diagEmb γ_u) * nrdUnit g) by
          simp [u_c, c, map_mul],
        map_mul, map_mul, finIdeleAbs_natCast_eq M₂ hM₂, hnrd_diag, New.finIdeleAbs_principalIdele,
        Units.val_mk0]
      push_cast; rw [← prod_abs_realEmb_eq_abs_norm, ← mul_assoc ((M₂ : ℝ) ^ (-(d_F : ℤ)))]
      have hfin_pos : 0 < New.finIdeleAbs (nrdUnit g) := New.ideleAbs_pos (x := New.finIdeleIncl (nrdUnit g))
      rw [show c₀ = (M₂ : ℝ) ^ (-(d_F : ℤ)) * (B₀ * New.finIdeleAbs (nrdUnit g))⁻¹ * New.finIdeleAbs (nrdUnit g) by
        dsimp only [c₀]
        rw [mul_inv, mul_assoc _ _ (New.finIdeleAbs (nrdUnit g)), mul_assoc B₀⁻¹,
          inv_mul_cancel₀ hfin_pos.ne', mul_one]]
      refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ (zpow_pos (Nat.cast_pos.mpr hM₂) _)) hfin_pos
      exact inv_strictAnti₀ (Finset.prod_pos fun _ _ ↦ abs_pos.mpr ((map_ne_zero _).mpr hγ_nrd)) h_fin_nrd_γ
    have h_nrd_inv_Ô : (N_nrd : New.𝔸f F) * (nrdUnit c)⁻¹.val ∈ New.Ô F := New.mem_Ô.mpr fun (w : New.FinPlace F) ↦ by
      have h_Nq_bound := valued_nat_mul_inv_le_one_of_finIdeleAbs_gt hc₀ hu_c_Ô hc_abs w
      have hu_eq : (N_nrd : New.LocField w) * (nrdUnit c)⁻¹.val w =
          ((M₂ ^ 2 : ℕ) : New.LocField w) * ((N_q ^ K_exp : New.LocField w) * (u_c⁻¹).val w) := by
        have h1 : (nrdUnit c)⁻¹.val w = (M₂ : New.LocField w) * (u_c⁻¹).val w := by
          have hu_c_w : u_c.val w = (M₂ : New.LocField w) * (nrdUnit c).val w := by
            calc u_c.val w
                = ((New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit : New.𝔸f F) w * (nrdUnit c).val w := rfl
              _ = _ := by
                  rw [show ((New.isUnit_natCast_finAdele (E := F) hM₂.ne').unit : New.𝔸f F) w = (M₂ : New.LocField w) by
                    simp]
          rw [(New.idele_inv_apply_and_ne_zero w u_c).1, hu_c_w, mul_inv_rev,
            ← (New.idele_inv_apply_and_ne_zero w (nrdUnit c)).1, mul_comm ((nrdUnit c)⁻¹.val w),
            ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM₂.ne'), one_mul]
        rw [h1]; push_cast [N_nrd]; ring
      change (N_nrd : New.LocField w) * (nrdUnit c)⁻¹.val w ∈ New.LocInt w
      rw [hu_eq, New.mem_LocInt, map_mul]
      refine mul_le_one' ?_ h_Nq_bound
      have hM2_le : Valued.v ((M₂ : New.LocField w) ^ 2) ≤ 1 := by
        rw [map_pow]; exact pow_le_one' (by simpa using New.mem_Ô.mp (New.coe_mem_Ô (M₂ : 𝓞 F)) w) 2
      simpa using hM2_le
    intro i
    have hc_inv : c⁻¹.val = (nrdUnit c)⁻¹.val • star c.val := by
      have hmul : c.val * star c.val = (nrdUnit c).val • (1 : D.AdelicRing) := by
        rw [QuaternionAlgebra.mul_star_eq_coe]; ext <;> simp [nrdUnit, quatNrd, Algebra.smul_def]
      calc c⁻¹.val = c⁻¹.val * ((nrdUnit c)⁻¹.val • (c.val * star c.val)) := by
            rw [hmul, smul_smul, show (nrdUnit c)⁻¹.val * (nrdUnit c).val = 1 from by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one], one_smul, mul_one]
        _ = (nrdUnit c)⁻¹.val • ((c⁻¹.val * c.val) * star c.val) := by
            rw [mul_smul_comm, mul_assoc]
        _ = (nrdUnit c)⁻¹.val • star c.val := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hc_ord (v : New.FinPlace F) : quatMap (New.evalAt v) c.val ∈ D.localOrder 𝒪 v := by
      change (D.evalAt v c).val ∈ D.localOrder 𝒪 v
      rw [show c = D.diagEmb γ_u * g from rfl, map_mul, Units.val_mul,
        show (D.evalAt v (D.diagEmb γ_u)).val = quatMap (algebraMap F (New.LocField v)) γ from rfl]
      exact hγ_L v
    have hcoord_c (j : Fin 4) : (M₁ : New.𝔸f F) * coordQuat j c.val ∈ New.Ô F := hÔ c.val hc_ord j
    have hcoord_star : (M₁ : New.𝔸f F) * coordQuat i (star c.val) ∈ New.Ô F := by
      fin_cases i
      · simpa [coordQuat] using hcoord_c 0
      · simpa [coordQuat, mul_neg] using (New.Ô F).neg_mem (hcoord_c 1)
      · simpa [coordQuat, mul_neg] using (New.Ô F).neg_mem (hcoord_c 2)
      · simpa [coordQuat, mul_neg] using (New.Ô F).neg_mem (hcoord_c 3)
    rw [show ((N_nrd * M₁ : ℕ) : New.𝔸f F) * coordQuat i c⁻¹.val =
        ((N_nrd : New.𝔸f F) * (nrdUnit c)⁻¹.val) * ((M₁ : New.𝔸f F) * coordQuat i (star c.val)) by
      rw [hc_inv]; fin_cases i <;> simp [coordQuat, Algebra.smul_def, Nat.cast_mul] <;> ring]
    exact (New.Ô F).mul_mem h_nrd_inv_Ô hcoord_star

/-- The subgroup `D.plusGroup τ₀` has finite index (in fact index `≤ 2`) inside `D.Carrierˣ` for an
indefinite quaternion algebra `D` ramified at all `τ ≠ τ₀`. -/
theorem exists_finset_plusGroup_cosets {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) :
    ∃ T : Finset D.Carrierˣ, ∀ γ : D.Carrierˣ,
      ∃ (γ' : D.plusGroup τ₀) (t : D.Carrierˣ), t ∈ T ∧ γ = γ'.1 * t := by
  classical
  let _ := hindef; let _ := ‹NumberField F›
  have hnrd_ne (γ : D.Carrierˣ) : realEmb τ₀ (D.nrd γ.val) ≠ 0 := by
    have h1 : D.nrd γ.val * D.nrd (γ⁻¹).val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact (map_ne_zero (realEmb τ₀)).mpr (left_ne_zero_of_mul_eq_one h1)
  by_cases hneg : ∃ t₀ : D.Carrierˣ, realEmb τ₀ (D.nrd t₀.val) < 0
  · obtain ⟨t₀, ht₀⟩ := hneg
    refine ⟨{1, t₀}, fun γ ↦ ?_⟩
    rcases lt_or_gt_of_ne (hnrd_ne γ) with hlt | hpos
    · refine ⟨⟨γ * t₀⁻¹, ?_⟩, t₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [mul_assoc]⟩
      show 0 < realEmb τ₀ (D.nrd (γ * t₀⁻¹).val)
      have hmul : realEmb τ₀ (D.nrd (γ * t₀⁻¹).val) * realEmb τ₀ (D.nrd t₀.val) = realEmb τ₀ (D.nrd γ.val) := by
        rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel_right]
      rw [← hmul] at hlt
      exact pos_of_mul_neg_left hlt ht₀.le
    · exact ⟨⟨γ, hpos⟩, 1, Finset.mem_insert_self _ _, (mul_one γ).symm⟩
  · push Not at hneg
    exact ⟨{1}, fun γ ↦ ⟨⟨γ, lt_of_le_of_ne (hneg γ) (hnrd_ne γ).symm⟩, 1, Finset.mem_singleton_self _, (mul_one γ).symm⟩⟩

private lemma quatAdelic_doubleCoset_aux {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic)) :
    ∃ S : Finset D.QuatAdelic, ∀ g : D.QuatAdelic,
      ∃ (γ : D.plusGroup τ₀) (s : D.QuatAdelic) (_ : s ∈ S) (k : D.QuatAdelic) (_ : k ∈ K),
        g = D.diagEmb γ.1 * s * k := by
  classical
  obtain ⟨C, hC_comp, hC_cov⟩ := exists_isCompact_quatAdelic_fundSet hF2 hindef 𝒪
  obtain ⟨T, hT_cov⟩ := exists_finset_plusGroup_cosets hindef
  have _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have h_cont_left (c : D.QuatAdelic) : Continuous fun x : D.QuatAdelic ↦ c⁻¹ * x := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    have heq : (fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (c⁻¹ * x)) =
        fun x ↦ (c⁻¹.val * x.val, MulOpposite.op (x⁻¹.val * c.val)) :=
      funext fun x ↦ Prod.ext rfl (congrArg MulOpposite.op (by rw [mul_inv_rev, inv_inv, Units.val_mul]))
    change Continuous fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (c⁻¹ * x); rw [heq]
    exact (continuous_const.mul (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
      (MulOpposite.continuous_op.comp
        ((MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous)).mul continuous_const))
  obtain ⟨S₀, _, hS₀_fin, hS₀_cov⟩ := hC_comp.elim_finite_subcover_image
    (fun c _ ↦ hKo.preimage (h_cont_left c)) fun c hc ↦
      Set.mem_biUnion hc (by change c⁻¹ * c ∈ K; rw [inv_mul_cancel]; exact K.one_mem)
  let S : Finset D.QuatAdelic := (T ×ˢ hS₀_fin.toFinset).image (fun p ↦ D.diagEmb p.1 * p.2)
  refine ⟨S, fun g ↦ ?_⟩
  obtain ⟨γ₁, hγ₁C⟩ := hC_cov g
  obtain ⟨s₀, hs₀, hk⟩ := Set.mem_iUnion₂.mp (hS₀_cov hγ₁C)
  obtain ⟨γ', t, ht, hγ_eq⟩ := hT_cov γ₁⁻¹
  refine ⟨γ', D.diagEmb t * s₀, Finset.mem_image.mpr ⟨(t, s₀), Finset.mem_product.mpr ⟨ht, hS₀_fin.mem_toFinset.mpr hs₀⟩, rfl⟩,
    s₀⁻¹ * (D.diagEmb γ₁ * g), hk, ?_⟩
  have h1 : D.diagEmb γ₁⁻¹ * (s₀ * (s₀⁻¹ * (D.diagEmb γ₁ * g))) = g := by
    rw [mul_inv_cancel_left, map_inv, inv_mul_cancel_left]
  conv_lhs => rw [← h1, hγ_eq, map_mul]
  simp only [mul_assoc]

/-- **Finiteness of `QuatCurveComponents D τ₀ K`**: for any indefinite quaternion algebra `D / F`
with `2 ≤ [F : ℚ]`, order `𝒪`, and open subgroup `K ≤ D.adelicOrderUnits 𝒪`, the double-coset set
`Dˣ⁺ \ Dˣ(𝔸_F^f) / K` is finite. -/
theorem finite_quatCurveComponents {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    Finite (QuatCurveComponents D τ₀ K) := by
  let _ := hK
  obtain ⟨S, hS⟩ := quatAdelic_doubleCoset_aux hF2 hindef 𝒪 hKo
  refine Finite.of_surjective (fun s : S ↦ (⟦s.1⟧ : QuatCurveComponents D τ₀ K)) fun c ↦ ?_
  induction c using Quotient.ind with | _ g =>
  obtain ⟨γ, s, hs, k, hk, hg⟩ := hS g
  exact ⟨⟨s, hs⟩, Quotient.sound ⟨γ, ⟨k, hk⟩, hg.symm⟩⟩

/-- Explicit finite set of double-coset representatives for `Dˣ⁺ \ Dˣ(𝔸_F^f) / K`. -/
theorem exists_finset_quatAdelic_doubleCoset {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    ∃ S : Finset D.QuatAdelic, ∀ g : D.QuatAdelic,
      ∃ (γ : D.plusGroup τ₀) (s : D.QuatAdelic) (_ : s ∈ S) (k : D.QuatAdelic) (_ : k ∈ K),
        g = D.diagEmb γ.1 * s * k :=
  let _ := hK; quatAdelic_doubleCoset_aux hF2 hindef 𝒪 hKo

end QuatDoubleCoset
end Lib.HilbertGalois.Carayol
