module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Local-field valuation, continuity, and norm-openness helpers

Purely local facts for `QuatClassFieldChar` and `QuatOrderLevelSetup`:
* `v_locMap_eq_of_ramificationIdx_eq_one`: unramified completion embeddings preserve `Valued.v`;
* `locPrincipalCong_map_locMap_iff`: principal congruence levels match across unramified maps;
* `exists_locUnitCong_le_of_isOpen`: `{locUnitCong v r}` is a neighborhood basis of `1` in `F_vˣ`;
* `continuous_localNormAt`: continuity of `localNormAt hw`;
* `isOpen_map_localNormAt_locUnitCong`: at a totally ramified unique place `w_v` over `v`,
  `N(1 + w_v^{r_w})` is open in `F_vˣ` (works for wild `p = ℓ = 2`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section ClassFieldLocal

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- At an unramified place `w` above `u` (`e(w / u) = 1`), the completion embedding
`New.locMap (algebraMap F L) hw` preserves `Valued.v`. -/
theorem v_locMap_eq_of_ramificationIdx_eq_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (z : New.LocField u) :
    Valued.v (New.locMap (algebraMap F L) hw z) = Valued.v z := by
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer F
  have hz : Valued.v (New.locMap (algebraMap F L) hw (algebraMap F (New.LocField u) π)) =
      WithZero.exp (-1) := by
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver L u w, hram, pow_one, hπ]
  refine New.v_locMap_eq_of_isUnit_log (algebraMap F L) hw
    ⟨algebraMap F (New.LocField u) π, ?_⟩ z
  rw [hz]
  simp

/-- At an unramified place `w` above `u` (`e(w / u) = 1`), membership in `locPrincipalCong u m`
is equivalent to membership of the image under `New.locMap (algebraMap F L) hw` in
`locPrincipalCong w m`. -/
theorem locPrincipalCong_map_locMap_iff {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m : ℕ)
    (g : GL (Fin 2) (New.LocField u)) :
    g ∈ locPrincipalCong u m ↔
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g ∈
        locPrincipalCong w m := by
  set f := New.locMap (algebraMap F L) hw
  have hv_sub (i j : Fin 2) :
      Valued.v ((Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j -
        (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j) =
      Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j -
        (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) := by
    have h_eq :
        (Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j -
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j =
        f ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j -
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) := by
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply, map_sub]
    rw [h_eq, v_locMap_eq_of_ramificationIdx_eq_one hw hram]
  constructor
  · rintro ⟨M, hM, hcong⟩
    let fInt : New.LocInt u →+* New.LocInt w :=
      (f.comp (algebraMap (New.LocInt u) (New.LocField u))).codRestrict (New.LocInt w).toSubring
        fun x ↦ (New.v_locMap_le_one_iff (algebraMap F L) hw).mpr (New.mem_LocInt.mp x.prop)
    refine ⟨Matrix.GeneralLinearGroup.map fInt M, ?_, fun i j ↦ by rw [hv_sub]; exact hcong i j⟩
    apply Units.ext; ext i j
    rw [← hM]
    rfl
  · rintro ⟨M', hM', hcong⟩
    have hg_int (i j : Fin 2) : (g : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j ∈ New.LocInt u := by
      rw [New.mem_LocInt, ← v_locMap_eq_of_ramificationIdx_eq_one hw hram]
      have h_ent : f ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) =
          (algebraMap (New.LocInt w) (New.LocField w)) (M'.val i j) := by
        simpa using congr_arg (fun x : GL (Fin 2) (New.LocField w) ↦ x.val i j) hM'.symm
      rw [h_ent]
      exact New.mem_LocInt.mp (M'.val i j).prop
    have hginv_int (i j : Fin 2) :
        ((g⁻¹ : GL (Fin 2) (New.LocField u)) : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j ∈
          New.LocInt u := by
      rw [New.mem_LocInt, ← v_locMap_eq_of_ramificationIdx_eq_one hw hram]
      have hinv : Matrix.GeneralLinearGroup.map f g⁻¹ =
          Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M'⁻¹ := by
        rw [map_inv, map_inv, hM']
      have h_ent : f (((g⁻¹ : GL (Fin 2) (New.LocField u)) :
            Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) =
          (algebraMap (New.LocInt w) (New.LocField w)) ((M'⁻¹).val i j) :=
        congr_arg (fun x : GL (Fin 2) (New.LocField w) ↦ x.val i j) hinv
      rw [h_ent]
      exact New.mem_LocInt.mp ((M'⁻¹).val i j).prop
    let M_val : Matrix (Fin 2) (Fin 2) (New.LocInt u) :=
      fun i j ↦ ⟨(g : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j, hg_int i j⟩
    let M_inv : Matrix (Fin 2) (Fin 2) (New.LocInt u) :=
      fun i j ↦ ⟨((g⁻¹ : GL (Fin 2) (New.LocField u)) :
        Matrix (Fin 2) (Fin 2) (New.LocField u)) i j, hginv_int i j⟩
    let M : GL (Fin 2) (New.LocInt u) :=
      { val := M_val
        inv := M_inv
        val_inv := Matrix.ext fun i j ↦ Subtype.ext <| by
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          have h1 : (g.val * (g⁻¹).val) i j =
              (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
          simpa [M_val, M_inv, Matrix.one_apply, apply_ite Subtype.val] using h1
        inv_val := Matrix.ext fun i j ↦ Subtype.ext <| by
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          have h1 : ((g⁻¹).val * g.val) i j =
              (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
          simpa [M_val, M_inv, Matrix.one_apply, apply_ite Subtype.val] using h1 }
    refine ⟨M, Units.ext (Matrix.ext fun i j ↦ rfl), fun i j ↦ ?_⟩
    rw [← hv_sub]; exact hcong i j

/-- Every open neighborhood of `1` in `(New.LocField v)ˣ` contains `locUnitCong v r hr` for some
`r > 0`. -/
theorem exists_locUnitCong_le_of_isOpen (v : New.FinPlace F) {U : Set (New.LocField v)ˣ}
    (hU : IsOpen U) (h1 : (1 : (New.LocField v)ˣ) ∈ U) :
    ∃ (r : ℕ) (hr : 0 < r), (locUnitCong v r hr : Set (New.LocField v)ˣ) ⊆ U := by
  have hnhds : U ∈ nhds (1 : (New.LocField v)ˣ) := hU.mem_nhds h1
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨S, hS, hSU⟩
  simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one] at hS
  rw [mem_nhds_prod_iff'] at hS
  rcases hS with ⟨V, W, hV, h1V, hW, h1W, hVW⟩
  have hW' : IsOpen (MulOpposite.op ⁻¹' W) := hW.preimage MulOpposite.continuous_op
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp ((hV.inter hW').mem_nhds ⟨h1V, h1W⟩)
  let n : ℤ := WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
  let r : ℕ := 1 + (1 - n).toNat
  have hr : 0 < r := by omega
  have hbound : ∀ u ∈ locUnitCong v r hr, u.val ∈ V ∧ MulOpposite.op u.val ∈ W := by
    intro u hu
    have hlt : Valued.v (u.val - 1) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      have hn : -(r : ℤ) < n := by
        have : (1 - n).toNat ≤ r - 1 := by simp [r]
        omega
      have hne0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := fun h0 ↦
        Units.ne_zero γ (MonoidWithZeroHom.ValueGroup₀.embedding_injective (by simp at h0))
      calc Valued.v (u.val - 1)
          ≤ WithZero.exp (-(r : ℤ)) := hu
        _ < WithZero.exp n := WithZero.exp_lt_exp.mpr hn
        _ = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := WithZero.exp_log hne0
    exact hγ ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr hlt)
  refine ⟨r, hr, fun u hu ↦ hSU (hVW ⟨(hbound u hu).1, ?_⟩)⟩
  exact (hbound u⁻¹ ((locUnitCong v r hr).inv_mem hu)).2

private lemma continuous_locIdele {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) :
    Continuous (New.locIdele u) := by
  change Continuous (New.unitsMapNonUnital (New.singleAdele u))
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_const.add ((New.continuous_singleAdele u).comp
      (Units.continuous_val.sub continuous_const))
  · exact continuous_const.add ((New.continuous_singleAdele u).comp
      (Units.continuous_coe_inv.sub continuous_const))

private lemma mem_locInt_units_iff {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (y : (New.LocField u)ˣ) :
    y ∈ (New.LocInt u).toSubring.toSubmonoid.units ↔ Valued.v y.val = 1 := by
  simp only [Submonoid.mem_units_iff, Subring.mem_toSubmonoid]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (New.mem_LocInt.mp h1) ?_
    have h2' : (Valued.v y.val)⁻¹ ≤ 1 := by
      simpa [Units.val_inv_eq_inv_val] using New.mem_LocInt.mp h2
    rwa [inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr y.ne_zero))] at h2'
  · intro hy
    refine ⟨New.mem_LocInt.mpr hy.le, New.mem_LocInt.mpr ?_⟩
    simp [Units.val_inv_eq_inv_val, hy]

private lemma val_le_exp_iff_lt_exp_succ {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (x : New.LocField u) (k : ℤ) :
    Valued.v x ≤ WithZero.exp k ↔ Valued.v x < WithZero.exp (k + 1) := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | hne
  · simp [h0]
  · rw [← WithZero.exp_log hne, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

/-- The local norm map `localNormAt hw : (New.LocField w)ˣ →* (New.LocField u)ˣ` is continuous. -/
theorem continuous_localNormAt {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) :
    Continuous (localNormAt hw) := by
  subst hw
  exact (New.continuous_ideleAt (w.below F)).comp
    ((New.continuous_adeleNorm F L).units_map.comp (continuous_locIdele w))

/-- At a place `w_v` of `L` that is the unique place above `v` with `w_v.q = v.q`, the image
`(locUnitCong w_v r_w hr_w).map (localNormAt hw_v)` is open in `(New.LocField v)ˣ` (valid for all
primes `p`, including wild `p = 2`). -/
theorem isOpen_map_localNormAt_locUnitCong {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    {r_w : ℕ} (hr_w : 0 < r_w) :
    IsOpen (((locUnitCong w_v r_w hr_w).map (localNormAt hw_v) : Subgroup (New.LocField v)ˣ) :
      Set (New.LocField v)ˣ) := by
  classical
  subst hw_v
  set v := w_v.below F
  -- Step 1: `localNormAt rfl` has open range, by `New.isOpen_range_finite_idele_norm` and uniqueness.
  have h_eval_norm (y : (New.𝔸f L)ˣ) :
      New.ideleAt v (Units.map (New.adeleNorm F L) y) =
        localNormAt (rfl : w_v.below F = v) (New.ideleAt w_v y) := by
    apply Units.ext
    change New.evalAt v (New.adeleNorm F L y.val) =
      (localNormAt (rfl : w_v.below F = v) (New.ideleAt w_v y)).val
    set rhs := (localNormAt (rfl : w_v.below F = v) (New.ideleAt w_v y)).val
    by_contra hne
    have hW : {rhs}ᶜ ∈ nhds (New.evalAt v (New.adeleNorm F L y.val)) :=
      isClosed_singleton.isOpen_compl.mem_nhds hne
    have hcont : Continuous fun z : New.𝔸f L ↦ New.evalAt v (New.adeleNorm F L z) :=
      (New.continuous_evalAt v).comp (New.continuous_adeleNorm F L)
    have hnhds : {d : New.𝔸f L | New.evalAt v (New.adeleNorm F L (y.val + d)) ≠ rhs} ∈
        nhds (0 : New.𝔸f L) :=
      (hcont.comp (continuous_const.add continuous_id)).tendsto' 0 _
        (by simp) hW
    obtain ⟨N, hN, hN_mem⟩ := New.mem_nhds_zero_finAdele_iff.mp hnhds
    have : NeZero N := ⟨hN⟩
    let T : Finset (New.FinPlace L) :=
      insert w_v ((New.finite_setOf_valued_val_ne_one y).toFinset ∪
        (New.finite_natCast_mem (K := L) N).toFinset)
    let y_T : (New.𝔸f L)ˣ := ∏ w ∈ T, New.locIdele w (New.ideleAt w y)
    have h_div : ∃ z ∈ New.Ô L, y_T.val - y.val = (N : New.𝔸f L) * z := by
      rw [New.exists_eq_mul_iff_v_le]
      intro w
      by_cases hw : w ∈ T
      · have hyw : y_T.val w = y.val w := by
          change (New.ideleAt w y_T).val = y.val w
          rw [New.ideleAt_prod_locIdele, ite_eq_left hw]; rfl
        simp [hyw]
      · have hyw : y_T.val w = 1 := by
          change (New.ideleAt w y_T).val = 1
          rw [New.ideleAt_prod_locIdele, ite_eq_right hw]; rfl
        have hy1 : Valued.v (y.val w) = 1 := by
          by_contra hv
          exact hw (Finset.mem_insert_of_mem (Finset.mem_union_left _
            ((New.finite_setOf_valued_val_ne_one y).mem_toFinset.mpr hv)))
        have hN_notMem : (N : 𝓞 L) ∉ w.asIdeal := fun hmem ↦
          hw (Finset.mem_insert_of_mem (Finset.mem_union_right _
            ((New.finite_natCast_mem (K := L) N).mem_toFinset.mpr hmem)))
        have hN1 : Valued.v ((N : New.𝔸f L) w) = 1 := by
          rw [New.finAdele_natCast_apply]
          simpa using New.v_algebraMap_eq_one hN_notMem
        change Valued.v (y_T.val w - y.val w) ≤ Valued.v ((N : New.𝔸f L) w)
        rw [hyw, hN1]
        exact (Valuation.map_sub _ _ _).trans (max_le (by simp) (by simp [hy1]))
    obtain ⟨z, hz, h_eq⟩ := h_div
    have h_diff : New.evalAt v (New.adeleNorm F L (y.val + (N : New.𝔸f L) * z)) ≠ rhs := hN_mem z hz
    have hyT_eq : y.val + (N : New.𝔸f L) * z = y_T.val := by rw [← h_eq]; ring
    rw [hyT_eq] at h_diff
    apply h_diff
    have h_prod : New.ideleAt v (Units.map (New.adeleNorm F L) y_T) =
        localNormAt (rfl : w_v.below F = v) (New.ideleAt w_v y) := by
      simp only [y_T, map_prod, New.adeleNorm_locIdele]
      dsimp only [T]
      refine (Finset.prod_eq_single w_v ?_
        (fun h ↦ absurd (Finset.mem_insert_self w_v _) h)).trans ?_
      · intro w _ hne'
        have hw_ne : w.below F ≠ v := fun heq ↦ hne' (hw_v_uniq w heq)
        exact New.ideleAt_locIdele_of_ne hw_ne.symm _
      · exact New.ideleAt_locIdele (w_v.below F) _
    exact congrArg Units.val h_prod
  have h_open_range : IsOpen ((localNormAt (rfl : w_v.below F = v)).range :
      Set (New.LocField v)ˣ) := by
    let R : Subgroup (New.LocField v)ˣ :=
      (Units.map (New.adeleNorm F L)).range.comap (New.locIdele v)
    have hR : IsOpen (R : Set (New.LocField v)ˣ) :=
      (New.isOpen_range_finite_idele_norm F L).preimage (continuous_locIdele v)
    refine Subgroup.isOpen_mono (fun x hx ↦ ?_) hR
    rcases hx with ⟨y, hy⟩
    refine ⟨New.ideleAt w_v y, ?_⟩
    rw [← h_eval_norm y, hy, New.ideleAt_locIdele]
  -- Step 2: `O_vˣ` and `U_w` are open; `O_wˣ` is compact; `U_w` is compact.
  let Ow : Subgroup (New.LocField w_v)ˣ := (New.LocInt w_v).toSubring.toSubmonoid.units
  let Ov : Subgroup (New.LocField v)ˣ := (New.LocInt v).toSubring.toSubmonoid.units
  let Uw := locUnitCong w_v r_w hr_w
  have h_open_Ov : IsOpen (Ov : Set (New.LocField v)ˣ) := by
    refine Submonoid.isOpen_units ?_
    convert New.isOpen_v_lt v (WithZero.exp 1) using 1
    exact Set.ext fun x ↦ New.mem_LocInt.trans (by simpa using val_le_exp_iff_lt_exp_succ v x 0)
  have h_open_Uw : IsOpen (Uw : Set (New.LocField w_v)ˣ) := by
    rw [show (Uw : Set (New.LocField w_v)ˣ) =
        (fun u : (New.LocField w_v)ˣ ↦ u.val - 1) ⁻¹'
          {x : New.LocField w_v | Valued.v x < WithZero.exp (-(r_w : ℤ) + 1)} from
      Set.ext fun u ↦ val_le_exp_iff_lt_exp_succ w_v (u.val - 1) (-(r_w : ℤ))]
    exact (New.isOpen_v_lt w_v _).preimage (Units.continuous_val.sub continuous_const)
  have h_Uw_le_Ow : Uw ≤ Ow := by
    have h_val_le : ∀ a ∈ Uw, Valued.v a.val ≤ 1 := fun a ha ↦ by
      have hlt : WithZero.exp (-(r_w : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      calc Valued.v a.val = Valued.v ((a.val - 1) + 1) := by ring_nf
        _ ≤ max (Valued.v (a.val - 1)) (Valued.v (1 : New.LocField w_v)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le (ha.trans hlt) (by simp)
    intro u hu
    exact ⟨New.mem_LocInt.mpr (h_val_le u hu), New.mem_LocInt.mpr (h_val_le u⁻¹ (Uw.inv_mem hu))⟩
  have h_cpt_Ow : IsCompact (Ow : Set (New.LocField w_v)ˣ) :=
    Submonoid.units_isCompact (New.isCompact_LocInt w_v)
  have h_cpt_Uw : IsCompact (Uw : Set (New.LocField w_v)ˣ) :=
    h_cpt_Ow.of_isClosed_subset (Uw.isClosed_of_isOpen h_open_Uw) h_Uw_le_Ow
  let K : Subgroup (New.LocField v)ˣ := Uw.map (localNormAt (rfl : w_v.below F = v))
  have h_closed_K : IsClosed (K : Set (New.LocField v)ˣ) := by
    change IsClosed (localNormAt (rfl : w_v.below F = v) '' (Uw : Set (New.LocField w_v)ˣ))
    exact (h_cpt_Uw.image (continuous_localNormAt (rfl : w_v.below F = v))).isClosed
  -- Step 3: `G₀ := range (localNormAt rfl) ⊓ Ov` is open, `K ≤ G₀`, and `K` has finite index in `G₀`.
  let G₀ : Subgroup (New.LocField v)ˣ := (localNormAt (rfl : w_v.below F = v)).range ⊓ Ov
  have h_open_G₀ : IsOpen (G₀ : Set (New.LocField v)ˣ) := h_open_range.inter h_open_Ov
  have h_val_norm (y : (New.LocField w_v)ˣ) :
      Valued.v (localNormAt (rfl : w_v.below F = v) y).val = Valued.v y.val := by
    dsimp only [localNormAt]
    simpa using New.v_localNorm (K := F) (w := w_v) (f := 1) (by simpa using hw_v_q.symm) y
  have h_K_le_G₀ : K ≤ G₀ := by
    rintro x ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, (mem_locInt_units_iff v _).mpr ?_⟩
    rw [h_val_norm, (mem_locInt_units_iff w_v u).mp (h_Uw_le_Ow hu)]
  let φ : Ow →* G₀ :=
    { toFun := fun u ↦ ⟨localNormAt (rfl : w_v.below F = v) u.1,
        ⟨⟨u.1, rfl⟩, (mem_locInt_units_iff v _).mpr
          (by rw [h_val_norm, (mem_locInt_units_iff w_v u.1).mp u.2])⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, ⟨y, rfl⟩, hx⟩
    have hy : y ∈ Ow :=
      (mem_locInt_units_iff w_v y).mpr (by rw [← h_val_norm, (mem_locInt_units_iff v _).mp hx])
    exact ⟨⟨y, hy⟩, rfl⟩
  have : CompactSpace Ow := isCompact_iff_compactSpace.mp h_cpt_Ow
  have h_open_Uw_sub : IsOpen (Uw.subgroupOf Ow : Set Ow) :=
    h_open_Uw.preimage continuous_subtypeVal
  have : DiscreteTopology (Ow ⧸ Uw.subgroupOf Ow) :=
    QuotientGroup.discreteTopology_iff.mpr h_open_Uw_sub
  have : Finite (Ow ⧸ Uw.subgroupOf Ow) := finite_of_compact_of_discrete
  have h_le_comap : Uw.subgroupOf Ow ≤ (K.subgroupOf G₀).comap φ :=
    fun u hu ↦ ⟨u.1, hu, rfl⟩
  let qMap : Ow ⧸ Uw.subgroupOf Ow → G₀ ⧸ K.subgroupOf G₀ :=
    QuotientGroup.map (Uw.subgroupOf Ow) (K.subgroupOf G₀) φ h_le_comap
  have hqMap_surj : Function.Surjective qMap := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, rfl⟩ := hφ_surj g
    exact ⟨u, rfl⟩
  have : Finite (G₀ ⧸ K.subgroupOf G₀) := Finite.of_surjective qMap hqMap_surj
  have : (K.subgroupOf G₀).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h_open_K_sub : IsOpen (K.subgroupOf G₀ : Set G₀) :=
    (K.subgroupOf G₀).isOpen_of_isClosed_of_finiteIndex (h_closed_K.preimage continuous_subtypeVal)
  rw [show (K : Set (New.LocField v)ˣ) = G₀.subtype '' (K.subgroupOf G₀ : Set G₀) from
    Set.ext fun x ↦ by
      simp only [Set.mem_image, SetLike.mem_coe, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun hx ↦ ⟨h_K_le_G₀ hx, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩]
  exact h_open_G₀.isOpenEmbedding_subtypeVal.isOpenMap _ h_open_K_sub

end ClassFieldLocal

end Lib.HilbertGalois.BaseChange
