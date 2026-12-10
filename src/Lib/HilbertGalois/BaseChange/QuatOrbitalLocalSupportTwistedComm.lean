module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupportComm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Commensurability for non-split twisted local orbital sums

Proves `localSupportAux_localTwisted_commensurable`: every twisted stabilizer
`locTwistedCentralizer σ_loc δ ⊓ x (Z_w ⊔ K) x⁻¹` is commensurable with
`locTwistedCompactModCenter σ_loc δ`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section LocalSupportTwistedComm

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma regular_of_isLocalNormAt {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    {γ : GL (Fin 2) (New.LocField u)} {δ : GL (Fin 2) (New.LocField w)}
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) :
    let N := locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ
    N.val.trace ^ 2 ≠ 4 * N.val.det := by
  obtain ⟨h, hh⟩ := hnorm
  set ι := New.locMap (algebraMap F L) hw
  set N := locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ
  set γ' := Matrix.GeneralLinearGroup.map ι γ
  have hN_eq : N = h * γ' * h⁻¹ := by
    calc N = h * (h⁻¹ * N * h) * h⁻¹ := by group
      _ = h * γ' * h⁻¹ := by rw [hh]
  have htr : N.val.trace = ι γ.val.trace := by
    rw [hN_eq, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm (h.val * γ'.val) (h⁻¹).val,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    simp [γ', Matrix.trace_fin_two]
  have hdet : N.val.det = ι γ.val.det := by
    rw [hN_eq, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm h.val.det γ'.val.det, ← Matrix.det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    simp [γ', Matrix.det_fin_two]
  dsimp only; rw [htr, hdet]
  intro heq; apply hreg; apply ι.injective
  simpa [map_pow, map_mul, map_ofNat] using heq

private lemma continuous_gl_map {L : Type} [Field L] [NumberField L] {w : New.FinPlace L}
    {τ : New.LocField w →+* New.LocField w} (hτ : Continuous τ) :
    Continuous (Matrix.GeneralLinearGroup.map τ :
      GL (Fin 2) (New.LocField w) → GL (Fin 2) (New.LocField w)) := by
  rw [Units.continuous_iff]
  have hM : Continuous (fun A : Matrix (Fin 2) (Fin 2) (New.LocField w) ↦ A.map τ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      hτ.comp ((continuous_apply j).comp (continuous_apply i))
  refine ⟨hM.comp Units.continuous_val, ?_⟩
  have hinv : (fun g : GL (Fin 2) (New.LocField w) ↦ ((Matrix.GeneralLinearGroup.map τ g)⁻¹).val) =
      fun g ↦ (g⁻¹).val.map τ := by ext g i j; rw [← map_inv]; rfl
  rw [hinv]
  exact hM.comp (Units.continuous_val.comp continuous_inv)

private lemma continuous_gl_scalar {L : Type} [Field L] [NumberField L] (w : New.FinPlace L) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin 2) :
      (New.LocField w)ˣ → GL (Fin 2) (New.LocField w)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
    continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [hij] <;> fun_prop
  · have h_eq : (fun u : (New.LocField w)ˣ ↦
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹).val i j) =
        fun u ↦ if i = j then ((u⁻¹ : (New.LocField w)ˣ) : New.LocField w) else 0 := by
      ext u; rw [← map_inv]; simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal]
    rw [h_eq]; by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact Units.continuous_val.comp continuous_inv
    · simp only [hij, ↓reduceIte]; exact continuous_const

private lemma isCompact_locUnits {L : Type} [Field L] [NumberField L] (w : New.FinPlace L) :
    IsCompact {u : (New.LocField w)ˣ | Valued.v u.val = 1} := by
  have hO : IsCompact (New.LocInt w : Set (New.LocField w)) := New.isCompact_LocInt w
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hO.prod (hO.image MulOpposite.continuous_op)) using 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Units.embedProduct_apply,
    Set.mem_image, MulOpposite.op_inj, exists_eq_right, SetLike.mem_coe, New.mem_LocInt,
    Units.val_inv_eq_inv_val, map_inv₀]
  refine ⟨fun hv ↦ by simp [hv], fun ⟨h1, h2⟩ ↦ ?_⟩
  have hpos : 0 < Valued.v u.val := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr u.ne_zero)
  exact le_antisymm h1 ((inv_le_one_iff₀.mp h2).resolve_left hpos.not_ge)

/-- Commensurability half of `localTwistedOrbitalSum_support_finite_and_commensurable`. -/
theorem localSupportAux_localTwisted_commensurable {u : New.FinPlace F}
    {w : New.FinPlace L} (hw : w.below F = u) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (K : Subgroup (GL (Fin 2) (New.LocField w)))
    (hK_open : IsOpen (K : Set (GL (Fin 2) (New.LocField w))))
    (hK_comp : IsCompact (K : Set (GL (Fin 2) (New.LocField w))))
    (x : GL (Fin 2) (New.LocField w)) :
    let σ_loc := New.locMap σ.toRingHom hw_fix
    let S_x := locTwistedCentralizer σ_loc δ ⊓ (ConjAct.toConjAct x • (locCenter w ⊔ K))
    0 < (locTwistedCompactModCenter σ_loc δ).relIndex S_x ∧
    0 < S_x.relIndex (locTwistedCompactModCenter σ_loc δ) := by
  have _ := hp
  have _ := hdeg
  let G := GL (Fin 2) (New.LocField w)
  let σ_loc := New.locMap σ.toRingHom hw_fix
  let H_tw := locTwistedCentralizer σ_loc δ
  let N := locTwistedNorm σ_loc p δ
  let T₀ := locTwistedCompactModCenter σ_loc δ
  let K_x : Subgroup G := ConjAct.toConjAct x • K
  let Z_tw : Subgroup G := locCenter w ⊓ H_tw
  let M : Subgroup G := Z_tw ⊔ (H_tw ⊓ K_x)
  let S_x : Subgroup G := H_tw ⊓ (ConjAct.toConjAct x • (locCenter w ⊔ K))
  have hN_reg : N.val.trace ^ 2 ≠ 4 * N.val.det :=
    regular_of_isLocalNormAt hw σ hw_fix hnorm hreg
  have hH_le : H_tw ≤ locCentralizer N := by
    intro t ht
    change t⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc t = δ at ht
    change t⁻¹ * N * t = N
    have hconj := unram_locTwistedNorm_conj σ_loc p t δ
    rw [ht, locMap_sigma_pow_eq_one σ hσ_ord hw_fix] at hconj
    have hid : Matrix.GeneralLinearGroup.map (1 : New.LocField w →+* New.LocField w) t = t := by
      ext i j; rfl
    rw [hid] at hconj
    exact hconj.symm
  have hH_closed : IsClosed (H_tw : Set G) := by
    have hf : Continuous fun t : G ↦ t⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc t :=
      (continuous_inv.mul continuous_const).mul
        (continuous_gl_map (New.continuous_locMap σ.toRingHom hw_fix))
    exact isClosed_singleton.preimage hf
  obtain ⟨T₁_ord, hT₁_ord_set, hT₁_ord_comp, ⟨U, hU_open, hU_eq⟩, _⟩ :=
    localSupportAux_compactModCenter_open_compact N hN_reg
  let T₁_tw : Subgroup G := T₁_ord ⊓ H_tw
  have hT₁_tw_set : (T₁_tw : Set G) =
      {t ∈ H_tw | Valued.v t.val.trace ≤ 1 ∧ Valued.v t.val.det = 1} := by
    ext t
    simp only [T₁_tw, Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨ht1, ht2⟩
      have ht_ord : t ∈ (T₁_ord : Set G) := ht1
      rw [hT₁_ord_set] at ht_ord
      exact ⟨ht2, ht_ord.2⟩
    · rintro ⟨ht2, htr, hdet⟩
      refine ⟨?_, ht2⟩
      change t ∈ (T₁_ord : Set G)
      rw [hT₁_ord_set]
      exact ⟨hH_le ht2, htr, hdet⟩
  have hT₁_tw_comp : IsCompact (T₁_tw : Set G) := hT₁_ord_comp.inter_right hH_closed
  have hT₁_tw_open : ∃ U' : Set G, IsOpen U' ∧ (T₁_tw : Set G) = U' ∩ (H_tw : Set G) := by
    refine ⟨U, hU_open, ?_⟩
    rw [show (T₁_tw : Set G) = (T₁_ord : Set G) ∩ (H_tw : Set G) from rfl, hU_eq, Set.inter_assoc,
      Set.inter_eq_right.mpr hH_le]
  have hT₀_eq : T₀ = Z_tw ⊔ T₁_tw := by
    dsimp only [T₀, locTwistedCompactModCenter, Z_tw]
    rw [← hT₁_tw_set, Subgroup.closure_eq]
  have hKx_cont : Continuous (fun g : G ↦ x * g * x⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hKx_eq : (K_x : Set G) = (fun g : G ↦ x * g * x⁻¹) '' (K : Set G) := by
    ext g
    simp only [K_x, SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, Set.mem_image]
    constructor
    · intro hg
      refine ⟨x⁻¹ * g * x, hg, by group⟩
    · rintro ⟨k, hk, rfl⟩
      simpa [mul_assoc] using hk
  have hKx_open : IsOpen (K_x : Set G) := by
    have hpre : (K_x : Set G) = (fun g : G ↦ x⁻¹ * g * x) ⁻¹' (K : Set G) := by
      ext g
      change g ∈ K_x ↔ x⁻¹ * g * x ∈ K
      simp only [K_x, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, inv_inv]
    rw [hpre]
    exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hKx_comp : IsCompact (K_x : Set G) := by
    rw [hKx_eq]; exact hK_comp.image hKx_cont
  have hZ_cent : ∀ z ∈ Z_tw, ∀ h ∈ H_tw, z * h = h * z := by
    rintro z ⟨⟨c, rfl⟩, _⟩ h _
    exact Matrix.GeneralLinearGroup.scalar_commute c h
  have hcomm_M : 0 < T₀.relIndex M ∧ 0 < M.relIndex T₀ := by
    rw [hT₀_eq]
    exact localSupportAux_commensurable_sup_central inf_le_right hZ_cent inf_le_right inf_le_left
      hT₁_tw_comp (hKx_comp.inter_left hH_closed) hT₁_tw_open ⟨K_x, hKx_open, Set.inter_comm _ _⟩
  have hKx_sup_eq : ConjAct.toConjAct x • (locCenter w ⊔ K) = locCenter w ⊔ K_x := by
    ext g
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, mem_locCenter_sup_iff]
    constructor
    · rintro ⟨z, k, hk, hgk⟩
      refine ⟨z, x * k * x⁻¹, ?_, ?_⟩
      · change x * k * x⁻¹ ∈ (K_x : Set G)
        rw [hKx_eq]; exact ⟨k, hk, rfl⟩
      · calc g = x * (x⁻¹ * g * (x⁻¹)⁻¹) * x⁻¹ := by group
          _ = x * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k) * x⁻¹ := by rw [hgk]
          _ = (x * Matrix.GeneralLinearGroup.scalar (Fin 2) z) * k * x⁻¹ := by simp only [mul_assoc]
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) z * x) * k * x⁻¹ := by
                rw [Matrix.GeneralLinearGroup.scalar_commute]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) z * (x * k * x⁻¹) := by group
    · rintro ⟨z, k, hk, rfl⟩
      change k ∈ (K_x : Set G) at hk
      rw [hKx_eq] at hk
      obtain ⟨k₀, hk₀, rfl⟩ := hk
      refine ⟨z, k₀, hk₀, ?_⟩
      calc x⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z * (x * k₀ * x⁻¹)) * (x⁻¹)⁻¹
          = (x⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) z) * (x * k₀ * x⁻¹) * x := by group
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) z * x⁻¹) * (x * k₀ * x⁻¹) * x := by
              rw [Matrix.GeneralLinearGroup.scalar_commute]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) z * k₀ := by group
  have hM_le_Sx : M ≤ S_x := by
    rw [show S_x = H_tw ⊓ (locCenter w ⊔ K_x) by rw [← hKx_sup_eq]]
    exact sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  have hM_rel_Sx : 0 < M.relIndex S_x := by
    obtain ⟨ϖ₀, hϖ₀_fix, hϖ₀_lt⟩ := exists_sigma_fixed_valued_lt_one hw σ hw_fix
    have hϖ₀_ne0 : Valued.v ϖ₀.val ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr ϖ₀.ne_zero
    have hm_lt : (Valued.v ϖ₀.val).log < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hϖ₀_ne0, WithZero.exp_zero]; exact hϖ₀_lt
    set e : ℕ := (-(Valued.v ϖ₀.val).log).toNat
    have he_pos : 0 < e := by omega
    have he_eq : Valued.v ϖ₀.val = WithZero.exp (-(e : ℤ)) := by
      rw [← WithZero.exp_log hϖ₀_ne0]; congr 1; omega
    have hϖ₀_zpow_mem : ∀ q : ℤ, Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q) ∈ Z_tw := by
      intro q
      refine ⟨⟨ϖ₀ ^ q, rfl⟩, ?_⟩
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q))⁻¹ * δ *
        Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q)) = δ
      have hmap_ϖ : Units.map σ_loc.toMonoidHom ϖ₀ = ϖ₀ := Units.ext hϖ₀_fix
      have hmap_sc : Matrix.GeneralLinearGroup.map σ_loc
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q)) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q) := by
        have h1 : Matrix.GeneralLinearGroup.map σ_loc
            (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ q)) =
            Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map σ_loc.toMonoidHom (ϖ₀ ^ q)) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
        rw [h1, map_zpow, hmap_ϖ]
      rw [hmap_sc, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute (ϖ₀ ^ q)⁻¹ δ,
        mul_assoc δ, ← map_mul, inv_mul_cancel, map_one, mul_one]
    let S_U : Set G := Matrix.GeneralLinearGroup.scalar (Fin 2) ''
      {u : (New.LocField w)ˣ | Valued.v u.val = 1}
    let C₀ : Set G := ⋃ r : Fin e,
      (fun y : G ↦ Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer w)⁻¹ ^ r.1) * y) ''
        (S_U * (K_x : Set G))
    have hC₀_comp : IsCompact C₀ := by
      refine isCompact_iUnion fun r ↦ ?_
      have hSU_comp : IsCompact S_U := (isCompact_locUnits w).image (continuous_gl_scalar w)
      exact (hSU_comp.mul hKx_comp).image (continuous_const.mul continuous_id)
    have hC₀_sub : C₀ ⊆ (locCenter w ⊔ K_x : Subgroup G) := by
      rintro c hc
      rw [Set.mem_iUnion] at hc
      obtain ⟨r, y, ⟨a, ⟨u, _, rfl⟩, k, hk, rfl⟩, rfl⟩ := hc
      dsimp only
      rw [← mul_assoc, ← map_mul]
      exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right hk)
    let C₁ : Set G := (H_tw : Set G) ∩ C₀
    have hC₁_comp : IsCompact C₁ := hC₀_comp.inter_left hH_closed
    let V : C₁ → Set G := fun c₀ ↦ (fun y : G ↦ c₀.1 * y) '' (K_x : Set G)
    have hV_open : ∀ c₀ : C₁, IsOpen (V c₀) := fun c₀ ↦
      (Homeomorph.mulLeft c₀.1).isOpen_image.mpr hKx_open
    have hC₁_cov : C₁ ⊆ ⋃ c₀ : C₁, V c₀ := fun c hc ↦
      Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨1, K_x.one_mem, by simp⟩⟩
    obtain ⟨t, ht⟩ := hC₁_comp.elim_finite_subcover V hV_open hC₁_cov
    have h_decomp : ∀ g ∈ S_x, ∃ q : ℤ, ∃ c ∈ C₁,
        g = Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ (-q)) * c := by
      intro g hg
      have hg_H : g ∈ H_tw := hg.1
      have hg_ZK : g ∈ locCenter w ⊔ K_x := hKx_sup_eq ▸ hg.2
      obtain ⟨z, k, hk, rfl⟩ := mem_locCenter_sup_iff.mp hg_ZK
      let kz : ℤ := (Valued.v z.val).log
      let q : ℤ := kz / (e : ℤ)
      let r_int : ℤ := kz % (e : ℤ)
      have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg kz (by positivity)
      have hr_lt : r_int < (e : ℤ) := Int.emod_lt_of_pos kz (by positivity)
      let r : ℕ := r_int.toNat
      have hr_lt_nat : r < e := by omega
      let u' : (New.LocField w)ˣ := (New.uniformizer w) ^ r * (ϖ₀ ^ q * z)
      have hu'_val : Valued.v u'.val = 1 := by
        have h1 : Valued.v z.val = WithZero.exp kz :=
          (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).mpr z.ne_zero)).symm
        have h_alg : (r : ℤ) * (-1) + (q * (-(e : ℤ)) + kz) = 0 := by
          have hdiv : (e : ℤ) * q + r_int = kz := Int.mul_ediv_add_emod kz (e : ℤ)
          change ((r_int.toNat : ℤ)) * (-1) + (q * (-(e : ℤ)) + kz) = 0
          rw [Int.toNat_of_nonneg hr_nonneg]
          linear_combination -hdiv
        simp only [u', Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
          Valuation.map_mul, map_pow, map_zpow₀, New.v_uniformizer, he_eq, h1,
          ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
        congr 1
      have hz_eq : z = ϖ₀ ^ (-q) * ((New.uniformizer w)⁻¹ ^ r * u') := by
        simp only [u']; group
      refine ⟨q, Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer w)⁻¹ ^ r) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u' * k), ⟨?_, ?_⟩, ?_⟩
      · have hinv_mem : (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ (-q)))⁻¹ ∈ H_tw :=
          H_tw.inv_mem (hϖ₀_zpow_mem (-q)).2
        have hprod := H_tw.mul_mem hinv_mem hg_H
        have h_eq : (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ (-q)))⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k) =
            Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer w)⁻¹ ^ r) *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) u' * k) := by
          rw [hz_eq, map_mul, map_mul]; group
        exact h_eq ▸ hprod
      · refine Set.mem_iUnion.mpr ⟨⟨r, hr_lt_nat⟩,
          Matrix.GeneralLinearGroup.scalar (Fin 2) u' * k,
          Set.mul_mem_mul ⟨u', hu'_val, rfl⟩ hk, rfl⟩
      · rw [hz_eq, map_mul, map_mul, mul_assoc, mul_assoc]
    have h_surj : Function.Surjective (fun c₀ : t ↦
        (QuotientGroup.mk
          (⟨c₀.1.1, c₀.1.2.1, hKx_sup_eq ▸ hC₀_sub c₀.1.2.2⟩ : S_x) :
            S_x ⧸ M.subgroupOf S_x)) := by
      intro qbar
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective qbar
      obtain ⟨q, c, hc, rfl⟩ := h_decomp g hg
      obtain ⟨c₀, hc₀t, k', hk', hcc₀⟩ := Set.mem_iUnion₂.mp (ht hc)
      have hk'_H : k' ∈ H_tw := by
        rw [show k' = c₀.1⁻¹ * c by rw [← hcc₀]; group]
        exact H_tw.mul_mem (H_tw.inv_mem c₀.2.1) hc.1
      have hc₀_S : c₀.1 ∈ S_x := ⟨c₀.2.1, hKx_sup_eq ▸ hC₀_sub c₀.2.2⟩
      refine ⟨⟨c₀, hc₀t⟩, QuotientGroup.eq.mpr ?_⟩
      change c₀.1⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ₀ ^ (-q)) * c) ∈ M
      rw [← hcc₀, ← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute (ϖ₀ ^ (-q)) c₀.1⁻¹,
        mul_assoc]
      dsimp only
      rw [inv_mul_cancel_left]
      exact M.mul_mem (Subgroup.mem_sup_left (hϖ₀_zpow_mem (-q)))
        (Subgroup.mem_sup_right ⟨hk'_H, hk'⟩)
    have : Finite (S_x ⧸ M.subgroupOf S_x) := Finite.of_surjective _ h_surj
    have : (M.subgroupOf S_x).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.index_ne_zero_of_finite.bot_lt
  have h1 : 0 < T₀.relIndex S_x := by
    have hinf_pos : 0 < (T₀ ⊓ M).relIndex S_x := by
      let A : Subgroup S_x := (T₀ ⊓ M).subgroupOf S_x
      let B : Subgroup S_x := M.subgroupOf S_x
      have hidx : A.relIndex B * B.index = A.index :=
        Subgroup.relIndex_mul_index (fun t ht ↦ ht.2)
      have : (T₀.subgroupOf M).FiniteIndex := ⟨hcomm_M.1.ne'⟩
      have : Finite (M ⧸ T₀.subgroupOf M) := Subgroup.finite_quotient_of_finiteIndex
      let φ : M →* B := (Subgroup.subgroupOfEquivOfLe hM_le_Sx).symm.toMonoidHom
      have h_surj_q : Function.Surjective (fun q : M ⧸ T₀.subgroupOf M ↦
          Quotient.liftOn q (fun m ↦ (QuotientGroup.mk (φ m) : B ⧸ A.subgroupOf B))
            (fun m₁ m₂ h ↦ QuotientGroup.eq.mpr (by
              have h' : m₁⁻¹ * m₂ ∈ T₀.subgroupOf M := QuotientGroup.eq.mp (Quotient.sound h)
              change (φ m₁)⁻¹ * φ m₂ ∈ A.subgroupOf B
              rw [← map_inv, ← map_mul]; exact ⟨h', (m₁⁻¹ * m₂).2⟩))) := by
        intro qbar
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qbar
        obtain ⟨m, rfl⟩ := (Subgroup.subgroupOfEquivOfLe hM_le_Sx).symm.surjective b
        exact ⟨QuotientGroup.mk m, rfl⟩
      have : Finite (B ⧸ A.subgroupOf B) := Finite.of_surjective _ h_surj_q
      have : (A.subgroupOf B).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      change 0 < A.index; rw [← hidx]
      exact Nat.mul_pos Subgroup.index_ne_zero_of_finite.bot_lt hM_rel_Sx
    exact Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_of_le_left S_x inf_le_left) hinf_pos
  exact ⟨h1, Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_of_le_left T₀ hM_le_Sx) hcomm_M.2⟩

end LocalSupportTwistedComm
end Lib.HilbertGalois.BaseChange
