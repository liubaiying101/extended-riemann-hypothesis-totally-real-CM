module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Finiteness of local centralizer quotients (elliptic case)

Provides:
- `finite_quot_inf_of_compact_open`: commensurability `Finite (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁)`,
- `finite_locCent_quot_tree_elliptic`: `Finite (T_loc ⧸ (Z_loc ⊔ U))` for `v₀`-elliptic `γ ∈ GL₂(F_{v₀})`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma isClosed_val_eq_one (v₀ : New.FinPlace F) :
    IsClosed {y : New.LocField v₀ | Valued.v y = 1} := by
  have hLocInt_cpt : IsCompact (New.LocInt v₀ : Set (New.LocField v₀)) :=
    isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)
  have hsub : {y : New.LocField v₀ | Valued.v y = 1} =
      (New.LocInt v₀ : Set (New.LocField v₀)) \ {y : New.LocField v₀ | Valued.v y < 1} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, New.mem_LocInt, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [hsub]
  refine hLocInt_cpt.isClosed.sdiff ?_
  have hopen : IsOpen {y : New.LocField v₀ | Valued.v.restrict y < 1} := Valued.isOpen_ball (New.LocField v₀) 1
  convert hopen using 1; ext y
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, map_one]

/-- Compactness of a norm-1 ball in an anisotropic `n`-dimensional quadratic space over `LocField v₀`. -/
private lemma isBounded_of_anisotropic_sphere {v₀ : New.FinPlace F} {n : ℕ}
    (f : (Fin n → New.LocField v₀) → New.LocField v₀)
    (hf_cont : Continuous f)
    (hf_hom : ∀ (c : New.LocField v₀) (x : Fin n → New.LocField v₀), f (c • x) = c ^ 2 * f x)
    (hf_nz : ∀ x : Fin n → New.LocField v₀, x ≠ 0 → f x ≠ 0) :
    ∃ M : ℕ, ∀ x : Fin n → New.LocField v₀, Valued.v (f x) ≤ 1 →
      ∀ i : Fin n, Valued.v (x i) ≤ WithZero.exp (M : ℤ) := by
  let B : Set (Fin n → New.LocField v₀) := Set.pi Set.univ fun _ ↦ (New.LocInt v₀ : Set (New.LocField v₀))
  let S : Set (Fin n → New.LocField v₀) := B ∩ {x | ∃ i : Fin n, Valued.v (x i) = 1}
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)
  have hS_closed : IsClosed {x : Fin n → New.LocField v₀ | ∃ i : Fin n, Valued.v (x i) = 1} := by
    have heq : {x : Fin n → New.LocField v₀ | ∃ i : Fin n, Valued.v (x i) = 1} =
        ⋃ i : Fin n, (fun x : Fin n → New.LocField v₀ ↦ x i) ⁻¹' {y : New.LocField v₀ | Valued.v y = 1} := by
      ext x; simp
    rw [heq]; exact isClosed_iUnion_of_finite fun i ↦ (isClosed_val_eq_one v₀).preimage (continuous_apply i)
  have hS_cpt : IsCompact S := hB_cpt.inter_right hS_closed
  have h0_not : (0 : New.LocField v₀) ∉ f '' S := by
    rintro ⟨x, ⟨_, i, hi⟩, hfx⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, Pi.zero_apply, map_zero] at hi; exact zero_ne_one hi
    exact hf_nz x hx0 hfx
  have hnhds : (f '' S)ᶜ ∈ nhds (0 : New.LocField v₀) :=
    (hS_cpt.image hf_cont).isClosed.isOpen_compl.mem_nhds h0_not
  obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero (New.LocField v₀) _).mem_iff.mp hnhds
  have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 :=
    (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
  let k : ℤ := WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
  let M : ℕ := (-k).toNat + 1
  refine ⟨M, fun x hfx i ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ (fun r ↦ Valued.v (x r)) hne
    have hxj0 : x j ≠ 0 := fun h0 ↦ hx0 (funext fun r ↦ Valued.v.zero_iff.mp
      (le_antisymm ((hj_max r (Finset.mem_univ r)).trans (by simp [h0])) zero_le))
    let y : Fin n → New.LocField v₀ := (x j)⁻¹ • x
    have hyS : y ∈ S := by
      refine ⟨fun r _ ↦ ?_, j, ?_⟩
      · change Valued.v ((x j)⁻¹ * x r) ≤ 1
        rw [map_mul, map_inv₀]
        exact (mul_le_mul_of_nonneg_left (hj_max r (Finset.mem_univ r)) zero_le).trans_eq
          (inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr hxj0))
      · change Valued.v ((x j)⁻¹ * x j) = 1; rw [inv_mul_cancel₀ hxj0, map_one]
    have hfy_ge : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≤ Valued.v (f y) := by
      by_contra! hlt
      have hmem : f y ∈ {z : New.LocField v₀ | Valued.v.restrict z < γ.val} :=
        (Valuation.restrict_lt_iff_lt_embedding Valued.v).mpr hlt
      exact hγ hmem ⟨y, hyS, rfl⟩
    have hfy_eq : Valued.v (f y) = (Valued.v (x j))⁻¹ ^ 2 * Valued.v (f x) := by
      simp [y, hf_hom, map_mul, map_pow, map_inv₀]
    have hsq_le : Valued.v (x j) ^ 2 ≤ (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)⁻¹ := by
      have h1 : MonoidWithZeroHom.ValueGroup₀.embedding γ.val * Valued.v (x j) ^ 2 ≤ 1 := by
        calc MonoidWithZeroHom.ValueGroup₀.embedding γ.val * Valued.v (x j) ^ 2
            ≤ Valued.v (f y) * Valued.v (x j) ^ 2 := mul_le_mul_of_nonneg_right hfy_ge zero_le
          _ = Valued.v (f x) := by
              rw [hfy_eq, mul_comm ((Valued.v (x j))⁻¹ ^ 2), mul_assoc, ← mul_pow,
                inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr hxj0), one_pow, mul_one]
          _ ≤ 1 := hfx
      calc Valued.v (x j) ^ 2 = (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)⁻¹ *
            (MonoidWithZeroHom.ValueGroup₀.embedding γ.val * Valued.v (x j) ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul]
        _ ≤ (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 zero_le
        _ = (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)⁻¹ := mul_one _
    have hxj_le : Valued.v (x j) ≤ WithZero.exp (M : ℤ) := by
      by_contra! hgt
      have h1 : WithZero.exp (2 * (M : ℤ)) < Valued.v (x j) ^ 2 := by
        rw [sq, show (2 * (M : ℤ)) = (M : ℤ) + (M : ℤ) by ring, WithZero.exp_add]
        exact (mul_lt_mul_of_pos_right hgt WithZero.exp_pos).trans
          (mul_lt_mul_of_pos_left hgt (WithZero.exp_pos.trans hgt))
      have h2 : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)⁻¹ = WithZero.exp (-k) := by
        rw [← WithZero.exp_log hγ_ne, ← WithZero.exp_neg]
      rw [h2] at hsq_le
      have h3 : WithZero.exp (2 * (M : ℤ)) < WithZero.exp (-k) := h1.trans_le hsq_le
      rw [WithZero.exp_lt_exp] at h3; dsimp [M] at h3; omega
    exact (hj_max i (Finset.mem_univ i)).trans hxj_le

/-- Commensurability of open compact subgroups inside a topological group. -/
lemma finite_quot_inf_of_compact_open {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U₁ U₂ : Subgroup G) (hU₁_cpt : IsCompact (U₁ : Set G)) (hU₂_open : IsOpen (U₂ : Set G)) :
    Finite (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁) := by
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp hU₁_cpt
  have hopen : IsOpen (((U₁ ⊓ U₂).subgroupOf U₁ : Subgroup U₁) : Set U₁) := by
    have heq : (((U₁ ⊓ U₂).subgroupOf U₁ : Subgroup U₁) : Set U₁) = Subtype.val ⁻¹' (U₂ : Set G) := by
      ext ⟨x, hx⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    rw [heq]; exact hU₂_open.preimage (continuous_induced_dom (f := Subtype.val))
  exact Subgroup.quotient_finite_of_isOpen _ hopen

/-- For `v₀`-elliptic `γ ∈ GL₂(F_{v₀})`, `Z_γ ⧸ (Z_loc ⊔ U)` is finite for any open `U ≤ Z_γ`. -/
theorem finite_locCent_quot_tree_elliptic (v₀ : New.FinPlace F)
    {γ : GL (Fin 2) (New.LocField v₀)}
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ (Matrix.trace γ.val = r₁ + r₂ ∧ (γ.det : New.LocField v₀) = r₁ * r₂))
    (U : Subgroup (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))))
    (hU_open : IsOpen (U : Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))))) :
    let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))
    let Z_loc : Subgroup T_loc := (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf T_loc
    Finite (T_loc ⧸ (Z_loc ⊔ U)) := by
  intro T_loc Z_loc
  have hnc : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
    rintro ⟨c, hc⟩; refine hell c c ⟨?_, ?_⟩
    · rw [hc, Matrix.trace_fin_two]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hc, Matrix.det_fin_two]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
  let f : (Fin 2 → New.LocField v₀) → New.LocField v₀ := fun x ↦
    (x 0) ^ 2 + Matrix.trace γ.val * x 0 * x 1 + (γ.det : New.LocField v₀) * (x 1) ^ 2
  have hf_cont : Continuous f := by
    have h0 : Continuous fun x : Fin 2 → New.LocField v₀ ↦ x 0 := continuous_apply 0
    have h1 : Continuous fun x : Fin 2 → New.LocField v₀ ↦ x 1 := continuous_apply 1
    exact ((h0.pow 2).add ((continuous_const.mul h0).mul h1)).add (continuous_const.mul (h1.pow 2))
  have hf_hom : ∀ (c : New.LocField v₀) (x : Fin 2 → New.LocField v₀), f (c • x) = c ^ 2 * f x :=
    fun c x ↦ by dsimp [f]; ring
  have hf_nz : ∀ x : Fin 2 → New.LocField v₀, x ≠ 0 → f x ≠ 0 := fun x hx hfx ↦ by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by simpa [f, hx1] using hfx)
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    · let r := -(x 0 / x 1)
      refine hell r (Matrix.trace γ.val - r) ⟨by ring, ?_⟩
      have hdiv : f x / (x 1) ^ 2 = 0 := by rw [hfx, zero_div]
      have hpoly : r ^ 2 - Matrix.trace γ.val * r + (γ.det : New.LocField v₀) = 0 := by
        dsimp [r, f] at hdiv ⊢; field_simp [hx1] at hdiv ⊢; linear_combination hdiv
      linear_combination hpoly
  obtain ⟨M, hM⟩ := isBounded_of_anisotropic_sphere f hf_cont hf_hom hf_nz
  let T₁ : Subgroup T_loc :=
    { carrier := {t | Valued.v (t.1.det : New.LocField v₀) = 1}
      one_mem' := by
        change Valued.v ((1 : GL (Fin 2) (New.LocField v₀)).det : New.LocField v₀) = 1
        rw [map_one, Units.val_one, map_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change Valued.v ((a.1 * b.1).det : New.LocField v₀) = 1
        rw [map_mul, Units.val_mul, map_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change Valued.v ((a.1⁻¹).det : New.LocField v₀) = 1
        rw [map_inv, Units.val_inv_eq_inv_val]
        change Valued.v (a.1.det : New.LocField v₀)⁻¹ = 1
        rw [map_inv₀, ha, inv_one] }
  have hT₁_cpt : IsCompact (T₁ : Set T_loc) := by
    let ϖM : New.LocField v₀ := (New.uniformizer v₀ : New.LocField v₀)⁻¹ ^ M
    let B₂ : Set (Fin 2 → New.LocField v₀) := Set.pi Set.univ fun _ ↦
      (fun y : New.LocField v₀ ↦ ϖM * y) '' (New.LocInt v₀ : Set (New.LocField v₀))
    have hB₂_cpt : IsCompact B₂ := isCompact_univ_pi fun _ ↦
      (isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)).image (continuous_const.mul continuous_id)
    let ψ : (Fin 2 → New.LocField v₀) → Matrix (Fin 2) (Fin 2) (New.LocField v₀) := fun x ↦ x 0 • 1 + x 1 • γ.val
    have hψ_cont : Continuous ψ := continuous_matrix fun _ _ ↦
      ((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)
    let K_mat : Set (Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := ψ '' B₂
    have hK_cpt : IsCompact K_mat := hB₂_cpt.image hψ_cont
    have hsub_K : ∀ t : T_loc, t ∈ T₁ → t.1.val ∈ K_mat ∧ t.1.inv ∈ K_mat := by
      have hmem (t : T_loc) (ht : t ∈ T₁) : t.1.val ∈ K_mat := by
        obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc
          (congrArg Units.val (Subgroup.mem_centralizer_iff.mp t.2 γ rfl).symm)
        have hdet : (t.1.det : New.LocField v₀) = f ![a, b] := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, hab, Matrix.det_fin_two]
          simp only [f, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
            zero_add, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        have hbd := hM ![a, b] (by rw [← hdet]; exact le_of_eq ht)
        have hϖM_v : Valued.v ϖM = WithZero.exp (M : ℤ) := by
          simp only [ϖM, map_pow, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg,
            ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
        have hϖM_ne : ϖM ≠ 0 := pow_ne_zero _ (inv_ne_zero (New.uniformizer v₀).ne_zero)
        refine ⟨![a, b], fun i _ ↦ ?_, by
          change ![a, b] 0 • 1 + ![a, b] 1 • γ.val = t.1.val
          rw [hab]; rfl⟩
        refine ⟨(![a, b] i) / ϖM, ?_, mul_div_cancel₀ _ hϖM_ne⟩
        rw [SetLike.mem_coe, New.mem_LocInt, map_div₀, hϖM_v]
        exact div_le_one_of_le₀ (hbd i) zero_le
      exact fun t ht ↦ ⟨hmem t ht, hmem t⁻¹ (T₁.inv_mem ht)⟩
    have hT₁_closed : IsClosed (T₁ : Set T_loc) := by
      have hv_cont : Continuous fun t : T_loc ↦ t.1.val :=
        Units.continuous_val.comp (continuous_induced_dom (f := Subtype.val))
      have hM (i j : Fin 2) : Continuous fun t : T_loc ↦ t.1.val i j :=
        (continuous_apply j).comp ((continuous_apply i).comp hv_cont)
      have hdet_c : Continuous fun t : T_loc ↦ (t.1.det : New.LocField v₀) := by
        have heq : (fun t : T_loc ↦ (t.1.det : New.LocField v₀)) =
            fun t : T_loc ↦ t.1.val 0 0 * t.1.val 1 1 - t.1.val 0 1 * t.1.val 1 0 :=
          funext fun t ↦ (Matrix.GeneralLinearGroup.val_det_apply t.1).trans (Matrix.det_fin_two t.1.val)
        rw [heq]; exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
      exact (isClosed_val_eq_one v₀).preimage hdet_c
    have hK_prod : IsCompact ((Units.embedProduct (Matrix (Fin 2) (Fin 2) (New.LocField v₀))) ⁻¹'
        (K_mat ×ˢ (MulOpposite.op '' K_mat))) := by
      have hclosed : IsClosed (Set.range (Units.embedProduct (Matrix (Fin 2) (Fin 2) (New.LocField v₀)))) := by
        have : Set.range (Units.embedProduct (Matrix (Fin 2) (Fin 2) (New.LocField v₀))) =
            {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} := by
          ext ⟨a, b⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, Units.embedProduct_apply, Prod.mk.injEq]
          exact ⟨fun ⟨u, hu1, hu2⟩ ↦ by subst hu1; rw [← hu2]; exact ⟨u.val_inv, u.inv_val⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨a, b.unop, h1, h2⟩, rfl, MulOpposite.op_unop b⟩⟩
        rw [this]
        exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
          (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
      have heq_pre : (Units.embedProduct (Matrix (Fin 2) (Fin 2) (New.LocField v₀))) ⁻¹'
          (K_mat ×ˢ (MulOpposite.op '' K_mat)) =
          (Units.embedProduct _) ⁻¹' ((K_mat ×ˢ (MulOpposite.op '' K_mat)) ∩
            Set.range (Units.embedProduct _)) := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_range, exists_apply_eq_apply, and_true]
      rw [heq_pre]
      exact (Units.isInducing_embedProduct.isCompact_preimage_iff Set.inter_subset_right).mpr
        ((hK_cpt.prod (hK_cpt.image MulOpposite.continuous_op)).inter_right hclosed)
    have hT_closed : IsClosed (T_loc : Set (GL (Fin 2) (New.LocField v₀))) := by
      have : (T_loc : Set (GL (Fin 2) (New.LocField v₀))) = {g | g * γ = γ * g} := by
        ext g; simp [T_loc, Subgroup.mem_centralizer_iff, eq_comm]
      rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have hsub : Subtype.val '' (T₁ : Set T_loc) ⊆
        (Units.embedProduct _) ⁻¹' (K_mat ×ˢ (MulOpposite.op '' K_mat)) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hsub_K t ht).1, t.1.inv, (hsub_K t ht).2, rfl⟩
    have himg_cpt : IsCompact (Subtype.val '' (T₁ : Set T_loc)) :=
      hK_prod.of_isClosed_subset (hT_closed.isClosedMap_subtypeVal _ hT₁_closed) hsub
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr himg_cpt
  have _ : Finite (T₁ ⧸ (T₁ ⊓ U).subgroupOf T₁) := finite_quot_inf_of_compact_open T₁ U hT₁_cpt hU_open
  let _ : CommGroup T_loc := matCentralizerCommGroup hnc
  let v_det : T_loc →* Multiplicative ℤ :=
    { toFun t := WithZero.unzero (Valued.v.ne_zero_iff.mpr t.1.det.ne_zero)
      map_one' := WithZero.coe_injective (by
        rw [WithZero.coe_unzero, WithZero.coe_one]
        change Valued.v ((1 : GL (Fin 2) (New.LocField v₀)).det : New.LocField v₀) = 1
        rw [map_one, Units.val_one, map_one])
      map_mul' a b := WithZero.coe_injective (by
        simp only [WithZero.coe_mul, WithZero.coe_unzero, Subgroup.coe_mul, map_mul, Units.val_mul]) }
  have hker : v_det.ker = T₁ := by
    ext t; simp only [MonoidHom.mem_ker, v_det, MonoidHom.coe_mk, OneHom.coe_mk, T₁, Subgroup.mem_mk]
    constructor
    · intro h; have := congrArg WithZero.coe h; simpa using this
    · intro h; apply WithZero.coe_injective; simpa using h
  let φ : T_loc →* Multiplicative (ZMod 2) :=
    { toFun t := Multiplicative.ofAdd ((Multiplicative.toAdd (v_det t) : ℤ) : ZMod 2)
      map_one' := by simp [map_one]
      map_mul' a b := by rw [map_mul, toAdd_mul, Int.cast_add, ofAdd_add] }
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ T₁)) := by
    let p2 : T_loc ⧸ (Z_loc ⊔ T₁) → Multiplicative (ZMod 2) := QuotientGroup.lift (Z_loc ⊔ T₁) φ (sup_le
      (fun z hz ↦ by
        obtain ⟨c, hc⟩ : ∃ c : (New.LocField v₀)ˣ, z.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
          have hcm := Subgroup.mem_center_iff.mp hz
          let u₁ : GL (Fin 2) (New.LocField v₀) := Matrix.GeneralLinearGroup.mk'' !![1, 1; 0, 1]
            (by rw [Matrix.det_fin_two]; norm_num)
          let u₂ : GL (Fin 2) (New.LocField v₀) := Matrix.GeneralLinearGroup.mk'' !![1, 0; 1, 1]
            (by rw [Matrix.det_fin_two]; norm_num)
          have h1 := congrArg (fun g : GL (Fin 2) (New.LocField v₀) ↦ g.val) (hcm u₁)
          have h2 := congrArg (fun g : GL (Fin 2) (New.LocField v₀) ↦ g.val) (hcm u₂)
          have h01 := congrFun (congrFun h1 0) 1
          have h10 := congrFun (congrFun h2 0) 0
          have h10' := congrFun (congrFun h1 0) 0
          have h10'_eq : 1 * z.1.val 0 0 + 1 * z.1.val 1 0 = z.1.val 0 0 * 1 + z.1.val 0 1 * 0 := by
            simpa only [Units.val_mul, Subgroup.coe_subtype, Matrix.mul_apply, Fin.sum_univ_two,
              show u₁.val 0 0 = 1 from rfl, show u₁.val 0 1 = 1 from rfl,
              show u₁.val 1 0 = 0 from rfl, show u₁.val 1 1 = 1 from rfl] using h10'
          have h01_eq' : 1 * z.1.val 0 1 + 1 * z.1.val 1 1 = z.1.val 0 0 * 1 + z.1.val 0 1 * 1 := by
            simpa only [Units.val_mul, Subgroup.coe_subtype, Matrix.mul_apply, Fin.sum_univ_two,
              show u₁.val 0 0 = 1 from rfl, show u₁.val 0 1 = 1 from rfl,
              show u₁.val 1 0 = 0 from rfl, show u₁.val 1 1 = 1 from rfl] using h01
          have h10_eq' : 1 * z.1.val 0 0 + 0 * z.1.val 1 0 = z.1.val 0 0 * 1 + z.1.val 0 1 * 1 := by
            simpa only [Units.val_mul, Subgroup.coe_subtype, Matrix.mul_apply, Fin.sum_univ_two,
              show u₂.val 0 0 = 1 from rfl, show u₂.val 0 1 = 0 from rfl,
              show u₂.val 1 0 = 1 from rfl, show u₂.val 1 1 = 1 from rfl] using h10
          have h10_eq : z.1.val 1 0 = 0 := by linear_combination h10'_eq
          have h01_eq : z.1.val 0 0 = z.1.val 1 1 := by linear_combination -h01_eq'
          have h01_z : z.1.val 0 1 = 0 := by linear_combination -h10_eq'
          have h00_ne : z.1.val 0 0 ≠ 0 := fun h0 ↦ z.1.det.ne_zero (by
            rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0, zero_mul, h10_eq, mul_zero, sub_self])
          refine ⟨Units.mk0 (z.1.val 0 0) h00_ne, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
          fin_cases i <;> fin_cases j <;>
            (first | rfl | exact h01_z | exact h10_eq | exact h01_eq.symm)
        have hdet : (z.1.det : New.LocField v₀) = (c : New.LocField v₀) ^ 2 := by
          rw [hc, Matrix.GeneralLinearGroup.det_scalar]; simp only [Fintype.card_fin, Units.val_pow_eq_pow_val]
        have hlog : Multiplicative.toAdd (v_det z) = 2 * WithZero.log (Valued.v (c : New.LocField v₀)) := by
          have h1 : WithZero.exp (Multiplicative.toAdd (v_det z)) =
              WithZero.exp (2 * WithZero.log (Valued.v (c : New.LocField v₀))) := by
            have hvz : WithZero.exp (Multiplicative.toAdd (v_det z)) = Valued.v (z.1.det : New.LocField v₀) :=
              WithZero.coe_unzero _
            rw [hvz, hdet, map_pow, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr c.ne_zero),
              ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, WithZero.log_exp]
          exact WithZero.exp_injective h1
        change Multiplicative.ofAdd ((Multiplicative.toAdd (v_det z) : ℤ) : ZMod 2) = 1
        rw [hlog, Int.cast_mul, Int.cast_ofNat]
        change Multiplicative.ofAdd ((0 : ZMod 2) * _) = 1; rw [zero_mul]; rfl)
      (fun t ht ↦ by
        rw [← hker, MonoidHom.mem_ker] at ht
        change Multiplicative.ofAdd ((Multiplicative.toAdd (v_det t) : ℤ) : ZMod 2) = 1
        rw [ht]; simp))
    refine Finite.of_injective p2 fun a b hab ↦ ?_
    induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    have hφ : φ (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one]; exact hab
    have hφ' : ((Multiplicative.toAdd (v_det (x⁻¹ * y)) : ℤ) : ZMod 2) = 0 :=
      Multiplicative.ofAdd.injective hφ
    have h2dvd : (2 : ℤ) ∣ Multiplicative.toAdd (v_det (x⁻¹ * y)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hφ'
    obtain ⟨m, hm⟩ := h2dvd
    let c : (New.LocField v₀)ˣ := (New.uniformizer v₀) ^ (-m)
    let z : T_loc := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c,
      Subgroup.mem_centralizer_iff.mpr fun g _ ↦ Units.ext (by
        rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
        exact (Algebra.commutes (c : New.LocField v₀) g.val).symm)⟩
    have hz : z ∈ Z_loc := Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
      change g.val * (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val =
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val * g.val
      rw [Matrix.GeneralLinearGroup.coe_scalar]
      exact (Algebra.commutes (c : New.LocField v₀) g.val).symm)
    have ht1 : z⁻¹ * (x⁻¹ * y) ∈ T₁ := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
      apply WithZero.coe_injective
      rw [WithZero.coe_mul, WithZero.coe_inv, WithZero.coe_one]
      simp only [v_det, MonoidHom.coe_mk, OneHom.coe_mk, WithZero.coe_unzero]
      have hzv : Valued.v (z.1.det : New.LocField v₀) = WithZero.exp (2 * m) := by
        have hzd : (z.1.det : New.LocField v₀) = (c : New.LocField v₀) ^ 2 := by
          change ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : New.LocField v₀) = _
          rw [Matrix.GeneralLinearGroup.det_scalar]; simp only [Fintype.card_fin, Units.val_pow_eq_pow_val]
        rw [hzd, map_pow, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer,
          ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Int.cast_id]
        congr 1; ring
      have hxyv : Valued.v ((x⁻¹ * y).1.det : New.LocField v₀) = WithZero.exp (2 * m) := by
        rw [← hm]; exact (WithZero.coe_unzero _).symm
      rw [hzv, hxyv, inv_mul_cancel₀ WithZero.exp_ne_zero]
    exact QuotientGroup.eq.mpr (by rw [show x⁻¹ * y = z * (z⁻¹ * (x⁻¹ * y)) by group]
                                   exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right ht1))
  let map1 : (T_loc ⧸ (Z_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)) ×
      ((Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) := fun q ↦
    let q1 : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U) := QuotientGroup.map (Z_loc ⊔ U) (Z_loc ⊔ T₁ ⊔ U)
      (MonoidHom.id T_loc) (sup_le (le_sup_left.trans le_sup_left) le_sup_right) q
    let hd : q1.out⁻¹ * q.out ∈ Z_loc ⊔ T₁ ⊔ U := QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' q1).trans (congrArg (QuotientGroup.map (Z_loc ⊔ U) (Z_loc ⊔ T₁ ⊔ U)
        (MonoidHom.id T_loc) (sup_le (le_sup_left.trans le_sup_left) le_sup_right)) (QuotientGroup.out_eq' q)).symm)
    (q1, QuotientGroup.mk ⟨_, hd⟩)
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)) :=
    Finite.of_surjective (QuotientGroup.map (Z_loc ⊔ T₁) (Z_loc ⊔ T₁ ⊔ U) (MonoidHom.id T_loc) le_sup_left)
      fun q ↦ by induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
  have _ : Finite ((Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) := by
    let π2 : T₁ →* (Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U) :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion (le_sup_right.trans le_sup_left))
    have hsurj : Function.Surjective π2 := fun q ↦ by
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨y, hy, u, hu, hyu⟩ := Subgroup.mem_sup.mp x.2
      obtain ⟨z, hz, t, ht, rfl⟩ := Subgroup.mem_sup.mp hy
      refine ⟨⟨t, ht⟩, QuotientGroup.eq.mpr ?_⟩
      change t⁻¹ * x.1 ∈ Z_loc ⊔ U
      rw [show t⁻¹ * x.1 = z * u by rw [← hyu, mul_comm z t, mul_assoc, inv_mul_cancel_left]]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hu)
    have hker2 : (T₁ ⊓ U).subgroupOf T₁ ≤ π2.ker := fun t ht ↦ by
      change (QuotientGroup.mk (Subgroup.inclusion (le_sup_right.trans le_sup_left) t) :
        (Z_loc ⊔ T₁ ⊔ U : Subgroup T_loc) ⧸ (Z_loc ⊔ U).subgroupOf (Z_loc ⊔ T₁ ⊔ U)) = 1
      rw [QuotientGroup.eq_one_iff]; exact Subgroup.mem_sup_right ht.2
    exact Finite.of_surjective (QuotientGroup.lift _ π2 hker2) fun q ↦
      let ⟨t, ht⟩ := hsurj q; ⟨QuotientGroup.mk t, ht⟩
  refine Finite.of_injective map1 fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [map1] at h1 h2
  change ((_ : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)).out⁻¹ * a.out)⁻¹ * ((_ : T_loc ⧸ (Z_loc ⊔ T₁ ⊔ U)).out⁻¹ * b.out) ∈
    Z_loc ⊔ U at h2
  rw [h1] at h2
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  simpa [mul_assoc] using h2

end Lib.HilbertGalois.SJL
