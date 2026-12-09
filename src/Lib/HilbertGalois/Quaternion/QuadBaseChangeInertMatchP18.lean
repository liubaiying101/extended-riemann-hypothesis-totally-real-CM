module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP12
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP16
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP17
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma split_TO_diag_eval {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (αu βu : (New.LocField (w.below F))ˣ) (γ₁ γ₂ : (New.LocField w)ˣ)
    (a₀ b₀ : ℤ) (hne : αu.1 ≠ βu.1)
    (hvγ₁ : Valued.v γ₁.1 = WithZero.exp (-a₀))
    (hvγ₂ : Valued.v γ₂.1 = WithZero.exp (-b₀))
    (hsum : a₀ + b₀ = (m : ℤ))
    (hγ₁_norm : γ₁ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₁ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom αu)
    (hγ₂_norm : γ₂ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₂ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom βu) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let γ₀ := diagGL2 γ₁ γ₂
    {x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _) |
      I_fn w m (x.out⁻¹ * γ₀ * σ_loc x.out) ≠ 0}.Finite ∧
    (∑' x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _),
      I_fn w m (x.out⁻¹ * γ₀ * σ_loc x.out)) =
      if min a₀ b₀ < 0 then 0 else (v.q : ℂ) ^ (-(Valued.v (αu.1 - βu.1)).log).natAbs := by
  intro v ι σ_loc K_w ϖ_w γ₀
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hϖ_w : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer v]
  let Z₀ := twistedCent σ_loc γ₀
  have hZ₀_eq : Z₀ = (diagSubgroup (New.LocField v)).map ι_GL :=
    twistedCent_diagGL2 hd h2 hσ hwσ (fun h ↦ hne (congrArg Units.val h)) hγ₁_norm hγ₂_norm
  have hΛw_le : diagLattice ϖ_w ≤ Z₀ := by
    rintro _ ⟨a, b, rfl⟩
    rw [hZ₀_eq]
    refine ⟨diagGL2 ((New.uniformizer v) ^ a) ((New.uniformizer v) ^ b),
      (diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [show ι_GL (diagGL2 _ _) = Matrix.GeneralLinearGroup.map ι (diagGL2 _ _) from rfl,
      map_diagGL2, map_zpow, map_zpow]
  let f_w (g : GL (Fin 2) (New.LocField w)) : ℂ := I_fn w m (g⁻¹ * γ₀ * σ_loc g)
  have hf_w_inv : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Z₀ K_w a = DoubleCoset.mk Z₀ K_w b → f_w a = f_w b := by
    intro a b hab
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hz' : z * γ₀ * (σ_loc z)⁻¹ = γ₀ := hz
    have hσk : σ_loc k ∈ K_w := by
      have hk_int := (mem_intGL_iff_det_fin2 w k).mp hk
      rw [mem_intGL_iff_det_fin2]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (σ (k.1 i j)) ≤ 1
        rw [v_locSigma F hwσ]; exact hk_int.1 i j
      · have hdk : (σ_loc k).1.det = σ k.1.det := by simp [σ_loc, σ, Matrix.det_fin_two]
        rw [hdk, v_locSigma F hwσ]; exact hk_int.2
    have heq : (z * a * k)⁻¹ * γ₀ * σ_loc (z * a * k) =
        k⁻¹ * (a⁻¹ * γ₀ * σ_loc a) * σ_loc k := by
      rw [map_mul, map_mul]
      calc (z * a * k)⁻¹ * γ₀ * (σ_loc z * σ_loc a * σ_loc k)
          = k⁻¹ * a⁻¹ * (z⁻¹ * γ₀ * σ_loc z) * σ_loc a * σ_loc k := by simp only [mul_inv_rev, mul_assoc]
        _ = k⁻¹ * a⁻¹ * (z⁻¹ * (z * γ₀ * (σ_loc z)⁻¹) * σ_loc z) * σ_loc a * σ_loc k := by rw [hz']
        _ = k⁻¹ * (a⁻¹ * γ₀ * σ_loc a) * σ_loc k := by group
    dsimp only [f_w]
    rw [heq, I_fn_biInv w m (K_w.inv_mem hk) hσk]
  have hΛw_eval (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
      f_w ((diagDoubleCosetEquiv w ϖ_w hϖ_w q).out) = f_w (uMat q.out) := by
    refine hf_w_inv _ _ (DoubleCoset.eq.mpr ?_)
    have hmk : DoubleCoset.mk (diagLattice ϖ_w) K_w (diagDoubleCosetEquiv w ϖ_w hϖ_w q).out =
        DoubleCoset.mk (diagLattice ϖ_w) K_w (uMat q.out) := Quotient.out_eq _
    obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp hmk
    exact ⟨l, hΛw_le hl, k, hk, heq⟩
  let k₀ : ℤ := min a₀ b₀
  by_cases hk₀ : k₀ < 0
  · have hf0 (x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _)) : f_w x.out = 0 := by
      let q := (diagDoubleCosetEquiv w ϖ_w hϖ_w).symm x
      have hx : x = diagDoubleCosetEquiv w ϖ_w hϖ_w q := ((diagDoubleCosetEquiv w ϖ_w hϖ_w).apply_symm_apply x).symm
      rw [hx, hΛw_eval]
      dsimp only [f_w, I_fn]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨h_int, _⟩
      have h01_val : ((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1 =
          !![γ₁.1, γ₁.1 * σ q.out - γ₂.1 * q.out; 0, γ₂.1] := by
        rw [show σ_loc (uMat q.out) = Matrix.GeneralLinearGroup.map σ (uMat q.out) from rfl, map_uMat]
        exact uMat_inv_diag_mul γ₁ γ₂ q.out (σ q.out)
      have h00_le : Valued.v γ₁.1 ≤ 1 := by
        have h := h_int 0 0
        change Valued.v (((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1 0 0) ≤ 1 at h
        rwa [h01_val] at h
      have h11_le : Valued.v γ₂.1 ≤ 1 := by
        have h := h_int 1 1
        change Valued.v (((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1 1 1) ≤ 1 at h
        rwa [h01_val] at h
      rw [hvγ₁, ← WithZero.exp_zero, WithZero.exp_le_exp] at h00_le
      rw [hvγ₂, ← WithZero.exp_zero, WithZero.exp_le_exp] at h11_le
      omega
    refine ⟨Set.finite_empty.subset fun x hx ↦ hx (hf0 x), ?_⟩
    simp only [k₀] at hk₀
    rw [tsum_congr fun x ↦ hf0 x, tsum_zero, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
  · have hk₀_ge : 0 ≤ k₀ := le_of_not_gt hk₀
    have ha₀_ge : 0 ≤ a₀ := le_trans hk₀_ge (min_le_left _ _)
    have hb₀_ge : 0 ≤ b₀ := le_trans hk₀_ge (min_le_right _ _)
    have hγ₁_le : Valued.v γ₁.1 ≤ 1 := by rw [hvγ₁, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hγ₂_le : Valued.v γ₂.1 ≤ 1 := by rw [hvγ₂, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hker := card_split_twisted_ker hd h2 hσ hwσ hinert hne hγ₁_le hγ₂_le
      (congrArg Units.val hγ₁_norm)
      (congrArg Units.val hγ₂_norm)
    let S_ker : Set (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :=
      {q | Valued.v (γ₁.1 * σ q.out - γ₂.1 * q.out) ≤ 1}
    have hfw_uMat (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
        f_w (uMat q.out) = if q ∈ S_ker then 1 else 0 := by
      have h01_val : ((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1 =
          !![γ₁.1, γ₁.1 * σ q.out - γ₂.1 * q.out; 0, γ₂.1] := by
        rw [show σ_loc (uMat q.out) = Matrix.GeneralLinearGroup.map σ (uMat q.out) from rfl, map_uMat]
        exact uMat_inv_diag_mul γ₁ γ₂ q.out (σ q.out)
      have hdet_ok : Valued.v ((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1.det =
          WithZero.exp (-(m : ℤ)) := by
        rw [h01_val, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
          map_mul, hvγ₁, hvγ₂, ← WithZero.exp_add]
        congr 1; omega
      have h_int_iff : (∀ i j : Fin 2, Valued.v (((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)) i j) ≤ 1) ↔
          q ∈ S_ker := by
        constructor
        · intro h; have h01 := h 0 1; change Valued.v (((uMat q.out)⁻¹ * γ₀ * σ_loc (uMat q.out)).1 0 1) ≤ 1 at h01
          rwa [h01_val] at h01
        · intro h i j
          rw [h01_val]
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact hγ₁_le
          · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            exact h
          · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            rw [show (!![γ₁.1, γ₁.1 * σ q.out - γ₂.1 * q.out; 0, γ₂.1] :
                Matrix (Fin 2) (Fin 2) (New.LocField w)) 1 0 = 0 from rfl, map_zero]
            exact zero_le
          · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
            rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
            exact hγ₂_le
      dsimp only [f_w, I_fn]
      simp only [hdet_ok, and_true, h_int_iff]
    have h_supp_sub : {x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _) | f_w x.out ≠ 0} ⊆
        (diagDoubleCosetEquiv w ϖ_w hϖ_w) '' S_ker := by
      intro x hx
      let q := (diagDoubleCosetEquiv w ϖ_w hϖ_w).symm x
      have hxq : x = diagDoubleCosetEquiv w ϖ_w hϖ_w q := ((diagDoubleCosetEquiv w ϖ_w hϖ_w).apply_symm_apply x).symm
      rw [Set.mem_ofPred_eq, hxq, hΛw_eval, hfw_uMat] at hx
      have hq : q ∈ S_ker := by split_ifs at hx with hc; exact hc; exact absurd rfl hx
      exact ⟨q, hq, hxq.symm⟩
    refine ⟨(hker.1.image (diagDoubleCosetEquiv w ϖ_w hϖ_w)).subset h_supp_sub, ?_⟩
    have h_sum_eq : (∑' x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _), f_w x.out) =
        ∑' q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup, f_w (uMat q.out) := by
      rw [← Equiv.tsum_eq (diagDoubleCosetEquiv w ϖ_w hϖ_w) (fun x ↦ f_w x.out)]
      exact tsum_congr fun q ↦ hΛw_eval q
    have h_supp_q : ∀ q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup,
        q ∉ hker.1.toFinset → f_w (uMat q.out) = 0 := by
      intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      rw [hfw_uMat]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hq
    change (∑' x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _), f_w x.out) = _
    rw [h_sum_eq, tsum_eq_sum h_supp_q]
    have h_all1 : ∀ q ∈ hker.1.toFinset, f_w (uMat q.out) = 1 := fun q hq ↦ by
      rw [Set.Finite.mem_toFinset] at hq
      rw [hfw_uMat]
      exact ite_eq_left_iff.mpr fun hc ↦ absurd hq hc
    rw [Finset.sum_congr rfl h_all1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_eq : hker.1.toFinset.card = Nat.card S_ker := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hker.1)
    rw [hcard_eq, hker.2]
    push_cast
    simp only [k₀] at hk₀
    symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk₀

lemma split_v_orbital_side {F : Type} [Field F] [NumberField F] (v : New.FinPlace F)
    (m : ℕ) (δ g₀ : GL (Fin 2) (New.LocField v)) (αu βu : (New.LocField v)ˣ) (a₀ b₀ : ℤ)
    (hne : αu.1 ≠ βu.1)
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (hg₀ : g₀⁻¹ * δ * g₀ = diagGL2 αu βu)
    (hvα : Valued.v αu.1 = WithZero.exp (-2 * a₀))
    (hvβ : Valued.v βu.1 = WithZero.exp (-2 * b₀))
    (hsum : a₀ + b₀ = (m : ℤ))
    (hdet_eq : Valued.v (αu.1 * βu.1) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ * q.out)) =
      if min a₀ b₀ < 0 then 0 else (v.q : ℂ) ^ (-(Valued.v (αu.1 - βu.1)).log).natAbs := by
  intro K_v Z_δ
  let δ' := g₀⁻¹ * δ * g₀
  let Z_δ' : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ'}
  have hZδ'_eq : Z_δ' = diagSubgroup (New.LocField v) := by
    change Subgroup.centralizer {δ'} = _
    rw [show δ' = diagGL2 αu βu from hg₀]
    exact centralizer_diagGL2 (fun h ↦ hne (congrArg Units.val h))
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  let Λ_v := diagLattice ϖ_v
  let U_v := Z_δ' ⊓ K_v
  have hZδ'_closed : IsClosed (Z_δ' : Set (GL (Fin 2) (New.LocField v))) := by
    rw [hZδ'_eq]
    have heq : (diagSubgroup (New.LocField v) : Set (GL (Fin 2) (New.LocField v))) =
        ((fun g : GL (Fin 2) (New.LocField v) ↦ g 0 1) ⁻¹' {0}) ∩
        ((fun g : GL (Fin 2) (New.LocField v) ↦ g 1 0) ⁻¹' {0}) := rfl
    rw [heq]
    have hcont (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v))))
    exact (isClosed_singleton.preimage (hcont 0 1)).inter (isClosed_singleton.preimage (hcont 1 0))
  have h_U_v_max : IsCompact (U_v : Set (GL (Fin 2) (New.LocField v))) ∧
      ∀ V : Subgroup (GL (Fin 2) (New.LocField v)),
        V ≤ Z_δ' → IsCompact (V : Set (GL (Fin 2) (New.LocField v))) → V ≤ U_v := by
    have hU_eq : U_v = diagSubgroup (New.LocField v) ⊓ K_v := by simp only [U_v, hZδ'_eq]
    rw [hU_eq]
    exact ⟨(diag_maxCompact_aux v).1, fun V hVZ hVcpt ↦ (diag_maxCompact_aux v).2 V (hZδ'_eq ▸ hVZ) hVcpt⟩
  have hZδ'_comm : ∀ a ∈ Z_δ', ∀ b ∈ Z_δ', a * b = b * a := fun a ha b hb ↦
    diagSubgroup_comm a (hZδ'_eq ▸ ha) b (hZδ'_eq ▸ hb)
  have hΛv_le : Λ_v ≤ Z_δ' := by rw [hZδ'_eq]; exact diagLattice_le_diagSubgroup ϖ_v
  have hΛvU : ∀ z ∈ Z_δ', ∃ l ∈ Λ_v, ∃ u ∈ U_v, z = l * u := fun z hz ↦ by
    obtain ⟨l, hl, u, hu, rfl⟩ := diagLattice_mul_U v ϖ_v hϖ_v z (hZδ'_eq ▸ hz)
    exact ⟨l, hl, u, ⟨hZδ'_eq ▸ hu.1, hu.2⟩, rfl⟩
  have hΛvU_disj : ∀ x, x ∈ Λ_v → x ∈ U_v → x = 1 := fun x hxΛ hxU ↦
    diagLattice_disj_U v ϖ_v hϖ_v x hxΛ ⟨hZδ'_eq ▸ hxU.1, hxU.2⟩
  let f_v (g : GL (Fin 2) (New.LocField v)) : ℂ := J_fn v m (g⁻¹ * δ' * g)
  have hf_v_inv : ∀ a b : GL (Fin 2) (New.LocField v),
      DoubleCoset.mk Z_δ' K_v a = DoubleCoset.mk Z_δ' K_v b → f_v a = f_v b := by
    intro a b hab
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hz' : δ' * z = z * δ' := (Subgroup.mem_centralizer_iff.mp hz) δ' rfl
    have heq : (z * a * k)⁻¹ * δ' * (z * a * k) = k⁻¹ * (a⁻¹ * δ' * a) * k := by
      calc (z * a * k)⁻¹ * δ' * (z * a * k) = k⁻¹ * a⁻¹ * (z⁻¹ * (δ' * z)) * a * k := by
            simp only [mul_inv_rev, mul_assoc]
        _ = k⁻¹ * a⁻¹ * (z⁻¹ * (z * δ')) * a * k := by rw [hz']
        _ = k⁻¹ * (a⁻¹ * δ' * a) * k := by group
    dsimp only [f_v]; rw [heq, J_fn_biInv v m (K_v.inv_mem hk) hk]
  have h_O_eval := split_O_diag_eval v m αu βu a₀ b₀ hne hvα hvβ hsum hdet_eq
  have hfv_eq (x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _)) :
      f_v x.out = J_fn v m (x.out⁻¹ * diagGL2 αu βu * x.out) := by
    dsimp only [f_v]; rw [show δ' = diagGL2 αu βu from hg₀]
  have hv_fin : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0}.Finite := by
    have hset : {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) | f_v x.out ≠ 0} =
        {x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _) |
          J_fn v m (x.out⁻¹ * diagGL2 αu βu * x.out) ≠ 0} := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hfv_eq x]
    rw [hset]; exact h_O_eval.1
  have hv_sum : (∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out) =
      if min a₀ b₀ < 0 then 0 else (v.q : ℂ) ^ (-(Valued.v (αu.1 - βu.1)).log).natAbs :=
    (tsum_congr hfv_eq).trans h_O_eval.2
  have hO_eq : (∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      f_v q.out) = ∑' x : DoubleCoset.Quotient (Λ_v : Set _) (K_v : Set _), f_v x.out :=
    tsum_doubleCoset_commensIndex_eq Z_δ' K_v U_v Λ_v hZδ'_comm hZδ'_closed
      inf_le_left h_U_v_max.1 h_U_v_max.2 hΛv_le hΛvU hΛvU_disj
      (New.isOpen_localIntGL (n := Fin 2) v) (New.isCompact_localIntGL (n := Fin 2) v)
      f_v hf_v_inv hv_fin
  have h_summ_v' : Summable (fun q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ' * q.out)) :=
    summable_of_doubleCoset_finite Z_δ' Λ_v K_v hΛv_le f_v hf_v_inv hv_fin
  refine ⟨conj_O_summable v δ g₀ hreg (J_fn v m) (fun _ hu _ hk g ↦ J_fn_biInv v m hu hk g) h_summ_v', ?_⟩
  have h_eq_v : (∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ' * q.out)) =
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        J_fn v m (q.out⁻¹ * δ * q.out) :=
    conj_O_eq v δ g₀ hreg (J_fn v m) (fun _ hu _ hk g ↦ J_fn_biInv v m hu hk g)
  exact h_eq_v.symm.trans (hO_eq.trans hv_sum)

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
