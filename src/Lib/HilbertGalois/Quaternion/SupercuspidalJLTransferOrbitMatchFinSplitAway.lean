module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitDiag
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Away compactness of powers in `quatAwaySubgroup`

Provides `pow_awayEmb_in_compact_sub` for `FinSplit`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Classical Quaternion nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
theorem pow_awayEmb_in_compact_sub (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (u : D.Carrierˣ)
    (hu_away : ∀ w : New.FinPlace F, w ≠ v₀ →
      Valued.v (algebraMap F (New.LocField w) (D.nrd u.1)) = 1 ∧
      algebraMap F (New.LocField w) (D.trd u.1) ∈ New.LocInt w)
    (K_away : Subgroup (quatAwaySubgroup D v₀))
    (hK_open : IsOpen (K_away : Set (quatAwaySubgroup D v₀)))
    (g₁ : quatAwaySubgroup D v₀) :
    ∃ n : ℕ, 0 < n ∧ awayEmb D v₀ (u ^ n) ∈ K_away.map (MulAut.conj g₁).toMonoidHom := by
  let S_bad : Finset (New.FinPlace F) := by
    have hcof (q : D.Carrier) :
        ∀ᶠ w in Filter.cofinite, (quatMap (algebraMap F (New.LocField w)) q) ∈ D.localOrder 𝒪 w := by
      have hm (r : 𝓞 F) {x : D.Carrier} (hx : x ∈ 𝒪.carrier) : (r : F) • x ∈ 𝒪.carrier := by
        rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem r) hx
      have hmem : ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) • q ∈ 𝒪.carrier := by
        have hq : q ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := 𝒪.span_eq_top ▸ Submodule.mem_top
        induction hq using Submodule.span_induction with
        | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
        | zero => exact ⟨1, one_ne_zero, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨d₁, hd₁, hx₁⟩ := hx; obtain ⟨d₂, hd₂, hy₂⟩ := hy
          refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
          rw [show ((d₁ * d₂ : 𝓞 F) : F) • (x + y) = (d₂ : F) • ((d₁ : F) • x) + (d₁ : F) • ((d₂ : F) • y)
            from by ext <;> simp [Algebra.smul_def] <;> ring]
          exact 𝒪.carrier.add_mem (hm d₂ hx₁) (hm d₁ hy₂)
        | smul c x _ hx =>
          obtain ⟨d₁, hd₁, hx₁⟩ := hx
          obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
          refine ⟨b * d₁, mul_ne_zero (nonZeroDivisors.ne_zero hb) hd₁, ?_⟩
          have hc' : (b : F) * c = a := by
            rw [← hc, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
          rw [show ((b * d₁ : 𝓞 F) : F) • (c • x) = (a : F) • ((d₁ : F) • x) from by
            rw [smul_smul, show ((b * d₁ : 𝓞 F) : F) * c = (a : F) * (d₁ : F) by
              push_cast; linear_combination (d₁ : F) * hc', ← smul_smul]]
          exact hm a hx₁
      obtain ⟨d, hd, hdq⟩ := hmem
      have hd_cof : ∀ᶠ w in Filter.cofinite, (algebraMap F (New.LocField w) (d : F)⁻¹) ∈ New.LocInt w :=
        (algebraMap F (New.𝔸f F) (d : F)⁻¹).property
      refine hd_cof.mono fun w hw ↦ ?_
      have heq : quatMap (algebraMap F (New.LocField w)) q =
          algebraMap (New.LocField w) (D.atFinPlace w) (algebraMap F (New.LocField w) (d : F)⁻¹) *
            quatMap (algebraMap F (New.LocField w)) ((d : F) • q) := by
        have hmul : algebraMap F (New.LocField w) (d : F)⁻¹ * algebraMap F (New.LocField w) (d : F) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast hd), map_one]
        have hqs : quatMap (algebraMap F (New.LocField w)) ((d : F) • q) =
            algebraMap F (New.LocField w) (d : F) • quatMap (algebraMap F (New.LocField w)) q := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
        rw [← Algebra.smul_def, hqs, smul_smul, hmul, one_smul]
      rw [heq]
      exact (D.localOrder 𝒪 w).mul_mem
        (Subring.subset_closure (Or.inl ⟨⟨_, hw⟩, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨_, hdq, rfl⟩))
    have hfin : Set.Finite {w : New.FinPlace F | w ≠ v₀ ∧
        ¬ ((D.evalAt w (D.diagEmb u)).1 ∈ D.localOrder 𝒪 w ∧
           (D.evalAt w (D.diagEmb u⁻¹)).1 ∈ D.localOrder 𝒪 w)} := by
      have h1 : ∀ᶠ w in Filter.cofinite, (D.evalAt w (D.diagEmb u)).1 ∈ D.localOrder 𝒪 w :=
        (hcof u.1).mono fun w hw ↦ by rwa [evalAt_diagEmb_sjl]
      have h2 : ∀ᶠ w in Filter.cofinite, (D.evalAt w (D.diagEmb u⁻¹)).1 ∈ D.localOrder 𝒪 w :=
        (hcof u⁻¹.1).mono fun w hw ↦ by rwa [evalAt_diagEmb_sjl]
      exact (h1.and h2).subset fun w hw hmem ↦ hw.2 hmem
    exact hfin.toFinset
  let _ := isTopologicalRing_adelicRing D
  let _ (w : New.FinPlace F) : TopologicalSpace (D.atFinPlace w) := instTopologicalSpaceQuat
  let _ (w : New.FinPlace F) : IsTopologicalRing (D.atFinPlace w) := isTopologicalRing_localQuat D w
  let _ (w : New.FinPlace F) : T2Space (D.atFinPlace w) :=
    Topology.IsEmbedding.t2Space
      ⟨Topology.IsInducing.induced _, (QuaternionAlgebra.equivTuple _ 0 _).injective⟩
  let _ (w : New.FinPlace F) : ContinuousSMul (New.LocField w) (D.atFinPlace w) := by
    refine ⟨continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)⟩
    have htp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField w) D.a) 0
        (algebraMap F (New.LocField w) D.b) : D.atFinPlace w → Fin 4 → New.LocField w) :=
      continuous_induced_dom
    fin_cases i
    · change Continuous fun p : New.LocField w × D.atFinPlace w ↦ p.1 * p.2.re
      exact continuous_fst.mul ((continuous_apply 0).comp (htp.comp continuous_snd))
    · change Continuous fun p : New.LocField w × D.atFinPlace w ↦ p.1 * p.2.imI
      exact continuous_fst.mul ((continuous_apply 1).comp (htp.comp continuous_snd))
    · change Continuous fun p : New.LocField w × D.atFinPlace w ↦ p.1 * p.2.imJ
      exact continuous_fst.mul ((continuous_apply 2).comp (htp.comp continuous_snd))
    · change Continuous fun p : New.LocField w × D.atFinPlace w ↦ p.1 * p.2.imK
      exact continuous_fst.mul ((continuous_apply 3).comp (htp.comp continuous_snd))
  let Λ (w : New.FinPlace F) : Set (D.atFinPlace w) :=
    (fun p : New.LocInt w × New.LocInt w ↦
      (p.1 : New.LocField w) • (1 : D.atFinPlace w) +
      (p.2 : New.LocField w) • (D.evalAt w (D.diagEmb u)).1) '' Set.univ
  have hΛ_cpt (w : New.FinPlace F) : IsCompact (Λ w) := by
    have hcont : Continuous (fun p : New.LocInt w × New.LocInt w ↦
        (p.1 : New.LocField w) • (1 : D.atFinPlace w) +
        (p.2 : New.LocField w) • (D.evalAt w (D.diagEmb u)).1) := by
      refine Continuous.add ?_ ?_
      · exact ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
      · exact ((continuous_subtypeVal.comp continuous_snd).smul continuous_const)
    exact isCompact_univ.image hcont
  let U_w (w : New.FinPlace F) : Set (D.atFinPlace w)ˣ :=
    {z | z.1 ∈ Λ w ∧ z⁻¹.1 ∈ Λ w}
  have hU_cpt (w : New.FinPlace F) : IsCompact (U_w w) := by
    have heq : U_w w = Units.embedProduct (D.atFinPlace w) ⁻¹'
        (Λ w ×ˢ (MulOpposite.op '' Λ w)) := by
      ext z; simp [U_w, Units.embedProduct_apply]
    rw [heq]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
      ((hΛ_cpt w).prod ((hΛ_cpt w).image MulOpposite.continuous_op))
  have hΛ_one (w : New.FinPlace F) : (1 : D.atFinPlace w) ∈ Λ w :=
    ⟨(1, 0), Set.mem_univ _, by simp⟩
  have hΛ_u (w : New.FinPlace F) : (D.evalAt w (D.diagEmb u)).1 ∈ Λ w :=
    ⟨(0, 1), Set.mem_univ _, by simp⟩
  have hΛ_mul (w : New.FinPlace F) (hw : w ≠ v₀) {x y : D.atFinPlace w}
      (hx : x ∈ Λ w) (hy : y ∈ Λ w) : x * y ∈ Λ w := by
    obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := hx
    obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := hy
    let uw : D.atFinPlace w := (D.evalAt w (D.diagEmb u)).1
    have htr_eq : quatTrd uw = algebraMap F (New.LocField w) (D.trd u.1) := by
      dsimp only [uw]; rw [evalAt_diagEmb_sjl]; simp [QuatAlg.trd, quatTrd, quatMap, map_ofNat]
    have hnrd_eq : quatNrd uw = algebraMap F (New.LocField w) (D.nrd u.1) := by
      dsimp only [uw]; rw [evalAt_diagEmb_sjl]; simp [QuatAlg.nrd, quatNrd, quatMap]
    have htr_mem : quatTrd uw ∈ New.LocInt w := htr_eq ▸ (hu_away w hw).2
    have hnrd_mem : quatNrd uw ∈ New.LocInt w := by
      rw [New.mem_LocInt, hnrd_eq, (hu_away w hw).1]
    have hsq : uw * uw = quatTrd uw • uw - quatNrd uw • (1 : D.atFinPlace w) := by
      rw [quat_sq_eq]
    let trI : New.LocInt w := ⟨quatTrd uw, htr_mem⟩
    let nrI : New.LocInt w := ⟨quatNrd uw, hnrd_mem⟩
    refine ⟨(a₁ * a₂ - b₁ * b₂ * nrI, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * trI), Set.mem_univ _, ?_⟩
    change ((a₁ : New.LocField w) * a₂ - b₁ * b₂ * quatNrd uw) • (1 : D.atFinPlace w) +
        ((a₁ : New.LocField w) * b₂ + b₁ * a₂ + b₁ * b₂ * quatTrd uw) • uw =
      ((a₁ : New.LocField w) • 1 + (b₁ : New.LocField w) • uw) *
        ((a₂ : New.LocField w) • 1 + (b₂ : New.LocField w) • uw)
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, one_mul, hsq, smul_sub, smul_smul, smul_smul]
    simp only [sub_smul, add_smul, mul_smul]
    abel
  have hΛ_inv (w : New.FinPlace F) (hw : w ≠ v₀) :
      ((D.evalAt w (D.diagEmb u))⁻¹).1 ∈ Λ w := by
    let uw : D.atFinPlace w := (D.evalAt w (D.diagEmb u)).1
    have htr_mem : quatTrd uw ∈ New.LocInt w := by
      dsimp only [uw]; rw [evalAt_diagEmb_sjl]
      simpa [QuatAlg.trd, quatTrd, quatMap, map_ofNat] using (hu_away w hw).2
    have hnrd_v : Valued.v (quatNrd uw) = 1 := by
      dsimp only [uw]; rw [evalAt_diagEmb_sjl]
      simpa [QuatAlg.nrd, quatNrd, quatMap] using (hu_away w hw).1
    have hnrd_ne : quatNrd uw ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hnrd_v]; exact one_ne_zero)
    have hnr_inv_mem : (quatNrd uw)⁻¹ ∈ New.LocInt w := by
      rw [New.mem_LocInt, map_inv₀, hnrd_v, inv_one]
    let trI : New.LocInt w := ⟨quatTrd uw, htr_mem⟩
    let niI : New.LocInt w := ⟨(quatNrd uw)⁻¹, hnr_inv_mem⟩
    have hmul : uw * ((trI * niI : New.LocInt w) • (1 : D.atFinPlace w) +
        (-niI : New.LocInt w) • uw) = 1 := by
      have hsq : uw * uw = quatTrd uw • uw - quatNrd uw • (1 : D.atFinPlace w) := by
        rw [quat_sq_eq]
      dsimp only [trI, niI]
      change uw * ((quatTrd uw * (quatNrd uw)⁻¹ : New.LocField w) • (1 : D.atFinPlace w) +
          (-(quatNrd uw)⁻¹ : New.LocField w) • uw) = 1
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, hsq, smul_sub, smul_smul, smul_smul]
      simp only [neg_mul, neg_smul, sub_neg_eq_add, inv_mul_cancel₀ hnrd_ne, one_smul]
      rw [mul_comm (quatNrd uw)⁻¹ (quatTrd uw), ← add_assoc, add_neg_cancel, zero_add]
    have h_eq : ((D.evalAt w (D.diagEmb u))⁻¹).1 =
        (trI * niI : New.LocInt w) • (1 : D.atFinPlace w) + (-niI : New.LocInt w) • uw := by
      have h1 : ((D.evalAt w (D.diagEmb u))⁻¹).1 * uw = 1 := by
        change ((D.evalAt w (D.diagEmb u))⁻¹ * D.evalAt w (D.diagEmb u)).1 = 1
        rw [inv_mul_cancel, Units.val_one]
      calc ((D.evalAt w (D.diagEmb u))⁻¹).1
          = ((D.evalAt w (D.diagEmb u))⁻¹).1 *
              (uw * ((trI * niI : New.LocInt w) • 1 + (-niI : New.LocInt w) • uw)) := by
              rw [hmul, mul_one]
        _ = (((D.evalAt w (D.diagEmb u))⁻¹).1 * uw) *
              ((trI * niI : New.LocInt w) • 1 + (-niI : New.LocInt w) • uw) := by
              rw [mul_assoc]
        _ = (trI * niI : New.LocInt w) • 1 + (-niI : New.LocInt w) • uw := by rw [h1, one_mul]
    rw [h_eq]; exact ⟨(trI * niI, -niI), Set.mem_univ _, rfl⟩
  have hu_pow_U (w : S_bad) (k : ℕ) : D.evalAt w.1 (D.diagEmb (u ^ k)) ∈ U_w w.1 := by
    have hw_ne : w.1 ≠ v₀ := ((Set.Finite.mem_toFinset _).mp w.2).1
    induction k with
    | zero => simp [U_w, hΛ_one]
    | succ k ih =>
      simp only [U_w, Set.mem_ofPred_eq] at ih ⊢
      rw [pow_succ, map_mul, map_mul, mul_inv_rev]
      refine ⟨?_, ?_⟩
      · change (D.evalAt w.1 (D.diagEmb (u ^ k))).1 * (D.evalAt w.1 (D.diagEmb u)).1 ∈ Λ w.1
        exact hΛ_mul w.1 hw_ne ih.1 (hΛ_u w.1)
      · change (D.evalAt w.1 (D.diagEmb u))⁻¹.1 * (D.evalAt w.1 (D.diagEmb (u ^ k)))⁻¹.1 ∈ Λ w.1
        exact hΛ_mul w.1 hw_ne (hΛ_inv w.1 hw_ne) ih.2
  let P_dom := (∀ w : S_bad, {z : (D.atFinPlace w.1)ˣ // z ∈ U_w w.1}) × D.adelicOrderUnits 𝒪
  let _ (w : S_bad) : CompactSpace {z : (D.atFinPlace w.1)ˣ // z ∈ U_w w.1} :=
    isCompact_iff_compactSpace.mp (hU_cpt w.1)
  let _ : CompactSpace (D.adelicOrderUnits 𝒪) :=
    isCompact_iff_compactSpace.mp (D.isCompact_adelicOrderUnits 𝒪)
  let Φ : P_dom → D.QuatAdelic := fun p ↦
    p.2.1 * (S_bad.attach.toList.map fun w ↦ D.singleQuatUnit w.1 (p.1 w).1).prod
  have hΦ_cont : Continuous Φ := by
    refine (continuous_subtypeVal.comp continuous_snd).mul ?_
    induction S_bad.attach.toList with
    | nil => simpa using continuous_const
    | cons w ws ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((continuous_singleQuatUnit D w.1).comp
        (continuous_subtypeVal.comp ((continuous_apply w).comp continuous_fst))).mul ih
  let C_cpt : Set D.QuatAdelic := Φ '' Set.univ
  have hC_cpt : IsCompact C_cpt := isCompact_univ.image hΦ_cont
  have hclosed_away : IsClosed (quatAwaySubgroup D v₀ : Set D.QuatAdelic) := by
    have _ : T1Space (D.atFinPlace v₀)ˣ :=
      (Topology.IsEmbedding.mk Units.isInducing_embedProduct
        (Units.embedProduct_injective _)).t2Space.t1Space
    exact isClosed_singleton.preimage (continuous_evalAt_quat D v₀)
  let K_cpt_away : Set (quatAwaySubgroup D v₀) := (quatAwaySubgroup D v₀).subtype ⁻¹' C_cpt
  have hK_cpt_away : IsCompact K_cpt_away := by
    have himg : Subtype.val '' K_cpt_away = C_cpt ∩ (quatAwaySubgroup D v₀ : Set D.QuatAdelic) := by
      ext y; simp [K_cpt_away]
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hC_cpt.inter_right hclosed_away)
  have hmem_cpt (k : ℕ) : (awayEmb D v₀ u) ^ k ∈ K_cpt_away := by
    rw [← map_pow]
    change (awayEmb D v₀ (u ^ k)).1 ∈ C_cpt
    let xk : D.QuatAdelic := (awayEmb D v₀ (u ^ k)).1
    let P_k : D.QuatAdelic :=
      (S_bad.attach.toList.map fun w ↦ D.singleQuatUnit w.1 (D.evalAt w.1 xk)).prod
    have hP_eval_bad (w : New.FinPlace F) (hw : w ∈ S_bad) : D.evalAt w P_k = D.evalAt w xk := by
      dsimp only [P_k]
      rw [map_list_prod, List.map_map]
      simp only [Function.comp_def]
      have hmem : (⟨w, hw⟩ : S_bad) ∈ S_bad.attach.toList := by simp
      have hnd : S_bad.attach.toList.Nodup := S_bad.attach.nodup_toList
      generalize S_bad.attach.toList = L at hmem hnd ⊢
      induction L with
      | nil => cases hmem
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        simp only [List.mem_cons] at hmem
        rcases List.nodup_cons.mp hnd with ⟨ha_nmem, hl_nd⟩
        rcases hmem with rfl | hmem_l
        · rw [evalAt_singleQuatUnit_eq']
          have hl1 : (l.map fun w_1 ↦ D.evalAt w (D.singleQuatUnit w_1.1 (D.evalAt w_1.1 xk))).prod = 1 :=
            List.prod_eq_one fun y hy ↦ by
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
              exact evalAt_singleQuatUnit_ne'' D
                (fun heq ↦ ha_nmem (by
                  rw [show b = ⟨w, hw⟩ from Subtype.ext heq.symm] at hb; exact hb)) _
          rw [hl1, mul_one]
        · have hne : a.1 ≠ w := fun heq ↦ ha_nmem (by
            rw [show (⟨w, hw⟩ : S_bad) = a from Subtype.ext heq.symm] at hmem_l; exact hmem_l)
          rw [evalAt_singleQuatUnit_ne'' D hne.symm, one_mul]
          exact ih hmem_l hl_nd
    have hP_eval_good (w : New.FinPlace F) (hw : w ∉ S_bad) : D.evalAt w P_k = 1 := by
      dsimp only [P_k]
      rw [map_list_prod, List.map_map]
      exact List.prod_eq_one fun y hy ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact evalAt_singleQuatUnit_ne'' D (fun heq ↦ hw (by subst heq; exact b.2)) _
    have hx_eval (w : New.FinPlace F) (hw : w ≠ v₀) :
        D.evalAt w xk = D.evalAt w (D.diagEmb (u ^ k)) := by
      change D.evalAt w (D.diagEmb (u ^ k) *
        (D.singleQuatUnit v₀ (D.evalAt v₀ (D.diagEmb (u ^ k))))⁻¹) = _
      rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, mul_one]
    have hyk_mem : xk * P_k⁻¹ ∈ D.adelicOrderUnits 𝒪 := by
      intro w
      by_cases hwv : w = v₀
      · subst hwv
        have hv1 : D.evalAt w xk = 1 := (awayEmb D w (u ^ k)).2
        have hv2 : D.evalAt w P_k = 1 := hP_eval_good w fun h ↦ ((Set.Finite.mem_toFinset _).mp h).1 rfl
        have h_one : D.evalAt w (xk * P_k⁻¹) = 1 := by rw [map_mul, map_inv, hv1, hv2, inv_one, mul_one]
        change (D.evalAt w (xk * P_k⁻¹)).1 ∈ D.localOrder 𝒪 w ∧
          (D.evalAt w (xk * P_k⁻¹))⁻¹.1 ∈ D.localOrder 𝒪 w
        rw [h_one, inv_one, Units.val_one]; exact ⟨Subring.one_mem _, Subring.one_mem _⟩
      · by_cases hwb : w ∈ S_bad
        · have h_one : D.evalAt w (xk * P_k⁻¹) = 1 := by
            rw [map_mul, map_inv, hP_eval_bad w hwb, mul_inv_cancel]
          change (D.evalAt w (xk * P_k⁻¹)).1 ∈ D.localOrder 𝒪 w ∧
            (D.evalAt w (xk * P_k⁻¹))⁻¹.1 ∈ D.localOrder 𝒪 w
          rw [h_one, inv_one, Units.val_one]; exact ⟨Subring.one_mem _, Subring.one_mem _⟩
        · have h_in : (D.evalAt w (D.diagEmb u)).1 ∈ D.localOrder 𝒪 w ∧
              (D.evalAt w (D.diagEmb u⁻¹)).1 ∈ D.localOrder 𝒪 w := by
            by_contra hnot; exact hwb ((Set.Finite.mem_toFinset _).mpr ⟨hwv, hnot⟩)
          have hpow1 : (D.evalAt w (D.diagEmb (u ^ k))).1 ∈ D.localOrder 𝒪 w := by
            rw [map_pow, map_pow, Units.val_pow_eq_pow_val]; exact (D.localOrder 𝒪 w).pow_mem h_in.1 k
          have hpow2 : ((D.evalAt w (D.diagEmb (u ^ k)))⁻¹).1 ∈ D.localOrder 𝒪 w := by
            have heq_inv : (D.evalAt w (D.diagEmb (u ^ k)))⁻¹ = (D.evalAt w (D.diagEmb u⁻¹)) ^ k := by
              rw [map_pow, map_pow, ← inv_pow, map_inv, map_inv]
            rw [heq_inv, Units.val_pow_eq_pow_val]
            exact (D.localOrder 𝒪 w).pow_mem h_in.2 k
          have heq_w : D.evalAt w (xk * P_k⁻¹) = D.evalAt w (D.diagEmb (u ^ k)) := by
            rw [map_mul, map_inv, hP_eval_good w hwb, inv_one, mul_one, hx_eval w hwv]
          change (D.evalAt w (xk * P_k⁻¹)).1 ∈ D.localOrder 𝒪 w ∧
            ((D.evalAt w (xk * P_k⁻¹))⁻¹).1 ∈ D.localOrder 𝒪 w
          rw [heq_w]; exact ⟨hpow1, hpow2⟩
    refine ⟨(fun w ↦ ⟨D.evalAt w.1 xk, by
        have hw_ne : w.1 ≠ v₀ := ((Set.Finite.mem_toFinset _).mp w.2).1
        rw [hx_eval w.1 hw_ne]; exact hu_pow_U w k⟩, ⟨xk * P_k⁻¹, hyk_mem⟩), Set.mem_univ _, ?_⟩
    change (xk * P_k⁻¹) * P_k = xk; group
  let _ : ContinuousMul (quatAwaySubgroup D v₀) :=
    ⟨Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)) _⟩
  let K_conj : Subgroup (quatAwaySubgroup D v₀) := K_away.map (MulAut.conj g₁).toMonoidHom
  have hK_conj_open : IsOpen (K_conj : Set (quatAwaySubgroup D v₀)) := by
    have heq : (K_conj : Set (quatAwaySubgroup D v₀)) = (fun y ↦ g₁⁻¹ * y * g₁) ⁻¹' (K_away : Set _) := by
      ext y; simp only [K_conj, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hkx⟩ ↦ by rw [← hkx]; simpa [mul_assoc] using hk,
        fun hy ↦ ⟨g₁⁻¹ * y * g₁, hy, by group⟩⟩
    rw [heq]; exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  let U_cos (z : quatAwaySubgroup D v₀) : Set (quatAwaySubgroup D v₀) :=
    (fun y ↦ z⁻¹ * y) ⁻¹' (K_conj : Set (quatAwaySubgroup D v₀))
  have hU_open (z : quatAwaySubgroup D v₀) : IsOpen (U_cos z) :=
    hK_conj_open.preimage (continuous_const.mul continuous_id)
  obtain ⟨S_fin, _, hS_fin, hcov⟩ := hK_cpt_away.elim_finite_subcover_image
    (fun z _ ↦ hU_open z) fun z _ ↦ Set.mem_biUnion (Set.mem_univ z) (by simp [U_cos, K_conj.one_mem])
  let _ : Fintype S_fin := hS_fin.fintype
  have h_cov (k : ℕ) : ∃ z ∈ S_fin, (awayEmb D v₀ u) ^ k ∈ U_cos z := by
    simpa only [Set.mem_iUnion, exists_prop] using hcov (hmem_cpt k)
  let f_fin : ℕ → S_fin := fun k ↦ ⟨(h_cov k).choose, (h_cov k).choose_spec.1⟩
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f_fin
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let n : ℕ := j - i
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hlt
  let zi := f_fin i
  have hzi : (awayEmb D v₀ u) ^ i ∈ U_cos zi.1 := (h_cov i).choose_spec.2
  have hzj : (awayEmb D v₀ u) ^ j ∈ U_cos zi.1 := by
    have hz_eq : zi.1 = (f_fin j).1 := congrArg Subtype.val hfeq
    rw [hz_eq]; exact (h_cov j).choose_spec.2
  have hconj : ((awayEmb D v₀ u) ^ i)⁻¹ * (awayEmb D v₀ u) ^ j ∈ K_conj := by
    have h1 := K_conj.mul_mem (K_conj.inv_mem hzi) hzj
    simpa [U_cos, mul_assoc] using h1
  refine ⟨n, hn_pos, ?_⟩
  rw [map_pow, show (awayEmb D v₀ u) ^ n = ((awayEmb D v₀ u) ^ i)⁻¹ * (awayEmb D v₀ u) ^ j by
    rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_of_le hlt.le]]
  exact hconj

end Lib.HilbertGalois.SJL
