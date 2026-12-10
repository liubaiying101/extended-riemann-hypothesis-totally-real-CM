module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferProduct
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinScalar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Global-to-local elliptic centralizer quotient finiteness (`GL₂` side)

Provides `finite_locCent_quot_L_sup_U_elliptic`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

theorem centerUnitsHom_awayEmb_mem_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (v₀ : New.FinPlace F) (b : Fˣ)
    (hb : ∀ w : New.FinPlace F, w ≠ v₀ → Valued.v (algebraMap F (New.LocField w) (b : F)) = 1)
    (w : New.FinPlace F) :
    (D.evalAt w ((MonoidHom.fst _ _).comp ((quatProductEquiv D v₀).toMonoidHom.comp D.diagEmb)
      (D.centerUnitsHom b)).1).1 ∈ D.localOrder 𝒪 w := by
  let away_emb : D.Carrierˣ →* quatAwaySubgroup D v₀ :=
    (MonoidHom.fst _ _).comp ((quatProductEquiv D v₀).toMonoidHom.comp D.diagEmb)
  by_cases hw : w = v₀
  · subst w
    have h1 : D.evalAt v₀ (away_emb (D.centerUnitsHom b)).1 = 1 := (away_emb (D.centerUnitsHom b)).2
    rw [h1]; exact (D.localOrder 𝒪 v₀).one_mem
  · have he : D.evalAt w (away_emb (D.centerUnitsHom b)).1 = D.evalAt w (D.diagEmb (D.centerUnitsHom b)) := by
      change D.evalAt w (D.diagEmb (D.centerUnitsHom b) * (D.singleQuatUnit v₀ _)⁻¹) = _
      rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, mul_one]
    rw [he]
    have h1 : ((D.centerUnitsHom b : D.Carrierˣ) : D.Carrier) = (b : F) • (1 : D.Carrier) :=
      Algebra.algebraMap_eq_smul_one (b : F)
    have hval : (D.evalAt w (D.diagEmb (D.centerUnitsHom b))).1 =
        algebraMap (New.LocField w) (D.atFinPlace w) (algebraMap F (New.LocField w) (b : F)) := by
      rw [evalAt_diagEmb_sjl]
      have hre : (D.centerUnitsHom b : D.Carrierˣ).val.re = (b : F) := by simp [h1]
      have hi : (D.centerUnitsHom b : D.Carrierˣ).val.imI = 0 := by simp [h1]
      have hj : (D.centerUnitsHom b : D.Carrierˣ).val.imJ = 0 := by simp [h1]
      have hk : (D.centerUnitsHom b : D.Carrierˣ).val.imK = 0 := by simp [h1]
      ext <;> simp [quatMap, hre, hi, hj, hk]
    rw [hval]
    exact Subring.subset_closure (Or.inl ⟨⟨_, New.mem_LocInt.mpr (hb w hw).le⟩, rfl⟩)

/-- For `v₀`-elliptic `δ ∈ D_infˣ \ Z`, the local centralizer quotient `T_loc ⧸ (L_loc ⊔ U)` is
finite for any open `K_away ≤ quatAwaySubgroup D_inf v₀`, `g_away`, and open `U ≤ T_loc`. -/
theorem finite_locCent_quot_L_sup_U_elliptic (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K_away : Subgroup (quatAwaySubgroup D_inf v₀))
    (hK_open : IsOpen (K_away : Set (quatAwaySubgroup D_inf v₀)))
    (g_away : quatAwaySubgroup D_inf v₀)
    {δ : D_inf.Carrierˣ} (_hnc : δ ∉ D_inf.centerUnits)
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      let γ : GL (Fin 2) (New.LocField v₀) :=
        Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb δ))
      ¬ (Matrix.trace γ.val = r₁ + r₂ ∧ (γ.det : New.LocField v₀) = r₁ * r₂))
    (U : Subgroup (Subgroup.centralizer ({Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb δ))} :
      Set (GL (Fin 2) (New.LocField v₀)))))
    (hU_open : IsOpen (U : Set (Subgroup.centralizer ({Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb δ))} :
      Set (GL (Fin 2) (New.LocField v₀)))))) :
    let γ := Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb δ))
    let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))
    let away_emb : D_inf.Carrierˣ →* quatAwaySubgroup D_inf v₀ :=
      (MonoidHom.fst _ _).comp ((quatProductEquiv D_inf v₀).toMonoidHom.comp D_inf.diagEmb)
    let loc_emb : elemCentralizer δ →* T_loc :=
      { toFun := fun t ↦ ⟨Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb t.1)),
          Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
            rw [Set.mem_singleton_iff.mp hg]
            have hc := congrArg (Units.map φ_v₀.toMonoidHom)
              (congrArg (D_inf.evalAt v₀) (congrArg D_inf.diagEmb t.2.symm))
            simpa only [map_mul] using hc⟩
        map_one' := Subtype.ext <|
          show Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (1 : elemCentralizer δ).1)) = 1 by
            simp
        map_mul' := fun a b ↦ Subtype.ext <|
          show Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (a * b).1)) =
              Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb a.1)) *
              Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb b.1)) by
            simp [Subgroup.coe_mul] }
    let L_loc : Subgroup T_loc :=
      (sjlStab away_emb K_away (elemCentralizer δ) g_away).subgroupOf (elemCentralizer δ) |>.map loc_emb
    Finite (T_loc ⧸ (L_loc ⊔ U)) := by
  intro γ T_loc away_emb loc_emb L_loc
  let Z_loc : Subgroup T_loc := (Subgroup.center (GL (Fin 2) (New.LocField v₀))).subgroupOf T_loc
  have hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
    rintro ⟨c, hc⟩; refine hell c c ⟨?_, ?_⟩
    · rw [hc, Matrix.trace_fin_two]; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hc, Matrix.det_fin_two]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
  let _ : CommGroup T_loc := matCentralizerCommGroup hnc_γ
  obtain ⟨𝒪⟩ := D_inf.exists_order
  obtain ⟨a, ha_away, ha_v₀⟩ := exists_v0_power_scalar v₀
  let K_ord_away : Subgroup (quatAwaySubgroup D_inf v₀) :=
    (D_inf.adelicOrderUnits 𝒪).comap (quatAwaySubgroup D_inf v₀).subtype
  have hK_ord_cpt : IsCompact (K_ord_away : Set (quatAwaySubgroup D_inf v₀)) := by
    have hclosed : IsClosed (quatAwaySubgroup D_inf v₀ : Set D_inf.QuatAdelic) := by
      have heq : (quatAwaySubgroup D_inf v₀ : Set D_inf.QuatAdelic) = (D_inf.evalAt v₀) ⁻¹' {1} := rfl
      rw [heq]
      let _ : TopologicalSpace (D_inf.atFinPlace v₀) := instTopologicalSpaceQuat
      have hT1 : T1Space (D_inf.atFinPlace v₀)ˣ := by
        have hT2 : T2Space (D_inf.atFinPlace v₀) :=
          Topology.IsEmbedding.t2Space
            ⟨Topology.IsInducing.induced _, (QuaternionAlgebra.equivTuple _ 0 _).injective⟩
        exact (Topology.IsEmbedding.mk Units.isInducing_embedProduct
          (Units.embedProduct_injective _)).t2Space.t1Space
      exact isClosed_singleton.preimage (continuous_evalAt_quat D_inf v₀)
    have himg : Subtype.val '' (K_ord_away : Set (quatAwaySubgroup D_inf v₀)) =
        (D_inf.adelicOrderUnits 𝒪 : Set D_inf.QuatAdelic) ∩ (quatAwaySubgroup D_inf v₀ : Set D_inf.QuatAdelic) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, K_ord_away, Subgroup.mem_comap,
        Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hye⟩ ↦ hye ▸ ⟨hy, y.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (himg ▸ (D_inf.isCompact_adelicOrderUnits 𝒪).inter_right hclosed)
  let _ := isTopologicalRing_adelicRing D_inf
  have hca_mem : away_emb (D_inf.centerUnitsHom a) ∈ K_ord_away := by
    change (away_emb (D_inf.centerUnitsHom a)).1 ∈ D_inf.adelicOrderUnits 𝒪
    intro w
    refine ⟨centerUnitsHom_awayEmb_mem_adelicOrderUnits D_inf 𝒪 v₀ a ha_away w, ?_⟩
    have ha_inv : ∀ w' : New.FinPlace F, w' ≠ v₀ →
        Valued.v (algebraMap F (New.LocField w') ((a⁻¹ : Fˣ) : F)) = 1 := fun w' hw' ↦ by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, ha_away w' hw', inv_one]
    have hinv_eq : ((away_emb (D_inf.centerUnitsHom a)).1)⁻¹ =
        (away_emb (D_inf.centerUnitsHom a⁻¹)).1 := by
      rw [← Subgroup.coe_inv, ← map_inv, ← map_inv]
    rw [hinv_eq]
    exact centerUnitsHom_awayEmb_mem_adelicOrderUnits D_inf 𝒪 v₀ a⁻¹ ha_inv w
  let K_conj : Subgroup (quatAwaySubgroup D_inf v₀) := K_away.map (MulAut.conj g_away).toMonoidHom
  have hK_conj_open : IsOpen (K_conj : Set (quatAwaySubgroup D_inf v₀)) := by
    have heq : (K_conj : Set (quatAwaySubgroup D_inf v₀)) = (fun x ↦ g_away⁻¹ * x * g_away) ⁻¹' (K_away : Set _) := by
      ext x; simp only [K_conj, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hkx⟩ ↦ by rw [← hkx]; simpa [mul_assoc] using hk,
        fun hx ↦ ⟨g_away⁻¹ * x * g_away, hx, by group⟩⟩
    rw [heq]; exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have _ : Finite (K_ord_away ⧸ (K_ord_away ⊓ K_conj).subgroupOf K_ord_away) :=
    finite_quot_inf_of_compact_open K_ord_away K_conj hK_ord_cpt hK_conj_open
  obtain ⟨i, j, hij, hqij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (⟨away_emb (D_inf.centerUnitsHom a), hca_mem⟩ ^ n) :
      K_ord_away ⧸ (K_ord_away ⊓ K_conj).subgroupOf K_ord_away))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hqij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let n : ℕ := j - i
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hlt
  have hpow_conj : away_emb (D_inf.centerUnitsHom (a ^ n)) ∈ K_conj := by
    have hmem := QuotientGroup.eq.mp hqij
    have hmem2 : ((⟨away_emb (D_inf.centerUnitsHom a), hca_mem⟩ : K_ord_away) ^ i)⁻¹ *
        ((⟨away_emb (D_inf.centerUnitsHom a), hca_mem⟩ : K_ord_away) ^ j) ∈ (K_ord_away ⊓ K_conj).subgroupOf K_ord_away := hmem
    have heq_n : (away_emb (D_inf.centerUnitsHom a)) ^ n =
        ((away_emb (D_inf.centerUnitsHom a)) ^ i)⁻¹ * (away_emb (D_inf.centerUnitsHom a)) ^ j := by
      rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [map_pow, map_pow, heq_n]; exact hmem2.2
  let an : Fˣ := a ^ n
  have han_stab : D_inf.centerUnitsHom an ∈ sjlStab away_emb K_away (elemCentralizer δ) g_away := by
    refine (mem_sjlStab_iff away_emb K_away (elemCentralizer δ) g_away _).mpr ⟨?_, ?_⟩
    · exact (quat_center_comm D_inf ⟨an, rfl⟩ δ).symm
    · obtain ⟨k, hk, hka⟩ := hpow_conj
      have hka' : g_away * k * g_away⁻¹ = away_emb (D_inf.centerUnitsHom an) := hka
      rw [← hka']; simpa [mul_assoc] using hk
  let z₀ : T_loc := loc_emb ⟨D_inf.centerUnitsHom an, (quat_center_comm D_inf ⟨an, rfl⟩ δ).symm⟩
  have hz₀_L : z₀ ∈ L_loc := ⟨⟨D_inf.centerUnitsHom an, _⟩, han_stab, rfl⟩
  have hz₀_val : z₀.1 = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap F (New.LocField v₀)).toMonoidHom an) := by
    apply Units.ext
    change φ_v₀ (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom an))).1 = _
    have h1 : (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom an))).1 =
        algebraMap (New.LocField v₀) (D_inf.atFinPlace v₀) (algebraMap F (New.LocField v₀) (an : F)) := by
      have han : ((D_inf.centerUnitsHom an : D_inf.Carrierˣ) : D_inf.Carrier) =
          (an : F) • (1 : D_inf.Carrier) := Algebra.algebraMap_eq_smul_one (an : F)
      have hre : (D_inf.centerUnitsHom an : D_inf.Carrierˣ).val.re = (an : F) := by simp [han]
      have hi : (D_inf.centerUnitsHom an : D_inf.Carrierˣ).val.imI = 0 := by simp [han]
      have hj : (D_inf.centerUnitsHom an : D_inf.Carrierˣ).val.imJ = 0 := by simp [han]
      have hk : (D_inf.centerUnitsHom an : D_inf.Carrierˣ).val.imK = 0 := by simp [han]
      rw [evalAt_diagEmb_sjl]; ext <;> simp [quatMap, hre, hi, hj, hk]
    rw [h1, AlgEquiv.commutes, Matrix.GeneralLinearGroup.coe_scalar]; rfl
  have hz₀_Z : z₀ ∈ Z_loc := Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
    change g.val * z₀.1.val = z₀.1.val * g.val
    rw [hz₀_val, Matrix.GeneralLinearGroup.coe_scalar]; exact (Algebra.commutes _ g.val).symm)
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ U)) := finite_locCent_quot_tree_elliptic v₀ hell U hU_open
  have hfin_Z : Finite (Z_loc ⧸ ((Z_loc ⊓ L_loc) ⊔ (Z_loc ⊓ U)).subgroupOf Z_loc) := by
    let sc : (New.LocField v₀)ˣ →* Z_loc :=
      { toFun c := ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c,
          Subgroup.mem_centralizer_iff.mpr fun g _ ↦ Units.ext (by
            rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
            exact (Algebra.commutes (c : New.LocField v₀) g.val).symm)⟩,
          Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
            change g.val * (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val =
              (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val * g.val
            rw [Matrix.GeneralLinearGroup.coe_scalar]; exact (Algebra.commutes (c : New.LocField v₀) g.val).symm)⟩
        map_one' := Subtype.ext <| Subtype.ext (map_one _)
        map_mul' _ _ := Subtype.ext <| Subtype.ext (map_mul _ _ _) }
    have hsc_surj : Function.Surjective sc := fun z ↦ by
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar z.2
      exact ⟨c, Subtype.ext <| Subtype.ext hc.symm⟩
    have hsc_cont : Continuous sc := by
      have hsc_m : Continuous fun c : (New.LocField v₀)ˣ ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val :=
        continuous_matrix fun i j ↦ by
          rw [show (fun c : (New.LocField v₀)ˣ ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) c).val i j) =
              fun c : (New.LocField v₀)ˣ ↦ (c : New.LocField v₀) * (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j by
            funext c; rw [Matrix.GeneralLinearGroup.coe_scalar]; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]
          exact Units.continuous_val.mul continuous_const
      refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hsc_m, ?_⟩) _) _
      have heq : (fun c : (New.LocField v₀)ˣ ↦ ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ : GL (Fin 2) (New.LocField v₀)).val) =
          fun c ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹).val := funext fun c ↦ by rw [map_inv]
      exact heq ▸ hsc_m.comp (Units.continuous_iff.mpr
        ⟨(Units.continuous_iff.mp continuous_id).2, Units.continuous_val⟩)
    let c₀ : (New.LocField v₀)ˣ := Units.map (algebraMap F (New.LocField v₀)).toMonoidHom an
    have hc₀_v : Valued.v (c₀ : New.LocField v₀) < 1 := by
      change Valued.v (algebraMap F (New.LocField v₀) ((a : F) ^ n)) < 1
      rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le ha_v₀ hn_pos.ne'
    let H_sc : Subgroup (New.LocField v₀)ˣ :=
      (((Z_loc ⊓ L_loc) ⊔ (Z_loc ⊓ U)).subgroupOf Z_loc).comap sc
    have hH_open : IsOpen (H_sc : Set (New.LocField v₀)ˣ) := by
      have hU_le : (U.comap (Z_loc.subtype.comp sc)) ≤ H_sc := fun c hc ↦
        Subgroup.mem_sup_right ⟨(sc c).2, hc⟩
      have hU_open' : IsOpen ((U.comap (Z_loc.subtype.comp sc) : Subgroup (New.LocField v₀)ˣ) :
          Set (New.LocField v₀)ˣ) :=
        hU_open.preimage (continuous_subtypeVal.comp hsc_cont)
      exact Subgroup.isOpen_mono hU_le hU_open'
    have hc₀_mem : c₀ ∈ H_sc := by
      have hsc_c₀ : sc c₀ = ⟨z₀, hz₀_Z⟩ := Subtype.ext <| Subtype.ext hz₀_val.symm
      change sc c₀ ∈ ((Z_loc ⊓ L_loc) ⊔ (Z_loc ⊓ U)).subgroupOf Z_loc
      rw [hsc_c₀]; exact Subgroup.mem_sup_left ⟨hz₀_Z, hz₀_L⟩
    have _ : Finite ((New.LocField v₀)ˣ ⧸ H_sc) :=
      finite_locField_units_quot_of_open_mem v₀ H_sc hH_open hc₀_mem hc₀_v
    exact Finite.of_surjective (QuotientGroup.lift H_sc ((QuotientGroup.mk' _).comp sc) fun c hc ↦
      (QuotientGroup.eq_one_iff _).mpr hc) fun q ↦ by
        induction q using Quotient.inductionOn' with | h z =>
        obtain ⟨c, rfl⟩ := hsc_surj z; exact ⟨QuotientGroup.mk c, rfl⟩
  let mapT : (T_loc ⧸ (L_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)) ×
      ((Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U)) := fun q ↦
    let q1 : T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U) := QuotientGroup.map (L_loc ⊔ U) (Z_loc ⊔ L_loc ⊔ U)
      (MonoidHom.id T_loc) (sup_le (le_sup_right.trans le_sup_left) le_sup_right) q
    let hd : q1.out⁻¹ * q.out ∈ Z_loc ⊔ L_loc ⊔ U := QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' q1).trans (congrArg (QuotientGroup.map (L_loc ⊔ U) (Z_loc ⊔ L_loc ⊔ U)
        (MonoidHom.id T_loc) (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) (QuotientGroup.out_eq' q)).symm)
    (q1, QuotientGroup.mk ⟨_, hd⟩)
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)) :=
    Finite.of_surjective (QuotientGroup.map (Z_loc ⊔ U) (Z_loc ⊔ L_loc ⊔ U) (MonoidHom.id T_loc)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
      fun q ↦ by induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
  have _ : Finite ((Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U)) := by
    let πZ : Z_loc →* (Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U) :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion (le_sup_left.trans le_sup_left))
    have hsurjZ : Function.Surjective πZ := fun q ↦ by
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨y, hy, u, hu, hyu⟩ := Subgroup.mem_sup.mp x.2
      obtain ⟨z, hz, l, hl, rfl⟩ := Subgroup.mem_sup.mp hy
      refine ⟨⟨z, hz⟩, QuotientGroup.eq.mpr ?_⟩
      change z⁻¹ * x.1 ∈ L_loc ⊔ U
      rw [show z⁻¹ * x.1 = l * u by rw [← hyu]; group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hu)
    have hkerZ : ((Z_loc ⊓ L_loc) ⊔ (Z_loc ⊓ U)).subgroupOf Z_loc ≤ πZ.ker := fun z hz ↦ by
      change (QuotientGroup.mk (Subgroup.inclusion (le_sup_left.trans le_sup_left) z) :
        (Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U)) = 1
      rw [QuotientGroup.eq_one_iff]
      obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp hz
      change z.1 ∈ L_loc ⊔ U
      rw [← show a * b = z.1 from hab]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha.2) (Subgroup.mem_sup_right hb.2)
    exact Finite.of_surjective (QuotientGroup.lift _ πZ hkerZ) fun q ↦
      let ⟨z, hz⟩ := hsurjZ q; ⟨QuotientGroup.mk z, hz⟩
  refine Finite.of_injective mapT fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [mapT] at h1 h2
  change ((_ : T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)).out⁻¹ * a.out)⁻¹ *
    ((_ : T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)).out⁻¹ * b.out) ∈ L_loc ⊔ U at h2
  rw [h1] at h2; rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  simpa [mul_assoc] using h2

end Lib.HilbertGalois.SJL