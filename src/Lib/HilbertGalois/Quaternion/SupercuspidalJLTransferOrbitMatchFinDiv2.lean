module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConjLoc
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinDiv
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinGL
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin2
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinScalar
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Division-algebra-side `L ⊔ U` finiteness and `localCentralizerIso` compatibility

Provides `finDiv_LU`, `localCentralizerIso_center_iff`, `localCentralizerIso_maps_Z_inf_U`,
and `finite_U_comm_localCentralizerIso`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
theorem finDiv_LU (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀)
    (K_away : Subgroup (quatAwaySubgroup D v₀))
    (hK_open : IsOpen (K_away : Set (quatAwaySubgroup D v₀)))
    {δ : D.Carrierˣ} (hnc : δ ∉ D.centerUnits)
    (g₁ : quatAwaySubgroup D v₀) (g : (D.atFinPlace v₀)ˣ) :
    Finite (divCent D v₀ δ ⧸
      (sjlLocImage (locEmbDiv D v₀) (divCent D v₀ δ)
          (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁) ⊔
        sjlU (divCent D v₀ δ) (divOrderUnits D 𝒪 v₀) g)) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  let T_loc := divCent D v₀ δ
  let Z_loc : Subgroup T_loc := (Subgroup.center (D.atFinPlace v₀)ˣ).subgroupOf T_loc
  let U := sjlU T_loc (divOrderUnits D 𝒪 v₀) g
  let L_loc := sjlLocImage (locEmbDiv D v₀) T_loc (sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁)
  have hU_open : IsOpen (U : Set T_loc) := (sjlU_divOrderUnits_open_compact D 𝒪 v₀ (locEmbDiv D v₀ δ) g).1
  let _ : CommGroup T_loc := localQuatCentralizerCommGroup (locEmbDiv_im_ne D v₀ hnc)
  obtain ⟨𝒪_d⟩ := D.exists_order
  obtain ⟨a, ha_away, ha_v₀⟩ := exists_v0_power_scalar v₀
  let K_ord_away : Subgroup (quatAwaySubgroup D v₀) :=
    (D.adelicOrderUnits 𝒪_d).comap (quatAwaySubgroup D v₀).subtype
  have hK_ord_cpt : IsCompact (K_ord_away : Set (quatAwaySubgroup D v₀)) := by
    have hclosed : IsClosed (quatAwaySubgroup D v₀ : Set D.QuatAdelic) := by
      have hT2 : T2Space (D.atFinPlace v₀) :=
        Topology.IsEmbedding.t2Space
          ⟨Topology.IsInducing.induced _, (QuaternionAlgebra.equivTuple _ 0 _).injective⟩
      have _ : T1Space (D.atFinPlace v₀)ˣ :=
        (Topology.IsEmbedding.mk Units.isInducing_embedProduct
          (Units.embedProduct_injective _)).t2Space.t1Space
      exact isClosed_singleton.preimage (continuous_evalAt_quat D v₀)
    have himg : Subtype.val '' (K_ord_away : Set (quatAwaySubgroup D v₀)) =
        (D.adelicOrderUnits 𝒪_d : Set D.QuatAdelic) ∩ (quatAwaySubgroup D v₀ : Set D.QuatAdelic) := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, K_ord_away, Subgroup.mem_comap,
        Subgroup.coe_subtype]
      exact ⟨fun ⟨z, hz, hze⟩ ↦ hze ▸ ⟨hz, z.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨y, h2⟩, h1, rfl⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (himg ▸ (D.isCompact_adelicOrderUnits 𝒪_d).inter_right hclosed)
  let _ := isTopologicalRing_adelicRing D
  have hca_mem : awayEmb D v₀ (D.centerUnitsHom a) ∈ K_ord_away := by
    change (awayEmb D v₀ (D.centerUnitsHom a)).1 ∈ D.adelicOrderUnits 𝒪_d
    intro w
    refine ⟨centerUnitsHom_awayEmb_mem_adelicOrderUnits D 𝒪_d v₀ a ha_away w, ?_⟩
    have ha_inv : ∀ w' : New.FinPlace F, w' ≠ v₀ →
        Valued.v (algebraMap F (New.LocField w') ((a⁻¹ : Fˣ) : F)) = 1 := fun w' hw' ↦ by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, ha_away w' hw', inv_one]
    have hinv_eq : ((awayEmb D v₀ (D.centerUnitsHom a)).1)⁻¹ =
        (awayEmb D v₀ (D.centerUnitsHom a⁻¹)).1 := by
      rw [← Subgroup.coe_inv, ← map_inv, ← map_inv]
    rw [hinv_eq]
    exact centerUnitsHom_awayEmb_mem_adelicOrderUnits D 𝒪_d v₀ a⁻¹ ha_inv w
  let K_conj : Subgroup (quatAwaySubgroup D v₀) := K_away.map (MulAut.conj g₁).toMonoidHom
  have hK_conj_open : IsOpen (K_conj : Set (quatAwaySubgroup D v₀)) := by
    have heq : (K_conj : Set (quatAwaySubgroup D v₀)) = (fun y ↦ g₁⁻¹ * y * g₁) ⁻¹' (K_away : Set _) := by
      ext y; simp only [K_conj, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Set.mem_preimage]
      exact ⟨fun ⟨k, hk, hkx⟩ ↦ by rw [← hkx]; simpa [mul_assoc] using hk, fun hy ↦ ⟨g₁⁻¹ * y * g₁, hy, by group⟩⟩
    rw [heq]; exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have _ : Finite (K_ord_away ⧸ (K_ord_away ⊓ K_conj).subgroupOf K_ord_away) :=
    finite_quot_inf_of_compact_open K_ord_away K_conj hK_ord_cpt hK_conj_open
  obtain ⟨i, j, hij, hqij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (⟨awayEmb D v₀ (D.centerUnitsHom a), hca_mem⟩ ^ n) :
      K_ord_away ⧸ (K_ord_away ⊓ K_conj).subgroupOf K_ord_away))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hqij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let n : ℕ := j - i
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hlt
  have hpow_conj : awayEmb D v₀ (D.centerUnitsHom (a ^ n)) ∈ K_conj := by
    have hmem2 := QuotientGroup.eq.mp hqij
    have heq_n : (awayEmb D v₀ (D.centerUnitsHom a)) ^ n =
        ((awayEmb D v₀ (D.centerUnitsHom a)) ^ i)⁻¹ * (awayEmb D v₀ (D.centerUnitsHom a)) ^ j := by
      rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [map_pow, map_pow, heq_n]; exact hmem2.2
  let an : Fˣ := a ^ n
  have han_stab : D.centerUnitsHom an ∈ sjlStab (awayEmb D v₀) K_away (elemCentralizer δ) g₁ := by
    refine (mem_sjlStab_iff (awayEmb D v₀) K_away (elemCentralizer δ) g₁ _).mpr ⟨?_, ?_⟩
    · exact (quat_center_comm D ⟨an, rfl⟩ δ).symm
    · obtain ⟨k, hk, hka⟩ := hpow_conj; rw [← hka]; simpa [mul_assoc] using hk
  let z₀ : T_loc := ⟨locEmbDiv D v₀ (D.centerUnitsHom an),
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, ← map_mul, quat_center_comm D ⟨an, rfl⟩ δ, map_mul]⟩
  have hz₀_L : z₀ ∈ L_loc := ⟨D.centerUnitsHom an, han_stab, rfl⟩
  have hz₀_val : z₀.1 = Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom
      (Units.map (algebraMap F (New.LocField v₀)).toMonoidHom an) := Units.ext <| by
    change (D.evalAt v₀ (D.diagEmb (D.centerUnitsHom an))).1 = _
    have han : ((D.centerUnitsHom an : D.Carrierˣ) : D.Carrier) =
        (an : F) • (1 : D.Carrier) := Algebra.algebraMap_eq_smul_one (an : F)
    have hre : (D.centerUnitsHom an : D.Carrierˣ).val.re = (an : F) := by simp [han]
    have hi : (D.centerUnitsHom an : D.Carrierˣ).val.imI = 0 := by simp [han]
    have hj : (D.centerUnitsHom an : D.Carrierˣ).val.imJ = 0 := by simp [han]
    have hk : (D.centerUnitsHom an : D.Carrierˣ).val.imK = 0 := by simp [han]
    rw [evalAt_diagEmb_sjl]; ext <;> simp [quatMap, hre, hi, hj, hk]
  have hz₀_Z : z₀ ∈ Z_loc := Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
    change g.1 * z₀.1.1 = z₀.1.1 * g.1
    rw [hz₀_val]; exact (Algebra.commutes _ g.1).symm)
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ U)) := finDiv_H_aux D 𝒪 v₀ hram (locEmbDiv D v₀ δ) U hU_open
  have hfin_Z : Finite (Z_loc ⧸ ((Z_loc ⊓ L_loc) ⊔ (Z_loc ⊓ U)).subgroupOf Z_loc) := by
    let sc : (New.LocField v₀)ˣ →* Z_loc :=
      { toFun c := ⟨⟨Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom c,
          Subgroup.mem_centralizer_iff.mpr fun g _ ↦ Units.ext (by
            change g.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 =
              algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 * g.1
            exact (Algebra.commutes _ g.1).symm)⟩,
          Subgroup.mem_center_iff.mpr fun g ↦ Units.ext (by
            change g.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 =
              algebraMap (New.LocField v₀) (D.atFinPlace v₀) c.1 * g.1
            exact (Algebra.commutes _ g.1).symm)⟩
        map_one' := Subtype.ext <| Subtype.ext (map_one _)
        map_mul' _ _ := Subtype.ext <| Subtype.ext (map_mul _ _ _) }
    have hsc_surj : Function.Surjective sc := fun z ↦ by
      obtain ⟨c, hc⟩ := div_center_eq_scalar D v₀ z.2
      exact ⟨c, Subtype.ext <| Subtype.ext hc.symm⟩
    have hsc_cont : Continuous sc := by
      have hm : Continuous (algebraMap (New.LocField v₀) (D.atFinPlace v₀)) := by
        rw [continuous_induced_rng]; refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      exact Continuous.subtype_mk (Continuous.subtype_mk (Continuous.units_map _ hm) _) _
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
  let hle_ZU_top : Z_loc ⊔ U ≤ Z_loc ⊔ L_loc ⊔ U := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  let hle_LU_top : L_loc ⊔ U ≤ Z_loc ⊔ L_loc ⊔ U := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  let toQ : (T_loc ⧸ (L_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)) :=
    Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)))
      fun a b hab ↦ QuotientGroup.eq.mpr (hle_LU_top (QuotientGroup.leftRel_apply.mp hab))
  let mapT : (T_loc ⧸ (L_loc ⊔ U)) → (T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)) ×
      ((Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U)) := fun q ↦
    let q1 := toQ q
    have hq_out : toQ (QuotientGroup.mk q.out) = QuotientGroup.mk q.out := rfl
    let hd : q1.out⁻¹ * q.out ∈ Z_loc ⊔ L_loc ⊔ U := QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' q1).trans (by rw [← hq_out, QuotientGroup.out_eq']))
    (q1, QuotientGroup.mk ⟨_, hd⟩)
  have _ : Finite (T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)) :=
    Finite.of_surjective
      (Quotient.lift (fun y : T_loc ↦ (QuotientGroup.mk y : T_loc ⧸ (Z_loc ⊔ L_loc ⊔ U)))
        fun a b hab ↦ QuotientGroup.eq.mpr (hle_ZU_top (QuotientGroup.leftRel_apply.mp hab)))
      fun q ↦ by induction q using Quotient.inductionOn' with | h y => exact ⟨QuotientGroup.mk y, rfl⟩
  have _ : Finite ((Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U)) := by
    let πZ : Z_loc → (Z_loc ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (Z_loc ⊔ L_loc ⊔ U) :=
      fun z ↦ QuotientGroup.mk (Subgroup.inclusion (le_sup_left.trans le_sup_left) z)
    have hsurjZ : Function.Surjective πZ := fun q ↦ by
      induction q using Quotient.inductionOn' with | h y =>
      have _ : (Z_loc ⊔ L_loc).Normal :=
        ⟨fun x hx y ↦ by rw [mul_comm, inv_mul_cancel_left]; exact hx⟩
      have _ : Z_loc.Normal :=
        ⟨fun x hx y ↦ by rw [mul_comm, inv_mul_cancel_left]; exact hx⟩
      have hy2 : y.1 ∈ (Z_loc ⊔ L_loc) ⊔ U := y.2
      obtain ⟨w, hw, u, hu, hwu⟩ := Subgroup.mem_sup.mp hy2
      obtain ⟨z, hz, l, hl, rfl⟩ := Subgroup.mem_sup.mp hw
      refine ⟨⟨z, hz⟩, QuotientGroup.eq.mpr ?_⟩
      change z⁻¹ * y.1 ∈ L_loc ⊔ U
      rw [show z⁻¹ * y.1 = l * u by rw [← hwu]; group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hu)
    refine Finite.of_surjective
      (Quotient.lift (s := QuotientGroup.leftRel ((Z_loc ⊓ L_loc ⊔ Z_loc ⊓ U).subgroupOf Z_loc))
        πZ fun a b hab ↦ QuotientGroup.eq.mpr ?_)
      fun q ↦ let ⟨z, hz⟩ := hsurjZ q; ⟨QuotientGroup.mk z, hz⟩
    have _ : (Z_loc ⊓ L_loc).Normal :=
      ⟨fun x hx y ↦ by rw [mul_comm, inv_mul_cancel_left]; exact hx⟩
    have hab' : (a⁻¹ * b).1 ∈ Z_loc ⊓ L_loc ⊔ Z_loc ⊓ U :=
      QuotientGroup.leftRel_apply (s := (Z_loc ⊓ L_loc ⊔ Z_loc ⊓ U).subgroupOf Z_loc) |>.mp hab
    obtain ⟨x₁, hx₁, x₂, hx₂, hprod⟩ := Subgroup.mem_sup.mp hab'
    change a.1⁻¹ * b.1 ∈ L_loc ⊔ U
    rw [show a.1⁻¹ * b.1 = (a⁻¹ * b).1 from rfl, ← hprod]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hx₁.2) (Subgroup.mem_sup_right hx₂.2)
  refine Finite.of_injective mapT fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [mapT] at h1 h2
  change ((toQ a).out⁻¹ * a.out)⁻¹ * ((toQ b).out⁻¹ * b.out) ∈ L_loc ⊔ U at h2
  rw [h1] at h2
  have h_eq : ((toQ b).out⁻¹ * a.out)⁻¹ * ((toQ b).out⁻¹ * b.out) = a.out⁻¹ * b.out := by
    rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [h_eq] at h2
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
  exact h2

/-! ### Compatibility of `localCentralizerIso` with centers and integral units -/

omit [IsTotallyReal F] in
theorem localCentralizerIso_center_iff {D : QuatAlg F} {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val)
    (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))) :
    x.1 ∈ Subgroup.center (GL (Fin 2) (New.LocField v₀)) ↔
      (localCentralizerIso hnc_γ hnc_δ htr hnrd x).1 ∈ Subgroup.center (D.atFinPlace v₀)ˣ := by
  obtain ⟨a, b, hab⟩ := mat_comm_eq_lin_comb hnc_γ
    (congrArg Units.val (Subgroup.mem_centralizer_iff.mp x.2 γ rfl).symm)
  have hlin := localCentralizerIso_apply_lin hnc_γ hnc_δ htr hnrd x hab
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := gl2_center_eq_scalar hx
    have hc' : c.1 • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + (0 : New.LocField v₀) • γ.val =
        a • 1 + b • γ.val := by
      rw [← hab, hc, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    obtain ⟨_, hbc⟩ := mat_lin_comb_unique hnc_γ hc'
    refine Subgroup.mem_center_iff.mpr fun g ↦ Units.ext ?_
    change g.1 * ((localCentralizerIso hnc_γ hnc_δ htr hnrd x).1).1 =
      ((localCentralizerIso hnc_γ hnc_δ htr hnrd x).1).1 * g.1
    rw [hlin, ← hbc, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes a g.1).symm
  · intro hy
    obtain ⟨c, hc⟩ := div_center_eq_scalar D v₀ hy
    have hc' : (c.1 • (1 : D.atFinPlace v₀) + (0 : New.LocField v₀) • δ.val) = a • 1 + b • δ.val := by
      rw [← hlin, hc]; simp [Algebra.algebraMap_eq_smul_one]
    obtain ⟨_, hbc⟩ := quat_lin_comb_unique hnc_δ hc'
    refine Subgroup.mem_center_iff.mpr fun g ↦ Units.ext ?_
    change g.val * x.1.val = x.1.val * g.val
    rw [hab, ← hbc, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes a g.val).symm

omit [IsTotallyReal F] in
theorem localCentralizerIso_maps_Z_inf_U {D : QuatAlg F} (𝒪 : D.QuatOrder) {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val)
    (x : Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))
    (hx : x.1 ∈ Subgroup.center (GL (Fin 2) (New.LocField v₀))) :
    x ∈ sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ↔
      localCentralizerIso hnc_γ hnc_δ htr hnrd x ∈
        sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1 := by
  obtain ⟨c, hc⟩ := gl2_center_eq_scalar hx
  have hlin : (localCentralizerIso hnc_γ hnc_δ htr hnrd x).1 =
      Units.map (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).toMonoidHom c := Units.ext <| by
    have hx_lin : x.1.val = c.1 • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + (0 : New.LocField v₀) • γ.val := by
      rw [hc, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [localCentralizerIso_apply_lin hnc_γ hnc_δ htr hnrd x hx_lin]
    simp [Algebra.algebraMap_eq_smul_one]
  have hGL : x ∈ sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ↔
      Valued.v (c : New.LocField v₀) = 1 := by
    simp only [sjlU, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one, exists_eq_right]
    have hsc_inv_val : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹).val =
        Matrix.diagonal fun _ : Fin 2 ↦ (c⁻¹ : (New.LocField v₀)ˣ).val :=
      congrArg (fun M : GL (Fin 2) (New.LocField v₀) ↦ M.val)
        (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) c).symm
    rw [hc, New.mem_intGL]
    constructor
    · rintro ⟨h1, h2⟩
      have hv1 : Valued.v (c : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp (by simpa using h1 0 0)
      have h2' : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹).val 0 0 ∈ (New.LocInt v₀).toSubring :=
        h2 0 0
      rw [hsc_inv_val] at h2'
      have hv2 : Valued.v (c⁻¹ : (New.LocField v₀)ˣ).val ≤ 1 :=
        New.mem_LocInt.mp (by simpa using h2')
      rw [Units.val_inv_eq_inv_val, map_inv₀] at hv2
      exact le_antisymm hv1 (not_lt.mp fun hlt ↦ ((mul_le_of_le_one_right zero_le hv2).trans_lt hlt).ne
        (mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr c.ne_zero)))
    · intro hv
      have hc1 : (c : New.LocField v₀) ∈ New.LocInt v₀ := New.mem_LocInt.mpr hv.le
      have hc2 : (c⁻¹ : (New.LocField v₀)ˣ).val ∈ New.LocInt v₀ := by
        rw [New.mem_LocInt, Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [hc1]
      · change ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹).val i j ∈ (New.LocInt v₀).toSubring
        rw [hsc_inv_val]
        fin_cases i <;> fin_cases j
        · simpa using hc2
        · simp
        · simp
        · simpa using hc2
  have hDiv : localCentralizerIso hnc_γ hnc_δ htr hnrd x ∈
      sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1 ↔
      Valued.v (c : New.LocField v₀) = 1 := by
    simp only [sjlU, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one, exists_eq_right]
    rw [hlin]
    change (_ ∈ D.localOrder 𝒪 v₀ ∧ _ ∈ D.localOrder 𝒪 v₀) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have hn1 := New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D 𝒪 v₀ h1).2
      have hn2 := New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D 𝒪 v₀ h2).2
      have hsq1 : Valued.v ((c : New.LocField v₀) ^ 2) ≤ 1 := by simpa [quatNrd, sq] using hn1
      have hsq2 : Valued.v (((c⁻¹ : (New.LocField v₀)ˣ) : New.LocField v₀) ^ 2) ≤ 1 := by
        simpa [quatNrd, sq] using hn2
      have hv1 : Valued.v (c : New.LocField v₀) ≤ 1 := by
        by_contra! hgt
        exact hsq1.not_gt (by rw [map_pow]; exact one_lt_pow₀ hgt two_ne_zero)
      have hv2 : Valued.v (c⁻¹ : (New.LocField v₀)ˣ).val ≤ 1 := by
        by_contra! hgt
        exact hsq2.not_gt (by rw [map_pow]; exact one_lt_pow₀ hgt two_ne_zero)
      rw [Units.val_inv_eq_inv_val, map_inv₀] at hv2
      exact le_antisymm hv1 (not_lt.mp fun hlt ↦ ((mul_le_of_le_one_right zero_le hv2).trans_lt hlt).ne
        (mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr c.ne_zero)))
    · intro hv
      have hc1 : (c : New.LocField v₀) ∈ New.LocInt v₀ := New.mem_LocInt.mpr hv.le
      have hc2 : (c⁻¹ : (New.LocField v₀)ˣ).val ∈ New.LocInt v₀ := by
        rw [New.mem_LocInt, Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
      exact ⟨Subring.subset_closure (Or.inl ⟨(⟨_, hc1⟩ : New.LocInt v₀), rfl⟩),
        Subring.subset_closure (Or.inl ⟨(⟨_, hc2⟩ : New.LocInt v₀), rfl⟩)⟩
  exact hGL.trans hDiv.symm

omit [IsTotallyReal F] in
/-- Commensurability of `U₁ = Z_γ ∩ GL₂(𝓞)` and the pullback of `Z_δ ∩ 𝓞_Dˣ` under
`localCentralizerIso`. -/
theorem finite_U_comm_localCentralizerIso {D : QuatAlg F} (𝒪 : D.QuatOrder) {v₀ : New.FinPlace F}
    {γ : GL (Fin 2) (New.LocField v₀)} {δ : (D.atFinPlace v₀)ˣ}
    (hnc_γ : ¬ ∃ c : New.LocField v₀, γ.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)))
    (hnc_δ : δ.val.imI ≠ 0 ∨ δ.val.imJ ≠ 0 ∨ δ.val.imK ≠ 0)
    (htr : Matrix.trace γ.val = quatTrd δ.val) (hnrd : (γ.det : New.LocField v₀) = quatNrd δ.val) :
    Finite (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⧸
      (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⊓
        (sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1).comap
          (localCentralizerIso hnc_γ hnc_δ htr hnrd).toMonoidHom).subgroupOf _) ∧
    Finite ((sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1).comap
        (localCentralizerIso hnc_γ hnc_δ htr hnrd).toMonoidHom ⧸
      (sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1 ⊓
        (sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1).comap
          (localCentralizerIso hnc_γ hnc_δ htr hnrd).toMonoidHom).subgroupOf _) := by
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v₀) := isTopologicalRing_localQuat D v₀
  let e := localCentralizerIso hnc_γ hnc_δ htr hnrd
  have he_hom : IsHomeomorph e := isHomeomorph_localCentralizerIso hnc_γ hnc_δ htr hnrd
  obtain ⟨hc, invf, hl, hr, hinv_c⟩ := isHomeomorph_iff_exists_inverse.mp he_hom
  let U_GL := sjlU (Subgroup.centralizer {γ}) (New.localIntGL (Fin 2) v₀) 1
  let U_Div := sjlU (Subgroup.centralizer {δ}) (divOrderUnits D 𝒪 v₀) 1
  let U_Div_pb := U_Div.comap e.toMonoidHom
  obtain ⟨hGL_open, hGL_cpt⟩ := sjlU_localIntGL_open_compact v₀ γ 1
  obtain ⟨hDiv_open, hDiv_cpt⟩ := sjlU_divOrderUnits_open_compact D 𝒪 v₀ δ 1
  have hpb_open : IsOpen (U_Div_pb : Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))) := by
    change IsOpen (e ⁻¹' (U_Div : Set _))
    exact hDiv_open.preimage hc
  have hpb_cpt : IsCompact (U_Div_pb : Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))) := by
    have heq : (U_Div_pb : Set _) = invf '' (U_Div : Set _) := by
      ext y; exact ⟨fun hy ↦ ⟨e y, hy, hl y⟩, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by
        change e (invf z) ∈ U_Div; rw [hr z]; exact hz⟩
    rw [heq]; exact hDiv_cpt.image hinv_c
  refine ⟨finite_quot_inf_of_compact_open U_GL U_Div_pb hGL_cpt hpb_open, ?_⟩
  rw [inf_comm]
  exact finite_quot_inf_of_compact_open U_Div_pb U_GL hpb_cpt hGL_open

end Lib.HilbertGalois.SJL
