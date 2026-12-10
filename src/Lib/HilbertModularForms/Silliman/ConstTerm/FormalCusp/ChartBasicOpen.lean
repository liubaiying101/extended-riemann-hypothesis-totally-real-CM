module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Basic-Open and Open-Subscheme Restriction of `FormalCuspChartData`

Provides:
1. `FormalCuspChartData.restrictBasicOpen`: shrinks `D.W` to `Y.basicOpen s` when `D.c ∈ Y.basicOpen s`.
2. `FormalCuspChartData.restrictBasicOpen_app_res`: compatibility of `φ` with restriction to `Y.basicOpen s`.
3. `FormalCuspChartData.restrictToOpen`: restricts `D` to any open subscheme `V` with `D.W ≤ V`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section BasicOpenRestrict

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

/-- Shrinks a `FormalCuspChartData` to a basic open `Y.basicOpen s ≤ D.W` containing `D.c`. -/
def FormalCuspChartData.restrictBasicOpen (D : FormalCuspChartData (F := F) O toBase)
    (s : Γ(Y, D.W)) (hcs : D.c ∈ Y.basicOpen s) :
    FormalCuspChartData (F := F) O toBase := by
  let W' := Y.basicOpen s
  have hW' : IsAffineOpen W' := D.hW.basicOpen s
  have hW'_le : W' ≤ D.W := Y.basicOpen_le s
  let res : Γ(Y, D.W) →+* Γ(Y, W') := (Y.presheaf.map (homOfLE hW'_le).op).hom
  letI : Algebra Γ(Y, D.W) Γ(Y, W') := res.toAlgebra
  haveI : IsLocalization.Away s Γ(Y, W') := D.hW.isLocalization_basicOpen s
  have hs_germ : IsUnit (Y.presheaf.germ D.W D.c D.hc_mem s) :=
    (Y.mem_basicOpen s D.c D.hc_mem).mp hcs
  have hs_unit : IsUnit (D.φ s) := by
    rw [← D.hψ_germ s]; exact hs_germ.map D.ψ
  let φ' : Γ(Y, W') →+* D.T := IsLocalization.Away.lift s hs_unit
  have hφ'_res (a : Γ(Y, D.W)) : φ' (res a) = D.φ a :=
    IsLocalization.Away.lift_eq s hs_unit a
  have hφ'_inj : Function.Injective φ' := by
    intro x y hxy
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj s x
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj s y
    have ha' : x * res s ^ m = res a := ha
    have hb' : y * res s ^ n = res b := hb
    have hpow_eq : D.φ (a * s ^ n) = D.φ (b * s ^ m) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← hφ'_res a, ← hφ'_res b, ← hφ'_res s]
      have ha'' := congrArg φ' ha'
      have hb'' := congrArg φ' hb'
      simp only [map_mul, map_pow] at ha'' hb''
      rw [← ha'', ← hb'', hxy]
      ring
    have hab : a * s ^ n = b * s ^ m := D.hφ_inj hpow_eq
    have hres_pow : res a * res (s ^ n) = res b * res (s ^ m) := by
      rw [← map_mul, ← map_mul, hab]
    have hmul : x * res s ^ (m + n) = y * res s ^ (m + n) := by
      calc x * res s ^ (m + n)
          = (x * res s ^ m) * res (s ^ n) := by rw [map_pow, pow_add]; ring
        _ = res a * res (s ^ n) := by rw [ha']
        _ = res b * res (s ^ m) := hres_pow
        _ = (y * res s ^ n) * res (s ^ m) := by rw [hb']
        _ = y * res s ^ (m + n) := by rw [map_pow, pow_add]; ring
    have hu : IsUnit (res s ^ (m + n)) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, W')) s).pow (m + n)
    exact hu.mul_right_cancel hmul
  have hφ'_base (o : O) : φ' (openBaseRingHom toBase W' o) = FormalRingQ0Lat.constHom O o := by
    have hres_base : res (openBaseRingHom toBase D.W o) = openBaseRingHom toBase W' o :=
      ConcreteCategory.congr_hom (Y.presheaf.map_comp D.W.leTop.op (homOfLE hW'_le).op).symm _
    rw [← hres_base, hφ'_res, D.hφ_base]
  have hψ_germ' (a : Γ(Y, W')) : D.ψ (Y.presheaf.germ W' D.c hcs a) = φ' a := by
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj s a
    have hb' : a * res s ^ m = res b := hb
    have hgerm_s : Y.presheaf.germ W' D.c hcs (res s) = Y.presheaf.germ D.W D.c D.hc_mem s :=
      Y.presheaf.germ_res_apply (homOfLE hW'_le) D.c hcs s
    have hgerm_b : Y.presheaf.germ W' D.c hcs (res b) = Y.presheaf.germ D.W D.c D.hc_mem b :=
      Y.presheaf.germ_res_apply (homOfLE hW'_le) D.c hcs b
    have h1 : Y.presheaf.germ W' D.c hcs a * Y.presheaf.germ D.W D.c D.hc_mem s ^ m =
        Y.presheaf.germ D.W D.c D.hc_mem b := by
      rw [← hgerm_s, ← map_pow, ← map_mul, ← hgerm_b, hb']
    have h2 : D.ψ (Y.presheaf.germ W' D.c hcs a) * D.φ s ^ m = φ' a * D.φ s ^ m := by
      have h3 := congrArg D.ψ h1
      rw [map_mul, map_pow, D.hψ_germ, D.hψ_germ] at h3
      rw [h3, ← hφ'_res b, ← hb', map_mul, map_pow, hφ'_res s]
    exact (hs_unit.pow m).mul_right_cancel h2
  exact
    { L := D.L
      M_hi := D.M_hi
      hL := D.hL
      U := D.U
      hU := D.hU
      hUL := D.hUL
      W := W'
      hW := hW'
      φ := φ'
      hφ_inj := hφ'_inj
      hφ_base := hφ'_base
      c := D.c
      hc_mem := hcs
      ψ := D.ψ
      hψ_inj := D.hψ_inj
      hψ_germ := hψ_germ'
      hϖ_compat := D.hϖ_compat
      hint := D.hint
      hinj := D.hinj }

theorem FormalCuspChartData.restrictBasicOpen_app_res {D : FormalCuspChartData (F := F) O toBase}
    {s : Γ(Y, D.W)} {hcs : D.c ∈ Y.basicOpen s} (a : Γ(Y, D.W)) :
    (D.restrictBasicOpen s hcs).φ (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op a) = D.φ a := by
  dsimp only [FormalCuspChartData.restrictBasicOpen]
  let _ : Algebra Γ(Y, D.W) Γ(Y, Y.basicOpen s) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom.toAlgebra
  have _ : IsLocalization.Away s Γ(Y, Y.basicOpen s) := D.hW.isLocalization_basicOpen s
  exact IsLocalization.Away.lift_eq s _ a

/-- Restricts `D` onto an open subscheme `V : Y.Opens` with `D.W ≤ V`. -/
def FormalCuspChartData.restrictToOpen (D : FormalCuspChartData (F := F) O toBase)
    (V : Y.Opens) (hWV : D.W ≤ V) :
    FormalCuspChartData (F := F) O (V.ι ≫ toBase) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let W_V : V.toScheme.Opens := V.ι ⁻¹ᵁ D.W
  have himg : V.ι ''ᵁ W_V = D.W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι, inf_of_le_right hWV]
  have hW_V : IsAffineOpen W_V := by
    have : IsAffine D.W.toScheme := D.hW
    let j_WV : D.W.toScheme ⟶ V.toScheme := Y.homOfLE hWV
    have hW_V_eq : W_V = j_WV.opensRange := TopologicalSpace.Opens.ext <| Set.ext fun v ↦
      ⟨fun hv ↦ ⟨⟨V.ι v, hv⟩, V.ι.isOpenEmbedding.injective (by
        have hcomp : V.ι (j_WV ⟨V.ι v, hv⟩) = (j_WV ≫ V.ι) ⟨V.ι v, hv⟩ := rfl
        rw [hcomp, Y.homOfLE_ι hWV]; rfl)⟩,
       fun ⟨w, hw⟩ ↦ by
        rw [← hw]
        show j_WV w ∈ V.ι ⁻¹ᵁ D.W
        rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Y.homOfLE_ι hWV]
        exact w.2⟩
    rw [hW_V_eq]
    exact isAffineOpen_opensRange j_WV
  let isoΓ : Γ(Y, D.W) ≅ Γ(V.toScheme, W_V) :=
    Y.presheaf.mapIso (eqToIso himg).op ≪≫ V.ι.appIso W_V
  have hiso_hom : isoΓ.hom = V.ι.app D.W := by
    dsimp only [isoΓ, Iso.trans_hom, Functor.mapIso_hom]
    rw [Scheme.Hom.appIso_hom]
    change Y.presheaf.map (eqToHom himg).op ≫ V.ι.appLE (V.ι ''ᵁ W_V) W_V _ = V.ι.app D.W
    rw [Scheme.Hom.appLE, ← Category.assoc, V.ι.naturality (eqToHom himg).op,
      Category.assoc, ← V.toScheme.presheaf.map_comp, ← op_comp,
      Subsingleton.elim (homOfLE (V.ι.preimage_image_eq W_V).ge ≫ _) (𝟙 _),
      op_id, V.toScheme.presheaf.map_id, Category.comp_id]
  have : IsIso (V.ι.app D.W) := by rw [← hiso_hom]; infer_instance
  let φ_V : Γ(V.toScheme, W_V) →+* D.T := D.φ.comp (inv (V.ι.app D.W)).hom
  have hφ_V_inj : Function.Injective φ_V :=
    D.hφ_inj.comp (ConcreteCategory.bijective_of_isIso (inv (V.ι.app D.W))).1
  have hbase_app (o : O) :
      V.ι.app D.W (openBaseRingHom toBase D.W o) = openBaseRingHom (V.ι ≫ toBase) W_V o := by
    have hnat := V.ι.naturality D.W.leTop.op
    have hlhs : V.ι.app D.W (openBaseRingHom toBase D.W o) =
        V.toScheme.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map D.W.leTop).op
          (V.ι.app ⊤ (toBase.app ⊤ ((Scheme.ΓSpecIso (.of O)).inv o))) := by
      change (Y.presheaf.map D.W.leTop.op ≫ V.ι.app D.W)
          (toBase.app ⊤ ((Scheme.ΓSpecIso (.of O)).inv o)) = _
      rw [hnat]; rfl
    rw [hlhs]
    change V.toScheme.presheaf.map ((TopologicalSpace.Opens.map V.ι.base).map D.W.leTop).op
        ((toBase.app ⊤ ≫ V.ι.app ⊤) ((Scheme.ΓSpecIso (.of O)).inv o)) =
      V.toScheme.presheaf.map W_V.leTop.op
        (((V.ι ≫ toBase).app ⊤) ((Scheme.ΓSpecIso (.of O)).inv o))
    congr 1
  have hφ_V_base (o : O) :
      φ_V (openBaseRingHom (V.ι ≫ toBase) W_V o) = FormalRingQ0Lat.constHom O o := by
    rw [← hbase_app o]
    change D.φ ((V.ι.app D.W ≫ inv (V.ι.app D.W)) (openBaseRingHom toBase D.W o)) = _
    rw [IsIso.hom_inv_id, ConcreteCategory.id_apply, D.hφ_base]
  let c_V : V.toScheme := ⟨D.c, hWV D.hc_mem⟩
  have hc_V_mem : c_V ∈ W_V := D.hc_mem
  let st : V.toScheme.presheaf.stalk c_V →+* Y.presheaf.stalk D.c :=
    (inv (V.ι.stalkMap c_V)).hom
  let st_inv : Y.presheaf.stalk D.c →+* V.toScheme.presheaf.stalk c_V :=
    (V.ι.stalkMap c_V).hom
  have hst_comp : st.comp st_inv = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.hom_inv_id (V.ι.stalkMap c_V))
  have hst_inv_comp : st_inv.comp st = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.inv_hom_id (V.ι.stalkMap c_V))
  have : IsLocalHom st := ⟨fun a ha ↦ by
    have : IsUnit (st_inv (st a)) := ha.map st_inv
    rwa [← RingHom.comp_apply, hst_inv_comp, RingHom.id_apply] at this⟩
  have : IsLocalHom st_inv := ⟨fun a ha ↦ by
    have : IsUnit (st (st_inv a)) := ha.map st
    rwa [← RingHom.comp_apply, hst_comp, RingHom.id_apply] at this⟩
  let ψ_V : V.toScheme.presheaf.stalk c_V →+* D.T := D.ψ.comp st
  have : IsLocalHom D.ψ := D.instLocal
  have : IsLocalHom ψ_V := RingHom.isLocalHom_comp D.ψ st
  have hψ_V_inj : Function.Injective ψ_V :=
    D.hψ_inj.comp (ConcreteCategory.bijective_of_isIso (inv (V.ι.stalkMap c_V))).1
  have hψ_V_germ (a : Γ(V.toScheme, W_V)) :
      ψ_V (V.toScheme.presheaf.germ W_V c_V hc_V_mem a) = φ_V a := by
    have hsg0 := Scheme.Hom.germ_stalkMap V.ι D.W c_V (show V.ι c_V ∈ D.W from D.hc_mem)
    have hsg : V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ D.W) c_V hc_V_mem ≫ inv (V.ι.stalkMap c_V) =
        inv (V.ι.app D.W) ≫ Y.presheaf.germ D.W (V.ι c_V) D.hc_mem := by
      rw [IsIso.comp_inv_eq, Category.assoc, hsg0, ← Category.assoc, IsIso.inv_hom_id,
        Category.id_comp]
    have h1 := ConcreteCategory.congr_hom hsg a
    change D.ψ ((V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ D.W) c_V hc_V_mem ≫
        inv (V.ι.stalkMap c_V)) a) = _
    rw [h1]
    change D.ψ (Y.presheaf.germ D.W D.c D.hc_mem ((inv (V.ι.app D.W)).hom a)) = _
    rw [D.hψ_germ]; rfl
  have hϖ_V (o : O) :
      ψ_V (V.toScheme.presheaf.germ ⊤ c_V trivial
          ((V.ι ≫ toBase).appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
        FormalRingQ0Lat.constHom O o := by
    have hcomp : (V.ι ≫ toBase).appTop ((Scheme.ΓSpecIso (.of O)).inv o) =
        V.ι.app ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o)) := rfl
    rw [hcomp]
    have hsg0 := Scheme.Hom.germ_stalkMap V.ι ⊤ c_V (show V.ι c_V ∈ ⊤ from trivial)
    have hsg : (V.ι.app ⊤ ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ ⊤) c_V trivial) ≫
          inv (V.ι.stalkMap c_V) =
        Y.presheaf.germ ⊤ (V.ι c_V) trivial := by
      rw [← hsg0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h1 := ConcreteCategory.congr_hom hsg (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))
    change D.ψ (((V.ι.app ⊤ ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ ⊤) c_V trivial) ≫
        inv (V.ι.stalkMap c_V)) _) = _
    rw [h1]
    exact D.hϖ_compat o
  have hle_st : (maximalIdeal (V.toScheme.presheaf.stalk c_V)).map st ≤
      maximalIdeal (Y.presheaf.stalk D.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st x hu)
  have hle_inv : (maximalIdeal (Y.presheaf.stalk D.c)).map st_inv ≤
      maximalIdeal (V.toScheme.presheaf.stalk c_V) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st_inv x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (V.toScheme.presheaf.stalk c_V))
    (maximalIdeal (Y.presheaf.stalk D.c)) st hle_st
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk D.c))
    (maximalIdeal (V.toScheme.presheaf.stalk c_V)) st_inv hle_inv
  have hcomp_hat : formalRingQ0LatAdicLiftHom ψ_V =
      (formalRingQ0LatAdicLiftHom D.ψ).comp f_hat :=
    formalRingQ0LatAdicLiftHom_comp_liftQuot st hle_st D.ψ
  have hψ_eq_D : ψ_V.comp st_inv = D.ψ := by
    change (D.ψ.comp st).comp st_inv = D.ψ
    rw [RingHom.comp_assoc, hst_comp, RingHom.comp_id]
  have hcomp_id : (formalRingQ0LatAdicLiftHom ψ_V).comp g_hat =
      formalRingQ0LatAdicLiftHom D.ψ := by
    rw [← formalRingQ0LatAdicLiftHom_comp_liftQuot st_inv hle_inv ψ_V]
    simp only [hψ_eq_D]
  have hfg : Function.LeftInverse g_hat f_hat := fun y ↦ by
    ext n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val n)
    have hf_val (z : AdicCompletion (maximalIdeal (V.toScheme.presheaf.stalk c_V))
        (V.toScheme.presheaf.stalk c_V)) :
        (f_hat z).val n = (Ideal.quotEquivOfEq (by rw [smul_eq_mul, Ideal.mul_top])).symm
          ((Ideal.quotientMap ((maximalIdeal (Y.presheaf.stalk D.c)) ^ n) st
            (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle_st n)))
            (Ideal.quotEquivOfEq (by rw [smul_eq_mul, Ideal.mul_top]) (z.val n))) := rfl
    have hg_val (z : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
        (Y.presheaf.stalk D.c)) :
        (g_hat z).val n = (Ideal.quotEquivOfEq (by rw [smul_eq_mul, Ideal.mul_top])).symm
          ((Ideal.quotientMap ((maximalIdeal (V.toScheme.presheaf.stalk c_V)) ^ n) st_inv
            (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle_inv n)))
            (Ideal.quotEquivOfEq (by rw [smul_eq_mul, Ideal.mul_top]) (z.val n))) := rfl
    show (g_hat (f_hat y)).val n = y.val n
    rw [hg_val, hf_val, ← ha, RingEquiv.apply_symm_apply, Ideal.quotEquivOfEq_mk,
      Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      ← RingHom.comp_apply st_inv st, hst_inv_comp, RingHom.id_apply]
    rfl
  exact
    { L := D.L
      M_hi := D.M_hi
      hL := D.hL
      U := D.U
      hU := D.hU
      hUL := D.hUL
      W := W_V
      hW := hW_V
      φ := φ_V
      hφ_inj := hφ_V_inj
      hφ_base := hφ_V_base
      c := c_V
      hc_mem := hc_V_mem
      ψ := ψ_V
      hψ_inj := hψ_V_inj
      hψ_germ := hψ_V_germ
      hϖ_compat := hϖ_V
      hint := fun y ↦ by
        obtain ⟨q, hqm, hqe⟩ := D.hint y
        refine ⟨q.map g_hat, hqm.map g_hat, ?_⟩
        rw [Polynomial.eval₂_map, hcomp_id]
        exact hqe
      hinj := by
        rw [hcomp_hat]
        exact D.hinj.comp hfg.injective }

end BasicOpenRestrict

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
