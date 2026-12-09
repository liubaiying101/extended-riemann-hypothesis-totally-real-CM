module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.Dictionary
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelLift
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelTorsionCompare
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelTorsionLift
public import Lib.Shimura.GoodReduction.DominantDegree
import Lib.AlgebraicGeometry.AbelianScheme.PicardLift
import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.CanonicalTriv
import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelBasis
import Lib.HilbertModularForms.Geometry.Engine.RMGoodReductionCriteria
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Multiplicative Norm from Abelian-Scheme Good Reduction

Proves `hasMultiplicativeNorm_of_rmArcGoodReduction`: for an RM concrete family `X` and a generic
arc `arc` satisfying `RMArcGoodReduction arc`, the complex valuation `arc.v` satisfies
`New.ThetaTori.HasMultiplicativeNorm arc.v (rmLattice P X.τ₀)` via `DominantDegree`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.AlgebraicGeometry.AbelianScheme Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ThetaTori New.Variety
open scoped CategoryTheory.MonObj nonZeroDivisors NumberField NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma val_of_isUnit_subring {v : Valuation ℂ NNReal} (x : v.valuationSubring)
    (hx : IsUnit x) : v (x : ℂ) = 1 :=
  le_antisymm x.2 <| by
    calc (1 : ℝ≥0) = v (((hx.unit * hx.unit⁻¹ : v.valuationSubringˣ) : v.valuationSubring) : ℂ) := by
          rw [mul_inv_cancel, Units.val_one, Subring.coe_one, map_one]
      _ = v ((hx.unit : v.valuationSubring) : ℂ) * v ((hx.unit⁻¹ : v.valuationSubringˣ) : ℂ) := by
          rw [Units.val_mul, Subring.coe_mul, map_mul]
      _ ≤ v (x : ℂ) * 1 := mul_le_mul_of_nonneg_left (hx.unit⁻¹ : v.valuationSubringˣ).1.2 zero_le
      _ = v (x : ℂ) := mul_one _

/-- Good reduction of a generic RM arc `arc` implies `HasMultiplicativeNorm arc.v (rmLattice P X.τ₀)`. -/
theorem hasMultiplicativeNorm_of_rmArcGoodReduction
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {z₀ : C.scheme.left} (arc : RMGenericArc X z₀)
    (hgr : RMArcGoodReduction arc)
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (hMulBy : ∀ (k : Type) [Field k] (B : AbelianVariety k), MulByDegree k B) :
    HasMultiplicativeNorm arc.v (rmLattice P X.τ₀) := by
  classical
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  obtain ⟨M⟩ := exists_rmModelBase X arc hgr hUFD
  obtain ⟨a₀, ha₀_pos, h_deg⟩ := exists_unimodular_model_degreeData X arc M
  let u_ℂ := X.u X.τ₀
  have h_ample0 : IsAmpleType (L := u_ℂ.lattice) (rmAutomorphyForm e (r * r * n) X.τ₀)
      (rmMultiplier e (r * r * n) X.τ₀) :=
    X.u_lattice X.τ₀ ▸ rmIsAmpleType P he.1 he.2.1 hN0 X.τ₀
  rw [← X.u_lattice X.τ₀]
  refine hasMultiplicativeNorm_of_forall_ge_hasShiftBound h_ample0 ⟨a₀, fun a ha w f hf y ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf_ne
  · simp [LatticeForm.sizeAt]
  have ha0 : a ≠ 0 := by have := le_trans ha₀_pos ha; omega
  obtain ⟨d, F', e_ℂ, ⟨u_iso, hu_iso⟩, hF'_li_sp, hF'_span_ℂ⟩ := h_deg a ha
  let R_v := arc.v.valuationSubring
  let k_v := ResidueField R_v
  let res_R := IsLocalRing.residue R_v
  let p_ℂ := M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom
  let M_ℂ := M.ℒ.pull p_ℂ
  let A_ℂ := X.fiber (X.ηU X.τ₀)
  let N_ℂ := X.fiberBundle (X.ηU X.τ₀)
  let f_Mℂ : (M_ℂ.pow a).H0 ℂ := e_ℂ.symm ((rmThetaEvalPowEquiv X ha0).symm ⟨f, hf⟩)
  have hf_mem : f_Mℂ ∈ Submodule.span ℂ (Set.range fun j : Fin d ↦
      pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w (lineBundle_pull_pow M.ℒ p_ℂ a).symm
        (F' j)) :=
    hF'_span_ℂ.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf_mem
  have hc_ex : ∃ j : Fin d, c j ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hf0 : f_Mℂ = 0 := by
      have h0 : ∑ j : Fin d, c j • pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w
          (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [h_all j]
      exact hc.symm.trans h0
    have h_eq0 : ((rmThetaEvalPowEquiv X ha0).symm ⟨f, hf⟩) = 0 :=
      e_ℂ.symm.injective (hf0.trans e_ℂ.symm.map_zero.symm)
    exact hf_ne (congrArg Subtype.val ((rmThetaEvalPowEquiv X ha0).symm.injective
      (h_eq0.trans (rmThetaEvalPowEquiv X ha0).symm.map_zero.symm)))
  have : Nonempty (Fin d) := ⟨hc_ex.choose⟩
  obtain ⟨o, ho_ne, ho_le⟩ := exists_peak_coord_valuation arc.v hc_ex
  let c_R : Fin d → R_v := fun j ↦ ⟨c j / c o, ho_le j⟩
  let 𝒜_R := M.𝒜.baseChange (Spec.map (CommRingCat.ofHom M.ψ'))
  let q_R : 𝒜_R.toOver.left ⟶ M.𝒜.toScheme :=
    pullback.fst M.𝒜.toOver.hom (Spec.map (CommRingCat.ofHom M.ψ'))
  let 𝒜_kv := M.𝒜.baseChange (Spec.map (CommRingCat.ofHom (res_R.comp M.ψ')))
  let ι_kv : 𝒜_kv.toOver.left ⟶ M.𝒜.toScheme :=
    pullback.fst M.𝒜.toOver.hom (Spec.map (CommRingCat.ofHom (res_R.comp M.ψ')))
  let F_R : ((M.ℒ.pow a).pull q_R).H0 R_v :=
    ∑ j : Fin d, c_R j •
      pullSections (X := M.𝒜.toOver) (X' := 𝒜_R.toOver) M.ψ' pullback.condition rfl (F' j)
  let res_map : 𝒜_kv.toScheme ⟶ 𝒜_R.toScheme :=
    pullback.lift ι_kv (𝒜_kv.toOver.hom ≫ Spec.map (CommRingCat.ofHom res_R)) (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact pullback.condition)
  have hres_w : res_map ≫ 𝒜_R.toOver.hom =
      𝒜_kv.toOver.hom ≫ Spec.map (CommRingCat.ofHom res_R) := pullback.lift_snd _ _ _
  have hres_fst : res_map ≫ q_R = ι_kv := pullback.lift_fst _ _ _
  have hF_bar_ne : pullSections (X := 𝒜_R.toOver) (X' := 𝒜_kv.toOver)
      (M := (M.ℒ.pow a).pull ι_kv) res_R hres_w (by rw [← LineBundle.pull_comp, hres_fst])
      F_R ≠ 0 := by
    let φ_res := IsLocalRing.ResidueField.map M.ψ'
    let 𝒜_k := TauCeti.specialFiber M.V' M.𝒜.toOver.hom
    let spec_kv_k : 𝒜_kv.toScheme ⟶ 𝒜_k.left :=
      pullback.lift ι_kv (𝒜_kv.toOver.hom ≫ Spec.map (CommRingCat.ofHom φ_res)) (by
        rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        change ι_kv ≫ M.𝒜.toOver.hom =
          𝒜_kv.toOver.hom ≫ Spec.map (CommRingCat.ofHom (φ_res.comp (IsLocalRing.residue M.V')))
        rw [IsLocalRing.ResidueField.map_comp_residue]; exact pullback.condition)
    have hfst : spec_kv_k ≫ specialFiberι M.V' M.𝒜.toOver.hom = ι_kv := pullback.lift_fst _ _ _
    have h_pb_kv : IsPullback spec_kv_k 𝒜_kv.toOver.hom 𝒜_k.hom
        (Spec.map (CommRingCat.ofHom φ_res)) := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      change IsPullback (spec_kv_k ≫ specialFiberι M.V' M.𝒜.toOver.hom) _ _ _
      rw [hfst]
      have h_bot : Spec.map (CommRingCat.ofHom φ_res) ≫ Spec.algebraMap M.V' (ResidueField M.V') =
          Spec.map (CommRingCat.ofHom (res_R.comp M.ψ')) := by
        rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h))
          (IsLocalRing.ResidueField.map_comp_residue M.ψ')
      change IsPullback ι_kv 𝒜_kv.toOver.hom M.𝒜.toOver.hom
        (Spec.map (CommRingCat.ofHom φ_res) ≫ Spec.algebraMap M.V' (ResidueField M.V'))
      rw [h_bot]
      exact IsPullback.of_hasPullback M.𝒜.toOver.hom (Spec.map (CommRingCat.ofHom (res_R.comp M.ψ')))
    have : IsIntegral 𝒜_k.left := abelianScheme_isIntegral_specialFiber M.𝒜
    have : IsProper 𝒜_k.hom := by
      dsimp only [𝒜_k, TauCeti.specialFiber]
      exact AbelianScheme.baseChange_toOver M.𝒜
          (Spec.algebraMap M.V' (ResidueField M.V')) ▸
        (M.𝒜.baseChange (Spec.algebraMap M.V' (ResidueField M.V'))).isProper
    have h_li_kv := linearIndependent_pullSections φ_res h_pb_kv
      (show (M.ℒ.pow a).pull ι_kv = ((M.ℒ.pow a).pull (specialFiberι M.V' M.𝒜.toOver.hom)).pull
          spec_kv_k by rw [← LineBundle.pull_comp, hfst]) hF'_li_sp
    have h_eq_sum : pullSections (X := 𝒜_R.toOver) (X' := 𝒜_kv.toOver)
        (M := (M.ℒ.pow a).pull ι_kv) res_R hres_w (by rw [← LineBundle.pull_comp, hres_fst])
        F_R = ∑ j : Fin d, res_R (c_R j) • pullSections φ_res h_pb_kv.w
          (by rw [← LineBundle.pull_comp, hfst])
          (pullSpecial M.𝒜.toOver (M.ℒ.pow a) (F' j)) := by
      dsimp only [F_R]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smulₛₗ]; congr 1
      refine H0_ext fun {idx} _ _ R t _ ↦ ?_
      dsimp only [pullSpecial]
      erw [pullSections_apply_coe, pullSections_apply_coe]
      symm; erw [pullSections_apply_coe, pullSections_apply_coe]
      change (F' j).val idx R (t ≫ spec_kv_k ≫ specialFiberι M.V' M.𝒜.toOver.hom) =
        (F' j).val idx R (t ≫ res_map ≫ q_R)
      rw [hres_fst, hfst]
    rw [h_eq_sum]
    intro h0
    have hco := linearIndependent_iff'.mp h_li_kv Finset.univ (fun j ↦ res_R (c_R j))
      (by simpa using h0) o (Finset.mem_univ o)
    have hcR_o : c_R o = 1 := Subtype.ext (div_self ho_ne)
    rw [hcR_o, map_one] at hco
    exact one_ne_zero hco
  let w_𝒜 := M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap w.1))
  obtain ⟨ℓ, n_tor, idx₀, x_𝒜, hℓ_prime, hm_x, hx_pow, hx_lnd, hxw_lnd, hx_val, hxw_val⟩ :=
    exists_torsion_lift_nonvanishing M.𝒜 M.ℒ arc.v M.ψ' hMulBy rfl rfl hres_w hres_fst
      F_R hF_bar_ne w_𝒜
  let x_pt_ℂ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ :=
    Over.homMk (M.h_pb_ℂ.lift x_𝒜.left (𝟙 (Spec (.of ℂ))) (by simp [x_𝒜.w]))
      (M.h_pb_ℂ.lift_snd _ _ _)
  obtain ⟨x, hx_exp⟩ := u_ℂ.surjective x_pt_ℂ
  have hx_pt : M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap x)) = x_𝒜 := by
    apply OverMorphism.ext
    rw [M.h_pt_left, hx_exp]
    exact M.h_pb_ℂ.lift_fst _ _ _
  have hx_tor : (ℓ ^ n_tor) • x ∈ u_ℂ.lattice := by
    rw [u_ℂ.eq_zero_iff]
    have h1 : M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap ((ℓ ^ n_tor) • x))) =
        M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap 0)) := by
      rw [map_nsmul, map_zero, show Multiplicative.ofAdd (ℓ ^ n_tor • u_ℂ.expMap x) =
        Multiplicative.ofAdd (u_ℂ.expMap x) ^ (ℓ ^ n_tor) from rfl, map_pow, hx_pt, hx_pow,
        show Multiplicative.ofAdd (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ) = 1 from rfl, map_one]
    apply OverMorphism.ext
    refine M.h_pb_ℂ.hom_ext ?_ (by rw [Over.w, Over.w])
    rw [← map_zero u_ℂ.expMap, ← M.h_pt_left (u_ℂ.expMap _), ← M.h_pt_left (u_ℂ.expMap 0), h1]
  obtain ⟨m_y, hm_y, hy_lat⟩ := y.2
  obtain ⟨m_w, hm_w, hw_lat⟩ := w.2
  let m := m_y * m_w * (ℓ ^ n_tor)
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero hm_y hm_w) hm_x
  have hmy_lat : m • y.1 ∈ u_ℂ.lattice := by
    rw [show m = m_y * (m_w * ℓ ^ n_tor) from by ring, mul_nsmul]
    exact nsmul_mem hy_lat (m_w * ℓ ^ n_tor)
  have hmx_lat : m • x ∈ u_ℂ.lattice := by
    rw [show m = ℓ ^ n_tor * (m_y * m_w) from by ring, mul_nsmul]
    exact nsmul_mem hx_tor (m_y * m_w)
  have hmxw_lat : m • (x + w.1) ∈ u_ℂ.lattice := by
    rw [nsmul_add]
    refine u_ℂ.lattice.add_mem hmx_lat ?_
    rw [show m = m_w * (m_y * ℓ ^ n_tor) from by ring, mul_nsmul]
    exact nsmul_mem hw_lat (m_y * ℓ ^ n_tor)
  have hℒ_pow_par : (M.ℒ.pow a).picClass.ParallelogramLaw := by
    intro U u₁ u₂
    have h_eq := M.hℒ_par u₁ u₂
    simp only [picClass_pow, New.Pic.atPoint, map_nsmul] at h_eq ⊢
    rw [← smul_add, smul_comm 2 a, ← smul_add, ← smul_add, smul_comm 2 a, h_eq]
  obtain ⟨w_V', hw_V'⟩ := pull_nsmul_isIsomorphic_lineBundlePow (M.ℒ.pow a) hℒ_pow_par m
  have hw_M : (((M.ℒ.pow a).pull p_ℂ).pull (m • 𝟙 A_ℂ).left).mul
      (lineBundlePow ((M.ℒ.pow a).pull p_ℂ) (m ^ 2)).inv |>.IsFrame
      (fun idx ↦ (w_V' idx).pull p_ℂ) :=
    isFrame_pull_nsmul_mul_pow_inv_pull (M.hp_nsmul m) hw_V'
  let e_R := baseChangePointsMulEquiv M.𝒜 (Spec.map (CommRingCat.ofHom M.ψ'))
  let Q₀ := extendValEquiv M.𝒜 R_v M.ψ' (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap 0)))
  obtain ⟨j₀, hj₀⟩ := M.ℒ.exists_landsIn Q₀.left
  let q₁ : Fin a → Fin M.m_cov := fun _ ↦ j₀
  have hq₁_R : New.LandsIn Q₀.left ((M.ℒ.pow a).opens q₁) := (landsIn_iInf _).2 fun _ ↦ hj₀
  have hq₁_ℂ : New.LandsIn (atGeneric u_ℂ.expMap 0) ((M_ℂ.pow a).opens q₁) := by
    refine (landsIn_iInf _).2 fun _ ↦ ?_
    dsimp only [M_ℂ, LineBundle.pull_opens, q₁, p_ℂ]
    change New.LandsIn ((u_ℂ.expMap 0).left ≫ (M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom))
      (M.ℒ.opens j₀)
    rw [← M.h_pt_left (u_ℂ.expMap 0), show (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap 0))).left =
      specMap R_v.subtype ≫ Q₀.left from
      (congrArg Over.Hom.left ((extendValEquiv M.𝒜 R_v M.ψ').symm_apply_apply _)).symm]
    exact hj₀.comp _
  let F_M : (M_ℂ.pow a).H0 ℂ := (c o)⁻¹ • f_Mℂ
  have hF_M_eq : F_M = ∑ j : Fin d, (c_R j : ℂ) •
      pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w (lineBundle_pull_pow M.ℒ p_ℂ a).symm
        (F' j) := by
    dsimp only [F_M]
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← div_eq_inv_mul]
  have h_pt_spec_eq (z : RMComplexSpace F) :
      specMap R_v.subtype ≫ (extendValEquiv M.𝒜 R_v M.ψ'
        (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))).left =
      atGeneric u_ℂ.expMap z ≫ p_ℂ := by
    dsimp only [p_ℂ]
    change _ = (u_ℂ.expMap z).left ≫ (M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom)
    rw [← M.h_pt_left (u_ℂ.expMap z)]
    exact congrArg Over.Hom.left ((extendValEquiv M.𝒜 R_v M.ψ').symm_apply_apply _)
  have h_eR_fst (Q : Over.mk (Spec.map (CommRingCat.ofHom M.ψ')) ⟶ M.𝒜.toOver) :
      (e_R Q).left ≫ q_R = Q.left := by
    let f_ψ := Spec.map (CommRingCat.ofHom M.ψ')
    let e₀ : Over.mk f_ψ ≅ (Over.map f_ψ).obj (𝟙_ (Over (Spec (.of R_v)))) :=
      Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom])
    let φ := TauCeti.GroupScheme.baseChangePointMulEquiv f_ψ (Grp.mk M.𝒜.toOver) (𝟙_ _)
    rw [show (e_R Q).left ≫ q_R = (φ (e_R Q)).left from
      (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _).symm]
    change (φ (φ.symm (e₀.inv ≫ Q))).left = _
    rw [φ.apply_symm_apply]; simp [e₀, Over.comp_left]
  have hw_tor (z l_z : RMComplexSpace F) (hl_z : l_z ∈ u_ℂ.lattice) (hz : m • z = l_z)
      (q_z : Fin a → Fin M.m_cov)
      (hq_R : New.LandsIn (extendValEquiv M.𝒜 R_v M.ψ'
        (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))).left ((M.ℒ.pow a).opens q_z)) :
      arc.v (((w_V' (q₁, q_z)).pull p_ℂ) (.of ℂ) (atGeneric u_ℂ.expMap z)) = 1 := by
    let Q_z := extendValEquiv M.𝒜 R_v M.ψ' (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))
    have hQm : Q_z ^ m = Q₀ := by
      dsimp only [Q_z, Q₀]
      rw [← map_pow, ← map_pow, show Multiplicative.ofAdd (u_ℂ.expMap z) ^ m =
        Multiplicative.ofAdd (m • u_ℂ.expMap z) from rfl, ← map_nsmul, hz,
        (u_ℂ.eq_zero_iff l_z).1 hl_z, ← map_zero u_ℂ.expMap]
    have hQm_left : Q_z.left ≫ (m • 𝟙 M.𝒜.toOver).left = Q₀.left := by
      rw [← M.point_pow_eq_comp_nsmul _ Q_z m, hQm]
    have h_lnd_w : New.LandsIn Q_z.left
        ((((M.ℒ.pow a).pull (m • 𝟙 M.𝒜.toOver).left).mul
          (lineBundlePow (M.ℒ.pow a) (m ^ 2)).inv).opens (q₁, q_z)) := by
      simp only [LineBundle.mul_opens, LineBundle.inv_opens, lineBundlePow_opens,
        LineBundle.pull_opens, New.landsIn_inf, New.landsIn_preimage, hQm_left]
      exact ⟨hq₁_R, hq_R⟩
    have h_sec_eq : ((w_V' (q₁, q_z)).pull p_ℂ) (.of ℂ) (atGeneric u_ℂ.expMap z) =
        (w_V' (q₁, q_z) (.of R_v) Q_z.left : ℂ) := by
      change w_V' (q₁, q_z) (.of ℂ) (atGeneric u_ℂ.expMap z ≫ p_ℂ) = _
      rw [← h_pt_spec_eq z]
      exact hw_V'.1.1 (q₁, q_z) (CommRingCat.ofHom R_v.subtype) Q_z.left h_lnd_w
    rw [h_sec_eq]
    exact val_of_isUnit_subring _ (hw_V'.2 (q₁, q_z) (.of R_v) Q_z.left h_lnd_w)
  have hFM_val (z : RMComplexSpace F) (q_z : Fin a → Fin M.m_cov)
      (hq_R : New.LandsIn (extendValEquiv M.𝒜 R_v M.ψ'
        (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))).left ((M.ℒ.pow a).opens q_z)) :
      F_M.val q_z (.of ℂ) (atGeneric u_ℂ.expMap z) =
        (F_R.val q_z (.of R_v) (e_R (extendValEquiv M.𝒜 R_v M.ψ'
          (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z))))).left : ℂ) := by
    let Q_z := extendValEquiv M.𝒜 R_v M.ψ' (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))
    have hq_eR : New.LandsIn (e_R Q_z).left (((M.ℒ.pow a).pull q_R).opens q_z) := by
      change New.LandsIn ((e_R Q_z).left ≫ q_R) ((M.ℒ.pow a).opens q_z)
      rw [h_eR_fst]; exact hq_R
    let ev_ℂ : (M_ℂ.pow a).H0 ℂ →+ ℂ :=
      { toFun := fun g ↦ g.val q_z (.of ℂ) (atGeneric u_ℂ.expMap z)
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let ev_R : ((M.ℒ.pow a).pull q_R).H0 R_v →+ R_v :=
      { toFun := fun g ↦ g.val q_z (.of R_v) (e_R Q_z).left
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change ev_ℂ F_M = R_v.subtype.toAddMonoidHom (ev_R F_R)
    rw [hF_M_eq]; dsimp only [F_R]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw_C : (atGeneric u_ℂ.expMap z) ≫ A_ℂ.hom = 𝟙 (Spec (.of ℂ)) := (u_ℂ.expMap z).w
    have hw_R : (e_R Q_z).left ≫ 𝒜_R.toOver.hom = 𝟙 (Spec (.of R_v)) := (e_R Q_z).w
    have hL : ((c_R j : ℂ) • pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w
        (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j)).val q_z (.of ℂ) (atGeneric u_ℂ.expMap z) =
        (c_R j : ℂ) * (F' j).val q_z (.of ℂ) (atGeneric u_ℂ.expMap z ≫ p_ℂ) := by
      rw [H0_smul, hw_C, Spec.preimage_id, CommRingCat.hom_id, RingHom.id_apply,
        pullSections_apply_coe]
    have hR : (c_R j • pullSections (X := M.𝒜.toOver) (X' := 𝒜_R.toOver)
        M.ψ' pullback.condition rfl (F' j)).val q_z (.of R_v) (e_R Q_z).left =
        c_R j * (F' j).val q_z (.of R_v) ((e_R Q_z).left ≫ q_R) := by
      rw [H0_smul, hw_R, Spec.preimage_id, CommRingCat.hom_id, RingHom.id_apply]
      erw [pullSections_apply_coe]
    change ((c_R j : ℂ) • pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w
        (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j)).val q_z (.of ℂ) (atGeneric u_ℂ.expMap z) =
      ((c_R j • pullSections (X := M.𝒜.toOver) (X' := 𝒜_R.toOver)
        M.ψ' pullback.condition rfl (F' j)).val q_z (.of R_v) (e_R Q_z).left : ℂ)
    rw [hL, hR, Subring.coe_mul, ← h_pt_spec_eq z, h_eR_fst]
    congr 1
    exact ((H0.isSection_val (F' j)).1 q_z (CommRingCat.ofHom R_v.subtype) Q_z.left hq_R)
  have h_chi_sq : ∀ l ∈ u_ℂ.lattice, (rmMultiplier e (r * r * n) X.τ₀ ^ a) l ^ 2 = 1 := fun l hl ↦ by
    rw [Pi.pow_apply, ← pow_mul, mul_comm a 2, pow_mul,
      rmMultiplier_sq_eq_one P he.1 (r * r * n) X.τ₀ l (X.u_lattice X.τ₀ ▸ hl), one_pow]
  let Ba : LatticeForm u_ℂ.lattice := a • rmAutomorphyForm e (r * r * n) X.τ₀
  have h_cmp (z l_z : RMComplexSpace F) (hl_z : l_z ∈ u_ℂ.lattice) (hz : m • z = l_z)
      (q_z : Fin a → Fin M.m_cov)
      (hq_R : New.LandsIn (extendValEquiv M.𝒜 R_v M.ψ'
        (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z)))).left ((M.ℒ.pow a).opens q_z))
      (hv_Fz : arc.v (F_R.val q_z (.of R_v) (e_R (extendValEquiv M.𝒜 R_v M.ψ'
        (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap z))))).left : ℂ) = 1) :
      Ba.sizeAt arc.v f ⟨y.1, m, hm, hmy_lat⟩ ≤ Ba.sizeAt arc.v f ⟨z, m, hm, hz ▸ hl_z⟩ := by
    let Q_y := extendValEquiv M.𝒜 R_v M.ψ' (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap y.1)))
    obtain ⟨jy, hjy⟩ := M.ℒ.exists_landsIn Q_y.left
    let q_y : Fin a → Fin M.m_cov := fun _ ↦ jy
    have hqy_R : New.LandsIn Q_y.left ((M.ℒ.pow a).opens q_y) := (landsIn_iInf _).2 fun _ ↦ hjy
    have hqy_ℂ : New.LandsIn (atGeneric u_ℂ.expMap y.1) ((M_ℂ.pow a).opens q_y) := by
      refine (landsIn_iInf _).2 fun _ ↦ ?_
      change New.LandsIn (atGeneric u_ℂ.expMap y.1 ≫ p_ℂ) (M.ℒ.opens jy)
      rw [← h_pt_spec_eq y.1]; exact hjy.comp _
    have hqz_ℂ : New.LandsIn (atGeneric u_ℂ.expMap z) ((M_ℂ.pow a).opens q_z) := by
      refine (landsIn_iInf _).2 fun k ↦ ?_
      change New.LandsIn (atGeneric u_ℂ.expMap z ≫ p_ℂ) (M.ℒ.opens (q_z k))
      rw [← h_pt_spec_eq z]; exact ((landsIn_iInf _).1 hq_R k).comp _
    have he_M' : e_ℂ F_M = (c o)⁻¹ • (rmThetaEvalPowEquiv X ha0).symm ⟨f, hf⟩ := by
      dsimp only [F_M]
      rw [map_smul, LinearEquiv.apply_symm_apply]
    have h_size (t : torsionPoints u_ℂ.lattice) :
        Ba.sizeAt arc.v (thetaEval ((X.u_theta X.τ₀).pow a) (e_ℂ F_M)) t =
          arc.v (c o)⁻¹ * Ba.sizeAt arc.v f t := by
      rw [← rmThetaEvalPowEquiv_apply X ha0 (e_ℂ F_M), he_M', map_smul]
      simp [LatticeForm.sizeAt, map_mul]
    have hu_frame : (((X.fiberBundle (X.ηU X.τ₀)).pow a).mul (M_ℂ.pow a).inv).IsFrame u_iso :=
      LineBundle.pull_id (M_ℂ.pow a) ▸ hu_iso.1
    let hw_M_ℂ : ((M_ℂ.pow a).pull (m • 𝟙 A_ℂ).left).mul
        (lineBundlePow (M_ℂ.pow a) (m ^ 2)).inv |>.IsFrame (fun idx ↦ (w_V' idx).pull p_ℂ) :=
      (lineBundle_pull_pow M.ℒ p_ℂ a).symm ▸ hw_M
    have h_le := sizeAt_le_of_frame_torsion ((X.u_theta X.τ₀).pow a) h_chi_sq u_iso hu_frame
      hu_iso arc.v F_M hm hw_M_ℂ hmy_lat hl_z rfl hz hq₁_ℂ hqy_ℂ hqz_ℂ
      (hw_tor y.1 _ hmy_lat rfl q_y hqy_R) (hw_tor z l_z hl_z hz q_z hq_R)
      (by rw [hFM_val y.1 q_y hqy_R]
          exact (F_R.val q_y (.of R_v) (e_R Q_y).left).2)
      (by rw [hFM_val z q_z hq_R]
          exact hv_Fz)
    dsimp only [Ba] at h_size
    erw [h_size, h_size] at h_le
    exact le_of_mul_le_mul_left h_le (arc.v.pos_iff.mpr (inv_ne_zero ho_ne))
  have hqx_R : New.LandsIn (extendValEquiv M.𝒜 R_v M.ψ'
      (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap x)))).left ((M.ℒ.pow a).opens idx₀) := by
    rw [hx_pt, ← h_eR_fst]; exact hx_lnd
  have hpt_xw : M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap (x + w.1))) = x_𝒜 * w_𝒜 := by
    rw [map_add, show Multiplicative.ofAdd (u_ℂ.expMap x + u_ℂ.expMap w.1) =
      Multiplicative.ofAdd (u_ℂ.expMap x) * Multiplicative.ofAdd (u_ℂ.expMap w.1) from rfl,
      map_mul, hx_pt]
  have hqxw_R : New.LandsIn (extendValEquiv M.𝒜 R_v M.ψ'
      (M.pt_of_ℂ (Multiplicative.ofAdd (u_ℂ.expMap (x + w.1))))).left ((M.ℒ.pow a).opens idx₀) := by
    rw [hpt_xw, ← h_eR_fst]; exact hxw_lnd
  have h_le_x := h_cmp x _ hmx_lat rfl idx₀ hqx_R (by rw [hx_pt]; exact hx_val)
  have h_le_xw := h_cmp (x + w.1) _ hmxw_lat rfl idx₀ hqxw_R (by rw [hpt_xw]; exact hxw_val)
  let x_tor : torsionPoints u_ℂ.lattice := ⟨x, ℓ ^ n_tor, hm_x, hx_tor⟩
  have h_tor_eq (z : RMComplexSpace F) {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
      (hz₁ : n₁ • z ∈ u_ℂ.lattice) (hz₂ : n₂ • z ∈ u_ℂ.lattice) :
      Ba.sizeAt arc.v f ⟨z, n₁, hn₁, hz₁⟩ = Ba.sizeAt arc.v f ⟨z, n₂, hn₂, hz₂⟩ := rfl
  have h_mem_sizes : (fun z : torsionPoints u_ℂ.lattice ↦ Ba.sizeAt arc.v f z) ∈
      Ba.sizes arc.v :=
    LatticeForm.IsSize.of_mem_thetaSpace (h_ample0.nsmul ha0) hf
  obtain ⟨M_ub, hM_ub⟩ := bddAbove_of_mem_sizes h_mem_sizes
  have h_bdd : BddAbove (Set.range fun z : torsionPoints u_ℂ.lattice ↦
      Ba.sizeAt arc.v f z * Ba.sizeAt arc.v f (z + w)) :=
    ⟨M_ub * M_ub, Set.forall_mem_range.mpr fun z ↦ mul_le_mul' (hM_ub ⟨z, rfl⟩) (hM_ub ⟨z + w, rfl⟩)⟩
  calc Ba.sizeAt arc.v f y ^ 2
      = Ba.sizeAt arc.v f ⟨y.1, m, hm, hmy_lat⟩ ^ 2 := by
        rw [h_tor_eq y.1 y.2.choose_spec.1 hm y.2.choose_spec.2 hmy_lat]
    _ = Ba.sizeAt arc.v f ⟨y.1, m, hm, hmy_lat⟩ * Ba.sizeAt arc.v f ⟨y.1, m, hm, hmy_lat⟩ := sq _
    _ ≤ Ba.sizeAt arc.v f x_tor * Ba.sizeAt arc.v f (x_tor + w) := mul_le_mul' h_le_x h_le_xw
    _ ≤ ⨆ z : torsionPoints u_ℂ.lattice, Ba.sizeAt arc.v f z * Ba.sizeAt arc.v f (z + w) :=
        le_ciSup h_bdd x_tor

end Lib.HilbertModularForms.Geometry.Engine
