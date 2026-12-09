module

public import Lib.HilbertGalois.Quaternion.IndefWeightInner
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefFinSet
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

abbrev indefProjGamma (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) : Type _ :=
  D.indefCosetStab τ₀ K q ⧸ (D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q)

instance instNormal_indefCenterUnitsIn_subgroupOf (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    ((D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q)).Normal :=
  Subgroup.Normal.subgroupOf (D.instNormal_indefCenterUnitsIn τ₀ K) _

omit [NumberField F] in
lemma toGL2Real_centerUnits (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (a : Fˣ) :
    D.toGL2Real τ₀ hsplit (D.centerUnitsHom a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (realEmb τ₀ (a : F)) ((map_ne_zero _).mpr a.ne_zero)) := by
  apply Units.ext; ext i j
  have h1 : quatMap (realEmb τ₀) (D.centerUnitsHom a).val =
      algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ (a : F)) := by
    apply QuaternionAlgebra.ext <;> simp [QuatAlg.centerUnitsHom, quatMap]
  change (Classical.choice hsplit (quatMap (realEmb τ₀) (D.centerUnitsHom a).val)) i j = _
  rw [h1, (Classical.choice hsplit).commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.diagonal_apply]

@[instance_reducible]
def indefProjGammaAction (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    MulAction (indefProjGamma D τ₀ K q) UpperHalfPlane where
  smul δ z := Quotient.liftOn' δ (fun γ : D.indefCosetStab τ₀ K q ↦
      (D.toGL2Real τ₀ hsplit γ.1.1) • z) fun γ₁ γ₂ h ↦ by
    have hmem : ((γ₁⁻¹ * γ₂).1 : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    obtain ⟨a, ha⟩ := hmem.1
    have hγ₂ : γ₂.1.1 = γ₁.1.1 * D.centerUnitsHom a := by
      have h1 : γ₂.1.1 = γ₁.1.1 * ((D.plusGroup τ₀).subtype (γ₁⁻¹ * γ₂).1) := by
        change γ₂.1.1 = γ₁.1.1 * (γ₁.1⁻¹ * γ₂.1).1; simp
      rwa [← ha] at h1
    rw [hγ₂, map_mul, mul_smul, toGL2Real_centerUnits, UpperHalfPlane.glScalar_smul]
  one_smul z := by change (D.toGL2Real τ₀ hsplit 1) • z = z; simp
  mul_smul δ₁ δ₂ z := QuotientGroup.induction_on δ₁ fun γ₁ ↦
    QuotientGroup.induction_on δ₂ fun γ₂ ↦ by
      change (D.toGL2Real τ₀ hsplit (γ₁.1.1 * γ₂.1.1)) • z = _
      rw [map_mul, mul_smul]; rfl

lemma indefProjGamma_smul_val (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic)
    (δ : indefProjGamma D τ₀ K q) (z : UpperHalfPlane) :
    let _ := indefProjGammaAction D τ₀ hsplit K q
    δ • z = (D.toGL2Real τ₀ hsplit δ.out.1.1) • z ∧
      δ⁻¹ • z = (D.toGL2Real τ₀ hsplit δ.out.1.1)⁻¹ • z := by
  let _ := indefProjGammaAction D τ₀ hsplit K q
  have h1 (u : UpperHalfPlane) : δ • u = (D.toGL2Real τ₀ hsplit δ.out.1.1) • u := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  exact ⟨h1 z, by rw [inv_smul_eq_iff, h1, smul_inv_smul]⟩

lemma finIdeleNorm_diagEmb_mul_prod_realEmb (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (γ : D.plusGroup τ₀) :
    finIdeleNorm (D.adelicNrd (D.diagEmb γ.1)) *
      (∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val)) = 1 := by
  have hpos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hnrd0 : D.nrd γ.1.val ≠ 0 := fun h0 ↦ by
    have := hpos τ₀; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  have hprod : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val) = (Algebra.norm ℚ (D.nrd γ.1.val) : ℝ) := by
    have h : ((∏ w : InfinitePlace F, realEmb w (D.nrd γ.1.val) : ℝ) : ℂ) = ((Algebra.norm ℚ (D.nrd γ.1.val) : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (D.nrd γ.1.val)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (D.nrd γ.1.val))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ (D.nrd γ.1.val)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
        ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        (fun w ↦ w.embedding (D.nrd γ.1.val)) (fun φ ↦ φ (D.nrd γ.1.val)) fun _ ↦ rfl
    exact_mod_cast h
  have hadelic : D.adelicNrd (D.diagEmb γ.1) = New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0) :=
    Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
  have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.1.val) hnrd0)
  simp only [Units.val_mk0] at hpf
  rwa [abs_of_pos (hprod ▸ Finset.prod_pos fun τ _ ↦ hpos τ), ← hadelic, ← hprod] at hpf

lemma indefCosetStab_nrd_prod_eq_one (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (K : Subgroup D.QuatAdelic)
    (hcpt : IsCompact (K : Set D.QuatAdelic)) {q : D.QuatAdelic}
    {γ : D.plusGroup τ₀} (hγ : γ ∈ D.indefCosetStab τ₀ K q) :
    ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val) = 1 := by
  let _ := isTopologicalRing_adelicRing D
  let K_q : Subgroup D.QuatAdelic := K.map (MulAut.conj q).toMonoidHom
  have hcpt_Kq : IsCompact (K_q : Set D.QuatAdelic) := by
    have : (K_q : Set D.QuatAdelic) = (fun x ↦ q * x * q⁻¹) '' (K : Set D.QuatAdelic) := by
      ext x; simp [K_q, MulAut.conj_apply]
    rw [this]; exact hcpt.image (by fun_prop)
  have hfin : finIdeleNorm (D.adelicNrd (D.diagEmb γ.1)) = 1 :=
    finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K_q hcpt_Kq hγ
  have hprod := finIdeleNorm_diagEmb_mul_prod_realEmb D τ₀ hcurve γ
  rwa [hfin, one_mul] at hprod

lemma countable_indefProjGamma (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    Countable (indefProjGamma D τ₀ K q) := by
  have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
  have : Countable D.Carrier := Function.Injective.countable
    (fun x y h ↦ QuaternionAlgebra.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h)
      (congrArg (fun p ↦ p.2.2.1) h) (congrArg (fun p ↦ p.2.2.2) h) :
      Function.Injective fun x : D.Carrier ↦ (x.re, x.imI, x.imJ, x.imK))
  have : Countable D.Carrierˣ := Function.Injective.countable Units.val_injective
  have : Countable (D.indefCosetStab τ₀ K q) := Subtype.countable
  exact Function.Surjective.countable QuotientGroup.mk_surjective

lemma finite_indefProjGamma_inter_compact (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {K₁ K₂ : Set UpperHalfPlane}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    let _ := indefProjGammaAction D τ₀ hsplit K q.out
    {δ : indefProjGamma D τ₀ K q.out | ∃ z ∈ K₂, δ • z ∈ K₁}.Finite := by
  classical
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁ne
  · simp
  rcases K₂.eq_empty_or_nonempty with rfl | hK₂ne
  · simp
  let _ := isTopologicalRing_adelicRing D
  let i_ad : (New.𝔸f F)ˣ →* D.QuatAdelic := Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom
  have hi_cont : Continuous i_ad := Continuous.units_map _ (continuous_iff_quat.mpr
    ⟨continuous_id, continuous_const, continuous_const, continuous_const⟩)
  let U_off := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  have : CompactSpace U_off := isCompact_iff_compactSpace.mp New.isCompact_idelesUnitOff_empty
  have : Finite (U_off ⧸ (K.comap i_ad).subgroupOf U_off) :=
    Subgroup.quotient_finite_of_isOpen _ ((hopen.preimage hi_cont).preimage continuous_subtypeVal)
  let _ : Fintype (U_off ⧸ (K.comap i_ad).subgroupOf U_off) := Fintype.ofFinite _
  let m : ℕ := Fintype.card (U_off ⧸ (K.comap i_ad).subgroupOf U_off)
  have hm_pos : 0 < m := Fintype.card_pos
  have hpow_mem (a : (𝓞 F)ˣ) : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) ∈ K := by
    have ha_off : New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) ∈ U_off := by
      rw [New.mem_idelesUnitOff]; intro v _
      have hle1 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) ≤ 1 := by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô a.val) v
      have hle2 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a⁻¹)).val v) ≤ 1 := by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô (a⁻¹).val) v
      rw [map_inv, map_inv, coe_units_inv_apply, map_inv₀] at hle2
      have hv_pos : 0 ≤ Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) := zero_le
      exact le_antisymm hle1 (by simpa [mul_inv_cancel₀ (valued_coe_units_apply_ne_zero _ v)] using
        mul_le_mul_of_nonneg_left hle2 hv_pos)
    have hpow := pow_card_eq_one (x := (QuotientGroup.mk ⟨_, ha_off⟩ : U_off ⧸ (K.comap i_ad).subgroupOf U_off))
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    have heq1 : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) =
        i_ad (New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) := by
      apply Units.ext; apply QuaternionAlgebra.ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap, i_ad]
    have heq : D.diagEmb (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (a ^ m))) =
        i_ad ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)) ^ m) := by
      simp only [map_pow, heq1]
    rw [heq]; exact hpow
  obtain ⟨c_dir, hc_dir, hbal⟩ := Lib.HilbertModularForms.exists_totallyPositiveUnit_balance F
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  let c_max : ℝ := (c_dir ^ (2 * m)) ^ (-((n_inf : ℤ) - 1))
  have hc_max_pos : 0 < c_max := by positivity
  let S_fin := indefFinSet D τ₀ hsplit K K₂ K₁ c_max q
  have hS_fin : S_fin.Finite := finite_indefFinSet D τ₀ hsplit hcurve hg K hcpt hK₂ hK₂ne hK₁ hK₁ne hc_max_pos q
  let φ : D.Carrierˣ → indefProjGamma D τ₀ K q.out := fun γ ↦
    if h : ∃ h1 : 0 < realEmb τ₀ (D.nrd γ.val), ⟨γ, h1⟩ ∈ D.indefCosetStab τ₀ K q.out then
      QuotientGroup.mk ⟨⟨γ, h.1⟩, h.2⟩ else 1
  refine (hS_fin.image φ).subset fun δ ⟨z, hz, hδz⟩ ↦ ?_
  let γ := δ.out.1
  have hγ_stab : γ ∈ D.indefCosetStab τ₀ K q.out := δ.out.2
  have hnrd_pos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hnrd_prod1 := indefCosetStab_nrd_prod_eq_one D τ₀ hcurve K hcpt hγ_stab
  obtain ⟨ε, -, hε_bal⟩ := hbal (fun τ ↦ (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))))
    fun τ ↦ Real.rpow_pos_of_pos (hnrd_pos τ) _
  let z_ε : D.Carrierˣ := D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom (ε ^ m))
  have hz_pow : z_ε = (D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ^ m := by
    simp [z_ε, ← map_pow]
  have hn_z : D.nrd z_ε.val = ((ε : 𝓞 F) : F) ^ (2 * m) := by
    simp [z_ε, QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq, pow_mul, Units.val_pow_eq_pow_val, map_pow]
  have hz_pos : z_ε ∈ D.plusGroup τ₀ := by
    change 0 < realEmb τ₀ (D.nrd z_ε.val)
    rw [hn_z, map_pow, mul_comm 2 m, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero m ((map_ne_zero (realEmb τ₀)).mpr
      ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne (Units.ne_zero ε))))
  have hz_in : (⟨z_ε, hz_pos⟩ : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K :=
    ⟨⟨_, rfl⟩, hpow_mem ε⟩
  have hz_stab : (⟨z_ε, hz_pos⟩ : D.plusGroup τ₀) ∈ D.indefCosetStab τ₀ K q.out := by
    refine ⟨D.diagEmb z_ε, hpow_mem ε, Units.ext ?_⟩
    change q.out.val * (D.diagEmb z_ε : D.AdelicRing) * q.out.inv = (D.diagEmb z_ε : D.AdelicRing)
    have hcoe : (D.diagEmb z_ε : D.AdelicRing) = algebraMap (New.𝔸f F) D.AdelicRing
        (algebraMap F (New.𝔸f F) ((ε ^ m : (𝓞 F)ˣ) : F)) := by
      rw [hz_pow]; push_cast; simp only [map_pow]; congr 1
    rw [hcoe, ← Algebra.commutes, mul_assoc, Units.val_inv, mul_one]
  let γ' : D.plusGroup τ₀ := γ * ⟨z_ε, hz_pos⟩
  have hγ'_stab : γ' ∈ D.indefCosetStab τ₀ K q.out := Subgroup.mul_mem _ hγ_stab hz_stab
  have hnrd_γ' (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) =
      (realEmb τ ((ε : 𝓞 F) : F)) ^ (2 * m) * realEmb τ (D.nrd γ.1.val) := by
    change realEmb τ (D.nrd (γ.1.val * z_ε.val)) = _; rw [map_mul, map_mul, hn_z, map_pow, mul_comm]
  have hprod_y : ∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.1.val)) ^ (1 / (2 * (m : ℝ))) = 1 := by
    rw [← prod_rpow_eq Finset.univ (fun τ ↦ realEmb τ (D.nrd γ.1.val)) (fun τ _ ↦ (hnrd_pos τ).le),
      hnrd_prod1, Real.one_rpow]
  have hε_lb (τ : InfinitePlace F) : c_dir ^ (2 * m) ≤ realEmb τ (D.nrd γ'.1.val) := by
    have h1 := hε_bal τ; rw [hprod_y, Real.one_rpow, mul_one] at h1
    have h2 := pow_le_pow_left₀ hc_dir.le h1 (2 * m)
    rw [mul_pow, ← Real.rpow_natCast ((realEmb τ (D.nrd γ.1.val)) ^ _), ← Real.rpow_mul (hnrd_pos τ).le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne'],
      Real.rpow_one] at h2
    exact h2.trans_eq (hnrd_γ' τ).symm
  have hprod_γ' : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ'.1.val) = 1 := by
    simp_rw [hnrd_γ', Finset.prod_mul_distrib, hnrd_prod1, mul_one, Finset.prod_pow]
    have hnorm : ∏ τ : InfinitePlace F, realEmb τ ((ε : 𝓞 F) : F) = (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) := by
      have h : ((∏ w : InfinitePlace F, realEmb w ((ε : 𝓞 F) : F) : ℝ) : ℂ) = ((Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℚ) : ℂ) := by
        rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
        rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ ((ε : 𝓞 F) : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
          ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ ((ε : 𝓞 F) : F))
            (fun σ : F →ₐ[ℚ] ℂ ↦ σ ((ε : 𝓞 F) : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
        exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
          ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
          (fun w ↦ w.embedding ((ε : 𝓞 F) : F)) (fun φ ↦ φ ((ε : 𝓞 F) : F)) fun _ ↦ rfl
      exact_mod_cast h
    rw [hnorm]
    have h1 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) = ((Algebra.norm ℤ (ε : 𝓞 F) : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int (K := F) (ε : 𝓞 F)).symm
    rcases Int.isUnit_iff.mp ((Units.isUnit ε).map (Algebra.norm ℤ)) with h2 | h2
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp [pow_mul]
  have hγ'_le (τ : InfinitePlace F) : realEmb τ (D.nrd γ'.1.val) ≤ c_max := by
    have hsplit_p := Finset.mul_prod_erase Finset.univ (fun v ↦ realEmb v (D.nrd γ'.1.val)) (Finset.mem_univ τ)
    rw [hprod_γ'] at hsplit_p
    have hprod_other : (c_dir ^ (2 * m)) ^ (n_inf - 1) ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) := by
      calc (c_dir ^ (2 * m)) ^ (n_inf - 1) = ∏ _v ∈ Finset.univ.erase τ, c_dir ^ (2 * m) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
        _ ≤ ∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun v _ ↦ hε_lb v
    calc realEmb τ (D.nrd γ'.1.val) = (∏ v ∈ Finset.univ.erase τ, realEmb v (D.nrd γ'.1.val))⁻¹ :=
        eq_inv_of_mul_eq_one_left hsplit_p
      _ ≤ ((c_dir ^ (2 * m)) ^ (n_inf - 1))⁻¹ := inv_anti₀ (by positivity) hprod_other
      _ = c_max := by
        dsimp [c_max]; rw [← zpow_natCast, ← zpow_neg]; congr 1
        have h1 : 1 ≤ n_inf := Fintype.card_pos; omega
  have hact_eq : (D.toGL2Real τ₀ hsplit γ'.1) • z = δ • z := by
    rw [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1]
    change (D.toGL2Real τ₀ hsplit (γ.1 * z_ε)) • z = _
    rw [map_mul, mul_smul, toGL2Real_centerUnits, UpperHalfPlane.glScalar_smul]
  refine ⟨γ'.1, ⟨hγ'_stab, fun τ ↦ ⟨(pow_pos hc_dir (2 * m)).trans_le (hε_lb τ), hγ'_le τ⟩, z, hz, hact_eq.symm ▸ hδz⟩, ?_⟩
  dsimp only [φ]
  split_ifs with hif
  · rw [← QuotientGroup.out_eq' δ]; apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    change ((⟨γ'.1, hif.1⟩ : D.plusGroup τ₀)⁻¹ * γ) ∈ D.indefCenterUnitsIn τ₀ K
    rw [show (⟨γ'.1, hif.1⟩ : D.plusGroup τ₀)⁻¹ * γ = ⟨z_ε, hz_pos⟩⁻¹ from
      Subtype.ext (show γ'.1⁻¹ * γ.1 = z_ε⁻¹ by simp [γ', mul_assoc])]
    exact (D.indefCenterUnitsIn τ₀ K).inv_mem hz_in
  · exact absurd ⟨γ'.2, hγ'_stab⟩ hif

lemma properSMul_indefProjGamma (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) :
    let _ := indefProjGammaAction D τ₀ hsplit K q.out
    let _ : TopologicalSpace (indefProjGamma D τ₀ K q.out) := ⊥
    ProperSMul (indefProjGamma D τ₀ K q.out) UpperHalfPlane := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  let _ : TopologicalSpace (indefProjGamma D τ₀ K q.out) := ⊥
  have : DiscreteTopology (indefProjGamma D τ₀ K q.out) := ⟨rfl⟩
  have : ContinuousSMul (indefProjGamma D τ₀ K q.out) UpperHalfPlane :=
    ⟨continuous_prod_of_discrete_left.mpr fun δ ↦ by
      have hact : (fun z : UpperHalfPlane ↦ δ • z) = fun z ↦ (D.toGL2Real τ₀ hsplit δ.out.1.1) • z :=
        funext fun z ↦ (indefProjGamma_smul_val D τ₀ hsplit K q.out δ z).1
      rw [hact]; exact continuous_const_smul _⟩
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr ⟨inferInstance, fun 𝒰 x₁ x₂ h ↦ ?_⟩
  obtain ⟨K₁, hK₁_cpt, hK₁_mem⟩ := exists_compact_mem_nhds x₁
  obtain ⟨K₂, hK₂_cpt, hK₂_mem⟩ := exists_compact_mem_nhds x₂
  have hfin := finite_indefProjGamma_inter_compact D τ₀ hsplit hcurve hg K hopen hcpt q hK₁_cpt hK₂_cpt
  have hmem : Prod.fst ⁻¹' {δ : indefProjGamma D τ₀ K q.out | ∃ z ∈ K₂, δ • z ∈ K₁} ∈ 𝒰 :=
    Filter.mem_of_superset (h (prod_mem_nhds hK₁_mem hK₂_mem)) fun ⟨_, z⟩ ⟨hqz, hz⟩ ↦ ⟨z, hz, hqz⟩
  have hmem' : (⋃ δ ∈ hfin.toFinset, Prod.fst ⁻¹' ({δ} : Set (indefProjGamma D τ₀ K q.out))) ∈ 𝒰 :=
    Filter.mem_of_superset hmem fun ⟨δ, _⟩ hδ ↦ Set.mem_iUnion₂.mpr ⟨δ, hfin.mem_toFinset.mpr hδ, rfl⟩
  obtain ⟨δ, _, hδ⟩ := (𝒰.finite_biUnion_mem_iff (Finset.finite_toSet hfin.toFinset)).mp hmem'
  exact ⟨δ, by rw [nhds_discrete]; exact fun s hs ↦ Filter.mem_of_superset hδ (Set.singleton_subset_iff.mpr hs)⟩

end Lib.HilbertGalois
