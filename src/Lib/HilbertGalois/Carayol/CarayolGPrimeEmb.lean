module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeStab
public import Lib.HilbertGalois.Carayol.CarayolGammaBar
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolSimilDecompAux
import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux
import Lib.HilbertGalois.Carayol.CarayolSimilShrink

/-!
# Embedding `gPrimeGammaStab` into `GammaBar`, Finite Index, and Fundamental Domain

Proves:
1. `gPrimeToGammaBar`, `injective_gPrimeToGammaBar`, and `gPrimeSubgroupH`.
2. `finite_quot_gPrimeSubgroupH`: `gPrimeSubgroupH c` has finite index in `GammaBar`.
3. `gPrimeFundDomain`, `measurableSet_gPrimeFundDomain`, `measure_gPrimeFundDomain_lt_top`, and
   `integral_uhp_eq_tsum_gPrimeFundDomain`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GammaBarEmb

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma quatMap_diag_inj (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] :
    Function.Injective (quatMap (algebraMap F (cmCompositum F d)) : D.Carrier → carayolAlg D (cmCompositum F d)) :=
  fun _ _ h ↦ QuaternionAlgebra.ext
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.re h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imI h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imJ h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imK h))

/-- Injective homomorphism `gPrimeGammaStab K c.out →* GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)`. -/
def gPrimeToGammaBar {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    gPrimeGammaStab D d K c.out →* GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) where
  toFun γ :=
    let h := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) γ.2
    QuotientGroup.mk ⟨h.choose, h.choose_spec.2.2.1⟩
  map_one' := by
    apply QuotientGroup.eq.mpr; refine ⟨1, (centralStab _ _).one_mem, ?_⟩
    have h := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c)
      (gPrimeGammaStab D d K c.out).one_mem
    have h1 : h.choose = 1 :=
      Subtype.ext (Units.ext (quatMap_diag_inj D d (by simpa [map_one] using h.choose_spec.2.1.symm)))
    have hsub : (⟨h.choose, h.choose_spec.2.2.1⟩ :
        gammaStab D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)) = 1 := Subtype.ext h1
    change (⟨h.choose, h.choose_spec.2.2.1⟩ :
        gammaStab D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c))⁻¹.1.1 * 1 = centralUnit D 1
    rw [hsub]; simp [centralUnit]
  map_mul' γ₁ γ₂ := by
    have h₁ := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) γ₁.2
    have h₂ := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) γ₂.2
    have h₁₂ := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c)
      ((gPrimeGammaStab D d K c.out).mul_mem γ₁.2 γ₂.2)
    have heq : h₁₂.choose = h₁.choose * h₂.choose := Subtype.ext (Units.ext (quatMap_diag_inj D d <| by
      have hmul : (γ₁.1 * γ₂.1).1.val = γ₁.1.1.val * γ₂.1.1.val := rfl
      have hprod := congrArg₂ (· * ·) h₁.choose_spec.2.1 h₂.choose_spec.2.1
      exact h₁₂.choose_spec.2.1.symm.trans (hmul.trans (hprod.trans (by rw [← map_mul]; rfl)))))
    change QuotientGroup.mk (⟨h₁₂.choose, h₁₂.choose_spec.2.2.1⟩ :
        gammaStab D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)) =
      QuotientGroup.mk (⟨h₁.choose, h₁.choose_spec.2.2.1⟩ * ⟨h₂.choose, h₂.choose_spec.2.2.1⟩)
    congr 1; exact Subtype.ext heq

lemma gPrimeToGammaBar_apply_spec {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (γ : gPrimeGammaStab D d K c.out) :
    ∃ d₀ : D.plusGroup τ₀,
      ∃ hord : (gPrimeQuatFactor c)⁻¹ * D.diagEmb d₀.1 * gPrimeQuatFactor c ∈ D.adelicOrderUnits 𝒪,
      D.nrd d₀.1.val = 1 ∧ γ.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀.1.val ∧
      gPrimeToGammaBar τ₀ 𝒪 hNeat c γ = QuotientGroup.mk ⟨d₀, hord⟩ :=
  let h := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) γ.2
  ⟨h.choose, h.choose_spec.2.2.1, h.choose_spec.1, h.choose_spec.2.1, rfl⟩

theorem injective_gPrimeToGammaBar {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    Function.Injective (gPrimeToGammaBar τ₀ 𝒪 hNeat c) := by
  refine (injective_iff_map_eq_one (gPrimeToGammaBar τ₀ 𝒪 hNeat c)).mpr fun γ hγ ↦ ?_
  have h := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) γ.2
  obtain ⟨u, _, hu_eq⟩ := QuotientGroup.eq.mp hγ
  have hu_one : u = 1 := inv_eq_one.mp (h.choose_spec.2.2.2 u⁻¹ (by
    have hinv : h.choose.1⁻¹ * 1 = centralUnit D u := hu_eq
    rwa [mul_one, inv_eq_iff_eq_inv, ← map_inv] at hinv))
  have hd_one : h.choose.1 = 1 := by
    have hinv : h.choose.1⁻¹ * 1 = centralUnit D 1 := hu_one ▸ hu_eq
    simpa [centralUnit] using hinv
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  change γ.1.1.val = 1
  rw [h.choose_spec.2.1, hd_one, Units.val_one, map_one]

/-- Image subgroup `H_c ≤ GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)`. -/
def gPrimeSubgroupH {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    Subgroup (GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)) :=
  (gPrimeToGammaBar τ₀ 𝒪 hNeat c).range

theorem finite_quot_gPrimeSubgroupH {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    Finite (GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c) := by
  classical
  let E := cmCompositum F d
  let q_c := gPrimeQuatFactor c
  obtain ⟨W, V, M₀, hM₀_ne, hKW, hVV, hM₀_unit⟩ := carayolSimil_shrink_nhds 𝒪 d hKo
  let K_D : Subgroup D.QuatAdelic := quatAdelicCongr D 𝒪 M₀
  have hK_D_open : IsOpen (K_D : Set D.QuatAdelic) := isOpen_quatAdelicCongr D 𝒪 hM₀_ne
  have hK_D_V (q : D.QuatAdelic) (hq : q ∈ K_D) : carayolQuatInclAdelic D E q ∈ V := by
    obtain ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ := hq
    refine hM₀_unit _ ⟨carayolQuatInclRing D E y, carayolQuatInclRing_mem_adelicOrder 𝒪 d hy, ?_⟩
      ⟨carayolQuatInclRing D E y', carayolQuatInclRing_mem_adelicOrder 𝒪 d hy', ?_⟩
    · change carayolQuatInclRing D E q.val = _; rw [hy_eq, map_add, map_one, map_zsmul]
    · change carayolQuatInclRing D E q⁻¹.val = _; rw [hy'_eq, map_add, map_one, map_zsmul]
  have _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have hU_cpt : IsCompact (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
    obtain ⟨⟨M₁, hM₁, hÔ⟩, _⟩ := exists_localOrder_bounds 𝒪
    exact (isCompact_quatAdelic_box D hM₁ hM₁).of_isClosed_subset
      ((D.adelicOrderUnits 𝒪).isClosed_of_isOpen (isOpen_adelicOrderUnits D 𝒪))
      fun u hu ↦ ⟨hÔ u.val (fun v ↦ (hu v).1), hÔ u⁻¹.val (fun v ↦ ((D.adelicOrderUnits 𝒪).inv_mem hu v).1)⟩
  let _ : DiscreteTopology (D.QuatAdelic ⧸ K_D) := QuotientGroup.discreteTopology hK_D_open
  let Q_D : Set (D.QuatAdelic ⧸ K_D) :=
    (QuotientGroup.mk : D.QuatAdelic → D.QuatAdelic ⧸ K_D) '' (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic)
  have _ : Finite Q_D := (hU_cpt.image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  let fOE : 𝓞 F →+* New.𝔸f E := (algebraMap E (New.𝔸f E)).comp ((algebraMap F E).comp (algebraMap (𝓞 F) F))
  let I_M : Ideal (𝓞 F) := Ideal.span {((M₀ : ℤ) : 𝓞 F)}
  let U_K : Subgroup (𝓞 F)ˣ := MonoidHom.ker (Units.map (Ideal.Quotient.mk I_M).toMonoidHom)
  let U_sq : Subgroup (𝓞 F)ˣ := U_K.map (powMonoidHom 2)
  have _ : Finite ((𝓞 F)ˣ ⧸ U_sq) := finite_unit_mod_congr_sq F (Nat.pos_of_ne_zero hM₀_ne)
  have hnrd_unit (δ : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) q_c) :
      ∃ u : (𝓞 F)ˣ, (u : F) = D.nrd δ.1.1.val := by
    have hval_one (δ' : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) q_c) (v : New.FinPlace F) :
        Valued.v (algebraMap F (New.𝔸f F) (D.nrd δ'.1.1.val) v) = 1 := by
      have hv := valued_quatNrd_eq_one_of_mem_adelicOrderUnits δ'.2 v
      have hnrd_conj : quatNrd ((D.evalAt v (q_c⁻¹ * D.diagEmb δ'.1.1 * q_c) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
          quatNrd ((D.evalAt v (D.diagEmb δ'.1.1) : (D.atFinPlace v)ˣ) : D.atFinPlace v) := by
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
          mul_comm (quatNrd (D.evalAt v q_c⁻¹).val), mul_assoc (quatNrd (D.evalAt v (D.diagEmb δ'.1.1)).val),
          ← map_mul, ← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one, map_one, mul_one]
      have hnrd_diag : quatNrd ((D.evalAt v (D.diagEmb δ'.1.1) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
          algebraMap F (New.𝔸f F) (D.nrd δ'.1.1.val) v := by
        have hloc : ((D.evalAt v (D.diagEmb δ'.1.1) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
            quatMap ((New.evalAt v).comp (algebraMap F (New.𝔸f F))) δ'.1.1.val :=
          QuaternionAlgebra.ext rfl rfl rfl rfl
        rw [hloc]
        rcases δ'.1.1.val with ⟨_, _, _, _⟩
        simp [quatNrd, quatMap, QuatAlg.nrd]; rfl
      rw [hnrd_conj, hnrd_diag] at hv
      exact hv
    have h_in : algebraMap F (New.𝔸f F) (D.nrd δ.1.1.val) ∈ New.Ô F :=
      New.mem_Ô.mpr fun v ↦ (hval_one δ v).le
    have hinv_nrd : (D.nrd δ.1.1.val)⁻¹ = D.nrd (δ⁻¹).1.1.val := (eq_inv_of_mul_eq_one_right <| by
      change D.nrd δ.1.1.val * D.nrd δ.1.1⁻¹.val = 1
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]).symm
    have h_inv : algebraMap F (New.𝔸f F) (D.nrd δ.1.1.val)⁻¹ ∈ New.Ô F := by
      rw [hinv_nrd]; exact New.mem_Ô.mpr fun v ↦ (hval_one δ⁻¹ v).le
    have hne0 : D.nrd δ.1.1.val ≠ 0 := fun h0 ↦ by
      have hp : 0 < realEmb τ₀ (D.nrd δ.1.1.val) := δ.1.2
      rw [h0, map_zero] at hp; exact lt_irrefl 0 hp
    exact ⟨⟨⟨D.nrd δ.1.1.val, New.algebraMap_mem_Ô.mp h_in⟩,
        ⟨(D.nrd δ.1.1.val)⁻¹, New.algebraMap_mem_Ô.mp h_inv⟩,
        Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩, rfl⟩
  let φ (δ : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) q_c) : Q_D × ((𝓞 F)ˣ ⧸ U_sq) :=
    (⟨QuotientGroup.mk (q_c⁻¹ * D.diagEmb δ.1.1 * q_c), ⟨_, δ.2, rfl⟩⟩,
     QuotientGroup.mk (hnrd_unit δ).choose)
  let ψ (δ : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) q_c) :
      GammaBar D τ₀ (D.adelicOrderUnits 𝒪) q_c ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c :=
    QuotientGroup.mk (QuotientGroup.mk δ)
  have hψ_surj : Function.Surjective ψ := QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective
  have himp (δ₁ δ₂ : gammaStab D τ₀ (D.adelicOrderUnits 𝒪) q_c) (hφ : φ δ₁ = φ δ₂) : ψ δ₁ = ψ δ₂ := by
    have hKD : q_c⁻¹ * D.diagEmb (δ₁⁻¹ * δ₂).1.1 * q_c ∈ K_D := by
      have h1 := QuotientGroup.eq.mp (congrArg (fun p ↦ p.1.1) hφ)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv,
        mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using h1
    obtain ⟨w, hw_UK, hw_sq⟩ := QuotientGroup.eq.mp (congrArg Prod.snd hφ)
    have h_u12 : ((hnrd_unit δ₁).choose⁻¹ * (hnrd_unit δ₂).choose : (𝓞 F)ˣ).val = (w.val : F) ^ 2 := by
      have := congrArg (fun x : (𝓞 F)ˣ ↦ (x.val : F)) hw_sq.symm; simpa [powMonoidHom] using this
    let wF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom w
    have hn_delta : D.nrd (δ₁⁻¹ * δ₂).1.1.val = (w.val : F) ^ 2 := by
      have hinv1 : D.nrd δ₁.1.1⁻¹.val = (D.nrd δ₁.1.1.val)⁻¹ := eq_inv_of_mul_eq_one_left <| by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc D.nrd (δ₁⁻¹ * δ₂).1.1.val
          = D.nrd δ₁.1.1⁻¹.val * D.nrd δ₂.1.1.val := by
            change D.nrd (δ₁.1.1⁻¹.val * δ₂.1.1.val) = _; rw [map_mul]
        _ = ((hnrd_unit δ₁).choose⁻¹ * (hnrd_unit δ₂).choose).val := by
            rw [hinv1]; simp [(hnrd_unit δ₁).choose_spec, (hnrd_unit δ₂).choose_spec]
        _ = (w.val : F) ^ 2 := h_u12
    have hwF_ne : (wF.val : F) ≠ 0 := by change (w.val : F) ≠ 0; simp [w.ne_zero]
    let ηD : D.plusGroup τ₀ := ⟨centralUnit D wF⁻¹ * (δ₁⁻¹ * δ₂).1.1, by
      show 0 < realEmb τ₀ (D.nrd (centralUnit D wF⁻¹ * (δ₁⁻¹ * δ₂).1.1).val)
      rw [Units.val_mul, map_mul, nrd_centralUnit, Units.val_inv_eq_inv_val, inv_pow, hn_delta,
        show (wF.val : F) = (w.val : F) from rfl, inv_mul_cancel₀ (pow_ne_zero 2 (by simp)), map_one]
      exact one_pos⟩
    have hη_nrd : D.nrd ηD.1.val = 1 := by
      change D.nrd ((centralUnit D wF⁻¹).val * (δ₁⁻¹ * δ₂).1.1.val) = 1
      rw [map_mul, nrd_centralUnit, Units.val_inv_eq_inv_val, inv_pow, hn_delta]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hwF_ne)
    let qHom : D.Carrier →+* carayolAlg D E :=
      { toFun := quatMap (algebraMap F E)
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
    let ηG : (carayolAlg D E)ˣ := Units.map qHom.toMonoidHom ηD.1
    have hη_rat : ηG ∈ carayolSimilRatPos D d := ⟨1, one_pos, by
      have hsf (x : F) : star (algebraMap F E x) = algebraMap F E x := cmCompositum_star_algebraMap F d x
      have hst : carayolStar (quatMap (algebraMap F E) ηD.1.val) = quatMap (algebraMap F E) (star ηD.1.val) := by
        ext <;> simp [carayolStar, quatMap, hsf]
      change quatMap (algebraMap F E) ηD.1.val * carayolStar (quatMap (algebraMap F E) ηD.1.val) =
        { re := (1 : ℚ), imI := 0, imJ := 0, imK := 0 }
      rw [hst, ← map_mul, QuaternionAlgebra.mul_star_eq_coe]
      change quatMap (algebraMap F E) (algebraMap F D.Carrier (D.nrd ηD.1.val)) = 1
      rw [hη_nrd, map_one, map_one]⟩
    have hη_stab : ⟨ηG, hη_rat⟩ ∈ gPrimeGammaStab D d K c.out := by
      refine (hKW _).mpr ?_
      have hw_K_E : Units.map fOE.toMonoidHom w⁻¹ ∈ finAdeleCongr E M₀ := by
        have hmem (u : (𝓞 F)ˣ) (hu : u ∈ U_K) : ∃ y ∈ New.Ô E, fOE u.val = 1 + (M₀ : ℤ) • y := by
          have hmk : Ideal.Quotient.mk I_M (u : 𝓞 F) = Ideal.Quotient.mk I_M 1 := by
            simpa [U_K, Units.ext_iff] using hu
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)
          refine ⟨fOE z, ?_, ?_⟩
          · change algebraMap E (New.𝔸f E) (algebraMap F E (algebraMap (𝓞 F) F z)) ∈ New.Ô E
            rw [← New.adeleMap_algebraMap (algebraMap F E)]
            exact (New.adeleMap_mem_Ô (f := algebraMap F E)).mpr (New.coe_mem_Ô z)
          · have h1 : (u : 𝓞 F) = 1 + ((M₀ : ℤ) : 𝓞 F) * z := by linear_combination hz
            simpa [map_add, map_one, map_mul, map_intCast, zsmul_eq_mul] using congrArg fOE h1
        exact ⟨hmem w⁻¹ (U_K.inv_mem hw_UK), hmem w (by simpa using hw_UK)⟩
      have hV1 : Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹) ∈ V := by
        have hcm (r : New.𝔸f E) (hr : r ∈ New.Ô E) : carayolCMInclAdelic D E r ∈ adelicCarayolOrder 𝒪 d :=
          fun w₀ ↦ Subring.subset_closure (Or.inl ⟨⟨r w₀, New.mem_LocInt.mpr (New.mem_Ô.mp hr w₀)⟩, rfl⟩)
        obtain ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ := hw_K_E
        exact hM₀_unit _ ⟨carayolCMInclAdelic D E y, hcm y hy, by
            change carayolCMInclAdelic D E (Units.map fOE.toMonoidHom w⁻¹).val = _
            rw [hy_eq, map_add, map_one, map_zsmul]⟩
          ⟨carayolCMInclAdelic D E y', hcm y' hy', by
            change carayolCMInclAdelic D E (Units.map fOE.toMonoidHom w⁻¹)⁻¹.val = _
            rw [hy'_eq, map_add, map_one, map_zsmul]⟩
      have hconj_eq : (c.out⁻¹ * carayolSimilRatPosToAdelic ⟨ηG, hη_rat⟩ * c.out).val =
          Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹) *
            carayolQuatInclAdelic D E (q_c⁻¹ * D.diagEmb (δ₁⁻¹ * δ₂).1.1 * q_c) := by
        have hc_inv : (c.out⁻¹).val = carayolQuatInclAdelic D E q_c⁻¹ *
            (Units.map (carayolCMInclAdelic D E).toMonoidHom (gPrimeCMFactor c))⁻¹ := by
          apply Units.ext; change (c.out.val⁻¹).val = _
          rw [gPrimeCurveFactor_spec c, mul_inv_rev, ← map_inv, ← map_inv]
        have hη_ad : (carayolSimilRatPosToAdelic ⟨ηG, hη_rat⟩).val =
            Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹) *
              carayolQuatInclAdelic D E (D.diagEmb (δ₁⁻¹ * δ₂).1.1) := by
          apply Units.ext
          have hcar : ((carayolSimilRatPosToAdelic ⟨ηG, hη_rat⟩).val : carayolAdelicAlg D E) =
              quatMap (algebraMap E (New.𝔸f E)) (quatMap (algebraMap F E) ηD.1.val) := rfl
          have hfd (x : F) : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) x) =
              algebraMap E (New.𝔸f E) (algebraMap F E x) :=
            New.adeleMap_algebraMap (algebraMap F E) x
          have hq_diag : (carayolQuatInclAdelic D E (D.diagEmb (δ₁⁻¹ * δ₂).1.1)).val =
              quatMap ((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) (δ₁⁻¹ * δ₂).1.1.val :=
            QuaternionAlgebra.ext (hfd _) (hfd _) (hfd _) (hfd _)
          rw [hcar, Units.val_mul (Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹)),
            hq_diag]
          change quatMap (algebraMap E (New.𝔸f E))
              (quatMap (algebraMap F E) ((centralUnit D wF⁻¹).val * (δ₁⁻¹ * δ₂).1.1.val)) = _
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
            simp [centralUnit, wF, fOE, carayolCMInclAdelic, quatMap]
        change (c.out⁻¹).val * (carayolSimilRatPosToAdelic ⟨ηG, hη_rat⟩).val * c.out.val = _
        have hm : (c.out⁻¹).val * (carayolSimilRatPosToAdelic ⟨ηG, hη_rat⟩).val * c.out.val =
            Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹) *
              (carayolQuatInclAdelic D E q_c⁻¹ * carayolQuatInclAdelic D E (D.diagEmb (δ₁⁻¹ * δ₂).1.1) *
                carayolQuatInclAdelic D E q_c) := by
          rw [hc_inv, hη_ad, gPrimeCurveFactor_spec c]
          let e₁ := Units.map (carayolCMInclAdelic D E).toMonoidHom (gPrimeCMFactor c)
          let e₂ := Units.map (carayolCMInclAdelic D E).toMonoidHom (Units.map fOE.toMonoidHom w⁻¹)
          let a₁ := carayolQuatInclAdelic D E q_c⁻¹
          let a₂ := carayolQuatInclAdelic D E (D.diagEmb (δ₁⁻¹ * δ₂).1.1)
          let a₃ := carayolQuatInclAdelic D E q_c
          have hc12 : e₂ * e₁ = e₁ * e₂ := by simp only [e₁, e₂, ← map_mul, mul_comm]
          have hca2 : a₂ * e₁ = e₁ * a₂ := cmIncl_comm_quatIncl _ _
          have hca1 : a₁ * e₂ = e₂ * a₁ := cmIncl_comm_quatIncl _ _
          calc (a₁ * e₁⁻¹) * (e₂ * a₂) * (e₁ * a₃)
              = a₁ * (e₁⁻¹ * (e₂ * (a₂ * e₁))) * a₃ := by simp only [mul_assoc]
            _ = a₁ * (e₁⁻¹ * (e₁ * e₂ * a₂)) * a₃ := by rw [hca2, ← mul_assoc e₂, hc12]
            _ = (a₁ * e₂) * a₂ * a₃ := by simp only [mul_assoc, inv_mul_cancel_left]
            _ = e₂ * (a₁ * a₂ * a₃) := by rw [hca1]; simp only [mul_assoc]
        simpa only [(carayolQuatInclAdelic D E).map_mul] using hm
      exact hconj_eq ▸ hVV _ hV1 _ (hK_D_V _ hKD)
    refine QuotientGroup.eq.mpr ⟨⟨⟨ηG, hη_rat⟩, hη_stab⟩, ?_⟩
    have hη_eq := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat (gPrimeCurveFactor_spec c) hη_stab
    have hch_eq : hη_eq.choose = ηD := Subtype.ext (Units.ext (quatMap_diag_inj D d <| by
      rw [← hη_eq.choose_spec.2.1]; rfl))
    change gPrimeToGammaBar τ₀ 𝒪 hNeat c ⟨⟨ηG, hη_rat⟩, hη_stab⟩ =
      QuotientGroup.mk δ₁⁻¹ * QuotientGroup.mk δ₂
    have hbar_eq : gPrimeToGammaBar τ₀ 𝒪 hNeat c ⟨⟨ηG, hη_rat⟩, hη_stab⟩ =
        QuotientGroup.mk ⟨hη_eq.choose, hη_eq.choose_spec.2.2.1⟩ := rfl
    rw [hbar_eq, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq.mpr
    have hw_cent : wF ∈ centralStab D (D.adelicOrderUnits 𝒪) := fun v ↦ by
      have hwv (u : (𝓞 F)ˣ) : (New.evalAt v (algebraMap F (New.𝔸f F) (u.val : F))) ∈ New.LocInt v :=
        New.mem_LocInt.mpr (New.mem_Ô.mp (New.coe_mem_Ô u.1) v)
      refine ⟨?_, ?_⟩
      · change quatMap (New.evalAt v) (⟨algebraMap F (New.𝔸f F) wF.val, 0, 0, 0⟩ : D.AdelicRing) ∈ D.localOrder 𝒪 v
        rw [show quatMap (New.evalAt v) (⟨algebraMap F (New.𝔸f F) wF.val, 0, 0, 0⟩ : D.AdelicRing) =
            (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v))
              ⟨_, hwv w⟩ from QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)]
        exact Subring.subset_closure (Or.inl ⟨⟨_, hwv w⟩, rfl⟩)
      · rw [← map_inv, ← map_inv]
        change quatMap (New.evalAt v) (⟨algebraMap F (New.𝔸f F) wF⁻¹.val, 0, 0, 0⟩ : D.AdelicRing) ∈ D.localOrder 𝒪 v
        rw [show quatMap (New.evalAt v) (⟨algebraMap F (New.𝔸f F) wF⁻¹.val, 0, 0, 0⟩ : D.AdelicRing) =
            (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v))
              ⟨_, hwv w⁻¹⟩ from QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)]
        exact Subring.subset_closure (Or.inl ⟨⟨_, hwv w⁻¹⟩, rfl⟩)
    refine ⟨wF, hw_cent, ?_⟩
    change hη_eq.choose.1⁻¹ * (δ₁⁻¹ * δ₂).1.1 = centralUnit D wF
    rw [hch_eq]
    have hη_u : ηD.1 = centralUnit D wF⁻¹ * (δ₁⁻¹ * δ₂).1.1 := rfl
    rw [hη_u, mul_inv_rev, map_inv, inv_inv, mul_assoc]
    apply Units.ext
    have hcomm : (δ₁⁻¹ * δ₂).1.1.val * (centralUnit D wF).val =
        (centralUnit D wF).val * (δ₁⁻¹ * δ₂).1.1.val :=
      (Algebra.commutes wF.val _).symm
    rw [Units.val_mul, Units.val_mul, ← hcomm, ← mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  exact Finite.of_surjective (fun x : Set.range φ ↦ ψ x.2.choose) fun b ↦
    let ⟨a, ha⟩ := hψ_surj b
    ⟨⟨φ a, a, rfl⟩, (himp _ _ (Exists.choose_spec (⟨a, rfl⟩ : ∃ x, φ x = φ a))).trans ha⟩

end GammaBarEmb

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma trd_isIntegral_of_pow_eq_one {D : QuatAlg F} {d₀ : D.Carrierˣ}
    {m : ℕ} (hm : 0 < m) (hpow : d₀ ^ m = 1) (hnrd : D.nrd d₀.val = 1) :
    IsIntegral ℤ (D.trd d₀.val) := by
  let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ m - 1}
  let xbar : Polynomial ℤ ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hx_pow : xbar ^ m = 1 := by
    change Ideal.Quotient.mk I (Polynomial.X ^ m) = Ideal.Quotient.mk I 1
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  have hx_int : IsIntegral ℤ xbar :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hx_pow]⟩
  obtain ⟨P, hP_monic, hP_root⟩ := hx_int.add (hx_int.pow (m - 1))
  let ev : Polynomial ℤ →+* D.Carrier := (Polynomial.aeval d₀.val).toRingHom
  have hev_ker : I ≤ RingHom.ker ev := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| by
    change Polynomial.aeval d₀.val (Polynomial.X ^ m - 1) = 0
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Units.val_pow_eq_pow_val, hpow,
      Units.val_one, sub_self])
  let φ : Polynomial ℤ ⧸ I →+* D.Carrier := Ideal.Quotient.lift I ev hev_ker
  have hinv_eq : d₀.val ^ (m - 1) = star d₀.val := by
    have hmul1 : d₀.val * d₀.val ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm]; exact congrArg Units.val hpow
    have hmul2 : d₀.val * star d₀.val = 1 := by
      rw [QuaternionAlgebra.mul_star_eq_coe]; change algebraMap F D.Carrier (D.nrd d₀.val) = 1; rw [hnrd, map_one]
    calc d₀.val ^ (m - 1) = (star d₀.val * d₀.val) * d₀.val ^ (m - 1) := by
          have hst : star d₀.val * d₀.val = 1 := by
            have hre : (star d₀.val * d₀.val).re = 1 := by
              rw [show (star d₀.val * d₀.val).re = (d₀.val * star d₀.val).re from by
                rcases d₀.val with ⟨_, _, _, _⟩; simp]
              rw [congrArg QuaternionAlgebra.re hmul2]; rfl
            exact (QuaternionAlgebra.star_mul_eq_coe d₀.val).trans
              (by rw [hre]; exact map_one (algebraMap F D.Carrier))
          rw [hst, one_mul]
      _ = star d₀.val := by rw [mul_assoc, hmul1, mul_one]
  have htrd_eq : φ (xbar + xbar ^ (m - 1)) = algebraMap F D.Carrier (D.trd d₀.val) := by
    have h1 : φ xbar = d₀.val := by simp [φ, xbar, ev]
    rw [map_add, map_pow, h1, hinv_eq]
    rcases d₀.val with ⟨_, _, _, _⟩; ext <;> simp [QuatAlg.trd, quatTrd, two_mul]
  refine ⟨P, hP_monic, ?_⟩
  apply (algebraMap F D.Carrier).injective
  have h0 := congrArg φ hP_root
  rw [map_zero, Polynomial.hom_eval₂,
    show φ.comp (algebraMap ℤ (Polynomial ℤ ⧸ I)) = Int.castRingHom D.Carrier from
      RingHom.ext fun n ↦ by simp,
    htrd_eq] at h0
  rw [Polynomial.hom_eval₂, map_zero,
    show (algebraMap F D.Carrier).comp (algebraMap ℤ F) = Int.castRingHom D.Carrier from
      RingHom.ext fun n ↦ by simp]
  exact h0

end Lib.HilbertGalois.Carayol
