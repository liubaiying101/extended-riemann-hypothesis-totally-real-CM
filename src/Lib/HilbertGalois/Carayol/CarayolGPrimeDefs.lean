module

public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolCentralUnits
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolSimilCongrFactor
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Native `G'`-Curve Components, Congruence Neatness Level, and Stabilizers

Defines:
1. `gPrimeCurveSetoid`, `G'CurveComponents D d K`, and `finite_gPrimeCurveComponents`.
2. `isOpen_adelicOrderUnits` and `exists_carayol_neat_order_denom`.
3. `CarayolGPrimeNeatLevel` and `gPrimeGammaStab`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section NeatAndComponents

/-- Double-coset setoid `G'(ℚ)⁺ \ G'(𝔸_f) / K` on `carayolSimilAdelic D d`. -/
def gPrimeCurveSetoid (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d)) :
    Setoid (carayolSimilAdelic D d) where
  r g₁ g₂ := ∃ (γ : carayolSimilRatPos D d) (k : K),
    carayolSimilRatPosToAdelic γ * g₁ * k.1 = g₂
  iseqv :=
    ⟨fun _ ↦ ⟨1, 1, by simp⟩,
     fun ⟨γ, k, h⟩ ↦ ⟨γ⁻¹, k⁻¹, by rw [← h, map_inv, Subgroup.coe_inv]; group⟩,
     fun ⟨γ₁, k₁, h₁⟩ ⟨γ₂, k₂, h₂⟩ ↦ ⟨γ₂ * γ₁, k₁ * k₂, by
       rw [← h₂, ← h₁, map_mul, Subgroup.coe_mul]; group⟩⟩

/-- Component set `G'(ℚ)⁺ \ G'(𝔸_f) / K` of the `G'` Shimura curve. -/
abbrev G'CurveComponents (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d)) :=
  Quotient (gPrimeCurveSetoid D d K)

/-- Finiteness of `G'CurveComponents D d K` for any open `K ≤ G'(𝔸_f)`. -/
theorem finite_gPrimeCurveComponents {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d))) :
    Finite (G'CurveComponents D d K) := by
  classical
  obtain ⟨S, hS⟩ := finite_doubleCoset_carayolSimil hF hindef 𝒪 d hKo
  refine Finite.of_surjective
    (fun s : S ↦ (Quotient.mk (gPrimeCurveSetoid D d K) s.1)) fun c ↦ ?_
  induction c using Quotient.inductionOn with | _ g =>
  obtain ⟨γ, hγ, s, hs, k, hk, hg⟩ := hS g
  refine ⟨⟨s, hs⟩, Quotient.sound ⟨⟨γ, hγ⟩, ⟨k, hk⟩, hg.symm⟩⟩

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma isOpen_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    IsOpen (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
  let K₁ : Subgroup D.QuatAdelic := quatAdelicCongr D 𝒪 1
  have hK₁_open : IsOpen (K₁ : Set D.QuatAdelic) := isOpen_quatAdelicCongr D 𝒪 one_ne_zero
  have hK₁_le : K₁ ≤ D.adelicOrderUnits 𝒪 := fun q ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ v ↦
    ⟨by change quatMap (New.evalAt v) q.val ∈ _
        rw [hy_eq, map_add, map_one, map_zsmul]
        exact (D.localOrder 𝒪 v).add_mem (D.localOrder 𝒪 v).one_mem
          ((D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem (hy v) _),
     by change quatMap (New.evalAt v) q⁻¹.val ∈ _
        rw [hy'_eq, map_add, map_one, map_zsmul]
        exact (D.localOrder 𝒪 v).add_mem (D.localOrder 𝒪 v).one_mem
          ((D.localOrder 𝒪 v).toAddSubgroup.zsmul_mem (hy' v) _)⟩
  let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have h_cont_right (u : D.QuatAdelic) : Continuous fun x : D.QuatAdelic ↦ x * u⁻¹ := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    have heq : (fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (x * u⁻¹)) =
        fun x ↦ (x.val * u⁻¹.val, MulOpposite.op (u.val * x⁻¹.val)) :=
      funext fun x ↦ Prod.ext rfl (congrArg MulOpposite.op (by rw [mul_inv_rev, inv_inv, Units.val_mul]))
    change Continuous fun x : D.QuatAdelic ↦ Units.embedProduct D.AdelicRing (x * u⁻¹); rw [heq]
    exact ((continuous_fst.comp Units.isInducing_embedProduct.continuous).mul continuous_const).prodMk
      (MulOpposite.continuous_op.comp (continuous_const.mul
        (MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous))))
  refine isOpen_iff_forall_mem_open.mpr fun u hu ↦
    ⟨(fun x ↦ x * u⁻¹) ⁻¹' K₁, fun x hx ↦ ?_, hK₁_open.preimage (h_cont_right u), by
      show u * u⁻¹ ∈ K₁; rw [mul_inv_cancel]; exact K₁.one_mem⟩
  rw [← inv_mul_cancel_right x u]; exact (D.adelicOrderUnits 𝒪).mul_mem (hK₁_le hx) hu

/-- Unconditional neatness scale `N_ord > 0` clearing coordinates/norms of `adelicCarayolOrder` and
factoring `carayolCongruenceSimil 𝒪 d N_ord` into `New.idelesUnitOff ∅ × D.adelicOrderUnits 𝒪`. -/
theorem exists_carayol_neat_order_denom (D : QuatAlg F) (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] :
    ∃ N_ord : ℕ, 0 < N_ord ∧
      (∀ y ∈ adelicCarayolOrder 𝒪 d,
        (N_ord : New.𝔸f (cmCompositum F d)) * y.re ∈ New.Ô (cmCompositum F d) ∧
        (N_ord : New.𝔸f (cmCompositum F d)) * quatTrd y ∈ New.Ô (cmCompositum F d) ∧
        (N_ord : New.𝔸f (cmCompositum F d)) * quatNrd y ∈ New.Ô (cmCompositum F d)) ∧
      (∀ k ∈ carayolCongruenceSimil 𝒪 d N_ord,
        ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
          e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
          k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
            carayolQuatInclAdelic D (cmCompositum F d) q) := by
  let E := cmCompositum F d
  obtain ⟨M₁, hM₁_pos, hfac⟩ := exists_congruenceSimil_factor_mem 𝒪 d
    (isOpen_adelicOrderUnits D 𝒪) (New.isOpen_idelesUnitOff ∅)
  let eqv := QuaternionAlgebra.equivTuple
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
    (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)
  have hre_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.re) :=
    (continuous_apply 0).comp (continuous_induced_dom : Continuous eqv)
  have hi_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imI) :=
    (continuous_apply 1).comp (continuous_induced_dom : Continuous eqv)
  have hj_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imJ) :=
    (continuous_apply 2).comp (continuous_induced_dom : Continuous eqv)
  have hk_c : Continuous (fun z : carayolAdelicAlg D E ↦ z.imK) :=
    (continuous_apply 3).comp (continuous_induced_dom : Continuous eqv)
  let cA : New.𝔸f E := algebraMap E (New.𝔸f E) (algebraMap F E D.a)
  let cB : New.𝔸f E := algebraMap E (New.𝔸f E) (algebraMap F E D.b)
  have htrd_c : Continuous (quatTrd : carayolAdelicAlg D E → New.𝔸f E) :=
    ((continuous_const : Continuous (fun _ : carayolAdelicAlg D E ↦ (2 : New.𝔸f E))).mul
      hre_c).congr fun z ↦ by rcases z with ⟨_, _, _, _⟩; simp [quatTrd]
  have hnrd_c : Continuous (quatNrd : carayolAdelicAlg D E → New.𝔸f E) := by
    have hf : Continuous (fun z : carayolAdelicAlg D E ↦
        z.re * z.re - cA * (z.imI * z.imI) - cB * (z.imJ * z.imJ) + cA * cB * (z.imK * z.imK)) :=
      (((hre_c.mul hre_c).sub (continuous_const.mul (hi_c.mul hi_c))).sub
        (continuous_const.mul (hj_c.mul hj_c))).add
        ((continuous_const.mul continuous_const).mul (hk_c.mul hk_c))
    exact hf.congr fun z ↦ by rcases z with ⟨_, _, _, _⟩; simp [quatNrd, cA, cB]; ring
  let g3 (z : carayolAdelicAlg D E) : Fin 3 → New.𝔸f E := ![z.re, quatTrd z, quatNrd z]
  have hg3_c : Continuous g3 := continuous_pi fun i ↦ by fin_cases i <;> assumption
  have hO3 : Set.pi Set.univ (fun _ : Fin 3 ↦ (New.Ô E : Set (New.𝔸f E))) ∈ nhds (0 : Fin 3 → New.𝔸f E) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).mem_nhds fun _ _ ↦ (New.Ô E).zero_mem
  obtain ⟨M₂, hM₂_ne, hM₂⟩ := New.exists_natCast_smul_mem_of_isCompact E
    ((isCompact_adelicCarayolOrder 𝒪 d).image hg3_c) hO3
  have hM₂_pos : 0 < M₂ := Nat.pos_of_ne_zero hM₂_ne
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁_pos hM₂_pos, fun y hy ↦ ?_, fun k hk ↦ hfac k ?_⟩
  · have hm := hM₂ (g3 y) ⟨y, hy, rfl⟩
    have hmul (x : New.𝔸f E) (hx : (M₂ : New.𝔸f E) * x ∈ New.Ô E) :
        ((M₁ * M₂ : ℕ) : New.𝔸f E) * x ∈ New.Ô E := by
      rw [Nat.cast_mul, mul_assoc]
      simpa [zsmul_eq_mul] using (New.Ô E).toAddSubgroup.zsmul_mem hx M₁
    exact ⟨hmul y.re (by simpa [g3, smul_eq_mul] using hm 0 (Set.mem_univ _)),
      hmul (quatTrd y) (by simpa [g3, smul_eq_mul] using hm 1 (Set.mem_univ _)),
      hmul (quatNrd y) (by simpa [g3, smul_eq_mul] using hm 2 (Set.mem_univ _))⟩
  · obtain ⟨hs, ⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ := hk
    have hsm (z : carayolAdelicAlg D E) : ((M₁ * M₂ : ℕ) : ℤ) • z = (M₁ : ℤ) • ((M₂ : ℤ) • z) := by
      rw [Nat.cast_mul, mul_smul, ← mul_smul, mul_comm (M₁ : ℤ), mul_smul]
    exact ⟨hs, ⟨(M₂ : ℤ) • y, (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy _, by rwa [← hsm]⟩,
      ⟨(M₂ : ℤ) • y', (adelicCarayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy' _, by rwa [← hsm]⟩⟩

/-- Congruence neatness datum on an open subgroup `K ≤ carayolSimilAdelic D d`. -/
structure CarayolGPrimeNeatLevel (D : QuatAlg F) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d)) where
  p_neat : ℕ
  hp_prime : p_neat.Prime
  hp_deg : 2 * Module.finrank ℚ F + 2 ≤ p_neat
  hp_5 : 5 ≤ p_neat
  hp_tor : ¬ p_neat ∣ NumberField.Units.torsionOrder (cmCompositum F d)
  hK_scale : ∀ k ∈ K, carayolSimilScaleVal k = 1
  hK_order : ∀ k ∈ K, k.val.val ∈ adelicCarayolOrder 𝒪 d
  hK_fac : ∀ k ∈ K,
    ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
      e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
      k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) q
  hK_congr_p : ∀ k ∈ K, ∀ w : New.FinPlace (cmCompositum F d),
    (p_neat : 𝓞 (cmCompositum F d)) ∈ w.asIdeal →
      (quatTrd k.val.val w - 2) / (p_neat : New.LocField w) ∈ New.LocInt w ∧
      (quatNrd k.val.val w - 1) / (p_neat : New.LocField w) ∈ New.LocInt w

/-- Congruence stabilizer subgroup `gPrimeGammaStab K g = G'(ℚ)⁺ ∩ g K g⁻¹`. -/
def gPrimeGammaStab (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (g : carayolSimilAdelic D d) : Subgroup (carayolSimilRatPos D d) where
  carrier := {γ | g⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K}
  one_mem' := by simp
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change g⁻¹ * (carayolSimilRatPosToAdelic (γ₁ * γ₂)) * g ∈ K
    rw [map_mul, show g⁻¹ * (carayolSimilRatPosToAdelic γ₁ * carayolSimilRatPosToAdelic γ₂) * g =
      (g⁻¹ * carayolSimilRatPosToAdelic γ₁ * g) * (g⁻¹ * carayolSimilRatPosToAdelic γ₂ * g) by group]
    exact K.mul_mem h₁ h₂
  inv_mem' {γ} h := by
    change g⁻¹ * carayolSimilRatPosToAdelic γ⁻¹ * g ∈ K
    rw [map_inv, show g⁻¹ * (carayolSimilRatPosToAdelic γ)⁻¹ * g =
      (g⁻¹ * carayolSimilRatPosToAdelic γ * g)⁻¹ by group]
    exact K.inv_mem h

lemma carayolSimilScaleVal_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) :
    carayolSimilScaleVal g⁻¹ = (carayolSimilScaleVal g)⁻¹ := by
  have h1 : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
    mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
      (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)
  exact eq_inv_of_mul_eq_one_left <| by
    rw [← carayolSimilScaleVal_mul, inv_mul_cancel, h1]

/-- CM-idele factor of `c.out` from `carayolSimilAdelic_factor_quat_cm`. -/
def gPrimeCMFactor {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (c : G'CurveComponents D d K) : (New.𝔸f (cmCompositum F d))ˣ :=
  (carayolSimilAdelic_factor_quat_cm c.out).choose

/-- Quaternion-adelic factor of `c.out` from `carayolSimilAdelic_factor_quat_cm`. -/
def gPrimeQuatFactor {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (c : G'CurveComponents D d K) : D.QuatAdelic :=
  (carayolSimilAdelic_factor_quat_cm c.out).choose_spec.choose

lemma gPrimeCurveFactor_spec {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (c : G'CurveComponents D d K) :
    c.out.val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom (gPrimeCMFactor c) *
        carayolQuatInclAdelic D (cmCompositum F d) (gPrimeQuatFactor c) :=
  (carayolSimilAdelic_factor_quat_cm c.out).choose_spec.choose_spec

omit [NumberField.IsTotallyReal F] in
lemma cmIncl_comm_quatIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    (a : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic) :
    carayolQuatInclAdelic D (cmCompositum F d) q *
        Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom a =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom a *
        carayolQuatInclAdelic D (cmCompositum F d) q := by
  apply Units.ext; rcases q.val with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolCMInclAdelic, carayolQuatInclAdelic, mul_comm]

lemma quatIncl_mem_adelicOrderUnits {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {k : carayolSimilAdelic D d}
    (hfac : ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
      e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
      k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) q)
    {x : D.QuatAdelic} (hx : k.val = carayolQuatInclAdelic D (cmCompositum F d) x) :
    x ∈ D.adelicOrderUnits 𝒪 := by
  let E := cmCompositum F d
  obtain ⟨e, q, he_unit, hq_ord, hk_eq⟩ := hfac
  have hrel : carayolQuatInclAdelic D E (q⁻¹ * x) =
      Units.map (carayolCMInclAdelic D E).toMonoidHom e := by
    rw [map_mul, map_inv, ← hx, hk_eq, ← cmIncl_comm_quatIncl, ← mul_assoc, inv_mul_cancel, one_mul]
  let r : D.QuatAdelic := q⁻¹ * x
  have hre : New.finAdeleIncl F E r.val.re = e.val := congrArg (fun z ↦ z.val.re) hrel
  have himI : r.val.imI = 0 := New.adeleMap_injective (algebraMap F E)
    ((congrArg (fun z ↦ z.val.imI) hrel).trans (map_zero _).symm)
  have himJ : r.val.imJ = 0 := New.adeleMap_injective (algebraMap F E)
    ((congrArg (fun z ↦ z.val.imJ) hrel).trans (map_zero _).symm)
  have himK : r.val.imK = 0 := New.adeleMap_injective (algebraMap F E)
    ((congrArg (fun z ↦ z.val.imK) hrel).trans (map_zero _).symm)
  have hrinv : r⁻¹.val.imI = 0 ∧ r⁻¹.val.imJ = 0 ∧ r⁻¹.val.imK = 0 := by
    have hrel' := congrArg (·⁻¹) hrel; rw [← map_inv, ← map_inv] at hrel'
    exact ⟨New.adeleMap_injective (algebraMap F E) ((congrArg (fun z ↦ z.val.imI) hrel').trans (map_zero _).symm),
      New.adeleMap_injective (algebraMap F E) ((congrArg (fun z ↦ z.val.imJ) hrel').trans (map_zero _).symm),
      New.adeleMap_injective (algebraMap F E) ((congrArg (fun z ↦ z.val.imK) hrel').trans (map_zero _).symm)⟩
  let c : (New.𝔸f F)ˣ :=
    ⟨r.val.re, r⁻¹.val.re,
      by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (mul_inv_cancel r))
         simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
           himI, himJ, himK, hrinv.1, hrinv.2.1, hrinv.2.2, zero_mul, mul_zero, add_zero, sub_zero] at hmul
         exact hmul,
      by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (inv_mul_cancel r))
         simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
           himI, himJ, himK, hrinv.1, hrinv.2.1, hrinv.2.2, zero_mul, mul_zero, add_zero, sub_zero] at hmul
         exact hmul⟩
  have hc_unit : c ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun v _ ↦ by
    obtain ⟨w, -, hwv⟩ := (New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_above (L := E)
    obtain ⟨r₀, hr₀, hr_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) hwv
    exact (pow_eq_one_iff_of_nonneg zero_le hr₀).mp <| by
      rw [← hr_pow, ← New.adeleMap_apply (algebraMap F E) hwv c.val, show New.finAdeleIncl F E c.val = e.val from hre]
      exact New.mem_idelesUnitOff.mp he_unit w (Set.notMem_empty _)
  have hsc_ord : carayolQuatScalarUnit D c ∈ D.adelicOrderUnits 𝒪 := fun v ↦
    ⟨by change quatMap (New.evalAt v) (⟨c.val, 0, 0, 0⟩ : D.AdelicRing) ∈ D.localOrder 𝒪 v
        have hc_int : c.val v ∈ New.LocInt v := New.mem_LocInt.mpr
          (New.mem_idelesUnitOff.mp hc_unit v (Set.notMem_empty _)).le
        rw [show quatMap (New.evalAt v) (⟨c.val, 0, 0, 0⟩ : D.AdelicRing) =
            (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v))
              ⟨c.val v, hc_int⟩ from
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)]
        exact Subring.subset_closure (Or.inl ⟨⟨c.val v, hc_int⟩, rfl⟩),
     by change quatMap (New.evalAt v) (⟨c⁻¹.val, 0, 0, 0⟩ : D.AdelicRing) ∈ D.localOrder 𝒪 v
        have hci_int : c⁻¹.val v ∈ New.LocInt v := New.mem_LocInt.mpr
          (New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).inv_mem hc_unit) v (Set.notMem_empty _)).le
        rw [show quatMap (New.evalAt v) (⟨c⁻¹.val, 0, 0, 0⟩ : D.AdelicRing) =
            (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v))
              ⟨c⁻¹.val v, hci_int⟩ from
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)]
        exact Subring.subset_closure (Or.inl ⟨⟨c⁻¹.val v, hci_int⟩, rfl⟩)⟩
  have hx_eq : x = q * carayolQuatScalarUnit D c := by
    have : r = carayolQuatScalarUnit D c := Units.ext (QuaternionAlgebra.ext rfl himI himJ himK)
    rw [← this]; simp [r]
  rw [hx_eq]; exact (D.adelicOrderUnits 𝒪).mul_mem hq_ord hsc_ord

lemma quatNrd_mk' {R : Type*} [CommRing R] {a b : R} (r i j l : R) :
    quatNrd (⟨r, i, j, l⟩ : ℍ[R, a, b]) = r * r - a * (i * i) - b * (j * j) + a * b * (l * l) := by
  simp [quatNrd]; ring

lemma quatNrd_quatMap' {R S : Type*} [CommRing R] [CommRing S] {a b : R} {a' b' : S}
    (f : R →+* S) (ha : f a = a') (hb : f b = b') (r i j l : R) :
    quatNrd (⟨f r, f i, f j, f l⟩ : ℍ[S, a', b']) = f (quatNrd (⟨r, i, j, l⟩ : ℍ[R, a, b])) := by
  subst ha; subst hb
  rw [quatNrd_mk', quatNrd_mk', map_add, map_sub, map_sub]
  simp only [map_mul]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma quatNrd_evalAt {D : QuatAlg F} (v : New.FinPlace F) (x : D.AdelicRing) :
    (quatNrd x) v = quatNrd (quatMap (New.evalAt v) x) := by
  rcases x with ⟨r, i, j, l⟩
  exact (quatNrd_quatMap' (New.evalAt v) rfl rfl r i j l).symm

lemma quatMap_smul_eq' {R S : Type*} [CommRing R] [CommRing S] {a b : R} {a' b' : S}
    (f : R →+* S) (ha : f a = a') (hb : f b = b') (c : R) (x : ℍ[R, a, b]) :
    (⟨f c, 0, 0, 0⟩ : ℍ[S, a', b']) *
        (⟨f x.re, f x.imI, f x.imJ, f x.imK⟩ : ℍ[S, a', b']) =
      (⟨f (c * x.re), f (c * x.imI), f (c * x.imJ), f (c * x.imK)⟩ : ℍ[S, a', b']) := by
  subst ha; subst hb
  rcases x with ⟨r, i, j, l⟩
  ext <;> simp [map_mul]

lemma quatNrd_mem_Ô_of_fac {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {k : carayolSimilAdelic D d}
    (hfac : ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
      e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
      k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) q) :
    quatNrd k.val.val ∈ New.Ô (cmCompositum F d) := by
  let E := cmCompositum F d
  obtain ⟨e_k, q_k, he_k, hq_k, hk_fac⟩ := hfac
  refine New.mem_Ô.mpr fun (w' : New.FinPlace E) ↦ New.mem_LocInt.mpr ?_
  have hk_w : k.val.val = carayolCMInclAdelic D E e_k.val * carayolQuatInclRing D E q_k.val :=
    congrArg Units.val hk_fac
  have hq_nrd : quatNrd (carayolQuatInclRing D E q_k.val) = New.finAdeleIncl F E (quatNrd q_k.val) := by
    rcases q_k.val with ⟨r, i, j, l⟩
    exact quatNrd_quatMap' (New.finAdeleIncl F E)
      (New.adeleMap_algebraMap (algebraMap F E) D.a)
      (New.adeleMap_algebraMap (algebraMap F E) D.b) r i j l
  have hn_eq : quatNrd k.val.val = e_k.val * e_k.val * New.finAdeleIncl F E (quatNrd q_k.val) := by
    rw [hk_w, map_mul, show quatNrd (carayolCMInclAdelic D E e_k.val) = e_k.val * e_k.val by
      simp [carayolCMInclAdelic, quatNrd], hq_nrd]
  have hv_e : Valued.v (e_k.val w') = 1 := New.mem_idelesUnitOff.mp he_k w' (Set.notMem_empty _)
  have hv_q : Valued.v (New.finAdeleIncl F E (quatNrd q_k.val) w') = 1 := by
    obtain ⟨r₀, _, hr_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w'.below F = w'.below F)
    rw [New.adeleMap_apply (algebraMap F E) rfl (quatNrd q_k.val), hr_pow]
    have hqn : quatNrd q_k.val (w'.below F) = quatNrd (D.evalAt (w'.below F) q_k).val :=
      quatNrd_evalAt (w'.below F) q_k.val
    rw [hqn, valued_quatNrd_eq_one_of_mem_adelicOrderUnits hq_k (w'.below F), one_pow]
  rw [hn_eq]; change Valued.v (e_k.val w' * e_k.val w' * New.finAdeleIncl F E (quatNrd q_k.val) w') ≤ 1
  rw [map_mul, map_mul, hv_e, hv_q, mul_one, mul_one]

end NeatAndComponents

end Lib.HilbertGalois.Carayol
