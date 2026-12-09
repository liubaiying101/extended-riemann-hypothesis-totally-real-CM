module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Polarization-Data Independence and Transport for `AlgHMFData`, `AuxFullLevelGeom`, `Sil24Prop82Geom`

Proves that `QExpansion.mul`, `qExpImage`, `formsOverChar`, and `constTermMap` are independent of
`PolarizationData F` on any totally real number field `F`, and transports `AlgHMFData`,
`AuxFullLevelGeom`, and `Sil24Prop82Geom` between arbitrary polarizations `P₁, P₂`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section PolIndependence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma posGenerator_mem_t (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    posGenerator P 𝔪 ∈ (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, (posGenerator_spec P 𝔪).2]
  simpa using mul_le_mul_of_nonneg_right
    (FractionalIdeal.coeIdeal_le_one (I := 𝔪.1)) zero_le

private lemma exists_posScale_of_polData (P₁ P₂ : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ β : Fˣ, NumberField.IsTotallyPositive (β : F) ∧
      (P₂.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) *
          (P₁.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) ∧
      (β : F) * posGenerator P₁ 𝔪 = posGenerator P₂ 𝔪 := by
  let c := posGeneratorClass 𝔪
  obtain ⟨z, hz, hzeq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp ((P₁.mk_t c).trans (P₂.mk_t c).symm)
  obtain ⟨α, hα, rfl⟩ := NumberField.mem_narrowPrincipalSubgroup.mp hz
  have hαt : (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * (P₁.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [coe_toPrincipalIdeal, mul_comm] using (congrArg Units.val hzeq).symm
  have h1 := posGenerator_spec P₁ 𝔪
  have h2 := posGenerator_spec P₂ 𝔪
  have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((α : F) * posGenerator P₁ 𝔪) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P₂ 𝔪) := by
    rw [map_mul, h1.2, h2.2, hαt]
    ring
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
  have hu' : ((u : 𝓞 F) : F) * ((α : F) * posGenerator P₁ 𝔪) = posGenerator P₂ 𝔪 := by
    simpa [Units.smul_def, Algebra.smul_def] using hu
  have hu_pos : NumberField.IsTotallyPositive ((u : 𝓞 F) : F) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hpos2 := NumberField.isTotallyPositive_iff.mp h2.1 w hw
    have hpos1 := NumberField.isTotallyPositive_iff.mp (hα.mul h1.1) w hw
    rw [← hu', map_mul] at hpos2
    exact pos_of_mul_pos_left hpos2 hpos1.le
  let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  refine ⟨uF * α, hu_pos.mul hα, ?_, ?_⟩
  · have hu_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (uF : F) = 1 :=
      FractionalIdeal.ext fun y ↦ by
        simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def, FractionalIdeal.mem_one_iff]
        have huF_val : (uF : F) = algebraMap (𝓞 F) F u := rfl
        rw [huF_val]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨u * a, by rw [← ha, map_mul, mul_comm]⟩,
          fun ⟨a, ha⟩ ↦ ⟨u⁻¹ * a, by
            rw [← ha, ← map_mul (algebraMap (𝓞 F) F), mul_right_comm, Units.inv_mul, one_mul]⟩⟩
    rw [Units.val_mul, map_mul, hu_sp, one_mul, hαt]
  · simpa [uF, mul_assoc] using hu'

private lemma idealOfPosElem_scale (P₁ P₂ : PolarizationData F) (c : NarrowClassGroup F)
    (β : Fˣ) (hβt : (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) * (P₁.t c : FractionalIdeal (𝓞 F)⁰ F))
    {b : F} (hb : b ∈ (P₁.t c : FractionalIdeal (𝓞 F)⁰ F)) (hb0 : b ≠ 0) :
    idealOfPosElem P₂ c ((β : F) * b) = idealOfPosElem P₁ c b := by
  have hb2 : (β : F) * b ∈ (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hβt]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hb
  have hb2_ne : (β : F) * b ≠ 0 := mul_ne_zero β.ne_zero hb0
  have hβt' : ((P₂.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((β⁻¹ : Fˣ) : F) *
        ((P₁.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h : P₂.t c = toPrincipalIdeal (𝓞 F) F β * P₁.t c :=
      Units.ext (by simpa [coe_toPrincipalIdeal] using hβt)
    rw [← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val, h, mul_inv,
      Units.val_mul, ← map_inv, coe_toPrincipalIdeal, mul_comm]
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change ((idealOfPosElem P₂ c ((β : F) * b)).1 : FractionalIdeal (𝓞 F)⁰ F) =
    ((idealOfPosElem P₁ c b).1 : FractionalIdeal (𝓞 F)⁰ F)
  rw [idealOfPosElem_spec P₂ c hb2 hb2_ne, idealOfPosElem_spec P₁ c hb hb0, hβt',
    map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰) (β : F) b]
  calc (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ b) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((β⁻¹ : Fˣ) : F) *
          ((P₁.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
      = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((β⁻¹ : Fˣ) : F)) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P₁.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)) := by
          ring
    _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P₁.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
          rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ β.ne_zero, map_one, one_mul]

theorem qExpansion_mul_independent_of_P (P₁ P₂ : PolarizationData F) {A : Type*} [CommRing A] :
    QExpansion.mul P₁ (A := A) = QExpansion.mul P₂ := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ Prod.ext (funext fun x ↦ ?_) rfl
  dsimp only [QExpansion.mul, LinearMap.mk₂_apply]
  let c := posGeneratorClass x
  obtain ⟨β, hβpos, hβt, hβg⟩ := exists_posScale_of_polData P₁ P₂ x
  have hβinv_pos : NumberField.IsTotallyPositive ((β⁻¹ : Fˣ) : F) := by
    rw [Units.val_inv_eq_inv_val]; exact hβpos.inv
  congr 1
  refine Finset.sum_bij (fun b₁ _ ↦ (β : F) * b₁) ?_ ?_ ?_ ?_
  · intro b₁ hb₁
    obtain ⟨hb₁t, hb₁pos, hb₁rem⟩ := (Set.Finite.mem_toFinset _).mp hb₁
    refine (Set.Finite.mem_toFinset _).mpr ⟨?_, hβpos.mul hb₁pos, ?_⟩
    · rw [hβt]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hb₁t
    · rw [← hβg, ← mul_sub]; exact hβpos.mul hb₁rem
  · intro a₁ _ a₂ _ h; exact mul_left_cancel₀ β.ne_zero h
  · intro b₂ hb₂
    obtain ⟨hb₂t, hb₂pos, hb₂rem⟩ := (Set.Finite.mem_toFinset _).mp hb₂
    refine ⟨((β⁻¹ : Fˣ) : F) * b₂, (Set.Finite.mem_toFinset _).mpr ⟨?_, hβinv_pos.mul hb₂pos, ?_⟩, ?_⟩
    · have hEq : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((β⁻¹ : Fˣ) : F) *
          (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) = (P₁.t c : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hβt, ← mul_assoc, ← map_mul, Units.val_inv_eq_inv_val,
          inv_mul_cancel₀ β.ne_zero, map_one, one_mul]
      rw [← hEq]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hb₂t
    · have heq : posGenerator P₁ x - ((β⁻¹ : Fˣ) : F) * b₂ =
          ((β⁻¹ : Fˣ) : F) * (posGenerator P₂ x - b₂) := by
        rw [mul_sub, ← hβg, ← mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ β.ne_zero,
          one_mul]
      rw [heq]; exact hβinv_pos.mul hb₂rem
    · rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ β.ne_zero, one_mul]
  · intro b₁ hb₁
    obtain ⟨hb₁t, hb₁pos, hb₁rem⟩ := (Set.Finite.mem_toFinset _).mp hb₁
    have hne0 : ∀ {z : F}, NumberField.IsTotallyPositive z → z ≠ 0 := fun hz h0 ↦ by
      have := NumberField.isTotallyPositive_iff.mp hz (Classical.arbitrary _)
        (NumberField.IsTotallyReal.isReal _)
      simp [h0] at this
    have hremt : posGenerator P₁ x - b₁ ∈ (P₁.t c : FractionalIdeal (𝓞 F)⁰ F) :=
      Submodule.sub_mem _ (posGenerator_mem_t P₁ x) hb₁t
    have heq1 := idealOfPosElem_scale P₁ P₂ c β hβt hb₁t (hne0 hb₁pos)
    have heq2 := idealOfPosElem_scale P₁ P₂ c β hβt hremt (hne0 hb₁rem)
    have hsub : posGenerator P₂ x - (β : F) * b₁ = (β : F) * (posGenerator P₁ x - b₁) := by
      rw [← hβg, mul_sub]
    rw [heq1, hsub, heq2]

theorem qExpImage_independent_of_P (P₁ P₂ : PolarizationData F) (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} {M : Submodule ℂ (AdelicFn F)} (hM : M ≤ ModularForms k (K1 𝔫)) :
    qExpImage P₁ k M = qExpImage P₂ k M := by
  ext c
  simp only [qExpImage, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨f, hh⟩, hf, hq⟩ ↦ ⟨⟨f, hh⟩, hf, hq ▸ (qExp_independent_of_P P₁ P₂ (hM hf)).symm⟩,
    fun ⟨⟨f, hh⟩, hf, hq⟩ ↦ ⟨⟨f, hh⟩, hf, hq ▸ (qExp_independent_of_P P₂ P₁ (hM hf)).symm⟩⟩

theorem formsOverChar_independent_of_P (P₁ P₂ : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    formsOverChar P₁ k 𝔫 A ψ = formsOverChar P₂ k 𝔫 A ψ := by
  have hq : integralQExp P₁ k (K1 𝔫) = integralQExp P₂ k (K1 𝔫) := by
    ext x
    simp only [integralQExp, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      qExpImage_independent_of_P P₁ P₂ k (le_refl _)]
  have hf : formsOver P₁ k (K1 𝔫) A = formsOver P₂ k (K1 𝔫) A := by
    simp [formsOver, hq]
  simp only [formsOverChar, hf]
  congr 1
  refine iInf_congr fun φ ↦ ?_
  rw [qExpImage_independent_of_P P₁ P₂ k (ModularFormsChar_le k 𝔫 _)]

theorem constTermMap_independent_of_P (P₁ P₂ : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P₁ p k 𝔫 f = constTermMap P₂ p k 𝔫 f := by
  classical
  ext g
  simp only [constTermMap]
  split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P₁ hf g,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P₂ hf g]
  · rfl

end PolIndependence

section PolTransport

/-- Transport `AlgHMFData p F P₁` to any other polarization `P₂` on the same totally real field `F`. -/
def algHMFData_of_polData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P₁ P₂ : PolarizationData F} (D : AlgHMFData p F P₁) :
    AlgHMFData p F P₂ where
  AlgHMF := D.AlgHMF
  instAddCommGroup := D.instAddCommGroup
  instModule := D.instModule
  mapAlg := D.mapAlg
  mapAlg_id := D.mapAlg_id
  mapAlg_comp := D.mapAlg_comp
  diamondAlg := D.diamondAlg
  mapAlg_diamondAlg := D.mapAlg_diamondAlg
  mulAlg := D.mulAlg
  diamondAlg_mulAlg := D.diamondAlg_mulAlg
  pullbackLevel := D.pullbackLevel
  mapAlg_pullbackLevel := D.mapAlg_pullbackLevel
  diamondAlg_pullbackLevel := D.diamondAlg_pullbackLevel
  qexpAlg := D.qexpAlg
  qexpAlg_mapAlg := D.qexpAlg_mapAlg
  qexpAlg_mulAlg := fun x y ↦ by
    rw [← qExpansion_mul_independent_of_P P₁ P₂]
    exact D.qexpAlg_mulAlg x y
  qexpAlg_pullbackLevel := D.qexpAlg_pullbackLevel
  qexpAlg_injective := D.qexpAlg_injective
  qexpAlg_descent := D.qexpAlg_descent
  constAlg := D.constAlg
  constAlg_mapAlg := D.constAlg_mapAlg
  constAlg_mem_C_pkSpace := D.constAlg_mem_C_pkSpace
  constAlg_diamondAlg := D.constAlg_diamondAlg
  constAlg_mulAlg := D.constAlg_mulAlg
  constAlg_pullbackLevel := D.constAlg_pullbackLevel
  constAlg_levelOne_map := D.constAlg_levelOne_map
  flatBridge_to_formsOverChar := fun k hk 𝔫 O _ _ _ _ _ ζ hζ A _ _ _ _ _ _ hadm ψ x hdia ↦ by
    have hb := D.flatBridge_to_formsOverChar k hk 𝔫 O ζ hζ A hadm ψ x hdia
    refine ⟨?_, fun hc φ f hf hq 𝒜 h𝒜 ↦ ?_⟩
    · rw [← formsOverChar_independent_of_P P₁ P₂]; exact hb.1
    · have hfM : f ∈ ModularForms k (K1 𝔫) := ModularFormsChar_le k 𝔫 _ hf
      let 𝒜' := cuspRepOfGL P₁ 𝔫 (cuspRepToGL P₂ 𝒜)
      have h𝒜' : 𝒜'.toCusp P₁ 𝔫 ∈ CuspPUnram p 𝔫 := by
        rw [cuspRepOfGL_toCusp]
        exact h𝒜
      have h0 : normConstTerm P₁ k 𝔫 f 𝒜' = 0 :=
        hb.2 hc φ f hf (by rwa [qExp_independent_of_P P₁ P₂ hfM]) 𝒜' h𝒜'
      obtain ⟨_, hu, hgeq⟩ := componentDecomp_spec P₁ 𝔫 (cuspRepToGL P₂ 𝒜)
      have hce : cuspRepToGL P₂ 𝒜 =
          cuspRepToGL P₁ 𝒜' * (componentDecomp P₁ 𝔫 (cuspRepToGL P₂ 𝒜)).2.2 := by
        simpa [𝒜', cuspRepToGL, cuspRepOfGL] using hgeq
      rw [normConstTerm_eq_diffNorm_mul_adelicNormConstTerm, hce,
        adelicNormConstTerm_mul_K1 hfM hu (cuspRepToGL P₁ 𝒜'),
        ← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm]
      exact h0
  flatBridge_of_complex := fun k hk 𝔫 O _ _ _ _ _ ζ hζ ιK hι hadm ψ f hf q hq ↦ by
    have hfM : f ∈ ModularForms k (K1 𝔫) := ModularFormsChar_le k 𝔫 _ hf
    have hq1 : qExp P₁ k f = QExpansion.map ιK q := (qExp_independent_of_P P₁ P₂ hfM).trans hq
    obtain ⟨x, hx1, hx2, hx3⟩ := D.flatBridge_of_complex k hk 𝔫 O ζ hζ ιK hι hadm ψ f hf q hq1
    exact ⟨x, hx1, hx2, fun g ↦ by rw [← constTermMap_independent_of_P P₁ P₂ p hfM]; exact hx3 g⟩
  hasseInv := D.hasseInv
  qexpAlg_hasseInv := D.qexpAlg_hasseInv
  constAlg_hasseInv := D.constAlg_hasseInv

/-- Transport `AuxFullLevelGeom` across polarization data `P₁ ⇝ P₂`. -/
def auxFullLevelGeom_of_polData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P₁ P₂ : PolarizationData F} {D : AlgHMFData p F P₁}
    (G : AuxFullLevelGeom D) : AuxFullLevelGeom (algHMFData_of_polData (P₂ := P₂) D) where
  O_N := G.O_N
  instCommRingON := G.instCommRingON
  instIsDomainON := G.instIsDomainON
  instIsDVRON := G.instIsDVRON
  instAlgON := G.instAlgON
  instFinON := G.instFinON
  M_N := G.M_N
  instAddMN := G.instAddMN
  instModMN := G.instModMN
  instFinMN := G.instFinMN
  Y_N := G.Y_N
  j_N := G.j_N
  instClosedN := G.instClosedN
  ℒ_N := G.ℒ_N
  d_N := G.d_N
  hd_N := G.hd_N
  hℒ_N := G.hℒ_N
  m_N := G.m_N
  hm_N := G.hm_N
  ℒ' := G.ℒ'
  eTwist := G.eTwist
  𝒬' := G.𝒬'
  instQcoh𝒬' := G.instQcoh𝒬'
  instFT𝒬' := G.instFT𝒬'
  π_p := G.π_p
  hSE := G.hSE
  mulFull := G.mulFull
  hasseFullPow := G.hasseFullPow
  qexpFull := G.qexpFull
  constFull := G.constFull
  qexpFull_mulFull := fun x y ↦ by
    rw [← qExpansion_mul_independent_of_P P₁ P₂]; exact G.qexpFull_mulFull x y
  constFull_mulFull := G.constFull_mulFull
  lift_hasseFullPow_mod_p := G.lift_hasseFullPow_mod_p
  Δ := G.Δ
  instGroupΔ := G.instGroupΔ
  instFiniteΔ := G.instFiniteΔ
  act := G.act
  act_preserves_one_mod := G.act_preserves_one_mod
  descend_invariants := G.descend_invariants

/-- Transport `Sil24Prop82Geom` across polarization data `P₁ ⇝ P₂`. -/
def sil24Prop82Geom_of_polData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P₁ P₂ : PolarizationData F} {D : AlgHMFData p F P₁}
    {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O}
    {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Algebra ℤ_[p] R] [Algebra O R] [IsScalarTower ℤ_[p] O R]
    (G : Sil24Prop82Geom D 𝔫 ε O ζ hζ R) :
    Sil24Prop82Geom (algHMFData_of_polData (P₂ := P₂) D) 𝔫 ε O ζ hζ R where
  M := G.M
  instAddCommMonoidM := G.instAddCommMonoidM
  instModuleM := G.instModuleM
  instFiniteM := G.instFiniteM
  Y := G.Y
  j := G.j
  instClosed := G.instClosed
  eR := G.eR
  ℒ := G.ℒ
  d := G.d
  hd := G.hd
  hℒ := G.hℒ
  m := G.m
  hm := G.hm
  A := G.A
  B := G.B
  instAddA := G.instAddA
  instModA := G.instModA
  instAddB := G.instAddB
  instModB := G.instModB
  ρA := G.ρA
  ρB := G.ρB
  res := G.res
  hres := G.hres
  ℰ := G.ℰ
  𝒬 := G.𝒬
  instQcohℰ := G.instQcohℰ
  instFTℰ := G.instFTℰ
  instQcoh𝒬 := G.instQcoh𝒬
  instFT𝒬 := G.instFT𝒬
  ρℰ := G.ρℰ
  ρ𝒬 := G.ρ𝒬
  φ := G.φ
  hφ := G.hφ
  hsplit := G.hsplit
  eA := G.eA
  eB := G.eB
  heA := G.heA
  heB := G.heB
  hcomm := G.hcomm
  ιA := G.ιA
  ιA_smul := G.ιA_smul
  ιA_diamond := G.ιA_diamond
  eB_cusp := G.eB_cusp
  eB_smul := G.eB_smul
  eB_diamond := G.eB_diamond
  hcompat := G.hcompat

end PolTransport

end Lib.HilbertModularForms.Geometry.Engine
