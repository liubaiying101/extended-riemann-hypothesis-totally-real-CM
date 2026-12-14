module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelArrowA
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.StandardCuspLocusMem
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinCuspLift
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LocalQuotientFinite
import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext

/-!
# Finite Cusp Fiber and Arrow B (`MD.C0_r → C0_join`) Integrality (`M2b`)

Proves **Arrow B** (`isIntegral_adicCompletion_r_to_join`):
`AdicCompletion 𝔪_{c_r} 𝒪_{MD.C0_r, c_r} →+* AdicCompletion 𝔪_{c_join} 𝒪_{C0_join, c_join}`
is integral, combining `mem_rmAugCuspLocus_of_join_closed`, `cuspPoint_mem_rmAugCuspLocus`,
`finite_fiber_rmAugCuspCharLocus`, `joinNullChart_span`, and `moduleFinite_of_finiteType_field_finite_maximal`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Scheme
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section ArrowB

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
  {par : ThetaHigherLevelParams P he hn hr hr3 i p}
  {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
  {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}

/-- **Arrow B (`M2b`):** completed stalk map `𝒪̂_{MD.C0_r, c_r} →+* 𝒪̂_{C0_join, c_join}` is integral. -/
theorem isIntegral_adicCompletion_r_to_join
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    let φ_r := ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j)).hom
    let c := rC0CuspIdeal MD
    let p_j := joinC0CuspIdeal C0_j
    let _ : c.IsPrime := (isMaximal_rC0CuspIdeal MD).isPrime
    let _ : p_j.IsPrime := isPrime_joinC0CuspIdeal C0_j
    let f_loc := Localization.localRingHom c p_j φ_r (joinC0CuspIdeal_comap_r C0_j).symm
    have hle : (maximalIdeal (Localization.AtPrime c)).map f_loc ≤ maximalIdeal (Localization.AtPrime p_j) :=
      Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_loc x hu)
    (adicCompletionLiftQuotHom (maximalIdeal (Localization.AtPrime c))
      (maximalIdeal (Localization.AtPrime p_j)) f_loc hle).IsIntegral := by
  intro φ_r c p_j _ _ f_loc hle
  let _ := MD.instFin_big; let _ := MD.instNeZero_Mbig
  let _ : IsNoetherianRing (JoinOBig MD) := isNoetherianRing_cycAway _ _
  let _ : IsDedekindDomain (JoinOBig MD) := isDedekindDomain_cycAway _ _
  have _ : MD.B.S_big.𝔭.IsMaximal := MD.B.S_big.h𝔭_prime.isMaximal MD.B.S_big.h𝔭_ne_bot
  have _ : IsNoetherianRing Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) :=
    isNoetherianRing_rmAugC0 MD.C0_r
  have _ : IsNoetherianRing Γ(C0_j.scheme.left, joinNullV0 C0_j) := isNoetherianRing_joinNull C0_j
  have _ : c.IsMaximal := isMaximal_rC0CuspIdeal MD
  let A_r := Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0))
  let B_j := Γ(C0_j.scheme.left, joinNullV0 C0_j)
  let B_big := Γ(MD.C0_big.scheme.left, (rmAugC0Bundle MD.C0_big).opens (Sum.inl 0))
  let φ_big : B_big →+* B_j := ((joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j)).hom
  let _ : Algebra A_r B_j := φ_r.toAlgebra
  let k := A_r ⧸ c; let Q := B_j ⧸ c.map φ_r
  let _ : Field k := Ideal.Quotient.field c
  let _ : Algebra k Q := (Ideal.quotientMap (c.map φ_r) φ_r Ideal.le_comap_map).toAlgebra
  have _ : IsScalarTower A_r k Q := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Finite (JoinOBig MD ⧸ MD.B.S_big.𝔭) := finite_cycAway_quot MD.B.S_big.𝔭
  have _ : Finite k := finite_quotient_of_surj_section (rC0ConstEval MD)
    (openBaseRingHom MD.C0_r.scheme.hom _) (fun o ↦ by
      change FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r
        (openBaseRingHom MD.C0_r.scheme.hom _ o)).1) = o
      rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]; exact ite_eq_left rfl) MD.B.S_big.𝔭
  have _ : Algebra.FiniteType k Q := by
    let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
    let _ : Finite (∀ b : Bool, joinNullIdx MD b) := inferInstance
    let gen : (∀ b : Bool, joinNullIdx MD b) → Q := fun idx ↦ Ideal.Quotient.mk _ (joinNullChartPresentation C0_j (MvPolynomial.X idx))
    refine Algebra.FiniteType.of_surjective (MvPolynomial.aeval (R := k) gen) fun y ↦ ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P_mv, rfl⟩ := joinNullChartPresentation_surj C0_j b
    induction P_mv using MvPolynomial.induction_on with
    | C o =>
      refine ⟨MvPolynomial.C (Ideal.Quotient.mk c (rmAugC0ChartPres MD.C0_r (MvPolynomial.C o))), ?_⟩
      rw [MvPolynomial.aeval_C]
      change Ideal.Quotient.mk (c.map φ_r) (φ_r (rmAugC0ChartPres MD.C0_r (MvPolynomial.C o))) = _
      rw [joinNullChart_C_eq_r C0_j o]
    | add p₁ p₂ h1 h2 =>
      obtain ⟨q₁, hq₁⟩ := h1; obtain ⟨q₂, hq₂⟩ := h2
      exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, map_add, map_add]⟩
    | mul_X p₁ idx h1 =>
      obtain ⟨q₁, hq₁⟩ := h1
      exact ⟨q₁ * MvPolynomial.X idx, by rw [map_mul, hq₁, MvPolynomial.aeval_X, map_mul, map_mul]⟩
  have hfin_max : {𝔪 : Ideal Q | 𝔪.IsMaximal}.Finite := by
    let hV₀_join : IsAffineOpen (joinNullV0 C0_j) := isAffineOpen_joinNullV0 C0_j
    let hV₀_r : IsAffineOpen ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) :=
      Classical.choose ((isProjEmbedding_rmAugC0Bundle MD.C0_r).exists_affine_chart (Sum.inl 0))
    let hV₀_big : IsAffineOpen ((rmAugC0Bundle MD.C0_big).opens (Sum.inl 0)) :=
      Classical.choose ((isProjEmbedding_rmAugC0Bundle MD.C0_big).exists_affine_chart (Sum.inl 0))
    let q_big : B_big →+* Q := (Ideal.Quotient.mk (c.map φ_r)).comp φ_big
    let s_big : Spec (.of (JoinOBig MD)) := ⟨MD.B.S_big.𝔭, MD.B.S_big.h𝔭_prime⟩
    have hS_fin : (rmAugCuspLocus MD.C0_big ∩ MD.C0_big.scheme.hom ⁻¹' {s_big}).Finite := by
      have hf := finite_fiber_rmAugCuspCharLocus (JoinOBig MD) (RMLevelIndex P e (par.r_big * par.r_big * n)) s_big
      refine (hf.preimage (isClosedImmersion_rmAugNullClosure_proj MD.C0_big).isClosedEmbedding.injective.injOn).subset ?_
      rintro x ⟨hx_c, hx_s⟩; refine ⟨hx_c, ?_⟩
      change ((MD.C0_big.proj ()).left ≫ prod.snd) x = s_big
      rw [show (MD.C0_big.proj ()).left ≫ prod.snd = MD.C0_big.scheme.hom from (MD.C0_big.proj ()).w]; exact hx_s
    have hspan_q : Submodule.span k (Set.range q_big) = ⊤ := by
      rw [eq_top_iff]; intro y _; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hb : b ∈ Submodule.span A_r (Set.range φ_big) := joinNullChart_span C0_j ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun z _ ↦ Ideal.Quotient.mk (c.map φ_r) z ∈ Submodule.span k (Set.range q_big))
        (fun z hz ↦ by obtain ⟨x, rfl⟩ := hz; exact Submodule.subset_span ⟨x, rfl⟩)
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun a z _ hz ↦ by
          change Ideal.Quotient.mk (c.map φ_r) (φ_r a * z) ∈ _
          have hsm : Ideal.Quotient.mk (c.map φ_r) (φ_r a * z) =
              Ideal.Quotient.mk c a • Ideal.Quotient.mk (c.map φ_r) z := by
            rw [Algebra.smul_def]; change _ = Ideal.Quotient.mk (c.map φ_r) (φ_r a) * _; rw [← map_mul]
          rw [hsm]; exact Submodule.smul_mem _ _ hz) hb
    let toBig (𝔪 : Ideal Q) (h𝔪 : 𝔪.IsMaximal) : MD.C0_big.scheme.left :=
      hV₀_big.fromSpec ⟨𝔪.comap q_big, Ideal.comap_isPrime q_big 𝔪⟩
    have htoBig_mem (𝔪 : Ideal Q) (h𝔪 : 𝔪.IsMaximal) :
        toBig 𝔪 h𝔪 ∈ rmAugCuspLocus MD.C0_big ∩ MD.C0_big.scheme.hom ⁻¹' {s_big} := by
      let P_j : Ideal B_j := 𝔪.comap (Ideal.Quotient.mk (c.map φ_r))
      have hPj_max : P_j.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      let _ : Field (Q ⧸ 𝔪) := Ideal.Quotient.field 𝔪
      have _ : Algebra.FiniteType k (Q ⧸ 𝔪) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k 𝔪) Ideal.Quotient.mk_surjective
      have _ : Module.Finite k (Q ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k (Q ⧸ 𝔪)
      have _ : Finite (Q ⧸ 𝔪) := Module.finite_of_finite k
      have _ : Finite (B_j ⧸ P_j) := by
        let f_q : B_j →+* Q ⧸ 𝔪 := (Ideal.Quotient.mk 𝔪).comp (Ideal.Quotient.mk (c.map φ_r))
        have hker : RingHom.ker f_q = P_j := by
          ext x
          simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_comap, f_q, P_j]
        exact Finite.of_equiv (Q ⧸ 𝔪) ((Ideal.quotEquivOfEq hker.symm).trans
          (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).symm.toEquiv
      let z : C0_j.scheme.left := hV₀_join.fromSpec ⟨P_j, hPj_max.isPrime⟩
      have hz_cl : IsClosed ({z} : Set C0_j.scheme.left) := isClosed_singleton_of_finite_quotient hV₀_join P_j
      have hzr : (joinNullProjR C0_j).left z = hV₀_r.fromSpec ⟨c, (isMaximal_rC0CuspIdeal MD).isPrime⟩ := by
        have h1 : (joinNullProjR C0_j).left z = hV₀_r.fromSpec ⟨P_j.comap φ_r, Ideal.comap_isPrime φ_r P_j⟩ := by
          have hsq := IsAffineOpen.SpecMap_appLE_fromSpec (joinNullProjR C0_j).left hV₀_r hV₀_join (joinNullV0_le_r C0_j)
          exact congrArg (fun g : Spec (.of B_j) ⟶ MD.C0_r.scheme.left ↦ g ⟨P_j, hPj_max.isPrime⟩) hsq.symm
        rw [h1]; congr 1; apply PrimeSpectrum.ext
        have hle_c : c ≤ P_j.comap φ_r := fun a ha ↦ by
          change Ideal.Quotient.mk (c.map φ_r) (φ_r a) ∈ 𝔪
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ_r ha)]; exact Ideal.zero_mem 𝔪
        exact ((isMaximal_rC0CuspIdeal MD).eq_of_le (Ideal.comap_isPrime φ_r P_j).ne_top hle_c).symm
      have hzbig : (joinNullProjBig C0_j).left z = toBig 𝔪 h𝔪 := by
        have hsq := IsAffineOpen.SpecMap_appLE_fromSpec (joinNullProjBig C0_j).left hV₀_big hV₀_join (joinNullV0_le_big C0_j)
        exact congrArg (fun g : Spec (.of B_j) ⟶ MD.C0_big.scheme.left ↦ g ⟨P_j, hPj_max.isPrime⟩) hsq.symm
      have hr_cusp : (joinNullProjR C0_j).left z ∈ rmAugCuspLocus MD.C0_r := by
        rw [hzr]; exact cuspPoint_mem_rmAugCuspLocus hr3 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r MD.B.S_big.𝔭
      refine ⟨hzbig ▸ mem_rmAugCuspLocus_of_join_closed C0_j hz_cl hr_cusp, ?_⟩
      have hcomm : MD.C0_big.scheme.hom (toBig 𝔪 h𝔪) = MD.C0_r.scheme.hom ((joinNullProjR C0_j).left z) := by
        rw [← hzbig]; change ((joinNullProjBig C0_j).left ≫ MD.C0_big.scheme.hom) z =
          ((joinNullProjR C0_j).left ≫ MD.C0_r.scheme.hom) z
        rw [Over.w (joinNullProjBig C0_j), Over.w (joinNullProjR C0_j)]
      rw [Set.mem_preimage, Set.mem_singleton_iff, hcomm, hzr]
      have hsp := specMap_openBaseRingHom MD.C0_r.scheme.hom hV₀_r
      have h2 := congrArg (fun g : Spec (.of A_r) ⟶ Spec (.of (JoinOBig MD)) ↦ g ⟨c, (isMaximal_rC0CuspIdeal MD).isPrime⟩) hsp
      change (hV₀_r.fromSpec ≫ MD.C0_r.scheme.hom) _ = s_big; rw [← h2]; apply PrimeSpectrum.ext
      ext o; change openBaseRingHom MD.C0_r.scheme.hom _ o ∈ c ↔ o ∈ MD.B.S_big.𝔭
      change FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r
        (openBaseRingHom MD.C0_r.scheme.hom _ o)).1) ∈ MD.B.S_big.𝔭 ↔ _
      rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]
      rw [show FormalQSeries.constCoeffHom (formalRingQ0ConstRingHom (rmAugQLattice P he hn hr)
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) (JoinOBig MD) o).1 = o from ite_eq_left rfl]
    have hfib_fin (x : MD.C0_big.scheme.left) : {𝔪 : Ideal Q | ∃ h : 𝔪.IsMaximal, toBig 𝔪 h = x}.Finite := by
      by_cases hne : {𝔪 : Ideal Q | ∃ h : 𝔪.IsMaximal, toBig 𝔪 h = x}.Nonempty
      · obtain ⟨𝔪₀, h𝔪₀, hx₀⟩ := hne
        let P_big : Ideal B_big := 𝔪₀.comap q_big
        have hP_eq : ∀ 𝔪 (h : 𝔪.IsMaximal), toBig 𝔪 h = x → 𝔪.comap q_big = P_big := fun 𝔪 h hx ↦ by
          have hinj := hV₀_big.fromSpec.isOpenEmbedding.injective (hx.trans hx₀.symm)
          exact congrArg PrimeSpectrum.asIdeal hinj
        let _ : Field (Q ⧸ 𝔪₀) := Ideal.Quotient.field 𝔪₀
        have _ : Algebra.FiniteType k (Q ⧸ 𝔪₀) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k 𝔪₀) Ideal.Quotient.mk_surjective
        have _ : Module.Finite k (Q ⧸ 𝔪₀) := finite_of_finite_type_of_isJacobsonRing k (Q ⧸ 𝔪₀)
        have _ : Finite (Q ⧸ 𝔪₀) := Module.finite_of_finite k
        have _ : Finite (B_big ⧸ P_big) := by
          let f_b : B_big →+* Q ⧸ 𝔪₀ := (Ideal.Quotient.mk 𝔪₀).comp q_big
          have hker : RingHom.ker f_b = P_big := by
            ext b
            simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_comap, f_b, P_big]
          exact Finite.of_injective (Ideal.Quotient.lift P_big f_b (le_of_eq hker.symm)) <|
            (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ hq)
        let Qbar := Q ⧸ P_big.map q_big
        let _ : Algebra k Qbar := ((Ideal.Quotient.mk (P_big.map q_big)).comp (algebraMap k Q)).toAlgebra
        have hfin_Qbar : Finite Qbar := by
          let mkBar : Q →+* Qbar := Ideal.Quotient.mk (P_big.map q_big)
          let img : B_big ⧸ P_big → Qbar := Ideal.Quotient.lift P_big (mkBar.comp q_big)
            fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q_big hb)
          have hsp_bar : Submodule.span k (Set.range img) = ⊤ := by
            rw [eq_top_iff]; intro y _; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
            have hq : q ∈ Submodule.span k (Set.range q_big) := hspan_q ▸ Submodule.mem_top
            refine Submodule.span_induction (p := fun z _ ↦ mkBar z ∈ Submodule.span k (Set.range img))
              (fun z hz ↦ by obtain ⟨b, rfl⟩ := hz; exact Submodule.subset_span ⟨Ideal.Quotient.mk P_big b, rfl⟩)
              (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
              (fun a z _ hz ↦ by
                change mkBar (algebraMap k Q a * z) ∈ _; rw [map_mul]; exact Submodule.smul_mem _ a hz) hq
          have _ : Module.Finite k Qbar := Module.finite_def.mpr ⟨(Set.finite_range img).toFinset, by simpa using hsp_bar⟩
          exact Module.finite_of_finite k
        have _ : Finite (Ideal Qbar) := Finite.of_injective (fun I : Ideal Qbar ↦ (I : Set Qbar)) SetLike.coe_injective
        refine Set.Finite.of_finite_image (f := fun 𝔪 : Ideal Q ↦ 𝔪.map (Ideal.Quotient.mk (P_big.map q_big)))
          (Set.toFinite _) fun 𝔪₁ h₁ 𝔪₂ h₂ heq ↦ ?_
        have hle₁ : P_big.map q_big ≤ 𝔪₁ := Ideal.map_le_iff_le_comap.mpr (le_of_eq (hP_eq 𝔪₁ h₁.1 h₁.2).symm)
        have hle₂ : P_big.map q_big ≤ 𝔪₂ := Ideal.map_le_iff_le_comap.mpr (le_of_eq (hP_eq 𝔪₂ h₂.1 h₂.2).symm)
        have hcom := congrArg (Ideal.comap (Ideal.Quotient.mk (P_big.map q_big))) heq
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle₁, sup_eq_left.mpr hle₂] at hcom
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
    refine (hS_fin.biUnion fun x _ ↦ hfib_fin x).subset fun 𝔪 h𝔪 ↦ ?_
    exact Set.mem_iUnion₂.mpr ⟨toBig 𝔪 h𝔪, htoBig_mem 𝔪 h𝔪, h𝔪, rfl⟩
  have _ : Module.Finite k Q := moduleFinite_of_finiteType_field_finite_maximal hfin_max
  have _ : Module.Finite A_r k := Module.Finite.of_surjective (Ideal.Quotient.mkₐ A_r c).toLinearMap Ideal.Quotient.mk_surjective
  have hfinQ : Module.Finite A_r Q := Module.Finite.trans k Q
  exact isIntegral_adicCompletion_of_finite_quotient f_loc hle
    (moduleFinite_quotient_localization_of_quotient_finite φ_r c p_j (joinC0CuspIdeal_comap_r C0_j) hfinQ)

end ArrowB
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
