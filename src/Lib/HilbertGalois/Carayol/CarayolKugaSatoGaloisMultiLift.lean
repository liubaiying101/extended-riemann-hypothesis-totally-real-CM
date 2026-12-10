module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiBase
public import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps

/-!
# Algebraic Lifts from `CarayolMultiDeepClosure` to Shifted `CarayolDeepGraphClosure`

Defines `carayolMultiDeepClosure_liftToDeep`: for any deep leg `γ_shift = γ₀_d s_d` of `W'`
with matching level `M₀_d s_d = M_s` and compatible leg indices `j_of`, lifts `pt ↦ pt.act γ_shift`
to an algebraic `Spec 𝓡`-morphism `f : W'.scheme ⟶ C.scheme`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule UpperHalfPlane IsLocalRing
open Limits MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MultiDeepLift

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
local notation "𝒦" => carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  (pkg.r ^ pkg.i_cut) s a

private def castDeepProj (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (h : M₁ = M₂)
    {S : Over (Spec (CommRingCat.of 𝓡))} (p : S ⟶ L.deepFibrePower ν hM₁) :
    S ⟶ L.deepFibrePower ν hM₂ :=
  h ▸ p

private lemma conj_inv_mul_cancel_lift (a n t : carayolSimilAdelic D d) :
    (1 : carayolSimilAdelic D d) * (a * (n * t)) * (t⁻¹ * n⁻¹ * t) = a * t := by
  rw [one_mul, ← mul_assoc a n t, mul_assoc (a * n) t, mul_assoc t⁻¹ n⁻¹ t,
    mul_inv_cancel_left, mul_assoc a n (n⁻¹ * t), mul_inv_cancel_left]

private lemma deepDatumPt_act_conj_left (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν)
    (n : 𝒦) (γ₀ : carayolSimilAdelic D d)
    (hmem : γ₀⁻¹ * n⁻¹.1 * γ₀ ∈ 𝒦)
    (hn_s : (⟨γ₀⁻¹ * n⁻¹.1 * γ₀, hmem⟩ : 𝒦) ∈
      carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM) :
    L.deepDatumPt hR_alg ν hM (pt.act (n.1 * γ₀)) =
      L.deepDatumPt hR_alg ν hM (pt.act γ₀) := by
  refine (L.deepDatumPt_eq_iff hR_alg ν hM (pt.act (n.1 * γ₀)) (pt.act γ₀)).2
    ⟨1, ⟨⟨_, hmem⟩, hn_s⟩, carayolSimilActUHP_one τ₀ hindef.1 d pt.z, ?_, fun _ ↦ by
      simp only [CarayolSimilModuliPoint.act, carayolCanonRightMul_one, sub_self, Submodule.zero_mem]⟩
  dsimp only [CarayolSimilModuliPoint.act]
  rw [map_one, Subgroup.coe_inv]
  exact conj_inv_mul_cancel_lift pt.g n.1 γ₀

private lemma comp_castDeepProj (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_d M_s : ℕ} (hM_d : 0 < M_d) (hM_s : 0 < M_s) (hM_eq : M_d = M_s)
    {W_sch : Over (Spec (CommRingCat.of 𝓡))}
    (pt_map : New.specOver 𝓡 ℂ ⟶ W_sch) (proj : W_sch ⟶ L.deepFibrePower ν hM_d)
    (pt : CarayolSimilModuliPoint F D d ν) (n : 𝒦) (γ_shift : carayolSimilAdelic D d)
    (h0 : pt_map ≫ proj = L.deepDatumPt hR_alg ν hM_d (pt.act (n.1 * γ_shift)))
    (hmem : γ_shift⁻¹ * n⁻¹.1 * γ_shift ∈ 𝒦)
    (hn_s : (⟨γ_shift⁻¹ * n⁻¹.1 * γ_shift, hmem⟩ : 𝒦) ∈
      carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
        (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s) :
    pt_map ≫ castDeepProj L ν hM_d hM_s hM_eq proj =
      L.deepDatumPt hR_alg ν hM_s (pt.act γ_shift) := by
  subst hM_eq
  change pt_map ≫ proj = L.deepDatumPt hR_alg ν hM_d (pt.act γ_shift)
  rw [h0]
  exact deepDatumPt_act_conj_left L hR_alg ν hM_d pt n γ_shift hmem hn_s

private lemma datumPt_act_conj_left (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) (pt : CarayolSimilModuliPoint F D d ν)
    (n : 𝒦) (γ₀ : carayolSimilAdelic D d) (hk₀ : γ₀⁻¹ * n⁻¹.1 * γ₀ ∈ 𝒦) :
    L.datumPt hR_alg ν (pt.act (n.1 * γ₀)) = L.datumPt hR_alg ν (pt.act γ₀) := by
  refine (L.datumPt_eq_iff hR_alg (pt.act (n.1 * γ₀)) (pt.act γ₀)).2
    ⟨1, ⟨_, hk₀⟩, carayolSimilActUHP_one τ₀ hindef.1 d pt.z, ?_, fun _ ↦ by
      simp only [CarayolSimilModuliPoint.act, carayolCanonRightMul_one, sub_self, Submodule.zero_mem]⟩
  dsimp only [CarayolSimilModuliPoint.act]
  rw [map_one, Subgroup.coe_inv]
  exact conj_inv_mul_cancel_lift pt.g n.1 γ₀

attribute [local instance] finite_quot_carayolDeepSubgroup

/-- Lift a `CarayolMultiDeepClosure` `W'` to a shifted `CarayolDeepGraphClosure` `C` (`pt ↦ pt.act γ_shift`). -/
theorem carayolMultiDeepClosure_liftToDeep (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big M_s : ℕ} (hM_big : 0 < M_big) (hM_s : 0 < M_s)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {I_deep I_leg I_s : Type} [Finite I_deep] [Finite I_leg] [Finite I_s]
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ s_d, 0 < M₀_d s_d)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d} {γ_s : I_s → carayolSimilAdelic D d}
    (W' : CarayolMultiDeepClosure L hR_alg ν hM_big
      (fun p : (𝒦 ⧸ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) γ₀_d)
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big) γ₀_leg))
    (C : CarayolDeepGraphClosure L hR_alg ν hM_s
      (carayolSimilTowerPairs 𝒦 (carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s) γ_s))
    (γ_shift : carayolSimilAdelic D d) (s_d : I_deep) (hM_eq : M₀_d s_d = M_s) (hγ_d_eq : γ₀_d s_d = γ_shift)
    (j_of : (𝒦 ⧸ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s) × I_s → I_leg)
    (hγ_l_eq : ∀ qi, γ₀_leg (j_of qi) = γ_shift * (qi.1.out.1 * γ_s qi.2))
    (hNd_s : ∀ n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big,
      ∃ hmem : γ_shift⁻¹ * n.1 * γ_shift ∈ 𝒦,
        (⟨γ_shift⁻¹ * n.1 * γ_shift, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s)
    (hNl_s : ∀ qi, ∀ n ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big,
      (γ₀_leg (j_of qi))⁻¹ * n.1 * γ₀_leg (j_of qi) ∈ 𝒦) :
    ∃ f : W'.scheme ⟶ C.scheme, ∀ pt, W'.point pt ≫ f = C.point (pt.act γ_shift) := by
  classical
  let N_big := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  let N_s := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_s
  have _ : N_big.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  let q₁ : 𝒦 ⧸ N_big := ⟦1⟧
  have hq₁ : q₁.out ∈ N_big := N_big.inv_mem_iff.mp <| by
    have hq := QuotientGroup.eq.mp (Quotient.out_eq q₁ : (⟦q₁.out⟧ : 𝒦 ⧸ N_big) = ⟦(1 : 𝒦)⟧)
    rwa [mul_one] at hq
  let g_leg : ∀ o : Option ((𝒦 ⧸ N_s) × I_s), W'.scheme ⟶ carayolDeepTarget L ν hM_s ((𝒦 ⧸ N_s) × I_s) o :=
    Option.rec
      (castDeepProj L ν (hM₀_d s_d) hM_s hM_eq (W'.proj (some (.inl (q₁, s_d)))))
      (fun qi ↦ W'.proj (some (.inr (q₁, j_of qi))))
  let g : W'.scheme ⟶ Limits.piObj (carayolDeepTarget L ν hM_s ((𝒦 ⧸ N_s) × I_s)) := Limits.Pi.lift g_leg
  have hpt_eq (pt : CarayolSimilModuliPoint F D d ν) : W'.point pt ≫ g = C.point (pt.act γ_shift) ≫ C.incl := by
    refine Limits.Pi.hom_ext _ _ fun o ↦ ?_
    rw [Category.assoc, Limits.Pi.lift_comp_π, Category.assoc, show C.incl ≫ Limits.Pi.π _ o = C.proj o from rfl, C.point_comp_proj]
    cases o with
    | none =>
      have h0 : (W'.point pt ≫ (W'.proj (some (.inl (q₁, s_d))) : W'.scheme ⟶ L.deepFibrePower ν (hM₀_d s_d))) =
          L.deepDatumPt hR_alg ν (hM₀_d s_d) (pt.act (q₁.out.1 * γ_shift)) := by
        have h := W'.point_comp_proj pt (some (.inl (q₁, s_d)))
        dsimp only [carayolMultiPt, carayolSimilTowerPairs] at h
        rwa [hγ_d_eq] at h
      obtain ⟨hmem, hn_s⟩ := hNd_s q₁.out⁻¹ (N_big.inv_mem hq₁)
      exact comp_castDeepProj L hR_alg ν (hM₀_d s_d) hM_s hM_eq (W'.point pt)
        (W'.proj (some (.inl (q₁, s_d))) : W'.scheme ⟶ L.deepFibrePower ν (hM₀_d s_d))
        pt q₁.out γ_shift h0 hmem hn_s
    | some qi =>
      dsimp only [g_leg, carayolDeepPt, carayolSimilTowerPairs]
      have hcomp : (W'.point pt ≫ W'.proj (some (.inr (q₁, j_of qi))) :
          New.specOver 𝓡 ℂ ⟶ carayolDeepTarget L ν hM_s ((𝒦 ⧸ N_s) × I_s) (some qi)) =
          L.datumPt hR_alg ν (pt.act (q₁.out.1 * γ₀_leg (j_of qi))) :=
        W'.point_comp_proj pt (some (.inr (q₁, j_of qi)))
      refine hcomp.trans ?_
      rw [CarayolSimilModuliPoint.act_mul, ← hγ_l_eq qi]
      exact datumPt_act_conj_left L hR_alg ν pt q₁.out _ (hNl_s qi q₁.out⁻¹ (N_big.inv_mem hq₁))
  have _ : AlgebraicGeometry.IsReduced W'.scheme.left := W'.isSeparatingFamily.1
  have hcomp_app {X Y Z : Scheme} (u : X ⟶ Y) (v : Y ⟶ Z) (x : X) : (u ≫ v) x = v (u x) :=
    Scheme.Hom.comp_apply u v x
  have hsub : Set.range (fun pt ↦ (W'.point pt).left (closedPoint ℂ)) ⊆ g.left ⁻¹' Set.range C.incl.left :=
    Set.range_subset_iff.2 fun pt ↦ ⟨(C.point (pt.act γ_shift)).left (closedPoint ℂ), by
      have h₁ : (W'.point pt).left ≫ g.left = (W'.point pt ≫ g).left := rfl
      have h₂ : (C.point (pt.act γ_shift)).left ≫ C.incl.left = (C.point (pt.act γ_shift) ≫ C.incl).left := rfl
      have h := congrArg (fun (m : Spec (CommRingCat.of ℂ) ⟶ _) ↦ m (closedPoint ℂ))
        (h₁.trans ((congrArg CommaMorphism.left (hpt_eq pt)).trans h₂.symm))
      exact (hcomp_app _ _ _).symm.trans (h.symm.trans (hcomp_app _ _ _))⟩
  have h_dense : Dense (g.left ⁻¹' Set.range C.incl.left) := W'.isSeparatingFamily.2.mono hsub
  obtain ⟨f_left, hf_left⟩ := New.exists_lift_of_dense_preimage C.incl.left g.left h_dense
  let f : W'.scheme ⟶ C.scheme := Over.homMk f_left (by rw [← C.incl.w, ← Category.assoc, hf_left]; exact g.w)
  have _ : IsClosedImmersion C.incl.left := C.isClosedImmersion
  refine ⟨f, fun pt ↦ Over.OverMorphism.ext ((cancel_mono C.incl.left).1 ?_)⟩
  change ((W'.point pt).left ≫ f_left) ≫ C.incl.left = (C.point (pt.act γ_shift) ≫ C.incl).left
  rw [Category.assoc, hf_left]
  exact congrArg CommaMorphism.left (hpt_eq pt)

end MultiDeepLift

end Lib.HilbertGalois.Carayol
