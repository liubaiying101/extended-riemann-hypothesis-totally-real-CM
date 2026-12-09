module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiBase
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSpecAux
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeepMul
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisMultiSurj

/-!
# Auxiliary Lemmas for Word-Level Kuga–Sato Galois Covers

Provides `CarayolWordGenDatum`, `carayolWordGen_comm_mulMap`, `CarayolWordPath`,
`carayolWordSuffixes`, `carayolWordBound`, `carayolWordElem`, and `carayolWordElem_props`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WordGenHelpers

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
local notation "ℳ" => carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b

attribute [local instance] finite_quot_carayolDeepSubgroup

/-- Generator correspondence cover datum at a deep level `M_g` for word Galois covers. -/
structure CarayolWordGenDatum
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν ℓ : ℕ) [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom] where
  I_g : Type
  [finI : Fintype I_g]
  J_g : Type
  [finJ : Fintype J_g]
  idx : J_g → I_g
  legs : I_g → carayolSimilAdelic D d
  M_γ : ℕ
  hM_γ : 0 < M_γ
  M_g : ℕ
  hM_g : 0 < M_g
  N_g : Subgroup 𝒦
  [finN : Finite (𝒦 ⧸ N_g)]
  hN_g : N_g = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_g
  legs_stab : ∀ i, ∀ u ∈ ℳ, u * (legs i).val.val ∈ ℳ
  legs_scale : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (legs i) = (μ : ℚ)
  legs_mem_order : ∀ j, (M_γ : ℕ) • (legs (idx j)).val.val ∈ adelicCarayolOrder 𝒪 d
  legs_inv_ann : ∀ j, (M_γ : ℕ) • ((legs (idx j))⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d
  hN_le : N_g ≤ carayolLegCore 𝒦 legs
  C_g : CarayolDeepGraphClosure L hR_alg ν hM_g (carayolSimilTowerPairs 𝒦 N_g legs)
  W_g : Over (Spec (CommRingCat.of 𝓡))
  hW_g : W_g = C_g.scheme
  π_g : W_g ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν
  u_g : J_g → (W_g ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)
  hπ_g : ∀ pt, C_g.point pt ≫ (eqToHom hW_g.symm ≫ π_g) = L.datumPt hR_alg ν pt
  hu_g : ∀ pt j, C_g.point pt ≫ (eqToHom hW_g.symm ≫ u_g j) = L.datumPt hR_alg ν (pt.act (legs (idx j)))
  T_op : ∀ n : ℕ, Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
      (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))
  hT_op : ∀ n, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n π_g u_g (T_op n)

attribute [instance] CarayolWordGenDatum.finI CarayolWordGenDatum.finJ CarayolWordGenDatum.finN

private lemma deep_galoisCover_of_eq (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_g : ℕ} (hM_g : 0 < M_g) {N_g : Subgroup 𝒦} [N_g.Normal] [Finite (𝒦 ⧸ N_g)]
    (hN : N_g = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_g)
    {I_g : Type} [Finite I_g] {legs : I_g → carayolSimilAdelic D d}
    (h_stab : ∀ i, ∀ u ∈ ℳ, u * (legs i).val.val ∈ ℳ)
    (h_scale : ∀ i, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (legs i) = (μ : ℚ))
    (hN_le : N_g ≤ carayolLegCore 𝒦 legs)
    (C : CarayolDeepGraphClosure L hR_alg ν hM_g (carayolSimilTowerPairs 𝒦 N_g legs)) :
    ∃ deck : (FiniteGrp.of (𝒦 ⧸ N_g)).toGrp →* CategoryTheory.End C.scheme,
      New.Variety.IsGaloisCovering (C.proj none ≫ L.deepToKugaSato ν hM_g) deck := by
  subst hN
  obtain ⟨deck, _, hG⟩ := carayolDeepGraphClosure_isGaloisCovering hF2 L hR_alg ν hM_g
    hK_open hNeat hα_unit h_stab h_scale hN_le C
  exact ⟨deck, hG⟩

theorem carayolWordGen_comm_mulMap {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (hF2 : 2 ≤ Module.finrank ℚ F) (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d))) (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (G_gen : CarayolWordGenDatum L hR_alg ν ℓ) (n : ℕ) (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    Commute ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map
      (carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM).op).hom (G_gen.T_op n) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : IsProper G_gen.C_g.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν G_gen.hM_g G_gen.C_g).1
  have _ : IsProper G_gen.W_g.hom := G_gen.hW_g ▸ ‹IsProper G_gen.C_g.scheme.hom›
  have _ : G_gen.N_g.Normal := by rw [G_gen.hN_g]; exact carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b _
  obtain ⟨deck, hG⟩ := deep_galoisCover_of_eq hF2 L hR_alg ν hK_open hNeat hα_unit G_gen.hM_g
    G_gen.hN_g G_gen.legs_stab G_gen.legs_scale G_gen.hN_le G_gen.C_g
  have h_proj_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) hG n
  have h_eq : eqToHom G_gen.hW_g.symm ≫ G_gen.π_g = G_gen.C_g.proj none ≫ L.deepToKugaSato ν G_gen.hM_g :=
    G_gen.C_g.isSeparatingFamily.hom_ext fun pt ↦
      (G_gen.hπ_g pt).trans ((L.deepDatumPt_comp_toKugaSato hR_alg ν G_gen.hM_g pt).symm.trans
        ((congrArg (· ≫ L.deepToKugaSato ν G_gen.hM_g) (G_gen.C_g.point_comp_proj pt none)).symm.trans
          (Category.assoc _ _ _)))
  have h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map G_gen.π_g.op).hom := by
    let H := New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n
    intro x y hxy
    apply h_proj_inj; rw [← h_eq, op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hxy]
  exact carayol_corresp_comm_mulMap L hR_alg ν G_gen.hM_g G_gen.C_g G_gen.hW_g G_gen.π_g h_inj
    G_gen.hπ_g (fun j ↦ G_gen.legs (G_gen.idx j)) G_gen.u_g G_gen.hu_g (G_gen.hT_op n) cM

/-- Word-path index type over generator indices `J_g`. -/
abbrev CarayolWordPath {σ : Type} (J_g : σ → Type) : List σ → Type
  | [] => PUnit
  | a :: t => J_g a × CarayolWordPath J_g t

def carayolWordSuffixes {σ : Type} [DecidableEq σ] : List σ → Finset (List σ)
  | [] => {[]}
  | a :: t => insert (a :: t) (carayolWordSuffixes t)

lemma mem_carayolWordSuffixes_self {σ : Type} [DecidableEq σ] (L : List σ) :
    L ∈ carayolWordSuffixes L := by cases L <;> simp [carayolWordSuffixes]

lemma carayolWordSuffixes_cons_tail {σ : Type} [DecidableEq σ] {w : List σ} {a : σ} {t : List σ}
    (h : a :: t ∈ carayolWordSuffixes w) : t ∈ carayolWordSuffixes w := by
  induction w with
  | nil => simp [carayolWordSuffixes] at h
  | cons b u ih =>
    simp only [carayolWordSuffixes, Finset.mem_insert, List.cons.injEq] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact Finset.mem_insert_of_mem (mem_carayolWordSuffixes_self _)
    · exact Finset.mem_insert_of_mem (ih h)

omit [NumberField.IsTotallyReal F] [IsCMField (cmCompositum F d)] in
private lemma order_nsmul_mul {m₁ m₂ : ℕ} {x y : carayolAdelicAlg D (cmCompositum F d)}
    (hx : m₁ • x ∈ adelicCarayolOrder 𝒪 d) (hy : m₂ • y ∈ adelicCarayolOrder 𝒪 d) :
    (m₁ * m₂ : ℕ) • (x * y) ∈ adelicCarayolOrder 𝒪 d := by
  have heq : (m₁ * m₂ : ℕ) • (x * y) = (m₁ • x) * (m₂ • y) := carayolAdelicAlg_ext fun w ↦ by
    simp only [nsmul_eq_mul, RingHom.map_mul, map_natCast, Nat.cast_mul, mul_assoc]
    rw [← mul_assoc (m₂ : carayolLocalAlg D (cmCompositum F d) w), (Nat.cast_commute m₂ _).eq, mul_assoc]
  rw [heq]; exact (adelicCarayolOrder 𝒪 d).mul_mem hx hy

def carayolWordBound {σ : Type} {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra 𝓡 ℂ] {hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom}
    {ν ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (gen : σ → CarayolWordGenDatum L hR_alg ν ℓ) : List σ → ℕ
  | [] => 1
  | g :: t => carayolWordBound gen t * (gen g).M_γ

lemma carayolWordBound_pos {σ : Type} {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra 𝓡 ℂ] {hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom}
    {ν ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (gen : σ → CarayolWordGenDatum L hR_alg ν ℓ) (w : List σ) : 0 < carayolWordBound gen w := by
  induction w with
  | nil => exact one_pos
  | cons g t ih => exact Nat.mul_pos ih (gen g).hM_γ

def carayolWordElem {σ : Type} {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra 𝓡 ℂ] {hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom}
    {ν ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (gen : σ → CarayolWordGenDatum L hR_alg ν ℓ) :
    ∀ w : List σ, CarayolWordPath (fun g ↦ (gen g).J_g) w → carayolSimilAdelic D d
  | [], _ => 1
  | g :: t, (j, p) => carayolWordElem gen t p * (gen g).legs ((gen g).idx j)

lemma carayolWordElem_props {σ : Type} {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra 𝓡 ℂ] {hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom}
    {ν ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (gen : σ → CarayolWordGenDatum L hR_alg ν ℓ) (w : List σ)
    (p : CarayolWordPath (fun g ↦ (gen g).J_g) w) :
    (∀ u ∈ ℳ, u * (carayolWordElem gen w p).val.val ∈ ℳ) ∧
    (∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (carayolWordElem gen w p) = (μ : ℚ)) ∧
    (carayolWordBound gen w : ℕ) • (carayolWordElem gen w p).val.val ∈ adelicCarayolOrder 𝒪 d ∧
    (carayolWordBound gen w : ℕ) • ((carayolWordElem gen w p)⁻¹ : carayolSimilAdelic D d).val.val ∈
      adelicCarayolOrder 𝒪 d := by
  induction w with
  | nil =>
    refine ⟨fun u hu ↦ by rw [show (carayolWordElem gen [] p).val.val = 1 from rfl, mul_one]; exact hu,
      ⟨1, one_pos, by rw [Nat.cast_one]; exact carayolSimil_scaleVal_one (F := F) (D := D) (d := d)⟩,
      ?_, ?_⟩
    · simp [carayolWordBound, carayolWordElem]
    · simp [carayolWordBound, carayolWordElem]
  | cons g t ih =>
    rcases p with ⟨j, p'⟩
    obtain ⟨hs, ⟨μ₁, hμ₁, hsc⟩, ho, hi⟩ := ih p'
    obtain ⟨μ₂, hμ₂, hlg⟩ := (gen g).legs_scale ((gen g).idx j)
    refine ⟨fun u hu ↦ ?_, ⟨μ₁ * μ₂, Nat.mul_pos hμ₁ hμ₂, ?_⟩, ?_, ?_⟩
    · have heq : u * (carayolWordElem gen (g :: t) (j, p')).val.val =
          (u * (carayolWordElem gen t p').val.val) * ((gen g).legs ((gen g).idx j)).val.val :=
        carayolAdelicAlg_ext fun _ ↦ by
          simp only [carayolWordElem, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
      rw [heq]; exact (gen g).legs_stab _ _ (hs u hu)
    · dsimp only [carayolWordElem]; rw [carayolSimilScaleVal_mul, hsc, hlg, Nat.cast_mul]
    · exact order_nsmul_mul ho ((gen g).legs_mem_order j)
    · have hinv : ((carayolWordElem gen (g :: t) (j, p'))⁻¹ : carayolSimilAdelic D d).val.val =
          (((gen g).legs ((gen g).idx j))⁻¹ : carayolSimilAdelic D d).val.val *
            ((carayolWordElem gen t p')⁻¹ : carayolSimilAdelic D d).val.val := by
        dsimp only [carayolWordElem]; rw [_root_.mul_inv_rev]; rfl
      rw [hinv, carayolWordBound, mul_comm]
      exact order_nsmul_mul ((gen g).legs_inv_ann j) hi

lemma carayolMultiDeep_tower_point_eq_iff (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    {I_deep I_leg : Type} [Finite I_deep] [Finite I_leg]
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ p, 0 < M₀_d p)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d}
    (hγ₀d_stab : ∀ p, ∀ u ∈ ℳ, u * (γ₀_d p).val.val ∈ ℳ)
    (hγ₀l_stab : ∀ l, ∀ u ∈ ℳ, u * (γ₀_leg l).val.val ∈ ℳ)
    {N_b : Subgroup 𝒦} [N_b.Normal] [Finite (𝒦 ⧸ N_b)]
    (hNb : N_b = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big)
    (hNd_le : ∀ p, ∀ n ∈ N_b, ∃ hmem : (γ₀_d p)⁻¹ * n.1 * γ₀_d p ∈ 𝒦,
      (⟨(γ₀_d p)⁻¹ * n.1 * γ₀_d p, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) (hM₀_d p))
    (hNl_le : N_b ≤ carayolLegCore 𝒦 γ₀_leg)
    (W' : CarayolMultiDeepClosure L hR_alg ν hM_big (fun p : (𝒦 ⧸ N_b) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_b γ₀_d) (carayolSimilTowerPairs 𝒦 N_b γ₀_leg))
    (x y : CarayolSimilModuliPoint F D d ν) :
    W'.point x = W'.point y ↔ L.deepDatumPt hR_alg ν hM_big x = L.deepDatumPt hR_alg ν hM_big y := by
  subst hNb
  refine carayolMultiDeepClosure_point_eq_iff L hR_alg ν hM_big W'
    (fun p u hu ↦ by
      have heq : u * (carayolSimilTowerPairs 𝒦 _ γ₀_d p).val.val = (u * p.1.out.1.val.val) * (γ₀_d p.2).val.val :=
        carayolAdelicAlg_ext fun _ ↦ by simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
      rw [heq]; exact hγ₀d_stab p.2 _ (p.1.out.2.1.2.1 u hu).1)
    (fun p u hu ↦ by
      have heq : u * (carayolSimilTowerPairs 𝒦 _ γ₀_leg p).val.val = (u * p.1.out.1.val.val) * (γ₀_leg p.2).val.val :=
        carayolAdelicAlg_ext fun _ ↦ by simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
      rw [heq]; exact hγ₀l_stab p.2 _ (p.1.out.2.1.2.1 u hu).1)
    (fun p n hn ↦ by
      obtain ⟨hmem, hns⟩ := hNd_le p.2 (p.1.out⁻¹ * n * (p.1.out⁻¹)⁻¹)
        ((carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big).conj_mem _ hn p.1.out⁻¹)
      refine ⟨by
        have heq : (carayolSimilTowerPairs 𝒦 _ γ₀_d p)⁻¹ * n.1 * carayolSimilTowerPairs 𝒦 _ γ₀_d p =
            (γ₀_d p.2)⁻¹ * (p.1.out⁻¹ * n * (p.1.out⁻¹)⁻¹).1 * γ₀_d p.2 := by
          dsimp only [carayolSimilTowerPairs]; rw [inv_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
          simp only [_root_.mul_inv_rev, mul_assoc]
        rw [heq]; exact hmem, ?_⟩
      convert hns using 2; dsimp only [carayolSimilTowerPairs]
      rw [inv_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; simp only [_root_.mul_inv_rev, mul_assoc])
    (fun p n hn ↦ by
      have heq : (carayolSimilTowerPairs 𝒦 _ γ₀_leg p)⁻¹ * n.1 * carayolSimilTowerPairs 𝒦 _ γ₀_leg p =
          (p.1.out.1 * γ₀_leg p.2)⁻¹ * n.1 * (p.1.out.1 * γ₀_leg p.2) := rfl
      rw [heq]; exact hNl_le hn p.1.out p.2) x y

lemma carayolMultiDeep_tower_point_surjective (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_big : ℕ} (hM_big : 0 < M_big)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {I_deep I_leg : Type} [Finite I_deep] [Finite I_leg]
    {M₀_d : I_deep → ℕ} (hM₀_d : ∀ p, 0 < M₀_d p)
    {γ₀_d : I_deep → carayolSimilAdelic D d} {γ₀_leg : I_leg → carayolSimilAdelic D d}
    (hγ₀d_stab : ∀ p, ∀ u ∈ ℳ, u * (γ₀_d p).val.val ∈ ℳ)
    (hγ₀d_scale : ∀ p, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_d p) = (μ : ℚ))
    (hγ₀l_stab : ∀ l, ∀ u ∈ ℳ, u * (γ₀_leg l).val.val ∈ ℳ)
    (hγ₀l_scale : ∀ l, ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_leg l) = (μ : ℚ))
    {N_b : Subgroup 𝒦} [Finite (𝒦 ⧸ N_b)]
    (hNb : N_b = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
      (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big)
    (W' : CarayolMultiDeepClosure L hR_alg ν hM_big (fun p : (𝒦 ⧸ N_b) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_b γ₀_d) (carayolSimilTowerPairs 𝒦 N_b γ₀_leg)) :
    Function.Surjective W'.point := by
  subst hNb
  exact carayolMultiDeepClosure_point_surjective hF2 L hR_alg ν hM_big hK_open hα_unit
    (fun p u hu ↦ by
      have heq : u * (carayolSimilTowerPairs 𝒦 _ γ₀_d p).val.val = (u * p.1.out.1.val.val) * (γ₀_d p.2).val.val :=
        carayolAdelicAlg_ext fun _ ↦ by simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
      rw [heq]; exact hγ₀d_stab p.2 _ (p.1.out.2.1.2.1 u hu).1)
    (fun p ↦ by
      obtain ⟨μ, hμ, hsc⟩ := hγ₀d_scale p.2
      exact ⟨μ, hμ, by dsimp only [carayolSimilTowerPairs]; rw [carayolSimilScaleVal_mul, p.1.out.2.1.1, one_mul, hsc]⟩)
    (fun p u hu ↦ by
      have heq : u * (carayolSimilTowerPairs 𝒦 _ γ₀_leg p).val.val = (u * p.1.out.1.val.val) * (γ₀_leg p.2).val.val :=
        carayolAdelicAlg_ext fun _ ↦ by simp only [carayolSimilTowerPairs, Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc]
      rw [heq]; exact hγ₀l_stab p.2 _ (p.1.out.2.1.2.1 u hu).1)
    (fun p ↦ by
      obtain ⟨μ, hμ, hsc⟩ := hγ₀l_scale p.2
      exact ⟨μ, hμ, by dsimp only [carayolSimilTowerPairs]; rw [carayolSimilScaleVal_mul, p.1.out.2.1.1, one_mul, hsc]⟩) W'

end WordGenHelpers

end Lib.HilbertGalois.Carayol
