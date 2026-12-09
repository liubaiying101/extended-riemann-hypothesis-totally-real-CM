module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisWordAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisCommAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseHelpers

/-!
# Geometric Multi-Deep Word Cover (`CarayolWordBaseCover`)

Constructs the multi-deep Galois cover `W'` and lift maps `q_map`, `u_base`, `hconj`, `pt_surj`,
`pt_eq_iff`, `hhol` for base-shifted Kuga–Sato word correspondences, opaque-packaged so downstream
cohomological pullback assembly (`CarayolKugaSatoWordBaseMid`) never unfolds `CarayolMultiDeepClosure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WordBaseCover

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

/-- Opaque geometric multi-deep cover data for `CarayolKugaSatoWordBaseMid`. -/
structure CarayolWordBaseCover {ℓ : ℕ} [New.ThePrime ℓ]
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (cmCompositum F d) ℂ] [Algebra 𝓡 ℂ]
    (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ)
    (S_words : Finset (List σ))
    {ι_b : Type} (I_b : Finset ι_b) (h_b : ι_b → carayolSimilAdelic D d) where
  M_big : ℕ
  hM_big : 0 < M_big
  N_big : Subgroup 𝒦
  [hN_norm : N_big.Normal]
  hN_big_eq : N_big = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
    (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  [finN : Finite (𝒦 ⧸ N_big)]
  W' : Over (Spec (CommRingCat.of 𝓡))
  hprop : IsProper W'.hom
  hred : IsReduced W'.left
  hproj : New.Variety.HasProjEmbedding W'.hom
  deck : (FiniteGrp.of (𝒦 ⧸ N_big)).toGrp →* CategoryTheory.End W'
  π₀ : W' ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν
  hG : New.Variety.IsGaloisCovering π₀ deck
  point : CarayolSimilModuliPoint F D d ν → (New.specOver 𝓡 ℂ ⟶ W')
  hsep : New.IsSeparatingFamily (fun pt ↦ (point pt).left)
  pt_surj : Function.Surjective point
  pt_eq_iff : ∀ x y, point x = point y ↔ L.deepDatumPt hR_alg ν hM_big x = L.deepDatumPt hR_alg ν hM_big y
  hπ₀ : ∀ pt, point pt ≫ π₀ = L.datumPt hR_alg ν pt
  u_base : { i : ι_b // i ∈ I_b } → (W' ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)
  hu_base : ∀ i pt, point pt ≫ u_base i = L.datumPt hR_alg ν (pt.act (h_b i.1))
  S_pref : Finset (List σ)
  S_gens : Finset σ
  h_in_pref : ∀ {w}, w ∈ S_words → w ∈ S_pref
  h_pref : ∀ {u g}, u ++ [g] ∈ S_pref → g ∈ S_gens ∧ u ∈ S_pref
  q_map : ∀ p : { i : ι_b // i ∈ I_b } × { g : σ // g ∈ S_gens } ×
      Σ w : { u : List σ // u ∈ S_pref }, CarayolIntWordIdx gen w.1,
    W' ⟶ (gen_dat p.2.1.1).W_g
  hq_map : ∀ p pt, point pt ≫ q_map p =
    (gen_dat p.2.1.1).C_g.point (pt.act (h_b p.1.1 * carayolIntWordElem gen p.2.2.1.1 p.2.2.2)) ≫
      eqToHom (gen_dat p.2.1.1).hW_g.symm
  hconj : ∀ (q : { i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1)
      (k : 𝒦), k ∈ N_big →
    (h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2)⁻¹ * k.1 *
      (h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2) ∈ 𝒦
  hhol : ∀ g (z₀ : UpperHalfPlane) m₀, New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
    if hw : 0 < p.1.im then (point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (point ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀)

/-- Constructs `CarayolWordBaseCover`. -/
theorem exists_carayolWordBaseCover {ℓ : ℕ} [New.ThePrime ℓ]
    (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (cmCompositum F d) ℂ] [Algebra 𝓡 ℂ]
    (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d 𝒦)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {M_lev : ℕ} (hM_lev : 0 < M_lev)
    (hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
      (pkg.r ^ pkg.i_cut), (M_lev : ℕ) • l ∈ ℳ)
    (hlev_extra : ∀ j : Fin s, (M_lev : ℕ) • a j ∈ ℳ)
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ)
    (hJ_eq : ∀ g, (gen_dat g).J_g = CarayolIntGenIdx (gen g))
    (hlegs_eq : ∀ g (j : CarayolIntGenIdx (gen g)),
      (gen_dat g).legs ((gen_dat g).idx ((hJ_eq g).symm ▸ j)) = carayolIntGenElem (gen g) j)
    (S_words : Finset (List σ))
    {ι_b : Type} (I_b : Finset ι_b) (h_b : ι_b → carayolSimilAdelic D d)
    (hh_b_int : ∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d) :
    Nonempty (CarayolWordBaseCover L hR_alg ν gen gen_dat S_words I_b h_b) := by
  classical
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let I_b_sub := { i : ι_b // i ∈ I_b }
  let S_pref : Finset (List σ) := S_words.biUnion (fun w ↦ w.inits.toFinset)
  let S_gens : Finset σ := S_pref.biUnion List.toFinset
  have h_pref {u : List σ} {g : σ} (hw : u ++ [g] ∈ S_pref) : g ∈ S_gens ∧ u ∈ S_pref := by
    refine ⟨Finset.mem_biUnion.mpr ⟨u ++ [g], hw, by simp⟩, ?_⟩
    obtain ⟨w, hwS, hmem⟩ := Finset.mem_biUnion.mp hw
    have hpre : u ++ [g] <+: w := carayolWord_mem_inits_iff.mp (List.mem_toFinset.mp hmem)
    exact Finset.mem_biUnion.mpr ⟨w, hwS, List.mem_toFinset.mpr
      (carayolWord_mem_inits_iff.mpr ((List.prefix_append u [g]).trans hpre))⟩
  have h_in_pref {w : List σ} (hw : w ∈ S_words) : w ∈ S_pref :=
    Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr (carayolWord_mem_inits_iff.mpr (List.prefix_refl w))⟩
  choose μ_b hμ_b_pos hμ_b_sc hμ_b_inv using fun i : I_b_sub ↦
    carayolSimil_scaleVal_nat_and_inv_ann_of_mem_order (𝒪 := 𝒪) (hh_b_int i.1 i.2)
  let M_b : ℕ := ∏ i : I_b_sub, μ_b i
  have hM_b : 0 < M_b := Finset.prod_pos fun i _ ↦ hμ_b_pos i
  let wordBound := carayolWordBaseBound gen_dat
  have hwordBound_pos := carayolWordBaseBound_pos gen_dat
  have hword_props := carayolWord_props gen gen_dat hJ_eq hlegs_eq
  let M_tgt := ∏ g ∈ S_gens, (gen_dat g).M_g
  have hM_tgt : 0 < M_tgt := Finset.prod_pos fun g _ ↦ (gen_dat g).hM_g
  let M_U := M_b * ∏ w ∈ S_pref, wordBound w
  have hM_U : 0 < M_U := Nat.mul_pos hM_b (Finset.prod_pos fun w _ ↦ hwordBound_pos w)
  let M_big := M_tgt * (M_U * M_U) * M_lev
  have hM_big : 0 < M_big := Nat.mul_pos (Nat.mul_pos hM_tgt (Nat.mul_pos hM_U hM_U)) hM_lev
  let N_big := carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b (N₁ := pkg.r ^ 2 * pkg.N₀)
    (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  have hfin_Nbig : Finite (𝒦 ⧸ N_big) := finite_quot_carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  have _ : N_big.Normal := carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big
  let I_deep := I_b_sub × { g : σ // g ∈ S_gens } × Σ w : { u : List σ // u ∈ S_pref }, CarayolIntWordIdx gen w.1
  let M₀_d : I_deep → ℕ := fun p ↦ (gen_dat p.2.1.1).M_g
  have hM₀_d : ∀ p, 0 < M₀_d p := fun p ↦ (gen_dat p.2.1.1).hM_g
  let γ₀_d : I_deep → carayolSimilAdelic D d := fun p ↦ h_b p.1.1 * carayolIntWordElem gen p.2.2.1.1 p.2.2.2
  let N_g_d : I_deep → Subgroup 𝒦 := fun p ↦ (gen_dat p.2.1.1).N_g
  let I_g_d : I_deep → Type := fun p ↦ (gen_dat p.2.1.1).I_g
  let I_leg := I_b_sub ⊕ Σ p : I_deep, (𝒦 ⧸ N_g_d p) × I_g_d p
  let γ₀_leg : I_leg → carayolSimilAdelic D d :=
    Sum.elim (fun i ↦ h_b i.1) (fun l ↦ γ₀_d l.1 * (l.2.1.out.1 * (gen_dat l.1.2.1.1).legs l.2.2))
  have hb_stab (i : I_b_sub) : ∀ u ∈ ℳ, u * (h_b i.1).val.val ∈ ℳ := fun u hu ↦
    carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hu (hh_b_int i.1 i.2)
  have hγ₀d_stab (p : I_deep) : ∀ u ∈ ℳ, u * (γ₀_d p).val.val ∈ ℳ := fun u hu ↦ by
    have heq : u * (γ₀_d p).val.val = (u * (h_b p.1.1).val.val) * (carayolIntWordElem gen p.2.2.1.1 p.2.2.2).val.val :=
      (mul_assoc _ _ _).symm
    rw [heq]; exact (hword_props _ _).1 _ (hb_stab p.1 u hu)
  have hγ₀d_scale (p : I_deep) : ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_d p) = (μ : ℚ) := by
    obtain ⟨μ₂, hμ₂, hsc₂⟩ := (hword_props p.2.2.1.1 p.2.2.2).2.1
    exact ⟨μ_b p.1 * μ₂, Nat.mul_pos (hμ_b_pos p.1) hμ₂, by
      dsimp only [γ₀_d]; rw [carayolSimilScaleVal_mul, hμ_b_sc p.1, hsc₂, Nat.cast_mul]⟩
  have hγ₀l_all (l : I_leg) : (∀ u ∈ ℳ, u * (γ₀_leg l).val.val ∈ ℳ) ∧
      (∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (γ₀_leg l) = (μ : ℚ)) := by
    cases l with
    | inl i => exact ⟨hb_stab i, ⟨μ_b i, hμ_b_pos i, hμ_b_sc i⟩⟩
    | inr l =>
      exact carayol_shift_q_leg_stab_scale (N := (gen_dat l.1.2.1.1).N_g)
        (hγ₀d_stab l.1) ((gen_dat l.1.2.1.1).legs_stab l.2.2)
        (hγ₀d_scale l.1) ((gen_dat l.1.2.1.1).legs_scale l.2.2) l.2.1
  have hb_core : N_big ≤ carayolLegCore 𝒦 (fun i : I_b_sub ↦ h_b i.1) := fun m hm q i ↦ by
    have hM_sub := Nat.mul_pos (Nat.mul_pos hM_b hM_b) hM_lev
    have hdiv : M_b * M_b * M_lev ∣ M_big :=
      ⟨M_tgt * ((∏ w ∈ S_pref, wordBound w) * (∏ w ∈ S_pref, wordBound w)), by dsimp only [M_big, M_U]; ring⟩
    have hm' := carayolDeepSubgroup_mono pkg hM_sub hM_big hdiv
      ((carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big).conj_mem m hm q⁻¹)
    obtain ⟨c_b, hc_b⟩ := Finset.dvd_prod_of_mem μ_b (Finset.mem_univ i)
    have hinv_b : M_b • ((h_b i.1)⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d :=
      (show M_b • ((h_b i.1)⁻¹ : _).val.val = c_b • (μ_b i • ((h_b i.1)⁻¹ : _).val.val) from by
        dsimp only [M_b]; rw [hc_b, mul_nsmul]) ▸
        (adelicCarayolOrder 𝒪 d).nsmul_mem (hμ_b_inv i) c_b
    have hc := carayolDeepSubgroup_conj_mem 𝒪 d pkg.P_pel.α Q pkg.b hM_b hM_lev hlev_base hlev_extra (h_b i.1)
      ((adelicCarayolOrder 𝒪 d).nsmul_mem (hh_b_int i.1 i.2) M_b) hinv_b hm'
    convert hc using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group
  have hn_shift (p : I_deep) (n : 𝒦) (hn : n ∈ N_big) : ∃ hmem : (γ₀_d p)⁻¹ * n.1 * γ₀_d p ∈ 𝒦,
      (⟨(γ₀_d p)⁻¹ * n.1 * γ₀_d p, hmem⟩ : 𝒦) ∈ carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
        (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) (hM₀_d p) := by
    obtain ⟨c_g, hc_g⟩ := Finset.dvd_prod_of_mem (fun t ↦ (gen_dat t).M_g) p.2.1.2
    obtain ⟨c_u, hc_u⟩ := Finset.dvd_prod_of_mem wordBound p.2.2.1.2
    obtain ⟨c_b, hc_b⟩ := Finset.dvd_prod_of_mem μ_b (Finset.mem_univ p.1)
    have hM_sub := Nat.mul_pos (Nat.mul_pos (hM₀_d p) (Nat.mul_pos hM_U hM_U)) hM_lev
    have hn' := carayolDeepSubgroup_mono pkg hM_sub hM_big
      ⟨c_g, by dsimp only [M_big, M_tgt, M₀_d]; rw [hc_g]; ring⟩ hn
    have hprops := (hword_props p.2.2.1.1 p.2.2.2).2.2
    have hMU_eq : M_U = (μ_b p.1 * wordBound p.2.2.1.1) * (c_b * c_u) := by
      dsimp only [M_U, M_b]; rw [hc_b, hc_u]; ring
    have hint : M_U • (γ₀_d p).val.val ∈ adelicCarayolOrder 𝒪 d := by
      have h1 := carayolWord_order_nsmul_mul ((adelicCarayolOrder 𝒪 d).nsmul_mem (hh_b_int p.1.1 p.1.2) (μ_b p.1)) hprops.1
      have heq : M_U • (γ₀_d p).val.val = (c_b * c_u) • ((μ_b p.1 * wordBound p.2.2.1.1) • (γ₀_d p).val.val) := by
        rw [hMU_eq, mul_nsmul]
      rw [heq]; exact (adelicCarayolOrder 𝒪 d).nsmul_mem h1 _
    have hinv_int : M_U • ((γ₀_d p)⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
      have h1 : (wordBound p.2.2.1.1 * μ_b p.1) • ((γ₀_d p)⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
        have hi : ((γ₀_d p)⁻¹ : carayolSimilAdelic D d).val.val =
            ((carayolIntWordElem gen p.2.2.1.1 p.2.2.2)⁻¹ : _).val.val * ((h_b p.1.1)⁻¹ : _).val.val := by
          dsimp only [γ₀_d]; rw [_root_.mul_inv_rev]; rfl
        rw [hi]; exact carayolWord_order_nsmul_mul hprops.2 (hμ_b_inv p.1)
      have heq : M_U • ((γ₀_d p)⁻¹ : _).val.val = (c_b * c_u) • ((wordBound p.2.2.1.1 * μ_b p.1) • ((γ₀_d p)⁻¹ : _).val.val) := by
        rw [hMU_eq, mul_comm (μ_b p.1), mul_nsmul]
      rw [heq]; exact (adelicCarayolOrder 𝒪 d).nsmul_mem h1 _
    exact carayol_deep_conj_deep_eq (pkg := pkg) (a := a) (M₁ := M₀_d p) (M₁' := M₀_d p) (M_γ := M_U) (M_lev := M_lev)
      (hM₀_d p) (hM₀_d p) rfl hM_U hM_lev hlev_base hlev_extra (γ := γ₀_d p) (γ₀ := γ₀_d p) rfl hint hinv_int hn'
  have hm_g (p : I_deep) (m : 𝒦) (hm : m ∈ N_big) : ∃ hmem : (γ₀_d p)⁻¹ * m.1 * γ₀_d p ∈ 𝒦,
      (⟨(γ₀_d p)⁻¹ * m.1 * γ₀_d p, hmem⟩ : 𝒦) ∈ (gen_dat p.2.1.1).N_g :=
    ⟨(hn_shift p m hm).1, Eq.mp (congrArg (fun S : Subgroup 𝒦 ↦ (⟨_, _⟩ : 𝒦) ∈ S) (gen_dat p.2.1.1).hN_g.symm) (hn_shift p m hm).2⟩
  have hNl_le : N_big ≤ carayolLegCore 𝒦 γ₀_leg := fun m hm q l ↦ by
    cases l with
    | inl i => convert hb_core hm q i using 1; rfl
    | inr l =>
      have hmq : q⁻¹ * m * q ∈ N_big := by
        have h := (carayolDeepSubgroup_normal 𝒪 d pkg.P_pel.α Q pkg.b hM_big).conj_mem m hm q⁻¹
        simpa only [inv_inv] using h
      obtain ⟨hmem_q, hn_q⟩ := hm_g l.1 (q⁻¹ * m * q) hmq
      have hc := (gen_dat l.1.2.1.1).hN_le hn_q l.2.1.out l.2.2
      convert hc using 1
      dsimp only [γ₀_leg, Sum.elim]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  let W' : CarayolMultiDeepClosure L hR_alg ν hM_big
      (fun p : (𝒦 ⧸ N_big) × I_deep ↦ hM₀_d p.2)
      (carayolSimilTowerPairs 𝒦 N_big γ₀_d) (carayolSimilTowerPairs 𝒦 N_big γ₀_leg) := Nonempty.some inferInstance
  have hpp := carayolMultiDeepClosure_isProper_and_projective L hR_alg ν hM_big W'
  have _ : IsProper W'.scheme.hom := hpp.1
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  obtain ⟨deck, -, hG⟩ := carayol_multiDeep_isGaloisCovering_of_eq hF2 L hR_alg ν hM_big hK_open hNeat hα_unit
    (N_b := N_big) rfl (M₀_d := M₀_d) hM₀_d (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg)
    hγ₀d_stab hγ₀d_scale (fun l ↦ (hγ₀l_all l).1) (fun l ↦ (hγ₀l_all l).2) hn_shift hNl_le W'
  have hlift (p : I_deep) : ∃ f : W'.scheme ⟶ (gen_dat p.2.1.1).W_g,
      ∀ pt, W'.point pt ≫ f = (gen_dat p.2.1.1).C_g.point (pt.act (γ₀_d p)) ≫ eqToHom (gen_dat p.2.1.1).hW_g.symm := by
    obtain ⟨q, hq⟩ := carayol_multiDeep_liftToDeep_of_eq L hR_alg ν hM_big (gen_dat p.2.1.1).hM_g (hM₀_d p)
      (N_b := N_big) (N_s := (gen_dat p.2.1.1).N_g) rfl (gen_dat p.2.1.1).hN_g (M₀_d := M₀_d) hM₀_d
      (γ₀_d := γ₀_d) (γ₀_leg := γ₀_leg) W' (gen_dat p.2.1.1).C_g (γ₀_d p) p rfl rfl
      (fun qi ↦ .inr ⟨p, qi.1, qi.2⟩) (fun _ ↦ rfl) (fun n hn ↦ hm_g p n hn)
      (fun qi n hn ↦ by convert carayol_legCore_one_mem hNl_le (.inr ⟨p, qi.1, qi.2⟩) n hn using 1)
    exact ⟨q ≫ eqToHom (gen_dat p.2.1.1).hW_g.symm, fun pt ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) (hq pt))⟩
  choose q_map hq_map using hlift
  let π₀ : W'.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν := W'.proj none ≫ L.deepToKugaSato ν hM_big
  have hπ₀ (pt : CarayolSimilModuliPoint F D d ν) : W'.point pt ≫ π₀ = L.datumPt hR_alg ν pt :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.deepToKugaSato ν hM_big)
      (W'.point_comp_proj pt none)).trans (L.deepDatumPt_comp_toKugaSato hR_alg ν hM_big pt))
  let q₁ : 𝒦 ⧸ N_big := ⟦1⟧
  have hq₁ : q₁.out ∈ N_big := quotient_out_one_mem N_big
  let u_base (i : I_b_sub) : W'.scheme ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
    W'.proj (some (.inr (q₁, .inl i)))
  have hu_base (i : I_b_sub) (pt : CarayolSimilModuliPoint F D d ν) :
      W'.point pt ≫ u_base i = L.datumPt hR_alg ν (pt.act (h_b i.1)) := by
    have h1 := W'.point_comp_proj pt (some (.inr (q₁, .inl i)))
    have h2 := carayolSimil_deep_of_legCore (K₀ := 𝒦) (γ₀ := γ₀_leg)
      (fun pt' {κ} ↦ L.datumPt_act_mem_KY hR_alg pt' κ.2) pt (.inl i) (hNl_le hq₁)
    exact h1.trans h2
  have hconj_pf (q : I_b_sub × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1)
      (k : 𝒦) (hk : k ∈ N_big) :
      (h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2)⁻¹ * k.1 *
        (h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2) ∈ 𝒦 := by
    rcases q with ⟨qi, ⟨w, hw⟩, qp⟩
    induction w using List.reverseRecOn with
    | nil =>
      convert carayol_legCore_one_mem hb_core qi k hk using 1
      dsimp only [carayolIntWordElem]; rw [mul_one]
    | append_singleton u g _ =>
      have hmem_pref : u ++ [g] ∈ S_pref := h_in_pref hw
      let e := carayolIntWordIdxAppendEquiv gen u g qp
      let p_deep : I_deep := (qi, ⟨g, (h_pref hmem_pref).1⟩, ⟨⟨u, (h_pref hmem_pref).2⟩, e.1⟩)
      obtain ⟨hmem_d, hn_d⟩ := hm_g p_deep k hk
      have hc := carayol_legCore_one_mem (gen_dat g).hN_le ((gen_dat g).idx ((hJ_eq g).symm ▸ e.2)) _ hn_d
      rw [hlegs_eq g e.2] at hc
      convert hc using 1
      dsimp only [γ₀_d, p_deep, e]
      rw [carayolIntWordElem_append gen u g qp, ← mul_assoc (h_b qi.1)]
      group
  exact ⟨{
    M_big := M_big, hM_big := hM_big, N_big := N_big, hN_norm := inferInstance, hN_big_eq := rfl, finN := hfin_Nbig
    W' := W'.scheme, hprop := hpp.1, hred := W'.isSeparatingFamily.1, hproj := hpp.2
    deck := deck, π₀ := π₀, hG := hG, point := W'.point, hsep := W'.isSeparatingFamily
    pt_surj := carayolMultiDeep_tower_point_surjective hF2 L hR_alg ν hM_big hK_open hα_unit
      hM₀_d hγ₀d_stab hγ₀d_scale (fun l ↦ (hγ₀l_all l).1) (fun l ↦ (hγ₀l_all l).2) rfl W'
    pt_eq_iff := carayolMultiDeep_tower_point_eq_iff L hR_alg ν hM_big hM₀_d hγ₀d_stab
      (fun l ↦ (hγ₀l_all l).1) rfl hn_shift hNl_le W'
    hπ₀ := hπ₀, u_base := u_base, hu_base := hu_base
    S_pref := S_pref, S_gens := S_gens, h_in_pref := h_in_pref, h_pref := h_pref
    q_map := q_map, hq_map := hq_map, hconj := hconj_pf
    hhol := fun g z₀ m₀ ↦ carayolMultiDeepClosure_holomorphicAt L hR_alg ν hM_big W' g z₀ m₀ }⟩

end WordBaseCover

end Lib.HilbertGalois.Carayol
