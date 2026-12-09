module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisWordAux
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHoleReal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseCover
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseHelpers

/-!
# Intermediate Word-Cover Package for Base-Shifted Kuga–Sato Galois Covers

Packages the opaque `CarayolWordBaseCover` together with the `CarayolKugaSatoGaloisInput` `I_in`
and its cohomological pullback identity `hpull` in `CarayolWordBaseMid`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WordCoverMid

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

/-- Opaque intermediate package carrying `I_in : CarayolKugaSatoGaloisInput`, the deep subgroup
`N_big`, and all moduli-point / holomorphicity / leg-conjugation properties. -/
structure CarayolWordBaseMid {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (cmCompositum F d) ℂ] [Algebra 𝓡 ℂ]
    (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) [IsNoetherianRing 𝓡]
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum L.G_Y ν σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    {ι_b : Type} (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
    (cM : Fin ν → 𝓞 (cmCompositum F d)) where
  M_big : ℕ
  hM_big : 0 < M_big
  N_big : Subgroup 𝒦
  hN_big_eq : N_big = carayolDeepSubgroup 𝒪 d pkg.P_pel.α Q pkg.b
    (N₁ := pkg.r ^ 2 * pkg.N₀) (m_b := pkg.r ^ pkg.i_cut) (a := a) hM_big
  finN : Finite (𝒦 ⧸ N_big)
  I_in : CarayolKugaSatoGaloisInput L.G_Y ν eig S_words c_w
  hI₀ : I_in.I₀ = ({ i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1)
  point : CarayolSimilModuliPoint F D d ν → (New.specOver 𝓡 ℂ ⟶ I_in.W')
  pt_surj : Function.Surjective point
  pt_eq_iff : ∀ x y, point x = point y ↔ L.deepDatumPt hR_alg ν hM_big x = L.deepDatumPt hR_alg ν hM_big y
  hc : ∀ pt, point pt ≫ I_in.c_leg = L.datumPt hR_alg ν pt
  hu : ∀ q pt, point pt ≫ I_in.u q =
    L.datumPt hR_alg ν ((pt.act (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2)).actCM τ₀ 1 cM)
  hconj : ∀ q ∈ I_in.β.support, ∀ n ∈ N_big,
    (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2)⁻¹ * n.1 *
      (h_b (hI₀ ▸ q).1.1 * carayolIntWordElem gen (hI₀ ▸ q).2.1.1 (hI₀ ▸ q).2.2) ∈ 𝒦
  hβ : ∀ q, I_in.β q = a_b (hI₀ ▸ q).1.1 * c_w (hI₀ ▸ q).2.1.1
  hhol : ∀ g (z₀ : UpperHalfPlane) m₀, New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
    if hw : 0 < p.1.im then (point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (point ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀)

/-- Existence of `CarayolWordBaseMid` for any finite word set `S_words`, base shifts `(I_b, a_b, h_b)`,
and CM multiplier `cM`. -/
theorem exists_carayolWordBaseMid {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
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
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum L.G_Y ν σ A)
    (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ)
    (hJ_eq : ∀ g, (gen_dat g).J_g = CarayolIntGenIdx (gen g))
    (hlegs_eq : ∀ g (j : CarayolIntGenIdx (gen g)),
      (gen_dat g).legs ((gen_dat g).idx ((hJ_eq g).symm ▸ j)) = carayolIntGenElem (gen g) j)
    (hT_eq : ∀ (n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1)) (g : σ),
      (gen_dat g).T_op n.1 = eig.T n g)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    {ι_b : Type} (I_b : Finset ι_b) (a_b : ι_b → ℂ) (h_b : ι_b → carayolSimilAdelic D d)
    (hh_b_int : ∀ i ∈ I_b, (h_b i).val.val ∈ adelicCarayolOrder 𝒪 d)
    (cM : Fin ν → 𝓞 (cmCompositum F d)) [IsNoetherianRing 𝓡] :
    Nonempty (CarayolWordBaseMid L hR_alg ν gen eig S_words c_w I_b a_b h_b cM) := by
  classical
  let _ := pkg.hfinJ; let _ := pkg.hModI
  obtain ⟨C⟩ := exists_carayolWordBaseCover hF2 L hR_alg ν hK_open hNeat hα_unit
    hM_lev hlev_base hlev_extra gen gen_dat hJ_eq hlegs_eq S_words I_b h_b hh_b_int
  let _ : C.N_big.Normal := C.hN_norm
  let _ : Finite (𝒦 ⧸ C.N_big) := C.finN
  let _ : ∀ g, Fintype (CarayolIntGenIdx (gen g)) := fun g ↦ Fintype.ofFinite _
  let _ : ∀ w : List σ, Fintype (CarayolIntWordIdx gen w) := fun w ↦ Fintype.ofFinite _
  let I_b_sub := { i : ι_b // i ∈ I_b }
  let u_g_cast (g : σ) (j : CarayolIntGenIdx (gen g)) :
      (gen_dat g).W_g ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
    (gen_dat g).u_g ((hJ_eq g).symm ▸ j)
  let u_unsh (i : I_b_sub) (w : { u : List σ // u ∈ C.S_pref }) (p : CarayolIntWordIdx gen w.1) :
      C.W' ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
    carayolWordUnshMapPref gen (C.u_base i) u_g_cast C.h_pref (fun p' ↦ C.q_map (i, p')) w.1 w.2 p
  have hu_unsh_pt (i : I_b_sub) (w : { u : List σ // u ∈ C.S_pref }) (p : CarayolIntWordIdx gen w.1)
      (pt : CarayolSimilModuliPoint F D d ν) :
      C.point pt ≫ u_unsh i w p = L.datumPt hR_alg ν (pt.act (h_b i.1 * carayolIntWordElem gen w.1 p)) := by
    rcases w with ⟨w, hw⟩
    induction w using List.reverseRecOn with
    | nil =>
      simp only [u_unsh, carayolWordUnshMapPref, List.reverseRecOn_nil, carayolIntWordElem, mul_one]
      exact C.hu_base i pt
    | append_singleton u g _ =>
      simp only [u_unsh, carayolWordUnshMapPref, List.reverseRecOn_concat, ← Category.assoc]
      rw [C.hq_map, Category.assoc]; dsimp only [u_g_cast]
      rw [(gen_dat g).hu_g, CarayolSimilModuliPoint.act_mul, hlegs_eq g, mul_assoc, ← carayolIntWordElem_append]
  let m_Ks := carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM
  let I₀ := I_b_sub × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1
  let u : I₀ → (C.W' ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) :=
    fun q ↦ u_unsh q.1 ⟨q.2.1.1, C.h_in_pref q.2.1.2⟩ q.2.2 ≫ m_Ks
  have hu_pt (q : I₀) (pt : CarayolSimilModuliPoint F D d ν) :
      C.point pt ≫ u q = L.datumPt hR_alg ν ((pt.act (h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2)).actCM τ₀ 1 cM) := by
    dsimp only [u]; rw [← Category.assoc, hu_unsh_pt, L.datumPt_actCM]
  let β_b : I_b_sub →₀ ℂ := ∑ i : I_b_sub, Finsupp.single i (a_b i.1)
  let β_L : List σ → I₀ →₀ ℂ := fun w ↦
    if hw : w ∈ S_words then
      ∑ i : I_b_sub, ∑ p : CarayolIntWordIdx gen w, Finsupp.single (i, ⟨⟨w, hw⟩, p⟩) (a_b i.1)
    else 0
  let β : I₀ →₀ ℂ := ∑ w ∈ S_words, c_w w • β_L w
  obtain ⟨hβ_L_val, hβ_val, hβ_b_val⟩ := carayolWord_beta_evals (Idx := CarayolIntWordIdx gen) S_words c_w I_b a_b
  have hT_cast (n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1)) (g : σ) :
      IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n.1 (gen_dat g).π_g (u_g_cast g) (eig.T n g) := by
    have hT := (gen_dat g).hT_op n.1; rw [hT_eq n g] at hT
    unfold IsCorrespondenceOperator at hT ⊢
    rw [hT]
    refine Fintype.sum_equiv (Equiv.cast (hJ_eq g)) _ _ fun j ↦ ?_
    dsimp only [u_g_cast]; rw [Equiv.cast_apply, eqRec_eq_cast, cast_cast, cast_eq]
  have hpull_pf : ∀ (n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1)) (L_w : List σ), L_w ∈ S_words →
      ∀ {M_ab : Type 2} [AddCommGroup M_ab] [Module ℂ M_ab]
        (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n.1).obj
          (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)) →ₗ[ℚ_[ℓ]]
          (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n.1).obj (.op C.W')) →+ M_ab),
        (∑ q ∈ (β_L L_w).support, β_L L_w q •
          Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n.1).map (u q).op).hom) =
        ∑ i ∈ β_b.support, β_b i •
          Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n.1).map (C.u_base i ≫ m_Ks).op).hom ∘ₗ
            (L_w.map (eig.T n)).prod) := fun n L_w hLw _ _ _ Ψ ↦
    carayolWord_hpull_sum (Idx := CarayolIntWordIdx gen) S_words I_b a_b C.u_base m_Ks
      (fun i w p ↦ u_unsh i ⟨w.1, C.h_in_pref w.2⟩ p) u (fun _ ↦ rfl) n.1 (eig.T n)
      (fun g ↦ by rw [← hT_eq n g]; exact carayolWordGen_comm_mulMap hF2 L hR_alg ν hK_open hNeat hα_unit (gen_dat g) n.1 cM)
      (fun i L_w' hLw' Φ ↦ carayolWord_hpull_pref gen (C.u_base i) (fun g ↦ (gen_dat g).π_g) u_g_cast C.h_pref
        (fun p' ↦ C.q_map (i, p'))
        (fun u' g hw' p' ↦ C.hsep.hom_ext fun pt ↦ by
          rw [← Category.assoc, C.hq_map, Category.assoc, (gen_dat g).hπ_g]
          exact (hu_unsh_pt i ⟨u', (C.h_pref hw').2⟩ p' pt).symm)
        n.1 (eig.T n) (hT_cast n) L_w' (C.h_in_pref hLw') Φ)
      L_w hLw β_b β_L (hβ_L_val L_w hLw) hβ_b_val Ψ
  let I_in : CarayolKugaSatoGaloisInput L.G_Y ν eig S_words c_w :=
    { W' := C.W', hprop := C.hprop, hred := C.hred, hproj := C.hproj
      Δ := FiniteGrp.of (𝒦 ⧸ C.N_big), deck := C.deck, π₀ := C.π₀, hG := C.hG
      I₀ := I₀, u := u, β := β, c_leg := C.π₀
      J_b := I_b_sub, u_b := fun i ↦ C.u_base i ≫ m_Ks, β_b := β_b, β_L := β_L, hβ := rfl
      hpull := fun n L_w hLw _ _ _ Ψ ↦ hpull_pf n L_w hLw Ψ }
  exact ⟨{
    M_big := C.M_big, hM_big := C.hM_big, N_big := C.N_big, hN_big_eq := C.hN_big_eq, finN := C.finN
    I_in := I_in
    hI₀ := rfl, point := C.point, pt_surj := C.pt_surj, pt_eq_iff := C.pt_eq_iff
    hc := C.hπ₀, hu := hu_pt, hconj := fun q _ n hn ↦ by convert C.hconj q n hn using 1
    hβ := hβ_val, hhol := C.hhol }⟩

end WordCoverMid

end Lib.HilbertGalois.Carayol
