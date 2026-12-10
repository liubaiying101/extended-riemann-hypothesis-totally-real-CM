module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChart
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisWordAux
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoWoodsHoleReal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSumMatch
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHol
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisNeat
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseHelpers
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseMid

/-!
# Base-Shifted Prefix-Order Word-Level Kuga–Sato Galois Covers

Proves `carayolLevelCover_wordGaloisCover_withBase`, constructing `I : CarayolKugaSatoGaloisInput`
and `C : CarayolOrbitCover` (from `CarayolKugaSatoFiberSum`) from `exists_carayolWordBaseMid`,
matching ALL 11 fields of `CarayolGeomCoverBundle.wordCover` on the nose.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WordCoverWithBase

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

/-- **Base-shifted prefix-order word Galois cover**: builds `I : CarayolKugaSatoGaloisInput` and
`C : CarayolOrbitCover` (from `CarayolKugaSatoFiberSum`) matching ALL 11 conditions of
`CarayolGeomCoverBundle.wordCover` at level `𝒦`. -/
theorem carayolLevelCover_wordGaloisCover_withBase {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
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
    (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
    let h_pk := fun q : { i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1 ↦
      h_b q.1.1 * carayolIntWordElem gen q.2.1.1 q.2.2
    ∃ (I : CarayolKugaSatoGaloisInput L.G_Y ν eig S_words c_w)
      (hI₀ : I.I₀ = ({ i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, CarayolIntWordIdx gen w.1))
      (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
        UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
        (New.specOver 𝓡 ℂ ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) ν)
      (_hfin : Finite (C.K' ⧸ C.N.subgroupOf C.K')),
      C.K' = 𝒦 ∧
      (∀ γ, C.ι γ = carayolSimilRatPosToAdelic γ) ∧
      (∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z) ∧
      (∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v) ∧
      (∀ g z, C.Λ g z = (carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b g z).toAddSubgroup) ∧
      (∀ x, (C.pt x).down ≫ I.c_leg = C.dat x) ∧
      (∀ q x, (C.pt x).down ≫ I.u q = C.dat (x.1, x.2.1 * h_pk (hI₀ ▸ q),
        fun i ↦ carayolCMActionLin τ₀ d x.1 (2 * cM i) (x.2.2 i))) ∧
      (∀ q ∈ I.β.support, ∀ n ∈ C.N, (h_pk (hI₀ ▸ q))⁻¹ * n * h_pk (hI₀ ▸ q) ∈ 𝒦) ∧
      (∀ q, I.β q = a_b (hI₀ ▸ q).1.1 * c_w (hI₀ ▸ q).2.1.1) ∧
      (∀ g (z₀ : UpperHalfPlane) m₀,
        New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀)) ∧
      (∀ g (z₀ : UpperHalfPlane) m₀, New.IsHolomorphicImmersionAt
        (fun p ↦ (carayolModuliChart C g z₀ p ≫ I.c_leg).left) ((z₀ : ℂ), m₀)) := by
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  obtain ⟨B⟩ := exists_carayolWordBaseMid hF2 L hR_alg ν hK_open hNeat hα_unit
    hM_lev hlev_base hlev_extra gen eig gen_dat hJ_eq hlegs_eq hT_eq S_words c_w I_b a_b h_b hh_b_int cM
  let N_sub : Subgroup (carayolSimilAdelic D d) := B.N_big.map (𝒦).subtype
  have hN_le : N_sub ≤ 𝒦 := by rintro _ ⟨k, -, rfl⟩; exact k.2
  have hN_sg : N_sub.subgroupOf 𝒦 = B.N_big := Subgroup.comap_map_eq_self_of_injective (𝒦).subtype_injective B.N_big
  have hfin_N : Finite (𝒦 ⧸ N_sub.subgroupOf 𝒦) := hN_sg.symm ▸ B.finN
  let mkPt (f : New.specOver 𝓡 ℂ ⟶ B.I_in.W') : New.Variety.PointsIn B.I_in.W' (CommAlgCat.of ℂ ℂ) := ⟨f⟩
  have hmk_inj : Function.Injective mkPt :=
    fun _ _ h ↦ congrArg (fun p : New.Variety.PointsIn B.I_in.W' (CommAlgCat.of ℂ ℂ) ↦ p.down) h
  have hpt_eq_pf (a b : UpperHalfPlane × carayolSimilAdelic D d × (Fin ν → carayolTangentSpace F)) :
      mkPt (B.point ⟨a.1, a.2.1, a.2.2⟩) = mkPt (B.point ⟨b.1, b.2.1, b.2.2⟩) ↔
      ∃ γ : carayolSimilRatPos D d, ∃ n ∈ N_sub,
        carayolSimilActUHP τ₀ hindef.1 γ a.1 = b.1 ∧
        carayolSimilRatPosToAdelic γ * a.2.1 * n = b.2.1 ∧
        ∀ i, b.2.2 i - carayolCanonRightMul hindef hindef.1 d γ a.1 (a.2.2 i) ∈
          (carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b b.2.1 b.1).toAddSubgroup := by
    rw [hmk_inj.eq_iff, B.pt_eq_iff, L.deepDatumPt_eq_iff hR_alg ν B.hM_big]
    exact ⟨fun ⟨γ, n, hz, hg, hm⟩ ↦ ⟨γ, n.1.1, ⟨n.1, B.hN_big_eq.symm ▸ n.2, rfl⟩, hz, hg, hm⟩,
      fun ⟨γ, _, ⟨k, hk, rfl⟩, hz, hg, hm⟩ ↦ ⟨γ, ⟨k, B.hN_big_eq ▸ hk⟩, hz, hg, hm⟩⟩
  let C_orb : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d)
      UpperHalfPlane (carayolTangentSpace F) (New.Variety.PointsIn B.I_in.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver 𝓡 ℂ ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) ν :=
    { ι := carayolSimilRatPosToAdelic, act := carayolSimilActUHP τ₀ hindef.1
      act_one := carayolSimilActUHP_one τ₀ hindef.1 d, act_mul := carayolSimilActUHP_mul τ₀ hindef.1
      K' := 𝒦, N := N_sub, N_le := hN_le
      Λ := fun g z ↦ (carayolCanonPeriodLattice hindef 𝒪 d pkg.P_pel.α Q pkg.b g z).toAddSubgroup
      ρ := fun γ z ↦ (carayolCanonRightMul hindef hindef.1 d γ z).toLinearMap.toAddMonoidHom
      ρ_one := carayolCanonRightMul_one hindef hindef.1 d
      Λ_K := fun g z k hk ↦ carayolWord_canonPeriodLattice_mul_K hindef g z hk
      pt := fun x ↦ mkPt (B.point ⟨x.1, x.2.1, x.2.2⟩)
      pt_surj := fun ⟨y⟩ ↦ let ⟨⟨z, g, m⟩, hp⟩ := B.pt_surj y; ⟨(z, g, m), congrArg mkPt hp⟩
      pt_eq_iff := hpt_eq_pf
      dat := fun x ↦ L.datumPt hR_alg ν ⟨x.1, x.2.1, x.2.2⟩
      dat_eq_iff := fun a b ↦ L.datumPt_triple_eq_iff hR_alg a b
      free := carayol_free_of_neatLevel hindef 𝒪 hNeat }
  refine ⟨B.I_in, B.hI₀, C_orb, hfin_N, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun x ↦ B.hc ⟨x.1, x.2.1, x.2.2⟩, fun q x ↦ ?_,
    fun q hq n ⟨k, hk, hkn⟩ ↦ hkn ▸ B.hconj q hq k hk, B.hβ,
    fun g z₀ m₀ ↦ ?_, fun g z₀ m₀ ↦ ?_⟩
  · have h := B.hu q ⟨x.1, x.2.1, x.2.2⟩
    simp only [CarayolSimilModuliPoint.act, CarayolSimilModuliPoint.actCM,
      CarayolSimilModuliPoint.actMarked, mul_one] at h
    exact h
  · have heq : (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦ (carayolModuliChart C_orb g z₀ p).left) =
        fun p ↦ if hw : 0 < p.1.im then (B.point ⟨⟨p.1, hw⟩, g, p.2⟩).left
          else (B.point ⟨z₀, g, p.2⟩).left := funext fun p ↦ by
      by_cases hw : 0 < p.1.im <;> simp only [carayolModuliChart, C_orb, mkPt, hw, ↓reduceDIte]
    rw [heq]; exact B.hhol g z₀ m₀
  · have heq : (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦ (carayolModuliChart C_orb g z₀ p ≫ B.I_in.c_leg).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g, p.2⟩).left
          else (L.datumPt hR_alg ν ⟨z₀, g, p.2⟩).left := funext fun p ↦ by
      by_cases hw : 0 < p.1.im <;> simp only [carayolModuliChart, C_orb, mkPt, hw, ↓reduceDIte]
      · exact congrArg CommaMorphism.left (B.hc ⟨⟨p.1, hw⟩, g, p.2⟩)
      · exact congrArg CommaMorphism.left (B.hc ⟨z₀, g, p.2⟩)
    rw [heq]; exact carayolLevelCover_datumPt_isHolomorphicImmersionAt L hR_alg ν g z₀ m₀

end WordCoverWithBase

end Lib.HilbertGalois.Carayol
