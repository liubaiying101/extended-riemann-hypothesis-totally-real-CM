module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverCurve
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat
public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux
public import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Mathlib.Algebra.Order.Star.Int

/-!
# Matched Level Cover Bundle Definition (`CarayolMatchedLevelBundle`)

Defines `CarayolMatchedLevelBundle`, packaging `Q, b, χ_base, pkg, w₁, K₀, α_lev, s, a, L, M_lev,
S_most, Good_E` with exact level equality `carayolExtraLevelStab = carayolProIwahoriLevel w₁ φ₁ K₀`,
together with downward-closure `carayolGPrimeNeatLevel_mono` and `carayol_finPlace_exists_uniformizer_pow`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Downward-closure of `CarayolGPrimeNeatLevel` along subgroup inclusion. -/
def carayolGPrimeNeatLevel_mono {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K₁ K₂ : Subgroup (carayolSimilAdelic D d)} (hK : K₁ ≤ K₂)
    (h : CarayolGPrimeNeatLevel D 𝒪 d K₂) : CarayolGPrimeNeatLevel D 𝒪 d K₁ where
  p_neat := h.p_neat
  hp_prime := h.hp_prime
  hp_deg := h.hp_deg
  hp_5 := h.hp_5
  hp_tor := h.hp_tor
  hK_scale := fun k hk ↦ h.hK_scale k (hK hk)
  hK_order := fun k hk ↦ h.hK_order k (hK hk)
  hK_fac := fun k hk ↦ h.hK_fac k (hK hk)
  hK_congr_p := fun k hk ↦ h.hK_congr_p k (hK hk)

/-- Any nonzero natural number `M` is locally divisible by some positive power of `New.uniformizer w`. -/
lemma exists_pos_pow_uniformizer_div_nat_mem {E : Type} [Field E] [NumberField E]
    (w : New.FinPlace E) {M : ℕ} (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ ((New.uniformizer w).val ^ m) / (M : New.LocField w) ∈ New.LocInt w := by
  have hv_M_ne : Valued.v (M : New.LocField w) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hM.ne')
  obtain ⟨kM, hkM⟩ := WithZero.ne_zero_iff_exists.mp hv_M_ne
  let b : ℤ := Multiplicative.toAdd kM
  let m : ℕ := (-b).toNat + 1
  refine ⟨m, Nat.succ_pos _, New.mem_LocInt.mpr ?_⟩
  rw [map_div₀, map_pow, New.v_uniformizer, ← hkM]
  change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ m / WithZero.coe kM ≤ 1
  rw [← WithZero.coe_pow]
  have hle : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ) ^ m) : WithZero (Multiplicative ℤ)) ≤ WithZero.coe kM := by
    rw [← ofAdd_nsmul]; refine WithZero.coe_le_coe.mpr ?_
    change ((m : ℕ) : ℤ) * (-1) ≤ b
    have hb_le : -b ≤ ((-b).toNat : ℤ) := by omega
    dsimp only [m]; push_cast; linarith
  exact (div_le_one₀ (WithZero.zero_lt_coe kM)).mpr hle

/-- Openness of an overgroup of an open subgroup in `carayolSimilAdelic D d`. -/
lemma isOpen_subgroup_of_le {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K₁ K₂ : Subgroup (carayolSimilAdelic D d)}
    (hopen : IsOpen (K₁ : Set (carayolSimilAdelic D d))) (hle : K₁ ≤ K₂) :
    IsOpen (K₂ : Set (carayolSimilAdelic D d)) := by
  have _ : ContinuousMul (carayolAdelicAlg D (cmCompositum F d)) :=
    ⟨continuous_carayolAdelicAlg_mul D (cmCompositum F d)⟩
  have hcont_mul (k : carayolSimilAdelic D d) : Continuous fun x : carayolSimilAdelic D d ↦ k⁻¹ * x :=
    Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨continuous_const.mul (Units.continuous_iff.mp continuous_subtypeVal).1,
       (Units.continuous_iff.mp continuous_subtypeVal).2.mul continuous_const⟩) _
  refine isOpen_iff_forall_mem_open.mpr fun k hk ↦ ⟨(fun x ↦ k⁻¹ * x) ⁻¹' K₁, fun x hx ↦ ?_,
    hopen.preimage (hcont_mul k), by simp⟩
  have hmul : k * (k⁻¹ * x) = x := mul_inv_cancel_left k x
  rw [← hmul]; exact K₂.mul_mem hk (hle hx)

/-- **Matched level-cover bundle** carrying all geometric and arithmetic data needed to assemble
`CarayolGeomCoverBundle` at exact level `𝒦 = carayolProIwahoriLevel w₁ φ₁ K₀`. -/
structure CarayolMatchedLevelBundle (ℓ d : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (𝒪' : D.QuatOrder) (K'' : Subgroup D.QuatAdelic)
    (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (S' : Finset (New.FinPlace F)) (f_D' : IndefQuatFn D τ₀ w) (ω_D : New.AlgHeckeChar F)
    (opt : Option (New.FinPlace (cmCompositum F d))) where
  Q : Finset ℕ
  h2Q : 2 ∈ Q
  hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1
  b : ℕ → ℤ
  χ_base : New.AlgHeckeChar (cmCompositum F d)
  hχ_cm : ∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ
  hχ_conj : ∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ
  hχ_ω : ∀ a : (New.𝔸f F)ˣ,
    χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D.val.1 a
  hext : carayolSimilExtend f_D' χ_base.val.1 ≠ 0
  pkg : CarayolConcreteBasePkg hindef 𝒪' d Q S'
  hpkg_b : pkg.b = b
  hα_unit : ∀ wE : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ wE.asIdeal) →
    carayolEvalAtE D _ wE (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪' d wE ∧
    carayolEvalAtE D _ wE (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪' d wE
  w₁ : New.FinPlace (cmCompositum F d)
  hw₁ : star w₁ ≠ w₁
  hw₁_sp : D.IsSplitAtFinPlace (w₁.below F)
  hw₁_S' : w₁.below F ∉ S'
  K₀ : Subgroup (carayolSimilAdelic D d)
  hK₀o : IsOpen (K₀ : Set (carayolSimilAdelic D d))
  hK₀_neat : CarayolGPrimeNeatLevel D 𝒪' d K₀
  hK₀_iw : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
    M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d
        ⟨D.singleQuatUnit (w₁.below F) (Units.map (φ' (w₁.below F) hw₁_sp).symm.toMonoidHom M), hdet⟩ ∈ K₀
  hK₀_fac : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
    e_u ∈ New.idelesUnitOff ∅ ∧
    u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
      carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
    χ_base.val.1 e_u = 1 ∧ q_u ∈ carayolDualLevel D K'' ω_D.val.1 ∧
    Valued.v (e_u.val w₁ - 1) < 1
  α_lev : 𝓞 (cmCompositum F d)
  hα_ne : α_lev ≠ 0
  s : ℕ
  a : Fin s → carayolAdelicAlg D (cmCompositum F d)
  hw_lev : ∃ wE, CarayolGoodPlace D d S' pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) wE ∧
    carayolLieDet (F := F) α_lev ∉ wE.asIdeal
  L : CarayolLevelCoverDatum pkg α_lev s a hw_lev
  hK_eq : carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a =
    carayolProIwahoriLevel w₁ (φ' (w₁.below F) hw₁_sp) K₀
  hK_open : IsOpen (carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
    (pkg.r ^ pkg.i_cut) s a : Set (carayolSimilAdelic D d))
  hK_neat : CarayolGPrimeNeatLevel D 𝒪' d (carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b
    (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a)
  M_lev : ℕ
  hM_lev : 0 < M_lev
  hlev_base : ∀ l ∈ carayolAdelicDualLat' 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
    (pkg.r ^ pkg.i_cut), M_lev • l ∈ carayolSelfDualAdelicLat 𝒪' d pkg.P_pel.α Q pkg.b
  hlev_extra : ∀ j : Fin s, M_lev • a j ∈ carayolSelfDualAdelicLat 𝒪' d pkg.P_pel.α Q pkg.b
  S_most : Finset (New.FinPlace F)
  Good_E : Set (New.FinPlace (cmCompositum F d))
  hS_most_le : S' ⊆ S_most
  hS_most_ram : ∀ v : New.FinPlace F, v ∈ D.ramFinPlaces → v ∈ S_most
  hGood_most : ∀ wE : New.FinPlace (cmCompositum F d), D.IsSplitAtFinPlace (wE.below F) →
    wE.below F ∉ S_most → (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal → HasSiblingPlace (wE.below F) →
    New.chiK d (wE.below F).q.minFac = 1 → star wE ≠ wE → wE.q = (wE.below F).q → wE ∈ Good_E
  hopt_mem : ∀ w_t, opt = some w_t → w_t ∈ Good_E
  hGood_props : ∀ wE ∈ Good_E,
    D.IsSplitAtFinPlace (wE.below F) ∧ wE.below F ∉ S' ∧ wE.below F ≠ w₁.below F ∧
    (hK₀_neat.p_neat : 𝓞 F) ∉ (wE.below F).asIdeal ∧ star wE ≠ wE ∧
    wE.q = (wE.below F).q ∧ HasSiblingPlace (wE.below F) ∧
    New.chiK d (wE.below F).q.minFac = 1 ∧
    New.CharUnramifiedAt χ_base.val.1 (star wE) ∧
    New.CharUnramifiedAt (carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)).val.1 wE
  hχ_sheet : ∀ wE ∈ Good_E, ∀ (p f : ℕ) (_hp : p.Prime) (b' : ℤ),
    (wE.below F).q = p ^ f →
    (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b' : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b' : 𝓞 (cmCompositum F d))) →
    IsCoprime (carayolHalfInt F d - (b' : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b' : 𝓞 (cmCompositum F d))) →
    carayolHalfInt F d - (b' : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal →
    ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b', New.CharUnramifiedAt χ_base.val.1 w'
  hK₀_split : ∀ wE ∈ Good_E, ∃ (hstar : star wE ≠ wE)
    (φ_v : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F))),
    IsMaximalCompactAt D K'' (wE.below F) φ_v ∧
    ∀ M ∈ New.localIntGL (Fin 2) (wE.below F),
      carayolSplitUnitElem wE hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀
  hu₀_w1 : New.inducedPrime (p := ℓ) τ₀.embedding ≠ w₁.below F
  hu₀_p : (hK₀_neat.p_neat : 𝓞 F) ∉ (New.inducedPrime (p := ℓ) τ₀.embedding).asIdeal
  hw0_good : CarayolGoodPlace D d S' pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
      (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) ∧
    carayolLieDet (F := F) α_lev ∉ (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)).asIdeal
  hGood_R : ∀ wE ∈ Good_E,
    CarayolGoodPlace D d S' pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) wE ∧
    carayolLieDet (F := F) α_lev ∉ wE.asIdeal ∧
    wE ∉ carayolSplitNegHalf (F := F) d Q pkg.b
  hGood_K_in_out : ∀ wE ∈ Good_E,
    (∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ wE → w' ≠ star wE →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val = carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) wE u.val.val ∈ localCarayolOrder 𝒪' d wE →
      carayolEvalAtE D (cmCompositum F d) wE (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d wE →
      u ∈ carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a) ∧
    (∀ k ∈ carayolExtraLevelStab 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a,
      carayolEvalAtE D (cmCompositum F d) wE k.val.val ∈ localCarayolOrder 𝒪' d wE ∧
      carayolEvalAtE D (cmCompositum F d) wE (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪' d wE)

end Lib.HilbertGalois.Carayol
