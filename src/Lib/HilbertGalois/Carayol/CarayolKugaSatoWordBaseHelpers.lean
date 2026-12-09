module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisWordAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSplit

/-!
# Helpers for Base-Shifted Prefix-Order Word-Level Kuga–Sato Galois Covers

Provides arithmetic, lattice invariance, leg-core containment, prefix-list, word-bound, and
`Finsupp` weight helpers used by `carayolLevelCover_wordGaloisCover_withBase`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WordCoverBaseHelpers

omit [NumberField.IsTotallyReal F] in
lemma carayolWord_order_nsmul_mul {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] {m₁ m₂ : ℕ} {x y : carayolAdelicAlg D (cmCompositum F d)}
    (hx : m₁ • x ∈ adelicCarayolOrder 𝒪 d) (hy : m₂ • y ∈ adelicCarayolOrder 𝒪 d) :
    (m₁ * m₂ : ℕ) • (x * y) ∈ adelicCarayolOrder 𝒪 d := by
  have heq : (m₁ * m₂ : ℕ) • (x * y) = (m₁ • x) * (m₂ • y) := carayolAdelicAlg_ext fun w ↦ by
    simp only [nsmul_eq_mul, RingHom.map_mul, map_natCast, Nat.cast_mul, mul_assoc]
    rw [← mul_assoc (m₂ : carayolLocalAlg D (cmCompositum F d) w), (Nat.cast_commute m₂ _).eq, mul_assoc]
  rw [heq]; exact (adelicCarayolOrder 𝒪 d).mul_mem hx hy

lemma carayolWord_legCore_base_and_gen {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)}
    {I_b_sub I_deep : Type} {N_big : Subgroup K} [N_big.Normal]
    (h_b_sub : I_b_sub → carayolSimilAdelic D d)
    (γ₀_d : I_deep → carayolSimilAdelic D d) (N_g : I_deep → Subgroup K)
    (I_g : I_deep → Type) (legs : ∀ p, I_g p → carayolSimilAdelic D d)
    (hb_core : N_big ≤ carayolLegCore K h_b_sub)
    (hm_g : ∀ p, ∀ m ∈ N_big, ∃ hmem : (γ₀_d p)⁻¹ * m.1 * γ₀_d p ∈ K,
      (⟨(γ₀_d p)⁻¹ * m.1 * γ₀_d p, hmem⟩ : K) ∈ N_g p)
    (hN_le : ∀ p, N_g p ≤ carayolLegCore K (legs p))
    (γ₀_leg : (I_b_sub ⊕ Σ p : I_deep, (K ⧸ N_g p) × I_g p) → carayolSimilAdelic D d)
    (hγ : γ₀_leg = Sum.elim h_b_sub (fun l ↦ γ₀_d l.1 * (l.2.1.out.1 * legs l.1 l.2.2))) :
    N_big ≤ carayolLegCore K γ₀_leg := by
  subst hγ; intro n hn q l
  cases l with
  | inl i => exact hb_core hn q i
  | inr l =>
    obtain ⟨hmem, hm⟩ := hm_g l.1 _ (‹N_big.Normal›.conj_mem n hn q⁻¹)
    have hc := hN_le l.1 hm l.2.1.out l.2.2
    have hq_val : (q⁻¹ * n * (q⁻¹)⁻¹).1 = q.1⁻¹ * n.1 * q.1 := by
      rw [inv_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    have heq : (l.2.1.out.1 * legs l.1 l.2.2)⁻¹ * (⟨_, hmem⟩ : K).1 * (l.2.1.out.1 * legs l.1 l.2.2) =
        (q.1 * (γ₀_d l.1 * (l.2.1.out.1 * legs l.1 l.2.2)))⁻¹ * n.1 *
          (q.1 * (γ₀_d l.1 * (l.2.1.out.1 * legs l.1 l.2.2))) := by
      dsimp only; rw [hq_val]; simp only [_root_.mul_inv_rev, mul_assoc]
    rwa [heq] at hc

lemma carayolWord_canonPeriodLattice_mul_K {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b : ℕ → ℤ}
    {N₁ m_b s : ℕ} {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    {k : carayolSimilAdelic D d} (hk : k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a) :
    (carayolCanonPeriodLattice hindef 𝒪 d α Q b (g * k) z).toAddSubgroup =
      (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z).toAddSubgroup := by
  have h_eq : carayolSelfDualFrameLat (𝒪 := 𝒪) (d := d) (α := α) Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) (g * k)).x =
      carayolSelfDualFrameLat (𝒪 := 𝒪) (d := d) (α := α) Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x := by
    ext u
    change carayolDiagEmbE D (cmCompositum F d) u *
        ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * k).1).val ∈
          carayolSelfDualAdelicLat 𝒪 d α Q b ↔
      carayolDiagEmbE D (cmCompositum F d) u *
        ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.1).val ∈
          carayolSelfDualAdelicLat 𝒪 d α Q b
    have hmul : ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * (g * k).1).val =
        ((carayolSignedFrameOne hindef d (Classical.choice hindef.1)).x * g.1).val * k.val.val := by
      simp [mul_assoc]
    rw [hmul, ← mul_assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ (hk.1.2.1 _ h).1⟩
    have h2 := (hk.1.2.1 _ h).2
    have hki : k.val.val * (k.val⁻¹ : carayolAdelicUnits D (cmCompositum F d)).val = 1 := k.val.val_inv
    rwa [mul_assoc, hki, mul_one] at h2
  dsimp only [carayolCanonPeriodLattice]; rw [h_eq]

lemma carayolWord_mem_inits_iff {α : Type*} {u w : List α} :
    u ∈ w.inits ↔ u <+: w := by
  induction w generalizing u with
  | nil => simp [List.inits]
  | cons a t ih =>
    simp only [List.inits, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact List.nil_prefix
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih.mp hv⟩
    · intro h
      cases u with
      | nil => exact Or.inl rfl
      | cons b v =>
        obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp h
        exact Or.inr ⟨v, ih.mpr hpre, rfl⟩

/-- Recursive product bound for a generator word `w`. -/
def carayolWordBaseBound {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    {ℓ : ℕ} [New.ThePrime ℓ]
    {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra (cmCompositum F d) ℂ]
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    {hR_alg : algebraMap _ ℂ = (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom}
    {ν : ℕ} [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {σ : Type} (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ) : List σ → ℕ
  | [] => 1
  | g :: t => (gen_dat g).M_γ * carayolWordBaseBound gen_dat t

lemma carayolWordBaseBound_pos {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    {ℓ : ℕ} [New.ThePrime ℓ]
    {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra (cmCompositum F d) ℂ]
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    {hR_alg : algebraMap _ ℂ = (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom}
    {ν : ℕ} [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {σ : Type} (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ) (w : List σ) :
    0 < carayolWordBaseBound gen_dat w := by
  induction w with
  | nil => exact one_pos
  | cons g t ih => exact Nat.mul_pos (gen_dat g).hM_γ ih

lemma carayolWord_props {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    {ℓ : ℕ} [New.ThePrime ℓ]
    {L : CarayolLevelCoverDatum pkg α_lev s a hw_lev}
    [Algebra (cmCompositum F d) ℂ]
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    {hR_alg : algebraMap _ ℂ = (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val.toRingHom}
    {ν : ℕ} [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    (gen_dat : σ → CarayolWordGenDatum L hR_alg ν ℓ)
    (hJ_eq : ∀ g, (gen_dat g).J_g = CarayolIntGenIdx (gen g))
    (hlegs_eq : ∀ g (j : CarayolIntGenIdx (gen g)),
      (gen_dat g).legs ((gen_dat g).idx ((hJ_eq g).symm ▸ j)) = carayolIntGenElem (gen g) j)
    (w : List σ) (p : CarayolIntWordIdx gen w) :
    (∀ u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b,
      u * (carayolIntWordElem gen w p).val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) ∧
    (∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal (carayolIntWordElem gen w p) = (μ : ℚ)) ∧
    carayolWordBaseBound gen_dat w • (carayolIntWordElem gen w p).val.val ∈ adelicCarayolOrder 𝒪 d ∧
    carayolWordBaseBound gen_dat w • ((carayolIntWordElem gen w p)⁻¹ : carayolSimilAdelic D d).val.val ∈
      adelicCarayolOrder 𝒪 d := by
  induction w with
  | nil =>
    refine ⟨fun u hu ↦ by rw [show (carayolIntWordElem gen [] p).val.val = 1 from rfl, mul_one]; exact hu,
      ⟨1, one_pos, by rw [Nat.cast_one]; exact carayolSimil_scaleVal_one (D := D) (d := d)⟩,
      by simp [carayolWordBaseBound, carayolIntWordElem], by simp [carayolWordBaseBound, carayolIntWordElem]⟩
  | cons g t ih =>
    rcases p with ⟨j, p'⟩
    obtain ⟨hs, ⟨μ₂, hμ₂, hsc₂⟩, ho₂, hi₂⟩ := ih p'
    let j_dat := (gen_dat g).idx ((hJ_eq g).symm ▸ j)
    have hleg_g : (gen_dat g).legs j_dat = carayolIntGenElem (gen g) j := hlegs_eq g j
    obtain ⟨μ₁, hμ₁, hsc₁⟩ := (gen_dat g).legs_scale j_dat
    rw [hleg_g] at hsc₁
    have hstab_g : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b,
        u * (carayolIntGenElem (gen g) j).val.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b := by
      intro u hu; have h := (gen_dat g).legs_stab j_dat u hu; rwa [hleg_g] at h
    have hmem_g : (gen_dat g).M_γ • (carayolIntGenElem (gen g) j).val.val ∈ adelicCarayolOrder 𝒪 d := by
      have h := (gen_dat g).legs_mem_order ((hJ_eq g).symm ▸ j); rwa [hleg_g] at h
    have hinv_g : (gen_dat g).M_γ • ((carayolIntGenElem (gen g) j)⁻¹ : carayolSimilAdelic D d).val.val ∈
        adelicCarayolOrder 𝒪 d := by
      have h := (gen_dat g).legs_inv_ann ((hJ_eq g).symm ▸ j); rwa [hleg_g] at h
    refine ⟨fun u hu ↦ ?_, ⟨μ₁ * μ₂, Nat.mul_pos hμ₁ hμ₂, ?_⟩, ?_, ?_⟩
    · have heq : u * (carayolIntWordElem gen (g :: t) (j, p')).val.val =
          (u * (carayolIntGenElem (gen g) j).val.val) * (carayolIntWordElem gen t p').val.val :=
        (mul_assoc _ _ _).symm
      rw [heq]; exact hs _ (hstab_g u hu)
    · change carayolSimilScaleVal (carayolIntGenElem (gen g) j * carayolIntWordElem gen t p') = _
      rw [carayolSimilScaleVal_mul, hsc₁, hsc₂, Nat.cast_mul]
    · exact carayolWord_order_nsmul_mul hmem_g ho₂
    · have hinv : ((carayolIntWordElem gen (g :: t) (j, p'))⁻¹ : carayolSimilAdelic D d).val.val =
          ((carayolIntWordElem gen t p')⁻¹ : carayolSimilAdelic D d).val.val *
            ((carayolIntGenElem (gen g) j)⁻¹ : carayolSimilAdelic D d).val.val := by
        change ((carayolIntGenElem (gen g) j * carayolIntWordElem gen t p')⁻¹ : carayolSimilAdelic D d).val.val = _
        rw [_root_.mul_inv_rev]; rfl
      rw [hinv, show carayolWordBaseBound gen_dat (g :: t) = carayolWordBaseBound gen_dat t * (gen_dat g).M_γ from mul_comm _ _]
      exact carayolWord_order_nsmul_mul hi₂ hinv_g

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolWord_beta_evals {σ : Type} {ι_b : Type} {Idx : List σ → Type}
    [∀ w, Fintype (Idx w)] (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    (I_b : Finset ι_b) (a_b : ι_b → ℂ) :
    let I_b_sub := { i : ι_b // i ∈ I_b }
    let I₀ := I_b_sub × Σ w : { u : List σ // u ∈ S_words }, Idx w.1
    let β_b : I_b_sub →₀ ℂ := ∑ i : I_b_sub, Finsupp.single i (a_b i.1)
    let β_L : List σ → I₀ →₀ ℂ := fun w ↦
      if hw : w ∈ S_words then
        ∑ i : I_b_sub, ∑ p : Idx w, Finsupp.single (i, ⟨⟨w, hw⟩, p⟩) (a_b i.1)
      else 0
    let β : I₀ →₀ ℂ := ∑ w ∈ S_words, c_w w • β_L w
    (∀ w (_hw : w ∈ S_words) (q : I₀), β_L w q = if q.2.1.1 = w then a_b q.1.1 else 0) ∧
    (∀ q : I₀, β q = a_b q.1.1 * c_w q.2.1.1) ∧
    (∀ i : I_b_sub, β_b i = a_b i.1) := by
  intro I_b_sub I₀ β_b β_L β
  have hβ_L_val (w : List σ) (_hw : w ∈ S_words) (q : I₀) :
      β_L w q = if q.2.1.1 = w then a_b q.1.1 else 0 := by
    have hdef : β_L w = ∑ i : I_b_sub, ∑ p : Idx w, Finsupp.single (i, ⟨⟨w, _hw⟩, p⟩) (a_b i.1) := by
      simp only [β_L, _hw, ↓reduceDIte]
    rw [hdef]; simp only [Finset.sum_apply', Finsupp.single_apply]
    by_cases hqw : q.2.1.1 = w
    · simp only [hqw, ↓reduceIte]
      rcases q with ⟨qi, ⟨qw, hqw_mem⟩, qp⟩; dsimp only at hqw; subst hqw
      rw [Finset.sum_eq_single qi (fun i _ hi ↦ Finset.sum_eq_zero fun p _ ↦ by
            split_ifs with h
            · exact absurd (Prod.mk.inj h).1 hi
            · rfl)
          (fun h ↦ absurd (Finset.mem_univ qi) h),
        Finset.sum_eq_single qp (fun p _ hp ↦ by
            split_ifs with h
            · cases h; exact absurd rfl hp
            · rfl)
          (fun h ↦ absurd (Finset.mem_univ qp) h)]
      simp only [↓reduceIte]
    · simp only [hqw, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with h
      · exact absurd (by rw [← h]) hqw
      · rfl
  refine ⟨hβ_L_val, fun q ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [β]
    rw [Finset.sum_apply', Finset.sum_eq_single q.2.1.1
      (fun w hw hne ↦ by rw [Finsupp.smul_apply, hβ_L_val w hw q]; simp [Ne.symm hne])
      (fun h ↦ absurd q.2.1.2 h), Finsupp.smul_apply, hβ_L_val _ q.2.1.2 q]
    simp [mul_comm]
  · dsimp only [β_b]; simp only [Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma quotient_out_one_mem {G : Type*} [Group G] (N : Subgroup G) :
    (Quotient.out (⟦(1 : G)⟧ : G ⧸ N)) ∈ N := by
  refine N.inv_mem_iff.mp ?_
  have hq := QuotientGroup.eq.mp (Quotient.out_eq (⟦(1 : G)⟧ : G ⧸ N))
  rwa [mul_one] at hq

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolWord_legCore_inr {G : Type*} [Group G] {K : Subgroup G}
    {N_b : Subgroup K} [N_b.Normal] {I_d : Type} (γ_d : I_d → G)
    (N_d : I_d → Subgroup K) (I_g : I_d → Type) (legs_d : ∀ p, I_g p → G)
    (hm_d : ∀ p (m : K), m ∈ N_b → ∃ hmem : (γ_d p)⁻¹ * m.1 * γ_d p ∈ K,
      (⟨(γ_d p)⁻¹ * m.1 * γ_d p, hmem⟩ : K) ∈ N_d p)
    (hNd_le : ∀ p, N_d p ≤ carayolLegCore K (legs_d p))
    {m : K} (hm : m ∈ N_b) (q : K) (l : Σ p : I_d, (K ⧸ N_d p) × I_g p) :
    (q.1 * (γ_d l.1 * (l.2.1.out.1 * legs_d l.1 l.2.2)))⁻¹ * m.1 *
      (q.1 * (γ_d l.1 * (l.2.1.out.1 * legs_d l.1 l.2.2))) ∈ K := by
  have hm_q : q⁻¹ * m * (q⁻¹)⁻¹ ∈ N_b := (inferInstance : N_b.Normal).conj_mem m hm q⁻¹
  obtain ⟨hmem_q, hn_q⟩ := hm_d l.1 (q⁻¹ * m * (q⁻¹)⁻¹) hm_q
  have hc := hNd_le l.1 hn_q l.2.1.out l.2.2
  convert hc using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; group

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolWord_legCore_sum {G : Type*} [Group G] {K : Subgroup G}
    {N_b : Subgroup K} [N_b.Normal] {I_b I_d : Type}
    (γ_b : I_b → G) (γ_d : I_d → G)
    (N_d : I_d → Subgroup K) (I_g : I_d → Type) (legs_d : ∀ p, I_g p → G)
    (hb : N_b ≤ carayolLegCore K γ_b)
    (hm_d : ∀ p (m : K), m ∈ N_b → ∃ hmem : (γ_d p)⁻¹ * m.1 * γ_d p ∈ K,
      (⟨(γ_d p)⁻¹ * m.1 * γ_d p, hmem⟩ : K) ∈ N_d p)
    (hNd_le : ∀ p, N_d p ≤ carayolLegCore K (legs_d p)) :
    N_b ≤ carayolLegCore K (Sum.elim γ_b (fun l : Σ p : I_d, (K ⧸ N_d p) × I_g p ↦
      γ_d l.1 * (l.2.1.out.1 * legs_d l.1 l.2.2))) := fun m hm q l ↦ by
  cases l with
  | inl i => exact hb hm q i
  | inr l => exact carayolWord_legCore_inr γ_d N_d I_g legs_d hm_d hNd_le hm q l

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma carayolWord_hpull_sum {R : Type} [CommRing R] [Algebra R New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {σ ι_b : Type} {Idx : List σ → Type} [∀ w, Fintype (Idx w)]
    (S_words : Finset (List σ)) (I_b : Finset ι_b) (a_b : ι_b → ℂ)
    {Y W' : Over (Spec (CommRingCat.of R))}
    (u_base : { i : ι_b // i ∈ I_b } → (W' ⟶ Y)) (m_Ks : Y ⟶ Y)
    (u_w : { i : ι_b // i ∈ I_b } → (w : { u : List σ // u ∈ S_words }) → Idx w.1 → (W' ⟶ Y))
    (u : ({ i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, Idx w.1) → (W' ⟶ Y))
    (hu_eq : ∀ q, u q = u_w q.1 q.2.1 q.2.2 ≫ m_Ks)
    (n : ℕ) (T_op : σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y)))
    (hcomm : ∀ g : σ, Commute
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map m_Ks.op).hom (T_op g))
    {M_ab : Type*} [AddCommGroup M_ab] [Module ℂ M_ab]
    (h_unsh : ∀ (i : { i : ι_b // i ∈ I_b }) (L_w : List σ) (hLw : L_w ∈ S_words)
      (Φ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
        (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op W')) →+ M_ab),
      (∑ p : Idx L_w, Φ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map
        (u_w i ⟨L_w, hLw⟩ p).op).hom) =
      Φ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map (u_base i).op).hom ∘ₗ
        (L_w.map T_op).prod))
    (L_w : List σ) (hLw : L_w ∈ S_words)
    (β_b : { i : ι_b // i ∈ I_b } →₀ ℂ)
    (β_L : List σ → ({ i : ι_b // i ∈ I_b } × Σ w : { u : List σ // u ∈ S_words }, Idx w.1) →₀ ℂ)
    (hβ_L : ∀ q, β_L L_w q = if q.2.1.1 = L_w then a_b q.1.1 else 0)
    (hβ_b : ∀ i, β_b i = a_b i.1)
    (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op W')) →+ M_ab) :
    (∑ q ∈ (β_L L_w).support, β_L L_w q •
      Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map (u q).op).hom) =
    ∑ i ∈ β_b.support, β_b i •
      Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map
        (u_base i ≫ m_Ks).op).hom ∘ₗ (L_w.map T_op).prod) := by
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n
  let Ψ_m : (H.obj (.op Y) →ₗ[ℚ_[ℓ]] H.obj (.op W')) →+ M_ab :=
    { toFun := fun f ↦ Ψ (f ∘ₗ (H.map m_Ks.op).hom), map_zero' := by simp
      map_add' := fun f₁ f₂ ↦ by rw [LinearMap.add_comp, Ψ.map_add] }
  have h_lhs : (∑ q ∈ (β_L L_w).support, β_L L_w q • Ψ ((H.map (u q).op).hom)) =
      ∑ i : { i : ι_b // i ∈ I_b }, a_b i.1 • ∑ p : Idx L_w, Ψ_m ((H.map (u_w i ⟨L_w, hLw⟩ p).op).hom) := by
    rw [Finset.sum_subset (Finset.subset_univ (β_L L_w).support)
      (fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, zero_smul]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨L_w, hLw⟩ : { u : List σ // u ∈ S_words })
      (fun w' _ hw' ↦ Finset.sum_eq_zero fun p _ ↦ by
        have hne : w'.1 ≠ L_w := fun h ↦ hw' (Subtype.ext h)
        rw [hβ_L (i, ⟨w', p⟩)]; simp only [hne, ↓reduceIte, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h), Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hβ_L (i, ⟨⟨L_w, hLw⟩, p⟩), hu_eq]; simp only [↓reduceIte]
    dsimp only [Ψ_m, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [op_comp, H.map_comp, ModuleCat.hom_comp]
  rw [h_lhs]
  have h_mid (i : { i : ι_b // i ∈ I_b }) : (∑ p : Idx L_w, Ψ_m ((H.map (u_w i ⟨L_w, hLw⟩ p).op).hom)) =
      Ψ ((H.map (u_base i ≫ m_Ks).op).hom ∘ₗ (L_w.map T_op).prod) := by
    rw [h_unsh i L_w hLw Ψ_m]
    have hc_prod : ((L_w.map T_op).prod) ∘ₗ (H.map m_Ks.op).hom =
        (H.map m_Ks.op).hom ∘ₗ ((L_w.map T_op).prod) :=
      (Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; exact hcomm g).symm.eq
    dsimp only [Ψ_m, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [LinearMap.comp_assoc, hc_prod, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp]
  rw [Finset.sum_congr rfl fun i _ ↦ congrArg (a_b i.1 • ·) (h_mid i),
    Finset.sum_subset (Finset.subset_univ β_b.support)
      (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hβ_b i]

end WordCoverBaseHelpers

end Lib.HilbertGalois.Carayol
