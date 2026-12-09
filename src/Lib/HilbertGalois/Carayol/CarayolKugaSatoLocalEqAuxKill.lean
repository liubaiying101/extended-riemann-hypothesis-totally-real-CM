module

public import Lib.HilbertGalois.Carayol.CarayolHeckeIsogeny
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
public import Lib.HilbertGalois.Carayol.CarayolTwistedReduction
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux0
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAuxBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTorsKer
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqMat
import Mathlib.Algebra.DualNumber

/-!
# Annihilation of the away-from-`u` component

Proves `carayol_morita_kill_away_component` (`e_J • (star β - b₀)^(2f) • u = 0`)
for `CarayolKugaSatoLocalEqAux`, using Cartier density (`h_cartier`),
`carayol_morita_ker_ann_and_rows`, and `carayol_morita_etale_away_from_u`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory AddMonObj
open scoped NumberField ComplexOrder DualNumber Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section KillAway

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

/-- Kills the `e_J`-part `algebraMap (𝓞 F) (𝓞 E) e_J • (star β - b₀)^(2f) • u` on `x₀.groupScheme`. -/
lemma carayol_morita_kill_away_component
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {v : Valuation ℂ NNReal} :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (y : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
      {x₀ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
      (hx₀ : New.specMap (IsLocalRing.residue v.valuationSubring) ≫ y = x₀)
      (qx₀ : New.IsGroupBaseChange (New.specMap (IsLocalRing.residue v.valuationSubring)) (y.pullbackMap hx₀))
      (w : New.FinPlace (cmCompositum F d)) {p f : ℕ} (hp : p.Prime) [Fact p.Prime] (_hf : 1 ≤ f)
      [CharP (ResidueField v.valuationSubring) p] {b₀ : ℤ}
      (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (_hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      (_hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      (hstar : star w ≠ w) (_hw_q : w.q = (w.below F).q)
      (_hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
      (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
      (_hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
        z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
      (_hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
        z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
      {K : ℕ} (_hK_pos : 1 ≤ K) (_hK_ge : 2 * f ≤ K) {e_u e_J : 𝓞 F}
      (_heu_nmem : e_u ∉ (w.below F).asIdeal) (_heJ : e_J ∈ (w.below F).asIdeal ^ K)
      (_heu_mul : ∀ a ∈ (w.below F).asIdeal ^ K, ((p : 𝓞 F) ^ (2 * f)) ∣ e_u * a)
      {q₁₁ q₁₂ : 𝒪.carrier}
      (_hq₁₁ : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
        (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₁.val))) r c -
        if r = 0 ∧ c = 0 then 1 else 0) < 1)
      (_hq₁₂ : ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
        (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q₁₂.val))) r c -
        if r = 0 ∧ c = 1 then 1 else 0) < 1)
      {ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring}
      (_hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
      (_hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
      {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶
          CarayolThetaObject.groupScheme (X := L.toThetaFamily) y)}
      (_hψ_y_cm : ∀ (c : 𝓞 (cmCompositum F d)) u,
        ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) =
          c • ψ_y (QuotientAddGroup.mk u))
      (_h_cartier :
        ∀ {A' : Over (Spec (CommRingCat.of v.valuationSubring))} [New.IsAbelianScheme A']
          (ψ : y.groupScheme ⟶ A') [New.IsIsogeny ψ]
          (φ : y.groupScheme ⟶ y.groupScheme) [New.IsAdditive φ]
          {Z : Scheme} {i : Z ⟶ y.groupScheme.left} [IsClosedImmersion i],
          (∀ m, ψ_y m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ Z, l ≫ i = (ψ_y m ≫ φ).left) →
          ∀ {W : Over (Spec (CommRingCat.of v.valuationSubring))} (w' : W ⟶ y.groupScheme),
            w' ≫ ψ = 0 → ∃ l : W.left ⟶ Z, l ≫ i = (w' ≫ φ).left)
      (A₁ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
      {y₁ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring))}
      {x₁ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
      {f₁ : ℕ}
      (hx₁ : New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
        (IsLocalRing.residue v.valuationSubring)) ≫ y₁ = x₁)
      (qx₁ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
          (IsLocalRing.residue v.valuationSubring))) (y₁.pullbackMap hx₁))
      (ψ₁ : CarayolPolarizedIsogeny (X := L.toThetaFamily) y y₁)
      (g₁ : x₀.groupScheme ⟶ x₁.groupScheme)
      (_hg₁ : CarayolTwistedReduction qx₀ qx₁ ψ₁.hom g₁)
      (_hkill₁ : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
        [Algebra (ResidueField v.valuationSubring) B]
        (u : New.specOver (ResidueField v.valuationSubring) B ⟶ x₀.groupScheme),
        u ≫ g₁ = 0 → u ≫ (p ^ (2 * f) • 𝟙 x₀.groupScheme) = 0)
      {ψ_y₁ : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶
          CarayolThetaObject.groupScheme (X := L.toThetaFamily) y₁)}
      (_hψ_y₁_inj : Function.Injective ψ_y₁)
      (_hψ₁_comp : ∀ u, ψ_y (QuotientAddGroup.mk u) ≫ ψ₁.hom =
        ψ_y₁ (QuotientAddGroup.mk (u * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val)))
      (_hetale : let k := ResidueField v.valuationSubring
        ∀ {B : Type} [CommRing B] [IsNoetherianRing B] [Algebra k B] {m_frob : ℕ} {e_u' : 𝓞 F},
          ρ₀_k (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u') ≠ 0 →
          ∀ u_J : New.specOver k B ⟶ x₀.groupScheme,
          ((p : 𝓞 (cmCompositum F d)) ^ K) • u_J = 0 →
          (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) ^ K • u_J = 0 →
          algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u' • u_J = 0 →
          New.Variety.absFrobenius (k := k) (l := p) m_frob (New.specOver k B) ≫ u_J.left =
            New.Variety.absFrobenius (k := k) (l := p) m_frob (New.specOver k B) ≫
              (0 : New.specOver k B ⟶ x₀.groupScheme).left →
          u_J = 0)
      {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      [Algebra (ResidueField v.valuationSubring) B]
      (u : New.specOver (ResidueField v.valuationSubring) B ⟶ x₀.groupScheme) (_hu : u ≫ g₁ = 0),
    algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_J •
      ((star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • u) = 0 := by
  intro y x₀ hx₀ qx₀ w p f hp _ hf _ b₀ hdvd hcop hw_p hβ_w hstar hw_q hw_not_neg φ_v hφ_w hφ_st K
    hK_pos hK_ge e_u e_J heu_nmem heJ heu_mul q₁₁ q₁₂ hq₁₁ hq₁₂ ρ₀_k hker_ρk hα_unit ψ_y hψ_y_cm
    h_cartier A₁ y₁ x₁ f₁ hx₁ qx₁ ψ₁ g₁ hg₁ hkill₁ ψ_y₁ hψ_y₁_inj hψ₁_comp hetale B _ _ _ _ u hu
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let E := cmCompositum F d; let β := carayolHalfInt F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let π := IsLocalRing.residue v.valuationSubring
  have hu_pN : ((p : 𝓞 E) ^ (2 * f)) • u = 0 := by
    have h := hkill₁ B u hu
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E) _ (𝟙 _), New.ModuleObj.comp_smul, Category.comp_id] at h
    simpa only [Nat.cast_pow] using h
  let u_st := (star β - (b₀ : 𝓞 E)) ^ (2 * f) • u
  let u_J := algebraMap (𝓞 F) (𝓞 E) e_J • u_st
  have heu_ne : ρ₀_k (algebraMap (𝓞 F) (𝓞 E) e_u) ≠ 0 := fun h0 ↦
    heu_nmem ((New.FinPlace.mem_comap (f := algebraMap F E)).mpr
      (by rw [← hker_ρk]; exact RingHom.mem_ker.mpr h0))
  have hK_eq : K = (K - 2 * f) + 2 * f := (Nat.sub_add_cancel hK_ge).symm
  have huJ_pN : ((p : 𝓞 E) ^ K) • u_J = 0 := by
    rw [hK_eq, pow_add, mul_smul, smul_comm ((p : 𝓞 E) ^ (2 * f)),
      smul_comm ((p : 𝓞 E) ^ (2 * f)), hu_pN, smul_zero, smul_zero, smul_zero]
  have huJ_βN : (β - (b₀ : 𝓞 E)) ^ K • u_J = 0 := by
    obtain ⟨k_p, hk_p⟩ := hdvd
    have huJ_st : (β - (b₀ : 𝓞 E)) ^ (2 * f) • u_st = 0 := by
      dsimp only [u_st]; rw [smul_smul, ← mul_pow, hk_p, mul_pow, mul_comm ((p : 𝓞 E) ^ (2 * f)),
        mul_smul, hu_pN, smul_zero]
    rw [hK_eq, pow_add, mul_smul, smul_comm ((β - (b₀ : 𝓞 E)) ^ (2 * f)), huJ_st,
      smul_zero, smul_zero]
  have huJ_eu : algebraMap (𝓞 F) (𝓞 E) e_u • u_J = 0 := by
    obtain ⟨k_u, hk_u⟩ := heu_mul e_J heJ
    have hk_E : algebraMap (𝓞 F) (𝓞 E) e_u * algebraMap (𝓞 F) (𝓞 E) e_J =
        (p : 𝓞 E) ^ (2 * f) * algebraMap (𝓞 F) (𝓞 E) k_u := by
      rw [← map_mul, hk_u, map_mul, map_pow, map_natCast]
    rw [smul_smul, hk_E, mul_comm ((p : 𝓞 E) ^ (2 * f)), mul_smul,
      smul_comm ((p : 𝓞 E) ^ (2 * f)), hu_pN, smul_zero, smul_zero]
  let φ_J : y.groupScheme ⟶ y.groupScheme :=
    algebraMap (𝓞 F) (𝓞 E) e_J • ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • 𝟙 y.groupScheme)
  have h_all_m (m : carayolAdelicAlg D E ⧸ ℳ) (hm : ψ_y m ≫ ψ₁.hom = 0) :
      ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ Spec (CommRingCat.of v.valuationSubring),
        l ≫ ζ[y.groupScheme].left = (ψ_y m ≫ φ_J).left := by
    obtain ⟨s_m, rfl⟩ := QuotientAddGroup.mk_surjective m
    have hk := carayol_morita_ker_ann_and_rows 𝒪 pkg.P_pel.α Q pkg.b hp hf hdvd hcop w hw_p hβ_w hstar hw_q
      hw_not_neg φ_v hφ_w hφ_st A₁ hq₁₁ hq₁₂ pkg.P_pel.α_herm hα_unit (u := s_m) (by
        have h0 : ψ_y₁ (QuotientAddGroup.mk
            (s_m * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val)) = 0 := by
          rw [← hψ₁_comp s_m]; exact hm
        exact (QuotientAddGroup.eq_zero_iff _).mp (hψ_y₁_inj (h0.trans (map_zero _).symm)))
    have hm0 : ψ_y (QuotientAddGroup.mk s_m) ≫ φ_J = 0 := by
      dsimp only [φ_J]; rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul, Category.comp_id, ← hψ_y_cm, ← hψ_y_cm]
      have hmem := hk.1 (algebraMap (𝓞 F) (𝓞 E) e_J)
        ((New.FinPlace.mem_comap (f := algebraMap F E)).mp (Ideal.pow_le_self (by omega : K ≠ 0) heJ))
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
    exact (New.Variety.eq_zero_iff_factors_zero_section (f := ψ_y (QuotientAddGroup.mk s_m) ≫ φ_J)).mp hm0
  let a_u := qx₀.pointEquiv u
  obtain ⟨l, hl⟩ := h_cartier ψ₁.hom φ_J (i := ζ[y.groupScheme].left) h_all_m
    ((carayolFrobeniusTwist π p f₁).app (New.specOver (ResidueField v.valuationSubring) B) ≫ a_u)
    (by rw [Category.assoc, ← hg₁.pointEquiv_comp u, hu, map_zero])
  have hu_frob_raw : (carayolFrobeniusTwist π p f₁).app (New.specOver (ResidueField v.valuationSubring) B) ≫
      qx₀.pointEquiv u_J = 0 := by
    rw [show qx₀.pointEquiv u_J = a_u ≫ φ_J from by
      simp only [u_J, u_st, a_u, φ_J, map_smul, New.ModuleObj.comp_smul, Category.comp_id], ← Category.assoc]
    exact New.Variety.eq_zero_iff_factors_zero_section.mpr ⟨l, hl⟩
  have h_frob_left : New.Variety.absFrobenius (k := ResidueField v.valuationSubring) (l := p) f₁
      (New.specOver (ResidueField v.valuationSubring) B) ≫ u_J.left =
      New.Variety.absFrobenius (k := ResidueField v.valuationSubring) (l := p) f₁
      (New.specOver (ResidueField v.valuationSubring) B) ≫
        (0 : New.specOver (ResidueField v.valuationSubring) B ⟶ x₀.groupScheme).left := by
    apply qx₀.isPullback.hom_ext
    · have h0 : (carayolFrobeniusTwist π p f₁).app (New.specOver (ResidueField v.valuationSubring) B) ≫
            qx₀.pointEquiv u_J =
          (carayolFrobeniusTwist π p f₁).app (New.specOver (ResidueField v.valuationSubring) B) ≫
            qx₀.pointEquiv 0 := by rw [hu_frob_raw, map_zero, AddMonObj.comp_zero]
      have h0L := congrArg Over.Hom.left h0
      rw [Over.comp_left, Over.comp_left,
        New.IsGroupBaseChange.pointEquiv_apply, New.IsGroupBaseChange.pointEquiv_apply,
        Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc] at h0L
      exact h0L
    · simp [u_J.w]
  exact hetale heu_ne u_J huJ_pN huJ_βN huJ_eu h_frob_left

end KillAway

end Lib.HilbertGalois.Carayol
