module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
public import Lib.HilbertGalois.Carayol.CarayolSimilTorusIso
import Lib.HilbertGalois.Carayol.CarayolSimilCurve
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.HilbertGalois.Carayol.CarayolSimilTorusIsoHerm
import Lib.HilbertGalois.Carayol.CarayolThetaNullFamily
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Blocker B (Part 3b): Fiber-Point Invariance Under Base Level `K_base`

Proves `carayol_base_e_eq_of_simil`: under `carayolSimilCurveSetoid` for the base level `K_base`,
both the base point `η` and the entire complex fiber uniformization `e` are preserved via
`carayolSimilTorusIso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Under `carayolSimilCurveSetoid` for the base level `K_base`, both the base point `η` and the
entire complex fiber uniformization `e` are preserved via `carayolSimilTorusIso`. -/
theorem carayol_base_e_eq_of_simil {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {z₁ z₂ : UpperHalfPlane} {g₁ g₂ : carayolSimilAdelic D d}
    {γ : carayolSimilRatPos D d}
    {k : carayolLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut)}
    (hz : carayolSimilActUHP τ₀ hindef.1 γ z₁ = z₂)
    (hg : carayolSimilDiagEmb γ * g₁ * k.1 = g₂) :
    let e₀ := Classical.choice hindef.1
    let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
    let n₂ := (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)
    let Φ := carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁
    pkg.G.complexPts (pkg.hκ.symm.mp n₁) = pkg.G.complexPts (pkg.hκ.symm.mp n₂) ∧
    ∀ u : carayolTangentSpace F,
      (pkg.e (pkg.hκ.symm.mp n₁) u).left = (pkg.e (pkg.hκ.symm.mp n₂) (Φ u)).left := by
  intro e₀ n₁ n₂ Φ
  classical
  let E := cmCompositum F d
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let J := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁
  let I := carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut
  let fOf := fun g : carayolSimilAdelic D d ↦
    carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let LOf := fun p : carayolSimilAdelic D d × UpperHalfPlane ↦
    carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b (fOf p.1) p.2
  let _ := pkg.hfinJ; let _ := pkg.hfinI; let _ := pkg.hModI
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype I := Fintype.ofFinite I
  have hL_full (n) : New.IsFullRankLattice (LOf n) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b (fOf n.1) n.2
  have _ := hL_full n₁; have _ := hL_full n₂
  have hsim : carayolSimilCurveSetoid D τ₀ hindef.1 d
      (carayolLevelStab 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut)) (z₁, g₁) (z₂, g₂) :=
    ⟨γ, k, hz, hg⟩
  have hη_eq : pkg.G.complexPts (pkg.hκ.symm.mp n₁) = pkg.G.complexPts (pkg.hκ.symm.mp n₂) := by
    have := carayol_complexPts_simil_invariant hindef hindef.1 d 𝒪 pkg.P_pel Q pkg.b N₁ pkg.r pkg.i_cut
      pkg.hP_emb (fun n ↦ pkg.h_over (pkg.hκ.symm.mp n)) rfl rfl hL_full pkg.hB pkg.hFcm
      pkg.hact pkg.hodd pkg.eT pkg.hΛ pkg.hθ₀ pkg.compat.hpt_eq pkg.compat.hy_g_adelic
      pkg.compat.heT_lift pkg.hcoords hsim
    simpa [n₁, n₂] using this
  refine ⟨hη_eq, fun u ↦ ?_⟩
  have hscale : carayolSimilScaleVal g₂ / (carayolSimilRatScale γ * carayolSimilScaleVal g₁) = 1 := by
    have hc₂ : carayolSimilScaleVal g₂ = carayolSimilRatScale γ * carayolSimilScaleVal g₁ := by
      rw [← hg, carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, carayolSimilScaleVal_diagEmb,
        k.2.1, mul_one]
    rw [hc₂, div_self (mul_ne_zero (carayolSimilRatScale_pos γ).ne' (carayolSimilScaleVal_pos g₁).ne')]
  have hΦ_B (v w : carayolTangentSpace F) : pkg.B_f n₂ (Φ v) (Φ w) = pkg.B_f n₁ v w := by
    rw [pkg.hB n₂, pkg.hB n₁]
    have hh := carayolSimilTorusIso_herm hindef hindef.1 d pkg.P_pel N₁ g₁ g₂ γ z₁ v w
    dsimp only at hh
    rw [hz, hscale, Rat.cast_one, one_mul] at hh
    exact hh
  have hΦ_F (c : 𝓞 E) (v : carayolTangentSpace F) : Φ (pkg.Fcm n₁ c v) = pkg.Fcm n₂ c (Φ v) := by
    rw [pkg.hFcm n₁, pkg.hFcm n₂]
    have := carayolSimilTorusIso_cm hindef hindef.1 d g₁ g₂ γ z₁ c v
    rwa [hz] at this
  have hfx₂ : (fOf g₂).x.val = carayolDiagEmbE D E γ.1.val * (fOf g₁).x.val * k.1.val.val := by
    change (1 * g₂.val).val = _; rw [← hg]; simp [fOf, carayolSignedFrameMulSimil, carayolSignedFrameOne, mul_assoc]; rfl
  have hfx_rel (y : carayolAlg D E) :
      carayolDiagEmbE D E (y * (γ.1⁻¹ : _).val) * (fOf g₂).x.val =
        (carayolDiagEmbE D E y * (fOf g₁).x.val) * k.1.val.val := by
    rw [map_mul, hfx₂]; simp only [mul_assoc]
    rw [← mul_assoc (carayolDiagEmbE D E (γ.1⁻¹ : _).val), ← map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, map_one, one_mul]
  have hlat_iff (y : carayolAlg D E) :
      y ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₁).x ↔
        y * (γ.1⁻¹ : _).val ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂).x := by
    change carayolDiagEmbE D E y * (fOf g₁).x.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b ↔
      carayolDiagEmbE D E (y * (γ.1⁻¹ : _).val) * (fOf g₂).x.val ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
    rw [hfx_rel]
    exact ⟨fun h ↦ (k.2.2.1 _ h).1, fun h ↦ by simpa [mul_assoc, ← Units.val_mul] using (k.2.2.1 _ h).2⟩
  have hΦ_map (y : carayolAlg D E) :
      Φ (carayolBetaPeriodMap (fOf g₁) n₁.2 y) = carayolBetaPeriodMap (fOf g₂) n₂.2 (y * (γ.1⁻¹ : _).val) := by
    have := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g₁ g₂ γ z₁ y
    rwa [hz] at this
  have hΦ_L (v : carayolTangentSpace F) : v ∈ LOf n₁ ↔ Φ v ∈ LOf n₂ := by
    let ΦZ : carayolTangentSpace F ≃ₗ[ℤ] carayolTangentSpace F := Φ.toLinearEquiv.restrictScalars ℤ
    have him : ⇑ΦZ '' (carayolBetaPeriodMap (fOf g₁) n₁.2 ''
        (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₁).x : Set _)) =
        carayolBetaPeriodMap (fOf g₂) n₂.2 ''
        (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂).x : Set _) := by
      ext w; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y * (γ.1⁻¹ : _).val, (hlat_iff y).mp hy, (hΦ_map y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨carayolBetaPeriodMap (fOf g₁) n₁.2 (y * γ.1.val),
          ⟨y * γ.1.val, (hlat_iff _).mpr (by simpa [mul_assoc] using hy), rfl⟩, ?_⟩
        change Φ (carayolBetaPeriodMap (fOf g₁) n₁.2 (y * γ.1.val)) = _
        rw [hΦ_map]; simp [mul_assoc]
    have hmap : Submodule.map ΦZ.toLinearMap (LOf n₁) = LOf n₂ := by
      simp only [LOf, carayolBetaPeriodLattice, Submodule.map_span]
      change Submodule.span ℤ (⇑ΦZ '' _) = _
      rw [him]
    rw [← hmap]
    exact ⟨fun hv ↦ Submodule.mem_map_of_mem hv, fun hv ↦ by
      obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp hv; rwa [ΦZ.injective hwu] at hw⟩
  have hDual (v : carayolTangentSpace F) : v ∈ (pkg.B_f n₁).dualLattice ↔ Φ v ∈ (pkg.B_f n₂).dualLattice :=
    ⟨fun hv l hl ↦ by
      obtain ⟨m, hm⟩ := hv (Φ.symm l) ((hΦ_L _).mpr (by simpa using hl))
      refine ⟨m, ?_⟩; rw [← Φ.apply_symm_apply l, New.riemannForm_def, hΦ_B, hΦ_B]; exact hm,
     fun hv l hl ↦ by
      obtain ⟨m, hm⟩ := hv (Φ l) ((hΦ_L l).mp hl)
      refine ⟨m, ?_⟩; simpa [New.riemannForm_def, hΦ_B] using hm⟩
  have heT_eq (v : carayolTangentSpace F) (hv₁ : v ∈ (pkg.B_f n₁).dualLattice)
      (hv₂ : Φ v ∈ (pkg.B_f n₂).dualLattice) :
      pkg.eT n₂ (QuotientAddGroup.mk ⟨Φ v, hv₂⟩) = pkg.eT n₁ (QuotientAddGroup.mk ⟨v, hv₁⟩) := by
    let t₁ := pkg.eT n₁ (QuotientAddGroup.mk ⟨v, hv₁⟩)
    obtain ⟨y₁, hy₁_per, hy₁_ad⟩ := pkg.compat.heT_lift n₁ ⟨v, hv₁⟩
    let x₂ : (pkg.B_f n₂).dualLattice := ((pkg.eT n₂).symm t₁).out
    obtain ⟨y₂, hy₂_per, hy₂_ad⟩ := pkg.compat.heT_lift n₂ x₂
    have hy₂_ad' : carayolDiagEmbE D E y₂ * (fOf g₂).x.val - carayolDiagEmbE D E t₁.out.1 ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b := by
      simpa [x₂, QuotientAddGroup.out_eq', (pkg.eT n₂).apply_symm_apply] using hy₂_ad
    have ht₁_ad : carayolDiagEmbE D E t₁.out.1 ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut) := by
      intro w hw
      have h1 : carayolDiagEmbE D E t₁.out.1 ∈ carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ 1 := by
        intro w' hw'
        have hd : carayolDiagEmbE D E t₁.out.1 * (carayolSignedFrameOne hindef d e₀).x.val ∈
            carayolAdelicDualLat' 𝒪 d pkg.P_pel.α Q pkg.b N₁ 1 := by
          obtain ⟨_, hmem, _⟩ := carayolFrameLevel_equiv_adelic 𝒪 d pkg.P_pel.α Q pkg.b N₁ 1
            pkg.compat.hN₁ (carayolSignedFrameOne hindef d e₀)
            (carayolBaseDualLat 𝒪 d pkg.P_pel.α Q pkg.b N₁) (fun y ↦ by
              simp only [Nat.cast_one, one_smul]
              refine forall₂_congr fun a _ ↦ exists_congr fun m' ↦ ?_
              have hR : pkg.P_pel.α.val * (pkg.P_pel.α⁻¹ : _).val = 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              simp only [carayolForm, carayolTwistSkew, carayolInv, carayolBetaForm,
                carayolSignedFrameOne, Units.val_one, mul_assoc]
              rw [← mul_assoc pkg.P_pel.α.val, hR, one_mul])
          exact hmem t₁.out
        simpa [carayolSignedFrameOne] using hd w' hw'
      have hpow : N₁ • ((pkg.r ^ pkg.i_cut : ℕ) : ℤ) • carayolDiagEmbE D E t₁.out.1 =
          ((pkg.r ^ pkg.i_cut : ℕ) : ℤ) • (N₁ • carayolDiagEmbE D E t₁.out.1) :=
        smul_comm N₁ ((pkg.r ^ pkg.i_cut : ℕ) : ℤ) _
      have hstar_z (m' : ℤ) (x : carayolAdelicAlg D E) : carayolStarAdelic (m' • x) = m' • carayolStarAdelic x := by
        rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
      have h2 := h1 ((pkg.r ^ pkg.i_cut : ℕ) • w) ((carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b).nsmul_mem hw _)
      dsimp only [carayolAdelicPairing] at h2 ⊢
      rw [Nat.cast_one, one_zsmul, ← Nat.cast_smul_eq_nsmul ℤ] at h2
      rw [hpow, hstar_z, mul_smul_comm, smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc,
        ← smul_mul_assoc]
      exact h2
    have hdiff_ad : carayolDiagEmbE D E (y₁ * (γ.1⁻¹ : _).val - y₂) * (fOf g₂).x.val ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b := by
      let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
      rw [map_sub, sub_mul, hfx_rel]
      have hEq : (carayolDiagEmbE D E y₁ * (fOf g₁).x.val) * k.1.val.val -
          carayolDiagEmbE D E y₂ * (fOf g₂).x.val =
          (carayolDiagEmbE D E y₁ * (fOf g₁).x.val - carayolDiagEmbE D E t₁.out.1) * k.1.val.val +
          (carayolDiagEmbE D E t₁.out.1 * k.1.val.val - carayolDiagEmbE D E t₁.out.1) -
          (carayolDiagEmbE D E y₂ * (fOf g₂).x.val - carayolDiagEmbE D E t₁.out.1) := by
        rw [sub_mul]; abel
      rw [hEq]
      exact ℳ.sub_mem (ℳ.add_mem (k.2.2.1 _ hy₁_ad).1 (k.2.2.2 _ ht₁_ad)) hy₂_ad'
    have hlev : Φ v - x₂.1 ∈ LOf n₂ := by
      have hy₁_per' : carayolBetaPeriodMap (fOf g₁) n₁.2 y₁ = v := hy₁_per
      have hy₂_per' : carayolBetaPeriodMap (fOf g₂) n₂.2 y₂ = x₂.1 := hy₂_per
      rw [← hy₁_per', ← hy₂_per', hΦ_map]
      have hsub : carayolBetaPeriodMap (fOf g₂) n₂.2 (y₁ * (γ.1⁻¹ : _).val) -
          carayolBetaPeriodMap (fOf g₂) n₂.2 y₂ =
          carayolBetaPeriodMap (fOf g₂) n₂.2 (y₁ * (γ.1⁻¹ : _).val - y₂) :=
        ((carayolBetaPeriodLin' hindef d (fOf g₂) n₂.2).map_sub _ _).symm
      rw [hsub]
      exact Submodule.subset_span ⟨y₁ * (γ.1⁻¹ : _).val - y₂, hdiff_ad, rfl⟩
    have hq_eq : (QuotientAddGroup.mk ⟨Φ v, hv₂⟩ : CarayolDualTorsion (pkg.B_f n₂)) =
        QuotientAddGroup.mk x₂ := QuotientAddGroup.eq.mpr (by
      change -(Φ v) + x₂.1 ∈ LOf n₂
      rw [neg_add_eq_sub, ← neg_sub]; exact (LOf n₂).neg_mem hlev)
    rw [hq_eq, show QuotientAddGroup.mk x₂ = (pkg.eT n₂).symm t₁ from QuotientAddGroup.out_eq' _]
    exact (pkg.eT n₂).apply_symm_apply t₁
  let _ : Fintype (CarayolDualTorsion (pkg.B_f n₁)) := Fintype.ofEquiv _ (pkg.eT n₁).symm.toEquiv
  let _ : Fintype (CarayolDualTorsion (pkg.B_f n₂)) := Fintype.ofEquiv _ (pkg.eT n₂).symm.toEquiv
  let h₁ := carayolRescaledAction (pkg.hact n₁) (pkg.hodd n₁)
  let h₂ := carayolRescaledAction (pkg.hact n₂) (pkg.hodd n₂)
  have hcard_eq : Nat.card (CarayolDualTorsion (pkg.B_f n₁)) = Nat.card (CarayolDualTorsion (pkg.B_f n₂)) :=
    (Nat.card_congr (pkg.eT n₁).toEquiv).trans (Nat.card_congr (pkg.eT n₂).toEquiv).symm
  have hβ_eq : carayolRescaledBeta (pkg.B_f n₁) (carayolHalfInt F d) =
      carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d) := by simp only [carayolRescaledBeta, hcard_eq]
  have hΦ_lag (v : carayolTangentSpace F) :
      v ∈ lagrangianLattice (pkg.B_f n₁) (pkg.Lg.comap (pkg.eT n₁).toAddMonoidHom) ↔
        Φ v ∈ lagrangianLattice (pkg.B_f n₂) (pkg.Lg.comap (pkg.eT n₂).toAddMonoidHom) := by
    have mem_lag (n : carayolSimilAdelic D d × UpperHalfPlane) (w : carayolTangentSpace F) :
        w ∈ lagrangianLattice (pkg.B_f n) (pkg.Lg.comap (pkg.eT n).toAddMonoidHom) ↔
          ∃ hw : w ∈ (pkg.B_f n).dualLattice, pkg.eT n (QuotientAddGroup.mk ⟨w, hw⟩) ∈ pkg.Lg := by
      simp only [lagrangianLattice, Submodule.mem_map, Submodule.coe_subtype]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨hxu ▸ x.prop, by subst hxu; exact hx⟩, fun ⟨hw, hx⟩ ↦ ⟨⟨w, hw⟩, hx, rfl⟩⟩
    rw [mem_lag n₁, mem_lag n₂]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨(hDual v).mp hx, by rwa [heT_eq v hx _]⟩,
      fun ⟨hy, h⟩ ↦ ⟨(hDual v).mpr hy, by rwa [← heT_eq v ((hDual v).mpr hy) hy]⟩⟩
  have hβ_stab (n : carayolSimilAdelic D d × UpperHalfPlane) :
      ∀ l ∈ lagrangianLattice (pkg.B_f n) (pkg.Lg.comap (pkg.eT n).toAddMonoidHom),
        pkg.Fcm n (carayolRescaledBeta (pkg.B_f n) (carayolHalfInt F d)) l ∈
          lagrangianLattice (pkg.B_f n) (pkg.Lg.comap (pkg.eT n).toAddMonoidHom) := fun l hl ↦ by
    have _ := hL_full n
    let _ : Fintype (CarayolDualTorsion (pkg.B_f n)) := Fintype.ofEquiv _ (pkg.eT n).symm.toEquiv
    obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual (pkg.hact n) (pkg.hΛ n)
    have hmul_dual : Nat.card (CarayolDualTorsion (pkg.B_f n)) • l ∈ LOf n := by
      have h0 : (Nat.card (CarayolDualTorsion (pkg.B_f n)) •
          QuotientAddGroup.mk ⟨l, fun m hm ↦ (h_self.ge hl) m (h_le hm)⟩ :
          CarayolDualTorsion (pkg.B_f n)) = 0 := by
        rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
      rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    rw [carayolRescaledBeta, map_sub, map_nsmul, sub_apply, smul_apply, ← map_nsmul]
    have hnat : pkg.Fcm n ((Nat.card (CarayolDualTorsion (pkg.B_f n)) / 2 : ℕ) : 𝓞 E) l =
        (Nat.card (CarayolDualTorsion (pkg.B_f n)) / 2) • l := by
      rw [← nsmul_one, map_nsmul, map_one, smul_apply, one_apply_eq_self]
    rw [hnat]
    exact Submodule.sub_mem _ (h_le ((pkg.hact n).map_mem _ _ hmul_dual)) (nsmul_mem hl _)
  have h₁' : New.ThetaTori.IsHermitianAction (LOf n₁) (pkg.B_f n₁) (pkg.Fcm n₁)
      (carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d)) := hβ_eq ▸ h₁
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := carayolLagrangianTheta_iso_proportional h₁' h₂ (pkg.hΛ n₁) (pkg.hΛ n₂)
    (hβ_eq ▸ hβ_stab n₁) (hβ_stab n₂) Φ hΦ_lag hΦ_B hΦ_F
    (by simpa [hβ_eq] using (pkg.hθ₀ n₁).1) (pkg.hθ₀ n₁).2 (pkg.hθ₀ n₂).1 (pkg.hθ₀ n₂).2
  have hθ_coord (t : J) :
      carayolThetaCoord h₂ (pkg.θ₀ n₂) ((pkg.eT n₂).symm t) (Φ u) =
        c₀ * carayolThetaCoord h₁ (pkg.θ₀ n₁) ((pkg.eT n₁).symm t) u := by
    let t₁ := (pkg.eT n₁).symm t; let t₂ := (pkg.eT n₂).symm t
    have ht₁_dual : Φ t₁.out.1 ∈ (pkg.B_f n₂).dualLattice := (hDual _).mp t₁.out.2
    have ht_eq : (QuotientAddGroup.mk ⟨Φ t₁.out.1, ht₁_dual⟩ : CarayolDualTorsion (pkg.B_f n₂)) =
        QuotientAddGroup.mk t₂.out := by
      rw [QuotientAddGroup.out_eq']
      exact (pkg.eT n₂).injective (by rw [heT_eq t₁.out.1 t₁.out.2 ht₁_dual]; simp [t₁, t₂])
    have hl_L₂ : (-t₂.out.1 + Φ t₁.out.1) ∈ LOf n₂ := QuotientAddGroup.eq.mp ht_eq.symm
    have hl_L₂' : Φ t₁.out.1 - t₂.out.1 ∈ LOf n₂ := by rwa [sub_eq_add_neg, add_comm]
    have hL₂_le := (lagrangianLattice_isFullRank_and_selfDual h₂ (pkg.hΛ n₂)).1
    have hl_lag : (Φ t₁.out.1 - t₂.out.1) ∈ lagrangianLattice (pkg.B_f n₂) (pkg.Lg.comap (pkg.eT n₂).toAddMonoidHom) :=
      hL₂_le hl_L₂'
    have h_norm_l : h₂.normShift (Φ t₁.out.1 - t₂.out.1) (pkg.θ₀ n₂) = pkg.θ₀ n₂ :=
      (New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp (pkg.hθ₀ n₂).1).2 _ hl_lag
    have h_comp := h₂.isAppellHumbert.normalizedShift_normalizedShift h₂.riemannForm_apply_beta_eq_sub
      (x := t₂.out.1) (y := Φ t₁.out.1 - t₂.out.1) (f := pkg.θ₀ n₂)
    have h_phase : (pkg.B_f n₂).riemannPhase (pkg.Fcm n₂ (carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d)) t₂.out.1)
        (Φ t₁.out.1 - t₂.out.1) = 1 := by
      obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₂ _ t₂.out.2) _ hl_L₂'
      have h1 : Real.fourierChar ((pkg.B_f n₂).riemannForm
          (pkg.Fcm n₂ (carayolRescaledBeta (pkg.B_f n₂) (carayolHalfInt F d)) t₂.out.1) (Φ t₁.out.1 - t₂.out.1)) = 1 :=
        Real.fourierChar_eq_one_iff.mpr ⟨m, hm⟩
      rw [New.RealComplexForm.riemannPhase, h1]; rfl
    rw [h_norm_l, h_phase, one_smul, add_sub_cancel] at h_comp
    have h_mult : h₂.multiplier (Φ t₁.out.1) = h₁.multiplier t₁.out.1 := by
      simp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier,
        New.riemannForm_def, ← hβ_eq, ← hΦ_F, hΦ_B]
    have h_shift_eq : h₂.normShift (Φ t₁.out.1) (pkg.θ₀ n₂) (Φ u) =
        c₀ * carayolThetaCoord h₁ (pkg.θ₀ n₁) t₁ u := by
      simp only [carayolThetaCoord, New.ThetaTori.IsHermitianAction.normShift,
        New.ThetaTori.normalizedShift, h_mult, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        New.thetaShift_apply, hΦ_B, ← map_add, hc₀_eq]
      ring
    change h₂.normShift t₂.out.1 (pkg.θ₀ n₂) (Φ u) = c₀ * carayolThetaCoord h₁ (pkg.θ₀ n₁) t₁ u
    rw [New.ThetaTori.IsHermitianAction.normShift, h_comp]
    exact h_shift_eq
  have hκ_rw (n : carayolSimilAdelic D d × UpperHalfPlane) : pkg.hκ.mp (pkg.hκ.symm.mp n) = n := by
    simp only [eq_mp_eq_cast, cast_cast, cast_eq]
  have hc₁ : pkg.X.lineBundle.IsHomogeneousCoords (pkg.e (pkg.hκ.symm.mp n₁) u).left
      (fun t : J ↦ carayolThetaCoord h₁ (pkg.θ₀ n₁) ((pkg.eT n₁).symm t) u) := by
    have h := pkg.he_coords (pkg.hκ.symm.mp n₁) u; rw [hκ_rw n₁] at h; exact h
  have hc₂ : pkg.X.lineBundle.IsHomogeneousCoords (pkg.e (pkg.hκ.symm.mp n₂) (Φ u)).left
      (fun t : J ↦ carayolThetaCoord h₂ (pkg.θ₀ n₂) ((pkg.eT n₂).symm t) (Φ u)) := by
    have h := pkg.he_coords (pkg.hκ.symm.mp n₂) (Φ u); rw [hκ_rw n₂] at h; exact h
  have hc₁' : pkg.X.lineBundle.IsHomogeneousCoords (pkg.e (pkg.hκ.symm.mp n₁) u).left
      (fun t : J ↦ carayolThetaCoord h₂ (pkg.θ₀ n₂) ((pkg.eT n₂).symm t) (Φ u)) := by
    have hfun : (fun t : J ↦ carayolThetaCoord h₂ (pkg.θ₀ n₂) ((pkg.eT n₂).symm t) (Φ u)) =
        c₀ • fun t : J ↦ carayolThetaCoord h₁ (pkg.θ₀ n₁) ((pkg.eT n₁).symm t) u := funext hθ_coord
    rw [hfun]; exact hc₁.smul hc₀.isUnit
  have h_base : (pkg.e (pkg.hκ.symm.mp n₁) u).left ≫ pkg.X.total.hom =
      (pkg.e (pkg.hκ.symm.mp n₂) (Φ u)).left ≫ pkg.X.total.hom := by
    rw [(pkg.e (pkg.hκ.symm.mp n₁) u).w, (pkg.e (pkg.hκ.symm.mp n₂) (Φ u)).w]; exact hη_eq
  exact pkg.X.embeds.eq_of_isHomogeneousCoords h_base hc₁' hc₂
    (pkg.X.lineBundle.exists_landsIn (pkg.e (pkg.hκ.symm.mp n₁) u).left)

end Lib.HilbertGalois.Carayol
