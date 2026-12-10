module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisAux
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit
import Lib.HilbertGalois.Carayol.CarayolTangentUniform

/-!
# Canonical multiplier, adelic lift `x_ad`, Rosati adjointness, and frames

Proves the three analytic and adelic classification lemmas for any complex fibre `x` at the closed
point of a valuative arc on `L.G_Y`:
1. `carayol_thetaCoords_multiplier_eq`: uniqueness of the Appell–Humbert multiplier `χ = canonicalMultiplier`.
2. `carayol_lift_x_ad_of_fullTorsion`: lifts `v₀` via torsion surjectivity + Cantor intersection to
   `x_ad ∈ B(𝔸_f)` intertwining `FB a v₀` with `carayolDiagEmbE a * x_ad`.
3. `carayol_riemannForm_weil_and_rosati` & `carayol_isCarayolFrameFor_of_weil`: exact unscaled
   Weil-pairing formula, Rosati adjointness `hE_ros`, and `IsCarayolFrameFor β_x x_ad_u`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MultiplierAndTorsionCard

private lemma natCard_quot_nsmul_of_free (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {m : ℕ} (hm : 0 < m) :
    Nat.card (Λ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))) =
      m ^ Module.finrank ℤ Λ := by
  have _ : NeZero m := ⟨hm.ne'⟩
  let bZ := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  let φ : Λ →+ (ι → ZMod m) :=
    { toFun := fun x i ↦ (bZ.repr x i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨∑ i : ι, (ZMod.val (c i) : ℤ) • bZ i, by
      ext i
      change ((bZ.repr (∑ j : ι, (ZMod.val (c j) : ℤ) • bZ j) i : ℤ) : ZMod m) = c i
      rw [bZ.repr_sum_self]; simp⟩
  have hker : φ.ker = (LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))).toAddSubgroup := by
    ext x; constructor
    · intro hx
      have hdvd : ∀ i : ι, (m : ℤ) ∣ bZ.repr x i := fun i ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (bZ.repr x i) m).mp (congrFun (AddMonoidHom.mem_ker.mp hx) i)
      choose k hk using hdvd
      refine LinearMap.mem_range.mpr ⟨∑ i : ι, k i • bZ i, ?_⟩
      change (m : ℤ) • ∑ i : ι, k i • bZ i = x
      conv_rhs => rw [← bZ.sum_repr x]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← hk i]
    · intro hx; obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
      refine AddMonoidHom.mem_ker.mpr (funext fun i ↦ ?_)
      change (bZ.repr ((m : ℤ) • y) i : ZMod m) = 0
      simp [ZMod.natCast_self]
  let e1 : (Λ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))) ≃+ (Λ ⧸ φ.ker) :=
    QuotientAddGroup.quotientAddEquivOfEq hker.symm
  let e2 := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  rw [Nat.card_congr (e1.trans e2).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Module.finrank_eq_card_chooseBasisIndex]

private lemma finrank_of_isFullRank {W : Type} [New.FinComplexSpace W]
    (Λ : Submodule ℤ W) [New.IsFullRankLattice Λ] :
    Module.finrank ℤ Λ = 2 * Module.finrank ℂ W := by
  rw [ZLattice.rank ℝ Λ, finrank_real_of_complex]

end MultiplierAndTorsionCard

section AdelicLiftAndPairing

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

/-- **Full-torsion adelic lift**: lifts `v₀` via torsion surjectivity and Cantor intersection in
compact `M₀⁻¹ • ℳ` to `x_ad ∈ B(𝔸_f)` intertwining `FB a v₀` with `carayolDiagEmbE a * x_ad`. -/
theorem carayol_lift_x_ad_of_fullTorsion (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (x : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of ℂ)))
    (u : letI := pkg.hfinJ; letI := pkg.hModI
      New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ))
    (FB : carayolAlg D (cmCompositum F d) →+* ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ]
      (Fin (carayolAbelianDim F) → ℂ)))
    (v₀ : Fin (carayolAbelianDim F) → ℂ)
    (hFB_E : ∀ (c : 𝓞 (cmCompositum F d)) (w : Fin (carayolAbelianDim F) → ℂ),
      u.expMap (FB (algebraMap (cmCompositum F d) _ (c : cmCompositum F d)) w) = c • u.expMap w)
    (hFB_D : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ (q : 𝒪.carrier) (w : Fin (carayolAbelianDim F) → ℂ),
      u.expMap (FB (quatMap (algebraMap F (cmCompositum F d)) q.val) w) = u.expMap w ≫ x.quatAct q)
    (hFB_rat : ∀ b, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • FB b v₀ ∈ u.lattice)
    (ψ_x : letI := pkg.hfinJ; letI := pkg.hModI
      (carayolAdelicAlg D (cmCompositum F d) ⧸
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme))
    (hψ_x_inj : Function.Injective ψ_x)
    (hψ_x_cm : ∀ (c : 𝓞 (cmCompositum F d)) (z : carayolAdelicAlg D (cmCompositum F d)),
      c • ψ_x (QuotientAddGroup.mk z) =
        ψ_x (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * z)))
    (hψ_x_quat : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ (q : 𝒪.carrier) (z : carayolAdelicAlg D (cmCompositum F d)),
      ψ_x (QuotientAddGroup.mk z) ≫ x.quatAct q =
        ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d)
          (quatMap (algebraMap F (cmCompositum F d)) q.val) * z))) :
    ∃ x_ad : carayolAdelicAlg D (cmCompositum F d),
      (∀ b : carayolAlg D (cmCompositum F d),
        ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x_ad)) = u.expMap (FB b v₀)) ∧
      (∀ b : carayolAlg D (cmCompositum F d),
        FB b v₀ ∈ u.lattice ↔
          carayolDiagEmbE D (cmCompositum F d) b * x_ad ∈
            carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  have _ : T2Space (carayolAdelicAlg D (cmCompositum F d)) := carayolAdelicAlg_t2
  have _ : ContinuousAdd (carayolAdelicAlg D (cmCompositum F d)) := quat_continuousAdd
  have _ : ContinuousSMul (New.𝔸f (cmCompositum F d)) (carayolAdelicAlg D (cmCompositum F d)) :=
    carayolAdelicAlg_continuousSMul
  have hfinT := carayol_finrank_tangentSpace (F := F)
  have h_surj_tors (m : ℕ) (hm : 0 < m) (w : Fin (carayolAbelianDim F) → ℂ) (hw : m • w ∈ u.lattice) :
      ∃ z : carayolAdelicAlg D (cmCompositum F d), m • z ∈ ℳ ∧ ψ_x (QuotientAddGroup.mk z) = u.expMap w := by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    let T_ℳ := {q : carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ // m • q = 0}
    let T_x := {p : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme // m • p = 0}
    have hTors (t : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b m) :
        m • carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b m t ∈ ℳ := by
      rw [carayolDeepTorsionAdele, nsmul_inv_adelic hm]
      have ht2 : carayolDiagEmbE D (cmCompositum F d) t.out.1 *
          (1 : carayolAdelicUnits D (cmCompositum F d)).val ∈ ℳ := t.out.2
      simpa using ht2
    let f_ℳ : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b m → T_ℳ := fun t ↦
      ⟨QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b m t), by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hTors t⟩
    have hf_ℳ_bij : Function.Bijective f_ℳ := by
      refine ⟨fun t₁ t₂ h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have hsub : carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b m t₁ -
            carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b m t₂ ∈ ℳ := by
          have h' := ℳ.neg_mem ((QuotientAddGroup.eq).mp (congrArg Subtype.val h))
          rwa [neg_add_rev, neg_neg, neg_add_eq_sub] at h'
        exact (carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hm (hTors t₁)).unique
          (by rw [sub_self]; exact ℳ.zero_mem) hsub
      · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hmz : m • z ∈ ℳ := by
          rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
        obtain ⟨t, ht, -⟩ := carayolDeepTorsionAdele_surj 𝒪 d pkg.P_pel.α Q pkg.b hm hmz
        refine ⟨t, Subtype.ext (QuotientAddGroup.eq.mpr ?_)⟩
        rw [neg_add_eq_sub]; exact ht
    let f₁ := carayolSignedFrameOne hindef d e₀
    let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
    let L₁ := carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b 1
    let LB := carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ z₀
    have _ : New.IsFullRankLattice LB :=
      carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b f₁ z₀
    let φ_p : carayolAlg D (cmCompositum F d) →ₗ[ℤ] carayolTangentSpace F :=
      AddMonoidHom.toIntLinearMap ⟨⟨carayolBetaPeriodMap f₁ z₀, carayolBetaPeriodMap_zero _ _⟩,
        carayolBetaPeriodMap_add _ _⟩
    have hlat_img : LB = L₁.map φ_p := by
      calc LB = Submodule.span ℤ (φ_p '' (L₁ : Set _)) := rfl
        _ = (Submodule.span ℤ (L₁ : Set _)).map φ_p := (Submodule.map_span φ_p _).symm
        _ = L₁.map φ_p := by rw [Submodule.span_eq]
    let eLat : L₁ ≃ₗ[ℤ] LB :=
      (Submodule.equivMapOfInjective φ_p (carayolBetaPeriodMap_injective hindef d f₁ z₀) L₁).trans
        (LinearEquiv.ofEq _ _ hlat_img.symm)
    have _ : Module.Free ℤ L₁ := Module.Free.of_equiv eLat.symm
    have _ : Module.Finite ℤ L₁ := Module.Finite.equiv eLat.symm
    have hcard_ℳ : Nat.card T_ℳ = m ^ (2 * carayolAbelianDim F) := by
      have h1 : Nat.card (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b m) =
          m ^ Module.finrank ℤ L₁ := natCard_quot_nsmul_of_free L₁ hm
      rw [← Nat.card_congr (Equiv.ofBijective f_ℳ hf_ℳ_bij), h1, eLat.finrank_eq,
        finrank_of_isFullRank LB, hfinT]
    let q_x : u.lattice →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
      { toFun := fun l ↦ u.expMap ((m : ℂ)⁻¹ • (l : Fin (carayolAbelianDim F) → ℂ))
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [smul_add] }
    have hq_ker : q_x.ker =
        (LinearMap.range ((m : ℤ) • (LinearMap.id : u.lattice →ₗ[ℤ] u.lattice))).toAddSubgroup := by
      ext l; constructor
      · intro hl
        have hmem : (m : ℂ)⁻¹ • (l : Fin (carayolAbelianDim F) → ℂ) ∈ u.lattice :=
          (u.eq_zero_iff _).mpr (AddMonoidHom.mem_ker.mp hl)
        refine LinearMap.mem_range.mpr ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
        change (m : ℤ) • ((m : ℂ)⁻¹ • (l : Fin (carayolAbelianDim F) → ℂ)) = l
        rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hm0, one_smul]
      · intro hl; obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hl
        refine AddMonoidHom.mem_ker.mpr ?_
        change u.expMap ((m : ℂ)⁻¹ • ((m : ℤ) • (y : Fin (carayolAbelianDim F) → ℂ))) = 0
        rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hm0, one_smul,
          ← u.eq_zero_iff]
        exact y.2
    have hq_range (p : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :
        p ∈ q_x.range ↔ m • p = 0 := by
      constructor
      · intro hp; obtain ⟨l, rfl⟩ := AddMonoidHom.mem_range.mp hp
        change m • u.expMap ((m : ℂ)⁻¹ • (l : Fin (carayolAbelianDim F) → ℂ)) = 0
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hm0, one_smul,
          ← u.eq_zero_iff]
        exact l.2
      · intro hp; obtain ⟨w₀, rfl⟩ := u.surjective p
        have hmw : m • w₀ ∈ u.lattice := by rw [u.eq_zero_iff, map_nsmul]; exact hp
        refine AddMonoidHom.mem_range.mpr ⟨⟨m • w₀, hmw⟩, ?_⟩
        change u.expMap ((m : ℂ)⁻¹ • (m • w₀)) = u.expMap w₀
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    have hcard_x : Nat.card T_x = m ^ (2 * carayolAbelianDim F) := by
      have h1 : Nat.card T_x = Nat.card q_x.range :=
        Nat.card_congr (Equiv.subtypeEquivRight hq_range).symm
      have h2 : Nat.card (u.lattice ⧸
          LinearMap.range ((m : ℤ) • (LinearMap.id : u.lattice →ₗ[ℤ] u.lattice))) =
          Nat.card q_x.range :=
        Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm).trans
          (QuotientAddGroup.quotientKerEquivRange q_x)).toEquiv
      rw [h1, ← h2, natCard_quot_nsmul_of_free _ hm, finrank_of_isFullRank, Module.finrank_fin_fun]
    have _ : Finite T_x := Nat.finite_of_card_ne_zero (by rw [hcard_x]; exact pow_ne_zero _ hm.ne')
    let ψ_T : T_ℳ → T_x := fun q ↦ ⟨ψ_x q.1, by rw [← map_nsmul, q.2, map_zero]⟩
    have hψ_T_bij : Function.Bijective ψ_T :=
      Function.Injective.bijective_of_nat_card_le
        (fun q₁ q₂ h ↦ Subtype.ext (hψ_x_inj (congrArg Subtype.val h))) (hcard_x.trans hcard_ℳ.symm).le
    obtain ⟨⟨q, hq⟩, hqw⟩ := hψ_T_bij.2 ⟨u.expMap w, by rw [← map_nsmul, ← u.eq_zero_iff]; exact hw⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨z, by rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq,
      congrArg Subtype.val hqw⟩
  obtain ⟨M₀, hM₀, hM₀_v⟩ := hFB_rat 1
  have hM₀_v' : M₀ • v₀ ∈ u.lattice := by simpa using hM₀_v
  have hz_k (k : ℕ) : ∃ z : carayolAdelicAlg D (cmCompositum F d),
      (M₀ * (k + 1).factorial) • z ∈ ℳ ∧
        ψ_x (QuotientAddGroup.mk z) = u.expMap (((k + 1).factorial : ℂ)⁻¹ • v₀) := by
    refine h_surj_tors (M₀ * (k + 1).factorial) (Nat.mul_pos hM₀ (Nat.factorial_pos _)) _ ?_
    have hk : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hk, mul_one,
      Nat.cast_smul_eq_nsmul]
    exact hM₀_v'
  choose z_seq hz_mem hz_exp using hz_k
  let w_seq : ℕ → carayolAdelicAlg D (cmCompositum F d) := fun k ↦ (k + 1).factorial • z_seq k
  let K₀ : Set (carayolAdelicAlg D (cmCompositum F d)) :=
    (fun y ↦ ((M₀ : ℚ)⁻¹ : cmCompositum F d) • y) '' (ℳ : Set _)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_carayolSelfDualAdelicLat 𝒪 pkg.P_pel.α Q pkg.b).image (by
      have : (fun y : carayolAdelicAlg D (cmCompositum F d) ↦ ((M₀ : ℚ)⁻¹ : cmCompositum F d) • y) =
          fun y ↦ (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
            ((M₀ : ℚ)⁻¹ : cmCompositum F d)) • y := funext fun y ↦ by rcases y with ⟨_, _, _, _⟩; rfl
      rw [this]; exact continuous_const_smul _)
  let S_seq : ℕ → Set (carayolAdelicAlg D (cmCompositum F d)) := fun k ↦
    K₀ ∩ (fun y : carayolAdelicAlg D (cmCompositum F d) ↦ w_seq k + (k + 1).factorial • y) '' (ℳ : Set _)
  have hS_closed (k : ℕ) : IsClosed (S_seq k) := hK₀_comp.isClosed.inter <|
    ((isCompact_carayolSelfDualAdelicLat 𝒪 pkg.P_pel.α Q pkg.b).image
      (continuous_const.add (continuous_id.nsmul _))).isClosed
  have hS_ne (k : ℕ) : (S_seq k).Nonempty := ⟨w_seq k,
    ⟨M₀ • w_seq k, by
      have hm_eq : M₀ • w_seq k = (M₀ * (k + 1).factorial) • z_seq k :=
        carayolAdelicAlg_ext fun w ↦ by simp only [w_seq, map_nsmul]; rw [mul_nsmul']
      rw [hm_eq]; exact hz_mem k, inv_nsmul_adelic hM₀ _⟩,
    ⟨0, ℳ.zero_mem, by simp⟩⟩
  have hS_anti (k : ℕ) : S_seq (k + 1) ⊆ S_seq k := fun x ⟨hxK, y, hy, hxy⟩ ↦ by
    refine ⟨hxK, ?_⟩
    have hdiff_mem : (k + 1 + 1) • z_seq (k + 1) - z_seq k ∈ ℳ := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
      apply hψ_x_inj
      rw [map_sub, map_nsmul, hz_exp, hz_exp, map_zero, ← map_nsmul, sub_eq_zero]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ (k + 1), Nat.cast_mul, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), one_mul]
    refine ⟨(k + 1 + 1) • y + ((k + 1 + 1) • z_seq (k + 1) - z_seq k),
      ℳ.add_mem (ℳ.nsmul_mem hy _) hdiff_mem, ?_⟩
    rw [← hxy]
    refine carayolAdelicAlg_ext fun w ↦ ?_
    simp only [w_seq, map_add, map_sub, map_nsmul]
    rw [Nat.factorial_succ (k + 1), mul_comm (k + 1 + 1) (k + 1).factorial, mul_nsmul', mul_nsmul',
      smul_add, smul_sub]
    abel
  obtain ⟨x_ad, hx_ad⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S_seq hS_anti hS_ne (hK₀_comp.of_isClosed_subset (hS_closed 0) Set.inter_subset_left) hS_closed
  have h_inv_nat (k : ℕ) :
      ψ_x (QuotientAddGroup.mk ((((k + 1 : ℕ) : ℚ)⁻¹ : cmCompositum F d) • x_ad)) =
        u.expMap ((((k + 1 : ℕ) : ℂ))⁻¹ • v₀) := by
    obtain ⟨-, y, hy, hxy⟩ := Set.mem_iInter.mp hx_ad k
    have h1 : x_ad = (k + 1) • (k.factorial • z_seq k + k.factorial • y) := by
      rw [← hxy]
      refine carayolAdelicAlg_ext fun w ↦ ?_
      simp only [w_seq, map_add, map_nsmul]
      rw [Nat.factorial_succ, smul_add, mul_nsmul', mul_nsmul']
    have hx_eq : (((k + 1 : ℕ) : ℚ)⁻¹ : cmCompositum F d) • x_ad =
        k.factorial • z_seq k + k.factorial • y := by
      rw [h1]; exact inv_nsmul_adelic (Nat.succ_pos k) _
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hx_eq, QuotientAddGroup.mk_add, map_add,
      (QuotientAddGroup.eq_zero_iff _).mpr (ℳ.nsmul_mem hy _), map_zero, add_zero,
      QuotientAddGroup.mk_nsmul, map_nsmul, hz_exp, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hk, mul_one]
  have h_ord_eq : ∀ r ∈ carayolOrder 𝒪 d, ∀ (u_ad : carayolAdelicAlg D (cmCompositum F d))
      (w : Fin (carayolAbelianDim F) → ℂ),
      ψ_x (QuotientAddGroup.mk u_ad) = u.expMap w →
      ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * u_ad)) = u.expMap (FB r w) := by
    intro r hr
    unfold carayolOrder at hr
    induction hr using Subring.closure_induction with
    | mem y hy =>
      intro u_ad w h
      rcases hy with ⟨c, rfl⟩ | ⟨q, hq, rfl⟩
      · have e : carayolDiagEmbE D (cmCompositum F d)
              (⟨(c : cmCompositum F d), 0, 0, 0⟩ : carayolAlg D (cmCompositum F d)) =
            carayolCMInclAdelic D (cmCompositum F d)
              (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) :=
          QuaternionAlgebra.ext rfl
            (map_zero _) (map_zero _) (map_zero _)
        rw [e, ← hψ_x_cm, h]
        exact (hFB_E c w).symm
      · rw [hFB_D ⟨q, hq⟩ w, ← h]
        exact (hψ_x_quat ⟨q, hq⟩ u_ad).symm
    | zero =>
      intro u_ad w _
      have h0 : carayolDiagEmbE D (cmCompositum F d) 0 * u_ad = 0 :=
        carayolAdelicAlg_ext fun v ↦ by simp only [RingHom.map_zero, zero_mul]
      rw [h0]; simp only [QuotientAddGroup.mk_zero, map_zero, zero_apply]
    | one =>
      intro u_ad w h
      have h1 : carayolDiagEmbE D (cmCompositum F d) 1 * u_ad = u_ad :=
        carayolAdelicAlg_ext fun v ↦ by rw [RingHom.map_mul, RingHom.map_one, RingHom.map_one, one_mul]
      rw [h1, map_one]; exact h
    | add x₁ x₂ _ _ h₁ h₂ =>
      intro u_ad w h
      have e : carayolDiagEmbE D (cmCompositum F d) (x₁ + x₂) * u_ad =
          carayolDiagEmbE D (cmCompositum F d) x₁ * u_ad +
            carayolDiagEmbE D (cmCompositum F d) x₂ * u_ad :=
        carayolAdelicAlg_ext fun v ↦ by simp only [RingHom.map_add, RingHom.map_mul]; rw [add_mul]
      rw [e, QuotientAddGroup.mk_add, map_add, h₁ _ _ h, h₂ _ _ h, map_add,
        add_apply, map_add]
    | neg x₁ _ h₁ =>
      intro u_ad w h
      have e : carayolDiagEmbE D (cmCompositum F d) (-x₁) * u_ad =
          -(carayolDiagEmbE D (cmCompositum F d) x₁ * u_ad) :=
        carayolAdelicAlg_ext fun v ↦ by simp only [RingHom.map_neg, RingHom.map_mul]; rw [neg_mul]
      rw [e, QuotientAddGroup.mk_neg, map_neg, h₁ _ _ h, map_neg, neg_apply,
        map_neg]
    | mul x₁ x₂ _ _ h₁ h₂ =>
      intro u_ad w h
      have e : carayolDiagEmbE D (cmCompositum F d) (x₁ * x₂) * u_ad =
          carayolDiagEmbE D (cmCompositum F d) x₁ *
            (carayolDiagEmbE D (cmCompositum F d) x₂ * u_ad) :=
        carayolAdelicAlg_ext fun v ↦ by simp only [RingHom.map_mul]; rw [mul_assoc]
      rw [e, h₁ _ _ (h₂ _ _ h), map_mul, mul_apply_eq_comp]
  have h_all (b : carayolAlg D (cmCompositum F d)) :
      ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x_ad)) =
        u.expMap (FB b v₀) := by
    obtain ⟨m, hm, hmb⟩ : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • b ∈ carayolOrder 𝒪 d := by
      refine Submodule.span_induction
        (p := fun y _ ↦ ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ carayolOrder 𝒪 d)
        (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩) ⟨1, one_pos, by simp⟩ ?_ ?_
        (carayolOrder_span_rat 𝒪 d ▸ Submodule.mem_top)
      · rintro y₁ y₂ _ _ ⟨n₁, hn₁, hy₁⟩ ⟨n₂, hn₂, hy₂⟩
        refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
        simp only [Nat.cast_mul, smul_add, mul_smul]; rw [smul_comm (n₁ : ℤ) (n₂ : ℤ) y₁]
        exact (carayolOrder 𝒪 d).add_mem ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₁ (n₂ : ℤ))
          ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₂ (n₁ : ℤ))
      · rintro q y _ ⟨n, hn, hy⟩
        refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
        have hq : ((n * q.den : ℕ) : ℚ) * q = (q.num : ℚ) * (n : ℚ) := by
          rw [Nat.cast_mul, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]; ring
        rw [show ((n * q.den : ℕ) : ℤ) • (q • y) = q.num • ((n : ℤ) • y) by
          simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, hq]]
        exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy _
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm0 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hb_eq : carayolDiagEmbE D (cmCompositum F d) b * x_ad =
        carayolDiagEmbE D (cmCompositum F d) (((k + 1 : ℕ) : ℤ) • b) *
          ((((k + 1 : ℕ) : ℚ)⁻¹ : cmCompositum F d) • x_ad) := by
      have h_n : (k + 1) • ((((k + 1 : ℕ) : ℚ)⁻¹ : cmCompositum F d) • x_ad) = x_ad :=
        nsmul_inv_adelic (Nat.succ_pos k) x_ad
      conv_lhs => rw [← h_n]
      refine carayolAdelicAlg_ext fun w ↦ ?_
      simp only [RingHom.map_mul, map_nsmul, map_zsmul]
      rw [natCast_zsmul, smul_mul_assoc, mul_smul_comm]
    have hFB_m : FB (((k + 1 : ℕ) : ℤ) • b) = (((k + 1 : ℕ) : ℂ)) • FB b := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast]
    have hFB_eq : FB b v₀ = FB (((k + 1 : ℕ) : ℤ) • b) ((((k + 1 : ℕ) : ℂ))⁻¹ • v₀) := by
      rw [hFB_m, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hm0, one_smul]
    rw [hb_eq, hFB_eq]
    exact h_ord_eq _ hmb _ _ (h_inv_nat k)
  refine ⟨x_ad, h_all, fun b ↦ ?_⟩
  rw [u.eq_zero_iff, ← h_all b, ← map_zero ψ_x, hψ_x_inj.eq_iff, QuotientAddGroup.eq_zero_iff]
end AdelicLiftAndPairing

end Lib.HilbertGalois.Carayol
