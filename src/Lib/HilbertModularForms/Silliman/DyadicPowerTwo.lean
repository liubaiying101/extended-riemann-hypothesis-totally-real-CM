module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.DyadicW1Helper
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Mathlib.RingTheory.Coalgebra.IsFrobenius

/-!
# Proof of `DyadicPowerTwoProp` (`BS2 Lemma 5.0`)

Proves `dyadicPowerTwo_of_seams`: for any `DyadicData F H` and `Θ_sharp` with
`IsStickelbergerSharpT F H D.S D.T Θ_sharp`, there exists `x ∈ (dyadicHiRing F H D.τ)⁰` with
`2^[F : ℚ] * x = algebraMap Θ_sharp`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

/-- **Contract `#7(c)` (`BS2 Lemma 5.0`):** `2^[F : ℚ] ∣ Θ^#` in `dyadicHiRing F H D.τ`, and the
quotient `x` is a non-zerodivisor. -/
theorem dyadicPowerTwo_of_seams
    (hEis : EisensteinConstTermProp)
    (hGeom : GeometricHMFEngineProp) :
    Lib.BrumerStark.DyadicPowerTwoProp := by
  classical
  intro F H _ _ _ _ _ _ _ _ D Θ_sharp hΘ
  by_cases hτ : D.τ = 1
  · exact dyadicPowerTwo_of_tau_eq_one D hτ Θ_sharp
  obtain ⟨P⟩ := nonempty_polarizationData (F := F)
  obtain ⟨D_alg, -, -⟩ := hGeom.geometricPackage 2 F P
  obtain ⟨𝔠, hadm, h𝔠_iff⟩ := exists_admissible_modulus_exact D.S D.hS_ram
  have h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 → v ∈ D.S := fun v hv ↦ (h𝔠_iff v).mp hv
  have hS_supp : (narrowRayModulus 𝔠).support = D.S := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal := fun v hv ↦
    D.hS_two v (hS_supp ▸ hv)
  have hT_p : ∀ v ∈ D.T, (2 : 𝓞 F) ∉ v.asIdeal := fun v hv h2 ↦
    Finset.disjoint_left.mp D.hST (D.hS_all v h2) hv
  set 𝔫 := wkLevel 𝔠 D.T ∅ .one
  have hpPart_𝔫 : pPartIdeal 2 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2
  have hT_ne : D.T.Nonempty := nonempty_of_noRootsOfUnityCongOne D.hT_cond1
  obtain ⟨t₀, ht₀⟩ := hT_ne
  obtain ⟨g₀, hg₀_unram, hg₀_notInf⟩ := exists_pUnram_not_CInfty_cusp (F := F) 2 (𝔫 := 𝔫) (t₀ := t₀)
    (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr ht₀) 𝔠.1)
    (by rw [hpPart_𝔫]; exact (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).1 t₀ ht₀)
  let mRoot : ℕ := cuspRootOrder 2 𝔫 * Nat.card (H ≃ₐ[F] H)
  have hmRoot_pos : 0 < mRoot := mul_pos (cuspRootOrder_pos 2 𝔫) Nat.card_pos
  obtain ⟨O', _, _, _, _, _, _, _, _, ξ, hξ⟩ :=
    exists_finite_dvr_adjoin_roots (p := 2) ℤ_[2] hmRoot_pos
  have hζ₀ : IsPrimitiveRoot (ξ ^ Nat.card (H ≃ₐ[F] H)) (cuspRootOrder 2 𝔫) := by
    have := hξ.pow_of_dvd (Nat.card_pos (α := H ≃ₐ[F] H)).ne' (dvd_mul_left _ _)
    rwa [Nat.mul_div_cancel _ Nat.card_pos] at this
  have hω : IsPrimitiveRoot (ξ ^ cuspRootOrder 2 𝔫) (Nat.card (H ≃ₐ[F] H)) := by
    have := hξ.pow_of_dvd (cuspRootOrder_pos 2 𝔫).ne' (dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ (cuspRootOrder_pos 2 𝔫)] at this
  obtain ⟨ζ, hζ, ιK, _, hιζ⟩ :=
    exists_canonical_embedding_with_primRoot (p := 2) O' (cuspRootOrder_pos 2 𝔫) hζ₀
  obtain ⟨W₁, hW₁_c, hW₁_0, -, hW₁_const⟩ :=
    dyadicW1_alg hEis P D_alg D hτ Θ_sharp hΘ 𝔠 hadm h𝔠 O' hζ ιK hιζ
  let R₁ := dyadicHiRingOver F H O' D.τ
  let K := FractionRing O'
  let E := dyadicHiChars D O' → K
  let Φ : R₁ →ₐ[O'] E := dyadicHiJointEvalK D O'
  have hΦ_inj : Function.Injective Φ := dyadicHiJointEvalK_injective D O' hω
  let xK : E := fun χ ↦ Φ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F
  let _ : Algebra R₁ E := Φ.toRingHom.toAlgebra
  have _ : IsScalarTower O' R₁ E := IsScalarTower.of_algebraMap_eq (fun c ↦ (Φ.commutes c).symm)
  have _ : IsScalarTower ℤ_[2] O' R₁ := inferInstance
  have _ : IsScalarTower ℤ_[2] R₁ E := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap ℤ_[2] E a = Φ (algebraMap ℤ_[2] R₁ a)
    rw [IsScalarTower.algebraMap_apply ℤ_[2] O' R₁, Φ.commutes, IsScalarTower.algebraMap_apply ℤ_[2] O' E]
  let B₁ : Submodule R₁ E := Submodule.span R₁ {(1 : E)}
  let B₂ : Submodule R₁ E := Submodule.span R₁ ({1, xK} : Set E)
  have hB₁_le : B₁ ≤ B₂ := Submodule.span_mono (by simp)
  have h1_mem : (1 : E) ∈ B₂ := Submodule.subset_span (by simp)
  have hxK_mem : xK ∈ B₂ := Submodule.subset_span (by simp)
  have hΦ_mem (r : R₁) : Φ r ∈ B₁ := by
    rw [show Φ r = r • (1 : E) from by change Φ r = Φ r * 1; rw [mul_one]]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  have hB₂_fin : Module.Finite R₁ B₂ :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite ({1, xK} : Set E)))
  have hqB₂_coeff (𝔪 : (Ideal (𝓞 F))⁰) : (D_alg.qexpAlg 1 𝔫 E W₁).coeff 𝔪 ∈ B₂ := by
    rw [hW₁_c 𝔪]; exact hB₁_le (hΦ_mem _)
  let qB₂ : QExpansion F B₂ := (fun 𝔪 ↦ ⟨_, hqB₂_coeff 𝔪⟩, fun _ ↦ ⟨xK, hxK_mem⟩)
  have hadmB₂ : IsAdmissibleWeight 2 1 𝔫 B₂ :=
    isAdmissibleWeight_of_isAdmissibleModulus 2 1 hadm (by rw [hpPart_𝔫]) B₂
  have hadmE : IsAdmissibleWeight 2 1 𝔫 E :=
    isAdmissibleWeight_of_isAdmissibleModulus 2 1 hadm (by rw [hpPart_𝔫]) E
  obtain ⟨W_B₂, hW_B₂⟩ := D_alg.qexpAlg_descent 1 le_rfl 𝔫 hadmB₂ hadmE
    (B₂.subtype.restrictScalars ℤ_[2]) Subtype.val_injective W₁ qB₂
    (Prod.ext (funext fun _ ↦ rfl) (funext fun c ↦ funext fun χ ↦ hW₁_0 c χ))
  have hconst_g₀ : D_alg.constAlg 1 𝔫 O' ζ hζ B₂ W_B₂ g₀ = 0 := by
    apply Subtype.ext
    have h1 := D_alg.constAlg_mapAlg hζ (f := B₂.subtype.restrictScalars O') W_B₂ g₀
    rw [show (B₂.subtype.restrictScalars O').restrictScalars ℤ_[2] = B₂.subtype.restrictScalars ℤ_[2] from rfl,
      hW_B₂] at h1
    change (B₂.subtype.restrictScalars O') (D_alg.constAlg 1 𝔫 O' ζ hζ B₂ W_B₂ g₀) = 0
    rw [← h1]; funext χ; rw [hW₁_const g₀ χ]
    change _ * cuspInftyCharVec P _ _ K _ g₀ = 0
    unfold cuspInftyCharVec; rw [dite_eq_right fun h ↦ absurd h hg₀_notInf, mul_zero]
  have hxK_in_B₁ : xK ∈ B₁ := by
    by_contra hnot
    let J : Submodule R₁ B₂ := B₁.comap B₂.subtype
    let Q := B₂ ⧸ J
    have hQ_nontriv : Nontrivial Q := by
      refine ⟨Submodule.Quotient.mk ⟨xK, hxK_mem⟩, 0, fun h0 ↦ hnot ?_⟩
      exact (Submodule.Quotient.mk_eq_zero J).mp h0
    have hR₁_nontriv : Nontrivial R₁ := by
      refine ⟨1, 0, fun h10 ↦ ?_⟩
      obtain ⟨a, b, hab⟩ := exists_pair_ne Q
      exact hab (by rw [← one_smul R₁ a, ← one_smul R₁ b, h10, zero_smul, zero_smul])
    have : IsLocalRing R₁ := isLocalRing_dyadicHiRingOver D O'
    let 𝔪 := IsLocalRing.maximalIdeal R₁
    let 𝔽 := R₁ ⧸ 𝔪
    let _ : Field 𝔽 := Ideal.Quotient.field 𝔪
    have hQ_fin : Module.Finite R₁ Q := Module.Finite.of_surjective J.mkQ J.mkQ_surjective
    have h𝔪Q_ne : 𝔪 • (⊤ : Submodule R₁ Q) ≠ ⊤ := fun htop ↦ by
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 (⊤ : Submodule R₁ Q)
        Module.Finite.fg_top htop.ge (IsLocalRing.ringJacobson_eq_maximalIdeal R₁).symm.le
      obtain ⟨a, b, hab⟩ := exists_pair_ne Q
      have ha : a = 0 := (Submodule.mem_bot R₁).mp (hbot ▸ Submodule.mem_top)
      have hb : b = 0 := (Submodule.mem_bot R₁).mp (hbot ▸ Submodule.mem_top)
      exact hab (ha.trans hb.symm)
    let Q' := Q ⧸ (𝔪 • (⊤ : Submodule R₁ Q))
    let qMap : B₂ →ₗ[R₁] Q' := (𝔪 • (⊤ : Submodule R₁ Q)).mkQ.comp J.mkQ
    let v₀ : Q' := qMap ⟨xK, hxK_mem⟩
    have hv₀_span : ∀ y : Q', ∃ r : R₁, r • v₀ = y := fun y ↦ by
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective J q
      rw [Submodule.mem_span_pair] at hb
      obtain ⟨r₁, r₂, hr⟩ := hb
      refine ⟨r₂, ?_⟩
      have hsub : (⟨b, hb⟩ : B₂) - r₂ • ⟨xK, hxK_mem⟩ ∈ J := by
        change b - r₂ • xK ∈ B₁
        rw [show b - r₂ • xK = r₁ • (1 : E) by linear_combination -hr]
        exact Submodule.smul_mem _ r₁ (Submodule.subset_span rfl)
      have h0 : J.mkQ ((⟨b, hb⟩ : B₂) - r₂ • ⟨xK, hxK_mem⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero J).mpr hsub
      have h0' : J.mkQ ⟨b, hb⟩ = r₂ • J.mkQ ⟨xK, hxK_mem⟩ :=
        sub_eq_zero.mp (by rw [← J.mkQ.map_smul, ← J.mkQ.map_sub]; exact h0)
      change (𝔪 • (⊤ : Submodule R₁ Q)).mkQ (r₂ • J.mkQ ⟨xK, hxK_mem⟩) = _
      rw [← h0']; rfl
    have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ h𝔪Q_ne <| eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨r, hr⟩ := hv₀_span ((𝔪 • (⊤ : Submodule R₁ Q)).mkQ q)
      rw [hv0, smul_zero] at hr
      exact (Submodule.Quotient.mk_eq_zero _).mp hr.symm
    have h2_mem : (2 : R₁) ∈ 𝔪 := by
      rw [IsLocalRing.mem_maximalIdeal]; intro hu
      have hfinZ : Module.Finite ℤ_[2] R₁ := moduleFinite_dyadicHiRingOver_padicInt O' D.τ
      have hsmul : (⊤ : Submodule ℤ_[2] R₁) ≤ IsLocalRing.maximalIdeal ℤ_[2] • (⊤ : Submodule ℤ_[2] R₁) :=
        fun r _ ↦ by
          have hp : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
            (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit
          rw [show r = (2 : ℤ_[2]) • ((hu.unit⁻¹ : R₁ˣ) * r) by
            rw [Algebra.smul_def, map_ofNat, ← mul_assoc, hu.mul_val_inv, one_mul]]
          exact Submodule.smul_mem_smul hp Submodule.mem_top
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[2])
        (⊤ : Submodule ℤ_[2] R₁) Module.Finite.fg_top hsmul
        (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[2]).symm.le
      exact one_ne_zero ((Submodule.mem_bot ℤ_[2]).mp (hbot ▸ (Submodule.mem_top : (1 : R₁) ∈ ⊤)))
    have h2_𝔽 : (2 : 𝔽) = 0 := by
      change Ideal.Quotient.mk 𝔪 (2 : R₁) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2_mem
    let _ : Module 𝔽 Q' :=
      { smul := fun a y ↦ Quotient.liftOn' a (fun r ↦ r • y) fun r₁ r₂ h ↦ by
          obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          change Submodule.Quotient.mk (r₁ • q) = Submodule.Quotient.mk (r₂ • q)
          rw [Submodule.Quotient.eq, ← sub_smul]
          have hm : r₁ - r₂ ∈ 𝔪 := Ideal.Quotient.eq.mp (Quotient.sound h)
          exact Submodule.smul_mem_smul hm Submodule.mem_top
        one_smul := fun y ↦ one_smul R₁ y
        mul_smul := fun a b y ↦ Quotient.inductionOn₂' a b fun r₁ r₂ ↦ mul_smul r₁ r₂ y
        smul_zero := fun a ↦ Quotient.inductionOn' a fun r ↦ smul_zero r
        smul_add := fun a y₁ y₂ ↦ Quotient.inductionOn' a fun r ↦ smul_add r y₁ y₂
        add_smul := fun a b y ↦ Quotient.inductionOn₂' a b fun r₁ r₂ ↦ add_smul r₁ r₂ y
        zero_smul := fun y ↦ zero_smul R₁ y }
    let toQ' : 𝔽 →ₗ[𝔽] Q' :=
      { toFun := fun a ↦ a • v₀, map_add' := fun a b ↦ add_smul a b v₀, map_smul' := fun a b ↦ mul_smul a b v₀ }
    have htoQ'_bij : Function.Bijective toQ' :=
      ⟨fun a b hab ↦ by
        by_contra hne
        have h0 : (a - b) • v₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
        have h1 := congrArg ((a - b)⁻¹ • ·) h0
        have hinv : (a - b)⁻¹ * (a - b) = (1 : 𝔽) := inv_mul_cancel₀ (G₀ := 𝔽) (sub_ne_zero.mpr hne)
        rw [smul_smul, hinv, one_smul, smul_zero] at h1
        exact hv₀_ne h1,
       fun y ↦ by obtain ⟨r, rfl⟩ := hv₀_span y; exact ⟨Ideal.Quotient.mk 𝔪 r, rfl⟩⟩
    let eQ' : Q' ≃ₗ[𝔽] 𝔽 := (LinearEquiv.ofBijective toQ' htoQ'_bij).symm
    have heQ'_v₀ : eQ' v₀ = 1 := by
      apply (LinearEquiv.ofBijective toQ' htoQ'_bij).injective
      rw [LinearEquiv.apply_symm_apply]; exact (one_smul 𝔽 v₀).symm
    let π : B₂ →ₗ[O'] 𝔽 :=
      { toFun := fun b ↦ eQ' (qMap b)
        map_add' := fun b₁ b₂ ↦ by simp
        map_smul' := fun c b ↦ by
          rw [← IsScalarTower.algebraMap_smul R₁ c b, map_smul]
          change eQ' (Ideal.Quotient.mk 𝔪 (algebraMap O' R₁ c) • qMap b) = _
          rw [eQ'.map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]; rfl }
    have hπ_B₁ (b : B₂) (hb : b.1 ∈ B₁) : π b = 0 := by
      change eQ' ((𝔪 • (⊤ : Submodule R₁ Q)).mkQ (Submodule.Quotient.mk b)) = 0
      rw [(Submodule.Quotient.mk_eq_zero J).mpr hb, LinearMap.map_zero, eQ'.map_zero]
    have hπ_xK : π ⟨xK, hxK_mem⟩ = 1 := heQ'_v₀
    let f₀ : D_alg.AlgHMF 1 𝔫 𝔽 := D_alg.mapAlg (π.restrictScalars ℤ_[2]) W_B₂
    let to𝔽Alg : PadicResidue 2 →ₐ[ℤ_[2]] 𝔽 :=
      Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal ℤ_[2]) (Algebra.ofId ℤ_[2] 𝔽) fun a ha ↦ by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha; rw [map_mul, map_natCast, Nat.cast_ofNat, h2_𝔽, zero_mul]
    let to𝔽 : PadicResidue 2 →ₗ[ℤ_[2]] 𝔽 := to𝔽Alg.toLinearMap
    let H_𝔫 : D_alg.AlgHMF 1 𝔫 𝔽 := D_alg.pullbackLevel 𝔫 (D_alg.mapAlg to𝔽 D_alg.hasseInv)
    have hq_eq : D_alg.qexpAlg 1 𝔫 𝔽 f₀ = D_alg.qexpAlg 1 𝔫 𝔽 H_𝔫 := by
      have hqW : D_alg.qexpAlg 1 𝔫 B₂ W_B₂ = qB₂ := by
        have h1 := D_alg.qexpAlg_mapAlg (B₂.subtype.restrictScalars ℤ_[2]) W_B₂
        rw [hW_B₂] at h1
        exact Prod.ext (funext fun 𝔪 ↦ Subtype.ext (congrFun (congrArg Prod.fst h1) 𝔪).symm)
          (funext fun c ↦ Subtype.ext ((congrFun (congrArg Prod.snd h1) c).symm.trans
            (funext fun χ ↦ hW₁_0 c χ)))
      rw [D_alg.qexpAlg_mapAlg, hqW, D_alg.qexpAlg_pullbackLevel, D_alg.qexpAlg_mapAlg, D_alg.qexpAlg_hasseInv]
      refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
      · change π ⟨_, hqB₂_coeff 𝔪⟩ = to𝔽 0
        rw [map_zero, hπ_B₁ _ (show (D_alg.qexpAlg 1 𝔫 E W₁).coeff 𝔪 ∈ B₁ by rw [hW₁_c 𝔪]; exact hΦ_mem _)]
      · change π ⟨xK, hxK_mem⟩ = to𝔽Alg 1
        rw [hπ_xK, map_one]
    have hadm𝔽 : IsAdmissibleWeight 2 1 𝔫 𝔽 := Or.inr (Or.inl fun b ↦ by
      rw [zsmul_eq_mul, Int.cast_ofNat, h2_𝔽, zero_mul])
    have hf₀_eq : f₀ = H_𝔫 := D_alg.qexpAlg_injective 1 le_rfl 𝔫 𝔽 hadm𝔽 hq_eq
    have h01 : (0 : 𝔽) = 1 := by
      have hL : D_alg.constAlg 1 𝔫 O' ζ hζ 𝔽 f₀ g₀ = 0 := by
        dsimp only [f₀]; rw [D_alg.constAlg_mapAlg hζ π W_B₂ g₀, hconst_g₀, map_zero]
      have hR : D_alg.constAlg 1 𝔫 O' ζ hζ 𝔽 H_𝔫 g₀ = 1 := by
        dsimp only [H_𝔫]
        rw [D_alg.constAlg_pullbackLevel 𝔫 hζ _ g₀, ite_eq_left hg₀_unram,
          D_alg.constAlg_hasseInv O' 𝔽 to𝔽 g₀]
        exact map_one to𝔽Alg
      rw [← hL, hf₀_eq, hR]
    exact zero_ne_one h01
  obtain ⟨x', hx'⟩ := Submodule.mem_span_singleton.mp hxK_in_B₁
  have hx'_eq : (2 : R₁) ^ Module.finrank ℚ F * x' =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp := by
    apply hΦ_inj; funext χ
    have h1 := congrFun hx' χ
    change Φ x' χ * 1 = Φ (algebraMap _ R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F at h1
    rw [mul_one] at h1
    have h2K : (2 : K) ^ Module.finrank ℚ F ≠ 0 := by
      have h2O : (2 : O') ≠ 0 := fun h0 ↦
        (by norm_num : (2 : ℤ_[2]) ≠ 0)
          (Ribet.algebraMap_padicInt_injective_of_dvr (O := O') (by rw [map_ofNat, map_zero]; exact h0))
      exact pow_ne_zero _ (fun h0 ↦ h2O (IsFractionRing.injective O' K (by rw [map_ofNat, map_zero]; exact h0)))
    rw [map_mul, map_pow, map_ofNat]
    change (2 : K) ^ Module.finrank ℚ F * Φ x' χ = _
    rw [h1, mul_div_cancel₀ _ h2K]
  obtain ⟨πHi, hπHi_mul, hπHi1⟩ := exists_dyadicHiRing_retraction (F := F) (H := H) O'
    Ribet.algebraMap_padicInt_injective_of_dvr D.τ
  let x : dyadicHiRing F H D.τ := πHi x'
  have hx_mul : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp := by
    have h1 := congrArg πHi hx'_eq
    have hbc2 : dyadicHiRingBaseChange (F := F) (H := H) O' D.τ ((2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F) =
        (2 : R₁) ^ Module.finrank ℚ F := by rw [map_pow, map_ofNat]
    have hbcΘ : dyadicHiRingBaseChange (F := F) (H := H) O' D.τ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp) =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp :=
      dyadicHiRingBaseChange_algebraMap O' D.τ Θ_sharp
    rw [← hbc2, hπHi_mul, ← hbcΘ, ← mul_one (dyadicHiRingBaseChange O' D.τ _), hπHi_mul, hπHi1, mul_one] at h1
    exact h1
  exact ⟨x, hx_mul, dyadicHiRing_mem_nonZeroDivisors_of_two_pow_mul_eq D hΘ hx_mul⟩

end Lib.HilbertModularForms.Silliman
