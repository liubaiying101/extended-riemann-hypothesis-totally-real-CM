module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFD
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFDSetup
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.TypeStar

/-!
# Proof that `(DualMod A T)_𝔮` is Free of Rank One over `Q := T_𝔮`

Applies `dualMod_ideal_reduction` and `UniqueFactorizationMonoid.induction_on_prime` with
height-1 prime cancellation to prove `dualMod_local_free_rank_one`.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

noncomputable section

/-- Core local UFD theorem: for a finite free extension `T` of a local UFD `A` and a prime `𝔮`
of `T` whose localization `Q := Localization.AtPrime 𝔮` is Noetherian and a UFD,
`LocalizedModule 𝔮.primeCompl (DualMod A T)` is free of rank `1` over `Q`. -/
private theorem dualMod_local_free_rank_one_aux {A T : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing T] [IsDomain T] [Algebra A T] (hinj : Function.Injective (algebraMap A T))
    [Algebra.IsIntegral A T] [Module.Finite A T] [Module.Free A T]
    (𝔮 : Ideal T) [𝔮.IsPrime]
    [IsNoetherianRing (Localization.AtPrime 𝔮)]
    [UniqueFactorizationMonoid (Localization.AtPrime 𝔮)]
    [FaithfulSMul A (FractionRing T)]
    [Algebra (FractionRing A) (FractionRing T)]
    [IsScalarTower A (FractionRing A) (FractionRing T)]
    [Algebra (Localization.AtPrime 𝔮) (FractionRing T)]
    [IsScalarTower T (Localization.AtPrime 𝔮) (FractionRing T)]
    [Module T (DualMod (FractionRing A) (FractionRing T))]
    [IsScalarTower T (FractionRing T) (DualMod (FractionRing A) (FractionRing T))]
    [Module (Localization.AtPrime 𝔮) (DualMod (FractionRing A) (FractionRing T))]
    [IsScalarTower (Localization.AtPrime 𝔮) (FractionRing T)
      (DualMod (FractionRing A) (FractionRing T))]
    [IsScalarTower T (Localization.AtPrime 𝔮)
      (DualMod (FractionRing A) (FractionRing T))]
    (hTQL : ∀ t : T, algebraMap (Localization.AtPrime 𝔮) (FractionRing T)
      (algebraMap T (Localization.AtPrime 𝔮) t) = algebraMap T (FractionRing T) t) :
    Nonempty (LocalizedModule 𝔮.primeCompl (DualMod A T) ≃ₗ[Localization.AtPrime 𝔮]
      Localization.AtPrime 𝔮) := by
  classical
  let Q := Localization.AtPrime 𝔮
  let K := FractionRing A
  let L := FractionRing T
  have hinj_TL : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have hinj_AK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hAKL : ∀ a : A, algebraMap K L (algebraMap A K a) = algebraMap T L (algebraMap A T a) :=
    fun a ↦ by rw [← IsScalarTower.algebraMap_apply A K L a, IsScalarTower.algebraMap_apply A T L a]
  have hinj_TQ : Function.Injective (algebraMap T Q) :=
    IsLocalization.injective Q 𝔮.primeCompl_le_nonZeroDivisors
  have hinj_QL : Function.Injective (algebraMap Q L) := by
    intro q₁ q₂ hq
    obtain ⟨⟨t₁, u₁⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl q₁
    obtain ⟨⟨t₂, u₂⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl q₂
    have hm (t : T) (u : 𝔮.primeCompl) :
        algebraMap Q L (IsLocalization.mk' Q t u) * algebraMap T L u.1 = algebraMap T L t := by
      rw [← hTQL u.1, ← hTQL t, ← map_mul, mul_comm, IsLocalization.mk'_spec']
    have hmul : algebraMap T L (t₁ * u₂.1) = algebraMap T L (t₂ * u₁.1) := by
      calc algebraMap T L (t₁ * u₂.1)
          = (algebraMap Q L (IsLocalization.mk' Q t₁ u₁) * algebraMap T L u₁.1) *
              algebraMap T L u₂.1 := by rw [hm, map_mul]
        _ = (algebraMap Q L (IsLocalization.mk' Q t₂ u₂) * algebraMap T L u₂.1) *
              algebraMap T L u₁.1 := by rw [mul_assoc, mul_assoc, hq]; ring
        _ = algebraMap T L (t₂ * u₁.1) := by rw [hm, map_mul]
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm u₁.1, mul_comm u₂.1, hinj_TL hmul])
  let ι := Module.Free.ChooseBasisIndex A T
  let : Fintype ι := Fintype.ofFinite ι
  let r := Fintype.card ι
  let b : Module.Basis (Fin r) A T :=
    (Module.Free.chooseBasis A T).reindex (Fintype.equivFin ι)
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    let : IsEmpty (Fin r) := hr0 ▸ inferInstance
    exact one_ne_zero (show (1 : T) = 0 by simpa using (b.sum_repr (1 : T)).symm)
  let bL : Module.Basis (Fin r) K L := basisFractionRing (K := K) (L := L) b
  let toField := dualModToField (K := K) (L := L) b
  have htoFieldLoc_units : ∀ s : 𝔮.primeCompl,
      IsUnit (algebraMap T (Module.End T (DualMod K L)) s.1) := fun s ↦ by
    let u : Lˣ := Units.mk0 (algebraMap T L s.1) fun h0 ↦
      nonZeroDivisors.ne_zero (𝔮.primeCompl_le_nonZeroDivisors s.2)
        (hinj_TL (h0.trans (map_zero _).symm))
    let inv : Module.End T (DualMod K L) :=
      { toFun := fun ψ ↦ u⁻¹ • ψ
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun t ψ ↦ by
          change u⁻¹ • (t • ψ) = t • (u⁻¹ • ψ)
          simp only [← algebraMap_smul L t, Units.smul_def, smul_smul, mul_comm] }
    refine ⟨⟨algebraMap T (Module.End T (DualMod K L)) s.1, inv,
      LinearMap.ext fun ψ ↦ by
        change s.1 • (u⁻¹ • ψ) = ψ
        rw [← algebraMap_smul L s.1]
        change (u : L) • (u⁻¹ • ψ) = ψ
        rw [← Units.smul_def u, smul_inv_smul],
      LinearMap.ext fun ψ ↦ by
        change u⁻¹ • (s.1 • ψ) = ψ
        rw [← algebraMap_smul L s.1]
        change u⁻¹ • ((u : L) • ψ) = ψ
        rw [← Units.smul_def u, inv_smul_smul]⟩, rfl⟩
  let toFieldLoc : LocalizedModule 𝔮.primeCompl (DualMod A T) →ₗ[Q] DualMod K L :=
    IsLocalizedModule.lift 𝔮.primeCompl (LocalizedModule.mkLinearMap 𝔮.primeCompl (DualMod A T))
      toField htoFieldLoc_units
  have hto_mk (φ : DualMod A T) : toFieldLoc (LocalizedModule.mk φ 1) = toField φ :=
    IsLocalizedModule.lift_apply 𝔮.primeCompl
      (LocalizedModule.mkLinearMap 𝔮.primeCompl (DualMod A T)) toField htoFieldLoc_units φ
  have hact_mk (w : DualMod A T) (u : 𝔮.primeCompl) :
      (algebraMap T L u.1) • toFieldLoc (LocalizedModule.mk w u) = toField w := by
    have h1 : (algebraMap T L u.1) • toFieldLoc (LocalizedModule.mk w u) =
        (algebraMap T Q u.1) • toFieldLoc (LocalizedModule.mk w u) := by
      rw [← hTQL u.1, algebraMap_smul L (algebraMap T Q u.1)]
    rw [h1, ← toFieldLoc.map_smul, algebraMap_smul, show u.1 • LocalizedModule.mk w u =
        LocalizedModule.mk w 1 from by
        rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def u w, LocalizedModule.mk_cancel],
      hto_mk]
  have htoFieldLoc_inj : Function.Injective toFieldLoc := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    induction m using LocalizedModule.induction_on with
    | h φ s =>
    rw [LinearMap.mem_ker] at hm
    have h0 : (algebraMap T L s.1) • toFieldLoc (LocalizedModule.mk φ s) = 0 := by rw [hm, smul_zero]
    rw [hact_mk] at h0
    rw [show φ = 0 from dualModToField_injective b
      (h0.trans (map_zero (dualModToField (K := K) (L := L) b)).symm)]
    simp
  obtain ⟨J, y, ⟨eMJ⟩, hJ_no_ht1, hmem_J_iff⟩ := dualMod_ideal_reduction (Q := Q)
    𝔮 (Localization.isLocalization) hinj_TQ hinj_QL hr b toFieldLoc htoFieldLoc_inj hto_mk
  -- Cancel prime factors of `a₀ : A` to show `y ∈ LinearMap.range toFieldLoc`.
  have hstep : ∀ a : A, a ≠ 0 →
      (algebraMap A L a) • y ∈ LinearMap.range toFieldLoc → y ∈ LinearMap.range toFieldLoc := by
    intro a
    refine UniqueFactorizationMonoid.induction_on_prime a (fun h0 _ ↦ absurd rfl h0)
      (fun u hu _ ⟨m, hm⟩ ↦ ?_) (fun b₀ ϖ hb₀0 hϖ ih _ hmem ↦ ?_)
    · refine ⟨(algebraMap T Q (algebraMap A T hu.unit⁻¹.1)) • m, ?_⟩
      rw [map_smul, ← algebraMap_smul L (algebraMap T Q (algebraMap A T hu.unit⁻¹.1)),
        hTQL, ← IsScalarTower.algebraMap_apply A T L, hm, smul_smul, ← map_mul,
        show hu.unit⁻¹.1 * u = 1 by simp, map_one, one_smul]
    · by_cases hb' : (algebraMap A L b₀) • y ∈ LinearMap.range toFieldLoc
      · exact ih hb₀0 hb'
      · exfalso
        let y₁ : DualMod K L := (algebraMap A L b₀) • y
        have hϖy₁ : (algebraMap A L ϖ) • y₁ ∈ LinearMap.range toFieldLoc := by
          rwa [show (algebraMap A L ϖ) • y₁ = (algebraMap A L (ϖ * b₀)) • y by
            rw [map_mul, smul_smul]]
        obtain ⟨m₀, hm₀⟩ := hϖy₁
        induction m₀ using LocalizedModule.induction_on with
        | h z₀ s =>
        have hs_eq : toField z₀ = (algebraMap T L s.1 * algebraMap A L ϖ) • y₁ := by
          have h1 : (algebraMap T L s.1) • toFieldLoc (LocalizedModule.mk z₀ s) = toField z₀ :=
            hact_mk z₀ s
          rw [← h1, hm₀, smul_smul]
        let p : Ideal A := Ideal.span {ϖ}
        have hp_prime : p.IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
        let I_T : Ideal T :=
          { carrier := {t : T | ∃ c : A, c ∉ p ∧ ∃ w : DualMod A T,
              (algebraMap A T c * t) • z₀ = (algebraMap A T ϖ) • w}
            zero_mem' := ⟨1, fun h ↦ hp_prime.ne_top
              (Ideal.eq_top_of_isUnit_mem p h isUnit_one), 0, by simp⟩
            add_mem' := fun {t₁ t₂} ⟨c₁, hc₁, w₁, hw₁⟩ ⟨c₂, hc₂, w₂, hw₂⟩ ↦
              ⟨c₁ * c₂, hp_prime.mul_notMem hc₁ hc₂,
                (algebraMap A T c₂) • w₁ + (algebraMap A T c₁) • w₂, by
                have h1 : (algebraMap A T (c₁ * c₂) * (t₁ + t₂)) • z₀ =
                    (algebraMap A T c₂) • ((algebraMap A T c₁ * t₁) • z₀) +
                    (algebraMap A T c₁) • ((algebraMap A T c₂ * t₂) • z₀) := by
                  rw [map_mul, mul_add, add_smul]
                  exact congrArg₂ (· + ·)
                    (by rw [← mul_smul]; congr 1; ring)
                    (by rw [← mul_smul]; congr 1; ring)
                rw [h1, hw₁, hw₂, smul_add, smul_comm (algebraMap A T c₂),
                  smul_comm (algebraMap A T c₁)]⟩
            smul_mem' := fun t₀ {t} ⟨c, hc, w, hw⟩ ↦ ⟨c, hc, t₀ • w, by
              change (algebraMap A T c * (t₀ * t)) • z₀ = (algebraMap A T ϖ) • (t₀ • w)
              rw [mul_left_comm, mul_smul, hw, smul_comm]⟩ }
        let S₀ : Submonoid T :=
          { carrier := {x : T | ∃ c : A, c ∉ p ∧ ∃ v ∈ 𝔮.primeCompl, x = algebraMap A T c * v}
            one_mem' := ⟨1, fun h ↦ hp_prime.ne_top
              (Ideal.eq_top_of_isUnit_mem p h isUnit_one), 1, 𝔮.primeCompl.one_mem, by simp⟩
            mul_mem' := fun ⟨c₁, hc₁, v₁, hv₁, h₁⟩ ⟨c₂, hc₂, v₂, hv₂, h₂⟩ ↦
              ⟨c₁ * c₂, hp_prime.mul_notMem hc₁ hc₂,
                v₁ * v₂, 𝔮.primeCompl.mul_mem hv₁ hv₂, by rw [h₁, h₂, map_mul]; ring⟩ }
        have hdisj : ¬ Disjoint (S₀ : Set T) I_T → False := by
          intro hnot
          rw [Set.not_disjoint_iff] at hnot
          obtain ⟨x, ⟨c₁, hc₁, v, hv, rfl⟩, ⟨c₂, hc₂, w, hw⟩⟩ := hnot
          have hcc : ¬ ϖ ∣ c₂ * c₁ := fun hd ↦
            (hp_prime.mul_notMem hc₂ hc₁) (Ideal.mem_span_singleton.mpr hd)
          have hmul_vec : ∀ i : Fin r, (c₂ * c₁) * (v • z₀).toFun (b i) = ϖ * w.toFun (b i) := by
            intro i
            have h' := congrArg (fun φ : DualMod A T ↦ φ.toFun (b i)) hw
            have lhs_eq : ((algebraMap A T c₂ * (algebraMap A T c₁ * v)) • z₀).toFun (b i) =
                (c₂ * c₁) * (v • z₀).toFun (b i) := by
              rw [← mul_assoc, ← map_mul, DualMod.smul_toFun, mul_assoc,
                ← Algebra.smul_def, z₀.toFun.map_smul, smul_eq_mul, ← DualMod.smul_toFun]
            have rhs_eq : ((algebraMap A T ϖ) • w).toFun (b i) = ϖ * w.toFun (b i) := by
              rw [DualMod.smul_toFun, ← Algebra.smul_def, w.toFun.map_smul, smul_eq_mul]
            exact lhs_eq.symm.trans (h'.trans rhs_eq)
          obtain ⟨wvec, hwvec⟩ := prime_dvd_vec_of_mul hϖ hcc hmul_vec
          let w₂ : DualMod A T := ⟨b.constr ℕ wvec⟩
          have hw₂_eq : v • z₀ = (algebraMap A T ϖ) • w₂ := by
            ext : 1; apply b.ext; intro i
            rw [hwvec i, DualMod.smul_toFun, ← Algebra.smul_def, w₂.toFun.map_smul, smul_eq_mul,
              show w₂.toFun (b i) = wvec i from b.constr_basis ℕ wvec i]
          have hto_eq : (algebraMap T L (v * s.1) * algebraMap A L ϖ) • y₁ =
              (algebraMap A L ϖ) • toField w₂ := by
            rw [map_mul, mul_assoc, ← smul_smul, ← hs_eq, algebraMap_smul L v,
              ← toField.map_smul, hw₂_eq, toField.map_smul,
              ← algebraMap_smul L (algebraMap A T ϖ), IsScalarTower.algebraMap_apply A T L]
          have hϖL : algebraMap A L ϖ ≠ 0 := fun h ↦
            hϖ.ne_zero (hinj ((IsFractionRing.injective T L
              (by simpa [IsScalarTower.algebraMap_apply A T L] using h)).trans
              (map_zero (algebraMap A T)).symm))
          have hy₁_eq : (algebraMap T L (v * s.1)) • y₁ = toField w₂ := by
            have h2 := congrArg ((algebraMap A L ϖ)⁻¹ • ·) hto_eq
            rw [smul_smul (algebraMap A L ϖ)⁻¹ (algebraMap T L (v * s.1) * algebraMap A L ϖ) y₁,
              mul_left_comm, inv_mul_cancel₀ hϖL, mul_one,
              smul_smul (algebraMap A L ϖ)⁻¹ (algebraMap A L ϖ) (toField w₂),
              inv_mul_cancel₀ hϖL, one_smul] at h2
            exact h2
          apply hb'
          refine ⟨LocalizedModule.mk w₂ ⟨v * s.1, 𝔮.primeCompl.mul_mem hv s.2⟩, ?_⟩
          have hinv : toFieldLoc (LocalizedModule.mk w₂ ⟨v * s.1, 𝔮.primeCompl.mul_mem hv s.2⟩) =
              y₁ := by
            have hvsL : algebraMap T L (v * s.1) ≠ 0 := fun h ↦
              nonZeroDivisors.ne_zero
                (𝔮.primeCompl_le_nonZeroDivisors (𝔮.primeCompl.mul_mem hv s.2))
                (hinj_TL (h.trans (map_zero (algebraMap T L)).symm))
            have hact : (algebraMap T L (v * s.1)) •
                toFieldLoc (LocalizedModule.mk w₂ ⟨v * s.1, 𝔮.primeCompl.mul_mem hv s.2⟩) =
                toField w₂ := hact_mk w₂ ⟨v * s.1, 𝔮.primeCompl.mul_mem hv s.2⟩
            have h2 := congrArg ((algebraMap T L (v * s.1))⁻¹ • ·) (hact.trans hy₁_eq.symm)
            rwa [smul_smul, smul_smul, inv_mul_cancel₀ hvsL, one_smul, one_smul] at h2
          exact hinv
        by_cases hdisj' : Disjoint (S₀ : Set T) I_T
        · obtain ⟨𝔮'', h𝔮''_prime, hI_le, hS_disj⟩ :=
            exists_prime_le_of_disjoint_submonoid I_T S₀ hdisj'
          have hcomap : 𝔮''.comap (algebraMap A T) = p := by
            apply le_antisymm
            · intro c hc
              by_contra hnc
              exact hS_disj.le_bot ⟨⟨c, hnc, 1, 𝔮.primeCompl.one_mem, by simp⟩, hc⟩
            · rw [Ideal.span_le, Set.singleton_subset_iff]
              exact hI_le ⟨1, fun h ↦ hp_prime.ne_top
                (Ideal.eq_top_of_isUnit_mem p h isUnit_one), z₀, by simp⟩
          have hle_𝔮 : 𝔮'' ≤ 𝔮 := fun u hu ↦ by
            by_contra hnu
            exact hS_disj.le_bot ⟨⟨1, fun h ↦ hp_prime.ne_top
              (Ideal.eq_top_of_isUnit_mem p h isUnit_one), u, hnu, by simp⟩, hu⟩
          have hht1 : (𝔮''.map (algebraMap T Q)).height = 1 :=
            height_eq_one_of_comap_prime hinj 𝔮 (Localization.isLocalization) hϖ 𝔮'' hcomap hle_𝔮
          have hq_prime : (𝔮''.map (algebraMap T Q)).IsPrime :=
            IsLocalization.isPrime_of_isPrime_disjoint 𝔮.primeCompl Q 𝔮'' inferInstance
              (Set.disjoint_left.mpr fun t ht htq ↦ ht (hle_𝔮 htq))
          obtain ⟨t, htJ, htq⟩ := Set.not_subset.mp (hJ_no_ht1 _ hq_prime hht1)
          obtain ⟨⟨t₀, u₀⟩, hp₀⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl t
          rw [← hp₀] at htJ htq
          dsimp only at htJ htq
          have ht₀_nmem : t₀ ∉ 𝔮'' := fun ht₀ ↦ htq <| by
            have hmul : IsLocalization.mk' Q t₀ u₀ * algebraMap T Q u₀.1 = algebraMap T Q t₀ := by
              rw [mul_comm, IsLocalization.mk'_spec']
            have hunit := IsLocalization.map_units Q u₀
            have hmem : IsLocalization.mk' Q t₀ u₀ =
                algebraMap T Q t₀ * ((hunit.unit⁻¹ : Qˣ) : Q) := by
              calc IsLocalization.mk' Q t₀ u₀
                  = IsLocalization.mk' Q t₀ u₀ *
                      (algebraMap T Q u₀.1 * ((hunit.unit⁻¹ : Qˣ) : Q)) := by simp
                _ = algebraMap T Q t₀ * ((hunit.unit⁻¹ : Qˣ) : Q) := by rw [← mul_assoc, hmul]
            rw [hmem]
            exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht₀)
          obtain ⟨m₁, hm₁⟩ := (hmem_J_iff _).mp htJ
          have hm₁' : (algebraMap Q L (IsLocalization.mk' Q t₀ u₀)) • y₁ =
              toFieldLoc ((algebraMap T Q (algebraMap A T b₀)) • m₁) := by
            rw [map_smul, ← algebraMap_smul L (algebraMap T Q (algebraMap A T b₀)),
              hTQL, ← IsScalarTower.algebraMap_apply A T L, hm₁, smul_comm]
          obtain ⟨⟨w₁, v₁⟩, hw₁_mk⟩ : ∃ p : DualMod A T × 𝔮.primeCompl,
              LocalizedModule.mk p.1 p.2 = (algebraMap T Q (algebraMap A T b₀)) • m₁ := by
            induction ((algebraMap T Q (algebraMap A T b₀)) • m₁) using
                LocalizedModule.induction_on with
            | h w₁ v₁ => exact ⟨⟨w₁, v₁⟩, rfl⟩
          rw [← hw₁_mk] at hm₁'
          dsimp only at hm₁'
          have htu_spec : algebraMap Q L (IsLocalization.mk' Q t₀ u₀) * algebraMap T L u₀.1 =
              algebraMap T L t₀ := by
            rw [← hTQL u₀.1, ← hTQL t₀, ← map_mul, mul_comm, IsLocalization.mk'_spec']
          have hvt_y₁ : (algebraMap T L (v₁.1 * t₀)) • y₁ = toField (u₀.1 • w₁) := by
            have hact := hact_mk w₁ v₁
            calc (algebraMap T L (v₁.1 * t₀)) • y₁
                = (algebraMap T L (v₁.1 * u₀.1)) •
                    ((algebraMap Q L (IsLocalization.mk' Q t₀ u₀)) • y₁) := by
                  rw [smul_smul _ _ y₁, map_mul, map_mul, mul_assoc,
                    mul_comm (algebraMap T L u₀.1), htu_spec]
              _ = (algebraMap T L u₀.1) •
                    ((algebraMap T L v₁.1) • toFieldLoc (LocalizedModule.mk w₁ v₁)) := by
                  rw [← hm₁', map_mul, mul_comm (algebraMap T L v₁.1), mul_smul]
              _ = toField (u₀.1 • w₁) := by rw [hact, algebraMap_smul L u₀.1, ← toField.map_smul]
          have h_eq : (v₁.1 * t₀) • z₀ = (algebraMap A T ϖ) • ((s.1 * u₀.1) • w₁) := by
            apply dualModToField_injective (K := K) (L := L) b
            change toField ((v₁.1 * t₀) • z₀) = toField ((algebraMap A T ϖ) • ((s.1 * u₀.1) • w₁))
            rw [toField.map_smul, ← algebraMap_smul L (v₁.1 * t₀), hs_eq, smul_smul _ _ y₁,
              toField.map_smul, ← algebraMap_smul L (algebraMap A T ϖ),
              ← IsScalarTower.algebraMap_apply A T L]
            calc (algebraMap T L (v₁.1 * t₀) * (algebraMap T L s.1 * algebraMap A L ϖ)) • y₁
                = (algebraMap A L ϖ) • ((algebraMap T L s.1) • ((algebraMap T L (v₁.1 * t₀)) • y₁)) := by
                  rw [smul_smul _ _ y₁, smul_smul _ _ y₁]; congr 1; ring
              _ = (algebraMap A L ϖ) • toField ((s.1 * u₀.1) • w₁) := by
                  rw [hvt_y₁, algebraMap_smul L s.1, ← toField.map_smul, ← mul_smul]
          have h_mem_IT : v₁.1 * t₀ ∈ I_T := ⟨1, fun h ↦ hp_prime.ne_top
            (Ideal.eq_top_of_isUnit_mem p h isUnit_one), (s.1 * u₀.1) • w₁, by
            simpa using h_eq⟩
          have hv₁_nmem : v₁.1 ∉ 𝔮'' := fun hv₁ ↦ v₁.2 (hle_𝔮 hv₁)
          exact (h𝔮''_prime.mem_or_mem (hI_le h_mem_IT)).elim hv₁_nmem ht₀_nmem
        · exact hdisj hdisj'
  -- Clear denominators of `y` over `A` to apply `hstep`.
  choose pA hpA using fun i : Fin r ↦
    IsLocalization.mk'_surjective (nonZeroDivisors A) (y.toFun (bL i))
  let denA : Fin r → nonZeroDivisors A := fun i ↦ (pA i).2
  let a₀ : A := ∏ i : Fin r, (denA i : A)
  have ha₀0 : a₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (denA i).2
  have hcoord_mem : ∀ i : Fin r,
      ∃ c : A, algebraMap A K c = algebraMap A K a₀ * y.toFun (bL i) := fun i ↦ by
    refine ⟨(∏ j ∈ Finset.univ.erase i, (denA j : A)) * (pA i).1, ?_⟩
    have ha₀_split : algebraMap A K a₀ =
        algebraMap A K (∏ j ∈ Finset.univ.erase i, (denA j : A)) *
          algebraMap A K (denA i : A) := by
      rw [← map_mul, Finset.prod_erase_mul Finset.univ (fun j ↦ (denA j : A)) (Finset.mem_univ i)]
    have hi_spec : algebraMap A K (denA i : A) * y.toFun (bL i) = algebraMap A K (pA i).1 := by
      dsimp only [denA]
      rw [← hpA i]
      exact IsLocalization.mk'_spec' K (pA i).1 (pA i).2
    rw [ha₀_split, mul_assoc, hi_spec, map_mul]
  let φ₀ : DualMod A T := ⟨b.constr ℕ fun i ↦ (hcoord_mem i).choose⟩
  have hto_eq : toField φ₀ = (algebraMap A L a₀) • y := by
    ext : 1; apply bL.ext; intro i
    rw [basisFractionRing_apply (K := K) (L := L) b i]
    change (dualModToField (K := K) (L := L) b φ₀).toFun (algebraMap T L (b i)) = _
    rw [dualModToField_eval (K := K) (L := L) b φ₀ (b i)]
    have hbi : φ₀.toFun (b i) = (hcoord_mem i).choose := b.constr_basis ℕ _ i
    rw [hbi, (hcoord_mem i).choose_spec, DualMod.smul_toFun,
      IsScalarTower.algebraMap_apply A K L a₀,
      ← Algebra.smul_def (R := K) (A := L), y.toFun.map_smul, smul_eq_mul,
      basisFractionRing_apply (K := K) (L := L) b i]
  have hy_mem : y ∈ LinearMap.range toFieldLoc :=
    hstep a₀ ha₀0 ⟨LocalizedModule.mk φ₀ 1, by rw [hto_mk]; exact hto_eq⟩
  have h1J : (1 : Q) ∈ J := (hmem_J_iff 1).mpr (by simpa using hy_mem)
  exact ⟨eMJ.trans
    { toFun := (·.1), invFun := fun q ↦ ⟨q, by simpa using J.mul_mem_left q h1J⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩

/-- Core local UFD theorem: for a finite free extension `T` of a local UFD `A` and a prime `𝔮`
of `T` whose localization `Q := Localization.AtPrime 𝔮` is Noetherian and a UFD,
`LocalizedModule 𝔮.primeCompl (DualMod A T)` is free of rank `1` over `Q`. -/
theorem dualMod_local_free_rank_one {A T : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    [CommRing T] [IsDomain T] [Algebra A T] (hinj : Function.Injective (algebraMap A T))
    [Algebra.IsIntegral A T] [Module.Finite A T] [Module.Free A T]
    (𝔮 : Ideal T) [𝔮.IsPrime] [IsNoetherianRing (Localization.AtPrime 𝔮)]
    [UniqueFactorizationMonoid (Localization.AtPrime 𝔮)] :
    Nonempty (LocalizedModule 𝔮.primeCompl (DualMod A T) ≃ₗ[Localization.AtPrime 𝔮]
      Localization.AtPrime 𝔮) := by
  let Q := Localization.AtPrime 𝔮; let K := FractionRing A; let L := FractionRing T
  have hFaithT : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr hinj
  have hFaithL : FaithfulSMul A L := inferInstance
  let instAKL : Algebra K L := FractionRing.liftAlgebra A L
  have instTowerAKL : @IsScalarTower A K L _ _ _ := FractionRing.isScalarTower_liftAlgebra A L
  let fQL : Q →+* L := IsLocalization.lift (M := 𝔮.primeCompl) (S := Q) (g := algebraMap T L) fun x ↦
    isUnit_iff_ne_zero.mpr fun h ↦ nonZeroDivisors.ne_zero (𝔮.primeCompl_le_nonZeroDivisors x.2)
      (IsFractionRing.injective T L (h.trans (map_zero (algebraMap T L)).symm))
  let instQL : Algebra Q L := fQL.toAlgebra
  have hTQL : ∀ t : T, @algebraMap Q L _ _ instQL (algebraMap T Q t) = algebraMap T L t :=
    fun t ↦ IsLocalization.lift_eq _ t
  have instTowerTQL : @IsScalarTower T Q L _ instQL.toSMul _ := ⟨fun t q x ↦ by
    show fQL (t • q) * x = t • (fQL q * x)
    rw [Algebra.smul_def, map_mul, IsLocalization.lift_eq, mul_assoc,
      ← Algebra.smul_def (R := T) (A := L)]⟩
  let instModT : Module T (DualMod K L) := Module.compHom (DualMod K L) (algebraMap T L)
  have instTowerTL : @IsScalarTower T L (DualMod K L) _ _ instModT.toSMul := ⟨fun t l ψ ↦ by
    change (t • l) • ψ = (algebraMap T L t) • (l • ψ); rw [Algebra.smul_def, smul_smul]⟩
  let instModQ : Module Q (DualMod K L) := Module.compHom (DualMod K L) fQL
  have instTowerQL : @IsScalarTower Q L (DualMod K L) instQL.toSMul _ instModQ.toSMul :=
    ⟨fun q l ψ ↦ by change (fQL q * l) • ψ = (fQL q) • (l • ψ); rw [smul_smul]⟩
  have instTowerTQ : @IsScalarTower T Q (DualMod K L) _ instModQ.toSMul instModT.toSMul :=
    ⟨fun t q ψ ↦ by
      change fQL (t • q) • ψ = algebraMap T L t • (fQL q • ψ)
      rw [Algebra.smul_def, map_mul, IsLocalization.lift_eq, smul_smul]⟩
  exact @dualMod_local_free_rank_one_aux A T _ _ _ _ _ _ _ hinj _ _ _ 𝔮 _ _ _ hFaithL
    instAKL instTowerAKL instQL instTowerTQL instModT instTowerTL instModQ instTowerQL
    instTowerTQ hTQL

end

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
