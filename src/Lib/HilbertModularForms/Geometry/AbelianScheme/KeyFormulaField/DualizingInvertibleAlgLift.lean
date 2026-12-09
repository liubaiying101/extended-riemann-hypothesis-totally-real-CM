module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.TypeStar

/-!
# Lifting Rank-One Localizations at a Prime to Principal Opens

For a finitely generated module `M` over a Noetherian commutative ring `S` and a prime ideal
`𝔮` of `S`, if `LocalizedModule 𝔮.primeCompl M ≃ₗ[Localization.AtPrime 𝔮] Localization.AtPrime 𝔮`,
then there exists `s ∉ 𝔮` such that
`LocalizedModule (Submonoid.powers s) M ≃ₗ[Localization.Away s] Localization.Away s`.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

noncomputable section

/-- If a finitely generated module `M` over a Noetherian ring `S` becomes free of rank `1` at a
prime `𝔮`, then it becomes free of rank `1` over `Localization.Away s` for some `s ∉ 𝔮`. -/
theorem exists_away_equiv_self_of_atPrime_equiv {S M : Type*}
    [CommRing S] [IsNoetherianRing S] [AddCommGroup M] [Module S M] [Module.Finite S M]
    (𝔮 : Ideal S) [𝔮.IsPrime]
    (hloc : Nonempty (LocalizedModule 𝔮.primeCompl M ≃ₗ[Localization.AtPrime 𝔮]
      Localization.AtPrime 𝔮)) :
    ∃ s ∉ 𝔮, Nonempty (LocalizedModule (Submonoid.powers s) M ≃ₗ[Localization.Away s]
      Localization.Away s) := by
  classical
  let Q := Localization.AtPrime 𝔮
  obtain ⟨e⟩ := hloc
  obtain ⟨⟨m, u₀⟩, hm₀⟩ : ∃ p : M × 𝔮.primeCompl, LocalizedModule.mk p.1 p.2 = e.symm 1 := by
    induction (e.symm 1) using LocalizedModule.induction_on with
    | h m u => exact ⟨⟨m, u⟩, rfl⟩
  let φ : S →ₗ[S] M :=
    { toFun := fun x ↦ x • m
      map_add' := fun x y ↦ add_smul x y m
      map_smul' := fun c x ↦ mul_smul c x m }
  have he_mk1 : e (LocalizedModule.mk m 1) = algebraMap S Q u₀.1 := by
    have hsm : u₀.1 • LocalizedModule.mk m u₀ = LocalizedModule.mk m 1 := by
      rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def u₀ m, LocalizedModule.mk_cancel]
    have h1 : e (u₀.1 • LocalizedModule.mk m u₀) = algebraMap S Q u₀.1 • e (LocalizedModule.mk m u₀) := by
      rw [← algebraMap_smul Q u₀.1, e.map_smul]
    rw [hsm, hm₀, e.apply_symm_apply, smul_eq_mul, mul_one] at h1
    exact h1
  -- Kernel of `φ` is killed by some `u_K ∉ 𝔮`.
  have hK_fg : (LinearMap.ker φ).FG := IsNoetherian.noetherian _
  obtain ⟨sK, hsK⟩ := hK_fg
  have hK_ann : ∀ k ∈ sK, ∃ uk ∉ 𝔮, uk * k = 0 := fun k hk ↦ by
    have hk_ker : k ∈ LinearMap.ker φ := by rw [← hsK]; exact Submodule.subset_span hk
    rw [LinearMap.mem_ker] at hk_ker
    have hmk : LocalizedModule.mk (k • m) 1 = (0 : LocalizedModule 𝔮.primeCompl M) := by
      change LocalizedModule.mk (φ k) 1 = 0
      rw [hk_ker, LocalizedModule.zero_mk]
    have h0 : algebraMap S Q k * e (LocalizedModule.mk m 1) = 0 := by
      rw [← smul_eq_mul, ← e.map_smul, algebraMap_smul, LocalizedModule.smul'_mk,
        hmk, map_zero]
    rw [he_mk1, ← map_mul] at h0
    have hq : algebraMap S Q (k * u₀.1) = 0 := h0
    rw [IsLocalization.map_eq_zero_iff 𝔮.primeCompl Q] at hq
    obtain ⟨v, hv⟩ := hq
    refine ⟨v.1 * u₀.1, 𝔮.primeCompl.mul_mem v.2 u₀.2, ?_⟩
    calc (v.1 * u₀.1) * k = v.1 * (k * u₀.1) := by ring
      _ = 0 := hv
  choose uK huK_mem huK_eq using fun k : sK ↦ hK_ann k.1 k.2
  let tK : S := ∏ k : sK, uK k
  have htK_mem : tK ∉ 𝔮 := by
    change tK ∈ 𝔮.primeCompl
    exact prod_mem fun k _ ↦ huK_mem k
  have htK_ker : ∀ k ∈ LinearMap.ker φ, tK * k = 0 := by
    intro k hk
    rw [← hsK] at hk
    induction hk using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem uK (Finset.mem_univ ⟨x, hx⟩)
      rw [show tK = ∏ k : sK, uK k from rfl, hq]
      calc uK ⟨x, hx⟩ * q * x = q * (uK ⟨x, hx⟩ * x) := by ring
        _ = 0 := by rw [huK_eq ⟨x, hx⟩, mul_zero]
    | zero => simp
    | add x₁ x₂ _ _ h1 h2 => rw [mul_add, h1, h2, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  -- Cokernel of `φ` (i.e. `M`) is killed mod `range φ` by some `tC ∉ 𝔮`.
  have hM_fg : (⊤ : Submodule S M).FG := Module.Finite.fg_top
  obtain ⟨sM, hsM⟩ := hM_fg
  have hM_ann : ∀ y ∈ sM, ∃ uy ∉ 𝔮, uy • y ∈ LinearMap.range φ := fun y _ ↦ by
    obtain ⟨⟨a, w⟩, haw⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl (e (LocalizedModule.mk y 1))
    have haw' : e (LocalizedModule.mk y 1) = IsLocalization.mk' Q a w := haw.symm
    have heq_Q : e (LocalizedModule.mk ((w.1 * u₀.1) • y) 1) = e (LocalizedModule.mk (a • m) 1) := by
      have h1 : e (LocalizedModule.mk ((w.1 * u₀.1) • y) 1) = algebraMap S Q (u₀.1 * a) := by
        rw [← LocalizedModule.smul'_mk, ← algebraMap_smul Q (w.1 * u₀.1),
          e.map_smul, haw', smul_eq_mul, map_mul]
        calc algebraMap S Q w.1 * algebraMap S Q u₀.1 * IsLocalization.mk' Q a w
            = algebraMap S Q u₀.1 * (algebraMap S Q w.1 * IsLocalization.mk' Q a w) := by ring
          _ = algebraMap S Q u₀.1 * algebraMap S Q a := by rw [IsLocalization.mk'_spec' Q a w]
          _ = algebraMap S Q (u₀.1 * a) := (map_mul _ _ _).symm
      have h2 : e (LocalizedModule.mk (a • m) 1) = algebraMap S Q (u₀.1 * a) := by
        rw [← LocalizedModule.smul'_mk, ← algebraMap_smul Q a,
          e.map_smul, he_mk1, smul_eq_mul, ← map_mul, mul_comm]
      exact h1.trans h2.symm
    have hmk_eq : LocalizedModule.mk ((w.1 * u₀.1) • y) 1 = LocalizedModule.mk (a • m) 1 :=
      e.injective heq_Q
    rw [LocalizedModule.mk_eq] at hmk_eq
    obtain ⟨v, hv⟩ := hmk_eq
    refine ⟨v.1 * (w.1 * u₀.1), 𝔮.primeCompl.mul_mem v.2 (𝔮.primeCompl.mul_mem w.2 u₀.2),
      v.1 * a, ?_⟩
    change (v.1 * a) • m = (v.1 * (w.1 * u₀.1)) • y
    rw [← smul_smul, ← smul_smul]
    have hv' : (v.1 : S) • ((w.1 * u₀.1) • y) = (v.1 : S) • (a • m) := by
      simpa only [OneMemClass.coe_one, one_smul, Submonoid.smul_def] using hv
    exact hv'.symm
  choose uM huM_mem huM_range using fun y : sM ↦ hM_ann y.1 y.2
  let tM : S := ∏ y : sM, uM y
  have htM_mem : tM ∉ 𝔮 := by
    change tM ∈ 𝔮.primeCompl
    exact prod_mem fun y _ ↦ huM_mem y
  have htM_range : ∀ y : M, tM • y ∈ LinearMap.range φ := fun y ↦ by
    have hy : y ∈ Submodule.span S (sM : Set M) := by rw [hsM]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem uM (Finset.mem_univ ⟨x, hx⟩)
      rw [show tM = ∏ y : sM, uM y from rfl, hq, mul_comm, mul_smul]
      exact Submodule.smul_mem _ q (huM_range ⟨x, hx⟩)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x₁ x₂ _ _ h1 h2 => rw [smul_add]; exact add_mem h1 h2
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
  let s : S := tK * tM
  have hs_nmem : s ∉ 𝔮 := 𝔮.primeCompl.mul_mem htK_mem htM_mem
  let As := Localization.Away s
  let Ms := LocalizedModule (Submonoid.powers s) M
  let φs : As →ₗ[As] Ms := IsLocalizedModule.map (Submonoid.powers s)
    (Algebra.linearMap S As) (LocalizedModule.mkLinearMap (Submonoid.powers s) M) φ
  have hφs_inj : Function.Injective φs := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
    have hmk_zero : LocalizedModule.mk (φ x) ⟨u.1, u.2⟩ = 0 := by
      have hu1 : u.1 • IsLocalization.mk' As x u = algebraMap S As x := by
        rw [Algebra.smul_def, IsLocalization.mk'_spec']
      have hu2 : u.1 • φs (IsLocalization.mk' As x u) = 0 := by rw [hz, smul_zero]
      rw [← algebraMap_smul As u.1, ← φs.map_smul, algebraMap_smul, hu1] at hu2
      have hmap : φs (algebraMap S As x) = LocalizedModule.mk (φ x) 1 :=
        IsLocalizedModule.map_apply (Submonoid.powers s) (Algebra.linearMap S As)
          (LocalizedModule.mkLinearMap (Submonoid.powers s) M) φ x
      rw [hmap] at hu2
      have h0' : u.1 • LocalizedModule.mk (φ x) ⟨u.1, u.2⟩ = LocalizedModule.mk (φ x) 1 := by
        rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def u (φ x), LocalizedModule.mk_cancel]
      exact LocalizedModule.eq_zero_of_smul_eq_zero u.1 u.2 _ (h0'.trans hu2)
    rw [← LocalizedModule.zero_mk ⟨u.1, u.2⟩, LocalizedModule.mk_eq] at hmk_zero
    obtain ⟨v, hv⟩ := hmk_zero
    have hv_ker : (v.1 * u.1) * x ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      calc ((v.1 * u.1) * x) • m = v.1 • (u.1 • φ x) := by rw [mul_smul, mul_smul]; rfl
        _ = 0 := by simpa only [smul_zero, Submonoid.smul_def] using hv
    have htK_mul : tK * ((v.1 * u.1) * x) = 0 := htK_ker _ hv_ker
    have hs_mul : (s * (v.1 * u.1)) * x = 0 := by
      calc (s * (v.1 * u.1)) * x = tM * (tK * ((v.1 * u.1) * x)) := by dsimp only [s]; ring
        _ = 0 := by rw [htK_mul, mul_zero]
    rw [Submodule.mem_bot, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨s * (v.1 * u.1), mul_mem (Submonoid.mem_powers s) (mul_mem v.2 u.2)⟩, hs_mul⟩
  have hφs_surj : Function.Surjective φs := fun y_loc ↦ by
    induction y_loc using LocalizedModule.induction_on with
    | h y u =>
    obtain ⟨x, hx⟩ := htM_range y
    let su : Submonoid.powers s := ⟨s * u.1, mul_mem (Submonoid.mem_powers s) u.2⟩
    refine ⟨IsLocalization.mk' As (tK * x) su, ?_⟩
    have hunit : su.1 • φs (IsLocalization.mk' As (tK * x) su) =
        LocalizedModule.mk (φ (tK * x)) 1 := by
      rw [← algebraMap_smul As su.1, ← φs.map_smul, algebraMap_smul,
        show su.1 • IsLocalization.mk' As (tK * x) su = algebraMap S As (tK * x) from by
          rw [Algebra.smul_def, IsLocalization.mk'_spec']]
      exact IsLocalizedModule.map_apply (Submonoid.powers s) (Algebra.linearMap S As)
        (LocalizedModule.mkLinearMap (Submonoid.powers s) M) φ (tK * x)
    have htarget : su.1 • LocalizedModule.mk y u = LocalizedModule.mk (φ (tK * x)) 1 := by
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      change (1 : S) • ((1 : S) • (su.1 • y)) = (1 : S) • (u.1 • φ (tK * x))
      rw [one_smul, one_smul, one_smul]
      calc su.1 • y = u.1 • (tK • (tM • y)) := by
            dsimp only [su, s]; rw [← mul_smul, ← mul_smul]; congr 1; ring
        _ = u.1 • (tK • φ x) := by rw [hx]
        _ = u.1 • φ (tK * x) := by rw [← smul_eq_mul, map_smul]
    have hdiff : su.1 • (φs (IsLocalization.mk' As (tK * x) su) - LocalizedModule.mk y u) = 0 := by
      rw [smul_sub, hunit, htarget, sub_self]
    exact sub_eq_zero.mp (LocalizedModule.eq_zero_of_smul_eq_zero su.1 su.2 _ hdiff)
  exact ⟨s, hs_nmem, ⟨(LinearEquiv.ofBijective φs ⟨hφs_inj, hφs_surj⟩).symm⟩⟩

end

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
