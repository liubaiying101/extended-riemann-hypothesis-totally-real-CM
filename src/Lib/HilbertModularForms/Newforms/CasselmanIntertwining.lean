module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeries
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Newforms.CasselmanEigenspaceDecomp
import Lib.HilbertModularForms.Newforms.CasselmanIntertwiningAux
import Lib.HilbertModularForms.Newforms.CasselmanPetersson
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Injectivity of the Casselman intertwining map `localSubrep 𝔭 f → LocalPrincipalSeries 𝔭 μ₁ μ₂`

Re-exports `exists_borel_eigenfunctional_localSubrep` and
`exists_nonzero_equivariant_map_to_localPrincipalSeries` from `CasselmanIntertwiningBorel`, and
proves injectivity via Petersson complete reducibility (`CasselmanPetersson`) and 1-dim
`U_𝔭`-eigenspace (`CasselmanEigenspaceDecomp`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma finite_localK1_quot (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    Finite (localK1 𝔫 𝔭 ⧸ (localPrincipalCong 𝔭 m).subgroupOf (localK1 𝔫 𝔭)) := by
  let P := principalLevel F (Fin 2) (𝔭.asIdeal ^ m)
  have : DiscreteTopology (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ P) :=
    QuotientGroup.discreteTopology (isOpen_principalLevel F (Fin 2) (pow_ne_zero m 𝔭.ne_bot))
  have : Finite ((QuotientGroup.mk : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → _ ⧸ P) '' (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :=
    ((isCompact_level1 F 𝔫.1).image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  refine Finite.of_injective (fun q : localK1 𝔫 𝔭 ⧸ (localPrincipalCong 𝔭 m).subgroupOf (localK1 𝔫 𝔭) ↦
    (⟨(singlePlaceGL 𝔭 (q.out : localK1 𝔫 𝔭).1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ P),
      ⟨_, (q.out : localK1 𝔫 𝔭).2, rfl⟩⟩ :
      (QuotientGroup.mk : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → _ ⧸ P) '' (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))))
    fun q₁ q₂ h ↦ ?_
  have hq : (singlePlaceGL 𝔭 (q₁.out : localK1 𝔫 𝔭).1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ P) =
      singlePlaceGL 𝔭 (q₂.out : localK1 𝔫 𝔭).1 := congrArg Subtype.val h
  rw [QuotientGroup.eq, ← map_inv, ← map_mul] at hq
  rwa [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]

omit [NumberField.IsTotallyReal F] in
private lemma decompose_mem_K1 {𝔫 : (Ideal (𝓞 F))⁰} (𝔭 : HeightOneSpectrum (𝓞 F))
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) :
    ∃ u_loc ∈ localK1 𝔫 𝔭, ∃ u' ∈ K1 𝔫, u = singlePlaceGL 𝔭 u_loc * u' ∧
      ∀ g : GL (Fin 2) (New.LocField 𝔭), u' * singlePlaceGL 𝔭 g = singlePlaceGL 𝔭 g * u' := by
  let u_loc := toLocalGL 𝔭 u; have hu_mem := mem_level1_iff.mp hu
  have hloc_mem : singlePlaceGL 𝔭 u_loc ∈ K1 𝔫 := by
    rw [mem_level1_iff]
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ ?_, fun i j ↦ mem_integralAdeles.mpr fun v ↦ ?_,
      mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_, mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_⟩
    · by_cases hv : v = 𝔭
      · rw [hv, singlePlaceGL_apply_self]; exact mem_integralAdeles.mp (hu_mem.1 i j) 𝔭
      · rw [singlePlaceGL_apply_ne 𝔭 _ i j hv]; split_ifs <;> simp [one_mem, zero_mem]
    · by_cases hv : v = 𝔭
      · rw [hv, ← map_inv (singlePlaceGL 𝔭) u_loc, singlePlaceGL_apply_self]
        exact mem_integralAdeles.mp (hu_mem.2.1 i j) 𝔭
      · rw [← map_inv (singlePlaceGL 𝔭) u_loc, singlePlaceGL_apply_ne 𝔭 _ i j hv]
        split_ifs <;> simp [one_mem, zero_mem]
    · by_cases hv : v = 𝔭
      · rw [hv]; change Valued.v (((singlePlaceGL 𝔭 u_loc : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭) ≤ _
        rw [singlePlaceGL_apply_self]; exact mem_completedIdeal_iff_forall_val.mp hu_mem.2.2.1 𝔭
      · change Valued.v (((singlePlaceGL 𝔭 u_loc : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ _
        rw [singlePlaceGL_apply_ne 𝔭 _ 1 0 hv]; simp
    · by_cases hv : v = 𝔭
      · rw [hv]; change Valued.v (((singlePlaceGL 𝔭 u_loc : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔭 - 1) ≤ _
        rw [singlePlaceGL_apply_self]; exact mem_completedIdeal_iff_forall_val.mp hu_mem.2.2.2 𝔭
      · change Valued.v (((singlePlaceGL 𝔭 u_loc : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1) ≤ _
        rw [singlePlaceGL_apply_ne 𝔭 _ 1 1 hv]; simp
  let u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (singlePlaceGL 𝔭 u_loc)⁻¹ * u
  refine ⟨u_loc, hloc_mem, u', (K1 𝔫).mul_mem ((K1 𝔫).inv_mem hloc_mem) hu,
    by dsimp only [u']; group, fun g ↦ ?_⟩
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  have hu'_at_p : ∀ r c, u'.1 r c 𝔭 = if r = c then 1 else 0 := fun r c ↦ by
    have hmul : (((singlePlaceGL 𝔭 u_loc⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * u.1) r c 𝔭 = (u_loc⁻¹.1 * u_loc.1) r c := by
      change (∑ k : Fin 2, (singlePlaceGL 𝔭 u_loc⁻¹).1 r k * u.1 k c) 𝔭 = _
      simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
        singlePlaceGL_apply_self, Matrix.mul_apply]
      rfl
    change ((((singlePlaceGL 𝔭 u_loc)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * u.1) r c 𝔭 = _
    rw [← map_inv (singlePlaceGL 𝔭) u_loc, hmul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]
  change (∑ k : Fin 2, u'.1 i k * (singlePlaceGL 𝔭 g).1 k j) v =
    (∑ k : Fin 2, (singlePlaceGL 𝔭 g).1 i k * u'.1 k j) v
  simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v = 𝔭
  · subst hv; fin_cases i <;> fin_cases j <;> simp [hu'_at_p]
  · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 g _ _ hv]

omit [NumberField.IsTotallyReal F] in
private lemma ortho_decomp_finiteDim {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : V → V → ℂ)
    (hB_add : ∀ u v w, B (u + v) w = B u w + B v w)
    (hB_smul : ∀ (c : ℂ) u v, B (c • u) v = starRingEnd ℂ c * B u v)
    (hB_conj : ∀ u v, B u v = starRingEnd ℂ (B v u))
    (hB_pos : ∀ v, v ≠ 0 → B v v ≠ 0) (K : Submodule ℂ V) (v : V) :
    ∃ k₀ ∈ K, ∀ k ∈ K, B k (v - k₀) = 0 := by
  have hB_add_r : ∀ u v w, B u (v + w) = B u v + B u w := fun u v w ↦ by
    rw [hB_conj u (v + w), hB_add, map_add, ← hB_conj u v, ← hB_conj u w]
  have hB_smul_r : ∀ (c : ℂ) u w, B u (c • w) = c * B u w := fun c u w ↦ by
    rw [hB_conj u (c • w), hB_smul, map_mul, ← hB_conj u w]; simp
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let K_R : Submodule ℝ V := K.restrictScalars ℝ
  let Φ : V →ₗ[ℝ] Module.Dual ℝ K_R :=
    { toFun := fun u ↦
        { toFun := fun k ↦ (B u k.1).re
          map_add' := fun k₁ k₂ ↦ by simp [hB_add_r]
          map_smul' := fun r k ↦ by
            change (B u ((r : ℂ) • k.1)).re = r * (B u k.1).re
            rw [hB_smul_r]; simp }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun k ↦ by simp [hB_add]
      map_smul' := fun r u ↦ LinearMap.ext fun k ↦ by
        change (B ((r : ℂ) • u) k.1).re = r * (B u k.1).re; rw [hB_smul]; simp }
  have hΨ_inj : Function.Injective (Φ.comp K_R.subtype) := by
    rw [injective_iff_map_eq_zero]; intro k hk
    by_contra hne; exact hB_pos k.1 (fun h ↦ hne (Subtype.ext h))
      (Complex.ext (LinearMap.congr_fun hk k) (Complex.conj_eq_iff_im.mp (hB_conj k.1 k.1).symm))
  have hΨ_surj : Function.Surjective (Φ.comp K_R.subtype) := by
    rw [← LinearMap.range_eq_top]; refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearMap.finrank_range_of_inj hΨ_inj, Subspace.dual_finrank_eq]
  obtain ⟨k₀, hk₀⟩ := hΨ_surj (Φ v)
  refine ⟨k₀.1, k₀.2, fun k hk ↦ ?_⟩
  have hre : ∀ y ∈ K, (B (v - k₀.1) y).re = 0 := fun y hy ↦ by
    have hsub : B (v - k₀.1) y = B v y - B k₀.1 y := by
      rw [sub_eq_add_neg, hB_add, show -k₀.1 = (-1 : ℂ) • k₀.1 by simp, hB_smul]; simp [sub_eq_add_neg]
    rw [hsub, Complex.sub_re, sub_eq_zero]; exact (LinearMap.congr_fun hk₀ ⟨y, hy⟩).symm
  have him : (B (v - k₀.1) k).im = 0 := by
    have hI := hre (Complex.I • k) (K.smul_mem Complex.I hk)
    rw [hB_smul_r] at hI; simpa [Complex.mul_re] using hI
  rw [hB_conj k (v - k₀.1), show B (v - k₀.1) k = 0 from Complex.ext (hre k hk) him, map_zero]


/-- Injectivity of any nonzero `GL₂(F_𝔭)`-equivariant linear map
`Φ : localSubrep 𝔭 f →ₗ[ℂ] LocalPrincipalSeries 𝔭 μ₁ μ₂` under the Casselman nondegeneracy
hypothesis (via `GL₂(F_𝔭)`-invariant Petersson inner product and 1-dim `U_𝔭`-eigenspace). -/
theorem injective_of_nonzero_equivariant_map_localSubrep
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f)
    (hnondeg : let μ₁ := unramifiedLocChar 𝔭 α
      let μ₂ := localCentralChar ψ 𝔭 * μ₁⁻¹
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ) ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ)⁻¹)
    (Φ : localSubrep 𝔭 f →ₗ[ℂ]
      LocalPrincipalSeries 𝔭 (unramifiedLocChar 𝔭 α)
        (localCentralChar ψ 𝔭 * (unramifiedLocChar 𝔭 α)⁻¹))
    (hΦ0 : Φ ≠ 0)
    (hΦ_eq : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (v : localSubrep 𝔭 f),
      (Φ ⟨rightTranslate (singlePlaceGL 𝔭 g) v.1,
        rightTranslate_mem_localSubrep 𝔭 f g v.2⟩).1 = fun x ↦ (Φ v).1 (x * g)) :
    Function.Injective Φ := by
  let _ := hnondeg; let K : Submodule ℂ (localSubrep 𝔭 f) := LinearMap.ker Φ
  have hK_inv : ∀ g (v : localSubrep 𝔭 f), v ∈ K → rSub g v ∈ K := fun g v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢; apply Subtype.ext; rw [hΦ_eq g v, hv]; rfl
  obtain ⟨B, hB_add, hB_smul, hB_conj, hB_pos, hB_inv⟩ :=
    exists_localSubrep_invariant_inner (CuspFormsChar_le_CuspForms k 𝔫 ψ hf)
  have hB_add_r : ∀ u v w, B u (v + w) = B u v + B u w := fun u v w ↦ by
    rw [hB_conj u (v + w), hB_add, map_add, ← hB_conj u v, ← hB_conj u w]
  have hB_smul_r : ∀ (c : ℂ) u w, B u (c • w) = c * B u w := fun c u w ↦ by
    rw [hB_conj u (c • w), hB_smul, map_mul, ← hB_conj u w]; simp
  let W : Submodule ℂ (localSubrep 𝔭 f) :=
    { carrier := {w | ∀ x ∈ K, B x w = 0}
      zero_mem' := fun x _ ↦ by simpa [zero_smul] using hB_smul_r 0 x 0
      add_mem' := fun hu hv x hx ↦ by rw [hB_add_r, hu x hx, hv x hx, add_zero]
      smul_mem' := fun c _ hv x hx ↦ by rw [hB_smul_r, hv x hx, mul_zero] }
  have hW_inv : ∀ g (w : localSubrep 𝔭 f), w ∈ W → rSub g w ∈ W := fun g w hw x hx ↦ by
    calc B x (rSub g w) = B (rSub g (rSub g⁻¹ x)) (rSub g w) := by rw [← rSub_mul, mul_inv_cancel, rSub_one]
      _ = B (rSub g⁻¹ x) w := hB_inv g (rSub g⁻¹ x) w
      _ = 0 := hw _ (hK_inv g⁻¹ x hx)
  have hKW_disj : K ⊓ W = ⊥ := by rw [eq_bot_iff]; intro v ⟨hvK, hvW⟩; by_contra hv0; exact hB_pos v hv0 (hvW v hvK)
  let V₀ : Submodule ℂ (localSubrep 𝔭 f) := (CuspForms k (K1 𝔫)).comap (localSubrep 𝔭 f).subtype
  have : FiniteDimensional ℂ V₀ := FiniteDimensional.of_injective
    ({ toFun := fun v ↦ ⟨v.1.1, v.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      V₀ →ₗ[ℂ] CuspForms k (K1 𝔫))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : CuspForms k (K1 𝔫) ↦ x.1) h))
  let K₀ : Submodule ℂ V₀ := K.comap V₀.subtype
  have hW_of_ortho : ∀ w : V₀, (∀ x : K₀, B x.1.1 w.1 = 0) → w.1 ∈ W := fun w hw x hx ↦ by
    obtain ⟨m, -, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 ψ hf) x.2
    let H := (localPrincipalCong 𝔭 m).subgroupOf (localK1 𝔫 𝔭)
    have := finite_localK1_quot 𝔫 𝔭 m; let : Fintype (localK1 𝔫 𝔭 ⧸ H) := Fintype.ofFinite _
    let N : ℕ := Nat.card (localK1 𝔫 𝔭 ⧸ H)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    let x_avg : localSubrep 𝔭 f := ((N : ℂ)⁻¹) • ∑ q : localK1 𝔫 𝔭 ⧸ H, rSub (q.out : localK1 𝔫 𝔭).1 x
    have hx_avg_K : x_avg ∈ K := K.smul_mem _ (Submodule.sum_mem K fun q _ ↦ hK_inv _ x hx)
    have hx_avg_inv : x_avg.1 ∈ invariantSubmodule (K1 𝔫) := by
      rw [mem_invariantSubmodule_iff]; intro u hu z x'
      obtain ⟨u_loc, hu_loc, u', hu', rfl, hu'_comm⟩ := decompose_mem_K1 𝔭 hu
      have hu'_fix : ∀ v ∈ localSubrep 𝔭 f, rightTranslate u' v = v := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem _ hgx =>
          rcases hgx with ⟨g, rfl⟩
          rw [rightTranslate_comp, hu'_comm g, ← rightTranslate_comp, show rightTranslate u' f = f from by
            ext z' g'; exact mem_invariantSubmodule_iff.mp (CuspFormsChar_le_CuspForms k 𝔫 ψ hf).1.1.1.2 u' hu' z' g']
        | zero => simp
        | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy]
        | smul c _ _ ihx => rw [map_smul, ihx]
      have h2 : rightTranslate (singlePlaceGL 𝔭 u_loc) x_avg.1 = x_avg.1 := by
        have hx_coe : x_avg.1 = ((N : ℂ)⁻¹) • ∑ q : localK1 𝔫 𝔭 ⧸ H,
            rightTranslate (singlePlaceGL 𝔭 (q.out : localK1 𝔫 𝔭).1) x.1 := by
          simp [x_avg]
        rw [hx_coe, map_smul, map_sum]; congr 1
        refine Fintype.sum_equiv (MulAction.toPerm (⟨u_loc, hu_loc⟩ : localK1 𝔫 𝔭)) _ _ fun q ↦ ?_
        obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul H (⟨u_loc, hu_loc⟩ * q.out)
        have hmk : (QuotientGroup.mk (s := H) (⟨u_loc, hu_loc⟩ * q.out) : localK1 𝔫 𝔭 ⧸ H) =
            (⟨u_loc, hu_loc⟩ : localK1 𝔫 𝔭) • q := by
          change (⟨u_loc, hu_loc⟩ : localK1 𝔫 𝔭) • (QuotientGroup.mk (s := H) q.out : _) = _
          rw [QuotientGroup.out_eq']
        rw [hmk] at hp
        have hout : (((⟨u_loc, hu_loc⟩ : localK1 𝔫 𝔭) • q).out : localK1 𝔫 𝔭).1 =
            u_loc * (q.out : localK1 𝔫 𝔭).1 * p.1 := by
          simpa [Subgroup.coe_mul, mul_assoc] using congrArg (fun t : localK1 𝔫 𝔭 ↦ t.1) hp
        have hp_mem : p.1.1 ∈ localPrincipalCong 𝔭 m := p.2
        rw [MulAction.toPerm_apply, hout, map_mul (singlePlaceGL 𝔭) (u_loc * (q.out : localK1 𝔫 𝔭).1) p.1.1,
          ← rightTranslate_comp, hfix p.1.1 hp_mem, map_mul (singlePlaceGL 𝔭) u_loc, ← rightTranslate_comp]
      change (rightTranslate (singlePlaceGL 𝔭 u_loc * u') x_avg.1) z x' = x_avg.1 z x'
      rw [← rightTranslate_comp, hu'_fix x_avg.1 x_avg.2, h2]
    have hx_avg_V0 : x_avg ∈ V₀ := CuspFormsChar_le_CuspForms k 𝔫 ψ
      (localSubrep_cuspFormsChar_of_invariant 𝔭 hf x_avg.2 hx_avg_inv)
    have hB0 : B x_avg w.1 = 0 := hw ⟨⟨x_avg, hx_avg_V0⟩, hx_avg_K⟩
    have hterm : ∀ q : localK1 𝔫 𝔭 ⧸ H, B (rSub (q.out : localK1 𝔫 𝔭).1 x) w.1 = B x w.1 := fun q ↦ by
      let gq := (q.out : localK1 𝔫 𝔭).1
      have hwinv : rSub gq⁻¹ w.1 = w.1 := Subtype.ext <| by
        ext z' x'; exact mem_invariantSubmodule_iff.mp w.2.1.1.1.2 _ ((K1 𝔫).inv_mem (q.out : localK1 𝔫 𝔭).2) z' x'
      calc B (rSub gq x) w.1 = B (rSub gq x) (rSub gq (rSub gq⁻¹ w.1)) := by rw [← rSub_mul, mul_inv_cancel, rSub_one]
        _ = B x (rSub gq⁻¹ w.1) := hB_inv gq x _
        _ = B x w.1 := by rw [hwinv]
    have hB_sum : ∀ (s : Finset (localK1 𝔫 𝔭 ⧸ H)) (F_fn : (localK1 𝔫 𝔭 ⧸ H) → localSubrep 𝔭 f),
        B (∑ q ∈ s, F_fn q) w.1 = ∑ q ∈ s, B (F_fn q) w.1 := fun s F_fn ↦ by
      classical induction s using Finset.induction_on with
      | empty => simpa [zero_smul] using hB_smul 0 x w.1
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add, ih]
    rw [← hB0]; dsimp only [x_avg]; rw [hB_smul, hB_sum]; simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul,
      show starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ by simp [N], ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have hf_sub : f ∈ localSubrep 𝔭 f := Submodule.subset_span ⟨1, by ext z x; simp [rightTranslate]⟩
  let f_V0 : V₀ := ⟨⟨f, hf_sub⟩, CuspFormsChar_le_CuspForms k 𝔫 ψ hf⟩
  obtain ⟨f_K, hf_K_mem, hf_ortho⟩ := ortho_decomp_finiteDim (fun u v : V₀ ↦ B u.1 v.1)
    (fun u v w ↦ hB_add u.1 v.1 w.1) (fun c u v ↦ hB_smul c u.1 v.1) (fun u v ↦ hB_conj u.1 v.1)
    (fun v hv ↦ hB_pos v.1 (fun h ↦ hv (Subtype.ext h))) K₀ f_V0
  let f_W : V₀ := f_V0 - f_K
  have hf_W_mem : f_W.1 ∈ W := hW_of_ortho f_W fun y ↦ hf_ortho y.1 y.2
  have hf_split : f = f_K.1.1 + f_W.1.1 := by
    have hsplit := congrArg (fun x : V₀ ↦ x.1.1) (sub_add_cancel f_V0 f_K).symm
    change f = f_W.1.1 + f_K.1.1 at hsplit; rw [add_comm] at hsplit; exact hsplit
  let lam : ℂ := (α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  obtain ⟨hUK_mem, hUK⟩ := heckeU_mem_submod_of_inv h𝔭 K hK_inv hf_K_mem f_K.2.1.1.1.2
  obtain ⟨hUW_mem, hUW⟩ := heckeU_mem_submod_of_inv h𝔭 W hW_inv hf_W_mem f_W.2.1.1.1.2
  let dK : localSubrep 𝔭 f := ⟨heckeU k 𝔫 (primeIdeal0 𝔭) f_K.1.1, hUK_mem⟩ - lam • f_K.1
  let dW : localSubrep 𝔭 f := ⟨heckeU k 𝔫 (primeIdeal0 𝔭) f_W.1.1, hUW_mem⟩ - lam • f_W.1
  have hd_eq : dK = -dW := Subtype.ext <| by
    have hadd : heckeU k 𝔫 (primeIdeal0 𝔭) f_K.1.1 + heckeU k 𝔫 (primeIdeal0 𝔭) f_W.1.1 =
        lam • f_K.1.1 + lam • f_W.1.1 := by rw [← map_add, ← smul_add, ← hf_split]; exact hU
    change heckeU k 𝔫 (primeIdeal0 𝔭) f_K.1.1 - lam • f_K.1.1 =
      -(heckeU k 𝔫 (primeIdeal0 𝔭) f_W.1.1 - lam • f_W.1.1)
    linear_combination hadd
  have hdK0 : dK = 0 := by
    have hKW : dK ∈ K ⊓ W := ⟨K.sub_mem hUK (K.smul_mem lam hf_K_mem),
      hd_eq ▸ W.neg_mem (W.sub_mem hUW (W.smul_mem lam hf_W_mem))⟩
    rwa [hKW_disj, Submodule.mem_bot] at hKW
  obtain ⟨c_K, hc_K⟩ := heckeU_eigenspace_eq_span_self hk h𝔭 hf hf0 heig hU f_K.1.2
    (localSubrep_cuspFormsChar_of_invariant 𝔭 hf f_K.1.2 f_K.2.1.1.1.2)
    (sub_eq_zero.mp (congrArg Subtype.val hdK0))
  have hcK0 : c_K = 0 := by
    by_contra hc_ne
    have hfK_mem : f_V0.1 ∈ K := by
      rw [show f_V0.1 = c_K⁻¹ • f_K.1 from Subtype.ext (by
        change f = c_K⁻¹ • f_K.1.1; rw [hc_K, smul_smul, inv_mul_cancel₀ hc_ne, one_smul])]
      exact K.smul_mem _ hf_K_mem
    apply hΦ0; ext v x
    have hv_ker : v ∈ K := by
      rcases v with ⟨v, hv⟩
      induction hv using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨g, rfl⟩; exact hK_inv g f_V0.1 hfK_mem
      | zero => exact K.zero_mem
      | add x y hx hy ihx ihy => exact K.add_mem ihx ihy
      | smul c x hx ihx => exact K.smul_mem c ihx
    rw [LinearMap.mem_ker.mp hv_ker]; rfl
  have hfK0 : f_K = 0 := Subtype.ext (Subtype.ext (by simp [hc_K, hcK0]))
  have hf_W_mem' : f_V0.1 ∈ W := by simpa [f_W, hfK0] using hf_W_mem
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']; intro v
    rcases v with ⟨v, hv⟩
    induction hv using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨g, rfl⟩; exact hW_inv g f_V0.1 hf_W_mem'
    | zero => exact W.zero_mem
    | add x y hx hy ihx ihy => exact W.add_mem ihx ihy
    | smul c x hx ihx => exact W.smul_mem c ihx
  rw [← LinearMap.ker_eq_bot]; change K = ⊥; rw [← inf_top_eq K, ← hW_top, hKW_disj]

end Lib.HilbertModularForms
