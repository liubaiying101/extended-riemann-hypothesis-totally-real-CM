module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! # Conjugation helpers for cusp forms on `Γ₁(N)` (weight `12m` and `11`-power division) -/
@[expose] public section
noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open TauCeti
open scoped Manifold MatrixGroups ModularForm Topology

namespace Lib.HilbertModularForms.Geometry.Engine

lemma sep_and_rat_span (n : ℕ) :
    ∀ V : Submodule ℂ (ℕ → ℂ), Module.Finite ℂ V → Module.finrank ℂ V = n →
      (∃ J : Finset ℕ, J.card = n ∧ ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0) ∧
        ((∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ℕ → ℂ), x ∈ V → (fun k ↦ σ (x k)) ∈ V) →
          ∀ x ∈ V, x ∈ Submodule.span ℂ {y : ℕ → ℂ | y ∈ V ∧ ∀ k : ℕ, ∃ r : ℚ, y k = r}) := by
  induction n with
  | zero =>
    intro V _ hV
    refine ⟨⟨∅, Finset.card_empty, fun x hx _ ↦ ?_⟩, fun _ x hx ↦ ?_⟩
    · rw [Submodule.finrank_eq_zero.mp hV, Submodule.mem_bot] at hx
      exact hx
    · rw [Submodule.finrank_eq_zero.mp hV, Submodule.mem_bot] at hx
      exact hx ▸ Submodule.zero_mem _
  | succ n ih =>
    intro V _ hV
    have hne : V ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hV
      exact Nat.succ_ne_zero _ hV.symm
    obtain ⟨u₀, hu₀V, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨i, hui⟩ := Function.ne_iff.mp hu₀
    change u₀ i ≠ 0 at hui
    let f : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp V.subtype
    have hker := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨(c / u₀ i) • ⟨u₀, hu₀V⟩, by
      simp [f, div_mul_cancel₀ c hui]⟩), finrank_top, hV, Module.finrank_self] at hker
    let V₀ : Submodule ℂ (ℕ → ℂ) := V ⊓ LinearMap.ker (LinearMap.proj i)
    have hV₀ : Module.finrank ℂ V₀ = n := by
      rw [← show (LinearMap.ker f).map V.subtype = V₀ from by
        ext x
        simp [V₀, f, LinearMap.mem_ker]
        tauto, Submodule.finrank_map_subtype_eq]
      omega
    have hfinV₀ : Module.Finite ℂ V₀ :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : V₀ ≤ V))
        (Submodule.inclusion_injective _)
    obtain ⟨⟨J₀, hJ₀, hsep⟩, hih⟩ := ih V₀ hfinV₀ hV₀
    have hi : i ∉ J₀ := fun hiJ ↦ (eq_or_ne n 0).elim
      (fun h0 ↦ by
        subst h0
        rw [Finset.card_eq_zero.mp hJ₀] at hiJ
        simp at hiJ)
      fun _ ↦ by
        let res' : V₀ →ₗ[ℂ] (↥(J₀.erase i) → ℂ) :=
          { toFun := fun x j ↦ x.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hinj : Function.Injective res' :=
          LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ Subtype.ext <|
            hsep x.1 x.2 fun j hj ↦ (eq_or_ne j i).elim (fun h ↦ h ▸ x.2.2)
              fun hji ↦ congrFun hx ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩)
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [hV₀, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
          Finset.card_erase_of_mem hiJ, hJ₀] at hle
        omega
    refine ⟨⟨insert i J₀, by rw [Finset.card_insert_of_notMem hi, hJ₀],
      fun x hxV hxJ ↦ hsep x ⟨hxV, hxJ i (Finset.mem_insert_self i J₀)⟩
        fun j hj ↦ hxJ j (Finset.mem_insert_of_mem hj)⟩, fun hstab x hx ↦ ?_⟩
    let res : V₀ →ₗ[ℂ] (↥J₀ → ℂ) :=
      { toFun := fun y j ↦ y.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hres_inj : Function.Injective res :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun y hy ↦ Subtype.ext <|
        hsep y.1 y.2 fun j hj ↦ congrFun hy ⟨j, hj⟩)
    have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hV₀, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hJ₀])).mp hres_inj
    let u := (u₀ i)⁻¹ • u₀
    obtain ⟨y, hy⟩ := hbij (fun j ↦ u j.1)
    let w := u - y.1
    have hwV : w ∈ V := V.sub_mem (V.smul_mem _ hu₀V) y.2.1
    have hwi : w i = 1 := by simp [w, u, inv_mul_cancel₀ hui, show y.1 i = 0 from y.2.2]
    have hwJ : ∀ j ∈ J₀, w j = 0 := fun j hj ↦ sub_eq_zero.mpr (congrFun hy ⟨j, hj⟩).symm
    have hw_rat : ∀ k : ℕ, ∃ r : ℚ, w k = r := fun k ↦ by
      obtain ⟨r, hr⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) (w k)).mpr
        fun σ ↦ sub_eq_zero.mp (congrFun (hsep ((fun m ↦ σ (w m)) - w)
          ⟨V.sub_mem (hstab σ w hwV) hwV, by simp [LinearMap.mem_ker, hwi]⟩
          fun j hj ↦ by simp [hwJ j hj]) k)
      exact ⟨r, by simpa only [eq_ratCast] using hr.symm⟩
    have hle : Submodule.span ℂ {y : ℕ → ℂ | y ∈ V₀ ∧ ∀ k : ℕ, ∃ r : ℚ, y k = r} ≤
        Submodule.span ℂ {y : ℕ → ℂ | y ∈ V ∧ ∀ k : ℕ, ∃ r : ℚ, y k = r} :=
      Submodule.span_mono fun z hz ↦ ⟨hz.1.1, hz.2⟩
    rw [← sub_add_cancel x (x i • w)]
    refine Submodule.add_mem _ (hle (hih (fun σ y ⟨hyV, hyi⟩ ↦
      ⟨hstab σ y hyV, by simpa [LinearMap.mem_ker] using congrArg σ hyi⟩) _
      ⟨V.sub_mem hx (V.smul_mem _ hwV), by simp [LinearMap.mem_ker, hwi]⟩)) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hwV, hw_rat⟩)

lemma exists_sl2z_twist {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    ∃ γ' : SL(2, ℤ),
      (∀ hγ : γ ∈ Gamma0 N, ∃ hγ' : γ' ∈ Gamma0 N,
        (Gamma0Map N).toHomUnits ⟨γ', hγ'⟩ = (Gamma0Map N).toHomUnits ⟨γ, hγ⟩) ∧
      ((γ' : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) * Matrix.diagonal ![1, (d : ZMod N)] =
        Matrix.diagonal ![1, (d : ZMod N)] * (γ : SL(2, ZMod N)) := by
  have hdetγ : (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) - (γ 0 1 : ZMod N) * (γ 1 0 : ZMod N) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod N) γ.2
    rw [Matrix.det_fin_two] at h
    simpa using h
  let M : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    !![(γ 0 0 : ZMod N), (d⁻¹ : (ZMod N)ˣ) * (γ 0 1 : ZMod N);
       (d : ZMod N) * (γ 1 0 : ZMod N), (γ 1 1 : ZMod N)]
  have hdetM : M.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp only [M]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc ((d⁻¹ : (ZMod N)ˣ) : ZMod N), mul_left_comm (γ 0 1 : ZMod N) (d : ZMod N),
      ← mul_assoc ((d⁻¹ : (ZMod N)ˣ) : ZMod N), Units.inv_mul, one_mul]
    exact hdetγ
  obtain ⟨γ', hγ'⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) ⟨M, hdetM⟩
  have hentry : ∀ i j, (γ' i j : ZMod N) = M i j := fun i j ↦ by
    simpa [Matrix.SpecialLinearGroup.map_apply_coe] using
      congrArg (fun X : SL(2, ZMod N) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hγ'
  refine ⟨γ', fun hγ ↦ ⟨Gamma0_mem.mpr (by simp [hentry 1 0, M, Gamma0_mem.mp hγ]),
    Units.ext (by simpa [Gamma0Map_apply, M] using hentry 1 1)⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hentry, M, mul_comm, mul_left_comm]

lemma eq_of_mdiff_of_eventuallyEq_atImInfty {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hfg : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g := by
  rw [Filter.EventuallyEq, UpperHalfPlane.atImInfty, Filter.eventually_comap] at hfg
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp hfg
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let h : ℂ → ℂ := fun z ↦ f (ofComplex z) - g (ofComplex z)
  let z₀ : ℂ := ((max C 0 + 1 : ℝ) : ℂ) * Complex.I
  have han : AnalyticOnNhd ℂ h U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (hf.sub hg)).congr fun z hz ↦ by
      simp [h, ofComplex_apply_of_im_pos hz]).analyticOnNhd isOpen_upperHalfPlaneSet
  have hnhds : h =ᶠ[𝓝 z₀] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by simp [z₀] : max C 0 < z₀.im)] with z hz
    have hCz : C ≤ (ofComplex z).im := by
      rw [ofComplex_apply_of_im_pos (lt_of_le_of_lt (le_max_right C 0) hz)]
      exact le_of_lt (lt_of_le_of_lt (le_max_left C 0) hz)
    exact sub_eq_zero.mpr (hC _ hCz _ rfl)
  ext τ
  simpa [h, ofComplex_apply_of_im_pos τ.im_pos, sub_eq_zero] using
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_im_gt 0).isPreconnected
      (by simp [U, z₀]; positivity) hnhds τ.im_pos

lemma mdiff_eq_of_qExp1_eq {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hpf : Function.Periodic (f ∘ ofComplex) 1) (hpg : Function.Periodic (g ∘ ofComplex) 1)
    (hbf : IsBoundedAtImInfty f) (hbg : IsBoundedAtImInfty g)
    (hq : qExpansion 1 f = qExpansion 1 g) : f = g := by
  refine eq_of_mdiff_of_eventuallyEq_atImInfty hf hg ?_
  refine (UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff one_pos hpf hpg
    (analyticAt_cuspFunction_zero one_pos hpf hf hbf).meromorphicAt
    (analyticAt_cuspFunction_zero one_pos hpg hg hbg).meromorphicAt).mp ?_
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
      (analyticAt_cuspFunction_zero one_pos hpf hf hbf),
    UpperHalfPlane.laurentQExpansion_of_analyticAt
      (analyticAt_cuspFunction_zero one_pos hpg hg hbg), hq]

lemma qExp1_mul {u v : ℍ → ℂ} (hu : MDiff u) (hv : MDiff v)
    (hpu : Function.Periodic (u ∘ ofComplex) 1) (hpv : Function.Periodic (v ∘ ofComplex) 1)
    (hbu : IsBoundedAtImInfty u) (hbv : IsBoundedAtImInfty v) :
    qExpansion 1 (u * v) = qExpansion 1 u * qExpansion 1 v := by
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  have hau := analyticAt_cuspFunction_zero one_pos hpu hu hbu
  have hav := analyticAt_cuspFunction_zero one_pos hpv hv hbv
  have hpuv : Function.Periodic ((u * v) ∘ ofComplex) 1 := fun z ↦ by
    simpa only [Function.comp_apply, Pi.mul_apply, Complex.ofReal_one] using
      congrArg₂ (· * ·) (hpu z) (hpv z)
  have hbuv : IsBoundedAtImInfty (u * v) :=
    (hbu.mul hbv).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
  have hab := analyticAt_cuspFunction_zero one_pos hpuv (hu.mul hv) hbuv
  rw [← UpperHalfPlane.laurentQExpansion_of_analyticAt hab,
    UpperHalfPlane.laurentQExpansion_mul hau.meromorphicAt hav.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hau,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hav, ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ)]

lemma qExp1_mul_pow {N : ℕ} [NeZero N] {k l : ℤ} {F G : Type*} [FunLike F ℍ ℂ]
    [FunLike G ℍ ℂ] [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k]
    [ModularFormClass G ((Gamma1 N).map (mapGL ℝ)) l] (u : F) (v : G) (m : ℕ) :
    qExpansion 1 ((u : ℍ → ℂ) * (v : ℍ → ℂ) ^ m) = qExpansion 1 u * qExpansion 1 v ^ m := by
  have pN := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hpu := SlashInvariantFormClass.periodic_comp_ofComplex u pN
  have hpv := SlashInvariantFormClass.periodic_comp_ofComplex v pN
  have hpvm : Function.Periodic (((v : ℍ → ℂ) ^ m) ∘ ofComplex) 1 := fun z ↦ by
    simpa only [Function.comp_apply, Pi.pow_apply, Complex.ofReal_one] using
      congrArg (· ^ m) (hpv z)
  have hbvm : IsBoundedAtImInfty ((v : ℍ → ℂ) ^ m) :=
    ((ModularFormClass.bdd_at_infty v).pow m).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
  rw [qExp1_mul (ModularFormClass.holo u) ((ModularFormClass.holo v).pow m) hpu hpvm
      (ModularFormClass.bdd_at_infty u) hbvm,
    TauCeti.UpperHalfPlane.qExpansion_pow
      (analyticAt_cuspFunction_zero one_pos hpv (ModularFormClass.holo v)
        (ModularFormClass.bdd_at_infty v)) m]

lemma pow_slash_SL (k : ℤ) (h : ℍ → ℂ) (γ : SL(2, ℤ)) (m : ℕ) :
    (h ^ m) ∣[(m * k)] γ = (h ∣[k] γ) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact ModularForm.is_invariant_one γ
  | succ m ihm =>
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k by push_cast; ring,
      ModularForm.mul_slash_SL2, ihm]
    ring

lemma pow_slash_mapGL (k : ℤ) (h : ℍ → ℂ) (γ : SL(2, ℤ)) (m : ℕ) :
    (h ^ m) ∣[(m * k)] mapGL ℝ γ = (h ∣[k] mapGL ℝ γ) ^ m := by
  change (h ^ m) ∣[(m * k)] (γ : GL (Fin 2) ℝ) = (h ∣[k] (γ : GL (Fin 2) ℝ)) ^ m
  rw [← ModularForm.SL_slash, ← ModularForm.SL_slash, pow_slash_SL]

lemma cuspForm_exists_conj_twelve_mul {N : ℕ} [NeZero N] {m : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * m)) (σ : ℂ ≃+* ℂ) (e : (ZMod N)ˣ) :
    ∃ g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * m),
      qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) ∧
      qExpansion 1 (TauCeti.diamondOpCusp (12 * m) e g) =
        PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 (TauCeti.diamondOpCusp (12 * m) e f)) := by
  obtain ⟨d, hσ⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  have hf_weak : IsWeakForm (CongruenceSubgroup.Gamma N) (12 * m) f :=
    (ModularFormClass.isWeakForm (Γ := Gamma1 N) f).mono (Gamma_le_Gamma1 N)
  obtain ⟨g, hg_weak, hg_slash⟩ := hf_weak.exists_laurentQExpansion_slash_eq_mapRingHom σ hσ
  have hq_exp {u v : ℍ → ℂ} (hu : MDiff u) (hv : MDiff v)
      (hpu : Function.Periodic (u ∘ ofComplex) 1) (hpv : Function.Periodic (v ∘ ofComplex) 1)
      (hbu : IsBoundedAtImInfty u) (hbv : IsBoundedAtImInfty v)
      (hl : UpperHalfPlane.laurentQExpansion N u =
        HahnSeries.mapRingHom (σ : ℂ →+* ℂ) (UpperHalfPlane.laurentQExpansion N v)) :
      qExpansion 1 u = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 v) := by
    have hau := analyticAt_cuspFunction_zero one_pos hpu hu hbu
    have hav := analyticAt_cuspFunction_zero one_pos hpv hv hbv
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
        (by simpa using analyticAt_cuspFunction_nat_mul one_ne_zero (NeZero.pos N) hpu hau),
      UpperHalfPlane.laurentQExpansion_of_analyticAt
        (by simpa using analyticAt_cuspFunction_nat_mul one_ne_zero (NeZero.pos N) hpv hav),
      HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries] at hl
    have hps := HahnSeries.ofPowerSeries_injective hl
    rw [show (N : ℝ) = (N : ℕ) * (1 : ℝ) by ring,
      qExpansion_nat_mul one_ne_zero (NeZero.pos N) hpu hau,
      qExpansion_nat_mul one_ne_zero (NeZero.pos N) hpv hav] at hps
    ext n
    simpa [PowerSeries.coeff_expand, NeZero.ne N, Nat.mul_div_right _ (NeZero.pos N)] using
      congrArg (fun p : PowerSeries ℂ ↦ PowerSeries.coeff (N * n) p) hps
  have hinv_g1 : ∀ γ ∈ Gamma1 N, g ∣[12 * m] γ = g := fun γ hγ ↦ by
    obtain ⟨γ', h0, htw⟩ := exists_sl2z_twist d γ
    obtain ⟨hγ'0, hγ'u⟩ := h0 (Gamma1_le_Gamma0 N hγ)
    have h11 : (γ' 1 1 : ZMod N) = 1 := by
      simpa [Gamma0Map_apply] using (congrArg Units.val hγ'u).trans ((Gamma1_mem N γ).mp hγ).2.1
    have h10 : (γ' 1 0 : ZMod N) = 0 := Gamma0_mem.mp hγ'0
    have h00 : (γ' 0 0 : ZMod N) = 1 := by
      have hd := Matrix.SpecialLinearGroup.det_coe (γ' : SL(2, ZMod N))
      rw [Matrix.det_fin_two] at hd
      change (γ' 0 0 : ZMod N) * (γ' 1 1 : ZMod N) - (γ' 0 1 : ZMod N) * (γ' 1 0 : ZMod N) = 1 at hd
      simpa [h11, h10] using hd
    have hl1 := hg_slash γ γ' htw
    rw [show (f : ℍ → ℂ) ∣[12 * m] γ' = f from (ModularForm.SL_slash _ _).trans
      (f.slash_action_eq' _ (Subgroup.mem_map_of_mem _ ((Gamma1_mem N γ').mpr ⟨h00, h11, h10⟩)))]
      at hl1
    have hl0 := hg_slash 1 1 (by simp)
    rw [SlashAction.slash_one, SlashAction.slash_one] at hl0
    refine eq_of_mdiff_of_eventuallyEq_atImInfty
      (hg_weak.slash γ).mdifferentiable hg_weak.mdifferentiable ?_
    simpa using (UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff
      (by exact_mod_cast NeZero.pos N)
      (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hg_weak.slash_eq γ)
      (by simpa [strictLevel_Gamma] using periodic_slash_comp_ofComplex hg_weak.slash_eq 1)
      (by simpa [strictLevel_Gamma] using hg_weak.meromorphicAt_cuspFunction_slash γ)
      (by simpa [strictLevel_Gamma] using hg_weak.meromorphicAt_cuspFunction_slash 1)).mp
      (hl1.trans hl0.symm)
  have hg_zero : ∀ γ : SL(2, ℤ), IsZeroAtImInfty (g ∣[12 * m] γ) := fun γ ↦ by
    obtain ⟨γ', _, hγ'⟩ := exists_sl2z_twist d γ
    have hL := hg_slash γ γ' hγ'
    let hf_g : ModularForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) (12 * m) :=
      { toFun := f
        slash_action_eq' := fun g hg ↦ f.slash_action_eq' g (Subgroup.map_mono (Gamma_le_Gamma1 N) hg)
        holo' := f.holo'
        bdd_at_cusps' := fun {c} hc ↦ by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
            ModularFormClass.bdd_at_infty_slash f γ }
    have han' : AnalyticAt ℂ (cuspFunction N ((f : ℍ → ℂ) ∣[12 * m] γ')) 0 := by
      have hcoe : (hf_g : ℍ → ℂ) = f := rfl
      simpa only [strictLevel_Gamma, hcoe] using
        ModularFormClass.analyticAt_cuspFunction_slash (Γ := CongruenceSubgroup.Gamma N) hf_g γ'
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt han', HahnSeries.mapRingHom_apply,
      HahnSeries.map_ofPowerSeries] at hL
    have h0 : 0 ≤ (UpperHalfPlane.laurentQExpansion N (g ∣[12 * m] γ)).orderTop := by
      rw [hL, PowerSeries.orderTop_coe]
      cases (PowerSeries.map (σ : ℂ →+* ℂ)
        (qExpansion N ((f : ℍ → ℂ) ∣[12 * m] γ'))).order using ENat.recTopCoe <;> simp
    have htend := hg_weak.tendsto_slash_atImInfty γ (by simpa [strictLevel_Gamma] using h0)
    rw [strictLevel_Gamma] at htend
    have hcoeff0 : (UpperHalfPlane.laurentQExpansion N (g ∣[12 * m] γ)).coeff 0 =
        σ ((qExpansion N ((f : ℍ → ℂ) ∣[12 * m] γ')).coeff 0) := by
      rw [hL, PowerSeries.coeff_coe, PowerSeries.coeff_map, RingHom.coe_coe]
      simp only [lt_irrefl, ↓reduceIte, Int.natAbs_zero]
    have hper' : Function.Periodic (((f : ℍ → ℂ) ∣[12 * m] γ') ∘ ofComplex) N := by
      simpa only [strictLevel_Gamma] using periodic_slash_comp_ofComplex hf_weak.slash_eq γ'
    rwa [hcoeff0, qExpansion_coeff_zero (by exact_mod_cast NeZero.pos N) han' hper',
      (CuspFormClass.zero_at_infty_slash f γ').valueAtInfty_eq_zero, map_zero] at htend
  let G : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * m) :=
    { toFun := g
      slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact hinv_g1 γ hγ
      holo' := hg_weak.mdifferentiable
      zero_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hg_zero γ }
  obtain ⟨γ₀, hγ₀⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective (N := N) e
  obtain ⟨γ', h0, htw⟩ := exists_sl2z_twist d γ₀
  obtain ⟨hγ'0, hγ'u⟩ := h0 γ₀.2
  refine ⟨G, hq_exp G.holo' f.holo'
      (SlashInvariantFormClass.periodic_comp_ofComplex G (TauCeti.one_mem_strictPeriods_Gamma1_map N))
      (SlashInvariantFormClass.periodic_comp_ofComplex f (TauCeti.one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.bdd_at_infty G) (ModularFormClass.bdd_at_infty f)
      (by change UpperHalfPlane.laurentQExpansion N g = _; simpa using hg_slash 1 1 (by simp)),
    hq_exp (TauCeti.diamondOpCusp (12 * m) e G).holo' (TauCeti.diamondOpCusp (12 * m) e f).holo'
      (SlashInvariantFormClass.periodic_comp_ofComplex _ (TauCeti.one_mem_strictPeriods_Gamma1_map N))
      (SlashInvariantFormClass.periodic_comp_ofComplex _ (TauCeti.one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.bdd_at_infty _) (ModularFormClass.bdd_at_infty _) ?_⟩
  rw [show ⇑(TauCeti.diamondOpCusp (12 * m) e G) = (G : ℍ → ℂ) ∣[12 * m] (γ₀ : SL(2, ℤ)) from
      (TauCeti.coe_diamondOpCusp (12 * m) e γ₀ hγ₀ G).trans (ModularForm.SL_slash _ _).symm,
    show ⇑(TauCeti.diamondOpCusp (12 * m) e f) = (f : ℍ → ℂ) ∣[12 * m] γ' from
      (TauCeti.coe_diamondOpCusp (12 * m) e ⟨γ', hγ'0⟩ (hγ'u.trans hγ₀) f).trans
        (ModularForm.SL_slash _ _).symm]
  exact hg_slash (γ₀ : SL(2, ℤ)) γ' htw

end Lib.HilbertModularForms.Geometry.Engine
