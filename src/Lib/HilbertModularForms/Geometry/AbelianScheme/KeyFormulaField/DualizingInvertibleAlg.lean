module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFD
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleAlgLift
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFDProof
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Rank-One Local Freeness of `DualMod R S` over Principal Opens

Reduces `DualMod R S` at any prime `𝔮` of `S` (over `𝔭 := 𝔮.comap (algebraMap R S)`) to the
local UFD theorem `dualMod_local_free_rank_one`, and lifts the resulting rank-one equivalence to
`Localization.Away s` for some `s ∉ 𝔮`.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

noncomputable section

private lemma exists_splitting_fin {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [Module.Finite R S] [Module.Projective R S] :
    ∃ (m : ℕ) (p : (Fin m →₀ R) →ₗ[R] S) (ι : S →ₗ[R] (Fin m →₀ R)), p.comp ι = LinearMap.id := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let p : (Fin (Fintype.card s) →₀ R) →ₗ[R] S := Finsupp.linearCombination R (fun i ↦ (e i).1)
  have hp_surj : Function.Surjective p := fun x ↦ by
    have hsp : Submodule.span R (Set.range (fun i : Fin (Fintype.card s) ↦ (e i).1)) = ⊤ := by
      rw [← hs]; congr 1; ext y; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
    exact LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination, hsp]) x
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property p LinearMap.id hp_surj
  exact ⟨Fintype.card s, p, ι, hι⟩

private theorem dualMod_away_equiv_finish
    {R S A T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra R S]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] [Algebra R A]
    [CommRing T] [IsDomain T] [Algebra S T] [Algebra A T]
    [Module S (DualMod A T)] [IsScalarTower S T (DualMod A T)]
    (hinj_AT : Function.Injective (algebraMap A T))
    [Algebra.IsIntegral A T] [Module.Finite A T] [Module.Free A T]
    (𝔮 : Ideal S) [𝔮.IsPrime] (𝔮' : Ideal T) [𝔮'.IsPrime]
    [Algebra S (Localization.AtPrime 𝔮')] [IsScalarTower S T (Localization.AtPrime 𝔮')]
    [IsLocalization 𝔮.primeCompl (Localization.AtPrime 𝔮')]
    [IsNoetherianRing (Localization.AtPrime 𝔮')]
    [UniqueFactorizationMonoid (Localization.AtPrime 𝔮')]
    [Module.Finite S (DualMod R S)]
    [Module (Localization.AtPrime 𝔮) (LocalizedModule 𝔮'.primeCompl (DualMod A T))]
    [IsScalarTower S (Localization.AtPrime 𝔮) (LocalizedModule 𝔮'.primeCompl (DualMod A T))]
    (eQ : Localization.AtPrime 𝔮 ≃ₐ[S] Localization.AtPrime 𝔮')
    (hsmul : ∀ (c : Localization.AtPrime 𝔮) (m : LocalizedModule 𝔮'.primeCompl (DualMod A T)),
      c • m = eQ c • m)
    (toQ' : DualMod R S →ₗ[S] LocalizedModule 𝔮'.primeCompl (DualMod A T))
    (hloc_toQ' : IsLocalizedModule 𝔮.primeCompl toQ') :
    ∃ s ∉ 𝔮, Nonempty (LocalizedModule (Submonoid.powers s) (DualMod R S) ≃ₗ[Localization.Away s]
      Localization.Away s) := by
  let e1S := IsLocalizedModule.iso 𝔮.primeCompl toQ'
  let e1 : LocalizedModule 𝔮.primeCompl (DualMod R S) ≃ₗ[Localization.AtPrime 𝔮]
      LocalizedModule 𝔮'.primeCompl (DualMod A T) :=
    { toFun := e1S, invFun := e1S.symm, left_inv := e1S.left_inv, right_inv := e1S.right_inv,
      map_add' := e1S.map_add, map_smul' := fun c m ↦ by
        obtain ⟨⟨s, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl c
        apply ((Module.End.isUnit_iff _).mp (hloc_toQ'.map_units u)).1
        change u.1 • e1S (IsLocalization.mk' (Localization.AtPrime 𝔮) s u • m) =
          u.1 • (IsLocalization.mk' (Localization.AtPrime 𝔮) s u • e1S m)
        rw [← e1S.map_smul u.1, ← smul_assoc u.1, ← smul_assoc u.1,
          show u.1 • IsLocalization.mk' (Localization.AtPrime 𝔮) s u = algebraMap S _ s from by
            rw [Algebra.smul_def, IsLocalization.mk'_spec'],
          algebraMap_smul, algebraMap_smul, e1S.map_smul] }
  obtain ⟨e2⟩ := dualMod_local_free_rank_one hinj_AT 𝔮'
  let e3 : LocalizedModule 𝔮'.primeCompl (DualMod A T) ≃ₗ[Localization.AtPrime 𝔮]
      Localization.AtPrime 𝔮 :=
    { toFun := fun m ↦ eQ.symm (e2 m), invFun := fun q ↦ e2.symm (eQ q)
      left_inv := fun m ↦ by simp, right_inv := fun q ↦ by simp, map_add' := fun _ _ ↦ by simp
      map_smul' := fun c m ↦ by
        change eQ.symm (e2 (c • m)) = c • eQ.symm (e2 m)
        rw [hsmul c m, e2.map_smul, smul_eq_mul, map_mul, eQ.symm_apply_apply, smul_eq_mul] }
  exact exists_away_equiv_self_of_atPrime_equiv 𝔮 ⟨e1.trans e3⟩

private theorem dualMod_away_equiv_self_aux
    {R S A T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    [Module.Finite R S] [Module.Projective R S]
    (𝔮 : Ideal S) [𝔮.IsPrime]
    (hUFD_Q : UniqueFactorizationMonoid (Localization.AtPrime 𝔮))
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] [IsLocalRing A]
    [Algebra R A] [IsLocalization (𝔮.comap (algebraMap R S)).primeCompl A]
    [CommRing T] [IsDomain T] [IsNoetherianRing T] [Algebra R T] [Algebra S T]
    [IsLocalization ((𝔮.comap (algebraMap R S)).primeCompl.map (algebraMap R S)) T]
    [Algebra A T] [IsScalarTower R A T] [IsScalarTower R S T]
    [Module S (DualMod A T)] [IsScalarTower S T (DualMod A T)]
    (hinj_ST : Function.Injective (algebraMap S T))
    (hRAT : ∀ r : R, algebraMap A T (algebraMap R A r) = algebraMap S T (algebraMap R S r)) :
    ∃ s ∉ 𝔮, Nonempty (LocalizedModule (Submonoid.powers s) (DualMod R S) ≃ₗ[Localization.Away s]
      Localization.Away s) := by
  classical
  let 𝔭 : Ideal R := 𝔮.comap (algebraMap R S)
  let W : Submonoid S := 𝔭.primeCompl.map (algebraMap R S)
  have hinj_RA : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A 𝔭.primeCompl_le_nonZeroDivisors
  have hinj_AT : Function.Injective (algebraMap A T) := by
    intro a₁ a₂ ha
    obtain ⟨⟨r₁, u₁⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a₁
    obtain ⟨⟨r₂, u₂⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a₂
    have hm (r : R) (u : 𝔭.primeCompl) :
        algebraMap A T (IsLocalization.mk' A r u) * algebraMap S T (algebraMap R S u.1) =
          algebraMap S T (algebraMap R S r) := by
      rw [← hRAT u.1, ← hRAT r, ← map_mul, mul_comm, IsLocalization.mk'_spec']
    have hmul : algebraMap S T (algebraMap R S (r₁ * u₂.1)) =
        algebraMap S T (algebraMap R S (r₂ * u₁.1)) := by
      dsimp only at ha
      rw [map_mul, map_mul, map_mul, map_mul, ← hm r₁ u₁, ← hm r₂ u₂, mul_assoc, mul_assoc, ha]; ring
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm u₁.1 r₂, mul_comm u₂.1 r₁, hinj (hinj_ST hmul)])
  -- `T` is a localization of `S` as an `R`-module at `𝔭.primeCompl`, hence finite free over `A`.
  have hloc_ST : IsLocalizedModule 𝔭.primeCompl ((Algebra.linearMap S T).restrictScalars R) := by
    refine ⟨fun u ↦ ?_, fun t ↦ ?_, fun {s₁ s₂} h ↦ ⟨1, congrArg (1 • ·) (hinj_ST h)⟩⟩
    · have hu : IsUnit (algebraMap R A u.1) := IsLocalization.map_units A u
      let inv : Module.End R T :=
        { toFun := fun t ↦ algebraMap A T (hu.unit⁻¹ : Aˣ).1 * t, map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun r t ↦ by
            change algebraMap A T _ * (r • t) = r • (algebraMap A T _ * t)
            rw [← algebraMap_smul A r, Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R A T r]; ring }
      refine ⟨⟨algebraMap R (Module.End R T) u.1, inv,
        LinearMap.ext fun t ↦ by
          change u.1 • (algebraMap A T (hu.unit⁻¹ : Aˣ).1 * t) = t
          rw [← algebraMap_smul A u.1, Algebra.smul_def, ← mul_assoc, ← map_mul,
            IsUnit.mul_val_inv, map_one, one_mul],
        LinearMap.ext fun t ↦ by
          change algebraMap A T (hu.unit⁻¹ : Aˣ).1 * (u.1 • t) = t
          rw [← algebraMap_smul A u.1, Algebra.smul_def, ← mul_assoc, ← map_mul,
            IsUnit.val_inv_mul, map_one, one_mul]⟩, rfl⟩
    · obtain ⟨⟨s, w⟩, rfl⟩ := IsLocalization.mk'_surjective W t
      obtain ⟨r, hr, hw⟩ := w.2
      refine ⟨⟨s, ⟨r, hr⟩⟩, ?_⟩
      dsimp only
      rw [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R S T r,
        show algebraMap R S r = w.1 from hw]
      exact IsLocalization.mk'_spec' T s w
  have hb_AT : IsBaseChange A ((Algebra.linearMap S T).restrictScalars R) :=
    IsLocalizedModule.isBaseChange 𝔭.primeCompl A ((Algebra.linearMap S T).restrictScalars R)
  have hfin_AT : Module.Finite A T :=
    finite_of_isLocalizedModule 𝔭.primeCompl (Algebra.linearMap S T |>.restrictScalars R) hloc_ST
  have hint_AT : Algebra.IsIntegral A T := Algebra.IsIntegral.of_finite A T
  have hflat_AT : Module.Flat A T :=
    have : Module.Flat R S := Module.Flat.of_projective
    (Module.Flat.equiv_iff hb_AT.equiv).mp inferInstance
  have hfree_AT : Module.Free A T := Module.free_of_flat_of_isLocalRing
  -- Prime `𝔮' := 𝔮.map (algebraMap S T)` in `T` with `Q ≃ₐ[S] Q'`.
  let 𝔮' : Ideal T := 𝔮.map (algebraMap S T)
  have hdisj : Disjoint (W : Set S) 𝔮 := Set.disjoint_left.mpr fun _ ⟨r, hr, heq⟩ hq ↦
    hr (Ideal.mem_comap.mpr (heq.symm ▸ hq))
  have h𝔮'_prime : 𝔮'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint W T 𝔮 inferInstance hdisj
  have hcomap_𝔮' : 𝔮'.comap (algebraMap S T) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint W T inferInstance hdisj
  have hmem_𝔮_compl (s : S) (w : W) (u : 𝔮'.primeCompl) (hmk : IsLocalization.mk' T s w = u.1) :
      s ∈ 𝔮.primeCompl := fun hs ↦ u.2 <| by
    obtain ⟨r, hr, hw⟩ := w.2
    have hu_eq : algebraMap S T s = algebraMap S T (algebraMap R S r) * u.1 := by
      rw [hw, ← hmk]; exact (IsLocalization.mk'_spec' T s w).symm
    have hmem : algebraMap S T s ∈ 𝔮' := Ideal.mem_map_of_mem _ hs
    rw [hu_eq] at hmem
    exact (h𝔮'_prime.mem_or_mem hmem).resolve_left fun hmem_r ↦
      hr (Ideal.mem_comap.mpr (by rw [← hcomap_𝔮']; exact Ideal.mem_comap.mpr hmem_r))
  let Q := Localization.AtPrime 𝔮
  let Q' := Localization.AtPrime 𝔮'
  have hloc_Q' : IsLocalization 𝔮.primeCompl Q' := by
    refine ⟨fun s ↦ ?_, fun q' ↦ ?_, fun {s₁ s₂} h ↦ ⟨1, ?_⟩⟩
    · have hs' : algebraMap S T s.1 ∈ 𝔮'.primeCompl := fun hmem ↦
        s.2 <| by
          have hs_mem : s.1 ∈ Ideal.comap (algebraMap S T) 𝔮' := Ideal.mem_comap.mpr hmem
          rw [hcomap_𝔮'] at hs_mem
          exact hs_mem
      rw [IsScalarTower.algebraMap_apply S T Q']
      exact IsLocalization.map_units Q' ⟨algebraMap S T s.1, hs'⟩
    · obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮'.primeCompl q'
      obtain ⟨⟨s₁, w₁⟩, ht⟩ := IsLocalization.mk'_surjective W t
      obtain ⟨⟨s₂, w₂⟩, hu⟩ := IsLocalization.mk'_surjective W u.1
      dsimp only at ht hu
      obtain ⟨r₁, hr₁, hw₁⟩ := w₁.2
      obtain ⟨r₂, hr₂, hw₂⟩ := w₂.2
      have hr₁_q : algebraMap R S r₁ ∈ 𝔮.primeCompl := hr₁
      have hs₂_q : s₂ ∈ 𝔮.primeCompl := hmem_𝔮_compl s₂ w₂ u hu
      refine ⟨⟨algebraMap R S r₂ * s₁, ⟨algebraMap R S r₁ * s₂,
        𝔮.primeCompl.mul_mem hr₁_q hs₂_q⟩⟩, ?_⟩
      dsimp only
      have hspec1 : algebraMap S T (algebraMap R S r₁) * t = algebraMap S T s₁ := by
        rw [← ht, hw₁]; exact IsLocalization.mk'_spec' T s₁ w₁
      have hspec2 : algebraMap S T (algebraMap R S r₂) * u.1 = algebraMap S T s₂ := by
        rw [← hu, hw₂]; exact IsLocalization.mk'_spec' T s₂ w₂
      have hspecQ : IsLocalization.mk' Q' t u * algebraMap T Q' u.1 = algebraMap T Q' t := by
        rw [mul_comm, IsLocalization.mk'_spec']
      rw [IsScalarTower.algebraMap_apply S T Q', IsScalarTower.algebraMap_apply S T Q',
        map_mul, map_mul, map_mul, map_mul, mul_comm (IsLocalization.mk' Q' t u)]
      calc (algebraMap T Q' (algebraMap S T (algebraMap R S r₁)) *
              algebraMap T Q' (algebraMap S T s₂)) * IsLocalization.mk' Q' t u
          = algebraMap T Q' (algebraMap S T (algebraMap R S r₁)) *
              (algebraMap T Q' (algebraMap S T (algebraMap R S r₂)) *
                (IsLocalization.mk' Q' t u * algebraMap T Q' u.1)) := by
            rw [← hspec2, map_mul]; ring
        _ = algebraMap T Q' (algebraMap S T (algebraMap R S r₂)) *
              (algebraMap T Q' (algebraMap S T (algebraMap R S r₁)) * algebraMap T Q' t) := by
            rw [hspecQ]; ring
        _ = algebraMap T Q' (algebraMap S T (algebraMap R S r₂)) *
              algebraMap T Q' (algebraMap S T s₁) := by rw [← map_mul, hspec1]
    · have hinj_TQ' : Function.Injective (algebraMap T Q') :=
        IsLocalization.injective Q' 𝔮'.primeCompl_le_nonZeroDivisors
      rw [IsScalarTower.algebraMap_apply S T Q'] at h
      simp [hinj_ST (hinj_TQ' h)]
  let eQ : Q ≃ₐ[S] Q' := @IsLocalization.algEquiv S _ 𝔮.primeCompl Q _ _ _ Q' _ _ hloc_Q'
  have hnoeth_Q' : IsNoetherianRing Q' := IsLocalization.isNoetherianRing 𝔮'.primeCompl Q' inferInstance
  have hufd_Q' : UniqueFactorizationMonoid Q' := eQ.toMulEquiv.uniqueFactorizationMonoid hUFD_Q
  -- Identify `LocalizedModule 𝔮.primeCompl (DualMod R S)` with `LocalizedModule 𝔮'.primeCompl (DualMod A T)`.
  let toAT_fun (φ : DualMod R S) : DualMod A T :=
    ⟨hb_AT.lift ((Algebra.linearMap R A).comp φ.toFun)⟩
  have htoAT_apply (φ : DualMod R S) (x : S) :
      (toAT_fun φ).toFun (algebraMap S T x) = algebraMap R A (φ.toFun x) :=
    hb_AT.lift_eq _ x
  have hb_ext (f g : T →ₗ[A] A) (h : ∀ x : S, f (algebraMap S T x) = g (algebraMap S T x)) :
      f = g := by
    ext t; obtain ⟨⟨x, u⟩, hu⟩ := hloc_ST.surj t
    have hc : algebraMap R A u.1 * f t = algebraMap R A u.1 * g t := by
      rw [← Algebra.smul_def, ← Algebra.smul_def, ← algebraMap_smul A u.1 (f t),
        ← algebraMap_smul A u.1 (g t), ← f.map_smul, ← g.map_smul,
        algebraMap_smul A u.1 t, ← Submonoid.smul_def u t, hu]
      exact h x
    exact (IsLocalization.map_units A u).mul_left_cancel hc
  let toAT : DualMod R S →ₗ[S] DualMod A T :=
    { toFun := toAT_fun
      map_add' := fun φ ψ ↦ by ext : 1; apply hb_ext; intro x; simp [htoAT_apply]
      map_smul' := fun s φ ↦ by
        ext : 1; apply hb_ext; intro x
        rw [RingHom.id_apply, htoAT_apply, DualMod.smul_toFun, ← algebraMap_smul T s,
          DualMod.smul_toFun, ← map_mul, htoAT_apply] }
  have htoAT_inj : Function.Injective toAT := fun φ₁ φ₂ h ↦ by
    ext x; apply hinj_RA; rw [← htoAT_apply φ₁ x, ← htoAT_apply φ₂ x]
    exact congrArg (fun φ : DualMod A T ↦ φ.toFun (algebraMap S T x)) h
  obtain ⟨m, p_split, ι_split, hpι⟩ := exists_splitting_fin (R := R) (S := S)
  have htoAT_surj_aux : ∀ ψ : DualMod A T, ∃ r ∈ 𝔭.primeCompl, ∃ φ : DualMod R S,
      toAT φ = (algebraMap S T (algebraMap R S r)) • ψ := by
    intro ψ
    choose q hq using fun k : Fin m ↦
      IsLocalization.mk'_surjective 𝔭.primeCompl (ψ.toFun (algebraMap S T (p_split (Finsupp.single k 1))))
    let D : R := ∏ k : Fin m, (q k).2.1
    let c : Fin m → R := fun k ↦ (∏ j ∈ Finset.univ.erase k, (q j).2.1) * (q k).1
    have hc_eq (k : Fin m) :
        algebraMap R A (c k) = algebraMap R A D * ψ.toFun (algebraMap S T (p_split (Finsupp.single k 1))) := by
      have hD_sp : algebraMap R A D =
          algebraMap R A (∏ j ∈ Finset.univ.erase k, (q j).2.1) * algebraMap R A (q k).2.1 := by
        rw [← map_mul, Finset.prod_erase_mul Finset.univ (fun j ↦ (q j).2.1) (Finset.mem_univ k)]
      have hqk : algebraMap R A (q k).2.1 *
          ψ.toFun (algebraMap S T (p_split (Finsupp.single k 1))) = algebraMap R A (q k).1 := by
        rw [← hq k]; exact IsLocalization.mk'_spec' A (q k).1 (q k).2
      rw [hD_sp, mul_assoc, hqk, ← map_mul]
    let φ : DualMod R S := ⟨(Finsupp.linearCombination R c).comp ι_split⟩
    refine ⟨D, prod_mem fun k _ ↦ (q k).2.2, φ, ?_⟩
    ext : 1; apply hb_ext; intro x
    change (toAT_fun φ).toFun (algebraMap S T x) = _
    rw [htoAT_apply, DualMod.smul_toFun, ← map_mul, show algebraMap R S D * x = D • x from
      (Algebra.smul_def D x).symm]
    have hsing (k : Fin m) : Finsupp.single k (ι_split x k) = (ι_split x k) • Finsupp.single k (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hx_decomp : x = ∑ k : Fin m, (ι_split x k) • p_split (Finsupp.single k 1) := by
      conv_lhs => rw [← LinearMap.id_apply (R := R) x, ← hpι, LinearMap.comp_apply,
        ← Finsupp.univ_sum_single (ι_split x), map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hsing k, map_smul]
    have hφx : φ.toFun x = ∑ k : Fin m, (ι_split x k) * c k := by
      change (Finsupp.linearCombination R c) (ι_split x) = _
      conv_lhs => rw [← Finsupp.univ_sum_single (ι_split x), map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hsing k, map_smul, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, one_mul]
    rw [hφx, map_sum]
    conv_rhs =>
      rw [show algebraMap S T (D • x) = algebraMap R A D • algebraMap S T x from by
        rw [Algebra.smul_def, map_mul, ← hRAT, Algebra.smul_def],
        ψ.toFun.map_smul, smul_eq_mul]
      rw [hx_decomp, map_sum, _root_.map_sum ψ.toFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, map_mul (algebraMap S T), ← hRAT,
      ← Algebra.smul_def (algebraMap R A (ι_split x k)), ψ.toFun.map_smul, smul_eq_mul,
      map_mul, hc_eq k]
    ring
  let toQ' : DualMod R S →ₗ[S] LocalizedModule 𝔮'.primeCompl (DualMod A T) :=
    ((LocalizedModule.mkLinearMap 𝔮'.primeCompl (DualMod A T)).restrictScalars S).comp toAT
  have hloc_toQ' : IsLocalizedModule 𝔮.primeCompl toQ' := by
    refine ⟨fun s ↦ ?_, fun m' ↦ ?_, fun {φ₁ φ₂} h ↦ ?_⟩
    · have hs' : algebraMap S T s.1 ∈ 𝔮'.primeCompl := fun hmem ↦
        s.2 <| by
          have hs_mem : s.1 ∈ Ideal.comap (algebraMap S T) 𝔮' := Ideal.mem_comap.mpr hmem
          rw [hcomap_𝔮'] at hs_mem
          exact hs_mem
      let hu := (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap 𝔮'.primeCompl (DualMod A T))
        ⟨algebraMap S T s.1, hs'⟩).unit
      refine ⟨⟨algebraMap S (Module.End S (LocalizedModule 𝔮'.primeCompl (DualMod A T))) s.1,
        (hu⁻¹ : (Module.End T _)ˣ).1.restrictScalars S,
        LinearMap.ext fun m ↦ by change s.1 • ((hu⁻¹ : _).1 m) = m; rw [← algebraMap_smul T s.1]; exact LinearMap.congr_fun hu.mul_inv m,
        LinearMap.ext fun m ↦ by change (hu⁻¹ : _).1 (s.1 • m) = m; rw [← algebraMap_smul T s.1]; exact LinearMap.congr_fun hu.inv_mul m⟩, rfl⟩
    · induction m' using LocalizedModule.induction_on with
      | h ψ u =>
      obtain ⟨r, hr, φ, hφ⟩ := htoAT_surj_aux ψ
      obtain ⟨⟨s₂, w₂⟩, hu⟩ := IsLocalization.mk'_surjective W u.1; dsimp only at hu
      obtain ⟨r₂, hr₂, hw₂⟩ := w₂.2
      have hs₂_q : s₂ ∈ 𝔮.primeCompl := hmem_𝔮_compl s₂ w₂ u hu
      refine ⟨⟨(algebraMap R S r₂) • φ, ⟨s₂ * algebraMap R S r, 𝔮.primeCompl.mul_mem hs₂_q hr⟩⟩, ?_⟩
      change (s₂ * algebraMap R S r) • LocalizedModule.mk ψ u = LocalizedModule.mk (toAT ((algebraMap R S r₂) • φ)) 1
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]; refine ⟨1, ?_⟩
      simp only [one_smul, toAT.map_smul, hφ]
      have hspec2 : algebraMap S T (algebraMap R S r₂) * u.1 = algebraMap S T s₂ := by
        rw [← hu, hw₂]; exact IsLocalization.mk'_spec' T s₂ w₂
      rw [Submonoid.smul_def, ← algebraMap_smul T (algebraMap R S r₂),
        ← algebraMap_smul T (s₂ * algebraMap R S r),
        smul_smul u.1 (algebraMap S T (algebraMap R S r₂)),
        smul_smul _ (algebraMap S T (algebraMap R S r)), mul_comm u.1 _, hspec2, ← map_mul, mul_comm s₂]
    · dsimp only [toQ'] at h
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq, one_smul] at h
      obtain ⟨v, hv⟩ := h
      obtain ⟨⟨sv, wv⟩, hsv⟩ := IsLocalization.mk'_surjective W v.1; dsimp only at hsv
      obtain ⟨rv, hrv, hwv⟩ := wv.2
      refine ⟨⟨sv, hmem_𝔮_compl sv wv v hsv⟩, ?_⟩
      have hrv_unit : algebraMap S T (algebraMap R S rv) * v.1 = algebraMap S T sv := by
        rw [hwv, ← hsv]; exact IsLocalization.mk'_spec' T sv wv
      have hsv_AT : toAT (sv • φ₁) = toAT (sv • φ₂) := by
        rw [toAT.map_smul, toAT.map_smul, ← algebraMap_smul T sv, ← hrv_unit, mul_smul,
          ← Submonoid.smul_def v, show v • toAT φ₁ = v • toAT φ₂ from hv,
          Submonoid.smul_def, ← mul_smul, hrv_unit, algebraMap_smul T]
      exact htoAT_inj hsv_AT
  let instModQ : Module Q (LocalizedModule 𝔮'.primeCompl (DualMod A T)) := Module.compHom _ (eQ.toRingHom)
  have instTowerSQ : @IsScalarTower S Q (LocalizedModule 𝔮'.primeCompl (DualMod A T)) _ instModQ.toSMul _ :=
    @IsScalarTower.mk S Q (LocalizedModule 𝔮'.primeCompl (DualMod A T)) _ instModQ.toSMul _ fun s q m ↦ by
      change eQ (s • q) • m = s • (eQ q • m)
      rw [map_smul, Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_apply S T Q', algebraMap_smul Q', algebraMap_smul T]
  have hfin_RS : Module.Finite S (DualMod R S) := dualMod_finite_over_S R S
  exact @dualMod_away_equiv_finish R S A T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinj_AT
    hint_AT hfin_AT hfree_AT 𝔮 _ 𝔮' h𝔮'_prime _ _ hloc_Q' hnoeth_Q' hufd_Q' hfin_RS
    instModQ instTowerSQ eQ (fun _ _ ↦ rfl) toQ' hloc_toQ'

/-- For finite projective integral-domain extension `R ↪ S` of Noetherian rings and a prime `𝔮`
of `S` such that both `R_{𝔮 ∩ R}` and `S_𝔮` are UFDs, there exists `s ∉ 𝔮` such that
`(DualMod R S)_s ≃ₗ[S_s] S_s`. -/
theorem dualMod_away_equiv_self
    {R S : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    [Module.Finite R S] [Module.Projective R S]
    (𝔮 : Ideal S) [𝔮.IsPrime]
    (hUFD_A : UniqueFactorizationMonoid (Localization.AtPrime (𝔮.comap (algebraMap R S))))
    (hUFD_Q : UniqueFactorizationMonoid (Localization.AtPrime 𝔮)) :
    ∃ s ∉ 𝔮, Nonempty (LocalizedModule (Submonoid.powers s) (DualMod R S) ≃ₗ[Localization.Away s]
      Localization.Away s) := by
  classical
  let 𝔭 : Ideal R := 𝔮.comap (algebraMap R S)
  let A := Localization.AtPrime 𝔭
  let W : Submonoid S := 𝔭.primeCompl.map (algebraMap R S)
  let T := Localization W
  have hW_le : W ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.ne_zero (𝔭.primeCompl_le_nonZeroDivisors hr)
      (hinj (h0.trans (map_zero _).symm))
  have hinj_ST : Function.Injective (algebraMap S T) := IsLocalization.injective T hW_le
  have hdom_T : IsDomain T := IsLocalization.isDomain_localization hW_le
  have hnoeth_A : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔭.primeCompl A inferInstance
  have hnoeth_T : IsNoetherianRing T := IsLocalization.isNoetherianRing W T inferInstance
  let fAT : A →+* T := IsLocalization.lift (M := 𝔭.primeCompl) (S := A)
    (g := (algebraMap S T).comp (algebraMap R S)) fun r ↦
      IsLocalization.map_units (M := W) T ⟨algebraMap R S r.1, r.1, r.2, rfl⟩
  let instAT : Algebra A T := fAT.toAlgebra
  have hRAT : ∀ r : R, @algebraMap A T _ _ instAT (algebraMap R A r) =
      algebraMap S T (algebraMap R S r) :=
    fun r ↦ IsLocalization.lift_eq (M := 𝔭.primeCompl) (S := A) _ r
  have instTowerRAT : @IsScalarTower R A T _ instAT.toSMul _ :=
    @IsScalarTower.mk R A T _ instAT.toSMul _ fun r a t ↦ by
      show (@algebraMap A T _ _ instAT (r • a)) * t = r • ((@algebraMap A T _ _ instAT a) * t)
      rw [Algebra.smul_def, map_mul, hRAT r, Algebra.smul_def, IsScalarTower.algebraMap_apply R S T r,
        mul_assoc]
  let instModST : Module S (DualMod A T) := Module.compHom (DualMod A T) (algebraMap S T)
  have instTowerST : @IsScalarTower S T (DualMod A T) _ _ instModST.toSMul := ⟨fun s t φ ↦ by
    change (s • t) • φ = algebraMap S T s • (t • φ); rw [Algebra.smul_def, smul_smul]⟩
  exact @dualMod_away_equiv_self_aux R S A T _ _ _ _ _ _ _ hinj _ _ 𝔮 _ hUFD_Q
    _ _ hnoeth_A hUFD_A inferInstance _ Localization.isLocalization _ hdom_T hnoeth_T _ _
    Localization.isLocalization instAT instTowerRAT _ instModST instTowerST hinj_ST hRAT

end

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
