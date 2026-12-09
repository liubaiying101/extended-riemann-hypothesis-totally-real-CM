module

public import Lib.General.Algebra.Determinantal.EagonNorthcottComplex
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Depth Acyclicity Criterion and Eagon–Northcott Acyclicity (`BR64` Thm 2.4(2))

Helper module containing the depth-acyclicity lemma (`depth_acyclicity_criterion_aux`),
Cohen–Macaulay `height ≤ depth` (`height_le_depth_of_isCohenMacaulay_aux`), and Eagon–Northcott
acyclicity under depth ≥ `m - 1` (`eagonNorthcottComplex_exactAt_of_depth_ge_aux`).
-/

@[expose] public section

open CategoryTheory

namespace Lib.General.Algebra.Determinantal

universe u

section DepthAcyclicityAux

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma ideal_depth_ge_of_free_finite {R : Type u} [CommRing R] (I : Ideal R) {n : ℕ}
    (hn : (n : ℕ∞) ≤ I.depth (ModuleCat.of R R)) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : (n : ℕ∞) ≤ I.depth (ModuleCat.of R M) := by
  by_cases hM : Subsingleton M
  · rw [Ideal.depth_eq_top_of_subsingleton]; exact le_top
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
  have : Nontrivial R := Module.nontrivial R M
  let b := Module.Free.chooseBasis R M
  rw [Ideal.depth_eq_of_linearEquiv I
    (b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm))]
  induction Fintype.card (Module.Free.ChooseBasisIndex R M) with
  | zero => rw [Ideal.depth_eq_top_of_subsingleton]; exact le_top
  | succ k ih =>
    rw [Ideal.depth_eq_of_linearEquiv I (Fin.consLinearEquiv R (fun _ : Fin (k + 1) => R)).symm]
    exact (le_inf hn ih).trans (Ideal.depth_min_fst_trd_le_snd_of_exact I
      (LinearMap.inl R R _) (LinearMap.snd R R _)
      Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective)

private lemma one_le_ideal_depth_of_injective {R : Type u} [CommRing R] (I : Ideal R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (hN : 1 ≤ I.depth (ModuleCat.of R N)) :
    1 ≤ I.depth (ModuleCat.of R M) := by
  rw [Order.one_le_iff_ne_zero, Ideal.depth, ne_eq,
    ModuleCat.depth_eq_zero_iff_nontrivial_linearMap] at hN ⊢
  exact fun hnt => hN (Function.Injective.nontrivial
    (f := fun g : Shrink.{u} (R ⧸ I) →ₗ[R] M => f.comp g)
    fun g₁ g₂ h => LinearMap.ext fun x => hf (LinearMap.congr_fun h x))

private lemma subsingleton_of_one_le_depth_of_tors {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) {H : Type u} [AddCommGroup H] [Module R H]
    (h1 : 1 ≤ I.depth (ModuleCat.of R H))
    (htors : ∀ r ∈ I, ∀ x : H, ∃ k : ℕ, r ^ k • x = 0) : Subsingleton H := by
  classical
  by_contra hnt
  have := not_subsingleton_iff_nontrivial.mp hnt
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R H y)
  have hIJ : I ≤ J.radical := fun r hr => by obtain ⟨k, hk⟩ := htors r hr y; exact ⟨k, by simpa [J] using hk⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ (IsNoetherian.noetherian I)
  have hexN : ∃ m : ℕ, I ^ m ≤ J := ⟨N, hN⟩
  let k := Nat.find hexN
  have hk0 : k ≠ 0 := fun h => by
    have h1J : (1 : R) ∉ J := by simp [J, hy]
    exact h1J (Nat.find_spec hexN (by simp [k, h]))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨a, haI, haJ⟩ := IsConcreteLE.not_le_iff_exists.mp
    (Nat.find_min hexN (show m < k by rw [hm]; exact Nat.lt_succ_self m))
  let z : H := a • y
  have hz : z ≠ 0 := by simpa [J, z] using haJ
  have hann : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R H z) := fun r hr => by
    have hk_le : I ^ k ≤ J := Nat.find_spec hexN
    rw [hm] at hk_le
    dsimp only [z]
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← mul_smul]
    exact hk_le (by rw [pow_succ']; exact Ideal.mul_mem_mul hr haI)
  let g : (R ⧸ I) →ₗ[R] H := I.liftQ (LinearMap.toSpanSingleton R H z) hann
  have hntg : Nontrivial ((R ⧸ I) →ₗ[R] H) := ⟨⟨g, 0, fun h => hz (by
    have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk (1 : R))
    change g (Submodule.Quotient.mk (1 : R)) = 0 at h1
    rwa [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1)⟩⟩
  rw [Order.one_le_iff_ne_zero, Ideal.depth, ne_eq, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap] at h1
  exact h1 (((Shrink.linearEquiv R (R ⧸ I)).arrowCongr (LinearEquiv.refl R H)).nontrivial)

private lemma enat_le_sub_one {a : ℕ} {b : ℕ∞} (h : ((a + 1 : ℕ) : ℕ∞) ≤ b) : (a : ℕ∞) ≤ b - 1 := by
  cases b with | top => simp | coe b => norm_cast at h ⊢; omega

theorem depth_acyclicity_criterion_aux (I : Ideal R) (n : ℕ)
    (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfree : ∀ q, Module.Free R (C.X q))
    (hfin : ∀ q, Module.Finite R (C.X q))
    (hvanish : ∀ q, n < q → Subsingleton (C.X q))
    (htors : ∀ q, ∀ r ∈ I, ∀ x : C.homology (q + 1), ∃ k : ℕ, r ^ k • x = 0)
    (hdepth : (n : ℕ∞) ≤ I.depth (ModuleCat.of R R))
    (q : ℕ) : C.ExactAt (q + 1) := by
  have exact_of_sub : ∀ k, Subsingleton (C.X (k + 1)) → C.ExactAt (k + 1) := fun k _ => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have : Subsingleton (C.homology (k + 1)) := ⟨fun x y => by
      obtain ⟨x', rfl⟩ := C.moduleCat_homologyπ_surjective (k + 1) x
      obtain ⟨y', rfl⟩ := C.moduleCat_homologyπ_surjective (k + 1) y
      exact congrArg (C.homologyπ (k + 1)).hom (C.moduleCat_iCycles_injective (k + 1) (Subsingleton.elim _ _))⟩
    exact ModuleCat.isZero_of_subsingleton _
  suffices h : ∀ d k, n - k ≤ d → C.ExactAt (k + 1) from h (n - q) q le_rfl
  intro d; induction d with
  | zero => intro k hk; exact exact_of_sub k (hvanish (k + 1) (by omega))
  | succ d ih =>
    intro k hk
    by_cases hnk : n ≤ k
    · exact exact_of_sub k (hvanish (k + 1) (by omega))
    let Z (j : ℕ) : Submodule R (C.X (j + 1)) := LinearMap.ker (C.d (j + 1) j).hom
    let B (j : ℕ) : Submodule R (C.X j) := LinearMap.range (C.d (j + 1) j).hom
    have hCX (j : ℕ) : (n : ℕ∞) ≤ I.depth (ModuleCat.of R (C.X j)) :=
      let _ := hfree j; let _ := hfin j; ideal_depth_ge_of_free_finite I hdepth (C.X j)
    have hZB_exact (j : ℕ) : Function.Exact (Z j).subtype (C.d (j + 1) j).hom.rangeRestrict := fun x => by
      simp [Z, Subtype.ext_iff]
    have hBZ_eq (j : ℕ) (hj : k < j) : B (j + 1) = Z j := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((HomologicalComplex.exactAt_iff' C (j + 2) (j + 1) j (by simp) (by simp)).1 (ih j (by omega)))
      exact (LinearMap.exact_iff.1 hex).symm
    suffices hsub : Subsingleton (C.homology (k + 1)) from
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (ModuleCat.isZero_of_subsingleton _)
    refine subsingleton_of_one_le_depth_of_tors I ?_ (htors k)
    let S := C.sc' (k + 2) (k + 1) k
    rw [Ideal.depth_eq_of_linearEquiv I ((C.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)).trans S.moduleCatHomologyIso).toLinearEquiv]
    have hKiso : ↥(LinearMap.ker S.g.hom) ≃ₗ[R] ↥(Z k) := LinearEquiv.ofEq _ _ rfl
    by_cases hkn1 : k + 1 = n
    · have : Subsingleton S.X₁ := hvanish (k + 2) (by omega)
      have hbot : S.moduleCatToCycles.range = ⊥ :=
        eq_bot_iff.mpr fun x ⟨y, hy⟩ => by rw [Subsingleton.elim y 0, map_zero] at hy; exact hy.symm
      change 1 ≤ I.depth (ModuleCat.of R (↥(LinearMap.ker S.g.hom) ⧸ S.moduleCatToCycles.range))
      rw [Ideal.depth_eq_of_linearEquiv I (Submodule.quotEquivOfEqBot _ hbot), Ideal.depth_eq_of_linearEquiv I hKiso]
      exact one_le_ideal_depth_of_injective I (Z k).subtype Subtype.val_injective
        (le_trans (by exact_mod_cast (by omega : 1 ≤ n)) (hCX (k + 1)))
    · have hZ_desc : ∀ m j, k + 1 ≤ j → j + m = n → ((j + 2 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R (Z j)) := by
        intro m; induction m with
        | zero =>
          intro j _ hjn
          have : Subsingleton (Z j) := ⟨fun a b => Subtype.ext (@Subsingleton.elim _ (hvanish (j + 1) (by omega)) _ _)⟩
          rw [Ideal.depth_eq_top_of_subsingleton]; exact le_top
        | succ m ihm =>
          intro j hj1 hjn
          by_cases hjn1 : j + 1 = n
          · have : Subsingleton (C.X (j + 2)) := hvanish (j + 2) (by omega)
            have hB : Subsingleton (B (j + 1)) := ⟨fun a b => by
              rcases a with ⟨_, x, rfl⟩; rcases b with ⟨_, y, rfl⟩
              exact Subtype.ext (by rw [Subsingleton.elim x y])⟩
            have : Subsingleton (Z j) := by rw [← hBZ_eq j (by omega)]; exact hB
            rw [Ideal.depth_eq_top_of_subsingleton]; exact le_top
          · have hB1 : ((j + 2 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R (B (j + 1))) :=
              le_trans (le_inf (le_trans (by exact_mod_cast (by omega : j + 2 ≤ n)) (hCX (j + 2)))
                (enat_le_sub_one (ihm (j + 1) (by omega) (by omega))))
                (Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact I (Z (j + 1)).subtype
                  (C.d (j + 2) (j + 1)).hom.rangeRestrict (hZB_exact (j + 1))
                  Subtype.val_injective (LinearMap.surjective_rangeRestrict _))
            rwa [← Ideal.depth_eq_of_linearEquiv I (LinearEquiv.ofEq _ _ (hBZ_eq j (by omega)))]
      have hBk1 : ((k + 2 : ℕ) : ℕ∞) ≤ I.depth (ModuleCat.of R (B (k + 1))) :=
        le_trans (le_inf (le_trans (by exact_mod_cast (by omega : k + 2 ≤ n)) (hCX (k + 2)))
          (enat_le_sub_one (hZ_desc (n - (k + 1)) (k + 1) le_rfl (by omega))))
          (Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact I (Z (k + 1)).subtype
            (C.d (k + 2) (k + 1)).hom.rangeRestrict (hZB_exact (k + 1))
            Subtype.val_injective (LinearMap.surjective_rangeRestrict _))
      have hBk : (1 : ℕ∞) ≤ I.depth (ModuleCat.of R (B k)) :=
        one_le_ideal_depth_of_injective I (B k).subtype Subtype.val_injective
          (le_trans (by exact_mod_cast (by omega : 1 ≤ n)) (hCX k))
      have hZk : (2 : ℕ∞) ≤ I.depth (ModuleCat.of R (Z k)) := by
        refine le_trans (le_inf (le_trans (by exact_mod_cast (by omega : 2 ≤ n)) (hCX (k + 1))) ?_)
          (Ideal.depth_min_snd_trd_add_one_le_fst_of_exact I (Z k).subtype
            (C.d (k + 1) k).hom.rangeRestrict (hZB_exact k) Subtype.val_injective (LinearMap.surjective_rangeRestrict _))
        rw [← one_add_one_eq_two]; change 1 + 1 ≤ I.depth (ModuleCat.of R (B k)) + 1; exact add_le_add hBk le_rfl
      let B' := S.moduleCatToCycles.range
      have hB'iso : B' ≃ₗ[R] B (k + 1) :=
        (Submodule.equivMapOfInjective (LinearMap.ker S.g.hom).subtype Subtype.val_injective B').trans
          (LinearEquiv.ofEq _ _ (by ext x; simp [B', B, S, ShortComplex.moduleCatToCycles]))
      have hB'depth : (2 : ℕ∞) ≤ I.depth (ModuleCat.of R B') := by
        rw [Ideal.depth_eq_of_linearEquiv I hB'iso]; exact le_trans (by exact_mod_cast (by omega : 2 ≤ k + 2)) hBk1
      rw [← Ideal.depth_eq_of_linearEquiv I hKiso] at hZk
      change 1 ≤ I.depth (ModuleCat.of R (↥(LinearMap.ker S.g.hom) ⧸ B'))
      exact le_trans (le_inf ((by decide : (1 : ℕ∞) ≤ 2).trans hZk) (enat_le_sub_one hB'depth))
        (Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact I B'.subtype B'.mkQ
          (LinearMap.exact_subtype_mkQ B') Subtype.val_injective B'.mkQ_surjective)

omit [IsNoetherianRing R] in
theorem height_le_depth_of_isCohenMacaulay_aux [TauCeti.Ring.IsCohenMacaulay R] (I : Ideal R) :
    I.height ≤ I.depth (ModuleCat.of R R) := by
  by_cases hI : I = ⊤
  · rw [hI, Ideal.depth_eq_top_of_smul_top_eq_top ⊤ (ModuleCat.of R R) (by simp)]
    exact le_top
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  obtain ⟨rs, hlen, hmem, hreg⟩ := TauCeti.exists_isWeaklyRegular_of_le_depth_localizedModule
    (R := R) (M := R) I n fun p _ hIp => by
      have h1 : (n : ℕ∞) ≤ p.height := hn.trans (Ideal.height_mono hIp)
      have h2 : (p.height : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p) :=
        (IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)).symm
      have h3 : Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) :=
        TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p
      have h4 := h3.depth_eq
      rw [Module.supportDim_self_eq_ringKrullDim, ← h2, WithBot.coe_inj] at h4
      rw [Ideal.depth_localizedModule_self p, h4]
      exact h1
  rw [Ideal.depth_eq_sSup_length_isWeaklyRegular]
  exact hlen ▸ le_sSup ⟨rs, hreg, hmem, rfl⟩

theorem eagonNorthcottComplex_exactAt_of_depth_ge_aux {m : ℕ}
    (φ : (Fin m → R) →ₗ[R] (Fin 2 → R))
    (hdepth : ((m - 1 : ℕ) : ℕ∞) ≤ (minorsIdeal2 φ).depth (ModuleCat.of R R))
    (q : ℕ) : (eagonNorthcottComplex φ).ExactAt (q + 1) := by
  have hfree : ∀ k, Module.Free R ((eagonNorthcottComplex φ).X k) := fun k => by
    cases k with
    | zero => change Module.Free R R; infer_instance
    | succ k =>
      change Module.Free R (Fin (k + 1) → ⋀[R]^(k + 2) (Fin m → R))
      have : Module.Free R (⋀[R]^(k + 2) (Fin m → R)) :=
        Module.Free.of_basis ((Pi.basisFun R (Fin m)).exteriorPower (k + 2))
      infer_instance
  have hfin : ∀ k, Module.Finite R ((eagonNorthcottComplex φ).X k) := fun k => by
    cases k with
    | zero => change Module.Finite R R; infer_instance
    | succ k =>
      change Module.Finite R (Fin (k + 1) → ⋀[R]^(k + 2) (Fin m → R))
      have : Module.Finite R (⋀[R]^(k + 2) (Fin m → R)) :=
        Module.Finite.of_basis ((Pi.basisFun R (Fin m)).exteriorPower (k + 2))
      infer_instance
  exact depth_acyclicity_criterion_aux (minorsIdeal2 φ) (m - 1) (eagonNorthcottComplex φ)
    hfree hfin (fun k hk => eagonNorthcottComplex_X_subsingleton φ (by omega) (by omega))
    (fun k r hr x => exists_pow_smul_homology_eq_zero_of_mem_minorsIdeal2 φ hr (k + 1) x)
    hdepth q

end DepthAcyclicityAux

end Lib.General.Algebra.Determinantal
