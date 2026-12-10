module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.HilbertModularForms.Geometry.Engine.RMLiftSpanning
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_exists_artinianLocal_lift [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {K_comp : Type} [Field K_comp]
    {x₀' : Spec (.of K_comp) ⟶ rmModuli2 Xsh}
    {x₁' : Spec (.of K_comp) ⟶ Xsh.U_sh.toScheme}
    (hx₁'_pi : x₁' ≫ rmModuli2π Xsh = x₀')
    {z' : Spec (.of (TrivSqZeroExt K_comp K_comp)) ⟶ rmModuli2 Xsh}
    (hq' : sqZeroReduction K_comp K_comp ≫ z' = x₀') :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra K_comp B)
      (_ : FiniteDimensional K_comp B)
      (π_B : B →ₐ[K_comp] K_comp)
      (ψ_B : TrivSqZeroExt K_comp K_comp →+* B)
      (z1_B : Spec (.of B) ⟶ Xsh.U_sh.toScheme),
      Function.Injective ψ_B ∧
      specMap π_B.toRingHom ≫ z1_B = x₁' ∧
      z1_B ≫ rmModuli2π Xsh = specMap ψ_B ≫ z' ∧
      specMap π_B.toRingHom ≫ specMap ψ_B = sqZeroReduction K_comp K_comp ∧
      ψ_B.comp (algebraMap K_comp (TrivSqZeroExt K_comp K_comp)) = algebraMap K_comp B := by
  classical
  have hfin_π : IsFinite (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).1
  have hflat_π : Flat (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).2.1
  let R₁ := TrivSqZeroExt K_comp K_comp
  let P_z := pullback (rmModuli2π Xsh) z'
  have hfin_Pz : IsFinite (pullback.snd (rmModuli2π Xsh) z') :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (rmModuli2π Xsh) z') hfin_π
  have hflat_Pz : Flat (pullback.snd (rmModuli2π Xsh) z') :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (rmModuli2π Xsh) z') hflat_π
  have : IsAffine P_z := isAffine_of_isAffineHom (pullback.snd (rmModuli2π Xsh) z')
  let S_z := Γ(P_z, ⊤)
  let ψ_S : CommRingCat.of R₁ →+* S_z :=
    ((Scheme.ΓSpecIso (.of R₁)).inv ≫ (pullback.snd (rmModuli2π Xsh) z').appTop).hom
  let _ : Algebra R₁ S_z := ψ_S.toAlgebra
  have h_fin_R1_Sz : Module.Finite R₁ S_z := by
    have hfin_app : (pullback.snd (rmModuli2π Xsh) z').appTop.hom.Finite :=
      IsFinite.finite_app (pullback.snd (rmModuli2π Xsh) z') ⊤ (isAffineOpen_top _)
    let _ : Algebra R₁ Γ(Spec (.of R₁), ⊤) := (Scheme.ΓSpecIso (.of R₁)).inv.hom.toAlgebra
    have : Module.Finite R₁ Γ(Spec (.of R₁), ⊤) :=
      Module.Finite.of_surjective (Algebra.ofId R₁ Γ(Spec (.of R₁), ⊤)).toLinearMap
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R₁)).inv).2
    let _ : Algebra Γ(Spec (.of R₁), ⊤) S_z :=
      (pullback.snd (rmModuli2π Xsh) z').appTop.hom.toAlgebra
    have : Module.Finite Γ(Spec (.of R₁), ⊤) S_z := hfin_app
    have : IsScalarTower R₁ Γ(Spec (.of R₁), ⊤) S_z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.trans Γ(Spec (.of R₁), ⊤) S_z
  let _ : Algebra K_comp S_z := (ψ_S.comp (algebraMap K_comp R₁)).toAlgebra
  have : IsScalarTower K_comp R₁ S_z := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K_comp R₁ :=
    Module.Finite.equiv (LinearEquiv.symm
      (show TrivSqZeroExt K_comp K_comp ≃ₗ[K_comp] (K_comp × K_comp) from
        { toFun := fun x ↦ (x.fst, x.snd)
          invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
          left_inv := fun x ↦ by
            ext
            · exact rmModuli2_tsze_fst x.fst x.snd
            · exact rmModuli2_tsze_snd x.fst x.snd
          right_inv := fun p ↦ by
            ext
            · exact rmModuli2_tsze_fst p.1 p.2
            · exact rmModuli2_tsze_snd p.1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun c x ↦ by
            ext
            · change (c • x).fst = c * x.fst
              rw [TrivSqZeroExt.fst_smul, smul_eq_mul]
            · change (c • x).snd = c * x.snd
              rw [TrivSqZeroExt.snd_smul, smul_eq_mul] }))
  have : FiniteDimensional K_comp S_z := Module.Finite.trans R₁ S_z
  let lift_K : Spec (.of K_comp) ⟶ P_z :=
    pullback.lift x₁' (sqZeroReduction K_comp K_comp) (by rw [hx₁'_pi, hq'])
  let π_S : S_z →+* K_comp := (lift_K.appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom).hom
  have hπ_S_alg : ∀ c : K_comp, π_S (algebraMap K_comp S_z c) = c := fun c ↦ by
    have h1 : (pullback.snd (rmModuli2π Xsh) z').appTop ≫ lift_K.appTop =
        (sqZeroReduction K_comp K_comp).appTop := by
      rw [← Scheme.Hom.comp_appTop, pullback.lift_snd]
    have h2 : (Scheme.ΓSpecIso (.of R₁)).inv ≫ (pullback.snd (rmModuli2π Xsh) z').appTop ≫
        lift_K.appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom =
        CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom := by
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom)
      rw [← Category.assoc ((pullback.snd (rmModuli2π Xsh) z').appTop)
        lift_K.appTop ((Scheme.ΓSpecIso (.of K_comp)).hom), h1]
      change (Scheme.ΓSpecIso (.of R₁)).inv ≫
          (sqZeroReduction K_comp K_comp).appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom = _
      rw [show (sqZeroReduction K_comp K_comp).appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom =
          (Scheme.ΓSpecIso (.of R₁)).hom ≫
            CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom from hnat,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h3 := ConcreteCategory.congr_hom h2 (algebraMap K_comp R₁ c)
    have h_alg : algebraMap K_comp S_z c =
        (pullback.snd (rmModuli2π Xsh) z').appTop.hom
          ((Scheme.ΓSpecIso (.of R₁)).inv.hom (algebraMap K_comp R₁ c)) := rfl
    dsimp [π_S]
    rw [h_alg]
    change (lift_K.appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom).hom
        ((pullback.snd (rmModuli2π Xsh) z').appTop.hom
          ((Scheme.ΓSpecIso (.of R₁)).inv.hom (algebraMap K_comp R₁ c))) = c
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h3]
    change fstHom K_comp K_comp K_comp (algebraMap K_comp (TrivSqZeroExt K_comp K_comp) c) = c
    rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl]
  let m₀ : Ideal S_z := RingHom.ker π_S
  have hm₀_max : m₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective π_S fun c ↦ ⟨algebraMap K_comp S_z c, hπ_S_alg c⟩
  let B := Localization.AtPrime m₀
  have : IsLocalRing B := inferInstance
  have : IsScalarTower K_comp S_z B := inferInstance
  have h_surj_loc : Function.Surjective (algebraMap S_z B) := by
    have : IsArtinianRing S_z := IsArtinianRing.of_finite K_comp S_z
    have : IsNoetherianRing S_z := inferInstance
    obtain ⟨N_art, hN_art⟩ := IsArtinian.monotone_stabilizes
      ⟨(m₀ ^ ·), @Ideal.pow_le_pow_right _ _ m₀⟩
    have hpow_B : (IsLocalRing.maximalIdeal B) ^ N_art = (IsLocalRing.maximalIdeal B) ^ (N_art + 1) := by
      have h_eq : m₀ ^ N_art = m₀ ^ (N_art + 1) := hN_art (N_art + 1) (Nat.le_succ N_art)
      have h_map := congrArg (Ideal.map (algebraMap S_z B)) h_eq
      rw [Ideal.map_pow, Ideal.map_pow] at h_map
      have hm_eq : Ideal.map (algebraMap S_z B) m₀ = IsLocalRing.maximalIdeal B :=
        IsLocalization.AtPrime.map_eq_maximalIdeal m₀ B
      rwa [hm_eq] at h_map
    have hmB_nilp : (IsLocalRing.maximalIdeal B) ^ N_art = ⊥ := by
      have hfg : ((IsLocalRing.maximalIdeal B) ^ N_art).FG := IsNoetherian.noetherian _
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal B)
        ((IsLocalRing.maximalIdeal B) ^ N_art) hfg ?_ ?_
      · rw [smul_eq_mul, mul_comm, ← pow_succ]
        exact hpow_B.le
      · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro x
    obtain ⟨⟨r_s, s_s, hs_nmem⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl x
    have h_top : Ideal.span {s_s} ⊔ m₀ = ⊤ := by
      by_contra h_ne
      have h_eq := hm₀_max.eq_of_le h_ne le_sup_right
      exact hs_nmem (h_eq ▸ Ideal.mem_sup_left (Ideal.subset_span (rfl : s_s ∈ ({s_s} : Set S_z))))
    obtain ⟨u, hu, m, hm, h_sum⟩ := Submodule.mem_sup.mp (h_top ▸ Submodule.mem_top : (1 : S_z) ∈ _)
    obtain ⟨a_s, rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hm_B_nilp : (algebraMap S_z B m) ^ N_art = 0 := by
      have hm_mem : algebraMap S_z B m ∈ IsLocalRing.maximalIdeal B :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal m₀ B) ▸ Ideal.mem_map_of_mem _ hm
      exact Ideal.mem_bot.mp (hmB_nilp ▸ Ideal.pow_mem_pow hm_mem N_art)
    let inv_s : S_z := a_s * ∑ j ∈ Finset.range N_art, m ^ j
    refine ⟨r_s * inv_s, ?_⟩
    dsimp only
    symm
    apply (IsLocalization.mk'_eq_iff_eq_mul (M := m₀.primeCompl) (S := B)).mpr
    change algebraMap S_z B r_s = algebraMap S_z B (r_s * inv_s) * algebraMap S_z B s_s
    rw [← map_mul, mul_assoc r_s inv_s s_s, mul_comm inv_s s_s, map_mul]
    calc algebraMap S_z B r_s
        = algebraMap S_z B r_s * 1 := (mul_one _).symm
      _ = algebraMap S_z B r_s * algebraMap S_z B (s_s * inv_s) := by
          congr 1
          have h_geo : (1 - m) * ∑ j ∈ Finset.range N_art, m ^ j = 1 - m ^ N_art :=
            geom_sum_mul_neg m N_art ▸ by ring
          have h_as : s_s * a_s = 1 - m := by linear_combination h_sum
          symm
          calc algebraMap S_z B (s_s * inv_s)
              = algebraMap S_z B ((s_s * a_s) * ∑ j ∈ Finset.range N_art, m ^ j) := by
                dsimp [inv_s]; ring_nf
            _ = algebraMap S_z B (1 - m ^ N_art) := by rw [h_as, h_geo]
            _ = 1 := by rw [map_sub, map_one, map_pow, hm_B_nilp, sub_zero]
  have hfin_B : FiniteDimensional K_comp B :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K_comp S_z B).toLinearMap h_surj_loc
  let π_B_ring : B →+* K_comp := IsLocalization.lift (M := m₀.primeCompl) (S := B) (g := π_S)
    fun s ↦ by
      by_contra hnu
      have hs0 : π_S s.1 = 0 := by
        by_contra hs_ne
        exact hnu (Ne.isUnit hs_ne)
      exact s.2 (RingHom.mem_ker.mpr hs0)
  let π_B : B →ₐ[K_comp] K_comp :=
    { π_B_ring with
      commutes' := fun c ↦ by
        change π_B_ring (algebraMap S_z B (algebraMap K_comp S_z c)) = c
        rw [IsLocalization.lift_eq]
        exact hπ_S_alg c }
  let ψ_B : R₁ →+* B := (algebraMap S_z B).comp ψ_S
  have hψ_B_flat : ψ_B.Flat := by
    have hflat_S : ψ_S.Flat := by
      have h1 : (pullback.snd (rmModuli2π Xsh) z').appTop.hom.Flat :=
        HasRingHomProperty.appTop @Flat (pullback.snd (rmModuli2π Xsh) z') hflat_Pz
      have h_inv_flat : (ConcreteCategory.hom (Scheme.ΓSpecIso (.of R₁)).inv).Flat :=
        RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R₁)).inv)
      exact RingHom.Flat.comp h_inv_flat h1
    have hflat_loc : (algebraMap S_z B).Flat :=
      RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B m₀.primeCompl)
    exact RingHom.Flat.comp hflat_S hflat_loc
  have hψ_B_ff : ψ_B.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨hψ_B_flat, fun p_R1 ↦ ?_⟩
    obtain ⟨q_B⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    have h_uniq : ∀ p q : PrimeSpectrum R₁, p = q := fun p q ↦ by
      apply PrimeSpectrum.ext
      have h_max (r : PrimeSpectrum R₁) : r.asIdeal = IsLocalRing.maximalIdeal R₁ := by
        have hle : IsLocalRing.maximalIdeal R₁ ≤ r.asIdeal := by
          intro x hx
          have hx_fst : x.fst = 0 := by
            by_contra hne
            have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit hne)
            exact IsLocalRing.maximalIdeal.isMaximal R₁ |>.ne_top
              (Ideal.eq_top_of_isUnit_mem _ hx hu)
          have hx_sq : x ^ 2 = 0 := by
            dsimp only [R₁] at x hx_fst
            ext
            · change (x ^ 2).fst = 0; rw [pow_two, TrivSqZeroExt.fst_mul, hx_fst, mul_zero]
            · change (x ^ 2).snd = 0
              rw [pow_two, TrivSqZeroExt.snd_mul, hx_fst, zero_smul, op_smul_eq_mul, mul_zero,
                add_zero]
          exact r.isPrime.mem_of_pow_mem 2 (hx_sq ▸ r.asIdeal.zero_mem)
        exact ((IsLocalRing.maximalIdeal.isMaximal R₁).eq_of_le r.isPrime.ne_top hle).symm
      exact (h_max p).trans (h_max q).symm
    exact ⟨q_B, h_uniq _ _⟩
  have hψ_B_inj : Function.Injective ψ_B := hψ_B_ff.injective
  let f_B : Spec (.of B) ⟶ P_z := Spec.map (CommRingCat.ofHom (algebraMap S_z B)) ≫ P_z.isoSpec.inv
  let z1_B : Spec (.of B) ⟶ Xsh.U_sh.toScheme := f_B ≫ pullback.fst (rmModuli2π Xsh) z'
  let b_B : Spec (.of B) ⟶ Spec (.of R₁) := f_B ≫ pullback.snd (rmModuli2π Xsh) z'
  have hb_B_eq : b_B = specMap ψ_B := by
    dsimp [b_B, f_B, ψ_B, ψ_S]
    have h_iso_snd : P_z.isoSpec.inv ≫ pullback.snd (rmModuli2π Xsh) z' =
        Spec.map (CommRingCat.ofHom ψ_S) := by
      rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      rfl
    rw [Category.assoc, h_iso_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let q_B : Spec (.of K_comp) ⟶ Spec (.of B) := specMap π_B.toRingHom
  have hq1_B : q_B ≫ z1_B = x₁' := by
    have h_fB_q : q_B ≫ f_B = lift_K := by
      dsimp [q_B, f_B]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h_eq : CommRingCat.ofHom (π_B.toRingHom.comp (algebraMap S_z B)) = CommRingCat.ofHom π_S := by
        apply CommRingCat.hom_ext
        ext s
        change π_B_ring (algebraMap S_z B s) = π_S s
        exact IsLocalization.lift_eq _ _
      change Spec.map (CommRingCat.ofHom (π_B.toRingHom.comp (algebraMap S_z B))) ≫
          P_z.isoSpec.inv = lift_K
      rw [h_eq]
      apply (Iso.comp_inv_eq P_z.isoSpec).mpr
      rw [← Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
      rfl
    dsimp [z1_B]
    rw [← Category.assoc, h_fB_q]
    exact pullback.lift_fst _ _ _
  have hz1_B_pi : z1_B ≫ rmModuli2π Xsh = specMap ψ_B ≫ z' := by
    rw [← hb_B_eq]
    dsimp [z1_B, b_B]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hqb_B : q_B ≫ specMap ψ_B = sqZeroReduction K_comp K_comp := by
    dsimp [q_B, sqZeroReduction, specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    change π_B (ψ_B x) = (TrivSqZeroExt.fstHom K_comp K_comp K_comp) x
    have h_eq : π_S (ψ_S x) = x.fst := by
      have h1 : (pullback.snd (rmModuli2π Xsh) z').appTop ≫ lift_K.appTop =
          (sqZeroReduction K_comp K_comp).appTop := by
        rw [← Scheme.Hom.comp_appTop, pullback.lift_snd]
      have h2 : (Scheme.ΓSpecIso (.of R₁)).inv ≫ (pullback.snd (rmModuli2π Xsh) z').appTop ≫
          lift_K.appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom =
          CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom := by
        have hnat := Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom)
        rw [← Category.assoc ((pullback.snd (rmModuli2π Xsh) z').appTop)
          lift_K.appTop ((Scheme.ΓSpecIso (.of K_comp)).hom), h1]
        change (Scheme.ΓSpecIso (.of R₁)).inv ≫
            (sqZeroReduction K_comp K_comp).appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom = _
        rw [show (sqZeroReduction K_comp K_comp).appTop ≫ (Scheme.ΓSpecIso (.of K_comp)).hom =
            (Scheme.ΓSpecIso (.of R₁)).hom ≫
              CommRingCat.ofHom (fstHom K_comp K_comp K_comp).toRingHom from hnat,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact ConcreteCategory.congr_hom h2 x
    change π_B_ring (algebraMap S_z B (ψ_S x)) = x.fst
    rw [IsLocalization.lift_eq]
    exact h_eq
  exact ⟨B, inferInstance, inferInstance, inferInstance, hfin_B, π_B, ψ_B, z1_B,
    hψ_B_inj, hq1_B, hz1_B_pi, hqb_B, rfl⟩

end Lib.HilbertModularForms.Geometry.Engine
