module

public import Lib.HilbertModularForms.Geometry.Engine.RMAppTopTen
import Lib.HilbertModularForms.Geometry.Engine.RMSocle
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Cohomological Flatness (`appTop` Isomorphism) over Finite Local Algebras

Proves `abelianScheme_isIso_appTop_of_finiteLocal` via `RMAppTopTen`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

lemma abelianScheme_isIso_appTop_of_finiteLocal
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (A : AbelianScheme (Spec (.of B))) :
    ∀ V : (Spec (.of B)).affineOpens, IsIso (A.toOver.hom.app V) := by
  have h_appTop : ∀ (d : ℕ) {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B]
      [FiniteDimensional k B], Module.finrank k B ≤ d →
      ∀ (π_B : B →ₐ[k] k) (A : AbelianScheme (Spec (.of B))), IsIso A.toOver.hom.appTop := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro B _ _ _ _ hd π_B A
      have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
        IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
          fun x ↦ ⟨algebraMap k B x, by simp⟩)
      by_cases hd1 : Module.finrank k B ≤ 1
      · have hker_bot : LinearMap.ker π_B.toLinearMap = ⊥ := by
          have hdim := LinearMap.finrank_range_add_finrank_ker π_B.toLinearMap
          have hrange : LinearMap.range π_B.toLinearMap = ⊤ :=
            LinearMap.range_eq_top.mpr fun x ↦ ⟨algebraMap k B x, by simp⟩
          rw [hrange, finrank_top, Module.finrank_self] at hdim
          exact Submodule.finrank_eq_zero.mp (by omega)
        let eB : B ≃ₐ[k] k :=
          AlgEquiv.ofBijective π_B ⟨LinearMap.ker_eq_bot.mp hker_bot,
            fun x ↦ ⟨algebraMap k B x, by simp⟩⟩
        let q_k := specMap π_B.toRingHom
        have h_iso_qk : IsIso q_k :=
          ⟨specMap eB.symm.toRingHom,
            by dsimp [q_k, specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
               have h_id : CommRingCat.ofHom (π_B.toRingHom.comp eB.symm.toRingHom) = 𝟙 _ :=
                 CommRingCat.hom_ext (RingHom.ext fun c ↦ eB.apply_symm_apply c)
               exact (congrArg Spec.map h_id).trans (Spec.map_id _),
            by dsimp [q_k, specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
               have h_id : CommRingCat.ofHom (eB.symm.toRingHom.comp π_B.toRingHom) = 𝟙 _ :=
                 CommRingCat.hom_ext (RingHom.ext fun b ↦ eB.symm_apply_apply b)
               exact (congrArg Spec.map h_id).trans (Spec.map_id _)⟩
        let A_k := A.baseChange q_k
        have h_Ak : IsIso A_k.toOver.hom.appTop :=
          A_k.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
        have h_fst : IsIso (pullback.fst A.toOver.hom q_k) :=
          MorphismProperty.of_isPullback (IsPullback.of_hasPullback A.toOver.hom q_k).flip h_iso_qk
        have h_app_iso : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), IsIso f → IsIso f.appTop :=
          fun f _ ↦ ⟨(inv f).appTop,
            by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id]; rfl,
            by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id]; rfl⟩
        have h_fst_app : IsIso (pullback.fst A.toOver.hom q_k).appTop := h_app_iso _ h_fst
        have h_qk_app : IsIso q_k.appTop := h_app_iso _ h_iso_qk
        have h_eq : A.toOver.hom.appTop ≫ (pullback.fst A.toOver.hom q_k).appTop =
            q_k.appTop ≫ A_k.toOver.hom.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
          exact congrArg Scheme.Hom.appTop pullback.condition
        have : IsIso (A.toOver.hom.appTop ≫ (pullback.fst A.toOver.hom q_k).appTop) := by
          rw [h_eq]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h_qk_app h_Ak
        exact IsIso.of_isIso_comp_right A.toOver.hom.appTop (pullback.fst A.toOver.hom q_k).appTop
      · obtain ⟨a, ha_ne, ha_max, ha_soc⟩ := exists_socle_of_finiteLocal π_B hd1
        let I : Ideal B := Ideal.span {a}
        let B' := B ⧸ I
        let φ : B →ₐ[k] B' := Ideal.Quotient.mkₐ k I
        have hφ_surj : Function.Surjective φ := Ideal.Quotient.mk_surjective
        have hI_le_max : I ≤ IsLocalRing.maximalIdeal B :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_max)
        have hI_ne_top : I ≠ ⊤ :=
          ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI_le_max
        have : Nontrivial B' := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
        have : IsLocalRing B' := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          rcases IsLocalRing.isUnit_or_isUnit_one_sub_self b with hu | hu
          · exact Or.inl (hu.map φ.toRingHom)
          · exact Or.inr (hu.map (Ideal.Quotient.mk I))
        have : FiniteDimensional k B' := Module.Finite.of_surjective φ.toLinearMap hφ_surj
        have hker_lin : LinearMap.ker φ.toLinearMap = Submodule.span k {a} := by
          ext x; rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk I x = 0 ↔ x ∈ Submodule.span k {a}
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_span_singleton]
          constructor
          · rintro ⟨c, rfl⟩; refine ⟨π_B c, ?_⟩
            have hc_max : c - algebraMap k B (π_B c) ∈ IsLocalRing.maximalIdeal B := by
              rw [← hker_π, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                AlgHom.commutes]; simp
            have h0 := ha_soc _ hc_max; rw [sub_mul] at h0
            rw [mul_comm a c, sub_eq_zero.mp h0, Algebra.smul_def]
          · rintro ⟨c, rfl⟩; exact ⟨algebraMap k B c, by rw [Algebra.smul_def, mul_comm]⟩
        have hB'_dim : Module.finrank k B' < d := by
          have hdim := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
          have hrange : LinearMap.range φ.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
          rw [hrange, finrank_top, hker_lin, finrank_span_singleton ha_ne] at hdim
          omega
        let π_B' : B' →ₐ[k] k := Ideal.Quotient.liftₐ I π_B fun x hx ↦ by
          change π_B x = 0
          rw [← RingHom.mem_ker]; exact (hker_π ▸ hI_le_max hx : x ∈ RingHom.ker π_B.toRingHom)
        let q := specMap φ.toRingHom
        let A' := A.baseChange q
        have hA'_iso : IsIso A'.toOver.hom.appTop :=
          ih (Module.finrank k B') hB'_dim le_rfl π_B' A'
        let ι := pullback.fst A.toOver.hom q
        let q_k := specMap π_B.toRingHom
        let A_k := A.baseChange q_k
        let ι_k := pullback.fst A.toOver.hom q_k
        have hAk_iso : IsIso A_k.toOver.hom.appTop :=
          A_k.toOver.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
        rw [ConcreteCategory.isIso_iff_bijective]
        have h_sec : A.toOver.hom.appTop ≫ A.zeroSection.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, A.zeroSection_comp_toOver_hom]; rfl
        refine ⟨Function.HasLeftInverse.injective ⟨A.zeroSection.appTop, fun x ↦ ?_⟩, fun f ↦ ?_⟩
        · exact ConcreteCategory.congr_hom h_sec x
        · let c := A.zeroSection.appTop f
          let g := f - A.toOver.hom.appTop c
          have hg_zero : A.zeroSection.appTop g = 0 := by
            have h_id : A.zeroSection.appTop (A.toOver.hom.appTop c) = c := by
              rw [← ConcreteCategory.comp_apply, h_sec, ConcreteCategory.id_apply]
            dsimp [g]; rw [map_sub, h_id, sub_self]
          have hg_ι : ι.appTop g = 0 := by
            have h_sec' : A'.toOver.hom.appTop ≫ A'.zeroSection.appTop = 𝟙 _ := by
              rw [← Scheme.Hom.comp_appTop, A'.zeroSection_comp_toOver_hom, Scheme.Hom.id_appTop]
            have hinj' : Function.Injective A'.zeroSection.appTop := by
              intro x₁ x₂ hx
              obtain ⟨y₁, rfl⟩ := (ConcreteCategory.isIso_iff_bijective A'.toOver.hom.appTop).mp
                hA'_iso |>.2 x₁
              obtain ⟨y₂, rfl⟩ := (ConcreteCategory.isIso_iff_bijective A'.toOver.hom.appTop).mp
                hA'_iso |>.2 x₂
              have hy₁ : A'.zeroSection.appTop (A'.toOver.hom.appTop y₁) = y₁ := by
                rw [← ConcreteCategory.comp_apply, h_sec', ConcreteCategory.id_apply]
              have hy₂ : A'.zeroSection.appTop (A'.toOver.hom.appTop y₂) = y₂ := by
                rw [← ConcreteCategory.comp_apply, h_sec', ConcreteCategory.id_apply]
              rw [hy₁, hy₂] at hx; rw [hx]
            apply hinj'
            have h1 : ι.appTop ≫ A'.zeroSection.appTop = A.zeroSection.appTop ≫ q.appTop := by
              have h_eq : A'.zeroSection ≫ ι = q ≫ A.zeroSection := by
                have hz := A.zeroSection_baseChange q
                change A'.zeroSection ≫ pullback.fst A.toOver.hom q = _
                rw [hz]; exact pullback.lift_fst _ _ _
              have h_app := congrArg Scheme.Hom.appTop h_eq
              simp only [Scheme.Hom.comp_appTop] at h_app; exact h_app
            have h2 := ConcreteCategory.congr_hom h1 g
            change A'.zeroSection.appTop (ι.appTop g) = q.appTop (A.zeroSection.appTop g) at h2
            rw [h2, hg_zero, map_zero]
            exact (map_zero A'.zeroSection.appTop.hom).symm
          obtain ⟨h_U, c_k, hh_U, hh_k⟩ :=
            exists_appTop_glued_k_section π_B hker_π ha_ne ha_max ha_soc A hAk_iso g hg_ι
          let c₀ : k := (Scheme.ΓSpecIso (.of k)).hom c_k
          obtain ⟨_, ⟨W₀, hW₀_aff, rfl⟩, h0_W₀, -⟩ :=
            A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
              (Set.mem_univ (A.zeroSection (IsLocalRing.closedPoint B))) isOpen_univ
          let U₀ : A.toScheme.affineOpens := ⟨W₀, hW₀_aff⟩
          have hmax_nilp_B : ∃ N : ℕ, IsLocalRing.maximalIdeal B ^ N = ⊥ :=
            finiteLocal_maximalIdeal_pow_eq_bot π_B
          have h_sub_B : ∀ x y : Spec (.of B), x = y := fun x y ↦ by
            apply PrimeSpectrum.ext
            obtain ⟨N, hN⟩ := hmax_nilp_B
            have hle (z : PrimeSpectrum B) : z.asIdeal = IsLocalRing.maximalIdeal B := by
              have h1 : IsLocalRing.maximalIdeal B ≤ z.asIdeal :=
                z.isPrime.le_of_pow_le (hN ▸ bot_le)
              exact ((IsLocalRing.maximalIdeal.isMaximal B).eq_of_le z.isPrime.ne_top h1).symm
            exact (hle x).trans (hle y).symm
          have h0_le : (⊤ : (Spec (.of B)).Opens) ≤ A.zeroSection ⁻¹ᵁ U₀.1 := fun x _ ↦ by
            change A.zeroSection x ∈ U₀.1; rw [h_sub_B x (IsLocalRing.closedPoint B)]; exact h0_W₀
          have h0k_le : (⊤ : (Spec (.of k)).Opens) ≤ A_k.zeroSection ⁻¹ᵁ (ι_k ⁻¹ᵁ U₀.1) := fun x _ ↦ by
            change (A_k.zeroSection ≫ ι_k) x ∈ U₀.1
            have hzk := A.zeroSection_baseChange q_k
            change A_k.zeroSection = _ at hzk; rw [hzk]
            change (pullback.lift (q_k ≫ A.zeroSection) (𝟙 (Spec (.of k))) _ ≫
              pullback.fst A.toOver.hom q_k) x ∈ U₀.1
            rw [pullback.lift_fst]
            change A.zeroSection (q_k x) ∈ U₀.1; rw [h_sub_B (q_k x) (IsLocalRing.closedPoint B)]; exact h0_W₀
          let ρ₀ : Γ(A.toScheme, U₀.1) →+* B :=
            ((A.zeroSection.appLE U₀.1 ⊤ h0_le) ≫ (Scheme.ΓSpecIso (.of B)).hom).hom
          have hρ₀_alg : ∀ b : B, ρ₀ (((Scheme.ΓSpecIso (.of B)).inv ≫
              A.toOver.hom.appLE ⊤ U₀.1 le_top).hom b) = b := fun b ↦ by
            have h1 : A.toOver.hom.appLE ⊤ U₀.1 le_top ≫ A.zeroSection.appLE U₀.1 ⊤ h0_le =
                𝟙 Γ(Spec (.of B), ⊤) := by
              erw [Scheme.Hom.appLE_comp_appLE, A.zeroSection_comp_toOver_hom]; rfl
            have h2 := ConcreteCategory.congr_hom
              (show (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ A.toOver.hom.appLE ⊤ U₀.1 le_top ≫
                A.zeroSection.appLE U₀.1 ⊤ h0_le ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom =
                  𝟙 (CommRingCat.of B) by
                  rw [← Category.assoc _ (A.zeroSection.appLE _ _ _), h1, Category.id_comp, Iso.inv_hom_id]) b
            simpa [ρ₀] using h2
          have hρ₀_g : ρ₀ (A.toScheme.presheaf.map (homOfLE le_top).op g) = 0 := by
            have h1 : A.toScheme.presheaf.map (homOfLE le_top).op ≫
                A.zeroSection.appLE U₀.1 ⊤ h0_le = A.zeroSection.appTop := by
              rw [Scheme.Hom.map_appLE]; rfl
            have h2 := ConcreteCategory.congr_hom h1 g
            dsimp [ρ₀]; rw [ConcreteCategory.comp_apply] at h2; rw [h2, hg_zero, map_zero]
          have hc₀_eq : c₀ = π_B (ρ₀ (h_U U₀)) := by
            have h0k_pre : ι_k ⁻¹ᵁ U₀.1 ≤ A_k.toOver.hom ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
            have h_eq_sec : ι_k.app U₀.1 (h_U U₀) =
                A_k.toOver.hom.appLE ⊤ (ι_k ⁻¹ᵁ U₀.1) h0k_pre c_k := (hh_k U₀).symm
            have h_apply := congrArg (fun f ↦ (Scheme.ΓSpecIso (.of k)).hom
              (A_k.zeroSection.appLE (ι_k ⁻¹ᵁ U₀.1) ⊤ h0k_le f)) h_eq_sec
            have h_rhs : (Scheme.ΓSpecIso (.of k)).hom
                (A_k.zeroSection.appLE (ι_k ⁻¹ᵁ U₀.1) ⊤ h0k_le
                  (A_k.toOver.hom.appLE ⊤ (ι_k ⁻¹ᵁ U₀.1) h0k_pre c_k)) = c₀ := by
              have h1 : A_k.toOver.hom.appLE ⊤ (ι_k ⁻¹ᵁ U₀.1) h0k_pre ≫
                  A_k.zeroSection.appLE (ι_k ⁻¹ᵁ U₀.1) ⊤ h0k_le = 𝟙 Γ(Spec (.of k), ⊤) := by
                erw [Scheme.Hom.appLE_comp_appLE, A_k.zeroSection_comp_toOver_hom]; rfl
              have h2 := ConcreteCategory.congr_hom h1 c_k
              rw [ConcreteCategory.comp_apply] at h2; rw [h2]; rfl
            have h_lhs : (Scheme.ΓSpecIso (.of k)).hom
                (A_k.zeroSection.appLE (ι_k ⁻¹ᵁ U₀.1) ⊤ h0k_le (ι_k.app U₀.1 (h_U U₀))) =
                π_B (ρ₀ (h_U U₀)) := by
              have hq_pre : (⊤ : (Spec (.of k)).Opens) ≤ q_k ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]
              have h1 : ι_k.app U₀.1 ≫ A_k.zeroSection.appLE (ι_k ⁻¹ᵁ U₀.1) ⊤ h0k_le =
                  A.zeroSection.appLE U₀.1 ⊤ h0_le ≫ q_k.appTop := by
                erw [← Scheme.Hom.appLE_eq_app (f := ι_k) (U := U₀.1), Scheme.Hom.appLE_comp_appLE]
                have hzk := A.zeroSection_baseChange q_k
                have hzk' : A_k.zeroSection ≫ ι_k = q_k ≫ A.zeroSection := by
                  rw [show ι_k = pullback.fst A.toOver.hom q_k from rfl,
                    show A_k.zeroSection = (A.baseChange q_k).zeroSection from rfl, hzk]
                  erw [pullback.lift_fst]
                have h_app_eq : ∀ {f₁ f₂ : Spec (.of k) ⟶ A.toScheme} (hf : f₁ = f₂)
                    (h1' : ⊤ ≤ f₁ ⁻¹ᵁ U₀.1) (h2' : ⊤ ≤ f₂ ⁻¹ᵁ U₀.1),
                    f₁.appLE U₀.1 ⊤ h1' = f₂.appLE U₀.1 ⊤ h2' := by
                  rintro f₁ f₂ rfl _ _; rfl
                have hqz_le : ⊤ ≤ (q_k ≫ A.zeroSection) ⁻¹ᵁ U₀.1 := by
                  have htmp := h0k_le; erw [← Scheme.Hom.comp_preimage, hzk'] at htmp; exact htmp
                refine (h_app_eq hzk' _ hqz_le).trans ?_
                have h_app_top : q_k.appTop = q_k.appLE ⊤ ⊤ hq_pre := by
                  dsimp [Scheme.Hom.appTop, Scheme.Hom.appLE]; congr 2
                rw [h_app_top]; erw [Scheme.Hom.appLE_comp_appLE]
              have h2 := ConcreteCategory.congr_hom h1 (h_U U₀)
              erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2; erw [h2]
              have hnat := ConcreteCategory.congr_hom
                (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π_B.toRingHom))
                (A.zeroSection.appLE U₀.1 ⊤ h0_le (h_U U₀))
              exact hnat.trans (by simp [ρ₀])
            exact (h_lhs.symm.trans (h_apply.trans h_rhs)).symm
          have ha_mul0 : a * ρ₀ (h_U U₀) = 0 := by
            have h1 := congrArg ρ₀ (hh_U U₀)
            rw [map_mul, hρ₀_alg a, hρ₀_g] at h1; exact h1
          have hc₀_zero : c₀ = 0 := by
            by_contra hc₀_ne
            have hc_max : ρ₀ (h_U U₀) - algebraMap k B c₀ ∈ IsLocalRing.maximalIdeal B := by
              rw [← hker_π, RingHom.mem_ker, map_sub]
              change π_B (ρ₀ (h_U U₀)) - π_B (algebraMap k B c₀) = 0; simp [hc₀_eq]
            have h0 := ha_soc _ hc_max
            rw [sub_mul, mul_comm (ρ₀ (h_U U₀)) a, ha_mul0, zero_sub, neg_eq_zero] at h0
            have hu : IsUnit (algebraMap k B c₀) := (IsUnit.mk0 c₀ hc₀_ne).map (algebraMap k B)
            exact ha_ne (hu.mul_right_eq_zero.mp h0)
          have hck_zero : c_k = 0 := by
            apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1
            rw [map_zero]; exact hc₀_zero
          have hg0 : g = 0 := by
            refine A.toScheme.sheaf.eq_of_locally_eq' (fun U : A.toScheme.affineOpens ↦ U.1) ⊤
              (fun U ↦ homOfLE le_top) ?_ g 0 fun U ↦ ?_
            · intro x _
              obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, -⟩ :=
                A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
              exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW_aff⟩, hxW⟩
            · let R_U := Γ(A.toScheme, U.1)
              let _ : Algebra B R_U :=
                ((Scheme.ΓSpecIso (.of B)).inv ≫ A.toOver.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
              let _ : Algebra B k := π_B.toRingHom.toAlgebra
              have hkU0 : ι_k.app U.1 (h_U U) = 0 := by
                rw [← hh_k U, hck_zero, map_zero, map_zero]; rfl
              have hten0 : (h_U U) ⊗ₜ[B] (1 : k) = 0 := by
                have h1 := ConcreteCategory.congr_hom (appTopTenData A k π_B.toRingHom U).2 (h_U U)
                change (appTopTenData A k π_B.toRingHom U).1.hom (ι_k.app U.1 (h_U U)) =
                  (h_U U) ⊗ₜ[B] (1 : k) at h1
                rw [← h1, hkU0]; exact map_zero (appTopTenData A k π_B.toRingHom U).1.hom.hom
              have hgU0 : A.toScheme.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op g = 0 := by
                have h_eq_rid : ((TensorProduct.rid B R_U).toLinearMap.comp
                    (LinearMap.lTensor R_U (appTopMuA π_B hker_π a ha_soc))) (h_U U ⊗ₜ[B] (1 : k)) =
                    algebraMap B R_U a * h_U U := by
                  simp [appTopMuA, Algebra.smul_def]
                have hhU := hh_U U
                change algebraMap B R_U a * h_U U = _ at hhU
                rw [← hhU, ← h_eq_rid, hten0, map_zero]
              change A.toScheme.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op g =
                A.toScheme.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op 0
              rw [hgU0, map_zero]
          exact ⟨c, (eq_of_sub_eq_zero hg0).symm⟩
  exact fun V ↦
    have : IsProper A.toOver.hom := A.isProper
    have : CompactSpace A.toScheme := (quasiCompact_iff_compactSpace A.toOver.hom).mp inferInstance
    have : QuasiSeparatedSpace A.toScheme :=
      (quasiSeparated_iff_quasiSeparatedSpace A.toOver.hom).mp inferInstance
    have : IsIso A.toOver.hom.appTop := h_appTop (Module.finrank k B) le_rfl π_B A
    A.toOver.hom.isIso_app_of_isIso_appTop_of_isAffine V.1

end Lib.HilbertModularForms.Geometry.Engine
