module

public import Lib.Shimura.AbelianScheme.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMPicSqZeroAff
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Square-Zero Picard Translation Invariance

Proves `pic_pull_translation_eq_of_pull_sqZero` via `RMPicSqZeroCtx` and `RMPicSqZeroAff`.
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

lemma pic_pull_translation_eq_of_pull_sqZero
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (φ : B →ₐ[k] B') (hφ_surj : Function.Surjective φ)
    {a : B} (hker : RingHom.ker φ.toRingHom = Ideal.span {a})
    (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0)
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    (y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B)
    (hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0)
    (L : Pic A_B.left)
    (hL_red :
      let A_B' := (Over.pullback (specMap φ.toRingHom)).obj A_B
      let ιφ : A_B'.left ⟶ A_B.left := pullback.fst A_B.hom (specMap φ.toRingHom)
      L.pull ιφ = 0) :
    L.pull (translation y₀).left = L := by
  let SD := mkPicSqZeroData π_B φ hφ_surj hker ha_soc y₀ hy₀_k L hL_red
  let M_ref := picSqZeroMRef SD
  have hM_iso : M_ref.picClass = SD.M.picClass := picSqZeroMRef_picClass SD
  suffices h_trans_eq : ∀ (x y : A_B.left) (C : CommRingCat) (t : Spec C ⟶ A_B.left),
      LandsIn t (SD.V x ⊓ SD.V y) →
      M_ref.transition x y C (t ≫ (translation y₀).left) = M_ref.transition x y C t by
    rw [← SD.hL_eq, ← hM_iso, Pic.pull_picClass, LineBundle.picClass_eq_iff]
    refine ⟨fun p ↦ M_ref.transition p.1 p.2,
      ⟨fun p ↦ (M_ref.regular p.1 p.2).mono (by
          change (translation y₀).left ⁻¹ᵁ SD.V p.1 ⊓ SD.V p.2 ≤ SD.V p.1 ⊓ SD.V p.2
          rw [SD.h_pre_open (SD.V p.1)]),
       fun p q C t hp hq ↦ ?_⟩,
      fun p C t hp ↦ ?_⟩
    · change LandsIn t ((translation y₀).left ⁻¹ᵁ SD.V p.1 ⊓ SD.V p.2) at hp
      change LandsIn t ((translation y₀).left ⁻¹ᵁ SD.V q.1 ⊓ SD.V q.2) at hq
      rw [SD.h_pre_open (SD.V p.1)] at hp
      rw [SD.h_pre_open (SD.V q.1)] at hq
      obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
      obtain ⟨hq1, hq2⟩ := landsIn_inf.1 hq
      simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
        Pi.mul_apply]
      dsimp only [PointFn.pull]
      rw [h_trans_eq p.1 q.1 C t (landsIn_inf.2 ⟨hp1, hq1⟩)]
      have h_tr1 := M_ref.transition_trans p.1 q.1 q.2 C t hp1 hq1 hq2
      have h_tr2 := M_ref.transition_trans p.1 p.2 q.2 C t hp1 hp2 hq2
      have h_mul := LineBundle.transition_mul_transition M_ref hq2 hp2
      calc M_ref.transition p.1 p.2 C t
          = M_ref.transition p.1 p.2 C t *
              (M_ref.transition p.2 q.2 C t * M_ref.transition q.2 p.2 C t) := by
            rw [mul_comm (M_ref.transition p.2 q.2 C t), h_mul, mul_one]
        _ = (M_ref.transition p.1 p.2 C t * M_ref.transition p.2 q.2 C t) *
              M_ref.transition q.2 p.2 C t := by ring
        _ = M_ref.transition p.1 q.2 C t * M_ref.transition q.2 p.2 C t := by rw [h_tr2]
        _ = (M_ref.transition p.1 q.1 C t * M_ref.transition q.1 q.2 C t) *
              M_ref.transition q.2 p.2 C t := by rw [h_tr1]
        _ = (M_ref.transition p.1 q.1 C t * M_ref.transition q.2 p.2 C t) *
              M_ref.transition q.1 q.2 C t := by ring
    · change LandsIn t ((translation y₀).left ⁻¹ᵁ SD.V p.1 ⊓ SD.V p.2) at hp
      rw [SD.h_pre_open (SD.V p.1)] at hp
      obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
      exact M_ref.isUnit_transition hp1 hp2
  intro x y C t ht
  have h_reg_pull : (M_ref.transition x y).pull (translation y₀).left |>.IsRegularOn (SD.V x ⊓ SD.V y) := by
    intro A' B' ψ s hs
    have hs' : LandsIn (s ≫ (translation y₀).left) (SD.V x ⊓ SD.V y) := by
      change LandsIn s ((translation y₀).left ⁻¹ᵁ (SD.V x ⊓ SD.V y))
      rw [SD.h_pre_open (SD.V x ⊓ SD.V y)]
      exact hs
    simpa [PointFn.pull, Category.assoc] using M_ref.regular x y ψ (s ≫ (translation y₀).left) hs'
  have h_reg : (M_ref.transition x y).IsRegularOn (SD.V x ⊓ SD.V y) := M_ref.regular x y
  let Δ := M_ref.transition x y C (t ≫ (translation y₀).left) - M_ref.transition x y C t
  suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
  have h_loc (p : PrimeSpectrum C) : ∃ f : C, p ∈ PrimeSpectrum.basicOpen f ∧
      ∃ k : ℕ, f ^ k * Δ = 0 := by
    have htp : t p ∈ SD.V x ⊓ SD.V y := ht (Set.mem_univ p)
    obtain ⟨W, hW_aff, htpW, hW_le⟩ := exists_isAffineOpen_mem_and_subset htp
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hf_le⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := C)).exists_subset_of_mem_open
        (u := (t ⁻¹ᵁ W).carrier) htpW (t ⁻¹ᵁ W).isOpen
    have hf_sub : PrimeSpectrum.basicOpen f ≤ t ⁻¹ᵁ W := hf_le
    let f_loc := CommRingCat.ofHom (algebraMap C (Localization.Away f))
    have h_loc_lands : LandsIn (Spec.map f_loc ≫ t) W := fun q _ ↦ by
      have hq' : Spec.map f_loc q ∈ PrimeSpectrum.basicOpen f := by
        change f ∉ (Ideal.comap (algebraMap C (Localization.Away f)) q.asIdeal)
        intro hmem
        exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f))
      exact hf_sub hq'
    obtain ⟨φ_W, hφ_W⟩ := landsIn_opensRange.mp (hW_aff.opensRange_fromSpec ▸ h_loc_lands)
    have h_eq_loc : f_loc.hom Δ = 0 := by
      dsimp only [Δ]; rw [map_sub, sub_eq_zero]
      have hl : f_loc.hom (M_ref.transition x y C (t ≫ (translation y₀).left)) =
          M_ref.transition x y _ ((Spec.map f_loc ≫ t) ≫ (translation y₀).left) := by
        rw [Category.assoc]
        exact (h_reg_pull f_loc t ht).symm
      have hr : f_loc.hom (M_ref.transition x y C t) =
          M_ref.transition x y _ (Spec.map f_loc ≫ t) :=
        (h_reg f_loc t ht).symm
      rw [hl, hr, ← hφ_W, Category.assoc,
        M_ref.regular x y φ_W hW_aff.fromSpec ((landsIn_fromSpec hW_aff (𝟙 _)).mono hW_le)]
      change (PointFn.pull (translation y₀).left (M_ref.transition x y)) _
        (Spec.map φ_W ≫ hW_aff.fromSpec) = _
      rw [h_reg_pull φ_W hW_aff.fromSpec ((landsIn_fromSpec hW_aff (𝟙 _)).mono hW_le)]
      dsimp only [PointFn.pull]
      exact congrArg φ_W.hom (picSqZero_aff_eq SD x y W hW_aff hW_le)
    have h_eq0 : f_loc.hom Δ = f_loc.hom 0 := h_eq_loc.trans (map_zero _).symm
    obtain ⟨⟨_, n_f, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers f) (Localization.Away f)).mp h_eq0
    exact ⟨f, hpf, n_f, by simpa using hn⟩
  choose f_p hf_mem k_p hk_eq using h_loc
  have h_sup : (⨆ p : PrimeSpectrum C, PrimeSpectrum.basicOpen (f_p p ^ k_p p)) = ⊤ := by
    refine eq_top_iff.mpr fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, ?_⟩
    by_cases hk : k_p p = 0
    · simp [hk]
    · simpa [PrimeSpectrum.basicOpen_pow _ _ (Nat.pos_of_ne_zero hk)] using hf_mem p
  have h_span1 : (1 : C) ∈ Ideal.span (Set.range fun p ↦ f_p p ^ k_p p) := by
    rw [← Ideal.eq_top_iff_one, ← PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp]
    simpa [Ideal.span_range_eq_iSup] using h_sup
  rw [← one_mul Δ]
  refine Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ hk_eq p) (zero_mul Δ)
    (fun a b _ _ ha hb ↦ by rw [add_mul, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [smul_eq_mul, mul_assoc, ha, mul_zero]) h_span1

end Lib.HilbertModularForms.Geometry.Engine
