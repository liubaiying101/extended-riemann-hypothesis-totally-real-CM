module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruence
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransfer
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteProjNeatTraceBase
import Lib.HilbertGalois.Quaternion.Ramification

/-!
# Definite-to-indefinite congruences modulo `v₀ ∣ ℓ`

Combines `exists_indefinite_quatAlg_ramAt_one_finPlace`, `exists_definite_cuspidalType_approx`, and
`exists_indef_transfer_of_definite_cuspidalType` to prove
`QuaternionJLProp.definite_to_indefinite_congruence`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

/-- Exact discharge of Field 3 (`definite_to_indefinite_congruence`) of frozen `QuaternionJLProp`. -/
theorem definite_to_indefinite_congruence_impl
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF : 2 ≤ Module.finrank ℚ F)
    (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (𝒪_inf : D_inf.QuatOrder) (K : Subgroup D_inf.QuatAdelic)
    (hopen : IsOpen (K : Set D_inf.QuatAdelic))
    (hK_ord : K ≤ D_inf.adelicOrderUnits 𝒪_inf)
    (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D_inf K w (φ_inf w))
    (u v₀ : New.FinPlace F)
    (hu : (ℓ : 𝓞 F) ∈ u.asIdeal)
    (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    (τ₀ : InfinitePlace F)
    (hτ₀ : New.inducedPrime (p := ℓ) τ₀.embedding = u)
    (f_D : DefiniteQuatFn D_inf (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D_inf (QuatWeight.parallel k) K)
    (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S →
      quatHeckeT D_inf w (φ_inf w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate
        (D_inf.diagAtPlace w (φ_inf w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
      (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
        D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
      (s : Set.Ioi (0 : ℝ) → ℕ)
      (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ ×
        ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ)))
      (w_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → QuatWeight F)
      (𝒪_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → D_v₀.QuatOrder)
      (K_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → Subgroup D_v₀.QuatAdelic)
      (f_i : ∀ i : Σ η : Set.Ioi (0 : ℝ), Fin (s η), IndefQuatFn D_v₀ τ₀ (w_i i))
      (a_T_i a_S_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → ℂ),
      D_v₀.IsIndefiniteCurveQuat τ₀ ∧
      D_v₀.ramFinPlaces = {v₀} ∧
      New.IsApproximatingMonoid s c N ∧
      (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i : Σ η : Set.Ioi (0 : ℝ), Fin (s η),
        (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        (∀ τ : InfinitePlace F,
          (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
        IsOpen (K_i i : Set D_v₀.QuatAdelic) ∧
        K_i i ≤ D_v₀.adelicOrderUnits (𝒪_i i) ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S →
          IsMaximalCompactAt D_v₀ (K_i i) w (φ_indef w hw)) ∧
        f_i i ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ (w_i i) (K_i i) ∧
        f_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S →
          indefQuatHeckeT D_v₀ w (φ_indef w hw) (K_i i) (f_i i) = a_T_i i w • f_i i) ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S → ∀ z : UpperHalfPlane,
          quatRightTranslate
            (D_v₀.diagAtPlace w (φ_indef w hw) (New.uniformizer w) (New.uniformizer w))
            (f_i i z) = a_S_i i w • f_i i z)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      (u ∉ S →
        (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧
          (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
        (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧
          (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N)) := by
  let := isTopologicalRing_adelicRing D_inf
  have hcpt : IsCompact (K : Set D_inf.QuatAdelic) :=
    (D_inf.isCompact_adelicOrderUnits 𝒪_inf).of_isClosed_subset
      (K.isClosed_of_isOpen hopen) hK_ord
  obtain ⟨D_v₀, hD_indef, hD_ram⟩ := exists_indefinite_quatAlg_ramAt_one_finPlace heven τ₀ v₀
  have hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀ := hD_indef.1
  obtain ⟨𝒪₀, φ_indef, h𝒪₀_max, halign⟩ := exists_aligned_maximalOrder_ramAt_one D_v₀ v₀ hD_ram
  have hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀ := by
    have : v₀ ∈ D_v₀.ramFinPlaces := by rw [hD_ram]; exact Set.mem_singleton v₀
    exact this
  obtain ⟨ω, m, c_idemp, f_GL2, f_Div, K', K₀, s, c, N, w_i, g_i, a_T_i, a_S_i,
    hpair, hm, hω_triv, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le, hneat, hK'_away,
    hK₀_char, hmax_v₀, hmax_K₀, hcent, hproj, h_apx, h_diag, h_i, h_mem_away, h_mem_u⟩ :=
    exists_definite_cuspidalType_approx ℓ hF heven k hk_odd hk3 D_inf hdef φ_inf K
      hopen hcpt S hmax u v₀ hu hv₀ huv D_v₀ 𝒪₀ h𝒪₀_max hram_v₀ f_D hf hf0 a_T a_S hT hS
  have hex_indef : ∀ i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r),
      ∃ (K_indef : Subgroup D_v₀.QuatAdelic)
        (f_indef : IndefQuatFn D_v₀ τ₀ (w_i i)),
        IsOpen (K_indef : Set D_v₀.QuatAdelic) ∧
        K_indef ≤ D_v₀.adelicOrderUnits 𝒪₀ ∧
        (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S →
          IsMaximalCompactAt D_v₀ K_indef w_p (φ_indef w_p hw_p)) ∧
        f_indef ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ (w_i i) K_indef ∧
        f_indef ≠ 0 ∧
        (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S →
          indefQuatHeckeT D_v₀ w_p (φ_indef w_p hw_p) K_indef f_indef = a_T_i i w_p • f_indef) ∧
        (∀ w_p : New.FinPlace F, (hw_p : w_p ≠ v₀) → w_p ∉ S → ∀ z : UpperHalfPlane,
          quatRightTranslate
            (D_v₀.diagAtPlace w_p (φ_indef w_p hw_p) (New.uniformizer w_p) (New.uniformizer w_p))
            (f_indef z) = a_S_i i w_p • f_indef z) := fun i ↦ by
    obtain ⟨hk_i, hdet_i, hu_i, hg_type, hg0_i, hT_i, hS_i⟩ := h_i i
    have hw₀_i : 3 ≤ (w_i i).k τ₀ := by rw [(hu_i τ₀ hτ₀).1]; exact hk3
    exact exists_indef_transfer_of_definite_cuspidalType hF k hk_odd hk3 D_inf hdef φ_inf τ₀ v₀
      D_v₀ hsplit₀ hD_indef hD_ram 𝒪₀ h𝒪₀_max φ_indef halign S ω m c_idemp f_GL2 f_Div hpair
      hm hω_triv K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char
      hmax_v₀ hmax_K₀ hcent hproj (w_i i) hk_i hw₀_i hdet_i (g_i i) hg_type hg0_i
      (a_T_i i) (a_S_i i) hT_i hS_i
  choose K_i f_i h_indef_i using hex_indef
  exact ⟨D_v₀, hsplit₀, φ_indef, s, c, N, w_i, fun _ ↦ 𝒪₀, K_i, f_i, a_T_i, a_S_i,
    hD_indef, hD_ram, h_apx, h_diag,
    fun i ↦ ⟨(h_i i).1, (h_i i).2.1, (h_i i).2.2.1, h_indef_i i⟩,
    h_mem_away, h_mem_u⟩

end Lib.HilbertGalois
