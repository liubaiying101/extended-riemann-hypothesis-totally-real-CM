module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP11
import Lib.ClassField.Places.DecompositionCompletion
import Lib.HilbertGalois.Quaternion.QuatCuspidalType
import Lib.HilbertGalois.Quaternion.QuatPadicModel
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP07
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP08
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Approximating monoid of definite supercuspidal eigenforms at `v₀ ∣ ℓ` (`v₀ ≠ u`), with
universal `(c_idemp, f_GL2)` usable across all indefinite algebras ramified at `v₀`. -/
theorem exists_definite_cuspidalType_approx_univ
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hF : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk : 3 ≤ k)
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w))
    (u v₀ : New.FinPlace F) (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder) (h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
    (hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
      (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
      (K' K₀ : Subgroup D.QuatAdelic)
      (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η_r : Set.Ioi (0 : ℝ)) → Fin (s η_r) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → PadicAlgCl ℓ)))
      (w_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → QuatWeight F)
      (g_i : ∀ i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r), DefiniteQuatFn D (w_i i))
      (a_T_i a_S_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → New.FinPlace F → ℂ),
      IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div ∧
      (∀ (D₁ : QuatAlg F) (𝒪₁ : D₁.QuatOrder), D₁.IsMaximalOrder 𝒪₁ → ¬ D₁.IsSplitAtFinPlace v₀ →
        ∃ f_Div₁ : (D₁.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D₁ 𝒪₁ v₀ ω m c_idemp f_GL2 f_Div₁) ∧
      quatNeatDepth v₀ ≤ m ∧
      (∀ u_v : (New.LocInt v₀)ˣ,
        Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u_k ∈ K', D.evalAt v₀ u_k = 1 → u_k ∈ K₀) ∧
      (∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      IsQuatTestFn D K₀ (localProjTestFn D v₀ (φ v₀) K' c_idemp f_GL2) ∧
      New.IsApproximatingMonoid s c N ∧ (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i, (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        (∀ τ : InfinitePlace F, (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
        IsSupercuspidalForm D (w_i i) K' K₀ v₀ (φ v₀) c_idemp f_GL2 (g_i i) ∧ g_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ (g_i i) = a_T_i i w • g_i i) ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
          quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) (g_i i) =
            a_S_i i w • g_i i)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      (u ∉ S →
        (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
        (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N)) := by
  classical
  have _ := hF; have _ := hu
  obtain ⟨ω, m, K', K₀, f_D', hm_neat, hω_triv, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le,
      hneat, hK'_away, hK₀_char, hmax_v₀, hmax_K₀, hcent, hf_D', hf_D'0, hf_D'_away,
      hf_D'_cent, hf_D'_T, hf_D'_S⟩ :=
    exists_quat_cuspidal_level heven k hk_odd hk D hdef φ K hopen hcpt S hmax v₀ f_D hf hf0
      a_T a_S hT hS
  obtain ⟨c_idemp, f_GL2, hpair_all⟩ :=
    exists_localSupercuspidalPair_universal v₀ ω m hω_triv
  obtain ⟨f_Div, hpair⟩ := hpair_all D_v₀ 𝒪₀ h𝒪₀ hram_v₀
  let _ : Algebra F New.Ω := (IsAlgClosed.lift (M := New.Ω) : F →ₐ[ℚ] New.Ω).toRingHom.toAlgebra
  have hAv₀ := New.FinPlace.isPlaceOver_placeOver v₀
  obtain ⟨e_v₀, he_v₀⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hAv₀.valuation_natCast_lt_one_iff.mpr hv₀)
  let σℂ : F →+* ℂ := New.ιℓ.symm.toRingHom.comp (e_v₀.comp (algebraMap F New.Ω))
  let τ₀ : InfinitePlace F := InfinitePlace.mk σℂ
  have hτ₀_v₀ : New.inducedPrime (p := ℓ) τ₀.embedding = v₀ := by
    have hcomp : (New.ιℓ : ℂ →+* PadicAlgCl ℓ).comp τ₀.embedding = e_v₀.comp (algebraMap F New.Ω) := by
      rw [InfinitePlace.embedding_mk_eq_of_isReal
        (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ₀))]
      ext x; simp [σℂ]
    exact (show New.IsPlaceOver (New.placeOver v₀) (New.inducedPrime (p := ℓ) τ₀.embedding) by
      dsimp [New.inducedPrime]; rw [hcomp, ← he_v₀]; exact New.isPlaceOver_placeOfEmb (p := ℓ) (j := e_v₀)).unique hAv₀
  let T : Set (InfinitePlace F) := { τ : InfinitePlace F | New.inducedPrime (p := ℓ) τ.embedding ≠ u }
  have hT_v₀ : ∃ τ ∈ T, New.inducedPrime (p := ℓ) τ.embedding = v₀ :=
    ⟨τ₀, by simp [T, hτ₀_v₀, huv.symm], hτ₀_v₀⟩
  let IsGoodWeight (w : QuatWeight F) : Prop :=
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) ∧
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) ∧
    (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
      w.k τ = k ∧ w.detPow τ = 0)
  let IsSuperEigen (w : QuatWeight F) (g : DefiniteQuatFn D w)
      (a_Tw a_Sw : New.FinPlace F → ℂ) : Prop :=
    IsSupercuspidalForm D w K' K₀ v₀ (φ v₀) c_idemp f_GL2 g ∧ g ≠ 0 ∧
    (∀ wn : New.FinPlace F, wn ≠ v₀ → wn ∉ S → quatHeckeT D wn (φ wn) K₀ g = a_Tw wn • g) ∧
    (∀ wn : New.FinPlace F, wn ≠ v₀ → wn ∉ S →
      quatRightTranslate (D.diagAtPlace wn (φ wn) (New.uniformizer wn) (New.uniformizer wn)) g =
        a_Sw wn • g)
  let S_forms : Set (D.QuatAdelic × QuatWeightIdx F (QuatWeight.parallel k) → PadicAlgCl ℓ) :=
    { F₀ | ∃ (w : QuatWeight F) (g : DefiniteQuatFn D w) (a_Tw a_Sw : New.FinPlace F → ℂ)
        (M : Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w) (PadicAlgCl ℓ)),
        IsGoodWeight w ∧ IsSuperEigen w g a_Tw a_Sw ∧
        (∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ),
          M * quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator z) =
            quatPadicWeightMatrix ℓ (QuatWeight.parallel k) (Tᶜ.mulIndicator z) * M) ∧
        F₀ = quatPadicModel D ℓ (QuatWeight.parallel k) w M g }
  have hmem_closure :
      quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f_D' ∈
        New.uniformClosure S_forms := by
    refine quatPadicModel_mem_uniformClosure ℓ D hdef v₀ hv₀ (φ v₀) k hk_odd hk
      ω m c_idemp f_GL2 hpair.c_ne_zero hpair.eval_one_ne_zero hpair.supp_gl2 hpair.biinv_gl2
      hpair.conj_gl2 hpair.cent_gl2 hpair.idemp_gl2 K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt
      hK₀_le hneat hK'_away hK₀_char hmax_v₀ hcent T hT_v₀ f_D' hf_D'
      (fun d hdK' hd_fix g ↦ ?_) hf_D'_cent S_forms (fun w hw2 hwk hwT g₀ hg₀ M hM_inter ↦ ?_)
    · exact hf_D'_away d hdK'
        (evalAt_eq_one_of_quatPadicComponent_eq_one D ℓ τ₀ hτ₀_v₀
          (hd_fix τ₀ (by simp [T, hτ₀_v₀, huv.symm]))) g
    · have hg₀_span := exists_supercuspidal_span_eigenforms D hdef (by omega) w hw2 hwk φ v₀ S
        K' K₀ hK'_cpt hK₀_open hK₀_cpt hK₀_le hK'_away m hK₀_char hmax_v₀ hmax_K₀
        c_idemp f_GL2 hpair.biinv_gl2 hg₀
      clear hg₀
      have hM_ind : ∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ),
          M * quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator z) =
            quatPadicWeightMatrix ℓ (QuatWeight.parallel k) (Tᶜ.mulIndicator z) * M := fun z ↦ by
        have hz_inv := hM_inter (Tᶜ.mulIndicator z) fun τ hτ ↦
          Set.mulIndicator_of_notMem (by simpa using hτ) z
        have hmul := congrArg (· * quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator z)) hz_inv
        rw [Matrix.mul_assoc _ _ (quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator z)),
          ← quatPadicWeightMatrix_mul'] at hmul
        simpa [inv_mul_cancel, quatPadicWeightMatrix_one'] using hmul.symm
      induction hg₀_span using Submodule.span_induction with
      | zero => rw [quatPadicModel_zero']; exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => rw [quatPadicModel_add']; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [quatPadicModel_smul']; exact Submodule.smul_mem _ _ ih
      | mem g hg =>
        rcases hg with ⟨hg_sc, hg_ne, a_Tw, a_Sw, hgT, hgS⟩
        exact Submodule.subset_span
          ⟨w, g, a_Tw, a_Sw, M, ⟨hw2, hwk, fun τ hτ ↦ hwT τ (fun hmem ↦ hmem hτ)⟩,
            ⟨hg_sc, hg_ne, hgT, hgS⟩, hM_ind, rfl⟩
  have hf_model_ne :
      quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f_D' ≠ 0 :=
    quatPadicModel_one_ne_zero' D ℓ (QuatWeight.parallel k) hf_D'0
  obtain ⟨s, c, N, apx, y, mem_N⟩ :=
    New.exists_isApproximatingMonoid_of_mem_uniformClosure hf_model_ne hmem_closure
  choose w_i g_i a_T_i a_S_i M_i hw_i hg_i hM_i hy_eq using fun i ↦ (y i).property
  have hunit_mem : ∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N := fun z hz ↦ by
    refine mem_N _ ⟨z • LinearMap.id, fun g r hg x ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by simpa using hg x)
    · ext ⟨p, j⟩; simp
    · ext ⟨p, j⟩; simp
  have heig_away : ∀ wn : New.FinPlace F, wn ∉ S → (ℓ : 𝓞 F) ∉ wn.asIdeal →
      (New.ιℓ (a_T wn), fun i ↦ New.ιℓ (a_T_i i wn)) ∈ N ∧
      (New.ιℓ (a_S wn), fun i ↦ New.ιℓ (a_S_i i wn)) ∈ N := by
    intro wn hwnS hwnℓ
    have hwn_v₀ : wn ≠ v₀ := fun heq ↦ hwnℓ (heq ▸ hv₀)
    obtain ⟨b_T, b_S, opT, opS, -, -, hb_away, hcontract, hinter⟩ :=
      exists_quatPadicModel_hecke_contractions D ℓ (QuatWeight.parallel k) wn (φ wn)
    obtain ⟨hbT1, hbS1⟩ := hb_away hwnℓ
    have hinter' : ∀ (w' : QuatWeight F)
        (M' : Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w') (PadicAlgCl ℓ))
        (f' : DefiniteQuatFn D w'), f' ∈ DefiniteQuatForms D w' K₀ →
        opT (quatPadicModel D ℓ (QuatWeight.parallel k) w' M' f') =
          quatPadicModel D ℓ (QuatWeight.parallel k) w' M' (quatHeckeT D wn (φ wn) K₀ f') ∧
        opS (quatPadicModel D ℓ (QuatWeight.parallel k) w' M' f') =
          quatPadicModel D ℓ (QuatWeight.parallel k) w' M'
            (quatRightTranslate (D.diagAtPlace wn (φ wn) (New.uniformizer wn) (New.uniformizer wn)) f') := by
      intro w' M' f' hf'
      have hres := hinter w' K₀ hK₀_open hK₀_cpt (hmax_K₀ wn hwn_v₀ hwnS) M' (fun h ↦ by
        have hcomp : ∀ (w₀ : QuatWeight F),
            quatPadicWeightMatrix ℓ w₀ (fun τ ↦ quatPadicComponent D ℓ τ
              (D.singleQuatUnit wn (Units.map (φ wn).symm.toMonoidHom h))) = 1 := fun w₀ ↦ by
          have h1 : (fun τ ↦ quatPadicComponent D ℓ τ
              (D.singleQuatUnit wn (Units.map (φ wn).symm.toMonoidHom h))) = fun _ ↦ 1 :=
            funext fun τ ↦ quatPadicComponent_singleQuatUnit_ne' D ℓ τ
              (fun hτ : New.inducedPrime (p := ℓ) τ.embedding = wn ↦
                hwnℓ (by rw [← hτ]; exact New.natCast_mem_placeOfEmb (σ := quatPadicEmb ℓ τ))) _
          rw [h1, quatPadicWeightMatrix_one']
        dsimp only
        rw [hcomp w', hcomp (QuatWeight.parallel k), Matrix.mul_one, Matrix.one_mul]) f' hf'
      simpa [hbT1, hbS1] using hres
    have hf'_eig := hinter' (QuatWeight.parallel k) 1 f_D' hf_D'
    refine ⟨mem_N _ ⟨opT, fun g r hr ↦ (hcontract g r hr).1, ?_, fun i ↦ ?_⟩,
        mem_N _ ⟨opS, fun g r hr ↦ (hcontract g r hr).2, ?_, fun i ↦ ?_⟩⟩
    · rw [hf'_eig.1, hf_D'_T wn hwn_v₀ hwnS, quatPadicModel_smul']
    · rw [hy_eq i, (hinter' (w_i i) (M_i i) (g_i i) (hg_i i).1.1).1,
        (hg_i i).2.2.1 wn hwn_v₀ hwnS, quatPadicModel_smul']
    · rw [hf'_eig.2, hf_D'_S wn hwn_v₀ hwnS, quatPadicModel_smul']
    · rw [hy_eq i, (hinter' (w_i i) (M_i i) (g_i i) (hg_i i).1.1).2,
        (hg_i i).2.2.2 wn hwn_v₀ hwnS, quatPadicModel_smul']
  have heig_u : u ∉ S →
      (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
      (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N) := by
    intro huS
    obtain ⟨b_T, b_S, opT, opS, hbT0, hbS0, -, hcontract, hinter⟩ :=
      exists_quatPadicModel_hecke_contractions D ℓ (QuatWeight.parallel k) u (φ u)
    have hf'_eig := hinter (QuatWeight.parallel k) K₀ hK₀_open hK₀_cpt (hmax_K₀ u huv huS)
      1 (fun _ ↦ by simp) f_D' hf_D'
    have hy_eig (i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) :=
      hinter (w_i i) K₀ hK₀_open hK₀_cpt (hmax_K₀ u huv huS) (M_i i) (fun h ↦ by
        let z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ) := fun τ ↦
          quatPadicComponent D ℓ τ (D.singleQuatUnit u (Units.map (φ u).symm.toMonoidHom h))
        have hz_eq : z = Tᶜ.mulIndicator z := funext fun τ ↦ by
          by_cases hτ : τ ∈ Tᶜ
          · rw [Set.mulIndicator_of_mem hτ]
          · rw [Set.mulIndicator_of_notMem hτ]
            have hτT : New.inducedPrime (p := ℓ) τ.embedding ≠ u := by
              simpa [T] using hτ
            exact quatPadicComponent_singleQuatUnit_ne' D ℓ τ hτT _
        change M_i i * quatPadicWeightMatrix ℓ (w_i i) z =
          quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * M_i i
        rw [hz_eq]
        exact hM_i i z) (g_i i) (hg_i i).1.1
    refine ⟨⟨b_T, hbT0, mem_N _ ⟨opT, fun g r hr ↦ (hcontract g r hr).1, ?_, fun i ↦ ?_⟩⟩,
      ⟨b_S, hbS0, mem_N _ ⟨opS, fun g r hr ↦ (hcontract g r hr).2, ?_, fun i ↦ ?_⟩⟩⟩
    · rw [hf'_eig.1, hf_D'_T u huv huS, quatPadicModel_smul', smul_smul]
    · rw [hy_eq i, (hy_eig i).1, (hg_i i).2.2.1 u huv huS, quatPadicModel_smul', smul_smul]
    · rw [hf'_eig.2, hf_D'_S u huv huS, quatPadicModel_smul', smul_smul]
    · rw [hy_eq i, (hy_eig i).2, (hg_i i).2.2.2 u huv huS, quatPadicModel_smul', smul_smul]
  refine ⟨ω, m, c_idemp, f_GL2, f_Div, K', K₀, s, c, N, w_i, g_i, a_T_i, a_S_i,
    hpair, hpair_all, hm_neat, hω_triv, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le, hneat, hK'_away,
    hK₀_char, hmax_v₀, hmax_K₀, hcent,
    isQuatTestFn_localProjTestFn D v₀ (φ v₀) K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char
      c_idemp f_GL2 hpair.biinv_gl2,
    apx, hunit_mem, fun i ↦ ⟨(hw_i i).1, (hw_i i).2.1, (hw_i i).2.2,
      (hg_i i).1, (hg_i i).2.1, (hg_i i).2.2.1, (hg_i i).2.2.2⟩,
    heig_away, heig_u⟩

/-- Approximating monoid of definite supercuspidal eigenforms at `v₀ ∣ ℓ` (`v₀ ≠ u`), for ALL
primes `ℓ` (including `ℓ = 2`) and ALL open compact levels `K` (including `v₀ ∈ S`). -/
theorem exists_definite_cuspidalType_approx
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hF : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    (k : ℕ) (hk_odd : Odd k) (hk : 3 ≤ k)
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (S : Finset (New.FinPlace F))
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w))
    (u v₀ : New.FinPlace F) (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder) (h𝒪₀ : D_v₀.IsMaximalOrder 𝒪₀)
    (hram_v₀ : ¬ D_v₀.IsSplitAtFinPlace v₀)
    (f_D : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf0 : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_D = a_T w • f_D)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) :
    ∃ (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
      (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
      (K' K₀ : Subgroup D.QuatAdelic)
      (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η_r : Set.Ioi (0 : ℝ)) → Fin (s η_r) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → PadicAlgCl ℓ)))
      (w_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → QuatWeight F)
      (g_i : ∀ i : Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r), DefiniteQuatFn D (w_i i))
      (a_T_i a_S_i : (Σ η_r : Set.Ioi (0 : ℝ), Fin (s η_r)) → New.FinPlace F → ℂ),
      IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div ∧
      quatNeatDepth v₀ ≤ m ∧
      (∀ u_v : (New.LocInt v₀)ˣ,
        Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1) ∧
      IsOpen (K' : Set D.QuatAdelic) ∧ IsCompact (K' : Set D.QuatAdelic) ∧
      IsOpen (K₀ : Set D.QuatAdelic) ∧ IsCompact (K₀ : Set D.QuatAdelic) ∧
      K₀ ≤ K' ∧ (∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits) ∧
      (∀ u_k ∈ K', D.evalAt v₀ u_k = 1 → u_k ∈ K₀) ∧
      (∀ u_k ∈ K', u_k ∈ K₀ ↔ Units.map (φ v₀).toMonoidHom (D.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m) ∧
      IsMaximalCompactAt D K' v₀ (φ v₀) ∧
      (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D K₀ w (φ w)) ∧
      (∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
        ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
          (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ)) ∧
      IsQuatTestFn D K₀ (localProjTestFn D v₀ (φ v₀) K' c_idemp f_GL2) ∧
      New.IsApproximatingMonoid s c N ∧ (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i, (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        (∀ τ : InfinitePlace F, (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
        IsSupercuspidalForm D (w_i i) K' K₀ v₀ (φ v₀) c_idemp f_GL2 (g_i i) ∧ g_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → quatHeckeT D w (φ w) K₀ (g_i i) = a_T_i i w • g_i i) ∧
        (∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S →
          quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) (g_i i) =
            a_S_i i w • g_i i)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      (u ∉ S →
        (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
        (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N)) := by
  obtain ⟨ω, m, c_idemp, f_GL2, f_Div, K', K₀, s, c, N, w_i, g_i, a_T_i, a_S_i, hpair, -, rest⟩ :=
    exists_definite_cuspidalType_approx_univ ℓ hF heven k hk_odd hk D hdef φ K hopen hcpt S hmax
      u v₀ hu hv₀ huv D_v₀ 𝒪₀ h𝒪₀ hram_v₀ f_D hf hf0 a_T a_S hT hS
  exact ⟨ω, m, c_idemp, f_GL2, f_Div, K', K₀, s, c, N, w_i, g_i, a_T_i, a_S_i, hpair, rest⟩

end Lib.HilbertGalois.QWC
