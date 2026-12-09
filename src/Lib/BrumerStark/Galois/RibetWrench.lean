module

public import Lib.BrumerStark.Galois.CMNoRealPlace
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.HilbertModularForms.Analytic.Adelic
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.BrumerStark.Galois.InertiaCyclotomic
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Clifford and Dirichlet CM Ribet Wrench

Proves `ribet_wrench_of_ordinary_eigenform` (Dasgupta–Kakde (2023), Lemmas 9.1–9.2) for any
irreducible `ℓ`-ordinary Galois representation `ρ` of parallel weight `k ≥ 3` over a totally real
field `F`:
1. Either `IsIrreducibleOnOpenSubgroups ρ` (DK Lemma 9.1, non-CM case), or
2. By Clifford theory (`Lib.BrumerStark.Ribet.FiniteIndexIrreducible`), projective infiniteness
   (`isProjectivelyInfinite_of_ordinary`), and `complexConj_not_mem_index_two_stab`, `ρ` is induced
   from an open index-2 subgroup `K_grp` containing no complex conjugation, so every `τ` agreeing
   with a complex conjugation on `L := New.fixedFieldOf K_grp` swaps the two `K_grp`-eigenlines
   and fails to stabilize the ordinary line `V_{v,f}`, giving `IsCMWrenchCompatible ℓ ρ Uval`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
open scoped NumberField Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-- **Fork G4 (Ribet wrench, DK Lemmas 9.1–9.2):** any irreducible `ℓ`-ordinary Galois
representation `ρ` of parallel weight `k ≥ 3` over a totally real field `F` either stays
irreducible on every open subgroup (`IsIrreducibleOnOpenSubgroups ρ`), or is CM-wrench compatible
(`IsCMWrenchCompatible ℓ ρ Uval`). -/
theorem ribet_wrench_of_ordinary_eigenform {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {k : ℕ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ}
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (hcont : IsAdicContinuousRep ρ)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1)
    (hdet : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))
    (hirr : ∀ w : Fin 2 → FractionRing O', w ≠ 0 →
      ∃ g : Gal(New.Ω/F), ∀ c : FractionRing O', repMatrixK ρ g *ᵥ w ≠ c • w)
    (Uval : HeightOneSpectrum (𝓞 F) → O')
    (hord : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∃ M : GL (Fin 2) (FractionRing O'),
          IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (Uval v) M) :
    IsIrreducibleOnOpenSubgroups ρ ∨ IsCMWrenchCompatible ℓ ρ Uval := by
  classical
  by_cases hopen : IsIrreducibleOnOpenSubgroups ρ
  · exact Or.inl hopen
  right
  let K' := FractionRing O'
  let ρK : Gal(New.Ω/F) →* GL (Fin 2) K' :=
    (Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ
  have hrep_inv : ∀ g : Gal(New.Ω/F), repMatrixK ρ g⁻¹ * repMatrixK ρ g = 1 := fun g ↦ by
    simp only [repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one]
    exact Matrix.map_one (algebraMap O' K') (map_zero _) (map_one _)
  have hirr_rep : Ribet.IsIrreducibleRep ρK := isIrreducibleRep_of_no_eigenvector hirr
  obtain ⟨hM_pos, hdet_pow⟩ := det_pow_eq_cyclotomic hcont hdet
  set M : ℕ := Nat.card (NarrowRayClassGroup 𝔫)
  -- Pick any place `v₀ ∣ ℓ` of `F` to establish `IsProjectivelyInfinite ρK`
  obtain ⟨ιp⟩ := nonempty_complex_ringEquiv_padicAlgCl ℓ
  let v₀ : New.FinPlace F := New.placeOfEmb (ιp.toRingHom.comp (Classical.arbitrary (InfinitePlace F)).embedding)
  have hv₀ℓ : (ℓ : 𝓞 F) ∈ v₀.asIdeal := New.natCast_mem_placeOfEmb _
  obtain ⟨Mat₀, hMat₀⟩ := hord v₀ hv₀ℓ (New.placeOver v₀) v₀.isPlaceOver_placeOver
  have hproj_inf : Ribet.IsProjectivelyInfinite ρK :=
    isProjectivelyInfinite_of_ordinary (by omega) hM_pos hdet_pow hv₀ℓ v₀.isPlaceOver_placeOver hMat₀
  -- Extract the open index-2 stabilizer `K_grp` via Clifford theory
  unfold IsIrreducibleOnOpenSubgroups at hopen; push Not at hopen
  obtain ⟨U, hU_open, w, hw0, hw_stab⟩ := hopen
  have : Finite (Gal(New.Ω/F) ⧸ U) := U.quotient_finite_of_isOpen hU_open
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let L_sub : Submodule K' (Fin 2 → K') := Submodule.span K' {w}
  have hL_dim : Module.finrank K' L_sub = 1 := finrank_span_singleton hw0
  have hU_le : U ≤ Ribet.subspaceStabilizer ρK L_sub := fun g hg x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c, hc⟩ := hw_stab g hg
    rw [Matrix.mulVec_smul]; change a • (repMatrixK ρ g *ᵥ w) ∈ L_sub
    rw [hc, smul_smul]; exact L_sub.smul_mem _ (Submodule.subset_span (Set.mem_singleton w))
  let N : Subgroup Gal(New.Ω/F) := U.normalCore
  have hN : N.Normal := Subgroup.normalCore_normal U
  have hN_fin : N.FiniteIndex := inferInstance
  have hLN : N ≤ Ribet.subspaceStabilizer ρK L_sub := (Subgroup.normalCore_le U).trans hU_le
  obtain ⟨g₀, L', α₁, α₂, hL', hinf_L, hsup_L, hα₁, hα₂, hα_eq⟩ :=
    Ribet.clifford_dichotomy_of_normal_line hirr_rep hN hL_dim hLN
  have hα_ne : α₁ ≠ α₂ := fun h ↦ hproj_inf N hN hN_fin fun n hn ↦ ⟨α₁ ⟨n, hn⟩, hα_eq h ⟨n, hn⟩⟩
  have hL'_dim : Module.finrank K' L' = 1 := by
    rw [hL']
    have hinj : Function.Injective (Matrix.toLin' (ρK g₀ : Matrix (Fin 2) (Fin 2) K')) := fun x y huv ↦ by
      have h1 := congrArg (repMatrixK ρ g₀⁻¹ *ᵥ ·) huv
      change repMatrixK ρ g₀⁻¹ *ᵥ (repMatrixK ρ g₀ *ᵥ x) =
        repMatrixK ρ g₀⁻¹ *ᵥ (repMatrixK ρ g₀ *ᵥ y) at h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hrep_inv g₀, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    exact (Submodule.equivMapOfInjective _ hinj L_sub).symm.finrank_eq.trans hL_dim
  let K_grp : Subgroup Gal(New.Ω/F) := Ribet.subspaceStabilizer ρK L_sub
  have hK_idx : K_grp.index = 2 :=
    (Ribet.isDihedralInduced_of_distinct_normal_chars hirr_rep hN hL_dim hL'_dim hinf_L hsup_L
      α₁ α₂ hα_ne hα₁ hα₂).1
  have hK_open : IsOpen (K_grp : Set Gal(New.Ω/F)) := Subgroup.isOpen_mono hU_le hU_open
  have : Fact (IsOpen (K_grp : Set Gal(New.Ω/F))) := ⟨hK_open⟩
  have hK_norm : K_grp.Normal := Subgroup.normal_of_index_eq_two hK_idx
  have hcc_not : ∀ c : Gal(New.Ω/F), New.IsComplexConj c → c ∉ K_grp :=
    complexConj_not_mem_index_two_stab hk hcont hunram hM_pos hdet_pow
      (fun v hv A hA ↦ let ⟨Mat, hMat⟩ := hord v hv A hA; ⟨Uval v, Mat, hMat⟩)
      hw0 K_grp rfl hK_norm hL' hinf_L
  -- Assemble `IsCMWrenchCompatible ℓ ρ Uval` with `L := New.fixedFieldOf K_grp`
  refine ⟨New.fixedFieldOf K_grp, inferInstance, fun τ c hc hτc v hvℓ A hA Mat hMat h10_τ ↦ ?_⟩
  have hτ_not : τ ∉ K_grp := fun hτK ↦ hcc_not c hc <| by
    rw [← New.fixingSubgroup_fixedFieldOf K_grp, mem_fixingSubgroup_iff]
    intro x hx
    have hτx : τ • x = x := (mem_fixingSubgroup_iff _).mp
      ((New.fixingSubgroup_fixedFieldOf K_grp).symm ▸ hτK) x hx
    exact (hτc x hx).symm.trans hτx
  -- Pick `g ∈ I_A` with `det(ρ (g²)) ≠ 1`; then `h := g² ∈ I_A ∩ K_grp`
  have hinf2 := infinite_range_cyclotomicChar_pow_inertia hvℓ hA (m := 2 * ((k - 1) * M))
    (Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) hM_pos))
  have hnot_all1 : ¬ ∀ g : New.inertiaGroup Gal(New.Ω/F) A,
      (New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ (2 * ((k - 1) * M)) = 1 := fun hall ↦
    hinf2 ((Set.finite_singleton (1 : ℤ_[ℓ])).subset fun _ ⟨g, hg⟩ ↦ by simp [← hg, hall g])
  push Not at hnot_all1
  obtain ⟨g, hg_ne⟩ := hnot_all1
  let h : Gal(New.Ω/F) := g.1 ^ 2
  have hh_ine : h ∈ New.inertiaGroup Gal(New.Ω/F) A := Subgroup.pow_mem _ g.2 2
  have hh_K : h ∈ K_grp := by
    have : Finite (Gal(New.Ω/F) ⧸ K_grp) := K_grp.quotient_finite_of_isOpen hK_open
    let _ : Fintype (Gal(New.Ω/F) ⧸ K_grp) := Fintype.ofFinite _
    have hcard : Fintype.card (Gal(New.Ω/F) ⧸ K_grp) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hK_idx]
    have hq : QuotientGroup.mk (s := K_grp) h = 1 := by
      change QuotientGroup.mk (s := K_grp) (g.1 ^ 2) = 1
      rw [QuotientGroup.mk_pow, ← hcard]; exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff h).mp hq
  have hdet_h_ne : (repMatrixK ρ h).det ≠ 1 := fun h1 ↦ hg_ne <| by
    apply Ribet.algebraMap_padicInt_injective_of_dvr (O := O')
    rw [map_one]
    have hO1 : (ρ h : Matrix (Fin 2) (Fin 2) O').det = 1 := IsFractionRing.injective O' K' <| by
      simpa [repMatrixK, Matrix.det_fin_two] using h1
    have hp := hdet_pow h
    rw [hO1, one_pow] at hp
    simpa [h, map_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2] using hp.symm
  -- `e₀M = Mat *ᵥ ![1, 0]` is an eigenvector of `ρK h` (eigenvalue `det(ρK h) ≠ 1`) and of `ρK τ`
  let e₀M : Fin 2 → K' := (Mat : Matrix (Fin 2) (Fin 2) K') *ᵥ ![1, 0]
  have he₀M_ne : e₀M ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (((Mat⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact one_ne_zero (congrFun h1 0)
  have hmul_e₀ : ∀ (x : Gal(New.Ω/F)), conjByGL Mat (repMatrixK ρ x) 1 0 = 0 →
      repMatrixK ρ x *ᵥ e₀M = conjByGL Mat (repMatrixK ρ x) 0 0 • e₀M := fun x hx10 ↦ by
    have h1 : conjByGL Mat (repMatrixK ρ x) *ᵥ ![1, 0] = conjByGL Mat (repMatrixK ρ x) 0 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx10]
    have h2 := congrArg ((Mat : Matrix (Fin 2) (Fin 2) K') *ᵥ ·) h1
    rw [Matrix.mulVec_smul] at h2
    have hMM : (Mat : Matrix (Fin 2) (Fin 2) K') * conjByGL Mat (repMatrixK ρ x) =
        repMatrixK ρ x * (Mat : Matrix (Fin 2) (Fin 2) K') := by
      simp only [conjByGL, ← Matrix.mul_assoc]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hMM, ← Matrix.mulVec_mulVec] at h2
    exact h2
  obtain ⟨h10_h, h11_h, -⟩ := hMat h hh_ine.mem_decompGroup
  have h00_h : conjByGL Mat (repMatrixK ρ h) 0 0 = (repMatrixK ρ h).det := by
    have hdt : (conjByGL Mat (repMatrixK ρ h)).det = (repMatrixK ρ h).det := by
      have h1 : (((Mat⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K')).det *
          (Mat : Matrix (Fin 2) (Fin 2) K').det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      simp only [conjByGL, Matrix.det_mul]; rw [mul_right_comm, h1, one_mul]
    rw [← hdt, Matrix.det_fin_two, h10_h, h11_h hh_ine, mul_one, mul_zero, sub_zero]
  have heig_h : repMatrixK ρ h *ᵥ e₀M = (repMatrixK ρ h).det • e₀M := by
    rw [← h00_h]; exact hmul_e₀ h h10_h
  have heig_τ : repMatrixK ρ τ *ᵥ e₀M = conjByGL Mat (repMatrixK ρ τ) 0 0 • e₀M := hmul_e₀ τ h10_τ
  -- Decompose `e₀M = v₁ + v₂ ∈ L_sub ⊕ L'`; distinct eigenvalues of `h` force `e₀M ∈ L_sub ∨ e₀M ∈ L'`
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp (hsup_L ▸ Submodule.mem_top : e₀M ∈ L_sub ⊔ L')
  have hh_L' : ∀ y ∈ L', repMatrixK ρ h *ᵥ y ∈ L' := fun y hy ↦ by
    rcases hL' ▸ hy with ⟨u, hu, rfl⟩
    refine hL' ▸ Submodule.mem_map.mpr ⟨repMatrixK ρ (g₀⁻¹ * h * g₀) *ᵥ u,
      hK_norm.conj_mem' h hh_K g₀ u hu, ?_⟩
    have hcomm : repMatrixK ρ g₀ * repMatrixK ρ (g₀⁻¹ * h * g₀) = repMatrixK ρ h * repMatrixK ρ g₀ := by
      simp only [repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul]; group
    change repMatrixK ρ g₀ *ᵥ (repMatrixK ρ (g₀⁻¹ * h * g₀) *ᵥ u) = repMatrixK ρ h *ᵥ (repMatrixK ρ g₀ *ᵥ u)
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁ : K', repMatrixK ρ h *ᵥ v₁ = μ₁ • v₁ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hh_K w (Submodule.subset_span (Set.mem_singleton w)))
    change c • w = repMatrixK ρ h *ᵥ w at hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    exact ⟨c, by rw [Matrix.mulVec_smul, ← hc, smul_comm]⟩
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂ : K', repMatrixK ρ h *ᵥ v₂ = μ₂ • v₂ := by
    let w' := repMatrixK ρ g₀ *ᵥ w
    have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 <| by
      have h1 := congrArg (repMatrixK ρ g₀⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, hrep_inv g₀, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hsp' : L' = Submodule.span K' {w'} := (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (hL' ▸ Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton w)))))
      (by rw [hL'_dim, finrank_span_singleton hw'0])).symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hsp' ▸ hh_L' w' (hsp' ▸ Submodule.subset_span (Set.mem_singleton w')))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hsp' ▸ hv₂)
    exact ⟨c, by rw [Matrix.mulVec_smul, ← hc, smul_comm]⟩
  have hdiff : ((repMatrixK ρ h).det - μ₁) • v₁ = (μ₂ - (repMatrixK ρ h).det) • v₂ := by
    have h1 : (repMatrixK ρ h).det • (v₁ + v₂) = μ₁ • v₁ + μ₂ • v₂ := by
      rw [hsum, ← heig_h, ← hsum, Matrix.mulVec_add, hμ₁, hμ₂]
    rw [smul_add] at h1
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    exact h1.trans (add_comm _ _)
  have hz1 : ((repMatrixK ρ h).det - μ₁) • v₁ = 0 :=
    (Submodule.mem_bot K').mp (hinf_L ▸ ⟨L_sub.smul_mem _ hv₁, hdiff ▸ L'.smul_mem _ hv₂⟩)
  have hz2 : (μ₂ - (repMatrixK ρ h).det) • v₂ = 0 := hdiff ▸ hz1
  have hor_v : v₁ = 0 ∨ v₂ = 0 := by
    by_contra hboth; push Not at hboth
    have hμ₁_eq : μ₁ = (repMatrixK ρ h).det :=
      (sub_eq_zero.mp ((smul_eq_zero.mp hz1).resolve_right hboth.1)).symm
    have hμ₂_eq : μ₂ = (repMatrixK ρ h).det :=
      sub_eq_zero.mp ((smul_eq_zero.mp hz2).resolve_right hboth.2)
    have htr1 := trace_eq_add_of_eigenvectors hinf_L hv₁ hv₂ hboth.1 hboth.2 hμ₁ hμ₂
    have htr2 : Matrix.trace (repMatrixK ρ h) = (repMatrixK ρ h).det + 1 := by
      have htrX : Matrix.trace (conjByGL Mat (repMatrixK ρ h)) = Matrix.trace (repMatrixK ρ h) := by
        simp [conjByGL, Matrix.trace_mul_cycle]
      rw [← htrX, Matrix.trace_fin_two, h00_h, h11_h hh_ine]
    rw [hμ₁_eq, hμ₂_eq] at htr1
    rw [htr2] at htr1
    exact hdet_h_ne (by linear_combination -htr1)
  rcases hor_v with rfl | rfl
  · rw [zero_add] at hsum
    have hsp' : L' = Submodule.span K' {e₀M} := (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hsum ▸ hv₂)))
      (by rw [hL'_dim, finrank_span_singleton he₀M_ne])).symm
    have hτL' : ∀ y ∈ L', repMatrixK ρ τ *ᵥ y ∈ L' := fun y hy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hsp' ▸ hy)
      rw [Matrix.mulVec_smul, heig_τ, smul_smul]
      exact hsp' ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀M))
    have hconjK : g₀⁻¹ * τ * g₀ ∈ K_grp := fun x hx ↦ by
      have hy : repMatrixK ρ g₀ *ᵥ x ∈ L' := hL' ▸ Submodule.mem_map_of_mem hx
      obtain ⟨u, hu, hu_eq⟩ := hL' ▸ hτL' _ hy
      have hu' : repMatrixK ρ (g₀⁻¹ * τ * g₀) *ᵥ x = u := by
        have h1 := congrArg (repMatrixK ρ g₀⁻¹ *ᵥ ·) hu_eq
        change repMatrixK ρ g₀⁻¹ *ᵥ (repMatrixK ρ g₀ *ᵥ u) =
          repMatrixK ρ g₀⁻¹ *ᵥ (repMatrixK ρ τ *ᵥ (repMatrixK ρ g₀ *ᵥ x)) at h1
        have hmul : repMatrixK ρ g₀⁻¹ * (repMatrixK ρ τ * repMatrixK ρ g₀) =
            repMatrixK ρ (g₀⁻¹ * τ * g₀) := by
          simp only [repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul, mul_assoc]
        rw [Matrix.mulVec_mulVec, hrep_inv g₀, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc, hmul] at h1
        exact h1.symm
      exact hu' ▸ hu
    exact hτ_not (by simpa [mul_assoc] using hK_norm.conj_mem (g₀⁻¹ * τ * g₀) hconjK g₀)
  · rw [add_zero] at hsum
    have hsp : L_sub = Submodule.span K' {e₀M} := (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hsum ▸ hv₁)))
      (by rw [hL_dim, finrank_span_singleton he₀M_ne])).symm
    exact hτ_not fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hx)
      rw [Matrix.mulVec_smul]; change a • (repMatrixK ρ τ *ᵥ e₀M) ∈ L_sub
      rw [heig_τ, smul_smul]
      exact hsp ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀M))

end Lib.BrumerStark.Galois
