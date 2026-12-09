module

public import Lib.GaloisRep.Main.Defs
public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruence
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransfer
import Lib.ClassField.Global.Chebotarev
import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Lib.HilbertGalois.BaseChange.SiblingPlaceCofinite
import Lib.HilbertGalois.Carayol.ExistsCarayolHodgeTate
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteProjNeatTraceBase
import Lib.HilbertGalois.Quaternion.Ramification
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Lib.BrumerStark.AxiomDefs

/-!
# Single-embedding to full `HasJumpsAt` assembly for `CrystallineLimitAtPlace`

Bridges `CarayolSplitPrimeShimuraProp`'s single-embedding `HasJumpsAtEmb` to full
`New.GaloisRep.HasJumpsAt` for each approximating representation `r_i i` by transferring the
same definite supercuspidal eigenform `g_i i` across every real place `τ` inducing `v ∣ ℓ`
via `exists_definite_cuspidalType_approx_univ` and `exists_indef_transfer_of_definite_cuspidalType`,
and matching traces via `New.IsTraceNondeg.exists_conj_of_trace_eq`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
  Lib.HilbertGalois Lib.BrumerStark
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section CrystallineAux

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
private lemma continuous_trace_galRep {ℓ : ℕ} [New.ThePrime ℓ] (r : New.GalRep ℓ F (Fin 2))
    (hr : Continuous r) :
    Continuous fun g : Gal(New.Ω/F) ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace := by
  have hv : Continuous (Units.val : GL (Fin 2) (PadicAlgCl ℓ) → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) :=
    Units.continuous_val
  have hc := hv.comp hr
  rw [show (fun g ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) = fun g ↦
      (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) 0 0 +
        (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) 1 1 from
      funext fun g ↦ Matrix.trace_fin_two _]
  exact ((continuous_apply 0).comp ((continuous_apply 0).comp hc)).add
    ((continuous_apply 1).comp ((continuous_apply 1).comp hc))

/-- If two continuous trace-nondegenerate 2-dimensional Galois representations have equal Frobenius
traces almost everywhere, then `HasJumpsAtEmb` at `σ₀` for `{0, k - 1}` transfers between them. -/
lemma hasJumpsAtEmb_of_trace_eq {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {r₁ r₂ : New.GalRep ℓ F (Fin 2)} (hr₁ : Continuous r₁) (hr₂ : Continuous r₂)
    (hnd₁ : New.IsTraceNondeg r₁) (hnd₂ : New.IsTraceNondeg r₂)
    (h_tr : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      (r₁ p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
        (r₂ p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace)
    {A : New.ClosurePlace} (hr₁_good : New.GaloisRep.IsGoodAt r₁ A)
    {σ₀ : F →+* ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hr₂_jumps : Carayol.HasJumpsAtEmb r₂ A σ₀ ({0, (k : ℤ) - 1} : Multiset ℤ)) :
    Carayol.HasJumpsAtEmb r₁ A σ₀ ({0, (k : ℤ) - 1} : Multiset ℤ) := by
  have hall : ∀ g : Gal(New.Ω/F),
      (r₁ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
        (r₂ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace := fun g ↦ by
    have hcl := isClosed_eq (continuous_trace_galRep r₁ hr₁) (continuous_trace_galRep r₂ hr₂)
    exact hcl.closure_subset (by rw [(New.dense_of_mostFrobenii h_tr).closure_eq]; trivial)
  obtain ⟨P, hP⟩ := hnd₁.exists_conj_of_trace_eq _
    (AlgHom.id (PadicAlgCl ℓ) (Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))
    hnd₂.hasSemiprimeSpan (fun g ↦ by simpa using hall g)
  have hinvL : P⁻¹.val * P.val = 1 := by simp
  have hinvR : P.val * P⁻¹.val = 1 := by simp
  have hP' : ∀ g ∈ (Set.univ : Set Gal(New.Ω/F)),
      (r₂ g).val * P⁻¹.val = P⁻¹.val * (r₁ g).val := fun g _ ↦ by
    have h1 : (r₁ g).val * P.val = P.val * (r₂ g).val := by simpa using hP g
    calc (r₂ g).val * P⁻¹.val
        = P⁻¹.val * (P.val * (r₂ g).val) * P⁻¹.val := by
            rw [← Matrix.mul_assoc, hinvL, Matrix.one_mul]
      _ = P⁻¹.val * ((r₁ g).val * P.val) * P⁻¹.val := by rw [← h1]
      _ = P⁻¹.val * (r₁ g).val := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hinvR, Matrix.mul_one]
  have hocc := New.GaloisRep.jumpsRelAt_of_retract (c := RingEquiv.refl New.Ω)
    (φ := MonoidHom.id Gal(New.Ω/F)) (RingHom.id F)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) Filter.univ_mem hP' hinvR hinvL
    (by rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by
          ext; rfl]
        simpa only [RingHom.comp_id] using Carayol.hasJumpsAtEmb_to_occursIn hr₂_jumps)
  exact Carayol.carayol_hasJumpsAtEmb_of_occursIn_fin2 hr₁_good hk σ₀ hocc

/-- Assembling full `New.GaloisRep.HasJumpsAt r A (fun _ ↦ J)` from single-embedding
`HasJumpsAtEmb r A τ.embedding J` across all `τ : InfinitePlace F` inducing `v`. -/
lemma hasJumpsAt_of_forall_hasJumpsAtEmb [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {r : New.GalRep ℓ F (Fin 2)} {v : New.FinPlace F} {A : New.ClosurePlace}
    (hA : New.IsPlaceOver A v) {J : Multiset ℤ}
    (h_all : ∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = v →
      Carayol.HasJumpsAtEmb r A τ.embedding J) :
    New.GaloisRep.HasJumpsAt r A (fun _ ↦ J) := by
  intro L γ g hγ u
  let σ : F →+* ℂ := RingHom.comp New.ιℓ.symm
    (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap F New.Ω)) : F →+* PadicAlgCl ℓ)
  let τ : InfinitePlace F := InfinitePlace.mk σ
  have hτ_emb : τ.embedding = σ :=
    InfinitePlace.embedding_mk_eq_of_isReal
      (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ))
  have hv_emb : v = New.placeOfEmb (L.e.comp (algebraMap F New.Ω)) :=
    hA.unique (by simpa [L.inducesPlace.1.1] using New.isPlaceOver_placeOfEmb L.e)
  have hτ_v : New.inducedPrime (p := ℓ) τ.embedding = v := by
    ext x; rw [hτ_emb]; simp [σ, hv_emb]
  exact h_all τ hτ_v hγ hτ_emb.symm u

/-- Transfers a single definite approximating family from `exists_definite_cuspidalType_approx_univ`
to indefinite `D_{τ₀}` with full `HasJumpsAt` (by matching traces across all `τ` inducing `v`). -/
theorem exists_indef_approx_with_full_jumps [NumberField.IsTotallyReal F]
    (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {D : QuatAlg F} (hdef : D.IsDefiniteQuat)
    {φ : ∀ w : New.FinPlace F, D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic}
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {S : Finset (New.FinPlace F)}
    (hmax : ∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D K w (φ w))
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {f_sph : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf_mem : f_sph ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf_ne : f_sph ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (hT : ∀ w : New.FinPlace F, w ∉ S → quatHeckeT D w (φ w) K f_sph = a_T w • f_sph)
    (hS : ∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D.diagAtPlace w (φ w) (New.uniformizer w) (New.uniformizer w)) f_sph =
        a_S w • f_sph)
    (hv_not_S : v ∉ S) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ)
      (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ)))
      (r_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.GalRep ℓ F (Fin 2))
      (a_T_i a_S_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → ℂ),
      New.IsApproximatingMonoid s c N ∧
      (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i, Continuous (r_i i) ∧ New.GaloisRep.IsGoodAt (r_i i) A ∧
        New.GaloisRep.HasJumpsAt (r_i i) A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          New.GaloisRep.PolyKillsAt (r_i i) A σ
            (X ^ 2 - C (New.ιℓ (a_T_i i v)) * X + C ((v.q : PadicAlgCl ℓ) * New.ιℓ (a_S_i i v)))) ∧
        ∀ w ∉ S, (ℓ : 𝓞 F) ∉ w.asIdeal → Carayol.HasSiblingPlace w →
          ∀ B : New.ClosurePlace, New.IsPlaceOver B w → ∀ σ : Gal(New.Ω/F), New.IsFrob B w.q σ⁻¹ →
            (r_i i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_i i w)) ∧
      (∀ w ∉ S, (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
      ((∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧
          (b_T * New.ιℓ (a_T v), fun i ↦ b_T * New.ιℓ (a_T_i i v)) ∈ N) ∧
       (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧
          (b_S * New.ιℓ (a_S v), fun i ↦ b_S * New.ιℓ (a_S_i i v)) ∈ N)) := by
  classical
  let := isTopologicalRing_adelicRing D
  have hcpt : IsCompact (K : Set D.QuatAdelic) :=
    (D.isCompact_adelicOrderUnits 𝒪).of_isClosed_subset (K.isClosed_of_isOpen hK_open) hK_le
  have hAv := New.FinPlace.isPlaceOver_placeOver v
  obtain ⟨e, he⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hAv.valuation_natCast_lt_one_iff.mpr hv)
  let τ₀ : InfinitePlace F := InfinitePlace.mk (New.ιℓ.symm.toRingHom.comp (e.comp (algebraMap F New.Ω)))
  have hτ₀_v : New.inducedPrime (p := ℓ) τ₀.embedding = v := by
    have hcomp : New.ιℓ.toRingHom.comp τ₀.embedding = e.comp (algebraMap F New.Ω) := by
      rw [InfinitePlace.embedding_mk_eq_of_isReal
        (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ₀))]
      ext x; simp
    exact (show New.IsPlaceOver (New.placeOver v) (New.inducedPrime (p := ℓ) τ₀.embedding) by
      rw [New.inducedPrime, hcomp, ← he]; exact New.isPlaceOver_placeOfEmb (p := ℓ) (j := e)).unique hAv
  obtain ⟨D₀, hD₀_indef, hD₀_ram⟩ := exists_indefinite_quatAlg_ramAt_one_finPlace heven τ₀ v₀
  obtain ⟨𝒪₀, _, h𝒪₀_max, _⟩ := exists_aligned_maximalOrder_ramAt_one D₀ v₀ hD₀_ram
  have hram₀ : ¬ D₀.IsSplitAtFinPlace v₀ := fun hs ↦ by
    have hmem : v₀ ∈ D₀.ramFinPlaces := by rw [hD₀_ram]; exact Set.mem_singleton v₀
    exact hmem hs
  obtain ⟨ω, m, c_idemp, f_GL2, _, K', K₀, s, c, N, w_i, g_i, a_T_i, a_S_i,
    _, hpair_all, hm, hω_triv, hK'_open, hK'_cpt, hK₀_open, hK₀_cpt, hK₀_le, hneat, hK'_away,
    hK₀_char, hmax_v₀, hmax_K₀, hcent, hproj, h_apx, h_diag, h_i, h_mem_away, h_mem_v⟩ :=
    exists_definite_cuspidalType_approx_univ ℓ hdeg heven k hk_odd hk3 D hdef φ K hK_open hcpt S
      hmax v v₀ hv hv₀ hvv₀ D₀ 𝒪₀ h𝒪₀_max hram₀ f_sph hf_mem hf_ne a_T a_S hT hS
  have hex_at_tau : ∀ (τ : InfinitePlace F) (hτ : New.inducedPrime (p := ℓ) τ.embedding = v)
      (i : Σ η : Set.Ioi (0 : ℝ), Fin (s η)),
      ∃ r : New.GalRep ℓ F (Fin 2),
        Continuous r ∧ New.IsTraceNondeg r ∧
        New.GaloisRep.IsGoodAt r A ∧
        Carayol.HasJumpsAtEmb r A τ.embedding ({0, (k : ℤ) - 1} : Multiset ℤ) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          New.GaloisRep.PolyKillsAt r A σ
            (X ^ 2 - C (New.ιℓ (a_T_i i v)) * X + C ((v.q : PadicAlgCl ℓ) * New.ιℓ (a_S_i i v)))) ∧
        (∀ w ∉ S, (ℓ : 𝓞 F) ∉ w.asIdeal → Carayol.HasSiblingPlace w →
          ∀ B : New.ClosurePlace, New.IsPlaceOver B w → ∀ σ : Gal(New.Ω/F), New.IsFrob B w.q σ⁻¹ →
            (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_i i w)) := by
    intro τ hτ i
    obtain ⟨D_τ, hDτ_indef, hDτ_ram⟩ := exists_indefinite_quatAlg_ramAt_one_finPlace heven τ v₀
    have hsplit_τ : D_τ.IsSplitAtInfPlace τ := hDτ_indef.1
    obtain ⟨𝒪_τ, φ_τ, h𝒪τ_max, halign_τ⟩ := exists_aligned_maximalOrder_ramAt_one D_τ v₀ hDτ_ram
    have hram_τ : ¬ D_τ.IsSplitAtFinPlace v₀ := fun hs ↦ by
      have hmem : v₀ ∈ D_τ.ramFinPlaces := by rw [hDτ_ram]; exact Set.mem_singleton v₀
      exact hmem hs
    obtain ⟨f_Div_τ, hpair_τ⟩ := hpair_all D_τ 𝒪_τ h𝒪τ_max hram_τ
    obtain ⟨hk_i, hdet_i, hpar_i, hg_sc, hg_ne, hT_i, hS_i⟩ := h_i i
    have hw_τ : 3 ≤ (w_i i).k τ := (hpar_i τ hτ).1.symm ▸ hk3
    obtain ⟨K_τ, f_τ, hKτ_open, hKτ_le, hmax_τ, hf_τ, hf_τ0, hT_τ, hS_τ⟩ :=
      exists_indef_transfer_of_definite_cuspidalType hdeg k hk_odd hk3 D hdef φ τ v₀ D_τ hsplit_τ
        hDτ_indef hDτ_ram 𝒪_τ h𝒪τ_max φ_τ halign_τ S ω m c_idemp f_GL2 f_Div_τ hpair_τ hm
        hω_triv K' K₀ hK'_open hK'_cpt hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char
        hmax_v₀ hmax_K₀ hcent hproj (w_i i) hk_i hw_τ hdet_i (g_i i) hg_sc hg_ne
        (a_T_i i) (a_S_i i) hT_i hS_i
    have hsplit_ne : ∀ w : New.FinPlace F, D_τ.IsSplitAtFinPlace w → w ≠ v₀ := fun w hw hweq ↦
      (show w ∈ D_τ.ramFinPlaces from hweq ▸ hDτ_ram ▸ Set.mem_singleton v₀) hw
    have hv_split : D_τ.IsSplitAtFinPlace v := by
      by_contra hns; have hmem : v ∈ D_τ.ramFinPlaces := hns; rw [hDτ_ram, Set.mem_singleton_iff] at hmem; exact hvv₀ hmem
    obtain ⟨r, hr_cont, hr_nd, hr_away, hr_above⟩ := hCar ℓ F hdeg D_τ τ hsplit_τ hDτ_indef
      (Or.inr ⟨v₀, hv₀, hDτ_ram⟩) (fun w hw ↦ φ_τ w (hsplit_ne w hw)) k (by omega) (w_i i) hk_i
      hw_τ hdet_i 𝒪_τ K_τ hKτ_open hKτ_le S (fun w hw hwS ↦ hmax_τ w (hsplit_ne w hw) hwS)
      f_τ hf_τ hf_τ0 (a_T_i i) (a_S_i i) (fun w hw hwS ↦ hT_τ w (hsplit_ne w hw) hwS)
      (fun w hw hwS z ↦ hS_τ w (hsplit_ne w hw) hwS z) (hτ.symm ▸ hv_not_S) (hτ.symm ▸ hv_split)
      (hτ.symm ▸ Carayol.hasSiblingPlace_of_ne_prime Fact.out hvv₀.symm hv hv₀) (hpar_i τ hτ).1
    obtain ⟨hr_good, hr_jumps, hr_kills⟩ := hr_above v hv
      (Carayol.hasSiblingPlace_of_ne_prime Fact.out hvv₀.symm hv hv₀) hτ hv_split hv_not_S hpar_i A hA
    refine ⟨r, hr_cont, hr_nd, hr_good, hr_jumps,
      fun σ hσ ↦ by simpa [map_mul, map_natCast] using hr_kills σ hσ, fun w hwS hwℓ hsib B hB σ hσ ↦ ?_⟩
    exact ((hr_away w (by by_contra hns; have hmem : w ∈ D_τ.ramFinPlaces := hns; rw [hDτ_ram, Set.mem_singleton_iff] at hmem; exact hwℓ (hmem ▸ hv₀)) hwS hwℓ hsib B hB).2 σ hσ).1
  choose r_i hr_cont hr_nd hr_good _ hr_kill hr_tr using fun i ↦ hex_at_tau τ₀ hτ₀_v i
  have hr_jumps_all : ∀ i, New.GaloisRep.HasJumpsAt (r_i i) A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) := by
    intro i
    refine hasJumpsAt_of_forall_hasJumpsAtEmb hA fun τ hτ ↦ ?_
    obtain ⟨r', hr'_cont, hr'_nd, -, hr'_jumps, -, hr'_tr⟩ := hex_at_tau τ hτ i
    refine hasJumpsAtEmb_of_trace_eq (hr_cont i) hr'_cont (hr_nd i) hr'_nd ?_ (hr_good i) (by omega) hr'_jumps
    filter_upwards [New.eventually_mostFrobenii
      (Filter.inter_mem (Filter.inter_mem S.finite_toSet.compl_mem_cofinite (New.finite_natCast_mem ℓ).compl_mem_cofinite)
        (finite_prime_q_not_hasSiblingPlace hdeg).compl_mem_cofinite) fun _ ↦ id] with p ⟨hp, hsibN⟩
    have hsib : Carayol.HasSiblingPlace p.place := by_contra fun h ↦ hsibN ⟨p.prime_q, h⟩
    rw [hr_tr i p.place hp.1 hp.2 hsib p.valuationSubring p.isPlaceOver p.frob p.isFrob_inv,
      hr'_tr p.place hp.1 hp.2 hsib p.valuationSubring p.isPlaceOver p.frob p.isFrob_inv]
  exact ⟨s, c, N, r_i, a_T_i, a_S_i, h_apx, h_diag,
    fun i ↦ ⟨hr_cont i, hr_good i, hr_jumps_all i, hr_kill i, hr_tr i⟩,
    h_mem_away, h_mem_v hv_not_S⟩

end CrystallineAux

end Lib.HilbertGalois.BaseChange
