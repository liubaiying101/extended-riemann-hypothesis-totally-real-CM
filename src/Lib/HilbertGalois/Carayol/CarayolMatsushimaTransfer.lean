module

public import Lib.GaloisRep.Main.AttachedRepresentations
public import Lib.HilbertGalois.Carayol.MatsushimaPoincare
import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Mathlib.RingTheory.PicardGroup

/-!
# Matsushima 2D realization over `E_d`, `Attached` transfer, and local conjugacy

Bridges a 2-dimensional `CarayolSymplecticPairing` on the Matsushima eigenspace
`H^{ν+1}(A^ν)[f_D]` (with Poincaré duality determinant and Eichler–Shimura `PolyKillsAt`) to:
1. `CarayolCurveGalRepData`: the structured output of `M_{D, E_d}` over a CM quadratic extension
   `E / F`,
2. `attached_on_subgroup_of_carayolCurveGalRepData`: proving `New.GaloisRep.Attached P_F` on the
   open normal index-2 subgroup `Gal(New.Ω / E) ≤ Gal(New.Ω / F)`, and
3. `local_transfer_of_conj`: transferring unramifiedness, exact `trace`/`det`, `IsGoodAt`
   (including crystallinity!), `HasJumpsAt`, and `PolyKillsAt` across `GL₂`-conjugacy on an open
   subgroup containing `decompGroup Gal(New.Ω/F) A`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- The system of complex quadratic Hecke polynomials `P_F v = X² - a_T v · X + v.q · a_S v`
indexed by finite places `v : New.FinPlace F`. -/
def carayolHeckePolySystem {F : Type} [Field F] [NumberField F]
    (a_T a_S : New.FinPlace F → ℂ) (v : New.FinPlace F) : Polynomial ℂ :=
  carayolHeckePoly v.q (a_T v) (a_S v)

/-- Structured 2-dimensional Galois representation output from the Carayol Shimura curve
`M_{D, E}` + Kuga–Sato `A^ν` + Matsushima + Poincaré duality over a CM quadratic extension `E / F`. -/
structure CarayolCurveGalRepData (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (k : ℕ) (w : QuatWeight F)
    (S : Finset (New.FinPlace F)) (a_T a_S : New.FinPlace F → ℂ) where
  ρ : New.GalRep ℓ E (Fin 2)
  continuous : Continuous ρ
  isTraceNondeg : New.IsTraceNondeg ρ
  /-- Unramified with exact trace and determinant at every good split place away from `ℓ`. -/
  good_away :
    ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ wE : New.FinPlace E, wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              New.ιℓ ((v.q : ℂ) * a_S v))
  /-- Crystalline with jumps `{0, k - 1}` and Eichler–Shimura `PolyKillsAt` at `w_u ∣ u ∣ ℓ`. -/
  good_at_ell :
    ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
      New.inducedPrime (p := ℓ) τ₀.embedding = u →
      D.IsSplitAtFinPlace u → u ∉ S →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
        w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE : New.FinPlace E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          New.GaloisRep.IsGoodAt ρ A ∧
          New.GaloisRep.HasJumpsAt ρ A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
          ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt ρ A s
              (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))

section TransferTheorems

/-- **Matsushima + Poincaré duality + semisimplification assembly**: given a 2-dimensional
continuous symplectic representation `P` over `E` with Poincaré similitude `ιℓ(v.q * a_S v)` and
Eichler–Shimura annihilation away from `ℓ` (plus crystalline/Hodge–Tate/PolyKillsAt on its
semisimplification at `ℓ`), constructs `CarayolCurveGalRepData`. -/
theorem carayolCurveGalRepData_of_symplectic {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (P : CarayolSymplecticPairing (PadicAlgCl ℓ) Gal(New.Ω/E) V)
    (b : Module.Basis (Fin 2) (PadicAlgCl ℓ) V)
    (hcont : Continuous (P.toGL2 b))
    (h_away :
      ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ wE : New.FinPlace E, wE.below F = v → star wE ≠ wE → wE.q = v.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, P.toGL2 b g = 1) ∧
            (∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
              (P.similitude s : PadicAlgCl ℓ) = New.ιℓ ((v.q : ℂ) * a_S v) ∧
              Polynomial.aeval (P.rep s)
                (carayolHeckePoly v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v))) = 0))
    (h_ell :
      ∀ (ρss : New.GalRep ℓ E (Fin 2)),
        (∀ g : Gal(New.Ω/E), (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
          (P.toGL2 b g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) →
        ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
          New.inducedPrime (p := ℓ) τ₀.embedding = u →
          D.IsSplitAtFinPlace u → u ∉ S →
          (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
            w.k τ = k ∧ w.detPow τ = 0) →
          ∀ wE : New.FinPlace E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
              New.GaloisRep.IsGoodAt ρss A ∧
              New.GaloisRep.HasJumpsAt ρss A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
              ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
                New.GaloisRep.PolyKillsAt ρss A s
                  (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) :
    Nonempty (CarayolCurveGalRepData ℓ F E D τ₀ k w S a_T a_S) := by
  obtain ⟨ρss, hcont_ss, hnondeg_ss, htr_ss, hdet_ss, -, hker_ss⟩ :=
    exists_semisimplification_fin2 (P.toGL2 b) hcont
  refine ⟨⟨ρss, hcont_ss, hnondeg_ss,
    fun v hv_split hv_S hv_ell wE hwE_below hwE_star hwE_q A hA ↦ ?_,
    h_ell ρss htr_ss⟩⟩
  obtain ⟨h_in, h_frob⟩ := h_away v hv_split hv_S hv_ell wE hwE_below hwE_star hwE_q A hA
  refine ⟨fun g hg ↦ hker_ss g (h_in g hg), fun s hs ↦ ?_⟩
  obtain ⟨hsim, hkill⟩ := h_frob s hs
  have hsim' : (P.similitude s : PadicAlgCl ℓ) = (v.q : PadicAlgCl ℓ) * New.ιℓ (a_S v) := by
    simpa [map_mul, map_natCast] using hsim
  obtain ⟨htr, hdet, -⟩ :=
    P.trace_det_charpoly_of_heckePoly b s v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v)) hsim' hkill
  refine ⟨(htr_ss s).trans htr, (hdet_ss s).trans (hdet.trans ?_)⟩
  rw [← map_natCast New.ιℓ v.q, ← map_mul]

/-- Two representations `ρ₀, ρ₁` on open normal subgroups `N₀, N₁ ≤ Gal(New.Ω/F)` attached to the
same polynomial system `P` are conjugate on `N₀ ⊓ N₁` in `GL₂(PadicAlgCl ℓ)`. -/
theorem exists_conj_on_inf_of_attached {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {P : New.FinPlace F → Polynomial ℂ} {N₀ N₁ : Subgroup Gal(New.Ω/F)} [N₀.Normal] [N₁.Normal]
    {ρ₀ : N₀ →* GL (Fin 2) (PadicAlgCl ℓ)} {ρ₁ : N₁ →* GL (Fin 2) (PadicAlgCl ℓ)}
    (hρ₀ : New.GaloisRep.Attached P ρ₀ N₀.subtype)
    (hρ₁ : New.GaloisRep.Attached P ρ₁ N₁.subtype) :
    ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : ↥(N₀ ⊓ N₁),
      (ρ₀ (Subgroup.inclusion inf_le_left g)).val * Q.val =
        Q.val * (ρ₁ (Subgroup.inclusion inf_le_right g)).val := by
  have normal_range {M : Subgroup Gal(New.Ω/F)} (h_le : N₀ ⊓ N₁ ≤ M) :
      (Subgroup.inclusion h_le).range.Normal := by
    rw [Subgroup.inclusion_range]
    infer_instance
  have h_left : New.IsTraceNondeg (ρ₀.comp (Subgroup.inclusion (inf_le_left : N₀ ⊓ N₁ ≤ N₀))) :=
    hρ₀.isTraceNondeg.comp _ (normal_range inf_le_left)
  have h_right : New.IsTraceNondeg (ρ₁.comp (Subgroup.inclusion (inf_le_right : N₀ ⊓ N₁ ≤ N₁))) :=
    hρ₁.isTraceNondeg.comp _ (normal_range inf_le_right)
  have h_trace (g : ↥(N₀ ⊓ N₁)) :
      (ρ₀ (Subgroup.inclusion inf_le_left g)).val.trace =
        (ρ₁ (Subgroup.inclusion inf_le_right g)).val.trace :=
    hρ₀.trace_eq hρ₁ _ rfl
  exact h_left.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) _)
    h_right.hasSemiprimeSpan h_trace

/-- Crystallinity (`IsGoodAt`) passes across `GL₂`-conjugacy from `ρ_E` to `R` at any place `A`
whose entire decomposition group over `F` lies in `Gal(New.Ω/E)` (i.e., when the place below `A`
splits completely in `E / F`). -/
theorem isGoodAt_of_conj_on_split_decomp {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω] [IsScalarTower F E New.Ω]
    {R : New.GalRep ℓ F (Fin 2)} {ρE : New.GalRep ℓ E (Fin 2)}
    (φ : Gal(New.Ω/E) →* Gal(New.Ω/F)) (hφ : ∀ (g : Gal(New.Ω/E)) (x : New.Ω), φ g x = g x)
    {A : New.ClosurePlace}
    (hdec : ∀ g ∈ New.decompGroup Gal(New.Ω/F) A, ∃ g' : Gal(New.Ω/E), φ g' = g)
    {Q : GL (Fin 2) (PadicAlgCl ℓ)}
    (hconj : ∀ g : Gal(New.Ω/E), (ρE g).val * Q.val = Q.val * (R (φ g)).val)
    (hgood : New.GaloisRep.IsGoodAt ρE A) :
    New.GaloisRep.IsGoodAt R A := by
  have hmem_dec (g : Gal(New.Ω/E)) :
      φ g ∈ New.decompGroup Gal(New.Ω/F) A ↔ g ∈ New.decompGroup Gal(New.Ω/E) A := by
    simp only [New.mem_decompGroup_iff, AlgEquiv.smul_def, hφ]
  refine ⟨fun hℓ s hs ↦ ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := hdec s hs.mem_decompGroup
    have hg'_in : g' ∈ New.inertiaGroup Gal(New.Ω/E) A :=
      ⟨(hmem_dec g').mp (hg' ▸ hs.mem_decompGroup), fun x hx ↦ by
        have hgs : g' • x = s • x := by rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← hφ g' x, hg']
        simpa [hgs] using hs.valuation_sub_pow_lt_one hx⟩
    have hmul := hconj g'
    rw [hgood.1 hℓ g' hg'_in, Units.val_one, Matrix.one_mul, hg'] at hmul
    refine Units.ext ?_
    calc (R s).val = Q.inv * (Q.val * (R s).val) := by
          rw [← Matrix.mul_assoc, Q.inv_val, Matrix.one_mul]
      _ = Q.inv * Q.val := by rw [← hmul]
      _ = 1 := Q.inv_val
  · intro L
    obtain ⟨⟨h_comap, h_eq_F⟩, -⟩ := L.inducesPlace
    obtain ⟨jE, hjE⟩ := New.exists_inducesPlace E Gal(New.Ω/E) h_comap
    let LE : New.GaloisRep.PadicPlaceEmbedding E A ℓ :=
      { toGp := jE
        isOpen_range := ⟨hjE.2.1.isOpen_range⟩
        e := L.e
        inducesPlace := hjE }
    have h_crys_E : New.Period.IsCrystalline (𝒥 := LE.toOverGp)
        (New.GaloisRep.decompRep ρE A) := @hgood.2 LE
    let decompHom : New.decompGroup Gal(New.Ω/E) A →* New.decompGroup Gal(New.Ω/F) A :=
      φ.restrict fun g hg ↦ (hmem_dec g).mpr hg
    have h_decomp_val (g : New.decompGroup Gal(New.Ω/E) A) :
        (decompHom g : Gal(New.Ω/F)) = φ g.val := rfl
    have hjE_eq (g : New.decompGroup Gal(New.Ω/E) A) : jE g = L.toGp (decompHom g) := by
      refine eq_of_smul_eq_smul ((New.denseRange_emb_padicAlgCl L.e).eq fun x ↦ ?_)
      calc jE g (L.e x) = L.e ((g : Gal(New.Ω/E)) • x) := hjE.1.2 g x
        _ = L.e ((decompHom g : Gal(New.Ω/F)) • x) := by
              simp [AlgEquiv.smul_def, h_decomp_val, hφ]
        _ = L.toGp (decompHom g) (L.e x) := (h_eq_F (decompHom g) x).symm
    let Qinv : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := (Q⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)).val
    have hQ_inv_val : Qinv * Q.val = 1 := by simp [Qinv]
    have hQ_val_inv : Q.val * Qinv = 1 := by simp [Qinv]
    let f : (Fin 2 → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (Fin 2 → PadicAlgCl ℓ) :=
      Qinv.toLin'.restrictScalars ℤ_[ℓ]
    let f_inv : (Fin 2 → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (Fin 2 → PadicAlgCl ℓ) :=
      Q.val.toLin'.restrictScalars ℤ_[ℓ]
    have h_intertwine (g : New.decompGroup Gal(New.Ω/E) A) (v : Fin 2 → PadicAlgCl ℓ) :
        f (New.GaloisRep.decompRep ρE A g v) =
          New.GaloisRep.decompRep R A (decompHom g) (f v) := by
      have hq : Qinv * (ρE g.val).val = (R (φ g.val)).val * Qinv := by
        calc Qinv * (ρE g.val).val = Qinv * ((ρE g.val).val * Q.val) * Qinv := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ_val_inv, Matrix.mul_one]
          _ = Qinv * (Q.val * (R (φ g.val)).val) * Qinv := by rw [hconj g.val]
          _ = (R (φ g.val)).val * Qinv := by
              rw [← Matrix.mul_assoc Qinv Q.val, hQ_inv_val, Matrix.one_mul]
      simp [f, h_decomp_val, Matrix.mulVec_mulVec, hq]
    have h_map_fixed : ∀ d ∈ New.Period.fixedPeriods (𝒥 := LE.toOverGp)
          (New.GaloisRep.decompRep ρE A) New.Period.Bmax ⊤,
        New.Period.periodTensorMap New.Period.Bmax New.Period.Bmax f d ∈
          New.Period.fixedPeriods (𝒥 := L.toOverGp)
            (New.GaloisRep.decompRep R A) New.Period.Bmax ⊤ := by
      intro d hd
      rw [New.Period.mem_fixedPeriods_iff, Filter.eventually_top] at hd ⊢
      intro g
      obtain ⟨g', hg'⟩ := hdec g.val g.prop
      have hg'_mem : g' ∈ New.decompGroup Gal(New.Ω/E) A := (hmem_dec g').mp (hg' ▸ g.prop)
      let gE : New.decompGroup Gal(New.Ω/E) A := ⟨g', hg'_mem⟩
      have h_eq_g : decompHom gE = g := Subtype.ext hg'
      rw [← h_eq_g, ← hjE_eq gE]
      exact (New.Period.tensorAction_periodTensorMap (h_intertwine gE) _ d).trans
        (congrArg (New.Period.periodTensorMap New.Period.Bmax New.Period.Bmax f) (hd gE))
    have h_comp (y : TensorProduct ℤ_[ℓ] New.Period.Bmax (Fin 2 → PadicAlgCl ℓ)) :
        New.Period.periodTensorMap New.Period.Bmax New.Period.Bmax f
          (New.Period.periodTensorMap New.Period.Bmax New.Period.Bmax f_inv y) = y := by
      induction y with
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
      | tmul b v => simp [New.Period.periodTensorMap, f, f_inv, Matrix.mulVec_mulVec, hQ_inv_val]
    rw [New.Period.IsCrystalline, New.Period.IsAdmissible, Submodule.eq_top_iff']
    intro x
    have hx_inv : New.Period.periodTensorMap New.Period.Bmax New.Period.Bmax f_inv x ∈
        Submodule.span New.Period.Bmax (New.Period.fixedPeriods (𝒥 := LE.toOverGp)
          (New.GaloisRep.decompRep ρE A) New.Period.Bmax ⊤) :=
      Submodule.eq_top_iff'.mp h_crys_E _
    rw [← h_comp x]
    exact Submodule.mapsTo_span h_map_fixed hx_inv

/-- Transfer of `HasJumpsAt` and `PolyKillsAt` across `GL₂`-conjugacy on an open subgroup
`φ : Gal(New.Ω/E) ↪ Gal(New.Ω/F)` at a split place `A`. -/
theorem jumps_and_polyKills_of_conj_on_split {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω] [IsScalarTower F E New.Ω]
    {R : New.GalRep ℓ F (Fin 2)} {ρE : New.GalRep ℓ E (Fin 2)}
    (φ : Gal(New.Ω/E) →* Gal(New.Ω/F)) (hφ : ∀ (g : Gal(New.Ω/E)) (x : New.Ω), φ g x = g x)
    {A : New.ClosurePlace}
    {Q : GL (Fin 2) (PadicAlgCl ℓ)}
    (hconj : ∀ g : Gal(New.Ω/E), (ρE g).val * Q.val = Q.val * (R (φ g)).val)
    {J : Multiset ℤ}
    (hjumps : New.GaloisRep.HasJumpsAt ρE A (fun _ ↦ J))
    {s : Gal(New.Ω/E)} {P : Polynomial (PadicAlgCl ℓ)}
    (hkill : New.GaloisRep.PolyKillsAt ρE A s P) :
    New.GaloisRep.HasJumpsAt R A (fun _ ↦ J) ∧ New.GaloisRep.PolyKillsAt R A (φ s) P := by
  have hc : A.comap (RingEquiv.refl New.Ω : New.Ω →+* New.Ω) = A := by ext; rfl
  refine ⟨?_, ?_⟩
  · refine New.GaloisRep.jumpsRelAt_of_retract (RingEquiv.refl New.Ω) (algebraMap F E)
      (fun x ↦ (IsScalarTower.algebraMap_apply F E New.Ω x).symm) hφ Filter.univ_mem
      (fun g _ ↦ hconj g) Q.inv_val Q.val_inv ?_
    rw [hc]
    exact hjumps
  · refine New.GaloisRep.polyKillsAt_of_retract (RingEquiv.refl New.Ω) hφ Filter.univ_mem
      (fun g _ ↦ hconj g) Q.inv_val (Set.mem_univ s) ?_
    rw [hc]
    exact hkill

end TransferTheorems

end Lib.HilbertGalois.Carayol
