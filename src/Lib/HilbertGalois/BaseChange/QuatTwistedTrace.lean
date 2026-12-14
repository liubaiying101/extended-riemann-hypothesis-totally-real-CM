module

public import Lib.HilbertGalois.BaseChange.QuatFiniteDim
public import Lib.HilbertGalois.BaseChange.QuatOrderLevelSetup
public import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalSplitMatching
import Lib.HilbertGalois.BaseChange.LocalTameMatching
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticMatching
import Lib.HilbertGalois.BaseChange.LocalUnramSplitMatching
import Lib.HilbertGalois.BaseChange.LocalWildMatching
import Lib.HilbertGalois.BaseChange.QuatHeckeGaloisOps
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFactorization
import Lib.Shimura.TraceFormula.DefiniteTrace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Compactness.Compact

/-!
# Singularity-free definite quaternionic twisted trace formula

Assembles `QuatOrderLevelSetup`, `LocalWildMatching`, `LocalTameMatching`, and
`QuatOrbitalTraceFactorization` into `quat_twisted_trace_identity`:
* Fixes `S : TwistedTraceSetup` and `C ≠ 0` FIRST (independent of `q₀`, `M`, `M_aux`, `T`, `e`);
* For every split good prime `q₀`, every `M ≥ S.r₀`, every `M_aux ≥ 1` on `S.Ram_aux`, and every
  list `T` of split good primes, equates `Tr(op_L | V_L(ω_L))` with
  `C * ∑_{i : Fin p} Tr(op_F i | V_F(ω * η^i))` for ALL primes `p` (including `p = ℓ = 2`!).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TwistedTrace

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

private lemma comap_below_eq_aux {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    (w.comap σ.toRingHom).below F = w.below F := by
  ext a
  simp only [New.FinPlace.below, New.FinPlace.mem_comap]
  have h : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
      RingOfIntegers.mapRingHom (algebraMap F L) a := by
    ext; simp [σ.commutes]
  rw [h]

private lemma pow_mem_submodule {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) {T : Module.End ℂ M} (hT : ∀ f ∈ V, T f ∈ V) (n : ℕ)
    {f : M} (hf : f ∈ V) : (T ^ n) f ∈ V := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ']
    exact hT _ ih

private lemma list_prod_mem_submodule {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) (L : List (Module.End ℂ M))
    (hL : ∀ T ∈ L, ∀ f ∈ V, T f ∈ V) {f : M} (hf : f ∈ V) :
    L.prod f ∈ V := by
  induction L with
  | nil => simpa using hf
  | cons T Ts ih =>
    rw [List.prod_cons]
    exact hL T (by simp) _ (ih fun T' hT' ↦ hL T' (by simp [hT']))

private lemma twisted_trace_local_matching_constants {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (hRam_p : ∀ u ∈ S.Ram_aux, (p : 𝓞 F) ∉ u.asIdeal) :
    ∃ (C_v : ℂ) (C_aux : New.FinPlace F → ℂ),
      (C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ) ≠ 0 ∧
      (∀ (M : ℕ), S.r₀ ≤ M →
        ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
          (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
          IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
          localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
            (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
            (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
            (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
              (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
          C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
            (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
              (TauCeti.diagGL ![x ^ M, 1])) γ) ∧
      (∀ (M_aux : New.FinPlace F → ℕ), (∀ u ∈ S.Ram_aux, 1 ≤ M_aux u) →
        ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
          (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
          (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
          IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
          localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
            (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
            (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
            (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
              (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
          C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
            (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
              (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ) := by
  classical
  have hw_v_fix : New.FinPlace.comap σ.toRingHom w_v = w_v :=
    hw_v_uniq _ ((comap_below_eq_aux σ w_v).trans hw_v)
  obtain ⟨hU₂_unit_v, hU₂_cong_v, hω_ker_v, hKv⟩ := S.K'_F_loc_v
  obtain ⟨C_v, hC_v_ne, hC_v_match⟩ :=
    wild_local_orbital_matching hw_v hw_v_q hp hdeg σ hσ_ord hw_v_fix hx S.hx_L
      (ω_v := Q.ω.comp (New.locIdele v)) S.r'_pos S.r_w_pos hω_ker_v hU₂_unit_v hU₂_cong_v
  have haux_ex : ∀ u ∈ S.Ram_aux, ∃ C_u : ℂ, C_u ≠ 0 ∧
      ∀ (M : ℕ), 1 ≤ M →
      ∀ (hwu : (S.w_aux u).below F = u)
        (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
        (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
        IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ →
        γ.val.trace ^ 2 ≠ 4 * γ.val.det →
        localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
          (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
          (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
          (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
            (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M, 1])) δ =
        C_u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
          (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
            (TauCeti.diagGL ![S.x_aux u ^ M, 1])) γ := by
    intro u hu
    obtain ⟨huS, hwu, hq, _, _, huniq, _, hwu', hx_eq, hU₂_u, hU₂_c, hKu⟩ := S.Ram_aux_props u hu
    have hu_tame : (p : 𝓞 F) ∉ u.asIdeal := hRam_p u hu
    have hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u :=
      huniq _ ((comap_below_eq_aux σ (S.w_aux u)).trans hwu)
    have hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 →
        (Q.ω.comp (New.locIdele u)) z = 1 := fun z hz ↦ omega_unram_off_S Q huS z hz
    obtain ⟨hU₂_u', hU₂_c', C_u, _, hC_u_ne, hmatch⟩ := tame_ramified_local_matching
      hwu hq hp hdeg hu_tame σ hσ_ord hwu_fix (Q.ω.comp (New.locIdele u)) hω_unram
    refine ⟨C_u, hC_u_ne, fun M hM hwu'' hwu_fix'' γ δ hnorm hreg ↦ ?_⟩
    have heq1 : hwu = hwu'' := rfl
    have heq2 : hwu_fix = hwu_fix'' := rfl
    have hK_eq : S.K'_F_loc u = locWildLevel u 1 (localNormAt hwu).range
        ((locUnitCong (S.w_aux u) 1 one_pos).map (localNormAt hwu)) hU₂_u' hU₂_c' := by
      rw [hKu]
    have hx_eq' : S.x_aux u = localNormAt hwu (New.uniformizer (S.w_aux u)) := hx_eq
    rw [← heq1, ← heq2, hK_eq, hx_eq']
    exact hmatch M hM γ δ hnorm hreg
  let C_aux : New.FinPlace F → ℂ := fun u ↦
    if hu : u ∈ S.Ram_aux then (haux_ex u hu).choose else 1
  have hC_aux_ne : ∀ u ∈ S.Ram_aux, C_aux u ≠ 0 := fun u hu ↦ by
    dsimp only [C_aux]; split_ifs; exact (haux_ex u hu).choose_spec.1
  have hprod_ne : (S.Ram_aux.map C_aux).prod ≠ 0 :=
    List.prod_ne_zero fun hz ↦ by
      obtain ⟨u, hu, hzu⟩ := List.mem_map.mp hz
      exact hC_aux_ne u hu hzu
  refine ⟨C_v, C_aux, div_ne_zero (mul_ne_zero hC_v_ne hprod_ne) (Nat.cast_ne_zero.mpr hp.ne_zero),
    fun M hM γ δ hw_fix hnorm hreg ↦ ?_, fun M_aux hM_aux u hu hwu hwu_fix γ δ hnorm hreg ↦ ?_⟩
  · have heq : hw_fix = hw_v_fix := rfl
    rw [heq, hKv]
    exact hC_v_match M (S.r₀_ge.trans hM) γ δ hnorm hreg
  · dsimp only [C_aux]; split_ifs
    exact (haux_ex u hu).choose_spec.2 (M_aux u) (hM_aux u hu) hwu hwu_fix γ δ hnorm hreg

private lemma twisted_trace_tail_mem_F {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (σ : L ≃ₐ[F] L)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (M : ℕ) (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F)) (e : New.FinPlace F → ℕ)
    (i : Fin p) {f : DefiniteQuatFn Q.D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) :
    ((quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f ∈
      DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) := by
  have hfinF : ∀ g : Q.D.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K'_F S.K'_F g) :=
    finite_decompQuotient_of_isOpen_le Q.D Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le)
  have hOp : ∀ (g : Q.D.QuatAdelic) {f' : DefiniteQuatFn Q.D (QuatWeight.parallel k)},
      f' ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) →
      quatHeckeOp g S.K'_F f' ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) :=
    fun g _ hf' ↦ quatHeckeOp_mem_definiteQuatFormsChar Q.D k S.K'_F _ g (hfinF g) hf'
  have hT_prod := list_prod_mem_submodule (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1))
    (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u)
    (fun Op hOp_mem f' hf' ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hOp_mem
      exact pow_mem_submodule _ (fun _ hg ↦ hOp _ hg) _ hf') hf
  have hAux_prod := list_prod_mem_submodule (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1))
    (S.Ram_aux.map fun u ↦
      quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u)
    (fun Op hOp_mem f' hf' ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hOp_mem
      exact pow_mem_submodule _ (fun _ hg ↦ hOp _ hg) _ hf') hT_prod
  exact pow_mem_submodule (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1))
    (fun _ hg ↦ hOp (Q.D.diagAtPlace v (Q.φ v) x 1) hg) M hAux_prod

private lemma twisted_trace_tail_mem_L {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (σ : L ≃ₐ[F] L)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (e : New.FinPlace F → ℕ)
    {f : DefiniteQuatFn (baseChangeQuat Q.D L) (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar (baseChangeQuat Q.D L) k S.K_L
      (Q.ω.comp (Units.map (New.adeleNorm F L)))) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let φ_L : ∀ w : New.FinPlace L,
        D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
    ((quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod) f ∈
      DefiniteQuatFormsChar D_L k S.K_L ω_L := by
  intro D_L ω_L φ_L
  have hfinL : ∀ g : D_L.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K_L S.K_L g) :=
    finite_decompQuotient_of_isOpen_le D_L S.𝒪_L S.K_L S.K_L_open S.K_L_le
  have hOp : ∀ (g : D_L.QuatAdelic) {f' : DefiniteQuatFn D_L (QuatWeight.parallel k)},
      f' ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L →
      quatHeckeOp g S.K_L f' ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L :=
    fun g _ hf' ↦ quatHeckeOp_mem_definiteQuatFormsChar D_L k S.K_L ω_L g (hfinL g) hf'
  have hT_prod := list_prod_mem_submodule (DefiniteQuatFormsChar D_L k S.K_L ω_L)
    (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u)
    (fun Op hOp_mem f' hf' ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hOp_mem
      exact pow_mem_submodule _ (fun _ hg ↦ hOp _ hg) _ hf') hf
  have hAux_prod := list_prod_mem_submodule (DefiniteQuatFormsChar D_L k S.K_L ω_L)
    (S.Ram_aux.map fun u ↦
      quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u)
    (fun Op hOp_mem f' hf' ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hOp_mem
      exact pow_mem_submodule _ (fun _ hg ↦ hOp _ hg) _ hf') hT_prod
  exact pow_mem_submodule (DefiniteQuatFormsChar D_L k S.K_L ω_L)
    (fun _ hg ↦ hOp (D_L.diagAtPlace w_v (φ_L w_v) (New.uniformizer w_v) 1) hg) M hAux_prod

/-- **Singularity-free global twisted trace identity on `D_∞`** (valid for ALL primes `p`, including
`p = 2`, with `q₀` quantified INSIDE so `V_F` and `V_L` are fixed independent of `q₀`!). -/
theorem quat_twisted_trace_identity {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hx_norm : x ∈ (localNormAt hw_v).range)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal → u ∈ Q.S) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let φ_L : ∀ w : New.FinPlace L,
        D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
    ∃ (S : TwistedTraceSetup Q p σ w_v hw_v x) (C : ℂ),
      C ≠ 0 ∧
      ∀ (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L),
        q₀ ∉ Q.S →
        (∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q) →
        (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀) →
        w_q₀.below F = q₀ →
      ∀ (M : ℕ), S.r₀ ≤ M →
      ∀ (M_aux : New.FinPlace F → ℕ), (∀ u ∈ S.Ram_aux, 1 ≤ M_aux u) →
      ∀ (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L),
        (∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧
          (w_pick u).q = u.q ∧ w_pick u ∉ S.S_L ∧
          ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∀ (e : New.FinPlace F → ℕ),
      ∃ (op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)))
        (op_L : Module.End ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L)),
        (∀ (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)),
          (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) =
            (quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F ∘ₗ
              (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
              (S.Ram_aux.map fun u ↦
                quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f.1) ∧
        (∀ f : DefiniteQuatFormsChar D_L k S.K_L ω_L,
          (op_L f : DefiniteQuatFn D_L (QuatWeight.parallel k)) =
            (galoisIntertwiner Q.D σ k ∘ₗ
              quatHeckeT D_L w_q₀ (φ_L w_q₀) S.K_L ∘ₗ
              (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
              (S.Ram_aux.map fun u ↦
                quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦
                quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod) f.1) ∧
        LinearMap.trace ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L) op_L =
          C * ∑ i : Fin p,
            LinearMap.trace ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) (op_F i) := by
  classical
  intro D_L ω_L φ_L
  obtain ⟨S⟩ := exists_twisted_trace_level_setup hk3 Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq
    x hx hx_norm hS_split hS_tame
  obtain ⟨C_v, C_aux, hC_ne, hC_v_glob, hC_aux_glob⟩ := twisted_trace_local_matching_constants
    Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx S
    fun u hu hp_mem ↦ (S.Ram_aux_props u hu).1 (hS_tame u (Or.inr hp_mem))
  let C : ℂ := (C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)
  refine ⟨S, C, hC_ne, fun q₀ w_q₀ hq₀_S hq₀_SL hq₀_split hw_q₀ M hM M_aux hM_aux T w_pick hT e ↦ ?_⟩
  let H_F : Module.End ℂ (DefiniteQuatFn Q.D (QuatWeight.parallel k)) :=
    quatHeckeT Q.D q₀ (Q.φ q₀) S.K'_F ∘ₗ
      (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod
  have hH_F : ∀ (i : Fin p) (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)),
      f ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) →
      H_F f ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) := fun i f hf ↦ by
    have hfinF : ∀ g : Q.D.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K'_F S.K'_F g) :=
      finite_decompQuotient_of_isOpen_le Q.D Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le)
    exact quatHeckeOp_mem_definiteQuatFormsChar Q.D k S.K'_F _
      (Q.D.diagAtPlace q₀ (Q.φ q₀) (New.uniformizer q₀) 1) (hfinF _)
      (twisted_trace_tail_mem_F Q σ S M M_aux T e i hf)
  let op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) :=
    fun i ↦ H_F.restrict (hH_F i)
  let H_L : Module.End ℂ (DefiniteQuatFn D_L (QuatWeight.parallel k)) :=
    galoisIntertwiner Q.D σ k ∘ₗ
      quatHeckeT D_L w_q₀ (φ_L w_q₀) S.K_L ∘ₗ
      (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod
  have hH_L : ∀ (f : DefiniteQuatFn D_L (QuatWeight.parallel k)),
      f ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L →
      H_L f ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L := fun f hf ↦ by
    have hfinL : ∀ g : D_L.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K_L S.K_L g) :=
      finite_decompQuotient_of_isOpen_le D_L S.𝒪_L S.K_L S.K_L_open S.K_L_le
    have hq0 := quatHeckeOp_mem_definiteQuatFormsChar D_L k S.K_L ω_L
      (D_L.diagAtPlace w_q₀ (φ_L w_q₀) (New.uniformizer w_q₀) 1) (hfinL _)
      (twisted_trace_tail_mem_L Q σ S M M_aux T w_pick e hf)
    exact galoisIntertwiner_mem_formsChar Q.D hp.pos σ (hσ_ord ▸ pow_orderOf_eq_one σ) k
      S.K_L S.K_L_open S.K_L_gal Q.ω hq0
  let op_L : Module.End ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L) := H_L.restrict hH_L
  refine ⟨op_F, op_L, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact global_trace_eq_of_local_orbital_matching hk3 Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq
    x hx hS_split S q₀ w_q₀ hq₀_S hq₀_SL hq₀_split hw_q₀ M hM M_aux hM_aux T w_pick hT e
    C_v C_aux (hC_v_glob M hM) (hC_aux_glob M_aux hM_aux) op_F op_L (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- **Singularity-free `U_{v₀}^{M_{v₀}}`-regularized global twisted trace identity on `D_∞`**
(valid for ALL primes `p` including `p = 2`, and preserving `S.f_aux` as a `U_{v₀}`-eigenform). -/
theorem v0_quat_twisted_trace_identity {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hlev_v0 : IsLocalLevelAt Q.D Q.K v₀ (Q.φ v₀) (locK1 v₀ r_v0))
    (α_v0 : ℂ) (hU_v0 : quatHeckeU Q.D v₀ (Q.φ v₀) Q.K Q.f_D = α_v0 • Q.f_D)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hx_norm : x ∈ (localNormAt hw_v).range)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal →
      u ∈ Q.S ∨ ∀ w : New.FinPlace L, w.below F = u → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let φ_L : ∀ w : New.FinPlace L,
        D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
    ∃ (S : TwistedTraceSetup Q p σ w_v hw_v x) (C : ℂ),
      C ≠ 0 ∧
      S.K'_F_loc v₀ = locK1 v₀ r_v0 ∧
      (∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0) ∧
      quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F S.f_aux = α_v0 • S.f_aux ∧
      ∀ (M_v0 : ℕ), 1 ≤ M_v0 →
      ∀ (M : ℕ), S.r₀ ≤ M →
      ∀ (M_aux : New.FinPlace F → ℕ), (∀ u ∈ S.Ram_aux, 1 ≤ M_aux u) →
      ∀ (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L),
        (∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
          ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∀ (e : New.FinPlace F → ℕ),
      ∃ (op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)))
        (op_L : Module.End ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L)),
        (∀ (i : Fin p) (f : DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)),
          (op_F i f : DefiniteQuatFn Q.D (QuatWeight.parallel k)) =
            ((quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
              (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
              (S.Ram_aux.map fun u ↦
                quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod) f.1) ∧
        (∀ f : DefiniteQuatFormsChar D_L k S.K_L ω_L,
          (op_L f : DefiniteQuatFn D_L (QuatWeight.parallel k)) =
            (galoisIntertwiner Q.D σ k ∘ₗ
              (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ∘ₗ
              (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
              (S.Ram_aux.map fun u ↦
                quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦
                quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod) f.1) ∧
        LinearMap.trace ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L) op_L =
          C * ∑ i : Fin p,
            LinearMap.trace ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) (op_F i) := by
  classical
  intro D_L ω_L φ_L
  obtain ⟨S, hKF_v0, hKL_v0, hU_aux, hRam_p⟩ := exists_v0_twisted_trace_level_setup hk3 Q v₀ hv₀_S hv₀_ne
    r_v0 hr_v0 hlev_v0 α_v0 hU_v0 hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx hx_norm
    hS_split hS_tame
  obtain ⟨C_v, C_aux, hC_ne, hC_v_glob, hC_aux_glob⟩ := twisted_trace_local_matching_constants
    Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx S hRam_p
  let C : ℂ := (C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)
  refine ⟨S, C, hC_ne, hKF_v0, hKL_v0, hU_aux, fun M_v0 hM_v0 M hM M_aux hM_aux T w_pick hT e ↦ ?_⟩
  let H_F : Module.End ℂ (DefiniteQuatFn Q.D (QuatWeight.parallel k)) :=
    (quatHeckeU Q.D v₀ (Q.φ v₀) S.K'_F ^ M_v0) ∘ₗ
      (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT Q.D u (Q.φ u) S.K'_F ^ e u).prod
  have hH_F : ∀ (i : Fin p) (f : DefiniteQuatFn Q.D (QuatWeight.parallel k)),
      f ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) →
      H_F f ∈ DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1) := fun i f hf ↦ by
    have hfinF : ∀ g : Q.D.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K'_F S.K'_F g) :=
      finite_decompQuotient_of_isOpen_le Q.D Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le)
    exact pow_mem_submodule (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1))
      (fun _ hg ↦ quatHeckeOp_mem_definiteQuatFormsChar Q.D k S.K'_F _
        (Q.D.diagAtPlace v₀ (Q.φ v₀) (New.uniformizer v₀) 1) (hfinF _) hg)
      M_v0 (twisted_trace_tail_mem_F Q σ S M M_aux T e i hf)
  let op_F : ∀ i : Fin p, Module.End ℂ (DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)) :=
    fun i ↦ H_F.restrict (hH_F i)
  let H_L : Module.End ℂ (DefiniteQuatFn D_L (QuatWeight.parallel k)) :=
    galoisIntertwiner Q.D σ k ∘ₗ
      (quatHeckeU D_L w₁₀ (φ_L w₁₀) S.K_L ^ M_v0) ∘ₗ
      (quatHeckeU D_L w_v (φ_L w_v) S.K_L ^ M) ∘ₗ
      (S.Ram_aux.map fun u ↦
        quatHeckeU D_L (S.w_aux u) (φ_L (S.w_aux u)) S.K_L ^ M_aux u).prod ∘ₗ
      (T.map fun u ↦ quatHeckeT D_L (w_pick u) (φ_L (w_pick u)) S.K_L ^ e u).prod
  have hH_L : ∀ (f : DefiniteQuatFn D_L (QuatWeight.parallel k)),
      f ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L →
      H_L f ∈ DefiniteQuatFormsChar D_L k S.K_L ω_L := fun f hf ↦ by
    have hfinL : ∀ g : D_L.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K_L S.K_L g) :=
      finite_decompQuotient_of_isOpen_le D_L S.𝒪_L S.K_L S.K_L_open S.K_L_le
    have hw10_pow := pow_mem_submodule (DefiniteQuatFormsChar D_L k S.K_L ω_L)
      (fun _ hg ↦ quatHeckeOp_mem_definiteQuatFormsChar D_L k S.K_L ω_L
        (D_L.diagAtPlace w₁₀ (φ_L w₁₀) (New.uniformizer w₁₀) 1) (hfinL _) hg)
      M_v0 (twisted_trace_tail_mem_L Q σ S M M_aux T w_pick e hf)
    exact galoisIntertwiner_mem_formsChar Q.D hp.pos σ (hσ_ord ▸ pow_orderOf_eq_one σ) k
      S.K_L S.K_L_open S.K_L_gal Q.ω hw10_pow
  let op_L : Module.End ℂ (DefiniteQuatFormsChar D_L k S.K_L ω_L) := H_L.restrict hH_L
  refine ⟨op_F, op_L, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact v0_global_trace_eq_of_local_orbital_matching hk3 Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq
    x hx hS_split S v₀ hv₀_S hv₀_ne r_v0 hr_v0 hKF_v0 w₁₀ hw₁₀ (hS_split v₀ hv₀_S hv₀_ne).2
    hKL_v0 M_v0 hM_v0 M hM M_aux hM_aux T w_pick hT e C_v C_aux
    (hC_v_glob M hM) (hC_aux_glob M_aux hM_aux) op_F op_L (fun _ _ ↦ rfl) (fun _ ↦ rfl)

end TwistedTrace

end Lib.HilbertGalois.BaseChange
